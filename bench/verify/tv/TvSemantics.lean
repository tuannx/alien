/-
  TvSemantics.lean -- Formal Operational Semantics for Alien Translation Validation

  Zero sorry, standard Lean axioms only (propext, Classical.choice, Quot.sound),
  zero native_decide, Init-only (no Std/Mathlib).

  Provides:
  - Height-balanced AVL tree `BinTree` (O(log N) worst-case insert/lookup).
  - Exact 64-bit two's-complement arithmetic, Wasm `i64.div_s` / `i64.rem_s` trap semantics
    (explicit INT64_MIN / -1 overflow trap and divide-by-zero trap).
  - Explicit `WasmVal` distinguishing `i32` and `i64`.
  - AIR-H / AIR-L operational semantics with:
    * Unbound variable reads yielding `.ub` (never defaulting to 0).
    * Real non-tail direct `.call` semantics (callee lookup, arity check, recursive evaluation).
    * Distinct `.jmp` (rebinds block params) and `.br` (preserves current environment).
    * Finite `.done Obs` separated from `.timeout`, giving non-vacuous `ExtObs.diverge`
      (`forall fuel, eval = .timeout`) that a terminating or trapping program can never satisfy.
  - Exclusive ownership transition checking and observation refinement relations.
-/

namespace AlienTV

abbrev VarId := Nat
abbrev BlockId := Nat
abbrev RegId := Nat

/-- Height-balanced AVL tree keyed by `Nat` for O(log N) worst-case insert and lookup. -/
inductive BinTree (α : Type) where
  | empty : BinTree α
  | node (h : Nat) (k : Nat) (v : α) (l : BinTree α) (r : BinTree α) : BinTree α
  deriving Repr, BEq, DecidableEq

namespace BinTree

def height {α : Type} : BinTree α → Nat
  | .empty => 0
  | .node h _ _ _ _ => h

def mkNode {α : Type} (k : Nat) (v : α) (l r : BinTree α) : BinTree α :=
  .node (Nat.max (height l) (height r) + 1) k v l r

def rotRight {α : Type} : BinTree α → BinTree α
  | .node _ k v (.node _ lk lv ll lr) r => mkNode lk lv ll (mkNode k v lr r)
  | t => t

def rotLeft {α : Type} : BinTree α → BinTree α
  | .node _ k v l (.node _ rk rv rl rr) => mkNode rk rv (mkNode k v l rl) rr
  | t => t

def balance {α : Type} (k : Nat) (v : α) (l r : BinTree α) : BinTree α :=
  let hl := height l
  let hr := height r
  if hl > hr + 1 then
    match l with
    | .node _ _ _ ll lr =>
        if height lr > height ll then rotRight (mkNode k v (rotLeft l) r)
        else rotRight (mkNode k v l r)
    | .empty => mkNode k v l r
  else if hr > hl + 1 then
    match r with
    | .node _ _ _ rl rr =>
        if height rl > height rr then rotLeft (mkNode k v l (rotRight r))
        else rotLeft (mkNode k v l r)
    | .empty => mkNode k v l r
  else
    mkNode k v l r

def insert {α : Type} (k : Nat) (v : α) : BinTree α → BinTree α
  | .empty => .node 1 k v .empty .empty
  | .node _ nk nv l r =>
      if k < nk then balance nk nv (insert k v l) r
      else if k > nk then balance nk nv l (insert k v r)
      else mkNode nk v l r

def find? {α : Type} (k : Nat) : BinTree α → Option α
  | .empty => none
  | .node _ nk nv l r =>
      if k < nk then find? k l
      else if k > nk then find? k r
      else some nv

def ofList {α : Type} (xs : List (Nat × α)) : BinTree α :=
  xs.foldl (fun t p => insert p.1 p.2 t) .empty

end BinTree

/-- Bit-indexed radix trie (`NatMap α`): guaranteed O(log K) insert/lookup with zero rebalancing & unconditional find?_insert! -/
inductive NatMap (α : Type) where
  | empty : NatMap α
  | node (val : Option α) (even : NatMap α) (odd : NatMap α) : NatMap α
  deriving Repr, BEq, DecidableEq

namespace NatMap

def insertAux {α : Type} : Nat → Nat → α → NatMap α → NatMap α
  | 0, _, v, .empty => .node (some v) .empty .empty
  | 0, _, v, .node _ e o => .node (some v) e o
  | _ + 1, 0, v, .empty => .node (some v) .empty .empty
  | _ + 1, 0, v, .node _ e o => .node (some v) e o
  | fuel + 1, k + 1, v, .empty =>
      let n := k + 1
      if n % 2 == 0 then .node none (insertAux fuel (n / 2) v .empty) .empty
      else .node none .empty (insertAux fuel (n / 2) v .empty)
  | fuel + 1, k + 1, v, .node cur e o =>
      let n := k + 1
      if n % 2 == 0 then .node cur (insertAux fuel (n / 2) v e) o
      else .node cur e (insertAux fuel (n / 2) v o)

def findAux {α : Type} : Nat → Nat → NatMap α → Option α
  | _, _, .empty => none
  | 0, _, .node cur _ _ => cur
  | _ + 1, 0, .node cur _ _ => cur
  | fuel + 1, k + 1, .node _ e o =>
      let n := k + 1
      if n % 2 == 0 then findAux fuel (n / 2) e
      else findAux fuel (n / 2) o

/-- Depth bound `k + 1` guarantees `insertAux`/`findAux` always reach key `0` in `<= log2(k)+1` steps. -/
def insert {α : Type} (k : Nat) (v : α) (m : NatMap α) : NatMap α :=
  insertAux (k + 1) k v m

def find? {α : Type} (k : Nat) (m : NatMap α) : Option α :=
  findAux (k + 1) k m

private theorem findAux_empty {α : Type} (f k : Nat) : findAux f k (.empty : NatMap α) = none := by
  cases f <;> rfl

private theorem findAux_fuel_irrel {α : Type} :
    ∀ (f1 f2 k : Nat) (m : NatMap α), k < f1 → k < f2 → findAux f1 k m = findAux f2 k m := by
  intro f1
  induction f1 with | zero => intro _ k _ hk; omega | succ f1 ih =>
      intro f2 k m hk1 hk2; cases f2 with | zero => omega | succ f2 =>
          cases m with | empty => rfl | node cur e o =>
              cases k with | zero => rfl | succ k' =>
                  simp only [findAux]; split
                  · exact ih f2 ((k' + 1) / 2) e (by omega) (by omega)
                  · exact ih f2 ((k' + 1) / 2) o (by omega) (by omega)

private theorem nat_div2_eq_iff (a b : Nat) (hmod : (a % 2 == 0) = (b % 2 == 0)) :
    (a / 2 == b / 2) = (a == b) := by
  have hm : a % 2 = b % 2 := by
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
  by_cases h : a = b
  · subst h; simp
  · have h2 : a / 2 ≠ b / 2 := by omega
    simp [BEq.beq, h, h2]

private theorem nat_mod2_ne (a b : Nat) (hmod : (a % 2 == 0) ≠ (b % 2 == 0)) :
    (a == b) = false := by
  by_cases h : a = b
  · subst h; exact absurd rfl hmod
  · simp [BEq.beq, h]

private theorem findAux_insertAux {α : Type} :
    ∀ (f k k' : Nat) (v : α) (m : NatMap α),
      k < f → k' < f →
      findAux f k' (insertAux f k v m) = if k' == k then some v else findAux f k' m := by
  intro f
  induction f with | zero => intro k _ _ _ hk; omega | succ f ih =>
      intro k k' v m hk hk'; cases k with
      | zero => cases m <;> cases k' <;> simp [insertAux, findAux, findAux_empty] | succ k0 =>
          cases m with
          | empty =>
              cases k' with | zero => cases h1 : ((k0 + 1) % 2 == 0) <;> simp [insertAux, findAux, h1] | succ k0' =>
                  cases h1 : ((k0 + 1) % 2 == 0) <;> cases h2 : ((k0' + 1) % 2 == 0)
                  · simp [insertAux, findAux, h1, h2]
                    rw [ih ((k0 + 1) / 2) ((k0' + 1) / 2) v .empty (by omega) (by omega)]
                    rw [nat_div2_eq_iff (k0' + 1) (k0 + 1) (by rw [h1, h2]), findAux_empty]; simp
                  · simp [insertAux, findAux, h1, h2, findAux_empty,
                          nat_mod2_ne (k0' + 1) (k0 + 1) (by rw [h1, h2]; decide)]
                  · simp [insertAux, findAux, h1, h2, findAux_empty,
                          nat_mod2_ne (k0' + 1) (k0 + 1) (by rw [h1, h2]; decide)]
                  · simp [insertAux, findAux, h1, h2]
                    rw [ih ((k0 + 1) / 2) ((k0' + 1) / 2) v .empty (by omega) (by omega)]
                    rw [nat_div2_eq_iff (k0' + 1) (k0 + 1) (by rw [h1, h2]), findAux_empty]; simp
          | node cur e o =>
              cases k' with | zero => cases h1 : ((k0 + 1) % 2 == 0) <;> simp [insertAux, findAux, h1] | succ k0' =>
                  cases h1 : ((k0 + 1) % 2 == 0) <;> cases h2 : ((k0' + 1) % 2 == 0)
                  . simp [insertAux, findAux, h1, h2]; rw [ih ((k0 + 1) / 2) ((k0' + 1) / 2) v o (by omega) (by omega)]
                    rw [nat_div2_eq_iff (k0' + 1) (k0 + 1) (by rw [h1, h2])]; simp
                  · simp [insertAux, findAux, h1, h2,
                          nat_mod2_ne (k0' + 1) (k0 + 1) (by rw [h1, h2]; decide)]
                  · simp [insertAux, findAux, h1, h2,
                          nat_mod2_ne (k0' + 1) (k0 + 1) (by rw [h1, h2]; decide)]
                  . simp [insertAux, findAux, h1, h2]; rw [ih ((k0 + 1) / 2) ((k0' + 1) / 2) v e (by omega) (by omega)]
                    rw [nat_div2_eq_iff (k0' + 1) (k0 + 1) (by rw [h1, h2])]; simp

private theorem insertAux_fuel_irrel {α : Type} :
    ∀ (f1 f2 k : Nat) (v : α) (m : NatMap α), k < f1 → k < f2 → insertAux f1 k v m = insertAux f2 k v m := by
  intro f1
  induction f1 with | zero => intro _ k _ _ hk; omega | succ f1 ih =>
      intro f2 k v m hk1 hk2; cases f2 with | zero => omega | succ f2 =>
          cases k with | zero => cases m <;> rfl | succ k0 =>
              cases m with
              | empty =>
                  simp only [insertAux]; split
                  · rw [ih f2 ((k0 + 1) / 2) v .empty (by omega) (by omega)]
                  · rw [ih f2 ((k0 + 1) / 2) v .empty (by omega) (by omega)]
              | node cur e o =>
                  simp only [insertAux]; split
                  · rw [ih f2 ((k0 + 1) / 2) v e (by omega) (by omega)]
                  · rw [ih f2 ((k0 + 1) / 2) v o (by omega) (by omega)]

theorem find?_insert {α : Type} (m : NatMap α) (k k' : Nat) (v : α) :
    (insert k v m).find? k' = if k' == k then some v else m.find? k' := by
  let f := Nat.max k k' + 1
  have h1 : k < f := Nat.lt_succ_of_le (Nat.le_max_left k k')
  have h2 : k' < f := Nat.lt_succ_of_le (Nat.le_max_right k k')
  simp only [insert, find?]
  rw [insertAux_fuel_irrel (k + 1) f k v m (Nat.lt_succ_self k) h1]
  rw [findAux_fuel_irrel (k' + 1) f k' _ (Nat.lt_succ_self k') h2]
  rw [findAux_fuel_irrel (k' + 1) f k' m (Nat.lt_succ_self k') h2]
  exact findAux_insertAux f k k' v m h1 h2

def eraseAux {α : Type} : Nat → Nat → NatMap α → NatMap α
  | _, _, .empty => .empty
  | 0, _, .node _ e o => .node none e o
  | _ + 1, 0, .node _ e o => .node none e o
  | fuel + 1, k + 1, .node cur e o =>
      let n := k + 1
      if n % 2 == 0 then .node cur (eraseAux fuel (n / 2) e) o
      else .node cur e (eraseAux fuel (n / 2) o)

def erase {α : Type} (k : Nat) (m : NatMap α) : NatMap α :=
  eraseAux (k + 1) k m

def mkNode {α : Type} (v : Option α) (e o : NatMap α) : NatMap α :=
  match v, e, o with
  | none, .empty, .empty => .empty
  | _, _, _ => .node v e o

/-- Pruning erase collapsing empty subtrees to `.empty` so trie size stays O(|live keys|). -/
def erasePruneAux {α : Type} : Nat → Nat → NatMap α → NatMap α
  | _, _, .empty => .empty
  | 0, _, .node _ e o => mkNode none e o
  | _ + 1, 0, .node _ e o => mkNode none e o
  | fuel + 1, k + 1, .node cur e o =>
      let n := k + 1
      if n % 2 == 0 then mkNode cur (erasePruneAux fuel (n / 2) e) o
      else mkNode cur e (erasePruneAux fuel (n / 2) o)

def erasePrune {α : Type} (k : Nat) (m : NatMap α) : NatMap α :=
  erasePruneAux (k + 1) k m

/-- O(min(|a|, |b|)) canonical trie intersection keeping only keys mapped to the exact same value in both tries;
    returns `(inter, changedFromA)` so CFG fixpoint worklists NEVER scan unrelated spill slots! -/
def interEq {α : Type} [BEq α] : NatMap α → NatMap α → NatMap α × Bool
  | .empty, _ => (.empty, false)
  | .node _ _ _, .empty => (.empty, true)
  | .node va ea oa, .node vb eb ob =>
      let (v', vc) :=
        match va, vb with
        | none, _ => (none, false)
        | some x, some y => if x == y then (some x, false) else (none, true)
        | some _, none => (none, true)
      let (e', ec) := interEq ea eb
      let (o', oc) := interEq oa ob
      (mkNode v' e' o', vc || ec || oc)

private theorem eraseAux_fuel_irrel {α : Type} :
    ∀ (f1 f2 k : Nat) (m : NatMap α), k < f1 → k < f2 → eraseAux f1 k m = eraseAux f2 k m := by
  intro f1
  induction f1 with | zero => intro _ k _ hk; omega | succ f1 ih =>
      intro f2 k m hk1 hk2; cases f2 with | zero => omega | succ f2 =>
          cases m with | empty => rfl | node cur e o =>
              cases k with | zero => rfl | succ k0 =>
                  simp only [eraseAux]; split
                  · rw [ih f2 ((k0 + 1) / 2) e (by omega) (by omega)]
                  · rw [ih f2 ((k0 + 1) / 2) o (by omega) (by omega)]

private theorem findAux_eraseAux {α : Type} :
    ∀ (f k k' : Nat) (m : NatMap α),
      k < f → k' < f →
      findAux f k' (eraseAux f k m) = if k' == k then none else findAux f k' m := by
  intro f
  induction f with | zero => intro k _ _ hk; omega | succ f ih =>
      intro k k' m hk hk'; cases m with
      | empty => cases k <;> cases k' <;> simp [eraseAux, findAux, findAux_empty] | node cur e o =>
          cases k with | zero => cases k' <;> simp [eraseAux, findAux] | succ k0 =>
              cases k' with | zero => cases h1 : ((k0 + 1) % 2 == 0) <;> simp [eraseAux, findAux, h1] | succ k0' =>
                  cases h1 : ((k0 + 1) % 2 == 0) <;> cases h2 : ((k0' + 1) % 2 == 0)
                  . simp [eraseAux, findAux, h1, h2]; rw [ih ((k0 + 1) / 2) ((k0' + 1) / 2) o (by omega) (by omega)]
                    rw [nat_div2_eq_iff (k0' + 1) (k0 + 1) (by rw [h1, h2])]; simp
                  · simp [eraseAux, findAux, h1, h2,
                          nat_mod2_ne (k0' + 1) (k0 + 1) (by rw [h1, h2]; decide)]
                  · simp [eraseAux, findAux, h1, h2,
                          nat_mod2_ne (k0' + 1) (k0 + 1) (by rw [h1, h2]; decide)]
                  . simp [eraseAux, findAux, h1, h2]; rw [ih ((k0 + 1) / 2) ((k0' + 1) / 2) e (by omega) (by omega)]
                    rw [nat_div2_eq_iff (k0' + 1) (k0 + 1) (by rw [h1, h2])]; simp

theorem find?_erase {α : Type} (m : NatMap α) (k k' : Nat) :
    (erase k m).find? k' = if k' == k then none else m.find? k' := by
  let f := Nat.max k k' + 1
  have h1 : k < f := Nat.lt_succ_of_le (Nat.le_max_left k k')
  have h2 : k' < f := Nat.lt_succ_of_le (Nat.le_max_right k k')
  simp only [erase, find?]
  rw [eraseAux_fuel_irrel (k + 1) f k m (Nat.lt_succ_self k) h1]
  rw [findAux_fuel_irrel (k' + 1) f k' _ (Nat.lt_succ_self k') h2]
  rw [findAux_fuel_irrel (k' + 1) f k' m (Nat.lt_succ_self k') h2]
  exact findAux_eraseAux f k k' m h1 h2

end NatMap

/-- String-keyed balanced map using deterministic FNV-1a bucket hash + collision list. -/
def fnv1aHash (s : String) : Nat :=
  s.toUTF8.foldl (fun h b => ((h ^^^ b.toNat) * 16777619) % 4294967296) 2166136261

structure StrMap (α : Type) where
  buckets : BinTree (List (String × α)) := .empty
  deriving Repr, BEq

namespace StrMap

def insert {α : Type} (m : StrMap α) (k : String) (v : α) : StrMap α :=
  let h := fnv1aHash k
  let cur := (m.buckets.find? h).getD []
  let upd := (k, v) :: cur.filter (fun p => p.1 != k)
  { buckets := m.buckets.insert h upd }

def find? {α : Type} (m : StrMap α) (k : String) : Option α :=
  let h := fnv1aHash k
  match m.buckets.find? h with
  | none => none
  | some ps => (ps.find? (fun p => p.1 == k)).map Prod.snd

def ofList {α : Type} (xs : List (String × α)) : StrMap α :=
  xs.foldl (fun m p => m.insert p.1 p.2) {}

end StrMap

/-- Fuel-indexed merge sort (O(N log N), structurally recursive on Nat for instant Lean kernel `decide` reduction!). -/
def mergeSortedAux {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if le x y then x :: mergeSortedAux le fuel xs (y :: ys)
      else y :: mergeSortedAux le fuel (x :: xs) ys

def mergeSorted {α : Type} (le : α → α → Bool) (xs ys : List α) : List α :=
  mergeSortedAux le (xs.length + ys.length) xs ys

def mergeSortPass {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeSorted le x y :: mergeSortPass le rest

def mergeSortLoop {α : Type} (le : α → α → Bool) : Nat → List (List α) → List α
  | 0, runs => runs.flatten
  | _, [] => []
  | _, [r] => r
  | fuel + 1, runs => mergeSortLoop le fuel (mergeSortPass le runs)

def mergeSort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  mergeSortLoop le (xs.length + 1) (xs.map (fun x => [x]))

/-- Exact two's-complement 64-bit integer arithmetic helpers. -/
def INT64_MIN : Int64 := Int64.ofInt (-9223372036854775808)

def tvAdd64 (a b : Int64) : Int64 := a + b
def tvSub64 (a b : Int64) : Int64 := a - b
def tvMul64 (a b : Int64) : Int64 := a * b
def tvAnd64 (a b : Int64) : Int64 := a &&& b
def tvOr64  (a b : Int64) : Int64 := a ||| b
def tvXor64 (a b : Int64) : Int64 := a ^^^ b

def tvShl64 (a b : Int64) : Int64 :=
  Int64.ofUInt64 (a.toUInt64 <<< (b.toUInt64 &&& 63))

def tvShrU64 (a b : Int64) : Int64 :=
  Int64.ofUInt64 (a.toUInt64 >>> (b.toUInt64 &&& 63))

def tvShrS64 (a b : Int64) : Int64 :=
  a >>> Int64.ofUInt64 (b.toUInt64 &&& 63)

def tvDivS64 (a b : Int64) : Int64 :=
  if b == 0 then 0
  else if a == INT64_MIN && b == (-1) then INT64_MIN
  else Int64.ofInt (a.toInt.tdiv b.toInt)

def tvRemS64 (a b : Int64) : Int64 :=
  if b == 0 then 0
  else if a == INT64_MIN && b == (-1) then 0
  else Int64.ofInt (a.toInt.tmod b.toInt)

def tvEq64  (a b : Int64) : Int64 := if a == b then 1 else 0
def tvNe64  (a b : Int64) : Int64 := if a != b then 1 else 0
def tvLtS64 (a b : Int64) : Int64 := if a.toInt < b.toInt then 1 else 0
def tvLeS64 (a b : Int64) : Int64 := if a.toInt ≤ b.toInt then 1 else 0
def tvGtS64 (a b : Int64) : Int64 := if a.toInt > b.toInt then 1 else 0
def tvGeS64 (a b : Int64) : Int64 := if a.toInt ≥ b.toInt then 1 else 0
def tvLtU64 (a b : Int64) : Int64 := if a.toUInt64 < b.toUInt64 then 1 else 0
def tvLeU64 (a b : Int64) : Int64 := if a.toUInt64 ≤ b.toUInt64 then 1 else 0
def tvGtU64 (a b : Int64) : Int64 := if a.toUInt64 > b.toUInt64 then 1 else 0
def tvGeU64 (a b : Int64) : Int64 := if a.toUInt64 ≥ b.toUInt64 then 1 else 0
def tvSfSet64 (a b : Int64) : Int64 := tvLtS64 (tvSub64 a b) 0
def tvSfClr64 (a b : Int64) : Int64 := tvGeS64 (tvSub64 a b) 0
def tvMulH64 (a b : Int64) : Int64 := Int64.ofInt ((a.toInt * b.toInt).fdiv 18446744073709551616)
def tvZext8 (a : Int64) : Int64 := a &&& 255
def tvZext16 (a : Int64) : Int64 := a &&& 65535
def tvZext32 (a : Int64) : Int64 := a &&& 4294967295
def tvSext32 (a : Int64) : Int64 :=
  let u := a.toUInt64 &&& 4294967295
  if (u &&& 2147483648) != 0 then Int64.ofUInt64 (u ||| 18446744069414584320)
  else Int64.ofUInt64 u
def tvClz64Aux (w : UInt64) : Nat → Nat
  | 0 => 64
  | n + 1 => if ((w >>> UInt64.ofNat n) &&& 1) != 0 then 63 - n else tvClz64Aux w n
def tvClz64 (a : Int64) : Int64 := Int64.ofNat (tvClz64Aux a.toUInt64 64)
def tvSymAddr (s : String) : Int64 := Int64.ofNat (0x400000 + (fnv1aHash s % 0x100000) * 16 + 2)
def tvValBits (a : Int64) : Int64 := tvShrS64 a 3
def tvFixWord (a : Int64) : Int64 := tvShl64 a 3

/-- Trap kinds observable across AIR, MIR, and Wasm32. -/
inductive TrapKind where
  | divByZero
  | intOverflow
  | boundsFail
  | tagFail
  | stackOverflow
  | tcViolation
  | userTrap
  deriving Repr, BEq, DecidableEq

/-- Exact Wasm `i64.div_s` / `i64.rem_s` trapping semantics (INT64_MIN / -1 traps!). -/
def tvWasmDivS64 (a b : Int64) : Except TrapKind Int64 :=
  if b == 0 then .error .divByZero
  else if a == INT64_MIN && b == (-1) then .error .intOverflow
  else .ok (Int64.ofInt (a.toInt.tdiv b.toInt))

def tvWasmRemS64 (a b : Int64) : Except TrapKind Int64 :=
  if b == 0 then .error .divByZero
  else if a == INT64_MIN && b == (-1) then .ok 0
  else .ok (Int64.ofInt (a.toInt.tmod b.toInt))

/-- Distinct Wasm value representation separating `i32` from `i64`. -/
inductive WasmVal where
  | i32 (v : Int32)
  | i64 (v : Int64)
  deriving Repr, BEq, DecidableEq

def WasmVal.toI64? : WasmVal → Option Int64
  | .i64 v => some v
  | .i32 _ => none

def WasmVal.toI32? : WasmVal → Option Int32
  | .i32 v => some v
  | .i64 _ => none

/-- Finite observations produced by terminating/trapping/UB executions. -/
inductive Obs where
  | ret (vals : List Int64) (trace : List Int64)
  | trap (kind : TrapKind) (trace : List Int64)
  | ub
  deriving Repr, BEq, DecidableEq

/-- Full observable behavior including non-vacuous divergence. -/
inductive ExtObs where
  | fin (o : Obs)
  | diverge
  deriving Repr, BEq, DecidableEq

/-- Evaluation step result separating finite termination/trap/UB from fuel exhaustion. -/
inductive EvalRes where
  | done (obs : Obs)
  | timeout
  deriving Repr, BEq, DecidableEq

/-- Pure binary operations shared across AIR, symbolic normalizer, MIR, and Wasm32. -/
inductive PureBinOp where
  | add | sub | mul | mulh | bitAnd | bitOr | bitXor
  | shl | shrU | shrS
  | eq | ne | ltS | leS | gtS | geS | ltU | leU | gtU | geU
  | sfSet | sfClr
  deriving Repr, BEq, DecidableEq

def evalPureBin (op : PureBinOp) (a b : Int64) : Int64 :=
  match op with
  | .add => tvAdd64 a b
  | .sub => tvSub64 a b
  | .mul => tvMul64 a b
  | .mulh => tvMulH64 a b
  | .bitAnd => tvAnd64 a b
  | .bitOr => tvOr64 a b
  | .bitXor => tvXor64 a b
  | .shl => tvShl64 a b
  | .shrU => tvShrU64 a b
  | .shrS => tvShrS64 a b
  | .eq => tvEq64 a b
  | .ne => tvNe64 a b
  | .ltS => tvLtS64 a b
  | .leS => tvLeS64 a b
  | .gtS => tvGtS64 a b
  | .geS => tvGeS64 a b
  | .ltU => tvLtU64 a b
  | .leU => tvLeU64 a b
  | .gtU => tvGtU64 a b
  | .geU => tvGeU64 a b
  | .sfSet => tvSfSet64 a b
  | .sfClr => tvSfClr64 a b

def tvCtz64Aux (u : UInt64) (i : Nat) : Nat → Nat
  | 0 => 64
  | fuel + 1 =>
      if (u &&& (1 <<< UInt64.ofNat i)) != 0 then i
      else tvCtz64Aux u (i + 1) fuel

def tvCtz64 (a : Int64) : Int64 :=
  Int64.ofNat (tvCtz64Aux a.toUInt64 0 64)

def tvPopcnt64Aux (u : UInt64) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 =>
      let b := if (u &&& (1 <<< UInt64.ofNat i)) != 0 then 1 else 0
      tvPopcnt64Aux u (i + 1) (acc + b) fuel

def tvPopcnt64 (a : Int64) : Int64 :=
  Int64.ofNat (tvPopcnt64Aux a.toUInt64 0 0 64)

/-- Pure unary operations. -/
inductive PureUnOp where
  | valBits | fixWord | neg | bitNot | zext8 | zext16 | zext32 | sext32 | clz | ctz | popcnt
  deriving Repr, BEq, DecidableEq

def evalPureUn (op : PureUnOp) (a : Int64) : Int64 :=
  match op with
  | .valBits => tvValBits a
  | .fixWord => tvFixWord a
  | .neg => 0 - a
  | .bitNot => a ^^^ (-1)
  | .zext8 => tvZext8 a
  | .zext16 => tvZext16 a
  | .zext32 => tvZext32 a
  | .sext32 => tvSext32 a
  | .clz => tvClz64 a
  | .ctz => tvCtz64 a
  | .popcnt => tvPopcnt64 a

/-- AIR instructions covering pure ops, memory, runtime helpers, trapping ops, direct calls, ownership/heap, and checks. -/
inductive AirOp where
  | const64 (v : Int64)
  | constSym (sym : String)
  | copy (src : VarId)
  | bin (op : PureBinOp) (a b : VarId)
  | un (op : PureUnOp) (a : VarId)
  | select (c t f : VarId)
  | divS (a b : VarId)
  | remS (a b : VarId)
  | checkBounds (idx len : VarId)
  | checkTag (v : VarId) (tag : Nat)
  | checkSubtag (v : VarId) (subtag : Nat)
  | isTag (v : VarId) (tag : Nat)
  | isSubtag (v : VarId) (subtag : Nat)
  | load (base : VarId) (off : Int64) (width : Nat)
  | loadx (base idx : VarId) (scale off : Int64) (width : Nat)
  | store (base : VarId) (off : Int64) (val : VarId) (width : Nat)
  | call (callee : String) (args : List VarId)
  | callRt (sym : String) (args : List VarId)
  | strByte (s idx : VarId) (slen : Int64)
  | callIndirect (fnVal : VarId) (args : List VarId)
  | rawPtrEq (a b : VarId)
  | printI64 (v : VarId)
  | allocFresh (sz : VarId)
  | reuseInPlace (buf : VarId) (sz : VarId)
  | nop
  deriving Repr, BEq, DecidableEq

structure AirInst where
  dst : VarId
  op : AirOp
  deriving Repr, BEq, DecidableEq

/-- AIR terminators: `.jmp` binds target params on dominating env; `.br` optionally passes edge args. -/
inductive AirTerm where
  | ret (vals : List VarId)
  | jmp (tgt : BlockId) (args : List VarId)
  | br (cond : VarId) (tBlk : BlockId) (fBlk : BlockId) (tArgs : List VarId := []) (fArgs : List VarId := [])
  | tailcall (callee : String) (args : List VarId)
  | trap (kind : TrapKind)
  deriving Repr, BEq, DecidableEq

structure AirBlk where
  blkId : BlockId
  params : List VarId
  insts : List AirInst
  term : AirTerm
  deriving Repr, BEq, DecidableEq

structure AirFn where
  name : String
  params : List VarId
  blks : List AirBlk
  returnsUnique : Bool := false
  deriving Repr, BEq, DecidableEq

structure StaticData where
  label : String
  bytes : List UInt8
  mutable : Bool := false
  deriving Repr, BEq, DecidableEq

structure AirMod where
  funcs : List AirFn
  data : List StaticData := []
  deriving Repr, BEq, DecidableEq

def findFn? (m : AirMod) (name : String) : Option AirFn :=
  m.funcs.find? (fun f => f.name == name)

def findBlk? (f : AirFn) (bid : BlockId) : Option AirBlk :=
  f.blks.find? (fun b => b.blkId == bid)

/-- Direct-only scope predicate over AIR modules (forbids indirect calls, closures, rawPtrEq, and unbound constSym). -/
def opIsDirectOnly : AirOp → Bool
  | .callIndirect _ _ => false
  | .rawPtrEq _ _ => false
  | .constSym _ => false
  | _ => true

def checkDirectOnlyFn (f : AirFn) : Bool :=
  f.blks.all (fun b => b.insts.all (fun ins => opIsDirectOnly ins.op))

def checkDirectOnlyMod (m : AirMod) : Bool :=
  m.funcs.all checkDirectOnlyFn

/-- Environment maps variables to `Option Int64`; unbound variables return `none` -> `.ub`! -/
abbrev AirEnv := VarId → Option Int64

def emptyEnv : AirEnv := fun _ => none

def envSet (env : AirEnv) (v : VarId) (x : Int64) : AirEnv :=
  fun u => if u == v then some x else env u

def envBindList (env : AirEnv) : List VarId → List Int64 → Option AirEnv
  | [], [] => some env
  | p :: ps, v :: vs => envBindList (envSet env p v) ps vs
  | _, _ => none

def evalVars (env : AirEnv) : List VarId → Option (List Int64)
  | [] => some []
  | v :: vs =>
      match env v, evalVars env vs with
      | some x, some xs => some (x :: xs)
      | _, _ => none

/-- Deterministic little-endian byte memory read/write and runtime helper step. -/
def memReadBytes (mem : Int64 → UInt8) (addr : Int64) : Nat → Int64
  | 0 => 0
  | 1 => Int64.ofNat (mem addr).toNat
  | w + 1 =>
      let b0 := Int64.ofNat (mem addr).toNat
      let hi := memReadBytes mem (addr + 1) w
      b0 ||| tvShl64 hi 8

def memWriteBytes (mem : Int64 → UInt8) (addr v : Int64) : Nat → (Int64 → UInt8)
  | 0 => mem
  | w + 1 =>
      let b0 := UInt8.ofNat (v.toUInt64 &&& 255).toNat
      let mem1 : Int64 → UInt8 := fun a => if a == addr then b0 else mem a
      memWriteBytes mem1 (addr + 1) (tvShrU64 v 8) w

def rtCallStepVal (sym : String) (args : List Int64) (seq : Nat) : Int64 :=
  let h0 := Int64.ofNat (fnv1aHash sym + seq * 1315423911)
  args.foldl (fun acc x => (acc ^^^ x) * 1099511628211) h0

structure AirState where
  trace : List Int64 := []
  nextAlloc : Int64 := 4096
  mem : Int64 → UInt8 := fun _ => 0
  rtSeq : Nat := 0

def tvecLenSubtag? : String → Option Nat
  | "rt_b_i32_vec_len" => some 184
  | "rt_b_i64_vec_len" => some 136
  | "rt_b_u8_vec_len"  => some 248
  | _ => none

def isSpecialRtSym (sym : String) : Bool :=
  sym == "rt_b_len" || sym == "rt_b_i64_clz" || (tvecLenSubtag? sym).isSome

def evalRtCallStep (sym : String) (argVals : List Int64) (st : AirState) : Int64 × AirState :=
  match argVals with
  | [v] =>
      if sym == "rt_b_len" then
        if tvAnd64 v 7 == 2 then
          (tvShl64 (memReadBytes st.mem (v + 6) 8) 3, st)
        else (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 })
      else if sym == "rt_b_i64_clz" then
        if tvAnd64 v 7 == 0 then
          (tvShl64 (tvClz64 (tvShrS64 v 3)) 3, st)
        else (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 })
      else
        match tvecLenSubtag? sym with
        | some stCode =>
            if tvAnd64 v 7 == 5 && tvAnd64 (memReadBytes st.mem (v + (-5)) 8) 248 == Int64.ofNat stCode then
              (tvShl64 (memReadBytes st.mem (v + 3) 8) 3, st)
            else (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 })
        | none => (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 })
  | _ => (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 })

private theorem evalRtCallStep_default (sym : String) (argVals : List Int64) (st : AirState)
    (h : isSpecialRtSym sym = false) :
    evalRtCallStep sym argVals st = (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 }) := by
  simp only [isSpecialRtSym, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases argVals with | nil => rfl | cons a tl =>
      cases tl with | cons _ _ => rfl | nil =>
          have hst : tvecLenSubtag? sym = none := by cases ht : tvecLenSubtag? sym <;> simp [ht] at h3 |-
          simp [evalRtCallStep, h1, h2, hst]

private theorem evalRtCallStep_non1 (sym : String) (argVals : List Int64) (st : AirState)
    (h : ∀ v, argVals ≠ [v]) :
    evalRtCallStep sym argVals st = (rtCallStepVal sym argVals st.rtSeq, { st with rtSeq := st.rtSeq + 1 }) := by
  cases argVals with | nil => rfl | cons a tl => cases tl with | nil => exact absurd rfl (h a) | cons _ _ => rfl

/-- Exclusive ownership transition checker for FBIP in-place reuse. -/
def checkExclusiveStep (excl : List VarId) (ins : AirInst) : Option (List VarId) :=
  match ins.op with
  | .allocFresh _ => some (ins.dst :: excl.filter (fun v => v != ins.dst))
  | .reuseInPlace buf _ =>
      if excl.contains buf then
        some (ins.dst :: excl.filter (fun v => v != buf && v != ins.dst))
      else none
  | .copy src =>
      some (excl.filter (fun v => v != src && v != ins.dst))
  | .select _ t f =>
      some (excl.filter (fun v => v != t && v != f && v != ins.dst))
  | .un .valBits a =>
      some (excl.filter (fun v => v != a && v != ins.dst))
  | .un .fixWord a =>
      some (excl.filter (fun v => v != a && v != ins.dst))
  | .call _ args =>
      some (excl.filter (fun v => !args.contains v && v != ins.dst))
  | _ => some (excl.filter (fun v => v != ins.dst))

def checkExclusiveList (excl : List VarId) : List AirInst → Option (List VarId)
  | [] => some excl
  | i :: is =>
      match checkExclusiveStep excl i with
      | none => none
      | some excl' => checkExclusiveList excl' is

-- Operational step semantics for AIR with real direct non-tail `.call` and strict unbound-var UB.
mutual
def evalAirInsts (mod : AirMod) (fn : AirFn) :
    List AirInst → AirTerm → AirEnv → AirState → Nat → EvalRes
  | [], term, env, st, fuel =>
      match term with
      | .ret vs =>
          match evalVars env vs with
          | some vals => .done (.ret vals st.trace)
          | none => .done .ub
      | .jmp tgt args =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match findBlk? fn tgt, evalVars env args with
              | some b, some argVals =>
                  match envBindList env b.params argVals with
                  | some env' => evalAirInsts mod fn b.insts b.term env' st fuel'
                  | none => .done .ub
              | _, _ => .done .ub
      | .br cond tBlk fBlk tArgs fArgs =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match env cond with
              | none => .done .ub
              | some cv =>
                  let tgt := if cv != 0 then tBlk else fBlk
                  let eArgs := if cv != 0 then tArgs else fArgs
                  match findBlk? fn tgt with
                  | some b =>
                      if eArgs.isEmpty then
                        evalAirInsts mod fn b.insts b.term env st fuel'
                      else
                        match evalVars env eArgs >>= envBindList env b.params with
                        | some env' => evalAirInsts mod fn b.insts b.term env' st fuel'
                        | none => .done .ub
                  | none => .done .ub
      | .tailcall callee args =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match evalVars env args with
              | some argVals => evalAirFn mod callee argVals st fuel'
              | none => .done .ub
      | .trap k => .done (.trap k st.trace)
  | ins :: rest, term, env, st, fuel =>
      match ins.op with
      | .const64 c =>
          evalAirInsts mod fn rest term (envSet env ins.dst c) st fuel
      | .constSym sym =>
          evalAirInsts mod fn rest term (envSet env ins.dst (tvSymAddr sym)) st fuel
      | .copy s =>
          match env s with
          | some v => evalAirInsts mod fn rest term (envSet env ins.dst v) st fuel
          | none => .done .ub
      | .bin op a b =>
          match env a, env b with
          | some va, some vb =>
              evalAirInsts mod fn rest term (envSet env ins.dst (evalPureBin op va vb)) st fuel
          | _, _ => .done .ub
      | .un op a =>
          match env a with
          | some va =>
              evalAirInsts mod fn rest term (envSet env ins.dst (evalPureUn op va)) st fuel
          | none => .done .ub
      | .select c t f =>
          match env c, env t, env f with
          | some vc, some vt, some vf =>
              let r := if vc != 0 then vt else vf
              evalAirInsts mod fn rest term (envSet env ins.dst r) st fuel
          | _, _, _ => .done .ub
      | .divS a b =>
          match env a, env b with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.trace)
              else evalAirInsts mod fn rest term (envSet env ins.dst (tvDivS64 va vb)) st fuel
          | _, _ => .done .ub
      | .remS a b =>
          match env a, env b with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.trace)
              else evalAirInsts mod fn rest term (envSet env ins.dst (tvRemS64 va vb)) st fuel
          | _, _ => .done .ub
      | .checkBounds idx len =>
          match env idx, env len with
          | some vi, some vl =>
              if vi.toInt < 0 || vi.toInt ≥ vl.toInt then .done (.trap .boundsFail st.trace)
              else evalAirInsts mod fn rest term (envSet env ins.dst vi) st fuel
          | _, _ => .done .ub
      | .checkTag v tag =>
          match env v with
          | some vv =>
              if (vv.toUInt64 &&& 7).toNat != tag then .done (.trap .tagFail st.trace)
              else evalAirInsts mod fn rest term (envSet env ins.dst vv) st fuel
          | none => .done .ub
      | .checkSubtag v subtag =>
          match env v with
          | some vv =>
              if (vv.toUInt64 &&& 7).toNat != 5 then .done (.trap .tagFail st.trace)
              else
                let hdr := memReadBytes st.mem (vv + (-5)) 8
                if (hdr.toUInt64 &&& 248).toNat != subtag then .done (.trap .tagFail st.trace)
                else evalAirInsts mod fn rest term (envSet env ins.dst vv) st fuel
          | none => .done .ub
      | .isTag v tag =>
          match env v with
          | some vv =>
              let r : Int64 := if (vv.toUInt64 &&& 7).toNat == tag then 1 else 0
              evalAirInsts mod fn rest term (envSet env ins.dst r) st fuel
          | none => .done .ub
      | .isSubtag v subtag =>
          match env v with
          | some vv =>
              let r : Int64 :=
                if (vv.toUInt64 &&& 7).toNat == 5 then
                  let hdr := memReadBytes st.mem (vv + (-5)) 8
                  if (hdr.toUInt64 &&& 248).toNat == subtag then 1 else 0
                else 0
              evalAirInsts mod fn rest term (envSet env ins.dst r) st fuel
          | none => .done .ub
      | .load base off width =>
          match env base with
          | some vb =>
              let rv := memReadBytes st.mem (vb + off) width
              evalAirInsts mod fn rest term (envSet env ins.dst rv) st fuel
          | none => .done .ub
      | .loadx base idx scale off width =>
          match env base, env idx with
          | some vb, some vi =>
              let rv := memReadBytes st.mem (vb + off + tvMul64 vi scale) width
              evalAirInsts mod fn rest term (envSet env ins.dst rv) st fuel
          | _, _ => .done .ub
      | .store base off val width =>
          match env base, env val with
          | some vb, some vv =>
              let mem' := memWriteBytes st.mem (vb + off) vv width
              evalAirInsts mod fn rest term (envSet env ins.dst vv) { st with mem := mem' } fuel
          | _, _ => .done .ub
      | .call callee args =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match evalVars env args with
              | none => .done .ub
              | some argVals =>
                  match evalAirFn mod callee argVals st fuel' with
                  | .timeout => .timeout
                  | .done .ub => .done .ub
                  | .done (.trap k tr) => .done (.trap k tr)
                  | .done (.ret rvs tr') =>
                      match rvs with
                      | [rv] =>
                          evalAirInsts mod fn rest term (envSet env ins.dst rv) { st with trace := tr' } fuel'
                      | _ => .done .ub
      | .callRt sym args =>
          match evalVars env args with
          | none => .done .ub
          | some argVals =>
              let p := evalRtCallStep sym argVals st
              evalAirInsts mod fn rest term (envSet env ins.dst p.1) p.2 fuel
      | .strByte s idx slen =>
          match env s, env idx with
          | some vs, some vidx =>
              let i := tvShrS64 vidx 3
              if i.toUInt64 < slen.toUInt64 then
                let rv := tvShl64 (tvZext8 (memReadBytes st.mem (vs + 14 + i) 1)) 3
                evalAirInsts mod fn rest term (envSet env ins.dst rv) st fuel
              else if (i + slen).toUInt64 < slen.toUInt64 then
                let rv := tvShl64 (tvZext8 (memReadBytes st.mem (vs + 14 + (i + slen)) 1)) 3
                evalAirInsts mod fn rest term (envSet env ins.dst rv) st fuel
              else .done (.trap .boundsFail st.trace)
          | _, _ => .done .ub
      | .callIndirect _ _ => .done .ub
      | .rawPtrEq _ _ => .done .ub
      | .printI64 v =>
          match env v with
          | some vv =>
              evalAirInsts mod fn rest term (envSet env ins.dst vv) { st with trace := st.trace ++ [vv] } fuel
          | none => .done .ub
      | .allocFresh sz =>
          match env sz with
          | some vs =>
              let ptr := st.nextAlloc
              let next := ptr + (if vs.toInt > 0 then vs else 8)
              evalAirInsts mod fn rest term (envSet env ins.dst ptr) { st with nextAlloc := next } fuel
          | none => .done .ub
      | .reuseInPlace buf _ =>
          match env buf with
          | some vb =>
              evalAirInsts mod fn rest term (envSet env ins.dst vb) st fuel
          | none => .done .ub
      | .nop =>
          evalAirInsts mod fn rest term env st fuel

def evalAirFn (mod : AirMod) (fnName : String) (args : List Int64) (st : AirState) (fuel : Nat) : EvalRes :=
  match findFn? mod fnName with
  | none => .done .ub
  | some fn =>
      match fn.blks with
      | [] => .done .ub
      | entry :: _ =>
          match envBindList emptyEnv fn.params args with
          | none => .done .ub
          | some env0 => evalAirInsts mod fn entry.insts entry.term env0 st fuel
end

/-- Non-vacuous AIR behavior predicate separating finite termination/trap/UB from divergence. -/
def AirBehavAt (ast0 : AirState) (mod : AirMod) (fnName : String) (args : List Int64) : ExtObs → Prop
  | .fin o => ∃ fuel, evalAirFn mod fnName args ast0 fuel = .done o
  | .diverge => ∀ fuel, evalAirFn mod fnName args ast0 fuel = .timeout

def AirBehav (mod : AirMod) (fnName : String) (args : List Int64) : ExtObs → Prop :=
  AirBehavAt {} mod fnName args

/-- Observation refinement relation between target observation and source observation. -/
def ObsRefines (tgt src : ExtObs) : Prop :=
  match src, tgt with
  | .fin .ub, _ => True
  | .fin (.ret v1 tr1), .fin (.ret v2 tr2) => v1 = v2 ∧ tr1 = tr2
  | .fin (.trap k1 tr1), .fin (.trap k2 tr2) => k1 = k2 ∧ tr1 = tr2
  | .diverge, .diverge => True
  | _, _ => False

/-- Module-level AIR-H to AIR-L refinement predicate. -/
def RefinesModH2L (srcMod optMod : AirMod) : Prop :=
  ∀ fnName args tgtObs,
    (∃ f, findFn? srcMod fnName = some f) →
    ¬ AirBehav srcMod fnName args (.fin .ub) →
    AirBehav optMod fnName args tgtObs →
    ∃ srcObs, AirBehav srcMod fnName args srcObs ∧ ObsRefines tgtObs srcObs

/-- Deterministic fuel monotonicity helper: a finite result never becomes timeout at larger fuel. -/
theorem evalAir_mono_aux :
    ∀ fuel,
      (∀ mod fn insts term env st o fuel',
        fuel ≤ fuel' →
        evalAirInsts mod fn insts term env st fuel = .done o →
        evalAirInsts mod fn insts term env st fuel' = .done o) ∧
      (∀ mod fnName args st o fuel',
        fuel ≤ fuel' →
        evalAirFn mod fnName args st fuel = .done o →
        evalAirFn mod fnName args st fuel' = .done o) := by
  intro fuel
  induction fuel using Nat.strongRecOn with | ind F ihF =>
      have hInst : forall mod fn insts term env st o fuel',
          F <= fuel' ->
          evalAirInsts mod fn insts term env st F = .done o ->
          evalAirInsts mod fn insts term env st fuel' = .done o := by
        intro mod fn insts
        induction insts with
        | nil =>
            intro term env st o fuel' hle h; rcases F with _ | f
            . cases term <;> simp only [evalAirInsts] at h |- <;> first | exact h | cases h
            cases ihF f (Nat.lt_succ_self f); rename_i ihInst ihFn; cases fuel' with | zero => omega | succ f' =>
                have hle' : f <= f' := Nat.le_of_succ_le_succ hle; cases term with
                | ret vs => simpa [evalAirInsts] using h | jmp tgt args =>
                    simp only [evalAirInsts] at h ⊢
                    cases hb : findBlk? fn tgt <;> cases ha : evalVars env args <;> simp only [hb, ha] at h ⊢
                    all_goals try exact h
                    cases he : envBindList env _ _ <;> simp only [he] at h ⊢
                    · exact h
                    · exact ihInst mod fn _ _ _ st o f' hle' h
                | br c tb fb tArgs fArgs =>
                    simp only [evalAirInsts] at h |-; cases hc : env c with
                    | none => simp only [hc] at h |-; exact h | some cv =>
                        simp only [hc] at h ⊢
                        cases hnz : (cv != 0) <;> simp only [hnz, ite_true, Bool.false_eq_true, ite_false] at h ⊢
                        · cases hb : findBlk? fn fb <;> simp only [hb] at h ⊢
                          · exact h
                          · cases he : fArgs.isEmpty <;> simp only [he, ite_true, Bool.false_eq_true, ite_false] at h ⊢
                            · cases hbd : (evalVars env fArgs >>= envBindList env _) <;> simp only [hbd] at h ⊢
                              · exact h
                              · exact ihInst mod fn _ _ _ st o f' hle' h
                            · exact ihInst mod fn _ _ env st o f' hle' h
                        · cases hb : findBlk? fn tb <;> simp only [hb] at h ⊢
                          · exact h
                          · cases he : tArgs.isEmpty <;> simp only [he, ite_true, Bool.false_eq_true, ite_false] at h ⊢
                            · cases hbd : (evalVars env tArgs >>= envBindList env _) <;> simp only [hbd] at h ⊢
                              · exact h
                              · exact ihInst mod fn _ _ _ st o f' hle' h
                            · exact ihInst mod fn _ _ env st o f' hle' h
                | tailcall callee args =>
                    simp only [evalAirInsts] at h |-; cases ha : evalVars env args <;> simp only [ha] at h |-
                    · exact h
                    · exact ihFn mod callee _ st o f' hle' h
                | trap k => simpa [evalAirInsts] using h
        | cons ins rest ih =>
            intro term env st o fuel' hle h; cases hop : ins.op with
            | const64 c => simp only [evalAirInsts, hop] at h |-; exact ih term _ st o fuel' hle h
            | constSym sym => simp only [evalAirInsts, hop] at h |-; exact ih term _ st o fuel' hle h
            | copy s =>
                simp only [evalAirInsts, hop] at h |-; cases hs : env s with
                | none => rw [hs] at h; exact h | some v => rw [hs] at h; exact ih term _ st o fuel' hle h
            | bin op a b =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env a <;> cases hb : env b <;> simp only [ha, hb] at h ⊢
                all_goals first | exact h | exact ih term _ st o fuel' hle h
            | un op a =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env a with
                | none => rw [ha] at h; exact h | some va => rw [ha] at h; exact ih term _ st o fuel' hle h
            | select c t f0 =>
                simp only [evalAirInsts, hop] at h ⊢
                cases hc : env c <;> cases ht : env t <;> cases hf : env f0 <;> simp only [hc, ht, hf] at h ⊢
                all_goals first | exact h | exact ih term _ st o fuel' hle h
            | divS a b =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env a <;> cases hb : env b <;> simp only [ha, hb] at h |-; all_goals try exact h
                split at h <;> split <;> try contradiction
                · exact h
                · exact ih term _ st o fuel' hle h
            | remS a b =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env a <;> cases hb : env b <;> simp only [ha, hb] at h |-; all_goals try exact h
                split at h <;> split <;> try contradiction
                · exact h
                · exact ih term _ st o fuel' hle h
            | checkBounds idx len =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env idx <;> cases hb : env len <;> simp only [ha, hb] at h |-; all_goals try exact h
                split at h <;> split <;> try contradiction
                · exact h
                · exact ih term _ st o fuel' hle h
            | checkTag v tag =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env v <;> simp only [ha] at h |-
                · exact h
                · split at h <;> split <;> try contradiction
                  · exact h
                  · exact ih term _ st o fuel' hle h
            | checkSubtag v subtag =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env v <;> simp only [ha] at h |-
                · exact h
                · split at h <;> split <;> try contradiction
                  · exact h
                  · split at h <;> split <;> try contradiction
                    · exact h
                    · exact ih term _ st o fuel' hle h
            | isTag v tag =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env v <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ st o fuel' hle h
            | isSubtag v subtag =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env v <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ st o fuel' hle h
            | load base off width =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env base <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ st o fuel' hle h
            | loadx base idx scale off width =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env base <;> cases hb : env idx <;> simp only [ha, hb] at h ⊢
                all_goals first | exact h | exact ih term _ st o fuel' hle h
            | store base off val width =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env base <;> cases hb : env val <;> simp only [ha, hb] at h ⊢
                all_goals first | exact h | exact ih term _ _ o fuel' hle h
            | call callee args =>
                rcases F with _ | f
                . simp only [evalAirInsts, hop] at h; contradiction
                cases ihF f (Nat.lt_succ_self f); rename_i ihInst ihFn; cases fuel' with | zero => omega | succ f' =>
                    have hle' : f <= f' := Nat.le_of_succ_le_succ hle; simp only [evalAirInsts, hop] at h |-
                    cases ha : evalVars env args with | none => simp only [ha] at h |-; exact h | some argVals =>
                        simp only [ha] at h |-; cases hcall : evalAirFn mod callee argVals st f with
                        | timeout => simp only [hcall] at h; contradiction | done co =>
                            simp only [hcall] at h; have hcall' := ihFn mod callee argVals st co f' hle' hcall
                            simp only [hcall']; cases co with
                            | ub => exact h | trap k tr => exact h
                            | ret rvs tr' =>
                                cases rvs with | nil => exact h | cons rv rtail =>
                                    cases rtail with
                                    | nil => exact ihInst mod fn rest term _ _ o f' hle' h | cons _ _ => exact h
            | callIndirect fnVal args => simp only [evalAirInsts, hop] at h |-; exact h
            | callRt sym args =>
                simp only [evalAirInsts, hop] at h |-; cases ha : evalVars env args <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ _ o fuel' hle h
            | strByte s idx slen =>
                simp only [evalAirInsts, hop] at h ⊢
                cases ha : env s <;> cases hb : env idx <;> simp only [ha, hb] at h |-; all_goals try exact h
                split at h <;> split <;> try contradiction
                · exact ih term _ st o fuel' hle h
                · split at h <;> split <;> try contradiction
                  · exact ih term _ st o fuel' hle h
                  · exact h
            | rawPtrEq a b => simp only [evalAirInsts, hop] at h |-; exact h
            | printI64 v =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env v with
                | none => rw [ha] at h; exact h | some vv => rw [ha] at h; exact ih term _ _ o fuel' hle h
            | allocFresh sz =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env sz with
                | none => rw [ha] at h; exact h | some vs => rw [ha] at h; exact ih term _ _ o fuel' hle h
            | reuseInPlace buf sz =>
                simp only [evalAirInsts, hop] at h |-; cases ha : env buf with
                | none => rw [ha] at h; exact h | some vb => rw [ha] at h; exact ih term _ st o fuel' hle h
            | nop => simp only [evalAirInsts, hop] at h |-; exact ih term env st o fuel' hle h
      refine (.intro hInst ?_); intro mod fnName args st o fuel' hle h
      simp only [evalAirFn] at h |-; cases hfn : findFn? mod fnName with
      | none => simp only [hfn] at h |-; exact h | some fn =>
          simp only [hfn] at h |-; cases hblks : fn.blks with
          | nil => simp only [hblks] at h |-; exact h | cons entry rest =>
              simp only [hblks] at h |-; cases hbind : envBindList emptyEnv fn.params args with
              | none => simp only [hbind] at h ⊢; exact h
              | some env0 => simp only [hbind] at h ⊢; exact hInst mod fn entry.insts entry.term env0 st o fuel' hle h

theorem evalAirFn_mono (mod : AirMod) (fnName : String) (args : List Int64) (st : AirState)
    (o : Obs) (f1 f2 : Nat) (hle : f1 ≤ f2)
    (h : evalAirFn mod fnName args st f1 = .done o) :
    evalAirFn mod fnName args st f2 = .done o :=
  (evalAir_mono_aux f1).2 mod fnName args st o f2 hle h

/-- Every AIR execution produces at most one observable outcome (`ExtObs` determinism). -/
theorem airBehav_det (mod : AirMod) (fnName : String) (args : List Int64) (e1 e2 : ExtObs)
    (h1 : AirBehav mod fnName args e1) (h2 : AirBehav mod fnName args e2) : e1 = e2 := by
  cases e1 with
  | fin o1 =>
      cases e2 with
      | fin o2 =>
          cases h1; rename_i f1 hf1; cases h2; rename_i f2 hf2
          let fm := Nat.max f1 f2; have hm1 := evalAirFn_mono mod fnName args {} o1 f1 fm (Nat.le_max_left f1 f2) hf1
          have hm2 := evalAirFn_mono mod fnName args {} o2 f2 fm (Nat.le_max_right f1 f2) hf2; rw [hm1] at hm2
          cases hm2; rfl
      | diverge => cases h1; rename_i f1 hf1; have hf2 := h2 f1; rw [hf1] at hf2; contradiction
  | diverge =>
      cases e2 with
      | fin o2 => cases h2; rename_i f2 hf2; have hf1 := h1 f2; rw [hf2] at hf1; contradiction | diverge => rfl

/-- Core semantic soundness lemmas required across all stages. -/
theorem obsRel_excludes_ub (src : ExtObs) (hNotUb : src ≠ .fin .ub) :
    ¬ ObsRefines (.fin .ub) src := by
  cases src with | diverge => intro h; exact h | fin o =>
      cases o with
      | ub => exact absurd rfl hNotUb | ret _ _ => intro h; exact h
      | trap _ _ => intro h; exact h

theorem obsRel_trap_kind_eq (k1 k2 : TrapKind) (tr1 tr2 : List Int64)
    (h : ObsRefines (.fin (.trap k2 tr2)) (.fin (.trap k1 tr1))) :
    k1 = k2 ∧ tr1 = tr2 := h

theorem obsRel_ret_not_diverge (vs tr : List Int64) :
    ¬ ObsRefines .diverge (.fin (.ret vs tr)) := by
  intro h; exact h

theorem obsRel_diverge_not_ret (vs tr : List Int64) :
    ¬ ObsRefines (.fin (.ret vs tr)) .diverge := by
  intro h; exact h

theorem obsRefines_trans (o3 o2 o1 : ExtObs)
    (hNotUb2 : o2 ≠ .fin .ub)
    (h32 : ObsRefines o3 o2) (h21 : ObsRefines o2 o1) :
    ObsRefines o3 o1 := by
  cases o1 with
  | diverge => cases o2 with | diverge => exact h32 | fin _ => exact False.elim h21
  | fin s1 =>
      cases s1 with
      | ub => trivial | ret v1 tr1 =>
          cases o2 with | diverge => exact False.elim h21 | fin s2 =>
              cases s2 with
              | ub => exact absurd rfl hNotUb2 | trap _ _ => exact False.elim h21
              | ret v2 tr2 =>
                  cases o3 with | diverge => exact False.elim h32 | fin s3 =>
                      cases s3 with
                      | ub => exact False.elim h32 | trap _ _ => exact False.elim h32
                      | ret v3 tr3 => exact (.intro (h21.1.trans h32.1) (h21.2.trans h32.2))
      | trap k1 tr1 =>
          cases o2 with | diverge => exact False.elim h21 | fin s2 =>
              cases s2 with
              | ub => exact absurd rfl hNotUb2 | ret _ _ => exact False.elim h21
              | trap k2 tr2 =>
                  cases o3 with | diverge => exact False.elim h32 | fin s3 =>
                      cases s3 with
                      | ub => exact False.elim h32 | ret _ _ => exact False.elim h32
                      | trap k3 tr3 => exact (.intro (h21.1.trans h32.1) (h21.2.trans h32.2))

/-- Legal schedule existence: every AIR invocation deterministically either finishes or diverges. -/
theorem legal_sched_exists (mod : AirMod) (fnName : String) (args : List Int64) :
    ∃ ext : ExtObs, AirBehav mod fnName args ext := by
  by_cases h : ∃ fuel o, evalAirFn mod fnName args {} fuel = .done o
  . cases h; rename_i fuel hpat1; cases hpat1; rename_i o ho; exact (.intro (.fin o) (.intro fuel ho))
  . refine (.intro .diverge ?_); intro fuel; cases hr : evalAirFn mod fnName args {} fuel with
    | timeout => rfl | done o => exact False.elim (h (.intro fuel (.intro o hr)))

/-- Exact characterization of exclusive ownership reuse step. -/
theorem checkExclusive_iff (excl : List VarId) (dst buf sz : VarId) :
    (checkExclusiveStep excl { dst := dst, op := .reuseInPlace buf sz }).isSome = true ↔
    excl.contains buf = true := by
  simp only [checkExclusiveStep]
  cases h : excl.contains buf <;> simp

/-- Exact Wasm `i64.div_s` overflow trap theorem (`INT64_MIN / -1` traps with `.intOverflow`). -/
theorem wasm_div_s_min_neg1_traps :
    tvWasmDivS64 INT64_MIN (-1) = .error .intOverflow := rfl

/-- Symbolic expression over block-entry parameter slots and effect results. -/
inductive SymExpr where
  | slot (idx : Nat)
  | const (c : Int64)
  | bin (op : PureBinOp) (a b : SymExpr)
  | un (op : PureUnOp) (a : SymExpr)
  | select (c t f : SymExpr)
  | eff (stepIdx : Nat)
  deriving Repr, BEq, DecidableEq

def pureUnTag : PureUnOp → Nat | .neg => 0 | .bitNot => 1 | .zext8 => 2 | .zext32 => 3 | .valBits => 4 | .fixWord => 5 | .zext16 => 6 | .sext32 => 7 | .clz => 8 | .ctz => 9 | .popcnt => 10
def pureBinTag : PureBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .mulh => 3 | .bitAnd => 4 | .bitOr => 5 | .bitXor => 6
  | .shl => 7 | .shrU => 8 | .shrS => 9 | .eq => 10 | .ne => 11 | .ltS => 12 | .leS => 13
  | .gtS => 14 | .geS => 15 | .ltU => 16 | .leU => 17 | .gtU => 18 | .geU => 19
  | .sfSet => 20 | .sfClr => 21

def symTag : SymExpr → Nat
  | .const _ => 0 | .slot _ => 1 | .eff _ => 2 | .un _ _ => 3 | .bin _ _ _ => 4 | .select _ _ _ => 5

/-- O(1) non-recursive root key (zero exponential DAG blowup in Lean kernel `decide`!). -/
def symRootKey : SymExpr → Nat
  | .const c => 1 + (c.toUInt64.toNat % 65536) * 8
  | .slot i => 2 + i * 8
  | .eff i => 3 + i * 8
  | .un op _ => 4 + pureUnTag op * 8
  | .bin op _ _ => 5 + pureBinTag op * 8
  | .select _ _ _ => 6

/-- Strictly O(1) 2-level key (max 3 node reads; zero exponential blowup on deep shared crypto DAGs!). -/
def symKey : SymExpr → Nat
  | .const c => 1 + (c.toUInt64.toNat % 65536) * 8
  | .slot i => 2 + i * 8
  | .eff i => 3 + i * 8
  | .un op a => 4 + ((pureUnTag op + 1 + symRootKey a * 13) % 65536) * 8
  | .bin op a b => 5 + ((pureBinTag op + 1 + symRootKey a * 17 + symRootKey b * 31) % 65536) * 8
  | .select c t f => 6 + ((symRootKey c + symRootKey t * 17 + symRootKey f * 37) % 65536) * 8

def isCommutative : PureBinOp → Bool
  | .add | .mul | .bitAnd | .bitOr | .bitXor | .eq | .ne => true
  | _ => false

/-- Evaluate a symbolic expression given entry slot values and effect step results. -/
def evalSym (slots : Nat → Option Int64) (effs : Nat → Option Int64) : SymExpr → Option Int64
  | .slot i => slots i
  | .const c => some c
  | .eff i => effs i
  | .un op a => (evalSym slots effs a).map (evalPureUn op)
  | .bin op a b =>
      match evalSym slots effs a, evalSym slots effs b with
      | some va, some vb => some (evalPureBin op va vb)
      | _, _ => none
  | .select c t f =>
      match evalSym slots effs c, evalSym slots effs t, evalSym slots effs f with
      | some vc, some vt, some vf => some (if vc != 0 then vt else vf)
      | _, _, _ => none

/-- Non-recursive canonicalization for multiplying by a constant `c`. -/
def normMulConstFlat (c : Int64) (u : SymExpr) : SymExpr :=
  if c == 1 then u
  else if symKey u < symKey (.const c) then .bin .mul u (.const c)
  else .bin .mul (.const c) u

def normMulConst (c : Int64) (e : SymExpr) : SymExpr :=
  match e with
  | .const ce => .const (tvMul64 c ce)
  | .bin .mul (.const ce) u => normMulConstFlat (tvMul64 c ce) u
  | .bin .mul u (.const ce) => normMulConstFlat (tvMul64 c ce) u
  | _ => normMulConstFlat c e

/-- Non-overlapping per-op symbolic normalizers (fast compilation & tiny 6-line soundness proofs). -/
def normAddConst (c : Int64) (u : SymExpr) : SymExpr :=
  if c == 0 then u
  else if symKey (.const c) < symKey u then .bin .add (.const c) u else .bin .add u (.const c)

def normAddMulR (x y : SymExpr) : SymExpr :=
  match y with
  | .bin .mul (.const k) u => if decide (u = x) then normMulConst (tvAdd64 k 1) u else .bin .add x y
  | .bin .mul u (.const k) => if decide (u = x) then normMulConst (tvAdd64 k 1) u else .bin .add x y
  | _ => .bin .add x y

def normAddMulFactor (x y : SymExpr) : SymExpr :=
  match x with
  | .bin .mul (.const k) u => if decide (u = y) then normMulConst (tvAdd64 k 1) u else .bin .add x y
  | .bin .mul u (.const k) => if decide (u = y) then normMulConst (tvAdd64 k 1) u else .bin .add x y
  | _ => normAddMulR x y

def normAdd (x y : SymExpr) : SymExpr :=
  match x with
  | .const c =>
      if c == 0 then y
      else match y with
        | .bin .add u (.const c2) => normAddConst (tvAdd64 c c2) u
        | .bin .add (.const c2) u => normAddConst (tvAdd64 c c2) u
        | _ => .bin .add (.const c) y
  | .bin .add u (.const c1) =>
      match y with
      | .const c2 => normAddConst (tvAdd64 c1 c2) u
      | _ => normAddMulFactor x y
  | .bin .add (.const c1) u =>
      match y with
      | .const c2 => normAddConst (tvAdd64 c1 c2) u
      | _ => normAddMulFactor x y
  | _ =>
      match y with
      | .const c => if c == 0 then x else .bin .add x (.const c)
      | _ => normAddMulFactor x y

def normSub (x y : SymExpr) : SymExpr :=
  match y with
  | .const c =>
      if c == 0 then x
      else
        let nc : SymExpr := .const (0 - c)
        if symKey nc < symKey x then .bin .add nc x else .bin .add x nc
  | _ =>
      match x with
      | .const c => if c == 0 then .un .neg y else .bin .sub x y
      | .bin .mul (.const k) u =>
          if decide (u = y) then normMulConst (tvSub64 k 1) u else .bin .sub x y
      | .bin .mul u (.const k) =>
          if decide (u = y) then normMulConst (tvSub64 k 1) u else .bin .sub x y
      | _ => .bin .sub x y

def normMul (x y : SymExpr) : SymExpr :=
  match x with
  | .const c => if c == 1 then y else .bin .mul (.const c) y
  | _ => match y with
    | .const c => if c == 1 then x else .bin .mul x (.const c)
    | _ => .bin .mul x y

def normBitOr (x y : SymExpr) : SymExpr :=
  match x with
  | .const c => if c == 0 then y else .bin .bitOr (.const c) y
  | _ => match y with
    | .const c => if c == 0 then x else .bin .bitOr x (.const c)
    | _ => .bin .bitOr x y

def normBitXor (x y : SymExpr) : SymExpr :=
  match x with
  | .const c =>
      if c == 0 then y
      else match y with
        | .bin .bitXor u (.const c2) => if c == c2 then u else .bin .bitXor (.const c) y
        | .bin .bitXor (.const c2) u => if c == c2 then u else .bin .bitXor (.const c) y
        | _ => .bin .bitXor (.const c) y
  | _ => match y with
    | .const c =>
        if c == 0 then x
        else match x with
          | .bin .bitXor u (.const c2) => if c == c2 then u else .bin .bitXor x (.const c)
          | .bin .bitXor (.const c2) u => if c == c2 then u else .bin .bitXor x (.const c)
          | _ => .bin .bitXor x (.const c)
    | _ => .bin .bitXor x y

/-- Deterministic structural tie-breaker for `symKey` collisions (ensures canonical commutative normal form!). -/
def symLt : SymExpr → SymExpr → Bool
  | .const a, .const b => a.toUInt64.toNat < b.toUInt64.toNat
  | .slot i, .slot j => i < j
  | .eff i, .eff j => i < j
  | .un op1 a1, .un op2 a2 =>
      let t1 := pureUnTag op1; let t2 := pureUnTag op2
      t1 < t2 || (t1 == t2 && symLt a1 a2)
  | .bin op1 a1 b1, .bin op2 a2 b2 =>
      let t1 := pureBinTag op1; let t2 := pureBinTag op2
      t1 < t2 || (t1 == t2 && (symLt a1 a2 || (a1 == a2 && symLt b1 b2)))
  | .select c1 t1 f1, .select c2 t2 f2 =>
      symLt c1 c2 || (c1 == c2 && (symLt t1 t2 || (t1 == t2 && symLt f1 f2)))
  | a, b => symTag a < symTag b

def normBitAndConst (c : Int64) (u : SymExpr) : SymExpr :=
  if c == (-1) then u
  else if symKey (.const c) < symKey u then .bin .bitAnd (.const c) u else .bin .bitAnd u (.const c)

def normBitAnd (x y : SymExpr) : SymExpr :=
  if decide (x = y) then x
  else match x, y with
  | .const c, _ =>
      if c == (-1) then y
      else match y with
        | .bin .bitAnd u (.const c2) => normBitAndConst (tvAnd64 c c2) u
        | .bin .bitAnd (.const c2) u => normBitAndConst (tvAnd64 c c2) u
        | .un .zext32 u => if tvAnd64 c 4294967295 == c then normBitAndConst c u else .bin .bitAnd (.const c) y
        | _ => .bin .bitAnd (.const c) y
  | _, .const c =>
      if c == (-1) then x
      else match x with
        | .bin .bitAnd u (.const c2) => normBitAndConst (tvAnd64 c2 c) u
        | .bin .bitAnd (.const c2) u => normBitAndConst (tvAnd64 c2 c) u
        | .un .zext32 u => if tvAnd64 c 4294967295 == c then normBitAndConst c u else .bin .bitAnd x (.const c)
        | _ => .bin .bitAnd x (.const c)
  | _, _ => .bin .bitAnd x y

private def extractAddConst? : SymExpr → Option (SymExpr × Int64)
  | .bin .add u (.const c) => some (u, c)
  | .bin .add (.const c) u => some (u, c)
  | _ => none

private def extractAddAnd7? : SymExpr → Option (SymExpr × Int64)
  | .bin .bitAnd (.const k) inner => if k == 7 then extractAddConst? inner else none
  | .bin .bitAnd inner (.const k) => if k == 7 then extractAddConst? inner else none
  | _ => none

private def ordCommBin (op : PureBinOp) (a b : SymExpr) : SymExpr :=
  let ka := symKey a; let kb := symKey b
  if kb < ka || (kb == ka && symLt b a) then .bin op b a else .bin op a b

def normEqTag (op : PureBinOp) (x y : SymExpr) : SymExpr :=
  match x, y with
  | .const z, rhs =>
      if z == 0 then
        match extractAddAnd7? rhs with
        | some (u, c) => ordCommBin op (normBitAndConst 7 u) (.const (tvAnd64 (0 - c) 7))
        | none => .bin op (.const z) rhs
      else .bin op (.const z) rhs
  | lhs, .const z =>
      if z == 0 then
        match extractAddAnd7? lhs with
        | some (u, c) => ordCommBin op (normBitAndConst 7 u) (.const (tvAnd64 (0 - c) 7))
        | none => .bin op lhs (.const z)
      else .bin op lhs (.const z)
  | _, _ => .bin op x y

def normShl (x y : SymExpr) : SymExpr :=
  match y with
  | .const sh =>
      let k := sh.toUInt64 &&& 63
      if k == 0 then x else normMulConst (Int64.ofUInt64 (1 <<< k)) x
  | _ => .bin .shl x y

def normShrU (x y : SymExpr) : SymExpr :=
  match y with
  | .const sh => if (sh.toUInt64 &&& 63) == 0 then x else .bin .shrU x (.const sh)
  | _ => .bin .shrU x y

def normShrS (x y : SymExpr) : SymExpr :=
  match y with
  | .const sh => if (sh.toUInt64 &&& 63) == 0 then x else .bin .shrS x (.const sh)
  | _ => .bin .shrS x y

def normBinCore (op : PureBinOp) (x y : SymExpr) : SymExpr :=
  match op with
  | .add => normAdd x y
  | .sub => normSub x y
  | .mul => normMul x y
  | .bitOr => normBitOr x y
  | .bitXor => normBitXor x y
  | .bitAnd => normBitAnd x y
  | .shl => normShl x y
  | .shrU => normShrU x y
  | .shrS => normShrS x y
  | .eq => normEqTag .eq x y
  | .ne => normEqTag .ne x y
  | .sfSet => match y with | .const c => if c == 0 then .bin .ltS x (.const 0) else .bin .sfSet x (.const c) | _ => .bin .sfSet x y
  | .sfClr => match y with | .const c => if c == 0 then .bin .geS x (.const 0) else .bin .sfClr x (.const c) | _ => .bin .sfClr x y
  | _ => .bin op x y

/-- Sound algebraic normalizer on symbolic expressions (non-recursive). -/
def normBin (op : PureBinOp) (a b : SymExpr) : SymExpr :=
  match a, b with
  | .const ca, .const cb => .const (evalPureBin op ca cb)
  | _, _ =>
      let ka := symKey a; let kb := symKey b
      if isCommutative op && (kb < ka || (kb == ka && symLt b a)) then normBinCore op b a
      else normBinCore op a b

def normUn (op : PureUnOp) (a : SymExpr) : SymExpr :=
  match a with
  | .const c => .const (evalPureUn op c)
  | _ => .un op a

theorem evalPureBin_comm (op : PureBinOp) (h : isCommutative op = true) (x y : Int64) :
    evalPureBin op y x = evalPureBin op x y := by
  cases op <;> simp [isCommutative] at h
  · exact Int64.add_comm y x
  · exact Int64.mul_comm y x
  · exact Int64.toBitVec_inj.mp (by simp [evalPureBin, tvAnd64, BitVec.and_comm])
  · exact Int64.toBitVec_inj.mp (by simp [evalPureBin, tvOr64, BitVec.or_comm])
  · exact Int64.toBitVec_inj.mp (by simp [evalPureBin, tvXor64, BitVec.xor_comm])
  . simp only [evalPureBin, tvEq64, BEq.beq]; by_cases hxy : y = x
    · subst hxy; rfl
    · have hyx : x ≠ y := Ne.symm hxy; simp [hxy, hyx]
  . simp only [evalPureBin, tvNe64, bne, BEq.beq]; by_cases hxy : y = x
    · subst hxy; rfl
    · have hyx : x ≠ y := Ne.symm hxy; simp [hxy, hyx]

theorem tvShl_eq_mul_pow2 (x sh : Int64) :
    tvShl64 x sh = tvMul64 (Int64.ofUInt64 (1 <<< (sh.toUInt64 &&& 63))) x := by
  simp only [tvShl64, tvMul64]
  apply Int64.toBitVec_inj.mp
  have hlt : (sh.toUInt64 &&& 63).toNat < 64 := by
    have := Nat.and_two_pow_sub_one_eq_mod sh.toUInt64.toNat 6; change (sh.toUInt64.toNat &&& 63) < 64
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, this]; exact Nat.mod_lt _ (by decide)
  change (x.toBitVec <<< ((sh.toUInt64 &&& 63).toNat % 64)) =
         (1#64 <<< ((sh.toUInt64 &&& 63).toNat % 64)) * x.toBitVec
  rw [Nat.mod_eq_of_lt hlt, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
      BitVec.one_mul, BitVec.mul_comm]

theorem tvShl2_sub_eq_mul3 (x : Int64) :
    tvSub64 (tvShl64 x 2) x = tvMul64 3 x := by
  simp only [tvSub64, tvShl64, tvMul64]
  apply Int64.toBitVec_inj.mp
  change (x.toBitVec <<< 2) - x.toBitVec = 3#64 * x.toBitVec
  rw [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega

theorem tvShl3_add_eq_mul9 (x : Int64) :
    tvAdd64 (tvShl64 x 3) x = tvMul64 9 x := by
  simp only [tvAdd64, tvShl64, tvMul64]
  apply Int64.toBitVec_inj.mp
  change (x.toBitVec <<< 3) + x.toBitVec = 9#64 * x.toBitVec
  rw [BitVec.shiftLeft_eq_mul_twoPow]; bv_omega

theorem tvShl0_id (x sh : Int64) (h : (sh.toUInt64 &&& 63) = 0) : tvShl64 x sh = x := by
  simp only [tvShl64, h]; apply Int64.toBitVec_inj.mp; simp

theorem tvShrU0_id (x sh : Int64) (h : (sh.toUInt64 &&& 63) = 0) : tvShrU64 x sh = x := by
  simp only [tvShrU64, h]; apply Int64.toBitVec_inj.mp; simp

theorem tvShrS0_id (x sh : Int64) (h : (sh.toUInt64 &&& 63) = 0) : tvShrS64 x sh = x := by
  simp only [tvShrS64, h]; apply Int64.toBitVec_inj.mp; change x.toBitVec.sshiftRight 0 = x.toBitVec; simp

theorem fixWord_tag_zero (v : Int64) : ((tvFixWord v).toUInt64 &&& 7).toNat = 0 := by
  simp only [tvFixWord, tvShl64]; change ((v.toBitVec <<< 3) &&& 7#64).toNat = 0
  have h : (v.toBitVec <<< 3) &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hmul : (v.toBitVec.toNat <<< 3) % 2^64 % 8 = 0 := by rw [Nat.shiftLeft_eq]; omega
    exact Nat.and_two_pow_sub_one_eq_mod _ 3 |>.trans (by simpa using hmul)
  rw [h]; rfl

theorem evalSym_normUn (slots effs : Nat → Option Int64) (op : PureUnOp) (a : SymExpr) (va : Int64)
    (ha : evalSym slots effs a = some va) :
    evalSym slots effs (normUn op a) = some (evalPureUn op va) := by
  cases a with | const c => simp [evalSym] at ha; subst ha; rfl | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
      change (evalSym slots effs _).map (evalPureUn op) = _; rw [ha]; rfl

private theorem evalSym_bin_eq (slots effs : Nat → Option Int64) (op : PureBinOp) (x y : SymExpr)
    (vx vy : Int64) (hx : evalSym slots effs x = some vx) (hy : evalSym slots effs y = some vy) :
    evalSym slots effs (.bin op x y) = some (evalPureBin op vx vy) := by
  simp only [evalSym, hx, hy]

private theorem normMulConstFlat_sound (slots effs : Nat → Option Int64) (c : Int64) (u : SymExpr) (vu : Int64)
    (hu : evalSym slots effs u = some vu) :
    evalSym slots effs (normMulConstFlat c u) = some (tvMul64 c vu) := by
  simp only [normMulConstFlat]
  split
  · rename_i hc; have hc1 : c = 1 := beq_iff_eq.mp hc
    subst hc1; rw [hu]; congr 1; exact (Int64.toBitVec_inj.mp (by simp [tvMul64])).symm
  · split
    · rw [evalSym_bin_eq slots effs .mul _ (.const c) vu c hu rfl]; congr 1; exact Int64.mul_comm vu c
    · exact evalSym_bin_eq slots effs .mul (.const c) _ c vu rfl hu

private theorem normMulConst_sound (slots effs : Nat → Option Int64) (c : Int64) (e : SymExpr) (ve : Int64)
    (he : evalSym slots effs e = some ve) :
    evalSym slots effs (normMulConst c e) = some (tvMul64 c ve) := by
  have hMulA (a b v : Int64) : tvMul64 (tvMul64 a b) v = tvMul64 a (tvMul64 b v) := by
    apply Int64.toBitVec_inj.mp; simp [tvMul64, BitVec.mul_assoc]
  have hMulAR (a b v : Int64) : tvMul64 (tvMul64 a b) v = tvMul64 a (tvMul64 v b) := by
    apply Int64.toBitVec_inj.mp; simp [tvMul64, BitVec.mul_comm v.toBitVec b.toBitVec, BitVec.mul_assoc]
  have hBinMulEval : ∀ (a b : SymExpr) (v : Int64),
      evalSym slots effs (.bin .mul a b) = some v →
      ∃ va vb, evalSym slots effs a = some va ∧ evalSym slots effs b = some vb ∧ v = tvMul64 va vb := by
    intro a b v h; unfold evalSym at h
    cases ha : evalSym slots effs a with | none => simp [ha] at h | some va => cases hb : evalSym slots effs b with
      | none => simp [ha, hb] at h
      | some vb => simp only [ha, hb, Option.some.injEq] at h; exact ⟨va, vb, rfl, rfl, h.symm⟩
  cases e with
  | const ce => simp [evalSym] at he; subst he; rfl | bin bop a b =>
      cases bop with
      | mul =>
          cases a with
          | const ce =>
              obtain ⟨vc, vb, hce, hb, hve⟩ := hBinMulEval (.const ce) b ve he
              cases hce; subst hve; simp only [normMulConst]
              rw [normMulConstFlat_sound slots effs (tvMul64 c ce) b vb hb]; exact congrArg some (hMulA c ce vb)
          | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
              cases b with
              | const ce =>
                  obtain ⟨va, vc, ha, hce, hve⟩ := hBinMulEval _ (.const ce) ve he
                  cases hce; subst hve; simp only [normMulConst]
                  rw [normMulConstFlat_sound slots effs (tvMul64 c ce) _ va ha]; exact congrArg some (hMulAR c ce va)
              | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                  simp only [normMulConst]; exact normMulConstFlat_sound slots effs c _ ve he
      | _ => simp only [normMulConst]; exact normMulConstFlat_sound slots effs c _ ve he
  | slot _ | un _ _ | select _ _ _ | eff _ =>
      simp only [normMulConst]; exact normMulConstFlat_sound slots effs c _ ve he

private theorem tvMulAdd1_eq (k v : Int64) : tvMul64 (tvAdd64 k 1) v = tvAdd64 (tvMul64 k v) v := by
  apply Int64.toBitVec_inj.mp; change (k.toBitVec + 1#64) * v.toBitVec = k.toBitVec * v.toBitVec + v.toBitVec
  rw [BitVec.add_mul, BitVec.one_mul]

private theorem tvMulSub1_eq (k v : Int64) : tvMul64 (tvSub64 k 1) v = tvSub64 (tvMul64 k v) v := by
  apply Int64.toBitVec_inj.mp; change (k.toBitVec - 1#64) * v.toBitVec = k.toBitVec * v.toBitVec - v.toBitVec
  have h : (k.toBitVec - 1#64) * v.toBitVec + v.toBitVec = k.toBitVec * v.toBitVec := by
    have h1 : (k.toBitVec - 1#64 + 1#64) * v.toBitVec = (k.toBitVec - 1#64) * v.toBitVec + 1#64 * v.toBitVec :=
      BitVec.add_mul
    rw [BitVec.one_mul] at h1; rw [<- h1]; congr 1; bv_omega
  bv_omega

private theorem normAddMulR_sound (slots effs : Nat → Option Int64) (x b : SymExpr)
    (vx vb : Int64) (hx : evalSym slots effs x = some vx) (hb : evalSym slots effs b = some vb) :
    evalSym slots effs (normAddMulR x b) = some (evalPureBin .add vx vb) := by
  unfold normAddMulR
  cases b with
  | bin bop2 u2 w2 =>
      cases bop2 with
      | mul =>
          cases u2 with
          | const k =>
              dsimp only; split
              · rename_i hm; have hw : w2 = x := of_decide_eq_true hm; subst hw
                rw [evalSym_bin_eq slots effs .mul (.const k) w2 k vx rfl hx] at hb; cases hb
                rw [normMulConst_sound slots effs (tvAdd64 k 1) w2 vx hx]
                exact congrArg some ((tvMulAdd1_eq k vx).trans (Int64.add_comm _ _))
              · exact evalSym_bin_eq slots effs .add x _ vx vb hx hb
          | _ =>
              cases w2 with
              | const k =>
                  dsimp only; split
                  · rename_i hm; have hu : _ = x := of_decide_eq_true hm; rw [hu] at hb ⊢
                    rw [evalSym_bin_eq slots effs .mul x (.const k) vx k hx rfl] at hb; cases hb
                    rw [normMulConst_sound slots effs (tvAdd64 k 1) x vx hx]
                    exact congrArg some (((tvMulAdd1_eq k vx).trans (congrArg (fun z => tvAdd64 z vx) (Int64.mul_comm k vx))).trans (Int64.add_comm _ _))
                  · exact evalSym_bin_eq slots effs .add x _ vx vb hx hb
              | _ => exact evalSym_bin_eq slots effs .add x _ vx vb hx hb
      | _ => exact evalSym_bin_eq slots effs .add x _ vx vb hx hb
  | _ => exact evalSym_bin_eq slots effs .add x _ vx vb hx hb

private theorem normAddMulFactor_sound (slots effs : Nat → Option Int64) (a b : SymExpr)
    (va vb : Int64) (ha : evalSym slots effs a = some va) (hb : evalSym slots effs b = some vb) :
    evalSym slots effs (normAddMulFactor a b) = some (evalPureBin .add va vb) := by
  unfold normAddMulFactor
  cases a with
  | bin bop1 u1 w1 =>
      cases bop1 with
      | mul =>
          cases u1 with
          | const k =>
              dsimp only; split
              · rename_i hm; have hw : w1 = b := of_decide_eq_true hm; subst hw
                rw [evalSym_bin_eq slots effs .mul (.const k) w1 k vb rfl hb] at ha; cases ha
                rw [normMulConst_sound slots effs (tvAdd64 k 1) w1 vb hb]; exact congrArg some (tvMulAdd1_eq k vb)
              · exact evalSym_bin_eq slots effs .add _ b va vb ha hb
          | _ =>
              cases w1 with
              | const k =>
                  dsimp only; split
                  · rename_i hm; have hu : _ = b := of_decide_eq_true hm; rw [hu] at ha ⊢
                    rw [evalSym_bin_eq slots effs .mul b (.const k) vb k hb rfl] at ha; cases ha
                    rw [normMulConst_sound slots effs (tvAdd64 k 1) b vb hb]
                    exact congrArg some ((tvMulAdd1_eq k vb).trans (congrArg (fun z => tvAdd64 z vb) (Int64.mul_comm k vb)))
                  · exact evalSym_bin_eq slots effs .add _ b va vb ha hb
              | _ => exact normAddMulR_sound slots effs _ b va vb ha hb
      | _ => exact normAddMulR_sound slots effs _ b va vb ha hb
  | _ => exact normAddMulR_sound slots effs _ b va vb ha hb

private theorem tvAdd_and7_zero_iff (u c : Int64) :
    (tvAnd64 (tvAdd64 u c) 7 == 0) = (tvAnd64 u 7 == tvAnd64 (0 - c) 7) := by
  have hMod8 : ∀ w : Int64, (tvAnd64 w 7).toUInt64.toNat = w.toUInt64.toNat % 8 := by
    intro w; change (w.toUInt64.toNat &&& 7) = w.toUInt64.toNat % 8
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hEqIff : ∀ a b : Int64, (a == b) = decide (a.toUInt64.toNat = b.toUInt64.toNat) := by
    intro a b; by_cases h : a = b
    · subst h; simp
    · have hne : a.toUInt64.toNat ≠ b.toUInt64.toNat := by
        intro heq; apply h; apply Int64.toBitVec_inj.mp; exact BitVec.eq_of_toNat_eq heq
      simp [beq_false_of_ne h, hne]
  rw [hEqIff, hEqIff, hMod8, hMod8, hMod8]
  have hAdd : (tvAdd64 u c).toUInt64.toNat % 8 = (u.toUInt64.toNat + c.toUInt64.toNat) % 8 := by
    change ((u.toUInt64.toNat + c.toUInt64.toNat) % 18446744073709551616) % 8 = (u.toUInt64.toNat + c.toUInt64.toNat) % 8
    omega
  have hNeg : (0 - c : Int64).toUInt64.toNat % 8 = (8 - c.toUInt64.toNat % 8) % 8 := by
    have hlt := c.toBitVec.isLt; change (0#64 - c.toBitVec).toNat % 8 = (8 - c.toBitVec.toNat % 8) % 8
    rw [BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.toNat_neg]
    change ((18446744073709551616 - c.toBitVec.toNat) % 18446744073709551616) % 8 = (8 - c.toBitVec.toNat % 8) % 8
    omega
  rw [hAdd, hNeg]
  change decide ((u.toUInt64.toNat + c.toUInt64.toNat) % 8 = 0) =
         decide (u.toUInt64.toNat % 8 = (8 - c.toUInt64.toNat % 8) % 8)
  by_cases h1 : (u.toUInt64.toNat + c.toUInt64.toNat) % 8 = 0
  · have h2 : u.toUInt64.toNat % 8 = (8 - c.toUInt64.toNat % 8) % 8 := by omega
    simp [h1, h2]
  · have h2 : u.toUInt64.toNat % 8 ≠ (8 - c.toUInt64.toNat % 8) % 8 := by omega
    simp [h1, h2]

private theorem extractAddAnd7_eval (slots effs : Nat → Option Int64) (e u : SymExpr) (c v : Int64)
    (hext : extractAddAnd7? e = some (u, c)) (hev : evalSym slots effs e = some v) :
    ∃ vu, evalSym slots effs u = some vu ∧ v = tvAnd64 (tvAdd64 vu c) 7 := by
  have hAdd : ∀ inner vu_c, extractAddConst? inner = some vu_c →
      ∀ wi, evalSym slots effs inner = some wi →
      ∃ vu, evalSym slots effs vu_c.1 = some vu ∧ wi = tvAdd64 vu vu_c.2 := by
    intro inner vu_c hA wi hwi
    unfold extractAddConst? at hA; split at hA
    . rename_i a cb; cases hA; simp only [evalSym] at hwi; cases ha : evalSym slots effs a with
      | none => simp [ha] at hwi
      | some va => simp only [ha, Option.some.injEq] at hwi; exact ⟨va, rfl, hwi.symm⟩
    . rename_i ca b _; cases hA; simp only [evalSym] at hwi; cases hb : evalSym slots effs b with
      | none => simp [hb] at hwi | some vb =>
          simp only [hb, Option.some.injEq] at hwi
          exact ⟨vb, rfl, hwi.symm.trans (by change tvAdd64 ca vb = tvAdd64 vb ca; exact Int64.add_comm ca vb)⟩
    · cases hA
  unfold extractAddAnd7? at hext; split at hext
  . rename_i k inner; split at hext
    . rename_i hk; have hk7 := beq_iff_eq.mp hk; subst hk7; simp only [evalSym] at hev
      cases hb : evalSym slots effs inner with | none => simp [hb] at hev | some vb =>
          simp only [hb, Option.some.injEq] at hev
          obtain ⟨vu, hvu, hvb⟩ := hAdd inner (u, c) hext vb hb
          refine ⟨vu, hvu, hev.symm.trans ?_⟩
          rw [hvb]; exact Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
    · cases hext
  . rename_i inner k _; split at hext
    . rename_i hk; have hk7 := beq_iff_eq.mp hk; subst hk7; simp only [evalSym] at hev
      cases ha : evalSym slots effs inner with | none => simp [ha] at hev | some va =>
          simp only [ha, Option.some.injEq] at hev
          obtain ⟨vu, hvu, hva⟩ := hAdd inner (u, c) hext va ha
          exact ⟨vu, hvu, hev.symm.trans (by rw [hva]; rfl)⟩
    · cases hext
  · cases hext

private theorem evalSym_ordCommBin (slots effs : Nat → Option Int64) (op : PureBinOp) (hcomm : isCommutative op = true)
    (a b : SymExpr) (va vb : Int64)
    (ha : evalSym slots effs a = some va) (hb : evalSym slots effs b = some vb) :
    evalSym slots effs (ordCommBin op a b) = some (evalPureBin op va vb) := by
  unfold ordCommBin; dsimp only; split
  · rw [evalSym_bin_eq slots effs op b a vb va hb ha, evalPureBin_comm op hcomm]
  · exact evalSym_bin_eq slots effs op a b va vb ha hb

private theorem evalSym_normBinCore (slots effs : Nat → Option Int64) (op : PureBinOp) (x y : SymExpr)
    (vx vy : Int64) (hx : evalSym slots effs x = some vx) (hy : evalSym slots effs y = some vy) :
    evalSym slots effs (normBinCore op x y) = some (evalPureBin op vx vy) := by
  have hAdd0L (v : Int64) : tvAdd64 0 v = v := Int64.toBitVec_inj.mp (by simp [tvAdd64])
  have hAdd0R (v : Int64) : tvAdd64 v 0 = v := Int64.toBitVec_inj.mp (by simp [tvAdd64])
  have hSub0R (v : Int64) : tvSub64 v 0 = v := Int64.toBitVec_inj.mp (by simp [tvSub64])
  have hMul1L (v : Int64) : tvMul64 1 v = v := Int64.toBitVec_inj.mp (by simp [tvMul64])
  have hMul1R (v : Int64) : tvMul64 v 1 = v := Int64.toBitVec_inj.mp (by simp [tvMul64])
  have hOr0L  (v : Int64) : tvOr64  0 v = v := Int64.toBitVec_inj.mp (by simp [tvOr64])
  have hOr0R  (v : Int64) : tvOr64  v 0 = v := Int64.toBitVec_inj.mp (by simp [tvOr64])
  have hXor0L (v : Int64) : tvXor64 0 v = v := Int64.toBitVec_inj.mp (by simp [tvXor64])
  have hXor0R (v : Int64) : tvXor64 v 0 = v := Int64.toBitVec_inj.mp (by simp [tvXor64])
  have hAndML (v : Int64) : tvAnd64 (-1) v = v := Int64.toBitVec_inj.mp (by simp [tvAnd64])
  have hAndMR (v : Int64) : tvAnd64 v (-1) = v := Int64.toBitVec_inj.mp (by simp [tvAnd64])
  cases op with
  | add =>
      have hNormAddC : ∀ (m : Int64) (u : SymExpr) (vu : Int64),
          evalSym slots effs u = some vu →
          evalSym slots effs (normAddConst m u) = some (tvAdd64 m vu) := by
        intro m u vu hu; unfold normAddConst
        split
        · rename_i hm; rw [beq_iff_eq.mp hm, hu]; exact congrArg some (hAdd0L vu).symm
        · split
          · exact evalSym_bin_eq slots effs .add (.const m) u m vu rfl hu
          . rw [evalSym_bin_eq slots effs .add u (.const m) vu m hu rfl]; congr 1; exact Int64.add_comm vu m
      have hBinAddEval : ∀ (a b : SymExpr) (v : Int64),
          evalSym slots effs (.bin .add a b) = some v →
          ∃ va vb, evalSym slots effs a = some va ∧ evalSym slots effs b = some vb ∧ v = tvAdd64 va vb := by
        intro a b v h; unfold evalSym at h
        cases ha : evalSym slots effs a with | none => simp [ha] at h | some va => cases hb : evalSym slots effs b with
          | none => simp [ha, hb] at h
          | some vb => simp only [ha, hb, Option.some.injEq] at h; exact ⟨va, vb, rfl, rfl, h.symm⟩
      have hAddA1 (c1 c2 v : Int64) : tvAdd64 c1 (tvAdd64 v c2) = tvAdd64 (tvAdd64 c1 c2) v := by
        apply Int64.toBitVec_inj.mp; simp only [tvAdd64, Int64.toBitVec_add]; bv_omega
      have hAddA2 (c1 c2 v : Int64) : tvAdd64 c1 (tvAdd64 c2 v) = tvAdd64 (tvAdd64 c1 c2) v := by
        apply Int64.toBitVec_inj.mp; simp only [tvAdd64, Int64.toBitVec_add]; bv_omega
      have hAddA3 (c1 c2 v : Int64) : tvAdd64 (tvAdd64 v c1) c2 = tvAdd64 (tvAdd64 c1 c2) v := by
        apply Int64.toBitVec_inj.mp; simp only [tvAdd64, Int64.toBitVec_add]; bv_omega
      have hAddA4 (c1 c2 v : Int64) : tvAdd64 (tvAdd64 c1 v) c2 = tvAdd64 (tvAdd64 c1 c2) v := by
        apply Int64.toBitVec_inj.mp; simp only [tvAdd64, Int64.toBitVec_add]; bv_omega
      simp only [normBinCore, normAdd]; cases x with
      | const c =>
          simp [evalSym] at hx; subst hx; dsimp only; split
          · rename_i hz; rw [beq_iff_eq.mp hz, hy]; exact congrArg some (hAdd0L vy).symm
          · cases y with
            | bin bop a b =>
                cases bop with
                | add =>
                    cases b with
                    | const c2 =>
                        obtain ⟨va, vc2, ha, hc2, hvy⟩ := hBinAddEval a (.const c2) vy hy
                        cases hc2; subst hvy
                        rw [hNormAddC (tvAdd64 c c2) a va ha]; congr 1; exact (hAddA1 c c2 va).symm
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                        cases a with
                        | const c2 =>
                            obtain ⟨vc2, vb, hc2, hb, hvy⟩ := hBinAddEval (.const c2) _ vy hy
                            cases hc2; subst hvy
                            rw [hNormAddC (tvAdd64 c c2) _ vb hb]; congr 1; exact (hAddA2 c c2 vb).symm
                        | _ => exact evalSym_bin_eq slots effs .add (.const c) _ c vy rfl hy
                | _ => exact evalSym_bin_eq slots effs .add (.const c) _ c vy rfl hy
            | _ => exact evalSym_bin_eq slots effs .add (.const c) _ c vy rfl hy
      | bin bop u w =>
          cases bop with
          | add =>
              cases w with
              | const c1 =>
                  cases y with
                  | const c2 =>
                      simp [evalSym] at hy; subst hy
                      obtain ⟨vu, vc1, hu, hc1, hvx⟩ := hBinAddEval u (.const c1) vx hx
                      cases hc1; subst hvx
                      rw [hNormAddC (tvAdd64 c1 c2) u vu hu]; congr 1; exact (hAddA3 c1 c2 vu).symm
                  | _ => exact normAddMulFactor_sound slots effs _ _ vx vy hx hy
              | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                  cases u with
                  | const c1 =>
                      cases y with
                      | const c2 =>
                          simp [evalSym] at hy; subst hy
                          obtain ⟨vc1, vw, hc1, hw, hvx⟩ := hBinAddEval (.const c1) _ vx hx
                          cases hc1; subst hvx
                          rw [hNormAddC (tvAdd64 c1 c2) _ vw hw]; congr 1; exact (hAddA4 c1 c2 vw).symm
                      | _ => exact normAddMulFactor_sound slots effs _ _ vx vy hx hy
                  | _ =>
                      cases y with
                      | const c =>
                          simp [evalSym] at hy; subst hy; dsimp only; split
                          · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hAdd0R vx).symm
                          · exact evalSym_bin_eq slots effs .add _ (.const c) vx c hx rfl
                      | _ => exact normAddMulFactor_sound slots effs _ _ vx vy hx hy
          | _ =>
              cases y with
              | const c =>
                  simp [evalSym] at hy; subst hy; dsimp only; split
                  · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hAdd0R vx).symm
                  · exact evalSym_bin_eq slots effs .add _ (.const c) vx c hx rfl
              | _ => exact normAddMulFactor_sound slots effs _ _ vx vy hx hy
      | _ =>
          cases y with
          | const c =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hAdd0R vx).symm
              · exact evalSym_bin_eq slots effs .add _ (.const c) vx c hx rfl
          | _ => exact normAddMulFactor_sound slots effs _ _ vx vy hx hy
  | sub =>
      simp only [normBinCore, normSub]; cases y with
      | const c =>
          simp [evalSym] at hy; subst hy; dsimp only; split
          · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hSub0R vx).symm
          · split
            · rw [evalSym_bin_eq slots effs .add (.const (0 - c)) x (0 - c) vx rfl hx]
              congr 1; apply Int64.toBitVec_inj.mp; simp [evalPureBin, tvAdd64, tvSub64]; bv_omega
            · rw [evalSym_bin_eq slots effs .add x (.const (0 - c)) vx (0 - c) hx rfl]
              congr 1; apply Int64.toBitVec_inj.mp; simp [evalPureBin, tvAdd64, tvSub64]; bv_omega
      | _ =>
          cases x with
          | const c =>
              simp [evalSym] at hx; subst hx; dsimp only; split
              · rename_i hz; rw [beq_iff_eq.mp hz]
                change (evalSym slots effs _).map (evalPureUn .neg) = some (evalPureBin .sub 0 vy); rw [hy]; rfl
              · exact evalSym_bin_eq slots effs .sub (.const c) _ c vy rfl hy
          | bin bop u w =>
              cases bop with
              | mul =>
                  cases u with
                  | const k =>
                      dsimp only; split
                      . rename_i hm; have hwy : w = _ := of_decide_eq_true hm
                        rw [hwy] at hx |-; rw [evalSym_bin_eq slots effs .mul (.const k) _ k vy rfl hy] at hx; cases hx
                        rw [normMulConst_sound slots effs (tvSub64 k 1) _ vy hy]
                        exact congrArg some (tvMulSub1_eq k vy)
                      · exact evalSym_bin_eq slots effs .sub _ _ vx vy hx hy
                  | _ =>
                      cases w with
                      | const k =>
                          dsimp only; split
                          . rename_i hm; have huy : _ = _ := of_decide_eq_true hm; rw [huy] at hx |-
                            rw [evalSym_bin_eq slots effs .mul _ (.const k) vy k hy rfl] at hx; cases hx
                            rw [normMulConst_sound slots effs (tvSub64 k 1) _ vy hy]
                            exact congrArg some ((tvMulSub1_eq k vy).trans (congrArg (fun z => tvSub64 z vy) (Int64.mul_comm k vy)))
                          · exact evalSym_bin_eq slots effs .sub _ _ vx vy hx hy
                      | _ => exact evalSym_bin_eq slots effs .sub _ _ vx vy hx hy
              | _ => exact evalSym_bin_eq slots effs .sub _ _ vx vy hx hy
          | _ => exact evalSym_bin_eq slots effs .sub _ _ vx vy hx hy
  | shl =>
      simp only [normBinCore, normShl]; cases y with
      | const sh =>
          simp [evalSym] at hy; subst hy; dsimp only; split
          · rename_i hk; rw [hx]; exact congrArg some (tvShl0_id vx sh (beq_iff_eq.mp hk)).symm
          · rw [normMulConst_sound slots effs _ x vx hx]; exact congrArg some (tvShl_eq_mul_pow2 vx sh).symm
      | _ => exact evalSym_bin_eq slots effs .shl _ _ vx vy hx hy
  | mul =>
      simp only [normBinCore, normMul]; cases x with
      | const c =>
          simp [evalSym] at hx; subst hx; dsimp only; split
          · rename_i h1; rw [beq_iff_eq.mp h1, hy]; exact congrArg some (hMul1L vy).symm
          · exact evalSym_bin_eq slots effs .mul (.const c) y c vy rfl hy
      | _ =>
          cases y with
          | const c =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              · rename_i h1; rw [beq_iff_eq.mp h1, hx]; exact congrArg some (hMul1R vx).symm
              · exact evalSym_bin_eq slots effs .mul _ (.const c) vx c hx rfl
          | _ => exact evalSym_bin_eq slots effs .mul _ _ vx vy hx hy
  | bitOr =>
      simp only [normBinCore, normBitOr]; cases x with
      | const c =>
          simp [evalSym] at hx; subst hx; dsimp only; split
          · rename_i hz; rw [beq_iff_eq.mp hz, hy]; exact congrArg some (hOr0L vy).symm
          · exact evalSym_bin_eq slots effs .bitOr (.const c) y c vy rfl hy
      | _ =>
          cases y with
          | const c =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hOr0R vx).symm
              · exact evalSym_bin_eq slots effs .bitOr _ (.const c) vx c hx rfl
          | _ => exact evalSym_bin_eq slots effs .bitOr _ _ vx vy hx hy
  | bitXor =>
      have hXorInv1 (c v : Int64) : tvXor64 c (tvXor64 v c) = v := by
        apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [tvXor64, Int64.toBitVec_xor, BitVec.getLsbD_xor]
        cases c.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
      have hXorInv2 (c v : Int64) : tvXor64 c (tvXor64 c v) = v := by
        apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [tvXor64, Int64.toBitVec_xor, BitVec.getLsbD_xor]
        cases c.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
      have hXorInv3 (c v : Int64) : tvXor64 (tvXor64 v c) c = v := by
        apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [tvXor64, Int64.toBitVec_xor, BitVec.getLsbD_xor]
        cases c.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
      have hXorInv4 (c v : Int64) : tvXor64 (tvXor64 c v) c = v := by
        apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [tvXor64, Int64.toBitVec_xor, BitVec.getLsbD_xor]
        cases c.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
      have hBinXorEval : ∀ (a b : SymExpr) (v : Int64),
          evalSym slots effs (.bin .bitXor a b) = some v →
          ∃ va vb, evalSym slots effs a = some va ∧ evalSym slots effs b = some vb ∧ v = tvXor64 va vb := by
        intro a b v h; unfold evalSym at h
        cases ha : evalSym slots effs a with | none => simp [ha] at h | some va => cases hb : evalSym slots effs b with
          | none => simp [ha, hb] at h
          | some vb => simp only [ha, hb, Option.some.injEq] at h; exact ⟨va, vb, rfl, rfl, h.symm⟩
      simp only [normBinCore, normBitXor]; cases x with
      | const c =>
          simp [evalSym] at hx; subst hx; dsimp only; split
          · rename_i hz; rw [beq_iff_eq.mp hz, hy]; exact congrArg some (hXor0L vy).symm
          · cases y with
            | bin bop a b =>
                cases bop with
                | bitXor =>
                    cases b with
                    | const c2 =>
                        dsimp only; split
                        · rename_i hcc; have hc2 := beq_iff_eq.mp hcc; subst hc2
                          obtain ⟨va, vc2, ha, hc2', hvy⟩ := hBinXorEval a (.const c) vy hy
                          cases hc2'; subst hvy; rw [ha]; exact congrArg some (hXorInv1 c va).symm
                        · exact evalSym_bin_eq slots effs .bitXor (.const c) _ c vy rfl hy
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                        cases a with
                        | const c2 =>
                            dsimp only; split
                            · rename_i hcc; have hc2 := beq_iff_eq.mp hcc; subst hc2
                              obtain ⟨vc2, vb, hc2', hb, hvy⟩ := hBinXorEval (.const c) _ vy hy
                              cases hc2'; subst hvy; rw [hb]; exact congrArg some (hXorInv2 c vb).symm
                            · exact evalSym_bin_eq slots effs .bitXor (.const c) _ c vy rfl hy
                        | _ => exact evalSym_bin_eq slots effs .bitXor (.const c) _ c vy rfl hy
                | _ => exact evalSym_bin_eq slots effs .bitXor (.const c) _ c vy rfl hy
            | _ => exact evalSym_bin_eq slots effs .bitXor (.const c) _ c vy rfl hy
      | bin bop a b =>
          cases y with
          | const c =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hXor0R vx).symm
              · cases bop with
                | bitXor =>
                    cases b with
                    | const c2 =>
                        dsimp only; split
                        · rename_i hcc; have hc2 := beq_iff_eq.mp hcc; subst hc2
                          obtain ⟨va, vc2, ha, hc2', hvx⟩ := hBinXorEval a (.const c) vx hx
                          cases hc2'; subst hvx; rw [ha]; exact congrArg some (hXorInv3 c va).symm
                        · exact evalSym_bin_eq slots effs .bitXor _ (.const c) vx c hx rfl
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                        cases a with
                        | const c2 =>
                            dsimp only; split
                            · rename_i hcc; have hc2 := beq_iff_eq.mp hcc; subst hc2
                              obtain ⟨vc2, vb, hc2', hb, hvx⟩ := hBinXorEval (.const c) _ vx hx
                              cases hc2'; subst hvx; rw [hb]; exact congrArg some (hXorInv4 c vb).symm
                            · exact evalSym_bin_eq slots effs .bitXor _ (.const c) vx c hx rfl
                        | _ => exact evalSym_bin_eq slots effs .bitXor _ (.const c) vx c hx rfl
                | _ => exact evalSym_bin_eq slots effs .bitXor _ (.const c) vx c hx rfl
          | _ => exact evalSym_bin_eq slots effs .bitXor _ _ vx vy hx hy
      | slot _ | eff _ | un _ _ | select _ _ _ =>
          cases y with
          | const c =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              · rename_i hz; rw [beq_iff_eq.mp hz, hx]; exact congrArg some (hXor0R vx).symm
              · exact evalSym_bin_eq slots effs .bitXor _ (.const c) vx c hx rfl
          | _ => exact evalSym_bin_eq slots effs .bitXor _ _ vx vy hx hy
  | bitAnd =>
      simp only [normBinCore, normBitAnd]; by_cases hxy : x = y
      . subst hxy; rw [hx] at hy; cases hy; simp only [decide_true, ite_true, hx]
        congr 1; apply Int64.toBitVec_inj.mp; simp [evalPureBin, tvAnd64]
      · simp only [decide_eq_false hxy, Bool.false_eq_true, ite_false]
        have hNormAndC : ∀ (m : Int64) (u : SymExpr) (vu : Int64),
            evalSym slots effs u = some vu →
            evalSym slots effs (normBitAndConst m u) = some (tvAnd64 m vu) := by
          intro m u vu hu; unfold normBitAndConst
          split
          · rename_i hm; rw [beq_iff_eq.mp hm, hu]; exact congrArg some (hAndML vu).symm
          · split
            · exact evalSym_bin_eq slots effs .bitAnd (.const m) u m vu rfl hu
            · rw [evalSym_bin_eq slots effs .bitAnd u (.const m) vu m hu rfl]
              congr 1; exact Int64.toBitVec_inj.mp (by simp [evalPureBin, tvAnd64, BitVec.and_comm])
        have hAndAssocL (c1 c2 v : Int64) : tvAnd64 c1 (tvAnd64 v c2) = tvAnd64 (tvAnd64 c1 c2) v := by
          apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
          simp only [tvAnd64, Int64.toBitVec_and, BitVec.getLsbD_and]; cases c1.toBitVec.getLsbD i <;> cases c2.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
        have hAndAssocR (c1 c2 v : Int64) : tvAnd64 c1 (tvAnd64 c2 v) = tvAnd64 (tvAnd64 c1 c2) v := by
          apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
          simp only [tvAnd64, Int64.toBitVec_and, BitVec.getLsbD_and]; cases c1.toBitVec.getLsbD i <;> cases c2.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
        have hAndAssoc3 (c1 c2 v : Int64) : tvAnd64 (tvAnd64 v c2) c1 = tvAnd64 (tvAnd64 c2 c1) v := by
          apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
          simp only [tvAnd64, Int64.toBitVec_and, BitVec.getLsbD_and]; cases c1.toBitVec.getLsbD i <;> cases c2.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
        have hAndAssoc4 (c1 c2 v : Int64) : tvAnd64 (tvAnd64 c2 v) c1 = tvAnd64 (tvAnd64 c2 c1) v := by
          apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
          simp only [tvAnd64, Int64.toBitVec_and, BitVec.getLsbD_and]; cases c1.toBitVec.getLsbD i <;> cases c2.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> rfl
        have hBinAndEval : ∀ (a b : SymExpr) (v : Int64),
            evalSym slots effs (.bin .bitAnd a b) = some v →
            ∃ va vb, evalSym slots effs a = some va ∧ evalSym slots effs b = some vb ∧ v = tvAnd64 va vb := by
          intro a b v h; unfold evalSym at h
          cases ha : evalSym slots effs a with
          | none => simp [ha] at h | some va => cases hb : evalSym slots effs b with
            | none => simp [ha, hb] at h
            | some vb => simp only [ha, hb, Option.some.injEq] at h; exact ⟨va, vb, rfl, rfl, h.symm⟩
        have hAndZextL : ∀ (c va : Int64), tvAnd64 c 4294967295 = c → tvAnd64 c (tvZext32 va) = tvAnd64 c va := by
          intro c va hm; have h1 : tvZext32 va = tvAnd64 va 4294967295 := rfl; rw [h1]; apply Int64.toBitVec_inj.mp
          change c.toBitVec &&& (va.toBitVec &&& (4294967295 : Int64).toBitVec) = c.toBitVec &&& va.toBitVec
          rw [← BitVec.and_assoc, BitVec.and_comm c.toBitVec va.toBitVec, BitVec.and_assoc]
          have hm' : c.toBitVec &&& (4294967295 : Int64).toBitVec = c.toBitVec := congrArg Int64.toBitVec hm
          rw [hm', BitVec.and_comm]
        have hAndZextR : ∀ (c va : Int64), tvAnd64 c 4294967295 = c → tvAnd64 (tvZext32 va) c = tvAnd64 va c := by
          intro c va hm
          have hcomm1 : tvAnd64 (tvZext32 va) c = tvAnd64 c (tvZext32 va) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
          have hcomm2 : tvAnd64 va c = tvAnd64 c va := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
          rw [hcomm1, hcomm2]; exact hAndZextL c va hm
        cases x with
        | const c =>
            simp [evalSym] at hx; subst hx; dsimp only; split
            · rename_i hm; rw [beq_iff_eq.mp hm, hy]; exact congrArg some (hAndML vy).symm
            · cases y with
              | bin bop a b =>
                  cases bop with
                  | bitAnd =>
                      cases b with
                      | const c2 =>
                          obtain ⟨va, vc2, ha, hc2, hvy⟩ := hBinAndEval a (.const c2) vy hy
                          cases hc2; subst hvy
                          rw [hNormAndC (tvAnd64 c c2) a va ha]; congr 1; exact (hAndAssocL c c2 va).symm
                      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                          cases a with
                          | const c2 =>
                              obtain ⟨vc2, vb, hc2, hb, hvy⟩ := hBinAndEval (.const c2) _ vy hy
                              cases hc2; subst hvy
                              rw [hNormAndC (tvAnd64 c c2) _ vb hb]; congr 1; exact (hAndAssocR c c2 vb).symm
                          | _ => exact evalSym_bin_eq slots effs .bitAnd (.const c) _ c vy rfl hy
                  | _ => exact evalSym_bin_eq slots effs .bitAnd (.const c) _ c vy rfl hy
              | un uop u =>
                  cases uop with
                  | zext32 =>
                      dsimp only; split
                      . rename_i hm; simp only [evalSym] at hy; cases hu : evalSym slots effs u with
                        | none => simp [hu] at hy | some vu =>
                            simp only [hu, Option.map_some, Option.some.injEq] at hy; subst hy
                            rw [hNormAndC c u vu hu]; congr 1; exact (hAndZextL c vu (beq_iff_eq.mp hm)).symm
                      · exact evalSym_bin_eq slots effs .bitAnd (.const c) _ c vy rfl hy
                  | _ => exact evalSym_bin_eq slots effs .bitAnd (.const c) _ c vy rfl hy
              | _ => exact evalSym_bin_eq slots effs .bitAnd (.const c) _ c vy rfl hy
        | bin bop a b =>
            cases y with
            | const c =>
                simp [evalSym] at hy; subst hy; dsimp only; split
                · rename_i hm; rw [beq_iff_eq.mp hm, hx]; exact congrArg some (hAndMR vx).symm
                · cases bop with
                  | bitAnd =>
                      cases b with
                      | const c2 =>
                          obtain ⟨va, vc2, ha, hc2, hvx⟩ := hBinAndEval a (.const c2) vx hx
                          cases hc2; subst hvx
                          rw [hNormAndC (tvAnd64 c2 c) a va ha]; congr 1; exact (hAndAssoc3 c c2 va).symm
                      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                          cases a with
                          | const c2 =>
                              obtain ⟨vc2, vb, hc2, hb, hvx⟩ := hBinAndEval (.const c2) _ vx hx
                              cases hc2; subst hvx
                              rw [hNormAndC (tvAnd64 c2 c) _ vb hb]; congr 1; exact (hAndAssoc4 c c2 vb).symm
                          | _ => exact evalSym_bin_eq slots effs .bitAnd _ (.const c) vx c hx rfl
                  | _ => exact evalSym_bin_eq slots effs .bitAnd _ (.const c) vx c hx rfl
            | _ => exact evalSym_bin_eq slots effs .bitAnd _ _ vx vy hx hy
        | un uop u =>
            cases y with
            | const c =>
                simp [evalSym] at hy; subst hy; dsimp only; split
                · rename_i hm; rw [beq_iff_eq.mp hm, hx]; exact congrArg some (hAndMR vx).symm
                · cases uop with
                  | zext32 =>
                      dsimp only; split
                      . rename_i hm; simp only [evalSym] at hx; cases hu : evalSym slots effs u with
                        | none => simp [hu] at hx | some vu =>
                            simp only [hu, Option.map_some, Option.some.injEq] at hx; subst hx
                            rw [hNormAndC c u vu hu]; congr 1
                            have hc' : tvAnd64 c vu = tvAnd64 vu c := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
                            rw [hc']; exact (hAndZextR c vu (beq_iff_eq.mp hm)).symm
                      · exact evalSym_bin_eq slots effs .bitAnd _ (.const c) vx c hx rfl
                  | _ => exact evalSym_bin_eq slots effs .bitAnd _ (.const c) vx c hx rfl
            | _ => exact evalSym_bin_eq slots effs .bitAnd _ _ vx vy hx hy
        | slot _ | eff _ | select _ _ _ =>
            cases y with
            | const c =>
                simp [evalSym] at hy; subst hy; dsimp only; split
                · rename_i hm; rw [beq_iff_eq.mp hm, hx]; exact congrArg some (hAndMR vx).symm
                · exact evalSym_bin_eq slots effs .bitAnd _ (.const c) vx c hx rfl
            | _ => exact evalSym_bin_eq slots effs .bitAnd _ _ vx vy hx hy
  | shrU =>
      simp only [normBinCore, normShrU]; cases y with
      | const sh =>
          simp [evalSym] at hy; subst hy; dsimp only; split
          · rename_i hk; rw [hx]; exact congrArg some (tvShrU0_id vx sh (beq_iff_eq.mp hk)).symm
          · exact evalSym_bin_eq slots effs .shrU x (.const sh) vx sh hx rfl
      | _ => exact evalSym_bin_eq slots effs .shrU _ _ vx vy hx hy
  | shrS =>
      simp only [normBinCore, normShrS]; cases y with
      | const sh =>
          simp [evalSym] at hy; subst hy; dsimp only; split
          · rename_i hk; rw [hx]; exact congrArg some (tvShrS0_id vx sh (beq_iff_eq.mp hk)).symm
          · exact evalSym_bin_eq slots effs .shrS x (.const sh) vx sh hx rfl
      | _ => exact evalSym_bin_eq slots effs .shrS _ _ vx vy hx hy
  | sfSet =>
      simp only [normBinCore]; cases y with
      | const c =>
          simp [evalSym] at hy; subst hy; dsimp only; split
          . rename_i hc; rw [beq_iff_eq.mp hc]; simp only [evalSym, hx, evalPureBin, tvSfSet64, hSub0R vx]
          · exact evalSym_bin_eq slots effs .sfSet x (.const c) vx c hx rfl
      | _ => exact evalSym_bin_eq slots effs .sfSet x _ vx vy hx hy
  | sfClr =>
      simp only [normBinCore]; cases y with
      | const c =>
          simp [evalSym] at hy; subst hy; dsimp only; split
          . rename_i hc; rw [beq_iff_eq.mp hc]; simp only [evalSym, hx, evalPureBin, tvSfClr64, hSub0R vx]
          · exact evalSym_bin_eq slots effs .sfClr x (.const c) vx c hx rfl
      | _ => exact evalSym_bin_eq slots effs .sfClr x _ vx vy hx hy
  | eq =>
      have hNorm7 : ∀ u vu, evalSym slots effs u = some vu → evalSym slots effs (normBitAndConst 7 u) = some (tvAnd64 vu 7) := by
        intro u vu hu; unfold normBitAndConst; have h7 : ((7 : Int64) == (-1)) = false := by decide
        simp only [h7, Bool.false_eq_true, ite_false]; split
        · rw [evalSym_bin_eq slots effs .bitAnd (.const 7) u 7 vu rfl hu]
          exact congrArg some (Int64.toBitVec_inj.mp (BitVec.and_comm _ _))
        · exact evalSym_bin_eq slots effs .bitAnd u (.const 7) vu 7 hu rfl
      simp only [normBinCore, normEqTag]; cases x with
      | const z =>
          simp [evalSym] at hx; subst hx; dsimp only; split
          . rename_i hz; rw [beq_iff_eq.mp hz]; cases hext : extractAddAnd7? y with
            | none => exact evalSym_bin_eq slots effs .eq (.const 0) y 0 vy rfl hy | some uc =>
                obtain ⟨vu, hvu, hvy⟩ := extractAddAnd7_eval slots effs y uc.1 uc.2 vy hext hy
                subst hvy
                rw [evalSym_ordCommBin slots effs .eq rfl _ _ (tvAnd64 vu 7) (tvAnd64 (0 - uc.2) 7) (hNorm7 uc.1 vu hvu) rfl]
                congr 1; have hcomm : (0 == tvAnd64 (tvAdd64 vu uc.2) 7) = (tvAnd64 (tvAdd64 vu uc.2) 7 == 0) := by
                  simp only [BEq.beq]; by_cases h : (0 : Int64) = tvAnd64 (tvAdd64 vu uc.2) 7
                  · rw [← h]
                  · have h' : tvAnd64 (tvAdd64 vu uc.2) 7 ≠ 0 := Ne.symm h; simp [h, h']
                simp only [evalPureBin, tvEq64, hcomm, tvAdd_and7_zero_iff]
          · exact evalSym_bin_eq slots effs .eq (.const z) y z vy rfl hy
      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
          cases y with
          | const z =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              . rename_i hz; rw [beq_iff_eq.mp hz]; cases hext : extractAddAnd7? _ with
                | none => exact evalSym_bin_eq slots effs .eq _ (.const 0) vx 0 hx rfl | some uc =>
                    obtain ⟨vu, hvu, hvx⟩ := extractAddAnd7_eval slots effs _ uc.1 uc.2 vx hext hx
                    subst hvx
                    rw [evalSym_ordCommBin slots effs .eq rfl _ _ (tvAnd64 vu 7) (tvAnd64 (0 - uc.2) 7) (hNorm7 uc.1 vu hvu) rfl]
                    congr 1; simp only [evalPureBin, tvEq64, tvAdd_and7_zero_iff]
              · exact evalSym_bin_eq slots effs .eq _ (.const z) vx z hx rfl
          | _ => exact evalSym_bin_eq slots effs .eq _ _ vx vy hx hy
  | ne =>
      have hNorm7 : ∀ u vu, evalSym slots effs u = some vu → evalSym slots effs (normBitAndConst 7 u) = some (tvAnd64 vu 7) := by
        intro u vu hu; unfold normBitAndConst; have h7 : ((7 : Int64) == (-1)) = false := by decide
        simp only [h7, Bool.false_eq_true, ite_false]; split
        · rw [evalSym_bin_eq slots effs .bitAnd (.const 7) u 7 vu rfl hu]
          exact congrArg some (Int64.toBitVec_inj.mp (BitVec.and_comm _ _))
        · exact evalSym_bin_eq slots effs .bitAnd u (.const 7) vu 7 hu rfl
      simp only [normBinCore, normEqTag]; cases x with
      | const z =>
          simp [evalSym] at hx; subst hx; dsimp only; split
          . rename_i hz; rw [beq_iff_eq.mp hz]; cases hext : extractAddAnd7? y with
            | none => exact evalSym_bin_eq slots effs .ne (.const 0) y 0 vy rfl hy | some uc =>
                obtain ⟨vu, hvu, hvy⟩ := extractAddAnd7_eval slots effs y uc.1 uc.2 vy hext hy
                subst hvy
                rw [evalSym_ordCommBin slots effs .ne rfl _ _ (tvAnd64 vu 7) (tvAnd64 (0 - uc.2) 7) (hNorm7 uc.1 vu hvu) rfl]
                congr 1; have hcomm : (0 == tvAnd64 (tvAdd64 vu uc.2) 7) = (tvAnd64 (tvAdd64 vu uc.2) 7 == 0) := by
                  simp only [BEq.beq]; by_cases h : (0 : Int64) = tvAnd64 (tvAdd64 vu uc.2) 7
                  · rw [← h]
                  · have h' : tvAnd64 (tvAdd64 vu uc.2) 7 ≠ 0 := Ne.symm h; simp [h, h']
                simp only [evalPureBin, tvNe64, bne, hcomm, tvAdd_and7_zero_iff]
          · exact evalSym_bin_eq slots effs .ne (.const z) y z vy rfl hy
      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
          cases y with
          | const z =>
              simp [evalSym] at hy; subst hy; dsimp only; split
              . rename_i hz; rw [beq_iff_eq.mp hz]; cases hext : extractAddAnd7? _ with
                | none => exact evalSym_bin_eq slots effs .ne _ (.const 0) vx 0 hx rfl | some uc =>
                    obtain ⟨vu, hvu, hvx⟩ := extractAddAnd7_eval slots effs _ uc.1 uc.2 vx hext hx
                    subst hvx
                    rw [evalSym_ordCommBin slots effs .ne rfl _ _ (tvAnd64 vu 7) (tvAnd64 (0 - uc.2) 7) (hNorm7 uc.1 vu hvu) rfl]
                    congr 1; simp only [evalPureBin, tvNe64, bne, tvAdd_and7_zero_iff]
              · exact evalSym_bin_eq slots effs .ne _ (.const z) vx z hx rfl
          | _ => exact evalSym_bin_eq slots effs .ne _ _ vx vy hx hy
  | mulh | ltS | leS | gtS | geS | ltU | leU | gtU | geU =>
      simp only [normBinCore]; exact evalSym_bin_eq slots effs _ x y vx vy hx hy

theorem evalSym_normBin (slots effs : Nat → Option Int64) (op : PureBinOp) (a b : SymExpr)
    (va vb : Int64) (ha : evalSym slots effs a = some va) (hb : evalSym slots effs b = some vb) :
    evalSym slots effs (normBin op a b) = some (evalPureBin op va vb) := by
  cases a with
  | const ca =>
      cases b with
      | const cb => simp [evalSym] at ha hb; subst ha; subst hb; rfl
      | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
          simp only [normBin]; split
          . rename_i hswap; have hcomm : isCommutative op = true := (Bool.and_eq_true _ _).mp hswap |>.1
            rw [evalSym_normBinCore slots effs op _ (.const ca) vb va hb ha]
            congr 1; exact evalPureBin_comm op hcomm va vb
          · exact evalSym_normBinCore slots effs op (.const ca) _ va vb ha hb
  | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
      simp only [normBin]; split
      . rename_i hswap; have hcomm : isCommutative op = true := (Bool.and_eq_true _ _).mp hswap |>.1
        rw [evalSym_normBinCore slots effs op b _ vb va hb ha]; congr 1; exact evalPureBin_comm op hcomm va vb
      · exact evalSym_normBinCore slots effs op _ b va vb ha hb

/-- Effectful step trace recorded during symbolic block execution. -/
inductive SymEff where
  | divS (a b : SymExpr)
  | remS (a b : SymExpr)
  | checkBounds (idx len : SymExpr)
  | checkTag (v : SymExpr) (tag : Nat)
  | load (addr : SymExpr) (width : Nat)
  | store (addr val : SymExpr) (width : Nat)
  | call (callee : String) (args : List SymExpr)
  | callRt (sym : String) (args : List SymExpr)
  | tvecLen (sym : String) (v : SymExpr) (stCode : Nat)
  | i64Clz (v : SymExpr)
  | printI64 (v : SymExpr)
  | allocFresh (sz : SymExpr)
  | reuseInPlace (buf sz : SymExpr)
  deriving Repr, BEq, DecidableEq

/-- Symbolic terminator after executing a basic block. -/
inductive SymTerm where
  | ret (vals : List SymExpr)
  | jmp (tgt : BlockId) (args : List SymExpr)
  | br (cond : SymExpr) (tBlk fBlk : BlockId)
  | tailcall (callee : String) (args : List SymExpr)
  | trap (kind : TrapKind)
  deriving Repr, BEq, DecidableEq

/-- Sound fact-backed check elimination: returns `true` ONLY when guaranteed not to trap! -/
def symEffAlwaysSafe : SymEff → Bool
  | .checkTag (.const c) tag => (c.toUInt64 &&& 7).toNat == tag
  | .checkTag (.un .fixWord _) tag => tag == 0
  | .checkBounds (.const i) (.const l) => i.toInt ≥ 0 && i.toInt < l.toInt
  | _ => false

structure SymBlkRes where
  effs : List SymEff
  term : SymTerm
  deriving Repr, BEq, DecidableEq

def symLookupList (m : NatMap SymExpr) : List VarId → Option (List SymExpr)
  | [] => some []
  | v :: vs =>
      match m.find? v, symLookupList m vs with
      | some e, some es => some (e :: es)
      | _, _ => none

/-- Symbolically execute a block's instruction stream using `NatMap` (O(log K) per var). -/
def symExecInsts (m : NatMap SymExpr) (effsRev : List SymEff) (nextEff : Nat) :
    List AirInst → AirTerm → Option SymBlkRes
  | [], term =>
      let sterm? : Option SymTerm :=
        match term with
        | .ret vs => (symLookupList m vs).map .ret
        | .jmp tgt args => (symLookupList m args).map (.jmp tgt)
        | .br cond tb fb tArgs fArgs =>
            if !tArgs.isEmpty || !fArgs.isEmpty then none
            else match m.find? cond with
              | some ec => some (.br ec tb fb)
              | none => none
        | .tailcall callee args => (symLookupList m args).map (.tailcall callee)
        | .trap k => some (.trap k)
      sterm?.map (fun st => { effs := effsRev.reverse, term := st })
  | ins :: rest, term =>
      match ins.op with
      | .const64 c =>
          symExecInsts (m.insert ins.dst (.const c)) effsRev nextEff rest term
      | .constSym sym =>
          symExecInsts (m.insert ins.dst (.const (tvSymAddr sym))) effsRev nextEff rest term
      | .copy s =>
          match m.find? s with
          | some es => symExecInsts (m.insert ins.dst es) effsRev nextEff rest term
          | none => none
      | .bin op a b =>
          match m.find? a, m.find? b with
          | some ea, some eb =>
              symExecInsts (m.insert ins.dst (normBin op ea eb)) effsRev nextEff rest term
          | _, _ => none
      | .un op a =>
          match m.find? a with
          | some ea =>
              symExecInsts (m.insert ins.dst (normUn op ea)) effsRev nextEff rest term
          | none => none
      | .select c t f =>
          match m.find? c, m.find? t, m.find? f with
          | some (.const vc), some et, some ef =>
              symExecInsts (m.insert ins.dst (if vc != 0 then et else ef)) effsRev nextEff rest term
          | some ec, some et, some ef =>
              symExecInsts (m.insert ins.dst (.select ec et ef)) effsRev nextEff rest term
          | _, _, _ => none
      | .divS a b =>
          match m.find? a, m.find? b with
          | some ea, some eb =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.divS ea eb :: effsRev) (nextEff + 1) rest term
          | _, _ => none
      | .remS a b =>
          match m.find? a, m.find? b with
          | some ea, some eb =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.remS ea eb :: effsRev) (nextEff + 1) rest term
          | _, _ => none
      | .checkBounds idx len =>
          match m.find? idx, m.find? len with
          | some ei, some el =>
              let eff := SymEff.checkBounds ei el
              if symEffAlwaysSafe eff then
                symExecInsts (m.insert ins.dst ei) effsRev nextEff rest term
              else
                symExecInsts (m.insert ins.dst (.eff nextEff)) (eff :: effsRev) (nextEff + 1) rest term
          | _, _ => none
      | .checkTag v tag =>
          match m.find? v with
          | some ev =>
              let eff := SymEff.checkTag ev tag
              if symEffAlwaysSafe eff then
                symExecInsts (m.insert ins.dst ev) effsRev nextEff rest term
              else
                symExecInsts (m.insert ins.dst (.eff nextEff)) (eff :: effsRev) (nextEff + 1) rest term
          | none => none
      | .load base off width =>
          match m.find? base with
          | some eb =>
              let addr := normBin .add eb (.const off)
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.load addr width :: effsRev) (nextEff + 1) rest term
          | none => none
      | .loadx base idx scale off width =>
          match m.find? base, m.find? idx with
          | some eb, some ei =>
              let addr := normBin .add (normBin .add eb (.const off)) (normBin .mul ei (.const scale))
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.load addr width :: effsRev) (nextEff + 1) rest term
          | _, _ => none
      | .store base off val width =>
          match m.find? base, m.find? val with
          | some eb, some ev =>
              let addr := normBin .add eb (.const off)
              symExecInsts (m.insert ins.dst ev) (.store addr ev width :: effsRev) (nextEff + 1) rest term
          | _, _ => none
      | .call callee args =>
          match symLookupList m args with
          | some eargs =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.call callee eargs :: effsRev) (nextEff + 1) rest term
          | none => none
      | .checkSubtag _ _ | .isTag _ _ | .isSubtag _ _ => none
      | .callRt sym args =>
          if isSpecialRtSym sym then none
          else match symLookupList m args with
          | some eargs =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.callRt sym eargs :: effsRev) (nextEff + 1) rest term
          | none => none
      | .strByte _ _ _ => none
      | .printI64 v =>
          match m.find? v with
          | some ev =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.printI64 ev :: effsRev) (nextEff + 1) rest term
          | none => none
      | .allocFresh sz =>
          match m.find? sz with
          | some es =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.allocFresh es :: effsRev) (nextEff + 1) rest term
          | none => none
      | .reuseInPlace buf sz =>
          match m.find? buf, m.find? sz with
          | some eb, some es =>
              symExecInsts (m.insert ins.dst (.eff nextEff)) (.reuseInPlace eb es :: effsRev) (nextEff + 1) rest term
          | _, _ => none
      | .nop =>
          symExecInsts m effsRev nextEff rest term
      | .callIndirect _ _ | .rawPtrEq _ _ => none

def initSymMap (params : List VarId) : NatMap SymExpr :=
  let rec go (idx : Nat) (acc : NatMap SymExpr) : List VarId → NatMap SymExpr
    | [] => acc
    | p :: ps => go (idx + 1) (acc.insert p (.slot idx)) ps
  go 0 .empty params

/-- O(p log p) `NatMap`-backed distinctness check for variable/register/local IDs. -/
def varsDistinctAux (seen : NatMap Unit) : List VarId → Bool
  | [] => true
  | v :: vs =>
      match seen.find? v with
      | some _ => false
      | none => varsDistinctAux (seen.insert v ()) vs

def varsDistinct (vs : List VarId) : Bool := varsDistinctAux .empty vs

private theorem varsDistinctAux_not_mem (vs : List VarId) :
    ∀ (seen : NatMap Unit) (x : VarId),
      varsDistinctAux seen vs = true → seen.find? x = some () → vs.contains x = false := by
  induction vs with | nil => intro _ _ _ _; rfl | cons v vs ih =>
      intro seen x hd hs; simp only [varsDistinctAux] at hd; cases hv : seen.find? v with
      | some _ => simp [hv] at hd | none =>
          simp only [hv] at hd; have hne : (x == v) = false := by
            by_cases hxv : x = v
            · subst hxv; rw [hs] at hv; cases hv
            · simp [BEq.beq, hxv]
          have hnx : (seen.insert v ()).find? x = some () := by rw [NatMap.find?_insert, hne]; exact hs
          simp only [List.contains_cons, Bool.or_eq_false_iff]; exact (.intro hne (ih (seen.insert v ()) x hd hnx))

private theorem varsDistinctAux_mono (vs : List VarId) :
    ∀ (s1 s2 : NatMap Unit),
      (∀ k, s1.find? k = some () → s2.find? k = some ()) →
      varsDistinctAux s2 vs = true → varsDistinctAux s1 vs = true := by
  induction vs with | nil => intro _ _ _ _; rfl | cons v vs ih =>
      intro s1 s2 hsub hd; simp only [varsDistinctAux] at hd |-
      cases hv2 : s2.find? v with | some _ => simp [hv2] at hd | none =>
          simp only [hv2] at hd; have hv1 : s1.find? v = none := by
            cases hf : s1.find? v with
            | none => rfl | some u => cases u; have := hsub v hf; rw [hv2] at this; cases this
          simp only [hv1]; exact ih (s1.insert v ()) (s2.insert v ()) (fun k hk => by
            rw [NatMap.find?_insert] at hk |-; cases hkv : (k == v) with
            | true => simp [hkv] at hk |- | false => simp [hkv] at hk |-; exact hsub k hk) hd

theorem varsDistinct_cons (v : VarId) (vs : List VarId) (h : varsDistinct (v :: vs) = true) :
    vs.contains v = false ∧ varsDistinct vs = true := by
  simp only [varsDistinct, varsDistinctAux] at h ⊢
  have h0 : (NatMap.empty : NatMap Unit).find? v = none := rfl
  simp only [h0] at h
  refine ⟨varsDistinctAux_not_mem vs (NatMap.empty.insert v ()) v h (by rw [NatMap.find?_insert]; simp), ?_⟩
  exact varsDistinctAux_mono vs .empty (NatMap.empty.insert v ()) (fun _ hk => by cases hk) h

/-- Fast kernel-friendly 10-bit string hash (0..1023, pure `Nat` on `Char.toNat`). -/
def tvStrHash10 (s : String) : Nat :=
  s.toList.foldl (fun h c => (h * 31 + c.toNat) % 1024) 17

/-- O(log N) `NatMap`-backed hash-bucketed string map shared across all TV kernel stages. -/
structure TvStrMap (α : Type) where
  buckets : NatMap (List (String × α)) := .empty

def TvStrMap.insert {α : Type} (m : TvStrMap α) (k : String) (v : α) : TvStrMap α :=
  let h := tvStrHash10 k
  let prev := (m.buckets.find? h).getD []
  { buckets := m.buckets.insert h ((k, v) :: prev.filter (fun p => p.1 != k)) }

def TvStrMap.find? {α : Type} (m : TvStrMap α) (k : String) : Option α :=
  match m.buckets.find? (tvStrHash10 k) with
  | none => none
  | some ps => (ps.find? (fun p => p.1 == k)).map Prod.snd

def TvStrMap.ofList {α : Type} (xs : List (String × α)) : TvStrMap α :=
  xs.foldl (fun acc p => acc.insert p.1 p.2) {}

private theorem TvStrMap.find?_insert_eq {α : Type} (m : TvStrMap α) (k q : String) (v : α) :
    (m.insert k v).find? q = if q == k then some v else m.find? q := by
  simp only [TvStrMap.insert, TvStrMap.find?, NatMap.find?_insert]
  by_cases hqk : q = k
  · subst hqk; simp
  . have hqkb : (q == k) = false := beq_false_of_ne hqk; simp only [hqkb, Bool.false_eq_true, ite_false]
    by_cases hh : (tvStrHash10 q == tvStrHash10 k) = true
    . simp only [hh, ite_true]; have hheq : tvStrHash10 q = tvStrHash10 k := beq_iff_eq.mp hh
      rw [<- hheq]; cases hm : m.buckets.find? (tvStrHash10 q) with
      | none => have hkq : (k == q) = false := beq_false_of_ne (Ne.symm hqk); simp [Option.getD, hkq] | some ps =>
          simp only [Option.getD_some, List.find?_cons]; have hkq : (k == q) = false := beq_false_of_ne (Ne.symm hqk)
          simp only [hkq]; have hfilt : (ps.filter (fun p => p.1 != k)).find? (fun p => p.1 == q) =
              ps.find? (fun p => p.1 == q) := by
            clear hm
            induction ps with | nil => rfl | cons p rest ih =>
                simp only [List.filter_cons, List.find?_cons]; by_cases hpk : p.1 = k
                · have hpq : (p.1 == q) = false := by rw [hpk]; exact hkq
                  have hpkb : (p.1 != k) = false := by simp [hpk]
                  simp [hpkb, hpq, ih]
                . have hpkb : (p.1 != k) = true := bne_iff_ne.mpr hpk; simp only [hpkb, ite_true, List.find?_cons]
                  cases (p.1 == q) <;> simp [ih]
          rw [hfilt]
    . have hhf : (tvStrHash10 q == tvStrHash10 k) = false := Bool.eq_false_iff.mpr hh; simp [hhf]

/-- O(F) string distinctness check via `TvStrMap` (kills duplicate/colliding function names!). -/
def fnNamesDistinctAux (seen : TvStrMap Unit) : List String → Bool
  | [] => true
  | nm :: rest =>
      match seen.find? nm with
      | some _ => false
      | none => fnNamesDistinctAux (seen.insert nm ()) rest

def fnNamesDistinct (nms : List String) : Bool := fnNamesDistinctAux {} nms

/-- O(B log B) `NatMap` block index preserving first-match semantics of `findBlk?`. -/
def buildAirBlkMap : List AirBlk → NatMap AirBlk
  | [] => .empty
  | b :: rest => (buildAirBlkMap rest).insert b.blkId b

theorem buildAirBlkMap_find? (blks : List AirBlk) (bid : BlockId) :
    (buildAirBlkMap blks).find? bid = blks.find? (fun b => b.blkId == bid) := by
  induction blks with | nil => rfl | cons b rest ih =>
      simp only [buildAirBlkMap, NatMap.find?_insert, List.find?_cons]; by_cases h : bid = b.blkId
      · subst h; simp
      · have h1 : (bid == b.blkId) = false := beq_false_of_ne h
        have h2 : (b.blkId == bid) = false := beq_false_of_ne (Ne.symm h); simp [h1, h2, ih]

/-- O(F) `TvStrMap` function index preserving first-match semantics of `findFn?`. -/
def buildAirFnMap : List AirFn → TvStrMap AirFn
  | [] => {}
  | f :: rest => (buildAirFnMap rest).insert f.name f

theorem buildAirFnMap_find? (fs : List AirFn) (nm : String) :
    (buildAirFnMap fs).find? nm = fs.find? (fun f => f.name == nm) := by
  induction fs with | nil => rfl | cons f rest ih =>
      simp only [buildAirFnMap, TvStrMap.find?_insert_eq, List.find?_cons]; by_cases h : nm = f.name
      · subst h; simp
      · have h1 : (nm == f.name) = false := beq_false_of_ne h
        have h2 : (f.name == nm) = false := beq_false_of_ne (Ne.symm h); simp [h1, h2, ih]

/-- CFG-aware exclusive ownership check across all blocks of a function. -/
def intersectVars (a b : List VarId) : List VarId :=
  a.filter (fun v => b.contains v)

def checkBlkOwnership (b : AirBlk) (initExcl : List VarId) (returnsUnique : Bool) : Option (List VarId) :=
  match checkExclusiveList initExcl b.insts with
  | none => none
  | some outExcl =>
      match b.term with
      | .ret [v] =>
          if returnsUnique && !outExcl.contains v then none else some outExcl
      | _ => some outExcl

def checkFnOwnership (f : AirFn) : Bool :=
  -- Propagate exclusive set conservatively: entry starts with empty excl (unless freshly allocated inside),
  -- non-entry blocks start with empty excl (or intersection of predecessor out-excl sets).
  -- Every block must pass `checkBlkOwnership` with zero aliasing reuse violation!
  let rec go (blks : List AirBlk) : Bool :=
    match blks with
    | [] => true
    | b :: rest =>
        match checkBlkOwnership b [] f.returnsUnique with
        | none => false
        | some _ => go rest
  go f.blks


/-- Check whether a block only uses `.br` to targets with empty params (or `.jmp` to any block). -/
def blkTermSafeForSym (fn : AirFn) (b : AirBlk) : Bool :=
  match b.term with
  | .br _ tb fb =>
      match findBlk? fn tb, findBlk? fn fb with
      | some bt, some bf => bt.params.isEmpty && bf.params.isEmpty &&
          -- For `.br` without block params, target blocks must be closed under no free vars (params=[])
          (symExecInsts .empty [] 0 bt.insts bt.term).isSome &&
          (symExecInsts .empty [] 0 bf.insts bf.term).isSome
      | _, _ => false
  | _ => true


/-- Symbolic agreement invariant between `NatMap SymExpr` and concrete `AirEnv`. -/
def SymAgrees (slots effEnv : Nat → Option Int64) (m : NatMap SymExpr) (env : AirEnv) : Prop :=
  ∀ v e, m.find? v = some e → ∃ val, evalSym slots effEnv e = some val ∧ env v = some val

def FreshEffs (k : Nat) : SymExpr → Prop
  | .slot _ | .const _ => True
  | .eff i => i < k
  | .un _ a => FreshEffs k a
  | .bin _ a b => FreshEffs k a ∧ FreshEffs k b
  | .select c t f => FreshEffs k c ∧ FreshEffs k t ∧ FreshEffs k f

def MapFresh (k : Nat) (m : NatMap SymExpr) : Prop :=
  ∀ v e, m.find? v = some e → FreshEffs k e

theorem evalSym_setEff_irrel (slots effEnv : Nat → Option Int64) (k : Nat) (val : Int64)
    (e : SymExpr) (hf : FreshEffs k e) :
    evalSym slots (fun i => if i == k then some val else effEnv i) e = evalSym slots effEnv e := by
  induction e with
  | slot _ | const _ => rfl | eff i =>
      simp only [FreshEffs] at hf; have hne : (i == k) = false := by
        by_cases h : i = k
        · omega
        · simp [BEq.beq, h]
      simp [evalSym, hne]
  | un _ a ih => rw [evalSym, evalSym, ih hf] | bin _ a b iha ihb => rw [evalSym, evalSym, iha hf.1, ihb hf.2]
  | select c t f ihc iht ihf => rw [evalSym, evalSym, ihc hf.1, iht hf.2.1, ihf hf.2.2]

theorem freshEffs_mono {k1 k2 : Nat} (hle : k1 ≤ k2) {e : SymExpr} (h : FreshEffs k1 e) :
    FreshEffs k2 e := by
  induction e with
  | slot _ | const _ => trivial | eff i => simp only [FreshEffs] at h |-; omega
  | un _ a ih => exact ih h | bin _ a b iha ihb => exact (.intro (iha h.1) (ihb h.2))
  | select c t f ihc iht ihf => exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩

theorem normUn_fresh (k : Nat) (op : PureUnOp) (a : SymExpr) (ha : FreshEffs k a) :
    FreshEffs k (normUn op a) := by
  cases a <;> simp [normUn, FreshEffs] at ha ⊢ <;> exact ha

private theorem normMulConstFlat_fresh (k : Nat) (c : Int64) (u : SymExpr) (hu : FreshEffs k u) :
    FreshEffs k (normMulConstFlat c u) := by
  simp only [normMulConstFlat]; split; exact hu; split; exact ⟨hu, trivial⟩; exact ⟨trivial, hu⟩

private theorem normMulConst_fresh (k : Nat) (c : Int64) (e : SymExpr) (he : FreshEffs k e) :
    FreshEffs k (normMulConst c e) := by
  cases e with
  | const _ => trivial | bin bop a b =>
      cases bop with
      | mul =>
          cases a with | const _ => simp only [normMulConst]; exact normMulConstFlat_fresh k _ b he.2 | _ =>
              cases b with
              | const _ => simp only [normMulConst]; exact normMulConstFlat_fresh k _ _ he.1
              | _ => simp only [normMulConst]; exact normMulConstFlat_fresh k c _ he
      | _ => simp only [normMulConst]; exact normMulConstFlat_fresh k c _ he
  | slot _ | un _ _ | select _ _ _ | eff _ => simp only [normMulConst]; exact normMulConstFlat_fresh k c _ he

private theorem normBinCore_fresh (k : Nat) (op : PureBinOp) (x y : SymExpr)
    (hx : FreshEffs k x) (hy : FreshEffs k y) :
    FreshEffs k (normBinCore op x y) := by
  cases op with
  | add =>
      have hAC : ∀ c u, FreshEffs k u → FreshEffs k (normAddConst c u) := by
        intro c u hu; unfold normAddConst; split; exact hu; split; exact ⟨trivial, hu⟩; exact ⟨hu, trivial⟩
      have hMRF : ∀ a b, FreshEffs k a → FreshEffs k b → FreshEffs k (normAddMulR a b) := by
        intro a b ha hb; unfold normAddMulR; cases b with
        | bin bop2 u2 w2 =>
            cases bop2 with
            | mul =>
                cases u2 with
                | const _ => dsimp only; split <;> first | exact normMulConst_fresh k _ w2 hb.2 | exact ⟨ha, hb⟩
                | _ =>
                    cases w2 with
                    | const _ => dsimp only; split <;> first | exact normMulConst_fresh k _ _ hb.1 | exact ⟨ha, hb⟩
                    | _ => exact ⟨ha, hb⟩
            | _ => exact ⟨ha, hb⟩
        | _ => exact ⟨ha, hb⟩
      have hMFF : ∀ a b, FreshEffs k a → FreshEffs k b → FreshEffs k (normAddMulFactor a b) := by
        intro a b ha hb; unfold normAddMulFactor; cases a with
        | bin bop1 u1 w1 =>
            cases bop1 with
            | mul =>
                cases u1 with
                | const _ => dsimp only; split <;> first | exact normMulConst_fresh k _ w1 ha.2 | exact ⟨ha, hb⟩
                | _ =>
                    cases w1 with
                    | const _ => dsimp only; split <;> first | exact normMulConst_fresh k _ _ ha.1 | exact ⟨ha, hb⟩
                    | _ => exact hMRF _ b ha hb
            | _ => exact hMRF _ b ha hb
        | _ => exact hMRF _ b ha hb
      simp only [normBinCore, normAdd]; cases x with
      | const _ =>
          dsimp only; split
          · exact hy
          · cases y with
            | bin bop a b =>
                cases bop with
                | add =>
                    cases b with
                    | const _ => exact hAC _ a hy.1
                    | _ => cases a with | const _ => exact hAC _ _ hy.2 | _ => exact ⟨trivial, hy⟩
                | _ => exact ⟨trivial, hy⟩
            | _ => exact ⟨trivial, hy⟩
      | bin bop u w =>
          cases bop with
          | add =>
              cases w with
              | const _ => cases y with | const _ => exact hAC _ u hx.1 | _ => exact hMFF _ _ hx hy
              | _ =>
                  cases u with
                  | const _ => cases y with | const _ => exact hAC _ _ hx.2 | _ => exact hMFF _ _ hx hy
                  | _ =>
                      cases y with
                      | const _ => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
                      | _ => exact hMFF _ _ hx hy
          | _ =>
              cases y with
              | const _ => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
              | _ => exact hMFF _ _ hx hy
      | _ =>
          cases y with
          | const _ => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
          | _ => exact hMFF _ _ hx hy
  | sub =>
      simp only [normBinCore, normSub]; cases y with
      | const _ => dsimp only; split; exact hx; split; exact (.intro trivial hx); exact (.intro hx trivial) | _ =>
          cases x with
          | const _ => dsimp only; split; exact hy; exact (.intro hx hy) | bin bop u w =>
              cases bop with
              | mul =>
                  cases u with
                  | const _ => dsimp only; split <;> first | exact normMulConst_fresh k _ w hx.2 | exact ⟨hx, hy⟩
                  | _ =>
                      cases w with
                      | const _ => dsimp only; split <;> first | exact normMulConst_fresh k _ _ hx.1 | exact ⟨hx, hy⟩
                      | _ => exact ⟨hx, hy⟩
              | _ => exact ⟨hx, hy⟩
          | _ => exact ⟨hx, hy⟩
  | mul =>
      simp only [normBinCore, normMul]; cases x with
      | const c => dsimp only; split <;> first | exact hy | exact ⟨trivial, hy⟩
      | _ =>
          cases y with
          | const c => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
          | _ => exact ⟨hx, hy⟩
  | bitOr =>
      simp only [normBinCore, normBitOr]; cases x with
      | const c => dsimp only; split <;> first | exact hy | exact ⟨trivial, hy⟩
      | _ =>
          cases y with
          | const c => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
          | _ => exact ⟨hx, hy⟩
  | bitXor =>
      simp only [normBinCore, normBitXor]; cases x with
      | const c =>
          dsimp only; split
          · exact hy
          · cases y with
            | bin bop a b =>
                cases bop with
                | bitXor =>
                    cases b with
                    | const _ => dsimp only; split <;> first | exact hy.1 | exact ⟨trivial, hy⟩
                    | _ => cases a with
                      | const _ => dsimp only; split <;> first | exact hy.2 | exact ⟨trivial, hy⟩
                      | _ => exact ⟨trivial, hy⟩
                | _ => exact ⟨trivial, hy⟩
            | _ => exact ⟨trivial, hy⟩
      | bin bop a b =>
          cases y with
          | const c =>
              dsimp only; split
              · exact hx
              · cases bop with
                | bitXor =>
                    cases b with
                    | const _ => dsimp only; split <;> first | exact hx.1 | exact ⟨hx, trivial⟩
                    | _ => cases a with
                      | const _ => dsimp only; split <;> first | exact hx.2 | exact ⟨hx, trivial⟩
                      | _ => exact ⟨hx, trivial⟩
                | _ => exact ⟨hx, trivial⟩
          | _ => exact ⟨hx, hy⟩
      | slot _ | eff _ | un _ _ | select _ _ _ =>
          cases y with
          | const c => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
          | _ => exact ⟨hx, hy⟩
  | bitAnd =>
      have hAC : ∀ c u, FreshEffs k u → FreshEffs k (normBitAndConst c u) := by
        intro c u hu; unfold normBitAndConst; split; exact hu; split; exact ⟨trivial, hu⟩; exact ⟨hu, trivial⟩
      simp only [normBinCore, normBitAnd]; split
      · exact hx
      · cases x with
        | const c =>
            dsimp only; split
            · exact hy
            · cases y with
              | bin bop a b =>
                  cases bop with
                  | bitAnd =>
                      cases b with
                      | const _ => exact hAC _ a hy.1
                      | _ => cases a with | const _ => exact hAC _ _ hy.2 | _ => exact ⟨trivial, hy⟩
                  | _ => exact ⟨trivial, hy⟩
              | un uop u =>
                  cases uop with
                  | zext32 =>
                      dsimp only; split
                      · exact hAC _ u hy
                      · exact ⟨trivial, hy⟩
                  | _ => exact ⟨trivial, hy⟩
              | _ => exact ⟨trivial, hy⟩
        | bin bop a b =>
            cases y with
            | const c =>
                dsimp only; split
                · exact hx
                · cases bop with
                  | bitAnd =>
                      cases b with
                      | const _ => exact hAC _ a hx.1
                      | _ => cases a with | const _ => exact hAC _ _ hx.2 | _ => exact ⟨hx, trivial⟩
                  | _ => exact ⟨hx, trivial⟩
            | _ => exact ⟨hx, hy⟩
        | un uop u =>
            cases y with
            | const c =>
                dsimp only; split
                · exact hx
                · cases uop with
                  | zext32 =>
                      dsimp only; split
                      · exact hAC _ u hx
                      · exact ⟨hx, trivial⟩
                  | _ => exact ⟨hx, trivial⟩
            | _ => exact ⟨hx, hy⟩
        | slot _ | eff _ | select _ _ _ =>
            cases y with | const c => dsimp only; split; exact hx; exact (.intro hx trivial) | _ => exact (.intro hx hy)
  | shl =>
      simp only [normBinCore, normShl]; cases y with
      | const sh => dsimp only; split <;> first | exact hx | exact normMulConst_fresh k _ x hx
      | _ => exact ⟨hx, hy⟩
  | shrU =>
      simp only [normBinCore, normShrU]; cases y with
      | const sh => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
      | _ => exact ⟨hx, hy⟩
  | shrS =>
      simp only [normBinCore, normShrS]; cases y with
      | const sh => dsimp only; split <;> first | exact hx | exact ⟨hx, trivial⟩
      | _ => exact ⟨hx, hy⟩
  | sfSet =>
      simp only [normBinCore]; cases y with
      | const c => dsimp only; split <;> first | exact ⟨hx, trivial⟩ | exact ⟨hx, hy⟩
      | _ => exact ⟨hx, hy⟩
  | sfClr =>
      simp only [normBinCore]; cases y with
      | const c => dsimp only; split <;> first | exact ⟨hx, trivial⟩ | exact ⟨hx, hy⟩
      | _ => exact ⟨hx, hy⟩
  | eq | ne =>
      have hAC7 : ∀ u, FreshEffs k u → FreshEffs k (normBitAndConst 7 u) := by
        intro u hu; unfold normBitAndConst; split
        · exact hu
        · split
          · exact ⟨trivial, hu⟩
          · exact ⟨hu, trivial⟩
      have hOrdFr : ∀ (op0 : PureBinOp) (a b : SymExpr), FreshEffs k a → FreshEffs k b → FreshEffs k (ordCommBin op0 a b) := by
        intro op0 a b ha hb; unfold ordCommBin; dsimp only; split
        · exact ⟨hb, ha⟩
        · exact ⟨ha, hb⟩
      have hExtFr : ∀ (e u : SymExpr) (c : Int64), extractAddAnd7? e = some (u, c) → FreshEffs k e → FreshEffs k u := by
        intro e u c hext hf
        have hAdd : ∀ inner vu_c, extractAddConst? inner = some vu_c → FreshEffs k inner → FreshEffs k vu_c.1 := by
          intro inner vu_c hA hfi; unfold extractAddConst? at hA; split at hA
          · cases hA; exact hfi.1
          · cases hA; exact hfi.2
          · cases hA
        unfold extractAddAnd7? at hext; split at hext
        · split at hext
          · exact hAdd _ (u, c) hext hf.2
          · cases hext
        · split at hext
          · exact hAdd _ (u, c) hext hf.1
          · cases hext
        · cases hext
      simp only [normBinCore, normEqTag]; cases x with
      | const _ =>
          dsimp only; split
          · cases hext : extractAddAnd7? y with
            | none => exact ⟨trivial, hy⟩
            | some uc => exact hOrdFr _ _ _ (hAC7 uc.1 (hExtFr y uc.1 uc.2 hext hy)) trivial
          · exact ⟨trivial, hy⟩
      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
          cases y with
          | const _ =>
              dsimp only; split
              · cases hext : extractAddAnd7? _ with
                | none => exact ⟨hx, trivial⟩
                | some uc => exact hOrdFr _ _ _ (hAC7 uc.1 (hExtFr _ uc.1 uc.2 hext hx)) trivial
              · exact ⟨hx, trivial⟩
          | _ => exact ⟨hx, hy⟩
  | mulh | ltS | leS | gtS | geS | ltU | leU | gtU | geU => simp only [normBinCore]; exact (.intro hx hy)

private theorem normBin_fresh (k : Nat) (op : PureBinOp) (a b : SymExpr)
    (ha : FreshEffs k a) (hb : FreshEffs k b) :
    FreshEffs k (normBin op a b) := by
  cases a with
  | const _ =>
      cases b with | const _ => trivial | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
          simp only [normBin]; split
          · exact normBinCore_fresh k op _ _ hb ha
          · exact normBinCore_fresh k op _ _ ha hb
  | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
      simp only [normBin]; split
      · exact normBinCore_fresh k op b _ hb ha
      · exact normBinCore_fresh k op _ b ha hb

private theorem symLookupList_eval (slots effEnv : Nat → Option Int64) (m : NatMap SymExpr) (env : AirEnv)
    (hag : SymAgrees slots effEnv m env) (vs : List VarId) (es : List SymExpr)
    (hl : symLookupList m vs = some es) :
    ∃ vals, es.mapM (evalSym slots effEnv) = some vals ∧ evalVars env vs = some vals := by
  induction vs generalizing es with
  | nil => simp [symLookupList] at hl; subst hl; exact (.intro ([]) (.intro rfl rfl)) | cons v rest ih =>
      simp only [symLookupList] at hl; cases hv : m.find? v with | none => simp [hv] at hl | some e =>
          cases hr : symLookupList m rest with | none => simp [hv, hr] at hl | some es' =>
              simp [hv, hr] at hl; subst hl; cases (hag v e hv); rename_i val hpat202; cases hpat202; rename_i hve hvv
              obtain ⟨vals, hm, hvr⟩ := ih es' hr
              exact ⟨val :: vals, by simp [List.mapM_cons, hve, hm], by simp [evalVars, hvv, hvr]⟩

private theorem symAgrees_insert (slots effEnv : Nat → Option Int64) (m : NatMap SymExpr) (env : AirEnv)
    (hag : SymAgrees slots effEnv m env) (dst : VarId) (e : SymExpr) (val : Int64)
    (he : evalSym slots effEnv e = some val) :
    SymAgrees slots effEnv (m.insert dst e) (envSet env dst val) := by
  intro v e' hf
  rw [NatMap.find?_insert] at hf
  by_cases hv : v == dst
  · simp [hv] at hf; subst hf; exact ⟨val, he, by simp [envSet, hv]⟩
  . simp [hv] at hf; cases (hag v e' hf); rename_i w hpat206; cases hpat206; rename_i hw1 hw2
    exact ⟨w, hw1, by simp [envSet, hv, hw2]⟩

private theorem symAgrees_stepEff (slots effEnv : Nat → Option Int64) (m : NatMap SymExpr) (env : AirEnv)
    (k : Nat) (hag : SymAgrees slots effEnv m env) (hfr : MapFresh k m) (dst : VarId) (val : Int64) :
    SymAgrees slots (fun i => if i == k then some val else effEnv i)
      (m.insert dst (.eff k)) (envSet env dst val) := by
  intro v e' hf
  rw [NatMap.find?_insert] at hf
  by_cases hv : v == dst
  · simp [hv] at hf; subst hf; exact ⟨val, by simp [evalSym], by simp [envSet, hv]⟩
  . simp [hv] at hf; cases (hag v e' hf); rename_i w hpat207; cases hpat207; rename_i hw1 hw2
    exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv k val e' (hfr v e' hf)]; exact hw1, by simp [envSet, hv, hw2]⟩

theorem mapFresh_insert (k : Nat) (m : NatMap SymExpr) (hfr : MapFresh k m)
    (dst : VarId) (e : SymExpr) (he : FreshEffs k e) :
    MapFresh k (m.insert dst e) := by
  intro v e' hf
  rw [NatMap.find?_insert] at hf
  by_cases hv : v == dst
  · simp [hv] at hf; subst hf; exact he
  · simp [hv] at hf; exact hfr v e' hf

theorem mapFresh_mono {k1 k2 : Nat} (hle : k1 ≤ k2) {m : NatMap SymExpr} (h : MapFresh k1 m) :
    MapFresh k2 m :=
  fun v e hf => freshEffs_mono hle (h v e hf)

/-- Concrete evaluation of a symbolic block trace `(effs, term)` over AIR. -/
def evalSymBlock (mod : AirMod) (fn : AirFn) (slots : Nat → Option Int64)
    (effs : List SymEff) (effIdx : Nat) (effEnv : Nat → Option Int64)
    (term : SymTerm) (st : AirState) (fuel : Nat) : EvalRes :=
  match effs with
  | [] =>
      match term with
      | .ret es =>
          match es.mapM (evalSym slots effEnv) with
          | some vals => .done (.ret vals st.trace)
          | none => .done .ub
      | .jmp tgt es =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match findBlk? fn tgt, es.mapM (evalSym slots effEnv) with
              | some b, some argVals =>
                  match envBindList emptyEnv b.params argVals with
                  | some env' => evalAirInsts mod fn b.insts b.term env' st fuel'
                  | none => .done .ub
              | _, _ => .done .ub
      | .br ec tb fb =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match evalSym slots effEnv ec with
              | none => .done .ub
              | some cv =>
                  let tgt := if cv != 0 then tb else fb
                  match findBlk? fn tgt with
                  | some b =>
                      if b.params.isEmpty then evalAirInsts mod fn b.insts b.term emptyEnv st fuel'
                      else .done .ub
                  | none => .done .ub
      | .tailcall callee es =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match es.mapM (evalSym slots effEnv) with
              | some argVals => evalAirFn mod callee argVals st fuel'
              | none => .done .ub
      | .trap k => .done (.trap k st.trace)
  | e :: rest =>
      let setEff (v : Int64) : Nat → Option Int64 :=
        fun k => if k == effIdx then some v else effEnv k
      match e with
      | .divS ea eb =>
          match evalSym slots effEnv ea, evalSym slots effEnv eb with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.trace)
              else evalSymBlock mod fn slots rest (effIdx + 1) (setEff (tvDivS64 va vb)) term st fuel
          | _, _ => .done .ub
      | .remS ea eb =>
          match evalSym slots effEnv ea, evalSym slots effEnv eb with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.trace)
              else evalSymBlock mod fn slots rest (effIdx + 1) (setEff (tvRemS64 va vb)) term st fuel
          | _, _ => .done .ub
      | .checkBounds ei el =>
          match evalSym slots effEnv ei, evalSym slots effEnv el with
          | some vi, some vl =>
              if vi.toInt < 0 || vi.toInt ≥ vl.toInt then .done (.trap .boundsFail st.trace)
              else evalSymBlock mod fn slots rest (effIdx + 1) (setEff vi) term st fuel
          | _, _ => .done .ub
      | .checkTag ev tag =>
          match evalSym slots effEnv ev with
          | some vv =>
              if (vv.toUInt64 &&& 7).toNat != tag then .done (.trap .tagFail st.trace)
              else evalSymBlock mod fn slots rest (effIdx + 1) (setEff vv) term st fuel
          | none => .done .ub
      | .load eaddr width =>
          match evalSym slots effEnv eaddr with
          | some va =>
              let rv := memReadBytes st.mem va width
              evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term st fuel
          | none => .done .ub
      | .store eaddr eval width =>
          match evalSym slots effEnv eaddr, evalSym slots effEnv eval with
          | some va, some vv =>
              let mem' := memWriteBytes st.mem va vv width
              evalSymBlock mod fn slots rest (effIdx + 1) (setEff vv) term { st with mem := mem' } fuel
          | _, _ => .done .ub
      | .call callee eargs =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match eargs.mapM (evalSym slots effEnv) with
              | none => .done .ub
              | some argVals =>
                  match evalAirFn mod callee argVals st fuel' with
                  | .timeout => .timeout
                  | .done .ub => .done .ub
                  | .done (.trap k tr) => .done (.trap k tr)
                  | .done (.ret rvs tr') =>
                      match rvs with
                      | [rv] =>
                          evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term
                            { st with trace := tr' } fuel'
                      | _ => .done .ub
      | .callRt sym eargs =>
          match eargs.mapM (evalSym slots effEnv) with
          | none => .done .ub
          | some argVals =>
              let rv := rtCallStepVal sym argVals st.rtSeq
              evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term { st with rtSeq := st.rtSeq + 1 } fuel
      | .printI64 ev =>
          match evalSym slots effEnv ev with
          | some vv =>
              evalSymBlock mod fn slots rest (effIdx + 1) (setEff vv) term
                { st with trace := st.trace ++ [vv] } fuel
          | none => .done .ub
      | .allocFresh es =>
          match evalSym slots effEnv es with
          | some vs =>
              let ptr := st.nextAlloc
              let next := ptr + (if vs.toInt > 0 then vs else 8)
              evalSymBlock mod fn slots rest (effIdx + 1) (setEff ptr) term
                { st with nextAlloc := next } fuel
          | none => .done .ub
      | .reuseInPlace eb _ =>
          match evalSym slots effEnv eb with
          | some vb =>
              evalSymBlock mod fn slots rest (effIdx + 1) (setEff vb) term st fuel
          | none => .done .ub
      | .tvecLen sym ev stCode =>
          match evalSym slots effEnv ev with
          | some vv =>
              if tvAnd64 vv 7 == 5 && tvAnd64 (memReadBytes st.mem (vv + (-5)) 8) 248 == Int64.ofNat stCode then
                let rv := tvShl64 (memReadBytes st.mem (vv + 3) 8) 3
                evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term st fuel
              else
                let rv := rtCallStepVal sym [vv] st.rtSeq
                evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term { st with rtSeq := st.rtSeq + 1 } fuel
          | none => .done .ub
      | .i64Clz ev =>
          match evalSym slots effEnv ev with
          | some vv =>
              if tvAnd64 vv 7 == 0 then
                let rv := tvShl64 (tvClz64 (tvShrS64 vv 3)) 3
                evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term st fuel
              else
                let rv := rtCallStepVal "rt_b_i64_clz" [vv] st.rtSeq
                evalSymBlock mod fn slots rest (effIdx + 1) (setEff rv) term { st with rtSeq := st.rtSeq + 1 } fuel
          | none => .done .ub

/-- Soundness of `symEffAlwaysSafe`: when `true`, the check CANNOT trap! -/
private theorem symEffAlwaysSafe_checkBounds (slots effEnv : Nat → Option Int64) (ei el : SymExpr)
    (vi vl : Int64) (hi : evalSym slots effEnv ei = some vi) (hl : evalSym slots effEnv el = some vl)
    (hsafe : symEffAlwaysSafe (.checkBounds ei el) = true) :
    (vi.toInt < 0 || vi.toInt ≥ vl.toInt) = false := by
  cases ei <;> cases el <;> simp [symEffAlwaysSafe] at hsafe
  rename_i ci cl
  simp [evalSym] at hi hl; subst hi; subst hl
  have h1 : ci.toInt ≥ 0 := hsafe.1
  have h2 : ci.toInt < cl.toInt := hsafe.2
  have h3 : ¬ (ci.toInt < 0) := by omega
  have h4 : ¬ (ci.toInt ≥ cl.toInt) := by omega
  simp [h3, h4]

private theorem symEffAlwaysSafe_checkTag (slots effEnv : Nat → Option Int64) (ev : SymExpr) (tag : Nat)
    (vv : Int64) (hv : evalSym slots effEnv ev = some vv)
    (hsafe : symEffAlwaysSafe (.checkTag ev tag) = true) :
    ((vv.toUInt64 &&& 7).toNat != tag) = false := by
  cases ev with
  | const c => simp [symEffAlwaysSafe] at hsafe; simp [evalSym] at hv; subst hv; simp [bne, BEq.beq, hsafe] | un op a =>
      cases op <;> simp [symEffAlwaysSafe] at hsafe; subst hsafe
      simp [evalSym] at hv; cases hv; rename_i va hpat208; cases hpat208; rename_i _ hvv; subst hvv
      have h0 : ((tvFixWord va).toUInt64 &&& 7).toNat = 0 := fixWord_tag_zero va; simp [evalPureUn, h0]
  | slot _ | bin _ _ _ | select _ _ _ | eff _ => simp [symEffAlwaysSafe] at hsafe

def BrSafe (mod : AirMod) (fn : AirFn) (term : AirTerm) (fuel : Nat) : Prop :=
  match term with
  | .jmp tgt _ =>
      match findBlk? fn tgt with
      | some b =>
          ∀ e1 e2 vs st' f', f' < fuel →
            (match envBindList e1 b.params vs with
             | some e1' => evalAirInsts mod fn b.insts b.term e1' st' f'
             | none => .done .ub) =
            (match envBindList e2 b.params vs with
             | some e2' => evalAirInsts mod fn b.insts b.term e2' st' f'
             | none => .done .ub)
      | none => True
  | .br _ tb fb _ _ =>
      match findBlk? fn tb, findBlk? fn fb with
      | some bt, some bf =>
          bt.params.isEmpty = true ∧ bf.params.isEmpty = true ∧
          ∀ e1 e2 st' f', f' < fuel →
            evalAirInsts mod fn bt.insts bt.term e1 st' f' = evalAirInsts mod fn bt.insts bt.term e2 st' f' ∧
            evalAirInsts mod fn bf.insts bf.term e1 st' f' = evalAirInsts mod fn bf.insts bf.term e2 st' f'
      | _, _ => False
  | _ => True

private theorem brSafe_mono {mod : AirMod} {fn : AirFn} {term : AirTerm} {f1 f2 : Nat}
    (hle : f1 ≤ f2) (h : BrSafe mod fn term f2) : BrSafe mod fn term f1 := by
  cases term with
  | ret _ | tailcall _ _ | trap _ => trivial | jmp tgt _ =>
      simp only [BrSafe] at h |-; cases hb : findBlk? fn tgt with | none => simp only | some b =>
          simp only [hb] at h |-; exact fun e1 e2 vs st' f' hlt => h e1 e2 vs st' f' (Nat.lt_of_lt_of_le hlt hle)
  | br _ tb fb _ _ =>
      simp only [BrSafe] at h ⊢
      cases hbt : findBlk? fn tb <;> cases hbf : findBlk? fn fb <;> simp only [hbt, hbf] at h |-; all_goals try exact h
      exact ⟨h.1, h.2.1, fun e1 e2 st' f' hlt => h.2.2 e1 e2 st' f' (Nat.lt_of_lt_of_le hlt hle)⟩

/-- Core single-block symbolic-execution commutation lemma (0 sorry!). -/
theorem evalAirInsts_sym_eq :
    ∀ (insts : List AirInst) (mod : AirMod) (fn : AirFn) (term : AirTerm)
      (m : NatMap SymExpr) (effsRev : List SymEff) (nextEff : Nat) (res : SymBlkRes)
      (slots effEnv : Nat → Option Int64) (env : AirEnv) (st : AirState) (fuel : Nat),
      BrSafe mod fn term fuel →
      SymAgrees slots effEnv m env →
      MapFresh nextEff m →
      symExecInsts m effsRev nextEff insts term = some res →
      ∃ suffix, res.effs = effsRev.reverse ++ suffix ∧
        evalAirInsts mod fn insts term env st fuel =
          evalSymBlock mod fn slots suffix nextEff effEnv res.term st fuel := by
  intro insts
  induction insts with
  | nil =>
      intro mod fn term m effsRev nextEff res slots effEnv env st fuel hBr hag _ hsym; simp only [symExecInsts] at hsym
      cases term with
      | ret vs =>
          cases hvs : symLookupList m vs with | none => simp [hvs] at hsym | some es =>
              simp [hvs] at hsym; subst hsym
              obtain ⟨vals, hm, hv⟩ := symLookupList_eval slots effEnv m env hag vs es hvs
              exact ⟨[], by simp, by simp [evalAirInsts, evalSymBlock, hm, hv]⟩
      | jmp tgt args =>
          cases ha : symLookupList m args with | none => simp [ha] at hsym | some es =>
              simp [ha] at hsym; subst hsym
              obtain ⟨vals, hm, hv⟩ := symLookupList_eval slots effEnv m env hag args es ha
              refine (.intro ([]) (.intro (by simp) ?_)); cases fuel with
              | zero => simp [evalAirInsts, evalSymBlock] | succ f' =>
                  simp only [evalAirInsts, evalSymBlock, hm, hv]; simp only [BrSafe] at hBr
                  cases hb : findBlk? fn tgt with | none => simp | some b =>
                      simp only [hb] at hBr |-; exact hBr env emptyEnv vals st f' (Nat.lt_succ_self f')
      | br cond tb fb tArgs fArgs =>
          cases hte : tArgs.isEmpty <;> cases hfe : fArgs.isEmpty <;> simp [hte, hfe] at hsym
          cases hc : m.find? cond with | none => simp [hc] at hsym | some ec =>
              simp [hc] at hsym; subst hsym
              obtain ⟨cv, hce, hcv⟩ := hag cond ec hc
              refine (.intro ([]) (.intro (by simp) ?_)); cases fuel with
              | zero => simp [evalAirInsts, evalSymBlock] | succ f' =>
                  simp only [evalAirInsts, evalSymBlock, hce, hcv]; simp only [BrSafe] at hBr
                  cases hbt : findBlk? fn tb <;> cases hbf : findBlk? fn fb <;> simp [hbt, hbf] at hBr
                  cases hnz : (cv != 0)
                  · simp only [Bool.false_eq_true, ite_false, hbf, hfe, hBr.2.1, List.isEmpty_nil, ite_true]
                    exact (hBr.2.2 env emptyEnv st f' (Nat.lt_succ_self f')).2
                  · simp only [ite_true, hbt, hte, hBr.1, List.isEmpty_nil]
                    exact (hBr.2.2 env emptyEnv st f' (Nat.lt_succ_self f')).1
      | tailcall callee args =>
          cases ha : symLookupList m args with | none => simp [ha] at hsym | some es =>
              simp [ha] at hsym; subst hsym
              obtain ⟨vals, hm, hv⟩ := symLookupList_eval slots effEnv m env hag args es ha
              refine ⟨[], by simp, ?_⟩
              cases fuel <;> simp only [evalAirInsts, evalSymBlock, hm, hv] <;> rfl
      | trap k =>
          simp at hsym; subst hsym; exact ⟨[], by simp, by simp [evalAirInsts, evalSymBlock]⟩
  | cons ins rest ih =>
      intro mod fn term m effsRev nextEff res slots effEnv env st fuel hBr hag hfr hsym; cases hop : ins.op with
      | const64 c =>
          simp only [symExecInsts, hop] at hsym; simp only [evalAirInsts, hop]
          exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
            (symAgrees_insert slots effEnv m env hag ins.dst (.const c) c rfl)
            (mapFresh_insert nextEff m hfr ins.dst (.const c) trivial) hsym
      | constSym sym =>
          simp only [symExecInsts, hop] at hsym; simp only [evalAirInsts, hop]
          exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
            (symAgrees_insert slots effEnv m env hag ins.dst (.const (tvSymAddr sym)) (tvSymAddr sym) rfl)
            (mapFresh_insert nextEff m hfr ins.dst (.const (tvSymAddr sym)) trivial) hsym
      | copy s =>
          simp only [symExecInsts, hop] at hsym; cases hs : m.find? s with | none => simp [hs] at hsym | some es =>
              simp only [hs] at hsym; cases (hag s es hs); rename_i v hpat217; cases hpat217; rename_i hve hvv
              simp only [evalAirInsts, hop, hvv]; exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                (symAgrees_insert slots effEnv m env hag ins.dst es v hve)
                (mapFresh_insert nextEff m hfr ins.dst es (hfr s es hs)) hsym
      | bin op a b =>
          simp only [symExecInsts, hop] at hsym; cases ha : m.find? a with | none => simp [ha] at hsym | some ea =>
              cases hb : m.find? b with | none => simp [ha, hb] at hsym | some eb =>
                  simp only [ha, hb] at hsym; cases (hag a ea ha); rename_i va hpat218; cases hpat218; rename_i hae hav
                  obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
                  simp only [evalAirInsts, hop, hav, hbv]
                  exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                    (symAgrees_insert slots effEnv m env hag ins.dst (normBin op ea eb) (evalPureBin op va vb)
                      (evalSym_normBin slots effEnv op ea eb va vb hae hbe))
                    (mapFresh_insert nextEff m hfr ins.dst (normBin op ea eb)
                      (normBin_fresh nextEff op ea eb (hfr a ea ha) (hfr b eb hb))) hsym
      | un op a =>
          simp only [symExecInsts, hop] at hsym; cases ha : m.find? a with | none => simp [ha] at hsym | some ea =>
              simp only [ha] at hsym; cases (hag a ea ha); rename_i va hpat220; cases hpat220; rename_i hae hav
              simp only [evalAirInsts, hop, hav]; exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                (symAgrees_insert slots effEnv m env hag ins.dst (normUn op ea) (evalPureUn op va)
                  (evalSym_normUn slots effEnv op ea va hae))
                (mapFresh_insert nextEff m hfr ins.dst (normUn op ea)
                  (normUn_fresh nextEff op ea (hfr a ea ha))) hsym
      | select c t f0 =>
          simp only [symExecInsts, hop] at hsym; cases hc : m.find? c with | none => simp [hc] at hsym | some ec =>
              cases ht : m.find? t with | none => simp [hc, ht] at hsym | some et =>
                  cases hf0 : m.find? f0 with | none => simp [hc, ht, hf0] at hsym | some ef =>
                      simp only [hc, ht, hf0] at hsym
                      obtain ⟨vc, hce, hcv⟩ := hag c ec hc
                      obtain ⟨vt, hte, htv⟩ := hag t et ht
                      obtain ⟨vf, hfe, hfv⟩ := hag f0 ef hf0
                      simp only [evalAirInsts, hop, hcv, htv, hfv]; cases ec with
                      | const k =>
                          simp [evalSym] at hce; subst hce; cases hk : (k != 0)
                          · simp only [hk, Bool.false_eq_true, ite_false] at hsym ⊢
                            exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                              (symAgrees_insert slots effEnv m env hag ins.dst ef vf hfe)
                              (mapFresh_insert nextEff m hfr ins.dst ef (hfr f0 ef hf0)) hsym
                          · simp only [hk, ite_true] at hsym ⊢
                            exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                              (symAgrees_insert slots effEnv m env hag ins.dst et vt hte)
                              (mapFresh_insert nextEff m hfr ins.dst et (hfr t et ht)) hsym
                      | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
                          exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                            (symAgrees_insert slots effEnv m env hag ins.dst (.select _ et ef)
                              (if vc != 0 then vt else vf) (by rw [evalSym, hce, hte, hfe]))
                            (mapFresh_insert nextEff m hfr ins.dst (.select _ et ef)
                              ⟨hfr c _ hc, hfr t et ht, hfr f0 ef hf0⟩) hsym
      | divS a b =>
          simp only [symExecInsts, hop] at hsym
          cases ha : m.find? a <;> cases hb : m.find? b <;> simp only [ha, hb] at hsym; all_goals try contradiction
          rename_i ea eb; cases (hag a ea ha); rename_i va hpat227; cases hpat227; rename_i hae hav
          obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
          obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
            (.divS ea eb :: effsRev) (nextEff + 1) res slots
            (fun i => if i == nextEff then some (tvDivS64 va vb) else effEnv i)
            (envSet env ins.dst (tvDivS64 va vb)) st fuel hBr
            (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst (tvDivS64 va vb))
            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
            hsym
          refine ⟨.divS ea eb :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
          simp only [evalAirInsts, hop, hav, hbv, evalSymBlock, hae, hbe]; split
          · rfl
          · exact heq
      | remS a b =>
          simp only [symExecInsts, hop] at hsym
          cases ha : m.find? a <;> cases hb : m.find? b <;> simp only [ha, hb] at hsym; all_goals try contradiction
          rename_i ea eb; cases (hag a ea ha); rename_i va hpat229; cases hpat229; rename_i hae hav
          obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
          obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
            (.remS ea eb :: effsRev) (nextEff + 1) res slots
            (fun i => if i == nextEff then some (tvRemS64 va vb) else effEnv i)
            (envSet env ins.dst (tvRemS64 va vb)) st fuel hBr
            (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst (tvRemS64 va vb))
            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
            hsym
          refine ⟨.remS ea eb :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
          simp only [evalAirInsts, hop, hav, hbv, evalSymBlock, hae, hbe]; split
          · rfl
          · exact heq
      | checkBounds idx len =>
          simp only [symExecInsts, hop] at hsym
          cases hi : m.find? idx <;> cases hl : m.find? len <;> simp only [hi, hl] at hsym; all_goals try contradiction
          rename_i ei el; cases (hag idx ei hi); rename_i vi hpat231; cases hpat231; rename_i hie hiv
          obtain ⟨vl, hle, hlv⟩ := hag len el hl
          cases hsafe : symEffAlwaysSafe (.checkBounds ei el)
          · simp only [hsafe, Bool.false_eq_true, ite_false] at hsym
            obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
              (.checkBounds ei el :: effsRev) (nextEff + 1) res slots
              (fun i => if i == nextEff then some vi else effEnv i)
              (envSet env ins.dst vi) st fuel hBr
              (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst vi)
              (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
              hsym
            refine ⟨.checkBounds ei el :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
            simp only [evalAirInsts, hop, hiv, hlv, evalSymBlock, hie, hle]; split
            · rfl
            · exact heq
          · simp only [hsafe, ite_true] at hsym
            have hnt := symEffAlwaysSafe_checkBounds slots effEnv ei el vi vl hie hle hsafe
            simp only [evalAirInsts, hop, hiv, hlv, hnt, Bool.false_eq_true, ite_false]
            exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
              (symAgrees_insert slots effEnv m env hag ins.dst ei vi hie)
              (mapFresh_insert nextEff m hfr ins.dst ei (hfr idx ei hi)) hsym
      | checkTag v tag =>
          simp only [symExecInsts, hop] at hsym; cases hv : m.find? v with | none => simp [hv] at hsym | some ev =>
              simp only [hv] at hsym; cases (hag v ev hv); rename_i vv hpat233; cases hpat233; rename_i hve hvv
              cases hsafe : symEffAlwaysSafe (.checkTag ev tag)
              · simp only [hsafe, Bool.false_eq_true, ite_false] at hsym
                obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                  (.checkTag ev tag :: effsRev) (nextEff + 1) res slots
                  (fun i => if i == nextEff then some vv else effEnv i)
                  (envSet env ins.dst vv) st fuel hBr
                  (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst vv)
                  (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                  hsym
                refine ⟨.checkTag ev tag :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
                simp only [evalAirInsts, hop, hvv, evalSymBlock, hve]; split
                · rfl
                · exact heq
              · simp only [hsafe, ite_true] at hsym
                have hnt := symEffAlwaysSafe_checkTag slots effEnv ev tag vv hve hsafe
                simp only [evalAirInsts, hop, hvv, hnt, Bool.false_eq_true, ite_false]
                exact ih mod fn term _ effsRev nextEff res slots effEnv _ st fuel hBr
                  (symAgrees_insert slots effEnv m env hag ins.dst ev vv hve)
                  (mapFresh_insert nextEff m hfr ins.dst ev (hfr v ev hv)) hsym
      | call callee args =>
          simp only [symExecInsts, hop] at hsym; cases ha : symLookupList m args with
          | none => simp [ha] at hsym | some eargs =>
              simp only [ha] at hsym
              obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args eargs ha
              -- Need suffix independent of runtime return value: extract from one call of `ih`!
              cases fuel with
              | zero =>
                  obtain ⟨suf, hsuf, _⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                    (.call callee eargs :: effsRev) (nextEff + 1) res slots
                    (fun i => if i == nextEff then some 0 else effEnv i)
                    (envSet env ins.dst 0) st 0 hBr
                    (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst 0)
                    (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    hsym
                  exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                    by simp [evalAirInsts, hop, evalSymBlock]⟩
              | succ f' =>
                  have hBr' : BrSafe mod fn term f' := brSafe_mono (Nat.le_succ f') hBr
                  cases hcall : evalAirFn mod callee argVals st f' with
                  | timeout =>
                      obtain ⟨suf, hsuf, _⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                        (.call callee eargs :: effsRev) (nextEff + 1) res slots
                        (fun i => if i == nextEff then some 0 else effEnv i)
                        (envSet env ins.dst 0) st f' hBr'
                        (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst 0)
                        (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                        hsym
                      exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                        by simp [evalAirInsts, hop, hmv, hcall, evalSymBlock, hme]⟩
                  | done co =>
                      cases co with
                      | ub =>
                          obtain ⟨suf, hsuf, _⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                            (.call callee eargs :: effsRev) (nextEff + 1) res slots
                            (fun i => if i == nextEff then some 0 else effEnv i)
                            (envSet env ins.dst 0) st f' hBr'
                            (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst 0)
                            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                            hsym
                          exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                            by simp [evalAirInsts, hop, hmv, hcall, evalSymBlock, hme]⟩
                      | trap k tr =>
                          obtain ⟨suf, hsuf, _⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                            (.call callee eargs :: effsRev) (nextEff + 1) res slots
                            (fun i => if i == nextEff then some 0 else effEnv i)
                            (envSet env ins.dst 0) st f' hBr'
                            (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst 0)
                            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                            hsym
                          exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                            by simp [evalAirInsts, hop, hmv, hcall, evalSymBlock, hme]⟩
                      | ret rvs tr' =>
                          cases rvs with
                          | cons rv rtail =>
                              cases rtail with
                              | nil =>
                                  obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                                    (.call callee eargs :: effsRev) (nextEff + 1) res slots
                                    (fun i => if i == nextEff then some rv else effEnv i)
                                    (envSet env ins.dst rv) { st with trace := tr' } f' hBr'
                                    (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst rv)
                                    (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                                    hsym
                                  exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                                    by simp only [evalAirInsts, hop, hmv, hcall, evalSymBlock, hme]; exact heq⟩
                              | cons _ _ =>
                                  obtain ⟨suf, hsuf, _⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                                    (.call callee eargs :: effsRev) (nextEff + 1) res slots
                                    (fun i => if i == nextEff then some 0 else effEnv i)
                                    (envSet env ins.dst 0) st f' hBr'
                                    (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst 0)
                                    (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                                    hsym
                                  exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                                    by simp [evalAirInsts, hop, hmv, hcall, evalSymBlock, hme]⟩
                          | nil =>
                              obtain ⟨suf, hsuf, _⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                                (.call callee eargs :: effsRev) (nextEff + 1) res slots
                                (fun i => if i == nextEff then some 0 else effEnv i)
                                (envSet env ins.dst 0) st f' hBr'
                                (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst 0)
                                (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                                hsym
                              exact ⟨.call callee eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf,
                                by simp [evalAirInsts, hop, hmv, hcall, evalSymBlock, hme]⟩
      | load base off width =>
          simp only [symExecInsts, hop] at hsym; cases hb : m.find? base with | none => simp [hb] at hsym | some eb =>
              simp only [hb] at hsym; cases (hag base eb hb); rename_i vb hpat235; cases hpat235; rename_i hbe hbv
              let addr := normBin .add eb (.const off); have haddr : evalSym slots effEnv addr = some (vb + off) :=
                evalSym_normBin slots effEnv .add eb (.const off) vb off hbe rfl
              let rv := memReadBytes st.mem (vb + off) width
              obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                (.load addr width :: effsRev) (nextEff + 1) res slots
                (fun i => if i == nextEff then some rv else effEnv i)
                (envSet env ins.dst rv) st fuel hBr
                (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst rv)
                (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                hsym
              refine ⟨.load addr width :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
              simp only [evalAirInsts, hop, hbv, evalSymBlock, haddr]; exact heq
      | loadx base idx scale off width =>
          simp only [symExecInsts, hop] at hsym
          cases hb : m.find? base <;> cases hi : m.find? idx <;> simp only [hb, hi] at hsym; all_goals try contradiction
          rename_i eb ei; cases (hag base eb hb); rename_i vb hpat236; cases hpat236; rename_i hbe hbv
          obtain ⟨vi, hie, hiv⟩ := hag idx ei hi
          let addr := normBin .add (normBin .add eb (.const off)) (normBin .mul ei (.const scale))
          have haddr : evalSym slots effEnv addr = some (vb + off + tvMul64 vi scale) :=
            evalSym_normBin slots effEnv .add _ _ (vb + off) (tvMul64 vi scale)
              (evalSym_normBin slots effEnv .add eb (.const off) vb off hbe rfl)
              (evalSym_normBin slots effEnv .mul ei (.const scale) vi scale hie rfl)
          let rv := memReadBytes st.mem (vb + off + tvMul64 vi scale) width
          obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
            (.load addr width :: effsRev) (nextEff + 1) res slots
            (fun i => if i == nextEff then some rv else effEnv i)
            (envSet env ins.dst rv) st fuel hBr
            (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst rv)
            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
            hsym
          refine ⟨.load addr width :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
          simp only [evalAirInsts, hop, hbv, hiv, evalSymBlock, haddr]; exact heq
      | store base off val width =>
          simp only [symExecInsts, hop] at hsym
          cases hb : m.find? base <;> cases hv : m.find? val <;> simp only [hb, hv] at hsym; all_goals try contradiction
          rename_i eb ev; cases (hag base eb hb); rename_i vb hpat238; cases hpat238; rename_i hbe hbv
          obtain ⟨vv, hve, hvv⟩ := hag val ev hv
          let addr := normBin .add eb (.const off); have haddr : evalSym slots effEnv addr = some (vb + off) :=
            evalSym_normBin slots effEnv .add eb (.const off) vb off hbe rfl
          let mem' := memWriteBytes st.mem (vb + off) vv width
          have hag' : SymAgrees slots (fun i => if i == nextEff then some vv else effEnv i)
              (m.insert ins.dst ev) (envSet env ins.dst vv) := by
            intro v e' hf
            rw [NatMap.find?_insert] at hf
            by_cases hvd : v == ins.dst
            · simp [hvd] at hf; subst hf
              exact ⟨vv, by rw [evalSym_setEff_irrel slots effEnv nextEff vv ev (hfr val ev hv)]; exact hve, by simp [envSet, hvd]⟩
            . simp [hvd] at hf; cases (hag v e' hf); rename_i w hpat240; cases hpat240; rename_i hw1 hw2
              exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv nextEff vv e' (hfr v e' hf)]; exact hw1, by simp [envSet, hvd, hw2]⟩
          obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst ev)
            (.store addr ev width :: effsRev) (nextEff + 1) res slots
            (fun i => if i == nextEff then some vv else effEnv i)
            (envSet env ins.dst vv) { st with mem := mem' } fuel hBr hag'
            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst ev
              (freshEffs_mono (Nat.le_succ nextEff) (hfr val ev hv)))
            hsym
          refine ⟨.store addr ev width :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
          simp only [evalAirInsts, hop, hbv, hvv, evalSymBlock, haddr, hve]; exact heq
      | checkSubtag _ _ | isTag _ _ | isSubtag _ _ => simp only [symExecInsts, hop] at hsym; contradiction
      | callRt sym args =>
          cases hsp : isSpecialRtSym sym with | true => simp [symExecInsts, hop, hsp] at hsym | false =>
            simp only [symExecInsts, hop, hsp, Bool.false_eq_true, ↓reduceIte] at hsym
            cases ha : symLookupList m args with | none => simp [ha] at hsym | some eargs =>
                simp only [ha] at hsym
                obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args eargs ha
                let rv := rtCallStepVal sym argVals st.rtSeq
                obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                  (.callRt sym eargs :: effsRev) (nextEff + 1) res slots
                  (fun i => if i == nextEff then some rv else effEnv i)
                  (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 } fuel hBr
                  (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst rv)
                  (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                  hsym
                refine ⟨.callRt sym eargs :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
                simp only [evalAirInsts, hop, hmv, evalRtCallStep_default sym argVals st hsp, evalSymBlock, hme]; exact heq
      | strByte _ _ _ => simp only [symExecInsts, hop] at hsym; contradiction | printI64 v =>
          simp only [symExecInsts, hop] at hsym; cases hv : m.find? v with | none => simp [hv] at hsym | some ev =>
              simp only [hv] at hsym; cases (hag v ev hv); rename_i vv hpat243; cases hpat243; rename_i hve hvv
              obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                (.printI64 ev :: effsRev) (nextEff + 1) res slots
                (fun i => if i == nextEff then some vv else effEnv i)
                (envSet env ins.dst vv) { st with trace := st.trace ++ [vv] } fuel hBr
                (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst vv)
                (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                hsym
              refine ⟨.printI64 ev :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
              simp only [evalAirInsts, hop, hvv, evalSymBlock, hve]; exact heq
      | allocFresh sz =>
          simp only [symExecInsts, hop] at hsym; cases hs : m.find? sz with | none => simp [hs] at hsym | some es =>
              simp only [hs] at hsym; cases (hag sz es hs); rename_i vs hpat244; cases hpat244; rename_i hse hsv
              let ptr := st.nextAlloc; let next := ptr + (if vs.toInt > 0 then vs else 8)
              obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
                (.allocFresh es :: effsRev) (nextEff + 1) res slots
                (fun i => if i == nextEff then some ptr else effEnv i)
                (envSet env ins.dst ptr) { st with nextAlloc := next } fuel hBr
                (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst ptr)
                (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                hsym
              refine ⟨.allocFresh es :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
              simp only [evalAirInsts, hop, hsv, evalSymBlock, hse]; exact heq
      | reuseInPlace buf sz =>
          simp only [symExecInsts, hop] at hsym
          cases hb : m.find? buf <;> cases hs : m.find? sz <;> simp only [hb, hs] at hsym; all_goals try contradiction
          rename_i eb es; cases (hag buf eb hb); rename_i vb hpat245; cases hpat245; rename_i hbe hbv
          obtain ⟨vs, hse, hsv⟩ := hag sz es hs
          obtain ⟨suf, hsuf, heq⟩ := ih mod fn term (m.insert ins.dst (.eff nextEff))
            (.reuseInPlace eb es :: effsRev) (nextEff + 1) res slots
            (fun i => if i == nextEff then some vb else effEnv i)
            (envSet env ins.dst vb) st fuel hBr
            (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst vb)
            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
            hsym
          refine ⟨.reuseInPlace eb es :: suf, by simpa [List.reverse_cons, List.append_assoc] using hsuf, ?_⟩
          simp only [evalAirInsts, hop, hbv, evalSymBlock, hbe]; exact heq
      | nop =>
          simp only [symExecInsts, hop] at hsym; simp only [evalAirInsts, hop]
          exact ih mod fn term m effsRev nextEff res slots effEnv env st fuel hBr hag hfr hsym
      | callIndirect _ _ | rawPtrEq _ _ => simp only [symExecInsts, hop] at hsym; contradiction

theorem initSymMap_fresh (params : List VarId) : MapFresh 0 (initSymMap params) := by
  suffices ∀ idx m, MapFresh 0 m → MapFresh 0 (initSymMap.go idx m params) from
    this 0 .empty (fun _ _ hf => by cases hf)
  intro idx m hm; induction params generalizing idx m with | nil => exact hm | cons p ps ih =>
      exact ih (idx + 1) (m.insert p (.slot idx)) (mapFresh_insert 0 m hm p (.slot idx) trivial)

private theorem envBindList_keep (ps : List VarId) (as : List Int64) (e0 e1 : AirEnv) (v : VarId)
    (hbind : envBindList e0 ps as = some e1) (hnot : ps.contains v = false) :
    e1 v = e0 v := by
  induction ps generalizing as e0 with
  | nil => cases as <;> simp [envBindList] at hbind; subst hbind; rfl | cons q qs ih =>
      cases as with | nil => simp [envBindList] at hbind | cons b bs =>
          simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
          simp only [envBindList] at hbind; rw [ih bs (envSet e0 q b) hbind hnot.2]; simp [envSet, BEq.beq, hnot.1]

theorem initSymMap_agrees (params : List VarId) (args : List Int64) (env : AirEnv)
    (hdist : varsDistinct params = true)
    (hbind : envBindList emptyEnv params args = some env) :
    SymAgrees (fun i => args[i]?) (fun _ => none) (initSymMap params) env := by
  have hgo : ∀ (idx : Nat) (m : NatMap SymExpr) (ps : List VarId) (as : List Int64) (e0 e1 : AirEnv),
      varsDistinct ps = true →
      (∀ v, ps.contains v = true → m.find? v = none) →
      (∀ i, i < as.length → (fun k => args[k]?) (idx + i) = as[i]?) →
      SymAgrees (fun k => args[k]?) (fun _ => none) m e0 →
      (∀ v, ps.contains v = false → e1 v = e0 v) →
      envBindList e0 ps as = some e1 →
      SymAgrees (fun k => args[k]?) (fun _ => none) (initSymMap.go idx m ps) e1 := by
    intro idx m ps
    induction ps generalizing idx m with
    | nil =>
        intro as e0 e1 _ _ _ hag _ hbind; cases as with
        | nil => simp [envBindList] at hbind; subst hbind; exact hag | cons _ _ => simp [envBindList] at hbind
    | cons p ps ih =>
        intro as e0 e1 hdist hdisj hshift hag _ hbind; cases as with
        | nil => simp [envBindList] at hbind | cons a as' =>
            have hdist := varsDistinct_cons p ps hdist; simp only [envBindList] at hbind
            have he0 : ∀ v, ps.contains v = false → e1 v = envSet e0 p a v :=
              fun v hnot => envBindList_keep ps as' (envSet e0 p a) e1 v hbind hnot
            have hag' : SymAgrees (fun k => args[k]?) (fun _ => none) (m.insert p (.slot idx)) (envSet e0 p a) := by
              intro v e' hf; rw [NatMap.find?_insert] at hf; by_cases hv : v == p
              . simp [hv] at hf; subst hf; have ha0 : args[idx]? = some a := by
                  have := hshift 0 (Nat.zero_lt_succ _); simpa using this
                exact ⟨a, by simp [evalSym, ha0], by simp [envSet, hv]⟩
              . simp [hv] at hf; cases (hag v e' hf); rename_i w hpat291; cases hpat291; rename_i hw1 hw2
                exact ⟨w, hw1, by simp [envSet, hv, hw2]⟩
            exact ih (idx + 1) (m.insert p (.slot idx)) as' (envSet e0 p a) e1 hdist.2
              (fun v hmem => by
                rw [NatMap.find?_insert]; have hne : (v == p) = false := by
                  by_cases hvp : v = p
                  · subst hvp; rw [hdist.1] at hmem; contradiction
                  · simp [BEq.beq, hvp]
                simp [hne]
                exact hdisj v (by simp only [List.contains_cons, hmem, Bool.or_true]))
              (fun i hi => by
                have := hshift (i + 1) (Nat.succ_lt_succ hi)
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
              hag' he0 hbind
  exact hgo 0 .empty params args emptyEnv env hdist (fun _ _ => rfl) (fun i _ => by simp)
    (fun _ _ hf => by cases hf)
    (fun v hnot => envBindList_keep params args emptyEnv env v hbind hnot)
    hbind


/-- Closedness lemma for blocks that symbolically execute from empty `NatMap.empty` (used by `.br` targets). -/
theorem evalAirInsts_empty_env_irrel :
    ∀ (fuel : Nat) (mod : AirMod) (fn : AirFn) (b : AirBlk) (e1 e2 : AirEnv) (st : AirState),
      (symExecInsts .empty [] 0 b.insts b.term).isSome = true →
      BrSafe mod fn b.term fuel →
      evalAirInsts mod fn b.insts b.term e1 st fuel = evalAirInsts mod fn b.insts b.term e2 st fuel := by
  intro fuel mod fn b e1 e2 st hsome hBr
  cases hres : symExecInsts .empty [] 0 b.insts b.term with | none => simp [hres] at hsome | some res =>
      have h1 := evalAirInsts_sym_eq b.insts mod fn b.term .empty [] 0 res
        (fun _ => none) (fun _ => none) e1 st fuel hBr (fun _ _ hf => by cases hf) (fun _ _ hf => by cases hf) hres
      have h2 := evalAirInsts_sym_eq b.insts mod fn b.term .empty [] 0 res
        (fun _ => none) (fun _ => none) e2 st fuel hBr (fun _ _ hf => by cases hf) (fun _ _ hf => by cases hf) hres
      obtain ⟨s1, hs1, heq1⟩ := h1
      cases h2; rename_i s2 hpat294; cases hpat294; rename_i hs2 heq2; simp at hs1 hs2; rw [heq1, heq2, <- hs1, <- hs2]

theorem envBindList_isSome_iff (e0 : AirEnv) (ps : List VarId) (as : List Int64) :
    (envBindList e0 ps as).isSome = (ps.length == as.length) := by
  induction ps generalizing as e0 with | nil => cases as <;> rfl | cons p ps ih => cases as <;> simp [envBindList, ih]


-- ============================================================================
-- 8. Cutpoint Acyclic CFG Symbolic Decision Trees (`SymTree`) & Branch-Fact Algebra
-- ============================================================================

/-- Bit-exact identity for tagged-fixnum multiply strength reduction:
    when `(a &&& 7) = 0`, `(a >>> 3) * (c <<< 3) = a * c` (mod 2^64). -/
theorem tvSar3_mul_shl3 (a c : Int64) (h : (a &&& 7) = 0) :
    tvMul64 (tvShrS64 a 3) (tvShl64 c 3) = tvMul64 a c := by
  have hbv : (a.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec h
  apply Int64.toBitVec_inj.mp
  change (a.toBitVec.sshiftRight 3) * (c.toBitVec <<< 3) = a.toBitVec * c.toBitVec
  have hsh : (a.toBitVec.sshiftRight 3) <<< 3 = a.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and]
    by_cases hlt : i < 3
    · have h0 : (a.toBitVec &&& 7#64).getLsbD i = false := by rw [hbv]; simp
      simp only [BitVec.getLsbD_and] at h0; have h7 : (7#64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      simp [h7] at h0; simp [hlt, h0]
    · have hadd : 3 + (i - 3) = i := by omega
      have hlt64 : ¬ (64 ≤ i - 3) := by omega
      simp [hlt, hlt64, hi, hadd]
  rw [BitVec.shiftLeft_eq_mul_twoPow] at hsh ⊢
  calc (a.toBitVec.sshiftRight 3) * (c.toBitVec * BitVec.twoPow 64 3)
      = ((a.toBitVec.sshiftRight 3) * BitVec.twoPow 64 3) * c.toBitVec := by
        rw [BitVec.mul_comm c.toBitVec, ← BitVec.mul_assoc]
    _ = a.toBitVec * c.toBitVec := by rw [hsh]

private theorem bv_and7_eq_mod8 (n : Nat) : n &&& 7 = n % 8 := by
  have h : 7 = 2^3 - 1 := rfl; rw [h, Nat.and_two_pow_sub_one_eq_mod]

private theorem tvAnd_neg8_of_low3 (a : Int64) (h : (a &&& 7) = 0) : tvAnd64 a (-8) = a := by
  have hbv : (a.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec h; apply Int64.toBitVec_inj.mp
  change a.toBitVec &&& (-8#64) = a.toBitVec; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
  by_cases hlt : i < 3
  · have h0 : (a.toBitVec &&& 7#64).getLsbD i = false := by rw [hbv]; simp
    simp only [BitVec.getLsbD_and] at h0; have h7 : (7#64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    simp [h7] at h0; simp [h0]
  · have hn8 : (18446744073709551608#64 : BitVec 64).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
      have : ∀ k : Fin 64, 3 ≤ k.val → Nat.testBit 18446744073709551608 k.val = true := by decide
      have hge3 : 3 ≤ (⟨i, hi⟩ : Fin 64).val := by dsimp; omega
      exact this ⟨i, hi⟩ hge3
    change (a.toBitVec.getLsbD i && (18446744073709551608#64 : BitVec 64).getLsbD i) = a.toBitVec.getLsbD i; simp [hn8]

private theorem tvShl3_sar3_of_low3 (k : Int64) (h : (k &&& 7) = 0) :
    tvShl64 (tvShrS64 k 3) 3 = k := by
  have hbv : (k.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec h
  apply Int64.toBitVec_inj.mp
  change (k.toBitVec.sshiftRight 3) <<< 3 = k.toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 3
  · have h0 : (k.toBitVec &&& 7#64).getLsbD i = false := by rw [hbv]; simp
    simp only [BitVec.getLsbD_and] at h0; have h7 : (7#64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    simp [h7] at h0; simp [hlt, h0]
  · have hadd : 3 + (i - 3) = i := by omega
    have hlt64 : ¬ (64 ≤ i - 3) := by omega
    simp [hlt, hlt64, hi, hadd]

/-- Soundness predicate for low-3-bits-zero branch facts. -/
def Low3FactsHold (slots effEnv : Nat → Option Int64) (facts : List SymExpr) : Prop :=
  ∀ e, e ∈ facts → ∃ v, evalSym slots effEnv e = some v ∧ (v &&& 7) = 0

def pureBinEq (a b : PureBinOp) : Bool :=
  match a, b with
  | .add, .add | .sub, .sub | .mul, .mul | .mulh, .mulh
  | .bitAnd, .bitAnd | .bitOr, .bitOr | .bitXor, .bitXor
  | .shl, .shl | .shrU, .shrU | .shrS, .shrS
  | .eq, .eq | .ne, .ne | .ltS, .ltS | .leS, .leS | .gtS, .gtS | .geS, .geS
  | .ltU, .ltU | .leU, .leU | .gtU, .gtU | .geU, .geU
  | .sfSet, .sfSet | .sfClr, .sfClr => true
  | _, _ => false

private theorem pureBinEq_eq (a b : PureBinOp) (h : pureBinEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def pureUnEq (a b : PureUnOp) : Bool :=
  match a, b with
  | .valBits, .valBits | .fixWord, .fixWord | .neg, .neg | .bitNot, .bitNot
  | .zext8, .zext8 | .zext16, .zext16 | .zext32, .zext32 | .sext32, .sext32
  | .clz, .clz | .ctz, .ctz | .popcnt, .popcnt => true
  | _, _ => false

private theorem pureUnEq_eq (a b : PureUnOp) (h : pureUnEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

def trapKindEq (a b : TrapKind) : Bool :=
  match a, b with
  | .divByZero, .divByZero | .intOverflow, .intOverflow | .boundsFail, .boundsFail
  | .tagFail, .tagFail | .userTrap, .userTrap => true
  | _, _ => false

private theorem trapKindEq_eq (a b : TrapKind) (h : trapKindEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Fast kernel-reducible structural equality for `SymExpr` (avoids `decide (a = b)` `isDefEq` blowup!). -/
def symExprEq : SymExpr → SymExpr → Bool
  | .slot i, .slot j => i == j
  | .const a, .const b => a == b
  | .eff i, .eff j => i == j
  | .un op1 a1, .un op2 a2 => pureUnEq op1 op2 && symExprEq a1 a2
  | .bin op1 a1 b1, .bin op2 a2 b2 => pureBinEq op1 op2 && symExprEq a1 a2 && symExprEq b1 b2
  | .select c1 t1 f1, .select c2 t2 f2 => symExprEq c1 c2 && symExprEq t1 t2 && symExprEq f1 f2
  | _, _ => false

theorem symExprEq_eq : ∀ a b : SymExpr, symExprEq a b = true → a = b
  | .slot i, .slot j, h => by simp [symExprEq] at h; rw [h]
  | .const a, .const b, h => by simp [symExprEq] at h; rw [h]
  | .eff i, .eff j, h => by simp [symExprEq] at h; rw [h]
  | .un op1 a1, .un op2 a2, h => by
      simp only [symExprEq, Bool.and_eq_true] at h
      rw [pureUnEq_eq op1 op2 h.1, symExprEq_eq a1 a2 h.2]
  | .bin op1 a1 b1, .bin op2 a2 b2, h => by
      simp only [symExprEq, Bool.and_eq_true] at h
      rw [pureBinEq_eq op1 op2 h.1.1, symExprEq_eq a1 a2 h.1.2, symExprEq_eq b1 b2 h.2]
  | .select c1 t1 f1, .select c2 t2 f2, h => by
      simp only [symExprEq, Bool.and_eq_true] at h
      rw [symExprEq_eq c1 c2 h.1.1, symExprEq_eq t1 t2 h.1.2, symExprEq_eq f1 f2 h.2]
  | .slot _, .const _, h | .slot _, .eff _, h | .slot _, .un _ _, h | .slot _, .bin _ _ _, h | .slot _, .select _ _ _, h
  | .const _, .slot _, h | .const _, .eff _, h | .const _, .un _ _, h | .const _, .bin _ _ _, h | .const _, .select _ _ _, h
  | .eff _, .slot _, h | .eff _, .const _, h | .eff _, .un _ _, h | .eff _, .bin _ _ _, h | .eff _, .select _ _ _, h
  | .un _ _, .slot _, h | .un _ _, .const _, h | .un _ _, .eff _, h | .un _ _, .bin _ _ _, h | .un _ _, .select _ _ _, h
  | .bin _ _ _, .slot _, h | .bin _ _ _, .const _, h | .bin _ _ _, .eff _, h | .bin _ _ _, .un _ _, h | .bin _ _ _, .select _ _ _, h
  | .select _ _ _, .slot _, h | .select _ _ _, .const _, h | .select _ _ _, .eff _, h | .select _ _ _, .un _ _, h | .select _ _ _, .bin _ _ _, h =>
      by cases h

def symExprListEq : List SymExpr → List SymExpr → Bool
  | [], [] => true
  | a :: ar, b :: br => symExprEq a b && symExprListEq ar br
  | _, _ => false

private theorem symExprListEq_eq : ∀ xs ys : List SymExpr, symExprListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: ar, b :: br, h => by
      simp only [symExprListEq, Bool.and_eq_true] at h
      rw [symExprEq_eq a b h.1, symExprListEq_eq ar br h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

def factListHas (facts : List SymExpr) (e : SymExpr) : Bool :=
  facts.any (fun f => symExprEq f e)

private theorem factListHas_mem (facts : List SymExpr) (e : SymExpr) (h : factListHas facts e = true) :
    e ∈ facts := by
  simp only [factListHas, List.any_eq_true] at h
  obtain ⟨f, hfm, hfe⟩ := h; rw [← symExprEq_eq f e hfe]; exact hfm

/-- Structural low-3-bits-zero classifier backed by `facts`. -/
def exprLow3Zero (facts : List SymExpr) : SymExpr → Bool
  | .const k => (k &&& 7) == 0
  | .un .fixWord _ => true
  | e@(.bin op a b) =>
      factListHas facts e ||
      match op with
      | .bitAnd => exprLow3Zero facts a || exprLow3Zero facts b
      | .add | .sub | .bitOr | .bitXor => exprLow3Zero facts a && exprLow3Zero facts b
      | .mul => exprLow3Zero facts a || exprLow3Zero facts b
      | .shl => exprLow3Zero facts a || (match b with | .const sh => (sh.toUInt64 &&& 63) ≥ 3 | _ => false)
      | _ => false
  | e => factListHas facts e

private theorem low3_add (x y : Int64) (hx : (x &&& 7) = 0) (hy : (y &&& 7) = 0) : ((x + y) &&& 7) = 0 := by
  have hbx : (x.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hx
  have hby : (y.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hy
  apply Int64.toBitVec_inj.mp; change (x.toBitVec + y.toBitVec) &&& 7#64 = 0#64; apply BitVec.eq_of_toNat_eq
  have hmx : x.toBitVec.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hbx; simp only [BitVec.toNat_and] at this; exact (bv_and7_eq_mod8 _).symm.trans this
  have hmy : y.toBitVec.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hby; simp only [BitVec.toNat_and] at this; exact (bv_and7_eq_mod8 _).symm.trans this
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]; rw [bv_and7_eq_mod8]; omega

private theorem low3_sub (x y : Int64) (hx : (x &&& 7) = 0) (hy : (y &&& 7) = 0) : ((x - y) &&& 7) = 0 := by
  have hbx : (x.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hx
  have hby : (y.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hy
  apply Int64.toBitVec_inj.mp; change (x.toBitVec - y.toBitVec) &&& 7#64 = 0#64; apply BitVec.eq_of_toNat_eq
  have hmx : x.toBitVec.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hbx; simp only [BitVec.toNat_and] at this; exact (bv_and7_eq_mod8 _).symm.trans this
  have hmy : y.toBitVec.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hby; simp only [BitVec.toNat_and] at this; exact (bv_and7_eq_mod8 _).symm.trans this
  simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]; rw [bv_and7_eq_mod8]; omega

private theorem low3_mulL (x y : Int64) (hx : (x &&& 7) = 0) : ((x * y) &&& 7) = 0 := by
  have hbx : (x.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hx
  apply Int64.toBitVec_inj.mp; change (x.toBitVec * y.toBitVec) &&& 7#64 = 0#64; apply BitVec.eq_of_toNat_eq
  have hmx : x.toBitVec.toNat % 8 = 0 := by
    have := congrArg BitVec.toNat hbx; simp only [BitVec.toNat_and] at this; exact (bv_and7_eq_mod8 _).symm.trans this
  simp only [BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_ofNat]; rw [bv_and7_eq_mod8]
  have hdiv : 8 ∣ x.toBitVec.toNat := Nat.dvd_of_mod_eq_zero hmx
  cases hdiv; rename_i q hq; rw [hq]
  have hmul : 8 * q * y.toBitVec.toNat = 8 * (q * y.toBitVec.toNat) := Nat.mul_assoc 8 q _; rw [hmul]
  have h8 : 2 ^ 64 = 8 * (2 ^ 61) := by decide
  rw [h8, Nat.mul_mod_mul_left]; omega

private theorem low3_andL (x y : Int64) (hx : (x &&& 7) = 0) : ((x &&& y) &&& 7) = 0 := by
  have hbx : (x.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hx
  apply Int64.toBitVec_inj.mp; change (x.toBitVec &&& y.toBitVec) &&& 7#64 = 0#64
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 : (x.toBitVec &&& 7#64).getLsbD i = false := by rw [hbx]; simp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0 ⊢
  cases hx0 : x.toBitVec.getLsbD i <;> simp [hx0] at h0 ⊢; simp [h0]

private theorem low3_or (x y : Int64) (hx : (x &&& 7) = 0) (hy : (y &&& 7) = 0) : ((x ||| y) &&& 7) = 0 := by
  have hbx : (x.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hx
  have hby : (y.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hy
  apply Int64.toBitVec_inj.mp; change (x.toBitVec ||| y.toBitVec) &&& 7#64 = 0#64
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 : (x.toBitVec &&& 7#64).getLsbD i = false := by rw [hbx]; simp
  have h1 : (y.toBitVec &&& 7#64).getLsbD i = false := by rw [hby]; simp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at h0 h1 ⊢
  cases h7 : (7#64 : BitVec 64).getLsbD i <;> simp [h7] at h0 h1 ⊢; exact ⟨h0, h1⟩

private theorem low3_xor (x y : Int64) (hx : (x &&& 7) = 0) (hy : (y &&& 7) = 0) : ((x ^^^ y) &&& 7) = 0 := by
  have hbx : (x.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hx
  have hby : (y.toBitVec &&& 7#64) = 0#64 := congrArg Int64.toBitVec hy
  apply Int64.toBitVec_inj.mp; change (x.toBitVec ^^^ y.toBitVec) &&& 7#64 = 0#64
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have h0 : (x.toBitVec &&& 7#64).getLsbD i = false := by rw [hbx]; simp
  have h1 : (y.toBitVec &&& 7#64).getLsbD i = false := by rw [hby]; simp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at h0 h1 ⊢
  cases h7 : (7#64 : BitVec 64).getLsbD i <;> simp [h7] at h0 h1 ⊢; simp [h0, h1]

private theorem low3_shl (x sh : Int64) (hge : (sh.toUInt64 &&& 63) ≥ 3) : ((tvShl64 x sh) &&& 7) = 0 := by
  apply Int64.toBitVec_inj.mp; simp only [tvShl64]
  change (x.toBitVec <<< ((sh.toUInt64 &&& 63).toNat % 64)) &&& 7#64 = 0#64
  have hlt64 : (sh.toUInt64 &&& 63).toNat < 64 := by
    have : (sh.toUInt64 &&& 63).toNat = sh.toUInt64.toNat % 64 := by
      have h63 : (63 : Nat) = 2^6 - 1 := rfl; change sh.toUInt64.toNat &&& 63 = sh.toUInt64.toNat % 64
      rw [h63, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hmod : (sh.toUInt64 &&& 63).toNat % 64 = (sh.toUInt64 &&& 63).toNat := Nat.mod_eq_of_lt hlt64; rw [hmod]
  have hgeN : 3 <= (sh.toUInt64 &&& 63).toNat := hge; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]; by_cases hlt : i < 3
  · have hltS : i < (sh.toUInt64 &&& 63).toNat := by omega
    simp only [hltS, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  · have h7 : (7#64 : BitVec 64).getLsbD i = false := by
      change (BitVec.ofNat 64 7).getLsbD i = false
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
      have : ∀ k : Fin 64, 3 ≤ k.val → Nat.testBit 7 k.val = false := by decide
      have hge3 : 3 ≤ (⟨i, hi⟩ : Fin 64).val := by dsimp; omega
      exact this ⟨i, hi⟩ hge3
    simp [h7]

theorem exprLow3Zero_sound (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) :
    ∀ (e : SymExpr) (v : Int64),
      evalSym slots effEnv e = some v → exprLow3Zero facts e = true → (v &&& 7) = 0 := by
  intro e
  induction e with
  | const k => intro v hv hl; simp [evalSym] at hv; subst hv; exact beq_iff_eq.mp hl | slot i =>
      intro v hv hl
      obtain ⟨w, hw1, hw2⟩ := hf (.slot i) (factListHas_mem facts (.slot i) hl)
      rw [hv] at hw1; cases hw1; exact hw2
  | eff i =>
      intro v hv hl
      obtain ⟨w, hw1, hw2⟩ := hf (.eff i) (factListHas_mem facts (.eff i) hl)
      rw [hv] at hw1; cases hw1; exact hw2
  | select c t f _ _ _ =>
      intro v hv hl
      obtain ⟨w, hw1, hw2⟩ := hf (.select c t f) (factListHas_mem facts (.select c t f) hl)
      rw [hv] at hw1; cases hw1; exact hw2
  | un op a _ =>
      intro v hv hl; cases op with
      | fixWord =>
          simp only [evalSym] at hv; cases ha : evalSym slots effEnv a with | none => simp [ha] at hv | some va =>
              simp [ha] at hv; subst hv; exact low3_shl va 3 (by decide)
      | valBits | neg | bitNot | zext8 | zext16 | zext32 | sext32 | clz | ctz | popcnt =>
          obtain ⟨w, hw1, hw2⟩ := hf _ (factListHas_mem facts _ hl)
          rw [hv] at hw1; cases hw1; exact hw2
  | bin op a b iha ihb =>
      intro v hv hl; simp only [exprLow3Zero, Bool.or_eq_true] at hl; cases hl with
      | inl hmem =>
          obtain ⟨w, hw1, hw2⟩ := hf (.bin op a b) (factListHas_mem facts (.bin op a b) hmem)
          rw [hv] at hw1; cases hw1; exact hw2
      | inr hbody =>
          simp only [evalSym] at hv; cases ha : evalSym slots effEnv a with | none => simp [ha] at hv | some va =>
              cases hb : evalSym slots effEnv b with | none => simp [ha, hb] at hv | some vb =>
                  simp [ha, hb] at hv; subst hv; cases op with
                  | add =>
                      simp only [Bool.and_eq_true] at hbody
                      exact low3_add va vb (iha va ha hbody.1) (ihb vb hb hbody.2)
                  | sub =>
                      simp only [Bool.and_eq_true] at hbody
                      exact low3_sub va vb (iha va ha hbody.1) (ihb vb hb hbody.2)
                  | mul =>
                      simp only [Bool.or_eq_true] at hbody; simp only [evalPureBin, tvMul64]; rcases hbody with h1 | h2
                      · exact low3_mulL va vb (iha va ha h1)
                      · rw [Int64.mul_comm]; exact low3_mulL vb va (ihb vb hb h2)
                  | bitAnd =>
                      simp only [Bool.or_eq_true] at hbody; simp only [evalPureBin, tvAnd64]; rcases hbody with h1 | h2
                      · exact low3_andL va vb (iha va ha h1)
                      · have hcomm : (va &&& vb) = (vb &&& va) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
                        rw [hcomm]; exact low3_andL vb va (ihb vb hb h2)
                  | bitOr =>
                      simp only [Bool.and_eq_true] at hbody; exact low3_or va vb (iha va ha hbody.1) (ihb vb hb hbody.2)
                  | bitXor =>
                      simp only [Bool.and_eq_true] at hbody
                      exact low3_xor va vb (iha va ha hbody.1) (ihb vb hb hbody.2)
                  | shl =>
                      simp only [Bool.or_eq_true] at hbody; rcases hbody with ha3 | hb3
                      . have ha0 := iha va ha ha3; apply Int64.toBitVec_inj.mp
                        have ha0' : va.toBitVec &&& 7#64 = 0#64 := congrArg Int64.toBitVec ha0
                        simp only [evalPureBin, tvShl64]
                        change (va.toBitVec <<< ((vb.toUInt64 &&& 63).toNat % 64)) &&& 7#64 = 0#64
                        generalize (vb.toUInt64 &&& 63).toNat % 64 = s; apply BitVec.eq_of_getLsbD_eq; intro i hi
                        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
                        by_cases hlt : i < 3
                        · by_cases hsh : i < s
                          · have : ¬(s ≤ i) := by omega
                            simp [this]
                          · have hbit := congrArg (fun bv => bv.getLsbD (i - s)) ha0'
                            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
                            have h7 : (7#64 : BitVec 64).getLsbD (i - s) = true := by
                              have : i - s = 0 ∨ i - s = 1 ∨ i - s = 2 := by omega
                              rcases this with h0 | h1 | h2
                              · rw [h0]; decide
                              · rw [h1]; decide
                              · rw [h2]; decide
                            rw [h7, Bool.and_true] at hbit; simp [hi, hbit]
                        · have h7 : (7#64 : BitVec 64).getLsbD i = false := by
                            simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
                            have hdiv : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
                              have : 8 ≤ 2 ^ i := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
                              omega)
                            simp [hdiv]
                          simp [h7]
                      · cases b with
                        | const sh => simp [evalSym] at hb; subst hb; exact low3_shl va sh (of_decide_eq_true hb3)
                        | _ => simp at hb3
                  | mulh | shrU | shrS | eq | ne | ltS | leS | gtS | geS | ltU | leU | gtU | geU | sfSet | sfClr =>
                      simp at hbody

private theorem tvShrS_and_neg8_eq_shl3 (x sh : Int64) (hsh : sh.toUInt64.toNat ≤ 60) :
    tvAnd64 (tvShrS64 x sh) (-8) = tvShl64 (tvShrS64 x (sh + 3)) 3 := by
  apply Int64.toBitVec_inj.mp
  have h63 : UInt64.toNat 63 = 2 ^ 6 - 1 := rfl
  have hsh1 : (sh.toUInt64 &&& 63).toNat = sh.toUInt64.toNat := by
    have : sh.toUInt64.toNat < 64 := by omega
    rw [UInt64.toNat_and, h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  have hsh2 : ((sh + 3).toUInt64 &&& 63).toNat = sh.toUInt64.toNat + 3 := by
    have hlt : sh.toUInt64.toNat + 3 < 64 := by omega
    have h3n : (Int64.toUInt64 3).toNat = 3 := rfl
    have hadd : (sh + 3).toUInt64.toNat = (sh.toUInt64.toNat + 3) % 2^64 := by
      simp [Int64.toUInt64_add, UInt64.toNat_add, h3n]
    rw [UInt64.toNat_and, h63, Nat.and_two_pow_sub_one_eq_mod, hadd, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hlt]
  have hsmod : ∀ (u : UInt64), u.toNat < 64 → (({ toUInt64 := u } : Int64).toBitVec.smod 64).toNat = u.toNat := by
    intro u hu; have hu' : u.toBitVec.toNat = u.toNat := rfl
    have hmsbU : u.toBitVec.msb = false := by rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega
    have hmsb64 : (64#64 : BitVec 64).msb = false := by decide
    change (u.toBitVec.smod 64#64).toNat = u.toNat; simp only [BitVec.smod, hmsbU, hmsb64]; exact Nat.mod_eq_of_lt hu
  have hL : (tvShrS64 x sh).toBitVec = x.toBitVec.sshiftRight sh.toUInt64.toNat := by
    simp only [tvShrS64, Int64.toBitVec_shiftRight, BitVec.sshiftRight']
    rw [hsmod (sh.toUInt64 &&& 63) (by omega), hsh1]
  have hR : (tvShrS64 x (sh + 3)).toBitVec = x.toBitVec.sshiftRight (sh.toUInt64.toNat + 3) := by
    simp only [tvShrS64, Int64.toBitVec_shiftRight, BitVec.sshiftRight']
    rw [hsmod ((sh + 3).toUInt64 &&& 63) (by omega), hsh2]
  have hSh3 : ∀ (z : Int64), (tvShl64 z 3).toBitVec = z.toBitVec <<< 3 := fun z => rfl
  rw [tvAnd64, Int64.toBitVec_and, hL, hSh3, hR]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
  by_cases h3 : i < 3
  · have h8 : ((-8 : Int64).toBitVec).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with h0 | h1 | h2
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
    rw [h8]; simp [h3]
  · have h8 : ((-8 : Int64).toBitVec).getLsbD i = true := by
      have hneg8 : (-8 : Int64).toBitVec = ~~~(7#64) := by decide
      rw [hneg8, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
        have : 8 ≤ 2 ^ i := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        omega)
      simp [hdiv]
    have hnot : ¬(i < 3) := h3
    have hni64 : ¬(64 ≤ i) := by omega
    have hni3 : ¬(64 ≤ i - 3) := by omega
    have heq1 : sh.toUInt64.toNat + i = sh.toUInt64.toNat + 3 + (i - 3) := by omega
    rw [h8, heq1]; simp [hi, hnot, hni64, hni3]

private theorem tvMul_shl3_eq (y k : Int64) : tvMul64 (tvShl64 y 3) k = tvMul64 y (tvShl64 k 3) := by
  have hy := tvShl_eq_mul_pow2 y 3; have hk := tvShl_eq_mul_pow2 k 3
  change (tvShl64 y 3) * k = y * (tvShl64 k 3); rw [hy, hk]; simp only [tvMul64]
  rw [Int64.mul_assoc, Int64.mul_comm y, ← Int64.mul_assoc, Int64.mul_comm _ y]

private theorem tvLtU_shrU_and_const (m x sh c : Int64)
    (hsh : sh.toUInt64.toNat < 64)
    (hlt : m.toUInt64.toNat >>> sh.toUInt64.toNat < c.toUInt64.toNat) :
    tvLtU64 (tvShrU64 (tvAnd64 m x) sh) c = 1 := by
  have hAnd : (tvAnd64 m x).toUInt64.toNat = m.toUInt64.toNat &&& x.toUInt64.toNat := by
    simp [tvAnd64, UInt64.toNat, BitVec.toNat_and]
  have h63 : (sh.toUInt64 &&& 63).toNat = sh.toUInt64.toNat := by
    rw [UInt64.toNat_and]; change sh.toUInt64.toNat &&& (2 ^ 6 - 1) = sh.toUInt64.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hsh]
  have hShr : (tvShrU64 (tvAnd64 m x) sh).toUInt64.toNat =
      (tvAnd64 m x).toUInt64.toNat >>> sh.toUInt64.toNat := by
    change ((tvAnd64 m x).toUInt64 >>> (sh.toUInt64 &&& 63)).toNat = _
    rw [UInt64.toNat_shiftRight, h63, Nat.mod_eq_of_lt hsh]
  have hLe : (tvAnd64 m x).toUInt64.toNat <= m.toUInt64.toNat := by rw [hAnd]; exact Nat.and_le_left
  have hLeShr : (tvShrU64 (tvAnd64 m x) sh).toUInt64.toNat ≤ m.toUInt64.toNat >>> sh.toUInt64.toNat := by
    rw [hShr, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hLe
  have hFinal : (tvShrU64 (tvAnd64 m x) sh).toUInt64.toNat < c.toUInt64.toNat := Nat.lt_of_le_of_lt hLeShr hlt
  simp only [tvLtU64, UInt64.lt_iff_toNat_lt, hFinal, ↓reduceIte]

private theorem tvLtU_shrS_and_const (m x sh c : Int64)
    (hm : m.toBitVec.msb = false)
    (hsh : sh.toUInt64.toNat < 64)
    (hlt : m.toUInt64.toNat >>> sh.toUInt64.toNat < c.toUInt64.toNat) :
    tvLtU64 (tvShrS64 (tvAnd64 m x) sh) c = 1 := by
  have hMsb : (tvAnd64 m x).toBitVec.msb = false := by simp [tvAnd64, BitVec.msb_and, hm]
  have h63 : (sh.toUInt64 &&& 63).toNat = sh.toUInt64.toNat := by
    rw [UInt64.toNat_and]; change sh.toUInt64.toNat &&& (2 ^ 6 - 1) = sh.toUInt64.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hsh]
  have hsmod : (({ toUInt64 := sh.toUInt64 &&& 63 } : Int64).toBitVec.smod 64).toNat = sh.toUInt64.toNat := by
    have hmsbU : (sh.toUInt64 &&& 63).toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; change ¬ (2 ^ 63 ≤ (sh.toUInt64 &&& 63).toNat); omega
    have hmsb64 : (64#64 : BitVec 64).msb = false := by decide
    change ((sh.toUInt64 &&& 63).toBitVec.smod 64#64).toNat = sh.toUInt64.toNat; simp only [BitVec.smod, hmsbU, hmsb64]
    change (sh.toUInt64 &&& 63).toNat % 64 = sh.toUInt64.toNat; rw [h63, Nat.mod_eq_of_lt hsh]
  have hEq : tvShrS64 (tvAnd64 m x) sh = tvShrU64 (tvAnd64 m x) sh := by
    apply Int64.toBitVec_inj.mp
    have hL : (tvShrS64 (tvAnd64 m x) sh).toBitVec = (tvAnd64 m x).toBitVec.sshiftRight sh.toUInt64.toNat := by
      simp only [tvShrS64, Int64.toBitVec_shiftRight, BitVec.sshiftRight']
      exact congrArg (tvAnd64 m x).toBitVec.sshiftRight hsmod
    have hR : (tvShrU64 (tvAnd64 m x) sh).toBitVec = (tvAnd64 m x).toBitVec >>> sh.toUInt64.toNat := by
      change ((tvAnd64 m x).toUInt64 >>> (sh.toUInt64 &&& 63)).toBitVec = _; rw [UInt64.toBitVec_shiftRight]
      change (tvAnd64 m x).toBitVec >>> ((sh.toUInt64 &&& 63).toNat % 64) = _; rw [h63, Nat.mod_eq_of_lt hsh]
    rw [hL, hR]; apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight]
    have hNot64 : ¬ (64 ≤ i) := by omega
    simp only [hNot64, decide_false, Bool.not_false, Bool.true_and]; split
    · rfl
    . rename_i hge; rw [hMsb, BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [hEq]
  exact tvLtU_shrU_and_const m x sh c hsh hlt

/-- Sound simplifying & polarity-canonicalizing `select` builder (eliminates trivial constant/equal diamonds and aligns `ne`/`gt`/`ge` polarity with `eq`/`le`/`lt`!). -/
def normSelect (c t f : SymExpr) : SymExpr :=
  if symExprEq t f then t
  else match c with
    | .const k => if k != 0 then t else f
    | .bin .eq (.const z) b => if z == 0 then .select b f t else .select (.bin .eq (.const z) b) t f
    | .bin .eq a (.const z) => if z == 0 then .select a f t else .select (.bin .eq a (.const z)) t f
    | .bin .ne (.const z) b => if z == 0 then .select b t f else .select (normBin .eq (.const z) b) f t
    | .bin .ne a (.const z) => if z == 0 then .select a t f else .select (normBin .eq a (.const z)) f t
    | .bin .ne a b => .select (normBin .eq a b) f t
    | .bin .gtS a b => .select (normBin .leS a b) f t
    | .bin .geS a b => .select (normBin .ltS a b) f t
    | .bin .gtU a b => .select (normBin .leU a b) f t
    | .bin .geU a b => .select (normBin .ltU a b) f t
    | .bin .ltS (.const k) b => .select (normBin .leS b (.const k)) f t
    | .bin .leS (.const k) b => .select (normBin .ltS b (.const k)) f t
    | .bin .ltU (.const k) b => .select (normBin .leU b (.const k)) f t
    | .bin .leU (.const k) b => .select (normBin .ltU b (.const k)) f t
    | _ => .select c t f

theorem evalSym_normSelect (slots effEnv : Nat → Option Int64) (c t f : SymExpr)
    (vc vt vf : Int64)
    (hc : evalSym slots effEnv c = some vc)
    (ht : evalSym slots effEnv t = some vt)
    (hf : evalSym slots effEnv f = some vf) :
    evalSym slots effEnv (normSelect c t f) = some (if vc != 0 then vt else vf) := by
  simp only [normSelect]
  split
  . rename_i htf; have heq := symExprEq_eq t f htf; subst heq; rw [ht] at hf; cases hf; rw [ht]; split <;> rfl
  · cases c with
    | const k =>
        simp only [evalSym, Option.some.injEq] at hc; subst hc; by_cases hk : (k != 0) = true <;> simp [hk, ht, hf]
    | bin op a b =>
        simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
            cases hb : evalSym slots effEnv b with | none => simp [ha, hb] at hc | some vb =>
                simp only [ha, hb, Option.some.injEq] at hc; subst hc; cases op with
                | eq =>
                    cases a with
                    | const z =>
                        simp [evalSym] at ha; subst ha; dsimp only; split
                        . rename_i hz; rw [beq_iff_eq.mp hz]; rw [evalSym, hb, ht, hf]; simp only [evalPureBin, tvEq64]
                          by_cases hv : vb = 0
                          · subst hv; rfl
                          · have h1 : ((0 : Int64) == vb) = false := beq_false_of_ne (Ne.symm hv)
                            have h2 : (vb != 0) = true := bne_iff_ne.mpr hv; simp [h1, h2]
                        · rw [evalSym, evalSym, hb, ht, hf]; rfl
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                        cases b with
                        | const z =>
                            simp [evalSym] at hb; subst hb; dsimp only; split
                            · rename_i hz; rw [beq_iff_eq.mp hz]
                              rw [evalSym, ha, ht, hf]; simp only [evalPureBin, tvEq64]; by_cases hv : va = 0
                              · subst hv; rfl
                              · have h1 : (va == (0 : Int64)) = false := beq_false_of_ne hv
                                have h2 : (va != 0) = true := bne_iff_ne.mpr hv; simp [h1, h2]
                            · rw [evalSym, evalSym, ha, ht, hf]; rfl
                        | _ => rw [evalSym, evalSym, ha, hb, ht, hf]
                | ne =>
                    cases a with
                    | const z =>
                        simp [evalSym] at ha; subst ha; dsimp only; split
                        . rename_i hz; rw [beq_iff_eq.mp hz]; rw [evalSym, hb, ht, hf]; simp only [evalPureBin, tvNe64]
                          by_cases hv : vb = 0
                          · subst hv; rfl
                          · have h1 : ((0 : Int64) != vb) = true := bne_iff_ne.mpr (Ne.symm hv)
                            have h2 : (vb != 0) = true := bne_iff_ne.mpr hv; simp [h1, h2]
                        · rw [evalSym, evalSym_normBin slots effEnv .eq (.const z) b z vb rfl hb, ht, hf]
                          simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : z = vb <;> simp [h]
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                        cases b with
                        | const z =>
                            simp [evalSym] at hb; subst hb; dsimp only; split
                            · rename_i hz; rw [beq_iff_eq.mp hz]
                              rw [evalSym, ha, ht, hf]; simp only [evalPureBin, tvNe64]; by_cases hv : va = 0
                              · subst hv; rfl
                              . have h1 : (va != (0 : Int64)) = true := bne_iff_ne.mpr hv; simp [h1]
                            · rw [evalSym, evalSym_normBin slots effEnv .eq _ (.const z) va z ha rfl, ht, hf]
                              simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : va = z <;> simp [h]
                        | _ =>
                            rw [evalSym, evalSym_normBin slots effEnv .eq _ _ va vb ha hb, ht, hf]
                            simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : va = vb <;> simp [h]
                | gtS =>
                    simp only [evalSym, evalSym_normBin slots effEnv .leS a b va vb ha hb, ht, hf, evalPureBin, tvLeS64, tvGtS64]
                    by_cases h : va.toInt ≤ vb.toInt
                    · have h2 : ¬ (va.toInt > vb.toInt) := by omega
                      simp [h, h2]
                    · have h2 : va.toInt > vb.toInt := by omega
                      simp [h, h2]
                | geS =>
                    simp only [evalSym, evalSym_normBin slots effEnv .ltS a b va vb ha hb, ht, hf, evalPureBin, tvLtS64, tvGeS64]
                    by_cases h : va.toInt < vb.toInt
                    · have h2 : ¬ (va.toInt ≥ vb.toInt) := by omega
                      simp [h, h2]
                    · have h2 : va.toInt ≥ vb.toInt := by omega
                      simp [h, h2]
                | gtU =>
                    simp only [evalSym, evalSym_normBin slots effEnv .leU a b va vb ha hb, ht, hf, evalPureBin, tvLeU64, tvGtU64]
                    by_cases h : va.toUInt64 ≤ vb.toUInt64
                    · have h2 : ¬ (va.toUInt64 > vb.toUInt64) := Nat.not_lt.mpr h
                      simp [h, h2]
                    . have h2 : va.toUInt64 > vb.toUInt64 := Nat.lt_of_not_le h; simp [h, h2]
                | geU =>
                    simp only [evalSym, evalSym_normBin slots effEnv .ltU a b va vb ha hb, ht, hf, evalPureBin, tvLtU64, tvGeU64]
                    by_cases h : va.toUInt64 < vb.toUInt64
                    · have h2 : ¬ (va.toUInt64 ≥ vb.toUInt64) := Nat.not_le.mpr h
                      simp [h, h2]
                    . have h2 : va.toUInt64 >= vb.toUInt64 := Nat.le_of_not_lt h; simp [h, h2]
                | ltS =>
                    cases a with
                    | const k =>
                        simp [evalSym] at ha; subst ha
                        rw [evalSym, evalSym_normBin slots effEnv .leS b (.const k) vb k hb rfl, hf, ht]
                        simp only [evalPureBin, tvLtS64, tvLeS64]; by_cases h : vb.toInt <= k.toInt
                        · have hlt : ¬(k.toInt < vb.toInt) := by omega
                          simp [h, hlt]
                        · have hlt : k.toInt < vb.toInt := by omega
                          simp [h, hlt]
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rw [evalSym, evalSym, ha, hb, ht, hf]
                | leS =>
                    cases a with
                    | const k =>
                        simp [evalSym] at ha; subst ha
                        rw [evalSym, evalSym_normBin slots effEnv .ltS b (.const k) vb k hb rfl, hf, ht]
                        simp only [evalPureBin, tvLeS64, tvLtS64]; by_cases h : vb.toInt < k.toInt
                        · have hle : ¬(k.toInt ≤ vb.toInt) := by omega
                          simp [h, hle]
                        · have hle : k.toInt ≤ vb.toInt := by omega
                          simp [h, hle]
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rw [evalSym, evalSym, ha, hb, ht, hf]
                | ltU =>
                    cases a with
                    | const k =>
                        simp [evalSym] at ha; subst ha
                        rw [evalSym, evalSym_normBin slots effEnv .leU b (.const k) vb k hb rfl, hf, ht]
                        simp only [evalPureBin, tvLtU64, tvLeU64]; by_cases h : vb.toUInt64 <= k.toUInt64
                        · have hlt' : ¬(k.toUInt64 < vb.toUInt64) := Nat.not_lt.mpr h
                          simp [h, hlt']
                        . have hlt' : k.toUInt64 < vb.toUInt64 := Nat.lt_of_not_le h; simp [h, hlt']
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rw [evalSym, evalSym, ha, hb, ht, hf]
                | leU =>
                    cases a with
                    | const k =>
                        simp [evalSym] at ha; subst ha
                        rw [evalSym, evalSym_normBin slots effEnv .ltU b (.const k) vb k hb rfl, hf, ht]
                        simp only [evalPureBin, tvLeU64, tvLtU64]; by_cases h : vb.toUInt64 < k.toUInt64
                        · have hle' : ¬(k.toUInt64 ≤ vb.toUInt64) := Nat.not_le.mpr h
                          simp [h, hle']
                        . have hle' : k.toUInt64 <= vb.toUInt64 := Nat.le_of_not_lt h; simp [h, hle']
                    | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rw [evalSym, evalSym, ha, hb, ht, hf]
                | add | sub | mul | mulh | bitAnd | bitOr | bitXor | shl | shrU | shrS
                | sfSet | sfClr => simp only [evalSym, ha, hb, ht, hf]
    | slot _ | un _ _ | select _ _ _ | eff _ => rw [evalSym, hc, ht, hf]

theorem normSelect_fresh (nextEff : Nat) (c t f : SymExpr)
    (hc : FreshEffs nextEff c) (ht : FreshEffs nextEff t) (hf : FreshEffs nextEff f) :
    FreshEffs nextEff (normSelect c t f) := by
  simp only [normSelect]
  split
  · exact ht
  · cases c with
    | const k => by_cases hk : (k != 0) = true <;> simp [hk, ht, hf] | bin op a b =>
        cases op with
        | eq =>
            cases a with
            | const _ =>
                dsimp only; split
                · exact ⟨hc.2, hf, ht⟩
                · exact ⟨hc, ht, hf⟩
            | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                cases b with
                | const _ =>
                    dsimp only; split
                    · exact ⟨hc.1, hf, ht⟩
                    · exact ⟨hc, ht, hf⟩
                | _ => exact ⟨hc, ht, hf⟩
        | ne =>
            cases a with
            | const _ =>
                dsimp only; split
                · exact ⟨hc.2, ht, hf⟩
                · exact ⟨normBin_fresh nextEff .eq _ b hc.1 hc.2, hf, ht⟩
            | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                cases b with
                | const _ =>
                    dsimp only; split
                    · exact ⟨hc.1, ht, hf⟩
                    · exact ⟨normBin_fresh nextEff .eq _ _ hc.1 hc.2, hf, ht⟩
                | _ => exact ⟨normBin_fresh nextEff .eq _ _ hc.1 hc.2, hf, ht⟩
        | gtS => exact ⟨normBin_fresh nextEff .leS a b hc.1 hc.2, hf, ht⟩
        | geS => exact ⟨normBin_fresh nextEff .ltS a b hc.1 hc.2, hf, ht⟩
        | gtU => exact ⟨normBin_fresh nextEff .leU a b hc.1 hc.2, hf, ht⟩
        | geU => exact (.intro (normBin_fresh nextEff .ltU a b hc.1 hc.2) (.intro hf ht)) | ltS => cases a with
          | const k => exact ⟨normBin_fresh nextEff .leS b (.const k) hc.2 trivial, hf, ht⟩
          | _ => exact ⟨hc, ht, hf⟩
        | leS => cases a with
          | const k => exact ⟨normBin_fresh nextEff .ltS b (.const k) hc.2 trivial, hf, ht⟩
          | _ => exact ⟨hc, ht, hf⟩
        | ltU => cases a with
          | const k => exact ⟨normBin_fresh nextEff .leU b (.const k) hc.2 trivial, hf, ht⟩
          | _ => exact ⟨hc, ht, hf⟩
        | leU => cases a with
          | const k => exact ⟨normBin_fresh nextEff .ltU b (.const k) hc.2 trivial, hf, ht⟩
          | _ => exact ⟨hc, ht, hf⟩
        | add | sub | mul | mulh | bitAnd | bitOr | bitXor | shl | shrU | shrS
        | sfSet | sfClr => exact ⟨hc, ht, hf⟩
    | slot _ | un _ _ | select _ _ _ | eff _ => exact ⟨hc, ht, hf⟩

/-- Recursively distribute `.bin bop _ (.const k)` into constant-leaf `.select` chains (handles `-O2` shift-factored multi-branch `cond`!). -/
private def pushBinConstR (bop : PureBinOp) (k : Int64) : SymExpr → Option SymExpr
  | .const ct => some (.const (evalPureBin bop ct k))
  | .select c t f =>
      match pushBinConstR bop k t, pushBinConstR bop k f with
      | some t', some f' => some (normSelect c t' f')
      | _, _ => none
  | _ => none

private def pushBinConstL (bop : PureBinOp) (k : Int64) : SymExpr → Option SymExpr
  | .const ct => some (.const (evalPureBin bop k ct))
  | .select c t f =>
      match pushBinConstL bop k t, pushBinConstL bop k f with
      | some t', some f' => some (normSelect c t' f')
      | _, _ => none
  | _ => none

private theorem pushBinConstR_sound (slots effEnv : Nat → Option Int64) (bop : PureBinOp) (k : Int64) :
    ∀ e r v, pushBinConstR bop k e = some r → evalSym slots effEnv e = some v →
      evalSym slots effEnv r = some (evalPureBin bop v k)
  | .const ct, r, v, hp, he => by
      simp only [pushBinConstR, Option.some.injEq] at hp; subst hp
      simp only [evalSym, Option.some.injEq] at he; subst he; rfl
  | .select c t f, r, v, hp, he => by
      simp only [pushBinConstR] at hp
      cases hpt : pushBinConstR bop k t with
      | none => simp [hpt] at hp
      | some t' =>
          cases hpf : pushBinConstR bop k f with
          | none => simp [hpt, hpf] at hp
          | some f' =>
              simp only [hpt, hpf, Option.some.injEq] at hp; subst hp
              simp only [evalSym] at he
              cases hc : evalSym slots effEnv c with
              | none => simp [hc] at he
              | some vc =>
                  cases ht : evalSym slots effEnv t with
                  | none => simp [hc, ht] at he
                  | some vt =>
                      cases hf : evalSym slots effEnv f with
                      | none => simp [hc, ht, hf] at he
                      | some vf =>
                          simp only [hc, ht, hf, Option.some.injEq] at he; subst he
                          rw [evalSym_normSelect slots effEnv c t' f' vc (evalPureBin bop vt k) (evalPureBin bop vf k)
                              hc (pushBinConstR_sound slots effEnv bop k t t' vt hpt ht)
                              (pushBinConstR_sound slots effEnv bop k f f' vf hpf hf)]
                          cases (vc != 0) <;> rfl
  | .slot _, _, _, hp, _ | .eff _, _, _, hp, _ | .un _ _, _, _, hp, _ | .bin _ _ _, _, _, hp, _ => by cases hp

private theorem pushBinConstL_sound (slots effEnv : Nat → Option Int64) (bop : PureBinOp) (k : Int64) :
    ∀ e r v, pushBinConstL bop k e = some r → evalSym slots effEnv e = some v →
      evalSym slots effEnv r = some (evalPureBin bop k v)
  | .const ct, r, v, hp, he => by
      simp only [pushBinConstL, Option.some.injEq] at hp; subst hp
      simp only [evalSym, Option.some.injEq] at he; subst he; rfl
  | .select c t f, r, v, hp, he => by
      simp only [pushBinConstL] at hp
      cases hpt : pushBinConstL bop k t with
      | none => simp [hpt] at hp
      | some t' =>
          cases hpf : pushBinConstL bop k f with
          | none => simp [hpt, hpf] at hp
          | some f' =>
              simp only [hpt, hpf, Option.some.injEq] at hp; subst hp
              simp only [evalSym] at he
              cases hc : evalSym slots effEnv c with
              | none => simp [hc] at he
              | some vc =>
                  cases ht : evalSym slots effEnv t with
                  | none => simp [hc, ht] at he
                  | some vt =>
                      cases hf : evalSym slots effEnv f with
                      | none => simp [hc, ht, hf] at he
                      | some vf =>
                          simp only [hc, ht, hf, Option.some.injEq] at he; subst he
                          rw [evalSym_normSelect slots effEnv c t' f' vc (evalPureBin bop k vt) (evalPureBin bop k vf)
                              hc (pushBinConstL_sound slots effEnv bop k t t' vt hpt ht)
                              (pushBinConstL_sound slots effEnv bop k f f' vf hpf hf)]
                          cases (vc != 0) <;> rfl
  | .slot _, _, _, hp, _ | .eff _, _, _, hp, _ | .un _ _, _, _, hp, _ | .bin _ _ _, _, _, hp, _ => by cases hp

private theorem pushBinConstR_fresh (n : Nat) (bop : PureBinOp) (k : Int64) :
    ∀ e r, pushBinConstR bop k e = some r → FreshEffs n e → FreshEffs n r
  | .const _, _, hp, _ => by simp only [pushBinConstR, Option.some.injEq] at hp; subst hp; trivial
  | .select c t f, r, hp, he => by
      simp only [pushBinConstR] at hp
      cases hpt : pushBinConstR bop k t with
      | none => simp [hpt] at hp
      | some t' =>
          cases hpf : pushBinConstR bop k f with
          | none => simp [hpt, hpf] at hp
          | some f' =>
              simp only [hpt, hpf, Option.some.injEq] at hp; subst hp
              exact normSelect_fresh n c t' f' he.1
                (pushBinConstR_fresh n bop k t t' hpt he.2.1)
                (pushBinConstR_fresh n bop k f f' hpf he.2.2)
  | .slot _, _, hp, _ | .eff _, _, hp, _ | .un _ _, _, hp, _ | .bin _ _ _, _, hp, _ => by cases hp

private theorem pushBinConstL_fresh (n : Nat) (bop : PureBinOp) (k : Int64) :
    ∀ e r, pushBinConstL bop k e = some r → FreshEffs n e → FreshEffs n r
  | .const _, _, hp, _ => by simp only [pushBinConstL, Option.some.injEq] at hp; subst hp; trivial
  | .select c t f, r, hp, he => by
      simp only [pushBinConstL] at hp
      cases hpt : pushBinConstL bop k t with
      | none => simp [hpt] at hp
      | some t' =>
          cases hpf : pushBinConstL bop k f with
          | none => simp [hpt, hpf] at hp
          | some f' =>
              simp only [hpt, hpf, Option.some.injEq] at hp; subst hp
              exact normSelect_fresh n c t' f' he.1
                (pushBinConstL_fresh n bop k t t' hpt he.2.1)
                (pushBinConstL_fresh n bop k f f' hpf he.2.2)
  | .slot _, _, hp, _ | .eff _, _, hp, _ | .un _ _, _, hp, _ | .bin _ _ _, _, hp, _ => by cases hp

private def isBoolCmpOp : PureBinOp → Bool
  | .eq | .ne | .ltS | .leS | .gtS | .geS | .ltU | .leU | .gtU | .geU | .sfSet | .sfClr => true
  | _ => false

private theorem evalPureBin_bool01 (op : PureBinOp) (h : isBoolCmpOp op = true) (a b : Int64) :
    evalPureBin op a b = 0 ∨ evalPureBin op a b = 1 := by
  cases op <;> simp [isBoolCmpOp] at h
  all_goals simp only [evalPureBin, tvEq64, tvNe64, tvLtS64, tvLeS64, tvGtS64, tvGeS64,
    tvLtU64, tvLeU64, tvGtU64, tvGeU64, tvSfSet64, tvSfClr64]
  all_goals split
  all_goals first | exact Or.inr rfl | exact Or.inl rfl

/-- Fact-backed algebraic simplification (covers `(x >>> 3) * (c <<< 3) = x * c`, `((x >> sh) & -8) * k = (x >> (sh+3)) * (k << 3)`,
    `x & 7 = 0`, `x & -8 = x`, recursive constant distribution over `select` chains, `k * cmp -> select cmp k 0`,
    and sound bitmask-shift upper bounds `((x & m) >>> sh) <u c`!). -/
private def normSelectPush (e : SymExpr) : SymExpr :=
  match e with
  | .bin bop (.select c t f) (.const k) =>
      match pushBinConstR bop k (.select c t f) with
      | some r => r
      | none => e
  | .bin bop (.const k) (.select c t f) =>
      match pushBinConstL bop k (.select c t f) with
      | some r => r
      | none => e
  | .bin .mul (.const k) (.bin cmp a b) =>
      if isBoolCmpOp cmp then normSelect (.bin cmp a b) (.const k) (.const 0) else e
  | .bin .mul (.bin cmp a b) (.const k) =>
      if isBoolCmpOp cmp then normSelect (.bin cmp a b) (.const k) (.const 0) else e
  | _ => e

private theorem evalSym_normSelectPush (slots effEnv : Nat → Option Int64) (e : SymExpr) (v : Int64)
    (he : evalSym slots effEnv e = some v) :
    evalSym slots effEnv (normSelectPush e) = some v := by
  have hMulBoolL : ∀ (k b : Int64), (b = 0 ∨ b = 1) → (if b != 0 then k else 0) = tvMul64 k b := by
    intro k b hb; rcases hb with rfl | rfl
    · apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp [tvMul64]
    . apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; change k.toBitVec.toNat = (k.toBitVec.toNat * 1) % 2^64
      have := k.toBitVec.isLt; rw [Nat.mul_one, Nat.mod_eq_of_lt this]
  have hMulBoolR : ∀ (k b : Int64), (b = 0 ∨ b = 1) → (if b != 0 then k else 0) = tvMul64 b k := by
    intro k b hb; rw [hMulBoolL k b hb]; exact Int64.mul_comm k b
  unfold normSelectPush
  split
  . rename_i bop c t f k; cases hp : pushBinConstR bop k (.select c t f) with
    | none => exact he | some r =>
        simp only [evalSym] at he; cases hs : evalSym slots effEnv (.select c t f) with
        | none => simp [evalSym] at hs; simp [hs] at he | some vs =>
            have hs' : (match evalSym slots effEnv c, evalSym slots effEnv t, evalSym slots effEnv f with
              | some vc, some vt, some vf => some (if vc != 0 then vt else vf) | _, _, _ => none) = some vs := hs
            rw [hs'] at he; simp only [Option.some.injEq] at he; subst he
            exact pushBinConstR_sound slots effEnv bop k (.select c t f) r vs hp hs
  . rename_i bop k c t f; cases hp : pushBinConstL bop k (.select c t f) with
    | none => exact he | some r =>
        simp only [evalSym] at he; cases hs : evalSym slots effEnv (.select c t f) with
        | none => simp [evalSym] at hs; simp [hs] at he | some vs =>
            have hs' : (match evalSym slots effEnv c, evalSym slots effEnv t, evalSym slots effEnv f with
              | some vc, some vt, some vf => some (if vc != 0 then vt else vf) | _, _, _ => none) = some vs := hs
            rw [hs'] at he; simp only [Option.some.injEq] at he; subst he
            exact pushBinConstL_sound slots effEnv bop k (.select c t f) r vs hp hs
  . rename_i k cmp a b; split
    . rename_i hcmp; simp only [evalSym] at he; cases ha : evalSym slots effEnv a with
      | none => simp [ha] at he | some va =>
          cases hb : evalSym slots effEnv b with | none => simp [ha, hb] at he | some vb =>
              simp only [ha, hb, Option.some.injEq] at he; subst he
              have hc : evalSym slots effEnv (.bin cmp a b) = some (evalPureBin cmp va vb) := by simp [evalSym, ha, hb]
              rw [evalSym_normSelect slots effEnv (.bin cmp a b) (.const k) (.const 0) _ k 0 hc rfl rfl]
              exact congrArg some (hMulBoolL k _ (evalPureBin_bool01 cmp hcmp va vb))
    · exact he
  . rename_i cmp a b k; split
    . rename_i hcmp; simp only [evalSym] at he; cases ha : evalSym slots effEnv a with
      | none => simp [ha] at he | some va =>
          cases hb : evalSym slots effEnv b with | none => simp [ha, hb] at he | some vb =>
              simp only [ha, hb, Option.some.injEq] at he; subst he
              have hc : evalSym slots effEnv (.bin cmp a b) = some (evalPureBin cmp va vb) := by simp [evalSym, ha, hb]
              rw [evalSym_normSelect slots effEnv (.bin cmp a b) (.const k) (.const 0) _ k 0 hc rfl rfl]
              exact congrArg some (hMulBoolR k _ (evalPureBin_bool01 cmp hcmp va vb))
    · exact he
  · exact he

private theorem normSelectPush_fresh (k : Nat) (e : SymExpr) (he : FreshEffs k e) :
    FreshEffs k (normSelectPush e) := by
  unfold normSelectPush
  split
  . rename_i bop c t f ck; cases hp : pushBinConstR bop ck (.select c t f) with
    | none => exact he | some r => exact pushBinConstR_fresh k bop ck (.select c t f) r hp he.1
  . rename_i bop ck c t f; cases hp : pushBinConstL bop ck (.select c t f) with
    | none => exact he | some r => exact pushBinConstL_fresh k bop ck (.select c t f) r hp he.2
  · split
    · exact normSelect_fresh k _ (.const _) (.const 0) he.2 trivial trivial
    · exact he
  · split
    · exact normSelect_fresh k _ (.const _) (.const 0) he.1 trivial trivial
    · exact he
  · exact he

private def normBinFactsCore (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr) : SymExpr :=
  let e := normBin op a b
  match e with
  | .bin .mul (.bin .shrS x (.const sh)) (.const k) =>
      if sh == 3 && (k &&& 7) == 0 && exprLow3Zero facts x then normBin .mul x (.const (tvShrS64 k 3)) else e
  | .bin .mul (.const k) (.bin .shrS x (.const sh)) =>
      if sh == 3 && (k &&& 7) == 0 && exprLow3Zero facts x then normBin .mul x (.const (tvShrS64 k 3)) else e
  | .bin .mul (.const k) (.bin .bitAnd (.const m) (.bin .shrS x (.const sh))) =>
      if m == (-8) && sh.toUInt64.toNat ≤ 60 then normBin .mul (normBin .shrS x (.const (sh + 3))) (.const (tvShl64 k 3)) else e
  | .bin .mul (.bin .bitAnd (.const m) (.bin .shrS x (.const sh))) (.const k) =>
      if m == (-8) && sh.toUInt64.toNat ≤ 60 then normBin .mul (normBin .shrS x (.const (sh + 3))) (.const (tvShl64 k 3)) else e
  | .bin .mul (.const k) (.bin .bitAnd (.bin .shrS x (.const sh)) (.const m)) =>
      if m == (-8) && sh.toUInt64.toNat ≤ 60 then normBin .mul (normBin .shrS x (.const (sh + 3))) (.const (tvShl64 k 3)) else e
  | .bin .mul (.bin .bitAnd (.bin .shrS x (.const sh)) (.const m)) (.const k) =>
      if m == (-8) && sh.toUInt64.toNat ≤ 60 then normBin .mul (normBin .shrS x (.const (sh + 3))) (.const (tvShl64 k 3)) else e
  | .bin .ltU (.bin .shrS (.bin .bitAnd (.const m) _) (.const sh)) (.const c) =>
      if m.toBitVec.msb == false && sh.toUInt64.toNat < 64 &&
         m.toUInt64.toNat >>> sh.toUInt64.toNat < c.toUInt64.toNat then .const 1 else e
  | .bin .ltU (.bin .shrS (.bin .bitAnd _ (.const m)) (.const sh)) (.const c) =>
      if m.toBitVec.msb == false && sh.toUInt64.toNat < 64 &&
         m.toUInt64.toNat >>> sh.toUInt64.toNat < c.toUInt64.toNat then .const 1 else e
  | .bin .ltU (.bin .shrU (.bin .bitAnd (.const m) _) (.const sh)) (.const c) =>
      if sh.toUInt64.toNat < 64 &&
         m.toUInt64.toNat >>> sh.toUInt64.toNat < c.toUInt64.toNat then .const 1 else e
  | .bin .ltU (.bin .shrU (.bin .bitAnd _ (.const m)) (.const sh)) (.const c) =>
      if sh.toUInt64.toNat < 64 &&
         m.toUInt64.toNat >>> sh.toUInt64.toNat < c.toUInt64.toNat then .const 1 else e
  | .bin .bitAnd x (.const k) =>
      if k == 7 && exprLow3Zero facts x then .const 0
      else if k == (-8) && exprLow3Zero facts x then x
      else e
  | .bin .bitAnd (.const k) x =>
      if k == 7 && exprLow3Zero facts x then .const 0
      else if k == (-8) && exprLow3Zero facts x then x
      else e
  | _ => e

private theorem evalSym_normBinFactsCore (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) (op : PureBinOp) (a b : SymExpr) (va vb : Int64)
    (ha : evalSym slots effEnv a = some va) (hb : evalSym slots effEnv b = some vb) :
    evalSym slots effEnv (normBinFactsCore facts op a b) = some (evalPureBin op va vb) := by
  have he := evalSym_normBin slots effEnv op a b va vb ha hb
  simp only [normBinFactsCore]
  generalize normBin op a b = e at he ⊢
  have hMulSimp : ∀ (x : SymExpr) (k : Int64),
      evalSym slots effEnv (.bin .mul (.bin .shrS x (.const 3)) (.const k)) = some (evalPureBin op va vb) →
      (k &&& 7) = 0 → exprLow3Zero facts x = true →
      evalSym slots effEnv (normBin .mul x (.const (tvShrS64 k 3))) = some (evalPureBin op va vb) := by
    intro x k h1 hk hxl
    simp only [evalSym] at h1
    cases hx : evalSym slots effEnv x with | none => simp [hx] at h1 | some vx =>
        simp only [hx, Option.some.injEq] at h1; have hx0 := exprLow3Zero_sound slots effEnv facts hf x vx hx hxl
        rw [evalSym_normBin slots effEnv .mul x (.const (tvShrS64 k 3)) vx (tvShrS64 k 3) hx rfl, <- h1]; congr 1
        have hk3 := tvShl3_sar3_of_low3 k hk; change tvMul64 vx (tvShrS64 k 3) = tvMul64 (tvShrS64 vx 3) k
        conv => rhs; rw [← hk3]
        exact (tvSar3_mul_shl3 vx (tvShrS64 k 3) hx0).symm
  have hMulSimpR : ∀ (x : SymExpr) (k : Int64),
      evalSym slots effEnv (.bin .mul (.const k) (.bin .shrS x (.const 3))) = some (evalPureBin op va vb) →
      (k &&& 7) = 0 → exprLow3Zero facts x = true →
      evalSym slots effEnv (normBin .mul x (.const (tvShrS64 k 3))) = some (evalPureBin op va vb) := by
    intro x k h1 hk hxl
    simp only [evalSym] at h1
    cases hx : evalSym slots effEnv x with | none => simp [hx] at h1 | some vx =>
        simp only [hx, Option.some.injEq] at h1; have hx0 := exprLow3Zero_sound slots effEnv facts hf x vx hx hxl
        rw [evalSym_normBin slots effEnv .mul x (.const (tvShrS64 k 3)) vx (tvShrS64 k 3) hx rfl, <- h1]; congr 1
        have hk3 := tvShl3_sar3_of_low3 k hk; change tvMul64 vx (tvShrS64 k 3) = tvMul64 k (tvShrS64 vx 3)
        simp only [tvMul64]; rw [Int64.mul_comm k]; change tvMul64 vx (tvShrS64 k 3) = tvMul64 (tvShrS64 vx 3) k
        conv => rhs; rw [← hk3]
        exact (tvSar3_mul_shl3 vx (tvShrS64 k 3) hx0).symm
  have hAnd7L : ∀ (x : SymExpr),
      evalSym slots effEnv (.bin .bitAnd (.const 7) x) = some (evalPureBin op va vb) →
      exprLow3Zero facts x = true →
      evalSym slots effEnv (.const 0) = some (evalPureBin op va vb) := by
    intro x h1 hxl
    simp only [evalSym] at h1
    cases hx : evalSym slots effEnv x with | none => simp [hx] at h1 | some vx =>
        simp only [hx, Option.some.injEq] at h1; have hx0 := exprLow3Zero_sound slots effEnv facts hf x vx hx hxl
        rw [← h1]; simp only [evalSym, evalPureBin, tvAnd64]
        have hcomm : (7 &&& vx) = (vx &&& 7) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _); rw [hcomm, hx0]
  have hAnd7R : ∀ (x : SymExpr),
      evalSym slots effEnv (.bin .bitAnd x (.const 7)) = some (evalPureBin op va vb) →
      exprLow3Zero facts x = true →
      evalSym slots effEnv (.const 0) = some (evalPureBin op va vb) := by
    intro x h1 hxl
    simp only [evalSym] at h1
    cases hx : evalSym slots effEnv x with | none => simp [hx] at h1 | some vx =>
        simp only [hx, Option.some.injEq] at h1; have hx0 := exprLow3Zero_sound slots effEnv facts hf x vx hx hxl
        rw [← h1]; simp only [evalSym, evalPureBin, tvAnd64, hx0]
  have hAndN8L : ∀ (x : SymExpr),
      evalSym slots effEnv (.bin .bitAnd (.const (-8)) x) = some (evalPureBin op va vb) →
      exprLow3Zero facts x = true →
      evalSym slots effEnv x = some (evalPureBin op va vb) := by
    intro x h1 hxl
    simp only [evalSym] at h1
    cases hx : evalSym slots effEnv x with | none => simp [hx] at h1 | some vx =>
        simp only [hx, Option.some.injEq] at h1; have hx0 := exprLow3Zero_sound slots effEnv facts hf x vx hx hxl
        rw [<- h1]; congr 1; simp only [evalPureBin, tvAnd64]
        have hcomm : ((-8 : Int64) &&& vx) = (vx &&& (-8)) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
        exact (hcomm.trans (tvAnd_neg8_of_low3 vx hx0)).symm
  have hAndN8R : ∀ (x : SymExpr),
      evalSym slots effEnv (.bin .bitAnd x (.const (-8))) = some (evalPureBin op va vb) →
      exprLow3Zero facts x = true →
      evalSym slots effEnv x = some (evalPureBin op va vb) := by
    intro x h1 hxl
    simp only [evalSym] at h1
    cases hx : evalSym slots effEnv x with | none => simp [hx] at h1 | some vx =>
        simp only [hx, Option.some.injEq] at h1; have hx0 := exprLow3Zero_sound slots effEnv facts hf x vx hx hxl
        rw [<- h1]; congr 1; simp only [evalPureBin, tvAnd64]; exact (tvAnd_neg8_of_low3 vx hx0).symm
  split
  . rename_i x sh k; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hc; rename_i hpat321 hxl; cases hpat321; rename_i hsh hk; subst hsh; exact hMulSimp x k he hk hxl
    · exact he
  . rename_i _ k x sh; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hc; rename_i hpat323 hxl; cases hpat323; rename_i hsh hk; subst hsh; exact hMulSimpR x k he hk hxl
    · exact he
  . rename_i _ k m x sh; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases hc; rename_i hm hsh; subst hm; simp only [evalSym] at he; cases hx : evalSym slots effEnv x with
      | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he
          have h1 := evalSym_normBin slots effEnv .shrS x (.const (sh + 3)) vx (sh + 3) hx rfl
          rw [evalSym_normBin slots effEnv .mul _ (.const (tvShl64 k 3)) (tvShrS64 vx (sh + 3)) (tvShl64 k 3) h1 rfl, ← he]
          congr 1; change tvMul64 (tvShrS64 vx (sh + 3)) (tvShl64 k 3) = tvMul64 k (tvAnd64 (-8) (tvShrS64 vx sh))
          have hcomm : tvAnd64 (-8) (tvShrS64 vx sh) = tvAnd64 (tvShrS64 vx sh) (-8) :=
            Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
          rw [hcomm, tvShrS_and_neg8_eq_shl3 vx sh hsh, <- tvMul_shl3_eq]; exact Int64.mul_comm _ _
    · exact he
  . rename_i _ m x sh k; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases hc; rename_i hm hsh; subst hm; simp only [evalSym] at he; cases hx : evalSym slots effEnv x with
      | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he
          have h1 := evalSym_normBin slots effEnv .shrS x (.const (sh + 3)) vx (sh + 3) hx rfl
          rw [evalSym_normBin slots effEnv .mul _ (.const (tvShl64 k 3)) (tvShrS64 vx (sh + 3)) (tvShl64 k 3) h1 rfl, ← he]
          congr 1; change tvMul64 (tvShrS64 vx (sh + 3)) (tvShl64 k 3) = tvMul64 (tvAnd64 (-8) (tvShrS64 vx sh)) k
          have hcomm : tvAnd64 (-8) (tvShrS64 vx sh) = tvAnd64 (tvShrS64 vx sh) (-8) :=
            Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
          rw [hcomm, tvShrS_and_neg8_eq_shl3 vx sh hsh, ← tvMul_shl3_eq]
    · exact he
  . rename_i _ k x sh m; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases hc; rename_i hm hsh; subst hm; simp only [evalSym] at he; cases hx : evalSym slots effEnv x with
      | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he
          have h1 := evalSym_normBin slots effEnv .shrS x (.const (sh + 3)) vx (sh + 3) hx rfl
          rw [evalSym_normBin slots effEnv .mul _ (.const (tvShl64 k 3)) (tvShrS64 vx (sh + 3)) (tvShl64 k 3) h1 rfl, ← he]
          congr 1; change tvMul64 (tvShrS64 vx (sh + 3)) (tvShl64 k 3) = tvMul64 k (tvAnd64 (tvShrS64 vx sh) (-8))
          rw [tvShrS_and_neg8_eq_shl3 vx sh hsh, <- tvMul_shl3_eq]; exact Int64.mul_comm _ _
    · exact he
  . rename_i _ x sh m k; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases hc; rename_i hm hsh; subst hm; simp only [evalSym] at he; cases hx : evalSym slots effEnv x with
      | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he
          have h1 := evalSym_normBin slots effEnv .shrS x (.const (sh + 3)) vx (sh + 3) hx rfl
          rw [evalSym_normBin slots effEnv .mul _ (.const (tvShl64 k 3)) (tvShrS64 vx (sh + 3)) (tvShl64 k 3) h1 rfl, ← he]
          congr 1; change tvMul64 (tvShrS64 vx (sh + 3)) (tvShl64 k 3) = tvMul64 (tvAnd64 (tvShrS64 vx sh) (-8)) k
          rw [tvShrS_and_neg8_eq_shl3 vx sh hsh, ← tvMul_shl3_eq]
    · exact he
  . rename_i _ m x sh c; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases hc; rename_i hpat325 hlt; cases hpat325; rename_i hm hsh; simp only [evalSym] at he
      cases hx : evalSym slots effEnv x with | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he; rw [<- he]; simp only [evalSym, evalPureBin]
          exact congrArg some (tvLtU_shrS_and_const m vx sh c hm hsh hlt).symm
    · exact he
  . rename_i _ x m sh c _; split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases hc; rename_i hpat327 hlt; cases hpat327; rename_i hm hsh; simp only [evalSym] at he
      cases hx : evalSym slots effEnv x with | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he; rw [<- he]; simp only [evalSym, evalPureBin]
          have hcomm : tvAnd64 vx m = tvAnd64 m vx := Int64.toBitVec_inj.mp (BitVec.and_comm _ _); rw [hcomm]
          exact congrArg some (tvLtU_shrS_and_const m vx sh c hm hsh hlt).symm
    · exact he
  . rename_i _ m x sh c; split
    . rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; cases hc; rename_i hsh hlt
      simp only [evalSym] at he; cases hx : evalSym slots effEnv x with | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he; rw [<- he]; simp only [evalSym, evalPureBin]
          exact congrArg some (tvLtU_shrU_and_const m vx sh c hsh hlt).symm
    · exact he
  . rename_i _ x m sh c _; split
    . rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; cases hc; rename_i hsh hlt
      simp only [evalSym] at he; cases hx : evalSym slots effEnv x with | none => simp [hx] at he | some vx =>
          simp only [hx, Option.some.injEq] at he; rw [<- he]; simp only [evalSym, evalPureBin]
          have hcomm : tvAnd64 vx m = tvAnd64 m vx := Int64.toBitVec_inj.mp (BitVec.and_comm _ _); rw [hcomm]
          exact congrArg some (tvLtU_shrU_and_const m vx sh c hsh hlt).symm
    · exact he
  . rename_i x k; split
    . rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc; rename_i hk hxl
      subst hk; exact hAnd7R x he hxl
    · split
      . rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc; rename_i hk hxl
        subst hk; exact hAndN8R x he hxl
      · exact he
  . rename_i k x _; split
    . rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc; rename_i hk hxl
      subst hk; exact hAnd7L x he hxl
    · split
      . rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc; rename_i hk hxl
        subst hk; exact hAndN8L x he hxl
      · exact he
  · exact he

private theorem normBinFactsCore_fresh (k : Nat) (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr)
    (ha : FreshEffs k a) (hb : FreshEffs k b) : FreshEffs k (normBinFactsCore facts op a b) := by
  have he := normBin_fresh k op a b ha hb
  simp only [normBinFactsCore]
  generalize normBin op a b = e at he ⊢
  split
  · split
    · exact normBin_fresh k .mul _ (.const _) he.1.1 trivial
    · exact he
  · split
    · exact normBin_fresh k .mul _ (.const _) he.2.1 trivial
    · exact he
  · split
    · exact normBin_fresh k .mul _ (.const _) (normBin_fresh k .shrS _ (.const _) he.2.2.1 trivial) trivial
    · exact he
  · split
    · exact normBin_fresh k .mul _ (.const _) (normBin_fresh k .shrS _ (.const _) he.1.2.1 trivial) trivial
    · exact he
  · split
    · exact normBin_fresh k .mul _ (.const _) (normBin_fresh k .shrS _ (.const _) he.2.1.1 trivial) trivial
    · exact he
  · split
    · exact normBin_fresh k .mul _ (.const _) (normBin_fresh k .shrS _ (.const _) he.1.1.1 trivial) trivial
    · exact he
  · split
    · trivial
    · exact he
  · split
    · trivial
    · exact he
  · split
    · trivial
    · exact he
  · split
    · trivial
    · exact he
  · split
    · trivial
    · split
      · exact he.1
      · exact he
  · split
    · trivial
    · split
      · exact he.2
      · exact he
  · exact he

def normBinFacts (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr) : SymExpr :=
  normSelectPush (normBinFactsCore facts op a b)

theorem evalSym_normBinFacts (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) (op : PureBinOp) (a b : SymExpr) (va vb : Int64)
    (ha : evalSym slots effEnv a = some va) (hb : evalSym slots effEnv b = some vb) :
    evalSym slots effEnv (normBinFacts facts op a b) = some (evalPureBin op va vb) :=
  evalSym_normSelectPush slots effEnv (normBinFactsCore facts op a b) (evalPureBin op va vb)
    (evalSym_normBinFactsCore slots effEnv facts hf op a b va vb ha hb)

theorem normBinFacts_fresh (k : Nat) (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr)
    (ha : FreshEffs k a) (hb : FreshEffs k b) : FreshEffs k (normBinFacts facts op a b) :=
  normSelectPush_fresh k (normBinFactsCore facts op a b) (normBinFactsCore_fresh k facts op a b ha hb)

/-- Extract low-3-zero facts implied by a branch condition `cond` taken with polarity `taken`. -/
def extractAnd7? : SymExpr → Option SymExpr
  | .bin .bitAnd x (.const k) => if k == 7 then some x else none
  | .bin .bitAnd (.const k) x => if k == 7 then some x else none
  | _ => none

def addCondFacts (cond : SymExpr) (taken : Bool) (facts : List SymExpr) : List SymExpr :=
  match cond with
  | .bin .eq a (.const k) =>
      if taken && k == 0 then match extractAnd7? a with | some x => x :: facts | none => facts else facts
  | .bin .eq (.const k) a =>
      if taken && k == 0 then match extractAnd7? a with | some x => x :: facts | none => facts else facts
  | .bin .ne a (.const k) =>
      if !taken && k == 0 then match extractAnd7? a with | some x => x :: facts | none => facts else facts
  | .bin .ne (.const k) a =>
      if !taken && k == 0 then match extractAnd7? a with | some x => x :: facts | none => facts else facts
  | _ => facts

private theorem extractAnd7_sound (slots effEnv : Nat → Option Int64) (a x : SymExpr)
    (hext : extractAnd7? a = some x) (hz : evalSym slots effEnv a = some 0) :
    ∃ v, evalSym slots effEnv x = some v ∧ (v &&& 7) = 0 := by
  unfold extractAnd7? at hext
  split at hext
  . rename_i x0 k; split at hext
    . rename_i hk; cases hext; have hk7 := beq_iff_eq.mp hk; subst hk7; simp only [evalSym] at hz
      cases hx : evalSym slots effEnv x with
      | none => simp [hx] at hz
      | some vx => simp only [hx, evalPureBin, tvAnd64, Option.some.injEq] at hz; exact ⟨vx, rfl, hz⟩
    · cases hext
  . rename_i _ k x0; split at hext
    . rename_i hk; cases hext; have hk7 := beq_iff_eq.mp hk; subst hk7; simp only [evalSym] at hz
      cases hx : evalSym slots effEnv x with | none => simp [hx] at hz | some vx =>
          simp only [hx, evalPureBin, tvAnd64, Option.some.injEq] at hz
          have hcomm : (vx &&& 7) = (7 &&& vx) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
          exact ⟨vx, rfl, hcomm.trans hz⟩
    · cases hext
  · cases hext

theorem addCondFacts_sound (slots effEnv : Nat → Option Int64) (cond : SymExpr) (cv : Int64)
    (taken : Bool) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts)
    (hc : evalSym slots effEnv cond = some cv)
    (ht : (cv != 0) = taken) :
    Low3FactsHold slots effEnv (addCondFacts cond taken facts) := by
  have hPush : ∀ x, (∃ v, evalSym slots effEnv x = some v ∧ (v &&& 7) = 0) →
      Low3FactsHold slots effEnv (x :: facts) :=
    fun x hx e he => by cases he with | head => exact hx | tail _ hm => exact hf e hm
  unfold addCondFacts
  split
  . rename_i a k; split
    . rename_i htk; simp only [Bool.and_eq_true, beq_iff_eq] at htk; cases hext : extractAnd7? a with
      | none => exact hf | some x =>
          simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
              simp only [ha, evalPureBin, tvEq64, Option.some.injEq] at hc; have hva : va = 0 := by
                by_cases h : (va == k) = true
                · exact (beq_iff_eq.mp h).trans htk.2
                · simp [h] at hc; subst hc; rw [htk.1] at ht; exact absurd ht (by decide)
              subst hva; exact hPush x (extractAnd7_sound slots effEnv a x hext ha)
    · exact hf
  . rename_i k a _; split
    . rename_i htk; simp only [Bool.and_eq_true, beq_iff_eq] at htk; cases hext : extractAnd7? a with
      | none => exact hf | some x =>
          simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
              simp only [ha, evalPureBin, tvEq64, Option.some.injEq] at hc; have hva : va = 0 := by
                by_cases h : (k == va) = true
                · exact (beq_iff_eq.mp h).symm.trans htk.2
                · simp [h] at hc; subst hc; rw [htk.1] at ht; exact absurd ht (by decide)
              subst hva; exact hPush x (extractAnd7_sound slots effEnv a x hext ha)
    · exact hf
  . rename_i a k; split
    . rename_i htk; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at htk; cases hext : extractAnd7? a with
      | none => exact hf | some x =>
          simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
              simp only [ha, evalPureBin, tvNe64, Option.some.injEq] at hc; have hva : va = 0 := by
                by_cases h : (va != k) = true
                · simp [h] at hc; subst hc; rw [htk.1] at ht; exact absurd ht (by decide)
                · have heq : (va == k) = true := by
                    cases hb0 : (va == k) <;> simp [bne, hb0] at h ⊢
                  exact (beq_iff_eq.mp heq).trans htk.2
              subst hva; exact hPush x (extractAnd7_sound slots effEnv a x hext ha)
    · exact hf
  . rename_i k a _; split
    . rename_i htk; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at htk; cases hext : extractAnd7? a with
      | none => exact hf | some x =>
          simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
              simp only [ha, evalPureBin, tvNe64, Option.some.injEq] at hc; have hva : va = 0 := by
                by_cases h : (k != va) = true
                · simp [h] at hc; subst hc; rw [htk.1] at ht; exact absurd ht (by decide)
                · have heq : (k == va) = true := by
                    cases hb0 : (k == va) <;> simp [bne, hb0] at h ⊢
                  exact (beq_iff_eq.mp heq).symm.trans htk.2
              subst hva; exact hPush x (extractAnd7_sound slots effEnv a x hext ha)
    · exact hf
  · exact hf

/-- Canonical acyclic cutpoint-to-cutpoint symbolic decision tree shared across Stage 1, Stage 2, and Stage 3! -/
inductive SymTree where
  | ret (vals : List SymExpr)
  | trap (k : TrapKind)
  | tailcall (callee : String) (args : List SymExpr)
  | jmp (cut : BlockId) (args : List SymExpr)
  | eff (e : SymEff) (next : SymTree)
  | branch (cond : SymExpr) (tBr fBr : SymTree)
  | letJoin (lhs cont : SymTree)
  deriving Repr, BEq, DecidableEq

def symEffEq : SymEff → SymEff → Bool
  | .divS a1 b1, .divS a2 b2 => symExprEq a1 a2 && symExprEq b1 b2
  | .remS a1 b1, .remS a2 b2 => symExprEq a1 a2 && symExprEq b1 b2
  | .checkBounds a1 b1, .checkBounds a2 b2 => symExprEq a1 a2 && symExprEq b1 b2
  | .checkTag a1 t1, .checkTag a2 t2 => symExprEq a1 a2 && t1 == t2
  | .load a1 w1, .load a2 w2 => symExprEq a1 a2 && w1 == w2
  | .store a1 v1 w1, .store a2 v2 w2 => symExprEq a1 a2 && symExprEq v1 v2 && w1 == w2
  | .call c1 as1, .call c2 as2 => c1 == c2 && symExprListEq as1 as2
  | .callRt c1 as1, .callRt c2 as2 => c1 == c2 && symExprListEq as1 as2
  | .tvecLen s1 v1 k1, .tvecLen s2 v2 k2 => s1 == s2 && symExprEq v1 v2 && k1 == k2
  | .i64Clz v1, .i64Clz v2 => symExprEq v1 v2
  | .printI64 a1, .printI64 a2 => symExprEq a1 a2
  | .allocFresh a1, .allocFresh a2 => symExprEq a1 a2
  | .reuseInPlace a1 b1, .reuseInPlace a2 b2 => symExprEq a1 a2 && symExprEq b1 b2
  | _, _ => false

private theorem symEffEq_eq (a b : SymEff) (h : symEffEq a b = true) : a = b := by
  cases a <;> cases b; all_goals first
    | (simp only [symEffEq] at h; cases h)
    | (simp only [symEffEq, Bool.and_eq_true, beq_iff_eq] at h
       try rw [symExprEq_eq _ _ h.1, symExprEq_eq _ _ h.2]
       try rw [symExprEq_eq _ _ h.1.1, symExprEq_eq _ _ h.1.2, h.2]
       try rw [h.1.1, symExprEq_eq _ _ h.1.2, h.2]
       try rw [symExprEq_eq _ _ h.1, h.2]
       try rw [h.1, symExprListEq_eq _ _ h.2]
       try rw [symExprEq_eq _ _ h])

/-- Fast kernel-reducible structural equality for `SymTree` (30x+ faster than `decide (t1 = t2)`!). -/
def symTreeEq : SymTree → SymTree → Bool
  | .ret vs1, .ret vs2 => symExprListEq vs1 vs2
  | .trap k1, .trap k2 => trapKindEq k1 k2
  | .tailcall c1 as1, .tailcall c2 as2 => c1 == c2 && symExprListEq as1 as2
  | .jmp b1 as1, .jmp b2 as2 => b1 == b2 && symExprListEq as1 as2
  | .eff e1 n1, .eff e2 n2 => symEffEq e1 e2 && symTreeEq n1 n2
  | .branch c1 t1 f1, .branch c2 t2 f2 => symExprEq c1 c2 && symTreeEq t1 t2 && symTreeEq f1 f2
  | .letJoin l1 c1, .letJoin l2 c2 => symTreeEq l1 l2 && symTreeEq c1 c2
  | _, _ => false

theorem symTreeEq_eq : ∀ a b : SymTree, symTreeEq a b = true → a = b
  | .ret vs1, .ret vs2, h => by rw [symExprListEq_eq vs1 vs2 h]
  | .trap k1, .trap k2, h => by rw [trapKindEq_eq k1 k2 h]
  | .tailcall c1 as1, .tailcall c2 as2, h => by
      simp only [symTreeEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, symExprListEq_eq as1 as2 h.2]
  | .jmp b1 as1, .jmp b2 as2, h => by
      simp only [symTreeEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, symExprListEq_eq as1 as2 h.2]
  | .eff e1 n1, .eff e2 n2, h => by
      simp only [symTreeEq, Bool.and_eq_true] at h
      rw [symEffEq_eq e1 e2 h.1, symTreeEq_eq n1 n2 h.2]
  | .branch c1 t1 f1, .branch c2 t2 f2, h => by
      simp only [symTreeEq, Bool.and_eq_true] at h
      rw [symExprEq_eq c1 c2 h.1.1, symTreeEq_eq t1 t2 h.1.2, symTreeEq_eq f1 f2 h.2]
  | .letJoin l1 c1, .letJoin l2 c2, h => by
      simp only [symTreeEq, Bool.and_eq_true] at h
      rw [symTreeEq_eq l1 l2 h.1, symTreeEq_eq c1 c2 h.2]
  | .ret _, .trap _, h | .ret _, .tailcall _ _, h | .ret _, .jmp _ _, h | .ret _, .eff _ _, h | .ret _, .branch _ _ _, h | .ret _, .letJoin _ _, h
  | .trap _, .ret _, h | .trap _, .tailcall _ _, h | .trap _, .jmp _ _, h | .trap _, .eff _ _, h | .trap _, .branch _ _ _, h | .trap _, .letJoin _ _, h
  | .tailcall _ _, .ret _, h | .tailcall _ _, .trap _, h | .tailcall _ _, .jmp _ _, h | .tailcall _ _, .eff _ _, h | .tailcall _ _, .branch _ _ _, h | .tailcall _ _, .letJoin _ _, h
  | .jmp _ _, .ret _, h | .jmp _ _, .trap _, h | .jmp _ _, .tailcall _ _, h | .jmp _ _, .eff _ _, h | .jmp _ _, .branch _ _ _, h | .jmp _ _, .letJoin _ _, h
  | .eff _ _, .ret _, h | .eff _ _, .trap _, h | .eff _ _, .tailcall _ _, h | .eff _ _, .jmp _ _, h | .eff _ _, .branch _ _ _, h | .eff _ _, .letJoin _ _, h
  | .branch _ _ _, .ret _, h | .branch _ _ _, .trap _, h | .branch _ _ _, .tailcall _ _, h | .branch _ _ _, .jmp _ _, h | .branch _ _ _, .eff _ _, h | .branch _ _ _, .letJoin _ _, h
  | .letJoin _ _, .ret _, h | .letJoin _ _, .trap _, h | .letJoin _ _, .tailcall _ _, h | .letJoin _ _, .jmp _ _, h | .letJoin _ _, .eff _ _, h | .letJoin _ _, .branch _ _ _, h =>
      by cases h

/-- Canonicalizing `ite` constructor (constant folding + exact relational polarity normalization). -/
def normIte (cond : SymExpr) (tBr fBr : SymTree) : SymTree :=
  match cond with
  | .const k => if k != 0 then tBr else fBr
  | .bin .eq (.const c) b => if c == 0 then .branch b fBr tBr else .branch (.bin .eq (.const c) b) tBr fBr
  | .bin .eq a (.const c) => if c == 0 then .branch a fBr tBr else .branch (.bin .eq a (.const c)) tBr fBr
  | .bin .ne (.const c) b => if c == 0 then .branch b tBr fBr else .branch (normBin .eq (.const c) b) fBr tBr
  | .bin .ne a (.const c) => if c == 0 then .branch a tBr fBr else .branch (normBin .eq a (.const c)) fBr tBr
  | .bin .ne a b => .branch (normBin .eq a b) fBr tBr
  | .bin .gtS a b => .branch (normBin .leS a b) fBr tBr
  | .bin .geS a b => .branch (normBin .ltS a b) fBr tBr
  | .bin .gtU a b => .branch (normBin .leU a b) fBr tBr
  | .bin .geU a b => .branch (normBin .ltU a b) fBr tBr
  | .bin .ltS (.const c) b => .branch (normBin .leS b (.const c)) fBr tBr
  | .bin .leS (.const c) b => .branch (normBin .ltS b (.const c)) fBr tBr
  | .bin .ltU (.const c) b => .branch (normBin .leU b (.const c)) fBr tBr
  | .bin .leU (.const c) b => .branch (normBin .ltU b (.const c)) fBr tBr
  | _ => .branch cond tBr fBr

/-- Rename cutpoint block IDs inside a `SymTree` (used when `optMod`/`mirMod`/`Wasm` loop headers have different IDs!). -/
def renameSymTreeCuts (cmap : List (BlockId × BlockId)) : SymTree → SymTree
  | .ret vs => .ret vs
  | .trap k => .trap k
  | .tailcall c as => .tailcall c as
  | .jmp cid as =>
      match cmap.find? (fun p => p.1 == cid) with
      | some (_, cid') => .jmp cid' as
      | none => .jmp cid as
  | .eff e next => .eff e (renameSymTreeCuts cmap next)
  | .branch c t f => .branch c (renameSymTreeCuts cmap t) (renameSymTreeCuts cmap f)
  | .letJoin l c => .letJoin (renameSymTreeCuts cmap l) (renameSymTreeCuts cmap c)

/-- Universal `SymTree` concrete evaluator parameterized by target `(onCall, onCut)` transitions! -/
def evalSymTree
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots : Nat → Option Int64) (effIdx : Nat) (effEnv : Nat → Option Int64)
    (t : SymTree) (st : AirState) (fuel : Nat) : EvalRes :=
  match t with
  | .ret es =>
      match es.mapM (evalSym slots effEnv) with
      | some vals => .done (.ret vals st.trace)
      | none => .done .ub
  | .trap k => .done (.trap k st.trace)
  | .tailcall callee es =>
      match fuel with
      | 0 => .timeout
      | f' + 1 =>
          match es.mapM (evalSym slots effEnv) with
          | some argVals => onCall callee argVals st f'
          | none => .done .ub
  | .jmp cid es =>
      match fuel with
      | 0 => .timeout
      | f' + 1 =>
          match es.mapM (evalSym slots effEnv) with
          | some argVals => onCut cid argVals st f'
          | none => .done .ub
  | .branch cond tBr fBr =>
      match evalSym slots effEnv cond with
      | none => .done .ub
      | some cv =>
          if cv != 0 then evalSymTree onCall onCut slots effIdx effEnv tBr st fuel
          else evalSymTree onCall onCut slots effIdx effEnv fBr st fuel
  | .eff e next =>
      let setEff (v : Int64) : Nat → Option Int64 := fun k => if k == effIdx then some v else effEnv k
      match e with
      | .divS ea eb =>
          match evalSym slots effEnv ea, evalSym slots effEnv eb with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.trace)
              else evalSymTree onCall onCut slots (effIdx + 1) (setEff (tvDivS64 va vb)) next st fuel
          | _, _ => .done .ub
      | .remS ea eb =>
          match evalSym slots effEnv ea, evalSym slots effEnv eb with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.trace)
              else evalSymTree onCall onCut slots (effIdx + 1) (setEff (tvRemS64 va vb)) next st fuel
          | _, _ => .done .ub
      | .checkBounds ei el =>
          match evalSym slots effEnv ei, evalSym slots effEnv el with
          | some vi, some vl =>
              if vi.toInt < 0 || vi.toInt ≥ vl.toInt then .done (.trap .boundsFail st.trace)
              else evalSymTree onCall onCut slots (effIdx + 1) (setEff vi) next st fuel
          | _, _ => .done .ub
      | .checkTag ev tag =>
          match evalSym slots effEnv ev with
          | some vv =>
              if (vv.toUInt64 &&& 7).toNat != tag then .done (.trap .tagFail st.trace)
              else evalSymTree onCall onCut slots (effIdx + 1) (setEff vv) next st fuel
          | none => .done .ub
      | .load eaddr width =>
          match evalSym slots effEnv eaddr with
          | some va =>
              let rv := memReadBytes st.mem va width
              evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next st fuel
          | none => .done .ub
      | .store eaddr eval width =>
          match evalSym slots effEnv eaddr, evalSym slots effEnv eval with
          | some va, some vv =>
              let mem' := memWriteBytes st.mem va vv width
              evalSymTree onCall onCut slots (effIdx + 1) (setEff vv) next { st with mem := mem' } fuel
          | _, _ => .done .ub
      | .call callee eargs =>
          match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match eargs.mapM (evalSym slots effEnv) with
              | none => .done .ub
              | some argVals =>
                  match onCall callee argVals st f' with
                  | .timeout => .timeout
                  | .done .ub => .done .ub
                  | .done (.trap k tr) => .done (.trap k tr)
                  | .done (.ret rvs tr') =>
                      match rvs with
                      | [rv] =>
                          evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next { st with trace := tr' } f'
                      | _ => .done .ub
      | .callRt sym eargs =>
          match eargs.mapM (evalSym slots effEnv) with
          | none => .done .ub
          | some argVals =>
              let rv := rtCallStepVal sym argVals st.rtSeq
              evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next { st with rtSeq := st.rtSeq + 1 } fuel
      | .tvecLen sym ev stCode =>
          match evalSym slots effEnv ev with
          | some vv =>
              if tvAnd64 vv 7 == 5 && tvAnd64 (memReadBytes st.mem (vv + (-5)) 8) 248 == Int64.ofNat stCode then
                let rv := tvShl64 (memReadBytes st.mem (vv + 3) 8) 3
                evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next st fuel
              else
                let rv := rtCallStepVal sym [vv] st.rtSeq
                evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next { st with rtSeq := st.rtSeq + 1 } fuel
          | none => .done .ub
      | .i64Clz ev =>
          match evalSym slots effEnv ev with
          | some vv =>
              if tvAnd64 vv 7 == 0 then
                let rv := tvShl64 (tvClz64 (tvShrS64 vv 3)) 3
                evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next st fuel
              else
                let rv := rtCallStepVal "rt_b_i64_clz" [vv] st.rtSeq
                evalSymTree onCall onCut slots (effIdx + 1) (setEff rv) next { st with rtSeq := st.rtSeq + 1 } fuel
          | none => .done .ub
      | .printI64 ev =>
          match evalSym slots effEnv ev with
          | some vv =>
              evalSymTree onCall onCut slots (effIdx + 1) (setEff vv) next { st with trace := st.trace ++ [vv] } fuel
          | none => .done .ub
      | .allocFresh es =>
          match evalSym slots effEnv es with
          | some vs =>
              let ptr := st.nextAlloc
              let nxt := ptr + (if vs.toInt > 0 then vs else 8)
              evalSymTree onCall onCut slots (effIdx + 1) (setEff ptr) next { st with nextAlloc := nxt } fuel
          | none => .done .ub
      | .reuseInPlace eb _ =>
          match evalSym slots effEnv eb with
          | some vb =>
              evalSymTree onCall onCut slots (effIdx + 1) (setEff vb) next st fuel
          | none => .done .ub
  | .letJoin lhs cont =>
      match evalSymTree onCall onCut slots effIdx effEnv lhs st fuel with
      | .done (.ret [v] _) =>
          let setEff : Nat → Option Int64 := fun k => if k == effIdx then some v else effEnv k
          evalSymTree onCall onCut slots (effIdx + 1) setEff cont st fuel
      | res => res

/-- Exact soundness of `normIte` whenever `cond` evaluates to a value `cv` (0 sorry!). -/
theorem evalSymTree_normIte
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots : Nat → Option Int64) (effIdx : Nat) (effEnv : Nat → Option Int64)
    (cond : SymExpr) (cv : Int64) (hc : evalSym slots effEnv cond = some cv)
    (tBr fBr : SymTree) (st : AirState) (fuel : Nat) :
    evalSymTree onCall onCut slots effIdx effEnv (normIte cond tBr fBr) st fuel =
    evalSymTree onCall onCut slots effIdx effEnv (.branch cond tBr fBr) st fuel := by
  cases cond with
  | const k => cases hk : (k != 0) <;> simp [normIte, evalSymTree, evalSym, hk]
  | slot _ | eff _ | un _ _ | select _ _ _ => rfl | bin op a b =>
      simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
          cases hb : evalSym slots effEnv b with | none => simp [ha, hb] at hc | some vb =>
              simp only [ha, hb, Option.some.injEq] at hc; cases op with
              | ne =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha; by_cases hc0 : c == 0
                      · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                        simp only [normIte, beq_self_eq_true, ite_true, evalSymTree, evalSym, hb, evalPureBin, tvNe64]
                        by_cases hv : vb = 0
                        · subst hv; rfl
                        · have h1 : ((0 : Int64) != vb) = true := bne_iff_ne.mpr (Ne.symm hv)
                          have h2 : (vb != 0) = true := bne_iff_ne.mpr hv; simp [h1, h2]
                      · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0
                        simp only [normIte, hcf, Bool.false_eq_true, ite_false, evalSymTree, evalSym, hb,
                                   evalSym_normBin slots effEnv .eq (.const c) b c vb rfl hb, evalPureBin, tvEq64, tvNe64]
                        by_cases h : c = vb <;> simp [h]
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      cases b with
                      | const c =>
                          simp [evalSym] at hb; subst hb; by_cases hc0 : c == 0
                          · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                            simp only [normIte, beq_self_eq_true, ite_true]; conv => lhs; unfold evalSymTree; rw [ha]
                            conv => rhs; unfold evalSymTree; unfold evalSym; rw [ha]
                            simp only [evalSym, evalPureBin, tvNe64]; by_cases hv : va = 0
                            · subst hv; rfl
                            . have h2 : (va != 0) = true := bne_iff_ne.mpr hv; simp [h2]
                          · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0
                            simp only [normIte, hcf, Bool.false_eq_true, ite_false]
                            conv => lhs; unfold evalSymTree; rw [evalSym_normBin slots effEnv .eq _ (.const c) va c ha rfl]
                            conv => rhs; unfold evalSymTree; unfold evalSym; rw [ha]
                            simp only [evalSym, evalPureBin, tvEq64, tvNe64]; by_cases h : va = c <;> simp [h]
                      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                          simp only [normIte]
                          conv => lhs; unfold evalSymTree; rw [evalSym_normBin slots effEnv .eq _ _ va vb ha hb]
                          conv => rhs; unfold evalSymTree; unfold evalSym; rw [ha, hb]
                          simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : va = vb <;> simp [h]
              | gtS =>
                  simp only [normIte, evalSymTree, evalSym, ha, hb, evalSym_normBin slots effEnv .leS a b va vb ha hb,
                             evalPureBin, tvLeS64, tvGtS64]
                  by_cases h : va.toInt ≤ vb.toInt
                  · have h2 : ¬ (va.toInt > vb.toInt) := by omega
                    simp [h, h2]
                  · have h2 : va.toInt > vb.toInt := by omega
                    simp [h, h2]
              | geS =>
                  simp only [normIte, evalSymTree, evalSym, ha, hb, evalSym_normBin slots effEnv .ltS a b va vb ha hb,
                             evalPureBin, tvLtS64, tvGeS64]
                  by_cases h : va.toInt < vb.toInt
                  · have h2 : ¬ (va.toInt ≥ vb.toInt) := by omega
                    simp [h, h2]
                  · have h2 : va.toInt ≥ vb.toInt := by omega
                    simp [h, h2]
              | gtU =>
                  simp only [normIte, evalSymTree, evalSym, ha, hb, evalSym_normBin slots effEnv .leU a b va vb ha hb,
                             evalPureBin, tvLeU64, tvGtU64]
                  by_cases h : va.toUInt64 ≤ vb.toUInt64
                  · have h2 : ¬ (va.toUInt64 > vb.toUInt64) := Nat.not_lt.mpr h
                    simp [h, h2]
                  . have h2 : va.toUInt64 > vb.toUInt64 := Nat.lt_of_not_le h; simp [h, h2]
              | geU =>
                  simp only [normIte, evalSymTree, evalSym, ha, hb, evalSym_normBin slots effEnv .ltU a b va vb ha hb,
                             evalPureBin, tvLtU64, tvGeU64]
                  by_cases h : va.toUInt64 < vb.toUInt64
                  · have h2 : ¬ (va.toUInt64 ≥ vb.toUInt64) := Nat.not_le.mpr h
                    simp [h, h2]
                  . have h2 : va.toUInt64 >= vb.toUInt64 := Nat.le_of_not_lt h; simp [h, h2]
              | eq =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha; by_cases hc0 : c == 0
                      · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                        simp only [normIte, beq_self_eq_true, ite_true, evalSymTree, evalSym, hb, evalPureBin, tvEq64]
                        by_cases hv : vb = 0
                        · subst hv; rfl
                        · have h1 : ((0 : Int64) == vb) = false := beq_false_of_ne (Ne.symm hv)
                          have h2 : (vb != 0) = true := bne_iff_ne.mpr hv; simp [h1, h2]
                      . have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0; simp [normIte, hcf]
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      cases b with
                      | const c =>
                          simp [evalSym] at hb; subst hb; by_cases hc0 : c == 0
                          · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                            simp only [normIte, beq_self_eq_true, ite_true]; conv => lhs; unfold evalSymTree; rw [ha]
                            conv => rhs; unfold evalSymTree; unfold evalSym; rw [ha]
                            simp only [evalSym, evalPureBin, tvEq64]; by_cases hv : va = 0
                            · subst hv; rfl
                            · have h1 : (va == (0 : Int64)) = false := beq_false_of_ne hv
                              have h2 : (va != 0) = true := bne_iff_ne.mpr hv; simp [h1, h2]
                          . have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0; simp [normIte, hcf]
                      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rfl
              | ltS =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      simp only [normIte, evalSymTree, evalSym, hb, evalSym_normBin slots effEnv .leS b (.const c) vb c hb rfl,
                        evalPureBin, tvLtS64, tvLeS64]
                      by_cases h : vb.toInt ≤ c.toInt
                      · have h2 : ¬(c.toInt < vb.toInt) := by omega
                        simp [h, h2]
                      · have h2 : c.toInt < vb.toInt := by omega
                        simp [h, h2]
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rfl
              | leS =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      simp only [normIte, evalSymTree, evalSym, hb, evalSym_normBin slots effEnv .ltS b (.const c) vb c hb rfl,
                        evalPureBin, tvLeS64, tvLtS64]
                      by_cases h : vb.toInt < c.toInt
                      · have h2 : ¬(c.toInt ≤ vb.toInt) := by omega
                        simp [h, h2]
                      · have h2 : c.toInt ≤ vb.toInt := by omega
                        simp [h, h2]
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rfl
              | ltU =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      simp only [normIte, evalSymTree, evalSym, hb, evalSym_normBin slots effEnv .leU b (.const c) vb c hb rfl,
                        evalPureBin, tvLtU64, tvLeU64]
                      by_cases h : vb.toUInt64 ≤ c.toUInt64
                      · have h2 : ¬(c.toUInt64 < vb.toUInt64) := Nat.not_lt.mpr h
                        simp [h, h2]
                      . have h2 : c.toUInt64 < vb.toUInt64 := Nat.lt_of_not_le h; simp [h, h2]
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rfl
              | leU =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      simp only [normIte, evalSymTree, evalSym, hb, evalSym_normBin slots effEnv .ltU b (.const c) vb c hb rfl,
                        evalPureBin, tvLeU64, tvLtU64]
                      by_cases h : vb.toUInt64 < c.toUInt64
                      · have h2 : ¬(c.toUInt64 ≤ vb.toUInt64) := Nat.not_le.mpr h
                        simp [h, h2]
                      . have h2 : c.toUInt64 <= vb.toUInt64 := Nat.le_of_not_lt h; simp [h, h2]
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ => rfl
              | add | sub | mul | mulh | bitAnd | bitOr | bitXor | shl | shrU | shrS | sfSet | sfClr => rfl

/-- Universal fuel monotonicity for `evalSymTree` given monotonic `(onCall, onCut)`. -/
theorem evalSymTree_mono
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (hCallMono : ∀ nm as st o f1 f2, f1 ≤ f2 → onCall nm as st f1 = .done o → onCall nm as st f2 = .done o)
    (hCutMono : ∀ cid as st o f1 f2, f1 ≤ f2 → onCut cid as st f1 = .done o → onCut cid as st f2 = .done o)
    (t : SymTree) :
    ∀ (slots effEnv : Nat → Option Int64) (effIdx : Nat) (st : AirState) (o : Obs) (f1 f2 : Nat),
      f1 ≤ f2 →
      evalSymTree onCall onCut slots effIdx effEnv t st f1 = .done o →
      evalSymTree onCall onCut slots effIdx effEnv t st f2 = .done o := by
  induction t with
  | ret es => intro _ _ _ _ _ _ _ _ h; exact h | trap k => intro _ _ _ _ _ _ _ _ h; exact h
  | tailcall callee es =>
      intro slots effEnv effIdx st o f1 f2 hle h; cases f1 with | zero => simp [evalSymTree] at h | succ f1' =>
          cases f2 with | zero => omega | succ f2' =>
              simp only [evalSymTree] at h |-; cases hm : es.mapM (evalSym slots effEnv) <;> simp only [hm] at h |-
              · exact h
              · exact hCallMono callee _ st o f1' f2' (Nat.le_of_succ_le_succ hle) h
  | jmp cid es =>
      intro slots effEnv effIdx st o f1 f2 hle h; cases f1 with | zero => simp [evalSymTree] at h | succ f1' =>
          cases f2 with | zero => omega | succ f2' =>
              simp only [evalSymTree] at h |-; cases hm : es.mapM (evalSym slots effEnv) <;> simp only [hm] at h |-
              · exact h
              · exact hCutMono cid _ st o f1' f2' (Nat.le_of_succ_le_succ hle) h
  | branch c tb fb iht ihf =>
      intro slots effEnv effIdx st o f1 f2 hle h; simp only [evalSymTree] at h |-
      cases hc : evalSym slots effEnv c <;> simp only [hc] at h ⊢
      · exact h
      · split at h <;> split <;> try contradiction
        · exact iht slots effEnv effIdx st o f1 f2 hle h
        · exact ihf slots effEnv effIdx st o f1 f2 hle h
  | eff e next ih =>
      intro slots effEnv effIdx st o f1 f2 hle h; cases e with
      | divS ea eb | remS ea eb | checkBounds ea eb =>
          simp only [evalSymTree] at h ⊢
          cases ha : evalSym slots effEnv ea <;> cases hb : evalSym slots effEnv eb <;> simp only [ha, hb] at h ⊢
          all_goals try exact h
          split at h <;> split <;> try contradiction
          · exact h
          · exact ih slots _ (effIdx + 1) st o f1 f2 hle h
      | checkTag ev tag =>
          simp only [evalSymTree] at h |-; cases ha : evalSym slots effEnv ev <;> simp only [ha] at h |-
          · exact h
          · split at h <;> split <;> try contradiction
            · exact h
            · exact ih slots _ (effIdx + 1) st o f1 f2 hle h
      | load ea w =>
          simp only [evalSymTree] at h |-; cases ha : evalSym slots effEnv ea <;> simp only [ha] at h |-
          · exact h
          · exact ih slots _ (effIdx + 1) st o f1 f2 hle h
      | store ea ev w =>
          simp only [evalSymTree] at h ⊢
          cases ha : evalSym slots effEnv ea <;> cases hb : evalSym slots effEnv ev <;> simp only [ha, hb] at h ⊢
          all_goals first | exact h | exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
      | call callee eargs =>
          cases f1 with | zero => simp [evalSymTree] at h | succ f1' =>
              cases f2 with | zero => omega | succ f2' =>
                  have hle' := Nat.le_of_succ_le_succ hle; simp only [evalSymTree] at h |-
                  cases ha : eargs.mapM (evalSym slots effEnv) with
                  | none => simp only [ha] at h |-; exact h | some argVals =>
                      simp only [ha] at h |-; cases hc : onCall callee argVals st f1' with
                      | timeout => simp only [hc] at h; contradiction | done co =>
                          simp only [hc] at h; rw [hCallMono callee argVals st co f1' f2' hle' hc]; cases co with
                          | ub | trap _ _ => exact h | ret rvs tr' =>
                              cases rvs with | nil => exact h | cons rv rt =>
                                  cases rt with
                                  | nil => exact ih slots _ (effIdx + 1) { st with trace := tr' } o f1' f2' hle' h
                                  | cons _ _ => exact h
      | callRt sym eargs =>
          simp only [evalSymTree] at h |-; cases ha : eargs.mapM (evalSym slots effEnv) <;> simp only [ha] at h |-
          · exact h
          · exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
      | tvecLen sym ev stCode =>
          simp only [evalSymTree] at h |-; cases ha : evalSym slots effEnv ev <;> simp only [ha] at h |-
          · exact h
          · split at h
            · rename_i hcnd; simp only [hcnd, ite_true]; exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
            · rename_i hcnd; simp only [hcnd]; exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
      | i64Clz ev =>
          simp only [evalSymTree] at h |-; cases ha : evalSym slots effEnv ev <;> simp only [ha] at h |-
          · exact h
          · split at h
            · rename_i hcnd; simp only [hcnd, ite_true]; exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
            · rename_i hcnd; simp only [hcnd]; exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
      | printI64 ev | allocFresh ev | reuseInPlace ev _ =>
          simp only [evalSymTree] at h |-; cases ha : evalSym slots effEnv ev <;> simp only [ha] at h |-
          · exact h
          · exact ih slots _ (effIdx + 1) _ o f1 f2 hle h
  | letJoin lhs cont ihl ihc =>
      intro slots effEnv effIdx st o f1 f2 hle h; simp only [evalSymTree] at h |-
      cases hl : evalSymTree onCall onCut slots effIdx effEnv lhs st f1 with
      | timeout => simp only [hl] at h; contradiction | done ol =>
          simp only [hl] at h; rw [ihl slots effEnv effIdx st ol f1 f2 hle hl]; cases ol with
          | ub | trap _ _ => exact h | ret rvs _ =>
              cases rvs with | nil => exact h | cons v rs =>
                  cases rs with | nil => exact ihc slots _ (effIdx + 1) st o f1 f2 hle h | cons _ _ => exact h

/-- Universal simulation transfer across `evalSymTree` for ALL 3 stages (0 sorry!). -/
theorem evalSymTree_sim
    (onCall1 onCall2 : String → List Int64 → AirState → Nat → EvalRes)
    (onCut1 onCut2 : BlockId → List Int64 → AirState → Nat → EvalRes)
    (hCallMono2 : ∀ nm as st o f1 f2, f1 ≤ f2 → onCall2 nm as st f1 = .done o → onCall2 nm as st f2 = .done o)
    (hCutMono2 : ∀ cid as st o f1 f2, f1 ≤ f2 → onCut2 cid as st f1 = .done o → onCut2 cid as st f2 = .done o)
    (t : SymTree) :
    ∀ (slots effEnv : Nat → Option Int64) (effIdx : Nat) (st : AirState) (o : Obs) (f1 : Nat),
      (∀ nm as st' o' f', f' < f1 → onCall1 nm as st' f' = .done o' → ∃ f2, onCall2 nm as st' f2 = .done o') →
      (∀ cid as st' o' f', f' < f1 → onCut1 cid as st' f' = .done o' → ∃ f2, onCut2 cid as st' f2 = .done o') →
      evalSymTree onCall1 onCut1 slots effIdx effEnv t st f1 = .done o →
      ∃ f2, evalSymTree onCall2 onCut2 slots effIdx effEnv t st f2 = .done o := by
  induction t with
  | ret es => intro _ _ _ _ _ _ _ _ h; exact (.intro 0 h) | trap k => intro _ _ _ _ _ _ _ _ h; exact (.intro 0 h)
  | tailcall callee es =>
      intro slots effEnv effIdx st o f1 hCall _ h; cases f1 with | zero => simp [evalSymTree] at h | succ f1' =>
          simp only [evalSymTree] at h; cases hm : es.mapM (evalSym slots effEnv) with
          | none => simp [hm] at h; subst h; exact (.intro 1 (by simp [evalSymTree, hm])) | some argVals =>
              simp only [hm] at h; cases (hCall callee argVals st o f1' (Nat.lt_succ_self f1') h); rename_i f2 hf2
              exact ⟨f2 + 1, by simp [evalSymTree, hm, hf2]⟩
  | jmp cid es =>
      intro slots effEnv effIdx st o f1 _ hCut h; cases f1 with | zero => simp [evalSymTree] at h | succ f1' =>
          simp only [evalSymTree] at h; cases hm : es.mapM (evalSym slots effEnv) with
          | none => simp [hm] at h; subst h; exact (.intro 1 (by simp [evalSymTree, hm])) | some argVals =>
              simp only [hm] at h; cases (hCut cid argVals st o f1' (Nat.lt_succ_self f1') h); rename_i f2 hf2
              exact ⟨f2 + 1, by simp [evalSymTree, hm, hf2]⟩
  | branch c tb fb iht ihf =>
      intro slots effEnv effIdx st o f1 hCall hCut h; simp only [evalSymTree] at h
      cases hc : evalSym slots effEnv c with
      | none => simp [hc] at h; subst h; exact (.intro 0 (by simp [evalSymTree, hc])) | some cv =>
          simp only [hc] at h; by_cases hnz : (cv != 0)
          . simp only [hnz, ite_true] at h; cases (iht slots effEnv effIdx st o f1 hCall hCut h); rename_i f2 hf2
            exact ⟨f2, by simp [evalSymTree, hc, hnz, hf2]⟩
          . simp only [hnz] at h; cases (ihf slots effEnv effIdx st o f1 hCall hCut h); rename_i f2 hf2
            exact ⟨f2, by simp [evalSymTree, hc, hnz, hf2]⟩
  | eff e next ih =>
      intro slots effEnv effIdx st o f1 hCall hCut h; cases e with
      | divS ea eb =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ea with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some va =>
              cases hb : evalSym slots effEnv eb with
              | none => simp only [ha, hb] at h; exact ⟨0, by simp only [evalSymTree, ha, hb]; exact h⟩
              | some vb =>
                  simp only [ha, hb] at h; cases hz : (vb == 0)
                  · simp only [hz, Bool.false_eq_true, ite_false] at h
                    obtain ⟨f2, hf2⟩ := ih slots _ (effIdx + 1) st o f1 hCall hCut h
                    exact ⟨f2, by simp only [evalSymTree, ha, hb, hz, Bool.false_eq_true, ite_false]; exact hf2⟩
                  · simp only [hz, ite_true] at h
                    exact ⟨0, by simp only [evalSymTree, ha, hb, hz, ite_true]; exact h⟩
      | remS ea eb =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ea with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some va =>
              cases hb : evalSym slots effEnv eb with
              | none => simp only [ha, hb] at h; exact ⟨0, by simp only [evalSymTree, ha, hb]; exact h⟩
              | some vb =>
                  simp only [ha, hb] at h; cases hz : (vb == 0)
                  · simp only [hz, Bool.false_eq_true, ite_false] at h
                    obtain ⟨f2, hf2⟩ := ih slots _ (effIdx + 1) st o f1 hCall hCut h
                    exact ⟨f2, by simp only [evalSymTree, ha, hb, hz, Bool.false_eq_true, ite_false]; exact hf2⟩
                  · simp only [hz, ite_true] at h
                    exact ⟨0, by simp only [evalSymTree, ha, hb, hz, ite_true]; exact h⟩
      | checkBounds ei el =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ei with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some vi =>
              cases hb : evalSym slots effEnv el with
              | none => simp only [ha, hb] at h; exact ⟨0, by simp only [evalSymTree, ha, hb]; exact h⟩
              | some vl =>
                  simp only [ha, hb] at h; cases hoob : (decide (vi.toInt < 0) || decide (vi.toInt >= vl.toInt))
                  · simp only [hoob, Bool.false_eq_true, ite_false] at h
                    obtain ⟨f2, hf2⟩ := ih slots _ (effIdx + 1) st o f1 hCall hCut h
                    exact ⟨f2, by simp only [evalSymTree, ha, hb, hoob, Bool.false_eq_true, ite_false]; exact hf2⟩
                  · simp only [hoob, ite_true] at h
                    exact ⟨0, by simp only [evalSymTree, ha, hb, hoob, ite_true]; exact h⟩
      | checkTag ev tag =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ev with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some vv =>
              simp only [ha] at h; cases hbad : ((vv.toUInt64 &&& 7).toNat != tag)
              · simp only [hbad, Bool.false_eq_true, ite_false] at h
                obtain ⟨f2, hf2⟩ := ih slots _ (effIdx + 1) st o f1 hCall hCut h
                exact ⟨f2, by simp only [evalSymTree, ha, hbad, Bool.false_eq_true, ite_false]; exact hf2⟩
              · simp only [hbad, ite_true] at h
                exact ⟨0, by simp only [evalSymTree, ha, hbad, ite_true]; exact h⟩
      | load ea w =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ea with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some va =>
              simp only [ha] at h; cases (ih slots _ (effIdx + 1) st o f1 hCall hCut h); rename_i f2 hf2
              exact ⟨f2, by simp only [evalSymTree, ha]; exact hf2⟩
      | store ea ev w =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ea with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some va =>
              cases hb : evalSym slots effEnv ev with
              | none => simp only [ha, hb] at h; exact ⟨0, by simp only [evalSymTree, ha, hb]; exact h⟩
              | some vv =>
                  simp only [ha, hb] at h; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
                  exact ⟨f2, by simp only [evalSymTree, ha, hb]; exact hf2⟩
      | call callee eargs =>
          cases f1 with | zero => simp [evalSymTree] at h | succ f1' =>
              simp only [evalSymTree] at h; cases ha : eargs.mapM (evalSym slots effEnv) with
              | none => simp only [ha] at h; exact ⟨1, by simp only [evalSymTree, ha]; exact h⟩
              | some argVals =>
                  simp only [ha] at h; cases hc : onCall1 callee argVals st f1' with
                  | timeout => simp only [hc] at h; contradiction | done co =>
                      simp only [hc] at h
                      cases (hCall callee argVals st co f1' (Nat.lt_succ_self f1') hc); rename_i fc2 hfc2; cases co with
                      | ub => exact ⟨fc2 + 1, by simp only [evalSymTree, ha, hfc2]; exact h⟩
                      | trap k tr => exact ⟨fc2 + 1, by simp only [evalSymTree, ha, hfc2]; exact h⟩
                      | ret rvs tr' =>
                          cases rvs with
                          | nil => exact ⟨fc2 + 1, by simp only [evalSymTree, ha, hfc2]; exact h⟩
                          | cons rv rt =>
                              cases rt with
                              | cons _ _ => exact ⟨fc2 + 1, by simp only [evalSymTree, ha, hfc2]; exact h⟩
                              | nil =>
                                  have hCall' : ∀ nm as st' o' f', f' < f1' → onCall1 nm as st' f' = .done o' →
                                      ∃ f2, onCall2 nm as st' f2 = .done o' :=
                                    fun nm as st' o' f' hlt => hCall nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1'))
                                  have hCut' : ∀ cid as st' o' f', f' < f1' → onCut1 cid as st' f' = .done o' →
                                      ∃ f2, onCut2 cid as st' f2 = .done o' :=
                                    fun cid as st' o' f' hlt => hCut cid as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1'))
                                  obtain ⟨fn2, hfn2⟩ := ih slots _ (effIdx + 1) { st with trace := tr' } o f1' hCall' hCut' h
                                  let fm := Nat.max fc2 fn2
                                  have hfcM := hCallMono2 callee argVals st (.ret [rv] tr') fc2 fm (Nat.le_max_left _ _) hfc2
                                  have hfnM := evalSymTree_mono onCall2 onCut2 hCallMono2 hCutMono2 next
                                    slots _ (effIdx + 1) { st with trace := tr' } o fn2 fm (Nat.le_max_right _ _) hfn2
                                  exact ⟨fm + 1, by simp only [evalSymTree, ha, hfcM]; exact hfnM⟩
      | callRt sym eargs =>
          simp only [evalSymTree] at h; cases ha : eargs.mapM (evalSym slots effEnv) with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some argVals =>
              simp only [ha] at h; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
              exact ⟨f2, by simp only [evalSymTree, ha]; exact hf2⟩
      | tvecLen sym ev stCode =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ev with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some vv =>
              simp only [ha] at h; split at h
              . rename_i hcnd; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
                exact ⟨f2, by simp only [evalSymTree, ha, hcnd, ite_true]; exact hf2⟩
              . rename_i hcnd; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
                exact ⟨f2, by simp only [evalSymTree, ha, hcnd]; exact hf2⟩
      | i64Clz ev =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ev with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some vv =>
              simp only [ha] at h; split at h
              . rename_i hcnd; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
                exact ⟨f2, by simp only [evalSymTree, ha, hcnd, ite_true]; exact hf2⟩
              . rename_i hcnd; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
                exact ⟨f2, by simp only [evalSymTree, ha, hcnd]; exact hf2⟩
      | printI64 ev | allocFresh ev | reuseInPlace ev _ =>
          simp only [evalSymTree] at h; cases ha : evalSym slots effEnv ev with
          | none => simp only [ha] at h; exact (.intro 0 (by simp only [evalSymTree, ha]; exact h)) | some vv =>
              simp only [ha] at h; cases (ih slots _ (effIdx + 1) _ o f1 hCall hCut h); rename_i f2 hf2
              exact ⟨f2, by simp only [evalSymTree, ha]; exact hf2⟩
  | letJoin lhs cont ihl ihc =>
      intro slots effEnv effIdx st o f1 hCall hCut h; simp only [evalSymTree] at h
      cases hl : evalSymTree onCall1 onCut1 slots effIdx effEnv lhs st f1 with
      | timeout => simp only [hl] at h; contradiction | done ol =>
          simp only [hl] at h; cases (ihl slots effEnv effIdx st ol f1 hCall hCut hl); rename_i fl2 hfl2; cases ol with
          | ub => exact ⟨fl2, by simp only [evalSymTree, hfl2]; exact h⟩
          | trap k tr => exact (.intro fl2 (by simp only [evalSymTree, hfl2]; exact h)) | ret rvs tr =>
              cases rvs with | nil => exact (.intro fl2 (by simp only [evalSymTree, hfl2]; exact h)) | cons v rs =>
                  cases rs with | cons _ _ => exact (.intro fl2 (by simp only [evalSymTree, hfl2]; exact h)) | nil =>
                      obtain ⟨fc2, hfc2⟩ := ihc slots _ (effIdx + 1) st o f1 hCall hCut h
                      let fm := Nat.max fl2 fc2
                      have hlm := evalSymTree_mono onCall2 onCut2 hCallMono2 hCutMono2 lhs slots effEnv effIdx st (.ret [v] tr) fl2 fm (Nat.le_max_left _ _) hfl2
                      have hcm := evalSymTree_mono onCall2 onCut2 hCallMono2 hCutMono2 cont slots _ (effIdx + 1) st o fc2 fm (Nat.le_max_right _ _) hfc2
                      exact ⟨fm, by simp only [evalSymTree, hlm]; exact hcm⟩

/-- Helper: bind a list of block params onto an existing symbolic map `m`. -/
def symBindParams (m : NatMap SymExpr) : List VarId → List SymExpr → Option (NatMap SymExpr)
  | [], [] => some m
  | p :: ps, e :: es => symBindParams (m.insert p e) ps es
  | _, _ => none

/-- Generalization of `initSymMap_agrees`: works when binding `params` on top of ANY base environment `e0`! -/
theorem initSymMap_agrees_any (e0 : AirEnv) (params : List VarId) (args : List Int64) (env : AirEnv)
    (hdist : varsDistinct params = true)
    (hbind : envBindList e0 params args = some env) :
    SymAgrees (fun i => args[i]?) (fun _ => none) (initSymMap params) env := by
  have hgo : ∀ (idx : Nat) (m : NatMap SymExpr) (ps : List VarId) (as : List Int64) (eb e1 : AirEnv),
      varsDistinct ps = true →
      (∀ v, ps.contains v = true → m.find? v = none) →
      (∀ i, i < as.length → (fun k => args[k]?) (idx + i) = as[i]?) →
      SymAgrees (fun k => args[k]?) (fun _ => none) m eb →
      (∀ v, ps.contains v = false → e1 v = eb v) →
      envBindList eb ps as = some e1 →
      SymAgrees (fun k => args[k]?) (fun _ => none) (initSymMap.go idx m ps) e1 := by
    intro idx m ps
    induction ps generalizing idx m with
    | nil =>
        intro as eb e1 _ _ _ hag _ hbind; cases as with
        | nil => simp [envBindList] at hbind; subst hbind; exact hag | cons _ _ => simp [envBindList] at hbind
    | cons p ps ih =>
        intro as eb e1 hdist hdisj hshift hag _ hbind; cases as with
        | nil => simp [envBindList] at hbind | cons a as' =>
            have hdist := varsDistinct_cons p ps hdist; simp only [envBindList] at hbind
            have he0 : ∀ v, ps.contains v = false → e1 v = envSet eb p a v :=
              fun v hnot => envBindList_keep ps as' (envSet eb p a) e1 v hbind hnot
            have hag' : SymAgrees (fun k => args[k]?) (fun _ => none) (m.insert p (.slot idx)) (envSet eb p a) := by
              intro v e' hf; rw [NatMap.find?_insert] at hf; by_cases hv : v == p
              . simp [hv] at hf; subst hf; have ha0 : args[idx]? = some a := by
                  have := hshift 0 (Nat.zero_lt_succ _); simpa using this
                exact ⟨a, by simp [evalSym, ha0], by simp [envSet, hv]⟩
              . simp [hv] at hf; cases (hag v e' hf); rename_i w hpat328; cases hpat328; rename_i hw1 hw2
                exact ⟨w, hw1, by simp [envSet, hv, hw2]⟩
            exact ih (idx + 1) (m.insert p (.slot idx)) as' (envSet eb p a) e1 hdist.2
              (fun v hmem => by
                rw [NatMap.find?_insert]; have hne : (v == p) = false := by
                  by_cases hvp : v = p
                  · subst hvp; rw [hdist.1] at hmem; contradiction
                  · simp [BEq.beq, hvp]
                simp [hne]
                exact hdisj v (by simp only [List.contains_cons, hmem, Bool.or_true]))
              (fun i hi => by
                have := hshift (i + 1) (Nat.succ_lt_succ hi)
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
              hag' he0 hbind
  exact hgo 0 .empty params args e0 env hdist (fun _ _ => rfl) (fun i _ => by simp)
    (fun _ _ hf => by cases hf)
    (fun v hnot => envBindList_keep params args e0 env v hbind hnot)
    hbind

private theorem symBindParams_agrees (slots effEnv : Nat → Option Int64)
    (ps : List VarId) (es : List SymExpr) (vals : List Int64) (m m' : NatMap SymExpr) (env env' : AirEnv)
    (hag : SymAgrees slots effEnv m env)
    (hm : es.mapM (evalSym slots effEnv) = some vals)
    (hsb : symBindParams m ps es = some m')
    (heb : envBindList env ps vals = some env') :
    SymAgrees slots effEnv m' env' := by
  induction ps generalizing es vals m env with
  | nil =>
      cases es with
      | nil =>
          cases vals with
          | nil => simp [symBindParams] at hsb; simp [envBindList] at heb; subst hsb; subst heb; exact hag
          | cons _ _ => simp [List.mapM_nil] at hm
      | cons _ _ => simp [symBindParams] at hsb
  | cons p ps ih =>
      cases es with | nil => simp [symBindParams] at hsb | cons e es' =>
          simp only [List.mapM_cons] at hm; cases he : evalSym slots effEnv e with | none => simp [he] at hm | some v =>
              cases hms : es'.mapM (evalSym slots effEnv) with | none => simp [he, hms] at hm | some vs =>
                  simp only [he, hms, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
                  subst hm; simp only [symBindParams] at hsb
                  simp only [envBindList] at heb; exact ih es' vs (m.insert p e) (envSet env p v)
                    (symAgrees_insert slots effEnv m env hag p e v he) hms hsb heb

theorem symBindParams_fresh (k : Nat) (ps : List VarId) (es : List SymExpr) (m m' : NatMap SymExpr)
    (hfr : MapFresh k m) (hes : ∀ e, e ∈ es → FreshEffs k e)
    (hsb : symBindParams m ps es = some m') :
    MapFresh k m' := by
  induction ps generalizing es m with
  | nil => cases es <;> simp [symBindParams] at hsb; subst hsb; exact hfr | cons p ps ih =>
      cases es with | nil => simp [symBindParams] at hsb | cons e es' =>
          simp only [symBindParams] at hsb
          exact ih es' (m.insert p e) (mapFresh_insert k m hfr p e (hes e (List.Mem.head _)))
            (fun x hx => hes x (List.Mem.tail _ hx)) hsb

theorem symBindParams_len (m m' : NatMap SymExpr) (ps : List VarId) (es : List SymExpr)
    (h : symBindParams m ps es = some m') : ps.length = es.length := by
  induction ps generalizing es m with
  | nil => cases es <;> simp [symBindParams] at h; rfl
  | cons p ps ih => cases es <;> simp [symBindParams] at h; exact congrArg Nat.succ (ih _ _ h)

theorem symLookupList_fresh (k : Nat) (m : NatMap SymExpr) (hfr : MapFresh k m)
    (vs : List VarId) (es : List SymExpr) (h : symLookupList m vs = some es) :
    ∀ e, e ∈ es → FreshEffs k e := by
  induction vs generalizing es with | nil => simp [symLookupList] at h; subst h; intro e he; cases he | cons v vs ih =>
      simp only [symLookupList] at h; cases hv : m.find? v with | none => simp [hv] at h | some ev =>
          cases hr : symLookupList m vs with | none => simp [hv, hr] at h | some es' =>
              simp only [hv, hr, Option.some.injEq] at h; subst h; intro e he; cases he with
              | head => exact hfr v ev hv | tail _ ht => exact ih es' hr e ht

theorem list_mapM_len {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with | nil => simp [List.mapM_nil] at h; subst h; rfl | cons x xs ih =>
      simp only [List.mapM_cons] at h; cases hx : f x with | none => simp [hx] at h | some y =>
          cases hr : xs.mapM f with | none => simp [hx, hr] at h | some ys' =>
              simp only [hx, hr, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
              subst h; exact congrArg Nat.succ (ih ys' hr)

theorem low3Facts_stepEff (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (k : Nat) (val : Int64)
    (hf : Low3FactsHold slots effEnv facts) (hfr : ∀ e, e ∈ facts → FreshEffs k e) :
    Low3FactsHold slots (fun i => if i == k then some val else effEnv i) facts := by
  intro e he
  obtain ⟨v, hv1, hv2⟩ := hf e he
  exact ⟨v, by rw [evalSym_setEff_irrel slots effEnv k val e (hfr e he)]; exact hv1, hv2⟩

theorem addCondFacts_fresh (k : Nat) (cond : SymExpr) (taken : Bool) (facts : List SymExpr)
    (hc : FreshEffs k cond) (hf : ∀ e, e ∈ facts → FreshEffs k e) :
    ∀ e, e ∈ addCondFacts cond taken facts → FreshEffs k e := by
  have hExt : ∀ a x, extractAnd7? a = some x → FreshEffs k a → FreshEffs k x := by
    intro a x he ha; unfold extractAnd7? at he; split at he
    · split at he
      · cases he; exact ha.1
      · cases he
    · split at he
      · cases he; exact ha.2
      · cases he
    · cases he
  unfold addCondFacts
  split <;> first | exact hf | (
    split
    · cases he : extractAnd7? _ with
      | none => exact hf | some x =>
          intro e hm; cases hm with
          | head => first | exact hExt _ x he hc.1 | exact hExt _ x he hc.2
          | tail _ ht => exact hf e ht
    · exact hf)

/-- Definedness & freshness predicate along the taken execution path of a pure/ite/trap callee tree! -/
def PureTreeDef (slots effEnv : Nat → Option Int64) (k : Nat) : SymTree → Prop
  | .ret [rv] => (∃ v, evalSym slots effEnv rv = some v) ∧ FreshEffs k rv
  | .trap _ => True
  | .branch c t f => ∃ cv, evalSym slots effEnv c = some cv ∧ (if cv != 0 then PureTreeDef slots effEnv k t else PureTreeDef slots effEnv k f)
  | _ => False

/-- Pure/ite/trap callee tree binder for witness-guided non-recursive function inlining! -/
def bindSymTree (cont : SymExpr → Option SymTree) : SymTree → Option SymTree
  | .ret [rv] => cont rv
  | .trap k => some (.trap k)
  | .branch c t f =>
      match bindSymTree cont t, bindSymTree cont f with
      | some t', some f' => some (normIte c t' f')
      | _, _ => none
  | _ => none

private theorem pureTreeDef_of_normIte_taken {slots effEnv : Nat → Option Int64} {k : Nat}
    {c : SymExpr} {cv : Int64} (hc : evalSym slots effEnv c = some cv) {t f : SymTree}
    (htaken : (if cv != 0 then (∀ cont, (bindSymTree cont t).isSome = true → PureTreeDef slots effEnv k t)
               else (∀ cont, (bindSymTree cont f).isSome = true → PureTreeDef slots effEnv k f)))
    (cont : SymExpr → Option SymTree) (hb : (bindSymTree cont (normIte c t f)).isSome = true) :
    PureTreeDef slots effEnv k (normIte c t f) := by
  have hItePos : ∀ c' cv' t' f', evalSym slots effEnv c' = some cv' →
      (cv' != 0) = (cv != 0) →
      (bindSymTree cont (.branch c' t' f')).isSome = true →
      (if cv != 0 then (∀ ct, (bindSymTree ct t').isSome = true → PureTreeDef slots effEnv k t')
       else (∀ ct, (bindSymTree ct f').isSome = true → PureTreeDef slots effEnv k f')) →
      PureTreeDef slots effEnv k (.branch c' t' f') := by
    intro c' cv' t' f' hc' hpol hbi htk
    simp only [bindSymTree] at hbi
    cases h1 : bindSymTree cont t' with | none => simp [h1] at hbi | some _ =>
        cases h2 : bindSymTree cont f' with | none => simp [h1, h2] at hbi | some _ =>
            refine (.intro cv' (.intro hc' ?_)); rw [hpol]
            cases hnz : (cv != 0) <;> simp only [hnz, ite_true, Bool.false_eq_true, ite_false] at htk ⊢
            · exact htk cont (by simp [h2])
            · exact htk cont (by simp [h1])
  have hIteNeg : ∀ c' cv' t' f', evalSym slots effEnv c' = some cv' →
      (cv' != 0) = !(cv != 0) →
      (bindSymTree cont (.branch c' f' t')).isSome = true →
      (if cv != 0 then (∀ ct, (bindSymTree ct t').isSome = true → PureTreeDef slots effEnv k t')
       else (∀ ct, (bindSymTree ct f').isSome = true → PureTreeDef slots effEnv k f')) →
      PureTreeDef slots effEnv k (.branch c' f' t') := by
    intro c' cv' t' f' hc' hpol hbi htk
    simp only [bindSymTree] at hbi
    cases h1 : bindSymTree cont f' with | none => simp [h1] at hbi | some _ =>
        cases h2 : bindSymTree cont t' with | none => simp [h1, h2] at hbi | some _ =>
            refine (.intro cv' (.intro hc' ?_)); rw [hpol]
            cases hnz : (cv != 0) <;> simp only [hnz, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at htk ⊢
            · exact htk cont (by simp [h1])
            · exact htk cont (by simp [h2])
  cases c with
  | const k =>
      simp [evalSym] at hc; subst hc; simp only [normIte] at hb |-
      cases hk : (k != 0) <;> simp only [hk, ite_true, Bool.false_eq_true, ite_false] at htaken hb ⊢
      · exact htaken cont hb
      · exact htaken cont hb
  | slot _ | eff _ | un _ _ | select _ _ _ => exact hItePos _ cv t f hc rfl hb htaken | bin op a b =>
      simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with | none => simp [ha] at hc | some va =>
          cases hbv : evalSym slots effEnv b with | none => simp [ha, hbv] at hc | some vb =>
              simp only [ha, hbv, Option.some.injEq] at hc; subst hc; cases op with
              | ne =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha; by_cases hc0 : c == 0
                      · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                        simp only [normIte, beq_self_eq_true, ite_true] at hb |-; exact hItePos b vb t f hbv
                          (by simp only [evalPureBin, tvNe64]; by_cases hv : vb = 0
                              · subst hv; rfl
                              · have h1 : ((0 : Int64) != vb) = true := bne_iff_ne.mpr (Ne.symm hv)
                                have h2 : (vb != 0) = true := bne_iff_ne.mpr hv
                                simp [h1, h2]) hb htaken
                      · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0
                        simp only [normIte, hcf, Bool.false_eq_true, ite_false] at hb ⊢
                        exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .eq (.const c) b c vb rfl hbv)
                          (by simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : c = vb <;> simp [h]) hb htaken
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      cases b with
                      | const c =>
                          simp [evalSym] at hbv; subst hbv; by_cases hc0 : c == 0
                          · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                            simp only [normIte, beq_self_eq_true, ite_true] at hb |-; exact hItePos _ va t f ha
                              (by simp only [evalPureBin, tvNe64]; by_cases hv : va = 0
                                  · subst hv; rfl
                                  · have h2 : (va != 0) = true := bne_iff_ne.mpr hv
                                    simp [h2]) hb htaken
                          · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0
                            simp only [normIte, hcf, Bool.false_eq_true, ite_false] at hb ⊢
                            exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .eq _ (.const c) va c ha rfl)
                              (by simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : va = c <;> simp [h]) hb htaken
                      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                          exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .eq _ _ va vb ha hbv)
                            (by simp only [evalPureBin, tvEq64, tvNe64]; by_cases h : va = vb <;> simp [h]) hb htaken
              | gtS =>
                  exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .leS a b va vb ha hbv)
                    (by simp only [evalPureBin, tvLeS64, tvGtS64]; by_cases h : va.toInt ≤ vb.toInt
                        · have h2 : ¬ (va.toInt > vb.toInt) := by omega
                          simp [h, h2]
                        · have h2 : va.toInt > vb.toInt := by omega
                          simp [h, h2]) hb htaken
              | geS =>
                  exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .ltS a b va vb ha hbv)
                    (by simp only [evalPureBin, tvLtS64, tvGeS64]; by_cases h : va.toInt < vb.toInt
                        · have h2 : ¬ (va.toInt ≥ vb.toInt) := by omega
                          simp [h, h2]
                        · have h2 : va.toInt ≥ vb.toInt := by omega
                          simp [h, h2]) hb htaken
              | gtU =>
                  exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .leU a b va vb ha hbv)
                    (by simp only [evalPureBin, tvLeU64, tvGtU64]; by_cases h : va.toUInt64 ≤ vb.toUInt64
                        · have h2 : ¬ (va.toUInt64 > vb.toUInt64) := Nat.not_lt.mpr h
                          simp [h, h2]
                        · have h2 : va.toUInt64 > vb.toUInt64 := Nat.lt_of_not_le h
                          simp [h, h2]) hb htaken
              | geU =>
                  exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .ltU a b va vb ha hbv)
                    (by simp only [evalPureBin, tvLtU64, tvGeU64]; by_cases h : va.toUInt64 < vb.toUInt64
                        · have h2 : ¬ (va.toUInt64 ≥ vb.toUInt64) := Nat.not_le.mpr h
                          simp [h, h2]
                        · have h2 : va.toUInt64 ≥ vb.toUInt64 := Nat.le_of_not_lt h
                          simp [h, h2]) hb htaken
              | eq =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha; by_cases hc0 : c == 0
                      · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                        simp only [normIte, beq_self_eq_true, ite_true] at hb |-; exact hIteNeg b vb t f hbv
                          (by simp only [evalPureBin, tvEq64]; by_cases hv : vb = 0
                              · subst hv; rfl
                              · have h1 : ((0 : Int64) == vb) = false := beq_false_of_ne (Ne.symm hv)
                                have h2 : (vb != 0) = true := bne_iff_ne.mpr hv
                                simp [h1, h2]) hb htaken
                      · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0
                        simp only [normIte, hcf, Bool.false_eq_true, ite_false] at hb ⊢
                        exact hItePos _ _ t f (by simp [evalSym, hbv]) rfl hb htaken
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      cases b with
                      | const c =>
                          simp [evalSym] at hbv; subst hbv; by_cases hc0 : c == 0
                          · have hc0' : c = 0 := beq_iff_eq.mp hc0; subst hc0'
                            simp only [normIte, beq_self_eq_true, ite_true] at hb |-; exact hIteNeg _ va t f ha
                              (by simp only [evalPureBin, tvEq64]; by_cases hv : va = 0
                                  · subst hv; rfl
                                  · have h1 : (va == (0 : Int64)) = false := beq_false_of_ne hv
                                    have h2 : (va != 0) = true := bne_iff_ne.mpr hv
                                    simp [h1, h2]) hb htaken
                          · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc0
                            simp only [normIte, hcf, Bool.false_eq_true, ite_false] at hb ⊢
                            exact hItePos _ _ t f (by unfold evalSym; rw [ha]; rfl) rfl hb htaken
                      | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                          exact hItePos _ _ t f (by unfold evalSym; rw [ha, hbv]) rfl hb htaken
              | ltS =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .leS b (.const c) vb c hbv rfl)
                        (by simp only [evalPureBin, tvLeS64, tvLtS64]; by_cases h : vb.toInt ≤ c.toInt
                            · have h2 : ¬(c.toInt < vb.toInt) := by omega
                              simp [h, h2]
                            · have h2 : c.toInt < vb.toInt := by omega
                              simp [h, h2]) hb htaken
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      exact hItePos _ _ t f (by unfold evalSym; rw [ha, hbv]) rfl hb htaken
              | leS =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .ltS b (.const c) vb c hbv rfl)
                        (by simp only [evalPureBin, tvLtS64, tvLeS64]; by_cases h : vb.toInt < c.toInt
                            · have h2 : ¬(c.toInt ≤ vb.toInt) := by omega
                              simp [h, h2]
                            · have h2 : c.toInt ≤ vb.toInt := by omega
                              simp [h, h2]) hb htaken
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      exact hItePos _ _ t f (by unfold evalSym; rw [ha, hbv]) rfl hb htaken
              | ltU =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .leU b (.const c) vb c hbv rfl)
                        (by simp only [evalPureBin, tvLeU64, tvLtU64]; by_cases h : vb.toUInt64 ≤ c.toUInt64
                            · have h2 : ¬(c.toUInt64 < vb.toUInt64) := Nat.not_lt.mpr h
                              simp [h, h2]
                            · have h2 : c.toUInt64 < vb.toUInt64 := Nat.lt_of_not_le h
                              simp [h, h2]) hb htaken
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      exact hItePos _ _ t f (by unfold evalSym; rw [ha, hbv]) rfl hb htaken
              | leU =>
                  cases a with
                  | const c =>
                      simp [evalSym] at ha; subst ha
                      exact hIteNeg _ _ t f (evalSym_normBin slots effEnv .ltU b (.const c) vb c hbv rfl)
                        (by simp only [evalPureBin, tvLtU64, tvLeU64]; by_cases h : vb.toUInt64 < c.toUInt64
                            · have h2 : ¬(c.toUInt64 ≤ vb.toUInt64) := Nat.not_le.mpr h
                              simp [h, h2]
                            · have h2 : c.toUInt64 ≤ vb.toUInt64 := Nat.le_of_not_lt h
                              simp [h, h2]) hb htaken
                  | slot _ | eff _ | un _ _ | bin _ _ _ | select _ _ _ =>
                      exact hItePos _ _ t f (by unfold evalSym; rw [ha, hbv]) rfl hb htaken
              | add | sub | mul | mulh | bitAnd | bitOr | bitXor | shl | shrU | shrS | sfSet | sfClr =>
                  exact hItePos _ _ t f (by simp [evalSym, ha, hbv]) rfl hb htaken

/-- Substitute `calleeTree` directly inside `symExecAirTree` on inlined `.call` (0 sorry!). -/
private theorem bindSymTree_sound
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots effEnv : Nat → Option Int64) (effIdx : Nat) (st : AirState)
    (ct : SymTree) (cont : SymExpr → Option SymTree) (resTree : SymTree)
    (hdef : PureTreeDef slots effEnv effIdx ct)
    (hbind : bindSymTree cont ct = some resTree) :
    (∀ o f1,
      evalSymTree onCall onCut slots effIdx effEnv ct st f1 = .done o →
      match o with
      | .trap k tr => tr = st.trace ∧ ∀ f2, evalSymTree onCall onCut slots effIdx effEnv resTree st f2 = .done (.trap k tr)
      | .ret [rv] tr => tr = st.trace ∧ ∃ e t', evalSym slots effEnv e = some rv ∧ FreshEffs effIdx e ∧ cont e = some t' ∧
          (∀ f2, evalSymTree onCall onCut slots effIdx effEnv resTree st f2 =
                 evalSymTree onCall onCut slots effIdx effEnv t' st f2)
      | _ => False) ∧
    (∀ o f2,
      evalSymTree onCall onCut slots effIdx effEnv resTree st f2 = .done o →
      (∃ k, o = .trap k st.trace ∧ ∀ f1, evalSymTree onCall onCut slots effIdx effEnv ct st f1 = .done (.trap k st.trace)) ∨
      (∃ rv e t', evalSym slots effEnv e = some rv ∧ FreshEffs effIdx e ∧ cont e = some t' ∧
        (∀ f1, evalSymTree onCall onCut slots effIdx effEnv ct st f1 = .done (.ret [rv] st.trace)) ∧
        evalSymTree onCall onCut slots effIdx effEnv t' st f2 = .done o)) ∧
    ((∀ e t', (∃ v, evalSym slots effEnv e = some v) → FreshEffs effIdx e → cont e = some t' →
       ∀ cont0, (bindSymTree cont0 t').isSome = true → PureTreeDef slots effEnv effIdx t') →
     ∀ cont0, (bindSymTree cont0 resTree).isSome = true → PureTreeDef slots effEnv effIdx resTree) := by
  induction ct generalizing resTree with
  | ret vs =>
      cases vs with | nil => simp [bindSymTree] at hbind | cons rv rt =>
          cases rt with | cons _ _ => simp [bindSymTree] at hbind | nil =>
              simp only [bindSymTree] at hbind; cases hdef; rename_i hpat329 hfr0; cases hpat329; rename_i v0 hv0
              refine ⟨?_, ?_, ?_⟩
              . intro o f1 h1; simp only [evalSymTree, List.mapM_cons, List.mapM_nil, hv0, Option.pure_def,
                           Option.bind_eq_bind, Option.bind_some, EvalRes.done.injEq] at h1
                subst h1; exact ⟨rfl, rv, resTree, hv0, hfr0, hbind, fun _ => rfl⟩
              · intro o f2 h2
                exact Or.inr ⟨v0, rv, resTree, hv0, hfr0, hbind, fun _ => by simp [evalSymTree, hv0], h2⟩
              · intro hcd cont0 hbi0; exact hcd rv resTree ⟨v0, hv0⟩ hfr0 hbind cont0 hbi0
  | trap k =>
      simp only [bindSymTree, Option.some.injEq] at hbind; subst hbind
      refine ⟨?_, ?_, fun _ _ _ => trivial⟩
      . intro o f1 h1; simp only [evalSymTree, EvalRes.done.injEq] at h1; subst h1; exact (.intro rfl (fun _ => rfl))
      · intro o f2 h2; simp only [evalSymTree, EvalRes.done.injEq] at h2; subst h2
        exact Or.inl ⟨k, rfl, fun _ => rfl⟩
  | branch c t f iht ihf =>
      simp only [bindSymTree] at hbind; cases hdef; rename_i cv0 hpat330; cases hpat330; rename_i hcv0 hdBr
      cases hbt : bindSymTree cont t with | none => simp [hbt] at hbind | some t' =>
          cases hbf : bindSymTree cont f with | none => simp [hbt, hbf] at hbind | some f' =>
              simp only [hbt, hbf, Option.some.injEq] at hbind; subst hbind; refine (.intro ?_ (.intro ?_ ?_))
              . intro o f1 h1; simp only [evalSymTree, hcv0] at h1; cases hnz : (cv0 != 0)
                . simp only [hnz, Bool.false_eq_true, ite_false] at h1 hdBr; have := (ihf f' hdBr hbf).1 o f1 h1
                  cases o with
                  | ub => exact this | trap k tr =>
                      refine ⟨this.1, fun f2 => ?_⟩
                      rw [evalSymTree_normIte onCall onCut slots effIdx effEnv c cv0 hcv0]
                      simp only [evalSymTree, hcv0, hnz, Bool.false_eq_true, ite_false]; exact this.2 f2
                  | ret rvs tr =>
                      cases rvs with | nil => exact this | cons rv rt =>
                          cases rt with | cons _ _ => exact this | nil =>
                              obtain ⟨htr, e, t0, he, hfe, hco, heq⟩ := this
                              refine ⟨htr, e, t0, he, hfe, hco, fun f2 => ?_⟩
                              rw [evalSymTree_normIte onCall onCut slots effIdx effEnv c cv0 hcv0]
                              simp only [evalSymTree, hcv0, hnz, Bool.false_eq_true, ite_false]; exact heq f2
                . simp only [hnz, ite_true] at h1 hdBr; have := (iht t' hdBr hbt).1 o f1 h1; cases o with
                  | ub => exact this | trap k tr =>
                      refine ⟨this.1, fun f2 => ?_⟩
                      rw [evalSymTree_normIte onCall onCut slots effIdx effEnv c cv0 hcv0]
                      simp only [evalSymTree, hcv0, hnz, ite_true]; exact this.2 f2
                  | ret rvs tr =>
                      cases rvs with | nil => exact this | cons rv rt =>
                          cases rt with | cons _ _ => exact this | nil =>
                              obtain ⟨htr, e, t0, he, hfe, hco, heq⟩ := this
                              refine ⟨htr, e, t0, he, hfe, hco, fun f2 => ?_⟩
                              rw [evalSymTree_normIte onCall onCut slots effIdx effEnv c cv0 hcv0]
                              simp only [evalSymTree, hcv0, hnz, ite_true]; exact heq f2
              . intro o f2 h2; rw [evalSymTree_normIte onCall onCut slots effIdx effEnv c cv0 hcv0] at h2
                simp only [evalSymTree, hcv0] at h2; cases hnz : (cv0 != 0)
                · simp only [hnz, Bool.false_eq_true, ite_false] at h2 hdBr
                  rcases (ihf f' hdBr hbf).2.1 o f2 h2 with ⟨k, ho, hct⟩ | ⟨rv, e, t0, he, hfe, hco, hct, hte⟩
                  · exact Or.inl ⟨k, ho, fun f1 => by simp only [evalSymTree, hcv0, hnz, Bool.false_eq_true, ite_false]; exact hct f1⟩
                  · exact Or.inr ⟨rv, e, t0, he, hfe, hco, fun f1 => by simp only [evalSymTree, hcv0, hnz, Bool.false_eq_true, ite_false]; exact hct f1, hte⟩
                · simp only [hnz, ite_true] at h2 hdBr
                  rcases (iht t' hdBr hbt).2.1 o f2 h2 with ⟨k, ho, hct⟩ | ⟨rv, e, t0, he, hfe, hco, hct, hte⟩
                  · exact Or.inl ⟨k, ho, fun f1 => by simp only [evalSymTree, hcv0, hnz, ite_true]; exact hct f1⟩
                  · exact Or.inr ⟨rv, e, t0, he, hfe, hco, fun f1 => by simp only [evalSymTree, hcv0, hnz, ite_true]; exact hct f1, hte⟩
              . intro hcd cont0 hbi0; cases hnz : (cv0 != 0)
                . simp only [hnz, Bool.false_eq_true, ite_false] at hdBr; have hF := (ihf f' hdBr hbf).2.2 hcd
                  exact pureTreeDef_of_normIte_taken hcv0 (by simp only [hnz, Bool.false_eq_true, ite_false]; exact hF) cont0 hbi0
                . simp only [hnz, ite_true] at hdBr; have hT := (iht t' hdBr hbt).2.2 hcd
                  exact pureTreeDef_of_normIte_taken hcv0 (by simp only [hnz, ite_true]; exact hT) cont0 hbi0
  | tailcall _ _ | jmp _ _ | eff _ _ | letJoin _ _ => simp [bindSymTree] at hbind

def zipNormSelect (c : SymExpr) : List SymExpr → List SymExpr → List SymExpr
  | t :: ts, f :: fs => normSelect c t f :: zipNormSelect c ts fs
  | _, _ => []

private theorem zipNormSelect_eval (slots effEnv : Nat → Option Int64) (c : SymExpr) (vc : Int64)
    (hc : evalSym slots effEnv c = some vc) :
    ∀ (ts fs : List SymExpr) (vts vfs : List Int64),
      ts.mapM (evalSym slots effEnv) = some vts →
      fs.mapM (evalSym slots effEnv) = some vfs →
      ts.length = fs.length →
      (zipNormSelect c ts fs).mapM (evalSym slots effEnv) = some (if vc != 0 then vts else vfs) := by
  intro ts
  induction ts with
  | nil =>
      intro fs vts vfs hts hfs hlen; cases fs with
      | nil =>
          simp only [List.mapM_nil, pure, Option.some.injEq] at hts hfs
          subst hts; subst hfs; by_cases h : (vc != 0) = true <;> simp [zipNormSelect, h]
      | cons _ _ => simp at hlen
  | cons t ts ih =>
      intro fs vts vfs hts hfs hlen; cases fs with | nil => simp at hlen | cons f fs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen; simp only [List.mapM_cons, bind] at hts hfs
          cases ht : evalSym slots effEnv t with | none => simp [ht] at hts | some vt =>
              cases hf : evalSym slots effEnv f with | none => simp [hf] at hfs | some vf =>
                  simp only [ht, Option.bind_some] at hts; simp only [hf, Option.bind_some] at hfs
                  cases hts' : ts.mapM (evalSym slots effEnv) with | none => simp [hts'] at hts | some vts' =>
                      cases hfs' : fs.mapM (evalSym slots effEnv) with | none => simp [hfs'] at hfs | some vfs' =>
                          simp only [hts', Option.bind_some, pure, Option.some.injEq] at hts
                          simp only [hfs', Option.bind_some, pure, Option.some.injEq] at hfs; subst hts; subst hfs
                          have h1 := evalSym_normSelect slots effEnv c t f vc vt vf hc ht hf
                          have h2 := ih fs vts' vfs' hts' hfs' hlen
                          simp only [zipNormSelect, List.mapM_cons, bind, h1, Option.bind_some, h2]
                          by_cases h : (vc != 0) = true <;> simp [h]

private theorem zipNormSelect_len (c : SymExpr) :
    ∀ (ts fs : List SymExpr), ts.length = fs.length → (zipNormSelect c ts fs).length = ts.length := by
  intro ts
  induction ts with | nil => intro fs _; cases fs <;> rfl | cons t ts ih =>
      intro fs hlen; cases fs with | nil => simp at hlen | cons f fs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen; simp [zipNormSelect, ih fs hlen]

private theorem zipNormSelect_fresh (nextEff : Nat) (c : SymExpr) (hc : FreshEffs nextEff c) :
    ∀ (ts fs : List SymExpr),
      (∀ e, e ∈ ts → FreshEffs nextEff e) → (∀ e, e ∈ fs → FreshEffs nextEff e) →
      ∀ e, e ∈ zipNormSelect c ts fs → FreshEffs nextEff e := by
  intro ts
  induction ts with | nil => intro fs _ _ _ he; cases fs <;> simp [zipNormSelect] at he | cons t ts ih =>
      intro fs hts hfs e he; cases fs with | nil => simp [zipNormSelect] at he | cons f fs =>
          simp only [zipNormSelect, List.mem_cons] at he; cases he with
          | inl h => subst h; exact normSelect_fresh nextEff c t f hc (hts t (by simp)) (hfs f (by simp))
          | inr h => exact ih fs (fun x hx => hts x (by simp [hx])) (fun x hx => hfs x (by simp [hx])) e h

/-- Pure straight-line AIR block evaluator for O(k) diamond merging (eliminates 2^k sequential-if blowup!). -/
def symExecAirPureInsts (m : NatMap SymExpr) (facts : List SymExpr) : List AirInst → Option (NatMap SymExpr)
  | [] => some m
  | ins :: rest =>
      match ins.op with
      | .const64 c => symExecAirPureInsts (m.insert ins.dst (.const c)) facts rest
      | .constSym sym => symExecAirPureInsts (m.insert ins.dst (.const (tvSymAddr sym))) facts rest
      | .copy s =>
          match m.find? s with
          | some es => symExecAirPureInsts (m.insert ins.dst es) facts rest
          | none => none
      | .bin op a b =>
          match m.find? a, m.find? b with
          | some ea, some eb => symExecAirPureInsts (m.insert ins.dst (normBinFacts facts op ea eb)) facts rest
          | _, _ => none
      | .un op a =>
          match m.find? a with
          | some ea => symExecAirPureInsts (m.insert ins.dst (normUn op ea)) facts rest
          | none => none
      | .select c t f =>
          match m.find? c, m.find? t, m.find? f with
          | some ec, some et, some ef => symExecAirPureInsts (m.insert ins.dst (normSelect ec et ef)) facts rest
          | _, _, _ => none
      | .isTag v tag =>
          if tag ≥ 8 then none
          else match m.find? v with
          | some ev =>
              let r := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
              symExecAirPureInsts (m.insert ins.dst r) facts rest
          | none => none
      | .nop => symExecAirPureInsts m facts rest
      | _ => none

set_option maxHeartbeats 800000 in
private theorem symExecAirPureInsts_sound (mod : AirMod) (fn : AirFn)
    (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hfa : Low3FactsHold slots effEnv facts) (nextEff : Nat)
    (_hff : ∀ e, e ∈ facts → FreshEffs nextEff e) (mBase : NatMap SymExpr) :
    ∀ (insts : List AirInst) (m m' : NatMap SymExpr) (env : AirEnv),
      SymAgrees slots effEnv m env → MapFresh nextEff m →
      (∀ v e, mBase.find? v = some e → ∃ w, evalSym slots effEnv e = some w ∧ env v = some w) →
      insts.all (fun i => (mBase.find? i.dst).isNone) = true →
      symExecAirPureInsts m facts insts = some m' →
      ∃ env', SymAgrees slots effEnv m' env' ∧ MapFresh nextEff m' ∧
        (∀ v e, mBase.find? v = some e → ∃ w, evalSym slots effEnv e = some w ∧ env' v = some w) ∧
        ∀ term st fuel, evalAirInsts mod fn insts term env st fuel = evalAirInsts mod fn [] term env' st fuel := by
  intro insts
  induction insts with
  | nil =>
      intro m m' env hag hfr hbase _ h
      cases h
      exact ⟨env, hag, hfr, hbase, fun _ _ _ => rfl⟩
  | cons ins rest ih =>
      intro m m' env hag hfr hbase hdisj h
      rcases ins with ⟨dst, op⟩
      have hdisj' : (mBase.find? dst).isNone = true ∧ rest.all (fun i => (mBase.find? i.dst).isNone) = true := by
        simpa [List.all_cons, Bool.and_eq_true] using hdisj
      have hKeep : ∀ val v e, mBase.find? v = some e →
          ∃ w, evalSym slots effEnv e = some w ∧ envSet env dst val v = some w := by
        intro val v e hbv
        have hne : (v == dst) = false := by
          by_cases heq : v = dst
          · subst heq; have h1 := hdisj'.1; rw [hbv] at h1; cases h1
          · exact beq_false_of_ne heq
        obtain ⟨w, hw1, hw2⟩ := hbase v e hbv
        exact ⟨w, hw1, by simp only [envSet, hne, Bool.false_eq_true, ite_false]; exact hw2⟩
      cases op with
      | const64 c =>
          have hag' := symAgrees_insert slots effEnv m env hag dst (.const c) c rfl
          have hfr' := mapFresh_insert nextEff m hfr dst (.const c) trivial
          obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep c) hdisj'.2 h
          exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; exact h4 term st fuel⟩
      | constSym sym =>
          have hag' := symAgrees_insert slots effEnv m env hag dst (.const (tvSymAddr sym)) (tvSymAddr sym) rfl
          have hfr' := mapFresh_insert nextEff m hfr dst (.const (tvSymAddr sym)) trivial
          obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep (tvSymAddr sym)) hdisj'.2 h
          exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; exact h4 term st fuel⟩
      | copy s =>
          dsimp only [symExecAirPureInsts] at h
          cases hs : m.find? s with
          | none => rw [hs] at h; cases h
          | some es =>
              rw [hs] at h; dsimp only at h
              obtain ⟨vs, hse, hsv⟩ := hag s es hs
              have hag' := symAgrees_insert slots effEnv m env hag dst es vs hse
              have hfr' := mapFresh_insert nextEff m hfr dst es (hfr s es hs)
              obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep vs) hdisj'.2 h
              exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; dsimp only; rw [hsv]; exact h4 term st fuel⟩
      | bin bop a b =>
          dsimp only [symExecAirPureInsts] at h
          cases ha : m.find? a with
          | none => rw [ha] at h; cases h
          | some ea =>
              cases hb : m.find? b with
              | none => rw [ha, hb] at h; cases h
              | some eb =>
                  rw [ha, hb] at h; dsimp only at h
                  obtain ⟨va, hae, hav⟩ := hag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
                  have hev := evalSym_normBinFacts slots effEnv facts hfa bop ea eb va vb hae hbe
                  have hag' := symAgrees_insert slots effEnv m env hag dst (normBinFacts facts bop ea eb) (evalPureBin bop va vb) hev
                  have hfr' := mapFresh_insert nextEff m hfr dst _ (normBinFacts_fresh nextEff facts bop ea eb (hfr a ea ha) (hfr b eb hb))
                  obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep (evalPureBin bop va vb)) hdisj'.2 h
                  exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; dsimp only; rw [hav, hbv]; exact h4 term st fuel⟩
      | un uop a =>
          dsimp only [symExecAirPureInsts] at h
          cases ha : m.find? a with
          | none => rw [ha] at h; cases h
          | some ea =>
              rw [ha] at h; dsimp only at h
              obtain ⟨va, hae, hav⟩ := hag a ea ha
              have hev := evalSym_normUn slots effEnv uop ea va hae
              have hag' := symAgrees_insert slots effEnv m env hag dst (normUn uop ea) (evalPureUn uop va) hev
              have hfr' := mapFresh_insert nextEff m hfr dst _ (normUn_fresh nextEff uop ea (hfr a ea ha))
              obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep (evalPureUn uop va)) hdisj'.2 h
              exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; dsimp only; rw [hav]; exact h4 term st fuel⟩
      | select c t f =>
          dsimp only [symExecAirPureInsts] at h
          cases hc : m.find? c with
          | none => rw [hc] at h; cases h
          | some ec =>
              cases ht : m.find? t with
              | none => rw [hc, ht] at h; cases h
              | some et =>
                  cases hf : m.find? f with
                  | none => rw [hc, ht, hf] at h; cases h
                  | some ef =>
                      rw [hc, ht, hf] at h; dsimp only at h
                      obtain ⟨vc, hce, hcv⟩ := hag c ec hc
                      obtain ⟨vt, hte, htv⟩ := hag t et ht
                      obtain ⟨vf, hfe, hfv⟩ := hag f ef hf
                      have hev := evalSym_normSelect slots effEnv ec et ef vc vt vf hce hte hfe
                      have hag' := symAgrees_insert slots effEnv m env hag dst (normSelect ec et ef) (if vc != 0 then vt else vf) hev
                      have hfr' := mapFresh_insert nextEff m hfr dst _ (normSelect_fresh nextEff ec et ef (hfr c ec hc) (hfr t et ht) (hfr f ef hf))
                      obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep (if vc != 0 then vt else vf)) hdisj'.2 h
                      exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; dsimp only; rw [hcv, htv, hfv]; exact h4 term st fuel⟩
      | isTag v tag =>
          dsimp only [symExecAirPureInsts] at h
          by_cases hge8 : tag ≥ 8
          · simp [hge8] at h
          · simp only [hge8, ite_false] at h
            cases hv : m.find? v with
            | none => rw [hv] at h; cases h
            | some ev =>
                rw [hv] at h; dsimp only at h
                obtain ⟨vv, hve, hvv⟩ := hag v ev hv
                let rSym := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
                let rVal : Int64 := if (vv.toUInt64 &&& 7).toNat == tag then 1 else 0
                have hEq7 : tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) = rVal := by
                  have hlt8 : tag < 8 := by omega
                  have h2 : (Int64.ofNat tag).toUInt64.toNat = tag := by
                    change tag % 18446744073709551616 = tag; omega
                  have h7 : (tvAnd64 vv 7 == Int64.ofNat tag) = ((vv.toUInt64 &&& 7).toNat == tag) := by
                    simp only [tvAnd64, BEq.beq]
                    have h1 : (vv &&& 7).toUInt64 = (vv.toUInt64 &&& 7) := rfl
                    by_cases heq : (vv &&& 7) = Int64.ofNat tag
                    · have : (vv.toUInt64 &&& 7).toNat = tag := by rw [← h1, heq]; exact h2
                      simp [heq, this]
                    · have : (vv.toUInt64 &&& 7).toNat ≠ tag := by
                        intro he2; apply heq; apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
                        change (vv.toUInt64 &&& 7).toNat = (Int64.ofNat tag).toUInt64.toNat; rw [he2, h2]
                      simp [heq]; exact this
                  simp only [tvEq64, rVal, h7]
                have hev : evalSym slots effEnv rSym = some rVal := by
                  rw [← hEq7]
                  exact evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const (Int64.ofNat tag)) (tvAnd64 vv 7) (Int64.ofNat tag)
                    (evalSym_normBinFacts slots effEnv facts hfa .bitAnd ev (.const 7) vv 7 hve rfl) rfl
                have hfrR : FreshEffs nextEff rSym :=
                  normBinFacts_fresh nextEff facts .eq _ (.const (Int64.ofNat tag))
                    (normBinFacts_fresh nextEff facts .bitAnd ev (.const 7) (hfr v ev hv) trivial) trivial
                have hag' := symAgrees_insert slots effEnv m env hag dst rSym rVal hev
                have hfr' := mapFresh_insert nextEff m hfr dst rSym hfrR
                obtain ⟨env', h1, h2, h3, h4⟩ := ih _ m' _ hag' hfr' (hKeep rVal) hdisj'.2 h
                exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; dsimp only; rw [hvv]; exact h4 term st fuel⟩
      | nop =>
          obtain ⟨env', h1, h2, h3, h4⟩ := ih m m' env hag hfr hbase hdisj'.2 h
          exact ⟨env', h1, h2, h3, fun term st fuel => by rw [evalAirInsts]; exact h4 term st fuel⟩
      | divS _ _ | remS _ _ | checkBounds _ _ | checkTag _ _ | checkSubtag _ _ | isSubtag _ _ | load _ _ _ | loadx _ _ _ _ _
      | store _ _ _ _ | call _ _ | callRt _ _ | strByte _ _ _ | callIndirect _ _ | rawPtrEq _ _
      | printI64 _ | allocFresh _ | reuseInPlace _ _ =>
          cases h

/-- Read-only straight-line AIR arm evaluator (pure ops + `.load`/`.loadx`) for O(k) `.letJoin` diamond merging! -/
def symExecAirRoArm (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat)
    (retVar : VarId) : List AirInst → Option SymTree
  | [] => (m.find? retVar).map (fun e => .ret [e])
  | ins :: rest =>
      match ins.op with
      | .const64 c => symExecAirRoArm (m.insert ins.dst (.const c)) facts nextEff retVar rest
      | .constSym sym => symExecAirRoArm (m.insert ins.dst (.const (tvSymAddr sym))) facts nextEff retVar rest
      | .copy s =>
          match m.find? s with
          | some es => symExecAirRoArm (m.insert ins.dst es) facts nextEff retVar rest
          | none => none
      | .bin op a b =>
          match m.find? a, m.find? b with
          | some ea, some eb => symExecAirRoArm (m.insert ins.dst (normBinFacts facts op ea eb)) facts nextEff retVar rest
          | _, _ => none
      | .un op a =>
          match m.find? a with
          | some ea => symExecAirRoArm (m.insert ins.dst (normUn op ea)) facts nextEff retVar rest
          | none => none
      | .select c t f =>
          match m.find? c, m.find? t, m.find? f with
          | some ec, some et, some ef => symExecAirRoArm (m.insert ins.dst (normSelect ec et ef)) facts nextEff retVar rest
          | _, _, _ => none
      | .load base off w =>
          match m.find? base with
          | some eb =>
              let addr := normBinFacts facts .add eb (.const off)
              (symExecAirRoArm (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) retVar rest).map (.eff (.load addr w))
          | none => none
      | .loadx base idx scale off w =>
          match m.find? base, m.find? idx with
          | some eb, some ei =>
              let addr := normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))
              (symExecAirRoArm (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) retVar rest).map (.eff (.load addr w))
          | _, _ => none
      | .strByte s idx slen =>
          match m.find? s, m.find? idx with
          | some es, some eidx =>
              let ei := normBinFacts facts .shrS eidx (.const 3)
              match normBinFacts facts .ltU ei (.const slen) with
              | .const c =>
                  if c == 1 then
                    let addr := normBinFacts facts .add (normBinFacts facts .add es (.const 14)) ei
                    let rv := normBinFacts facts .shl (normUn .zext8 (.eff nextEff)) (.const 3)
                    (symExecAirRoArm (m.insert ins.dst rv) facts (nextEff + 1) retVar rest).map (.eff (.load addr 1))
                  else none
              | _ => none
          | _, _ => none
      | .nop => symExecAirRoArm m facts nextEff retVar rest
      | _ => none

set_option maxHeartbeats 800000 in
private theorem symExecAirRoArm_sound (mod : AirMod) (fn : AirFn)
    (slots : Nat → Option Int64) (facts : List SymExpr) (retVar : VarId) (mBase : NatMap SymExpr) :
    ∀ (insts : List AirInst) (m : NatMap SymExpr) (nextEff : Nat) (effEnv : Nat → Option Int64)
      (env : AirEnv) (arm : SymTree),
      SymAgrees slots effEnv m env → MapFresh nextEff m → MapFresh nextEff mBase →
      Low3FactsHold slots effEnv facts → (∀ e, e ∈ facts → FreshEffs nextEff e) →
      (∀ v e, mBase.find? v = some e → ∃ w, evalSym slots effEnv e = some w ∧ env v = some w) →
      insts.all (fun i => (mBase.find? i.dst).isNone) = true →
      symExecAirRoArm m facts nextEff retVar insts = some arm →
      ∀ st, ∃ (rv : Int64) (env' : AirEnv),
        (∀ onCall onCut fuel, evalSymTree onCall onCut slots nextEff effEnv arm st fuel = .done (.ret [rv] st.trace)) ∧
        env' retVar = some rv ∧
        (∀ v e, mBase.find? v = some e → ∃ w, evalSym slots effEnv e = some w ∧ env' v = some w) ∧
        (∀ term fuel, evalAirInsts mod fn insts term env st fuel = evalAirInsts mod fn [] term env' st fuel) := by
  intro insts
  induction insts with
  | nil =>
      intro m nextEff effEnv env arm hag _ _ _ _ hbase _ h st; dsimp only [symExecAirRoArm] at h
      cases hf : m.find? retVar with | none => rw [hf] at h; cases h | some er =>
          simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨rv, hre, hrv⟩ := hag retVar er hf
          exact ⟨rv, env, fun _ _ _ => by unfold evalSymTree; simp only [List.mapM_cons, List.mapM_nil, hre]; rfl, hrv, hbase, fun _ _ => rfl⟩
  | cons ins rest ih =>
      intro m nextEff effEnv env arm hag hfr hfrB hfa hff hbase hdisj h st; cases ins with | mk dst op =>
      simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at hdisj
      have hKeep : ∀ (val : Int64) v e, mBase.find? v = some e →
          ∃ w, evalSym slots effEnv e = some w ∧ envSet env dst val v = some w := by
        intro val v e hbv
        obtain ⟨w, hw1, hw2⟩ := hbase v e hbv
        have hne : (v == dst) = false := by
          cases heq : (v == dst) with
          | false => rfl | true => have hvd : v = dst := beq_iff_eq.mp heq; subst hvd; rw [hdisj.1] at hbv; cases hbv
        exact ⟨w, hw1, by simp [envSet, hne, hw2]⟩
      cases op with
      | const64 c =>
          dsimp only [symExecAirRoArm] at h; have hag' := symAgrees_insert slots effEnv m env hag dst (.const c) c rfl
          have hfr' := mapFresh_insert nextEff m hfr dst (.const c) trivial
          obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ nextEff effEnv _ arm hag' hfr' hfrB hfa hff (hKeep c) hdisj.2 h st
          exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; exact h4 term fuel⟩
      | constSym sym =>
          dsimp only [symExecAirRoArm] at h
          have hag' := symAgrees_insert slots effEnv m env hag dst (.const (tvSymAddr sym)) (tvSymAddr sym) rfl
          have hfr' := mapFresh_insert nextEff m hfr dst (.const (tvSymAddr sym)) trivial
          obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ nextEff effEnv _ arm hag' hfr' hfrB hfa hff (hKeep (tvSymAddr sym)) hdisj.2 h st
          exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; exact h4 term fuel⟩
      | copy s =>
          dsimp only [symExecAirRoArm] at h; cases hs : m.find? s with | none => rw [hs] at h; cases h | some es =>
              rw [hs] at h; dsimp only at h; cases (hag s es hs); rename_i vs hpat369; cases hpat369; rename_i hse hsv
              have hag' := symAgrees_insert slots effEnv m env hag dst es vs hse
              have hfr' := mapFresh_insert nextEff m hfr dst es (hfr s es hs)
              obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ nextEff effEnv _ arm hag' hfr' hfrB hfa hff (hKeep vs) hdisj.2 h st
              exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; dsimp only; rw [hsv]; exact h4 term fuel⟩
      | bin bop a b =>
          dsimp only [symExecAirRoArm] at h; cases ha : m.find? a with | none => rw [ha] at h; cases h | some ea =>
              cases hb : m.find? b with | none => rw [ha, hb] at h; cases h | some eb =>
                  rw [ha, hb] at h; dsimp only at h
                  obtain ⟨va, hae, hav⟩ := hag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
                  have hev := evalSym_normBinFacts slots effEnv facts hfa bop ea eb va vb hae hbe
                  have hag' := symAgrees_insert slots effEnv m env hag dst (normBinFacts facts bop ea eb) (evalPureBin bop va vb) hev
                  have hfr' := mapFresh_insert nextEff m hfr dst _ (normBinFacts_fresh nextEff facts bop ea eb (hfr a ea ha) (hfr b eb hb))
                  obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ nextEff effEnv _ arm hag' hfr' hfrB hfa hff (hKeep (evalPureBin bop va vb)) hdisj.2 h st
                  exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; dsimp only; rw [hav, hbv]; exact h4 term fuel⟩
      | un uop a =>
          dsimp only [symExecAirRoArm] at h; cases ha : m.find? a with | none => rw [ha] at h; cases h | some ea =>
              rw [ha] at h; dsimp only at h; cases (hag a ea ha); rename_i va hpat390; cases hpat390; rename_i hae hav
              have hev := evalSym_normUn slots effEnv uop ea va hae
              have hag' := symAgrees_insert slots effEnv m env hag dst (normUn uop ea) (evalPureUn uop va) hev
              have hfr' := mapFresh_insert nextEff m hfr dst _ (normUn_fresh nextEff uop ea (hfr a ea ha))
              obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ nextEff effEnv _ arm hag' hfr' hfrB hfa hff (hKeep (evalPureUn uop va)) hdisj.2 h st
              exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; dsimp only; rw [hav]; exact h4 term fuel⟩
      | select c t f =>
          dsimp only [symExecAirRoArm] at h; cases hc : m.find? c with | none => rw [hc] at h; cases h | some ec =>
              cases ht : m.find? t with | none => rw [hc, ht] at h; cases h | some et =>
                  cases hf : m.find? f with | none => rw [hc, ht, hf] at h; cases h | some ef =>
                      rw [hc, ht, hf] at h; dsimp only at h
                      obtain ⟨vc, hce, hcv⟩ := hag c ec hc
                      obtain ⟨vt, hte, htv⟩ := hag t et ht
                      obtain ⟨vf, hfe, hfv⟩ := hag f ef hf
                      have hev := evalSym_normSelect slots effEnv ec et ef vc vt vf hce hte hfe
                      have hag' := symAgrees_insert slots effEnv m env hag dst (normSelect ec et ef) (if vc != 0 then vt else vf) hev
                      have hfr' := mapFresh_insert nextEff m hfr dst _ (normSelect_fresh nextEff ec et ef (hfr c ec hc) (hfr t et ht) (hfr f ef hf))
                      obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ nextEff effEnv _ arm hag' hfr' hfrB hfa hff (hKeep (if vc != 0 then vt else vf)) hdisj.2 h st
                      exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; dsimp only; rw [hcv, htv, hfv]; exact h4 term fuel⟩
      | load base off w =>
          dsimp only [symExecAirRoArm] at h; cases hb : m.find? base with | none => rw [hb] at h; cases h | some eb =>
              rw [hb] at h
              cases hrest : symExecAirRoArm (m.insert dst (.eff nextEff)) facts (nextEff + 1) retVar rest with
              | none => simp [hrest] at h | some arm' =>
                  simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h
                  obtain ⟨vb, hbe, hbv⟩ := hag base eb hb
                  have haddr : evalSym slots effEnv (normBinFacts facts .add eb (.const off)) = some (vb + off) :=
                    evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
                  let lv := memReadBytes st.mem (vb + off) w
                  let effEnv' := fun k => if k == nextEff then some lv else effEnv k
                  have hag' : SymAgrees slots effEnv' (m.insert dst (.eff nextEff)) (envSet env dst lv) :=
                    symAgrees_stepEff slots effEnv m env nextEff hag hfr dst lv
                  have hfr' : MapFresh (nextEff + 1) (m.insert dst (.eff nextEff)) :=
                    mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff)
                  have hfrB' : MapFresh (nextEff + 1) mBase := mapFresh_mono (Nat.le_succ nextEff) hfrB
                  have hfa' := low3Facts_stepEff slots effEnv facts nextEff lv hfa hff
                  have hff' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e :=
                    fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)
                  have hbase' : ∀ v e, mBase.find? v = some e → ∃ w0, evalSym slots effEnv' e = some w0 ∧ envSet env dst lv v = some w0 := by
                    intro v e hbv0; cases (hKeep lv v e hbv0); rename_i w0 hpat415; cases hpat415; rename_i hw1 hw2
                    exact ⟨w0, by rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfrB v e hbv0)]; exact hw1, hw2⟩
                  obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ (nextEff + 1) effEnv' _ arm' hag' hfr' hfrB' hfa' hff' hbase' hdisj.2 hrest st
                  refine ⟨rv, env', fun onCall onCut fuel => ?_, h2, ?_, fun term fuel => ?_⟩
                  · simp only [evalSymTree, haddr]; exact h1 onCall onCut fuel
                  . intro v e hbv0; cases (h3 v e hbv0); rename_i w0 hpat420; cases hpat420; rename_i hw1 hw2
                    rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfrB v e hbv0)] at hw1
                    exact ⟨w0, hw1, hw2⟩
                  · rw [evalAirInsts]; dsimp only; rw [hbv]; exact h4 term fuel
      | loadx base idx scale off w =>
          dsimp only [symExecAirRoArm] at h; cases hb : m.find? base with | none => rw [hb] at h; cases h | some eb =>
              cases hi : m.find? idx with | none => rw [hb, hi] at h; cases h | some ei =>
                  rw [hb, hi] at h
                  cases hrest : symExecAirRoArm (m.insert dst (.eff nextEff)) facts (nextEff + 1) retVar rest with
                  | none => simp [hrest] at h | some arm' =>
                      simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h
                      obtain ⟨vb, hbe, hbv⟩ := hag base eb hb
                      obtain ⟨vi, hie, hiv⟩ := hag idx ei hi
                      have h1a := evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
                      have h1b := evalSym_normBinFacts slots effEnv facts hfa .mul ei (.const scale) vi scale hie rfl
                      have haddr := evalSym_normBinFacts slots effEnv facts hfa .add _ _ (vb + off) (vi * scale) h1a h1b
                      let lv := memReadBytes st.mem ((vb + off) + vi * scale) w
                      let effEnv' := fun k => if k == nextEff then some lv else effEnv k
                      have hag' : SymAgrees slots effEnv' (m.insert dst (.eff nextEff)) (envSet env dst lv) :=
                        symAgrees_stepEff slots effEnv m env nextEff hag hfr dst lv
                      have hfr' : MapFresh (nextEff + 1) (m.insert dst (.eff nextEff)) :=
                        mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff)
                      have hfrB' : MapFresh (nextEff + 1) mBase := mapFresh_mono (Nat.le_succ nextEff) hfrB
                      have hfa' := low3Facts_stepEff slots effEnv facts nextEff lv hfa hff
                      have hff' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e :=
                        fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)
                      have hbase' : ∀ v e, mBase.find? v = some e → ∃ w0, evalSym slots effEnv' e = some w0 ∧ envSet env dst lv v = some w0 := by
                        intro v e hbv0; cases (hKeep lv v e hbv0); rename_i w0 hpat425; cases hpat425; rename_i hw1 hw2
                        exact ⟨w0, by rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfrB v e hbv0)]; exact hw1, hw2⟩
                      obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ (nextEff + 1) effEnv' _ arm' hag' hfr' hfrB' hfa' hff' hbase' hdisj.2 hrest st
                      refine ⟨rv, env', fun onCall onCut fuel => ?_, h2, ?_, fun term fuel => ?_⟩
                      · simp only [evalSymTree, haddr]; exact h1 onCall onCut fuel
                      . intro v e hbv0; cases (h3 v e hbv0); rename_i w0 hpat430; cases hpat430; rename_i hw1 hw2
                        rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfrB v e hbv0)] at hw1
                        exact ⟨w0, hw1, hw2⟩
                      · rw [evalAirInsts]; dsimp only; rw [hbv, hiv]; exact h4 term fuel
      | strByte s idx slen =>
          dsimp only [symExecAirRoArm] at h; cases hs : m.find? s with | none => rw [hs] at h; cases h | some es =>
              cases hi : m.find? idx with | none => rw [hs, hi] at h; cases h | some eidx =>
                  rw [hs, hi] at h; dsimp only at h
                  cases hltEq : normBinFacts facts .ltU (normBinFacts facts .shrS eidx (.const 3)) (.const slen) with
                  | const c =>
                      rw [hltEq] at h; dsimp only at h; split at h
                      . rename_i hc1; have hc1' : c = 1 := beq_iff_eq.mp hc1; subst hc1'
                        cases hrest : symExecAirRoArm (m.insert dst (normBinFacts facts .shl (normUn .zext8 (.eff nextEff)) (.const 3))) facts (nextEff + 1) retVar rest with
                        | none => simp [hrest] at h | some arm' =>
                            simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h
                            obtain ⟨vs, hse, hsv⟩ := hag s es hs
                            obtain ⟨vidx, hie, hiv⟩ := hag idx eidx hi
                            have hei := evalSym_normBinFacts slots effEnv facts hfa .shrS eidx (.const 3) vidx 3 hie rfl
                            have hltEv := evalSym_normBinFacts slots effEnv facts hfa .ltU _ (.const slen) (tvShrS64 vidx 3) slen hei rfl
                            rw [hltEq] at hltEv; simp only [evalSym, Option.some.injEq] at hltEv
                            have hlt : (tvShrS64 vidx 3).toUInt64 < slen.toUInt64 := by
                              simp only [evalPureBin, tvLtU64] at hltEv; split at hltEv
                              · assumption
                              · exact absurd hltEv (by decide)
                            have h14 := evalSym_normBinFacts slots effEnv facts hfa .add es (.const 14) vs 14 hse rfl
                            have haddr := evalSym_normBinFacts slots effEnv facts hfa .add _ _ (vs + 14) (tvShrS64 vidx 3) h14 hei
                            let lv := memReadBytes st.mem (vs + 14 + tvShrS64 vidx 3) 1
                            let rv0 := tvShl64 (tvZext8 lv) 3
                            let effEnv' := fun k => if k == nextEff then some lv else effEnv k
                            have hfa' := low3Facts_stepEff slots effEnv facts nextEff lv hfa hff
                            have hff' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e :=
                              fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)
                            have hzu := evalSym_normUn slots effEnv' .zext8 (.eff nextEff) lv (by simp [evalSym, effEnv'])
                            have hrvEv := evalSym_normBinFacts slots effEnv' facts hfa' .shl _ (.const 3) (tvZext8 lv) 3 hzu rfl
                            have hagM' : SymAgrees slots effEnv' m env := by
                              intro v e hmv; cases (hag v e hmv); rename_i w0 hpat435; cases hpat435; rename_i hw1 hw2
                              exact ⟨w0, by rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfr v e hmv)]; exact hw1, hw2⟩
                            have hag' : SymAgrees slots effEnv' (m.insert dst (normBinFacts facts .shl (normUn .zext8 (.eff nextEff)) (.const 3))) (envSet env dst rv0) :=
                              symAgrees_insert slots effEnv' m env hagM' dst _ rv0 hrvEv
                            have hrvFr : FreshEffs (nextEff + 1) (normBinFacts facts .shl (normUn .zext8 (.eff nextEff)) (.const 3)) :=
                              normBinFacts_fresh (nextEff + 1) facts .shl _ (.const 3) (normUn_fresh (nextEff + 1) .zext8 _ (Nat.lt_succ_self nextEff)) trivial
                            have hfr' : MapFresh (nextEff + 1) (m.insert dst _) :=
                              mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) dst _ hrvFr
                            have hfrB' : MapFresh (nextEff + 1) mBase := mapFresh_mono (Nat.le_succ nextEff) hfrB
                            have hbase' : ∀ v e, mBase.find? v = some e → ∃ w0, evalSym slots effEnv' e = some w0 ∧ envSet env dst rv0 v = some w0 := by
                              intro v e hbv0
                              obtain ⟨w0, hw1, hw2⟩ := hKeep rv0 v e hbv0
                              exact ⟨w0, by rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfrB v e hbv0)]; exact hw1, hw2⟩
                            obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih _ (nextEff + 1) effEnv' _ arm' hag' hfr' hfrB' hfa' hff' hbase' hdisj.2 hrest st
                            refine ⟨rv, env', fun onCall onCut fuel => ?_, h2, ?_, fun term fuel => ?_⟩
                            · simp only [evalSymTree, haddr]; exact h1 onCall onCut fuel
                            . intro v e hbv0; cases (h3 v e hbv0); rename_i w0 hpat442; cases hpat442; rename_i hw1 hw2
                              rw [evalSym_setEff_irrel slots effEnv nextEff lv e (hfrB v e hbv0)] at hw1
                              exact ⟨w0, hw1, hw2⟩
                            · rw [evalAirInsts]; dsimp only; rw [hsv, hiv]; simp only [hlt, ↓reduceIte]; exact h4 term fuel
                      · cases h
                  | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ => rw [hltEq] at h; cases h
      | nop =>
          dsimp only [symExecAirRoArm] at h
          obtain ⟨rv, env', h1, h2, h3, h4⟩ := ih m nextEff effEnv env arm hag hfr hfrB hfa hff hbase hdisj.2 h st
          exact ⟨rv, env', h1, h2, h3, fun term fuel => by rw [evalAirInsts]; exact h4 term fuel⟩
      | divS _ _ | remS _ _ | checkBounds _ _ | checkTag _ _ | checkSubtag _ _ | isTag _ _ | isSubtag _ _ | store _ _ _ _ | call _ _ | callRt _ _
      | callIndirect _ _ | rawPtrEq _ _ | printI64 _ | allocFresh _ | reuseInPlace _ _ => cases h

def airInstsHasRoLoad (insts : List AirInst) : Bool :=
  insts.any (fun i => match i.op with | .load _ _ _ | .loadx _ _ _ _ _ | .strByte _ _ _ => true | _ => false)

/-- Detect read-only load-containing single-param AIR `if` diamond (symmetric or asymmetric) for O(k) `.letJoin`! -/
def findAirRoJoin (blkMap : NatMap AirBlk) (cuts : List BlockId) (m : NatMap SymExpr)
    (facts : List SymExpr) (nextEff : Nat) (ec : SymExpr)
    (tb fb : BlockId) (bt bf : AirBlk) (tArgs fArgs : List VarId) :
    Option (AirBlk × VarId × SymTree × SymTree) :=
  if cuts.contains tb || cuts.contains fb then none
  else if tArgs.isEmpty && fArgs.isEmpty &&
      (airInstsHasRoLoad bt.insts || airInstsHasRoLoad bf.insts) &&
      bt.insts.all (fun i => (m.find? i.dst).isNone) &&
      bf.insts.all (fun i => (m.find? i.dst).isNone) then
    match bt.term, bf.term with
    | .jmp j1 [rt], .jmp j2 [rf] =>
        if j1 == j2 && !cuts.contains j1 then
          match blkMap.find? j1 with
          | some jBlk =>
              match jBlk.params with
              | [jp] =>
                  match symExecAirRoArm m (addCondFacts ec true facts) nextEff rt bt.insts,
                        symExecAirRoArm m (addCondFacts ec false facts) nextEff rf bf.insts with
                  | some armT, some armF => some (jBlk, jp, armT, armF)
                  | _, _ => none
              | _ => none
          | none => none
        else none
    | _, _ => none
  else if tArgs.isEmpty && airInstsHasRoLoad bt.insts &&
      bt.insts.all (fun i => (m.find? i.dst).isNone) then
    match bt.term, fArgs, bf.params with
    | .jmp j1 [rt], [rf], [jp] =>
        if j1 == fb then
          match symExecAirRoArm m (addCondFacts ec true facts) nextEff rt bt.insts, m.find? rf with
          | some armT, some ef => some (bf, jp, armT, .ret [ef])
          | _, _ => none
        else none
    | _, _, _ => none
  else if fArgs.isEmpty && airInstsHasRoLoad bf.insts &&
      bf.insts.all (fun i => (m.find? i.dst).isNone) then
    match tArgs, bt.params, bf.term with
    | [rt], [jp], .jmp j2 [rf] =>
        if j2 == tb then
          match m.find? rt, symExecAirRoArm m (addCondFacts ec false facts) nextEff rf bf.insts with
          | some et, some armF => some (bt, jp, .ret [et], armF)
          | _, _ => none
        else none
    | _, _, _ => none
  else none

set_option maxHeartbeats 800000 in
private theorem findAirRoJoin_sound (mod : AirMod) (fn : AirFn)
    (slots effEnv : Nat → Option Int64) (cuts : List BlockId) (m : NatMap SymExpr)
    (facts : List SymExpr) (nextEff : Nat) (cond : VarId) (ec : SymExpr) (cv : Int64)
    (tb fb : BlockId) (bt bf : AirBlk) (tArgs fArgs : List VarId)
    (env : AirEnv) (jBlk : AirBlk) (jp : VarId) (armT armF : SymTree)
    (hc : m.find? cond = some ec) (hce : evalSym slots effEnv ec = some cv) (hcv : env cond = some cv)
    (hbt : findBlk? fn tb = some bt) (hbf : findBlk? fn fb = some bf)
    (hag : SymAgrees slots effEnv m env) (hfr : MapFresh nextEff m)
    (hfa : Low3FactsHold slots effEnv facts) (hff : ∀ e, e ∈ facts → FreshEffs nextEff e)
    (hro : findAirRoJoin (buildAirBlkMap fn.blks) cuts m facts nextEff ec tb fb bt bf tArgs fArgs = some (jBlk, jp, armT, armF)) :
    ∀ st, ∃ (rv : Int64) (envJ : AirEnv) (k : Nat),
      (∀ onCall onCut fuel, evalSymTree onCall onCut slots nextEff effEnv (normIte ec armT armF) st fuel = .done (.ret [rv] st.trace)) ∧
      SymAgrees slots (fun i => if i == nextEff then some rv else effEnv i) (m.insert jp (.eff nextEff)) envJ ∧
      (∀ f1, f1 < k → evalAirInsts mod fn [] (.br cond tb fb tArgs fArgs) env st f1 = .timeout) ∧
      (∀ f1', evalAirInsts mod fn [] (.br cond tb fb tArgs fArgs) env st (f1' + k) =
        evalAirInsts mod fn jBlk.insts jBlk.term envJ st f1') := by
  intro st
  unfold findAirRoJoin at hro
  split at hro; · cases hro
  have hAgSet : ∀ (env' : AirEnv) (rv : Int64),
      (∀ v e, m.find? v = some e → ∃ w, evalSym slots effEnv e = some w ∧ env' v = some w) →
      SymAgrees slots (fun i => if i == nextEff then some rv else effEnv i) (m.insert jp (.eff nextEff)) (envSet env' jp rv) := by
    intro env' rv hbase v e hv
    rw [NatMap.find?_insert] at hv
    cases hvp : (v == jp) with
    | true =>
        simp only [hvp, ite_true, Option.some.injEq] at hv; subst hv
        exact ⟨rv, by simp [evalSym], by simp [envSet, hvp]⟩
    | false =>
        simp only [hvp, Bool.false_eq_true, ite_false] at hv
        obtain ⟨w, hw1, hw2⟩ := hbase v e hv
        exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv nextEff rv e (hfr v e hv)]; exact hw1, by simp [envSet, hvp, hw2]⟩
  split at hro
  . rename_i h1; simp only [Bool.and_eq_true] at h1
    rcases h1 with ⟨⟨⟨⟨htE, hfE⟩, _⟩, hdisjT⟩, hdisjF⟩
    cases htT : bt.term <;> cases hfT : bf.term <;> simp only [htT, hfT] at hro; all_goals try cases hro
    rename_i j1 rts j2 rfs; cases rts with | nil => cases hro | cons rt rts' =>
    cases rts' with | cons _ _ => cases hro | nil =>
    cases rfs with | nil => cases hro | cons rf rfs' =>
    cases rfs' with | cons _ _ => cases hro | nil =>
    dsimp only at hro; cases hjEq : (j1 == j2 && !cuts.contains j1) with
    | false => simp only [hjEq, Bool.false_eq_true, ite_false] at hro; cases hro | true =>
    simp only [hjEq, ite_true] at hro; simp only [Bool.and_eq_true, beq_iff_eq] at hjEq
    have hj12 : j1 = j2 := hjEq.1; subst hj12; rw [buildAirBlkMap_find?] at hro
    cases hjb : fn.blks.find? (fun b => b.blkId == j1) with | none => simp [hjb] at hro | some jBlk0 =>
        simp only [hjb] at hro; cases hjp : jBlk0.params with | nil => simp [hjp] at hro | cons jp0 jps =>
        cases jps with | cons _ _ => simp [hjp] at hro | nil =>
        simp only [hjp] at hro; cases haT : symExecAirRoArm m (addCondFacts ec true facts) nextEff rt bt.insts with
        | none => simp [haT] at hro | some aT =>
            cases haF : symExecAirRoArm m (addCondFacts ec false facts) nextEff rf bf.insts with
            | none => simp [haT, haF] at hro | some aF =>
                simp only [haT, haF, Option.some.injEq, Prod.mk.injEq] at hro
                rcases hro with ⟨rfl, rfl, rfl, rfl⟩
                have hjb' : findBlk? fn j1 = some jBlk0 := hjb; cases hcvb : (cv != 0) with
                | true =>
                    have hfaT := addCondFacts_sound slots effEnv ec cv true facts hfa hce hcvb
                    have hffT := addCondFacts_fresh nextEff ec true facts (hfr cond ec hc) hff
                    obtain ⟨rv, env', hEvT, hrt, hbase', hAirT⟩ :=
                      symExecAirRoArm_sound mod fn slots (addCondFacts ec true facts) rt m bt.insts m nextEff effEnv env aT
                        hag hfr hfr hfaT hffT hag hdisjT haT st
                    refine ⟨rv, envSet env' jp0 rv, 2, fun onCall onCut fuel => ?_, hAgSet env' rv hbase', ?_, fun f1' => ?_⟩
                    · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                      simp only [evalSymTree, hce, hcvb, ite_true]; exact hEvT onCall onCut fuel
                    . intro f1 hlt; cases f1 with
                      | zero => simp [evalAirInsts] | succ f1a =>
                          cases f1a with
                          | zero => simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]; rw [hAirT]; simp [htT, evalAirInsts]
                          | succ _ => omega
                    · simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]
                      rw [hAirT]; simp [htT, evalAirInsts, hjb', evalVars, hrt, hjp, envBindList]
                | false =>
                    have hfaF := addCondFacts_sound slots effEnv ec cv false facts hfa hce hcvb
                    have hffF := addCondFacts_fresh nextEff ec false facts (hfr cond ec hc) hff
                    obtain ⟨rv, env', hEvF, hrf, hbase', hAirF⟩ :=
                      symExecAirRoArm_sound mod fn slots (addCondFacts ec false facts) rf m bf.insts m nextEff effEnv env aF
                        hag hfr hfr hfaF hffF hag hdisjF haF st
                    refine ⟨rv, envSet env' jp0 rv, 2, fun onCall onCut fuel => ?_, hAgSet env' rv hbase', ?_, fun f1' => ?_⟩
                    · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                      simp only [evalSymTree, hce, hcvb, Bool.false_eq_true, ite_false]; exact hEvF onCall onCut fuel
                    . intro f1 hlt; cases f1 with
                      | zero => simp [evalAirInsts] | succ f1a =>
                          cases f1a with
                          | zero => simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]; rw [hAirF]; simp [hfT, evalAirInsts]
                          | succ _ => omega
                    · simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]
                      rw [hAirF]; simp [hfT, evalAirInsts, hjb', evalVars, hrf, hjp, envBindList]
  · split at hro
    . rename_i h2; simp only [Bool.and_eq_true] at h2; cases h2; rename_i hpat600 hdisjT; cases hpat600; rename_i htE _
      cases htT : bt.term <;> simp only [htT] at hro; all_goals try cases hro
      rename_i j1 rts; cases rts with | nil => cases hro | cons rt rts' =>
      cases rts' with | cons _ _ => cases hro | nil =>
      cases fArgs with | nil => cases hro | cons rf rfs' =>
      cases rfs' with | cons _ _ => cases hro | nil =>
      cases hjp : bf.params with | nil => simp [hjp] at hro | cons jp0 jps =>
      cases jps with | cons _ _ => simp [hjp] at hro | nil =>
      simp only [hjp] at hro; cases hjEq : (j1 == fb) with
      | false => simp only [hjEq, Bool.false_eq_true, ite_false] at hro; cases hro | true =>
      simp only [hjEq, ite_true] at hro; have hj1f : j1 = fb := beq_iff_eq.mp hjEq; subst hj1f
      cases haT : symExecAirRoArm m (addCondFacts ec true facts) nextEff rt bt.insts with
      | none => simp [haT] at hro | some aT =>
          cases hmf : m.find? rf with | none => simp [haT, hmf] at hro | some ef =>
              simp only [haT, hmf, Option.some.injEq, Prod.mk.injEq] at hro
              rcases hro with ⟨rfl, rfl, rfl, rfl⟩
              cases hcvb : (cv != 0) with
              | true =>
                  have hfaT := addCondFacts_sound slots effEnv ec cv true facts hfa hce hcvb
                  have hffT := addCondFacts_fresh nextEff ec true facts (hfr cond ec hc) hff
                  obtain ⟨rv, env', hEvT, hrt, hbase', hAirT⟩ :=
                    symExecAirRoArm_sound mod fn slots (addCondFacts ec true facts) rt m bt.insts m nextEff effEnv env aT
                      hag hfr hfr hfaT hffT hag hdisjT haT st
                  refine ⟨rv, envSet env' jp0 rv, 2, fun onCall onCut fuel => ?_, hAgSet env' rv hbase', ?_, fun f1' => ?_⟩
                  · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                    simp only [evalSymTree, hce, hcvb, ite_true]; exact hEvT onCall onCut fuel
                  . intro f1 hlt; cases f1 with
                    | zero => simp [evalAirInsts] | succ f1a =>
                        cases f1a with
                        | zero => simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]; rw [hAirT]; simp [htT, evalAirInsts]
                        | succ _ => omega
                  · simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]
                    rw [hAirT]; simp [htT, evalAirInsts, hbf, evalVars, hrt, hjp, envBindList]
              | false =>
                  obtain ⟨rv, hfe, hfv⟩ := hag rf ef hmf
                  refine ⟨rv, envSet env jp0 rv, 1, fun onCall onCut fuel => ?_, hAgSet env rv hag, ?_, fun f1' => ?_⟩
                  · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                    simp only [evalSymTree, hce, hcvb, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, hfe]; rfl
                  · intro f1 hlt; cases f1 with | zero => simp [evalAirInsts] | succ _ => omega
                  · simp [evalAirInsts, hcv, hcvb, hbf, evalVars, hfv, hjp, envBindList]
    · split at hro
      . rename_i h3; simp only [Bool.and_eq_true] at h3
        rcases h3 with ⟨⟨hfE, _⟩, hdisjF⟩
        cases tArgs with | nil => cases hro | cons rt rts' =>
        cases rts' with | cons _ _ => cases hro | nil =>
        cases hjp : bt.params with | nil => simp [hjp] at hro | cons jp0 jps =>
        cases jps with | cons _ _ => simp [hjp] at hro | nil =>
        cases hfT : bf.term <;> simp only [hjp, hfT] at hro; all_goals try cases hro
        rename_i j2 rfs; cases rfs with | nil => cases hro | cons rf rfs' =>
        cases rfs' with | cons _ _ => cases hro | nil =>
        cases hjEq : (j2 == tb) with
        | false => simp only [hjEq, Bool.false_eq_true, ite_false] at hro; cases hro | true =>
        simp only [hjEq, ite_true] at hro; have hj2t : j2 = tb := beq_iff_eq.mp hjEq; subst hj2t
        cases hmt : m.find? rt with | none => simp [hmt] at hro | some et =>
            cases haF : symExecAirRoArm m (addCondFacts ec false facts) nextEff rf bf.insts with
            | none => simp [hmt, haF] at hro | some aF =>
                simp only [hmt, haF, Option.some.injEq, Prod.mk.injEq] at hro
                rcases hro with ⟨rfl, rfl, rfl, rfl⟩
                cases hcvb : (cv != 0) with
                | true =>
                    obtain ⟨rv, hte, htv⟩ := hag rt et hmt
                    refine ⟨rv, envSet env jp0 rv, 1, fun onCall onCut fuel => ?_, hAgSet env rv hag, ?_, fun f1' => ?_⟩
                    · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                      simp only [evalSymTree, hce, hcvb, ite_true, List.mapM_cons, List.mapM_nil, hte]; rfl
                    · intro f1 hlt; cases f1 with | zero => simp [evalAirInsts] | succ _ => omega
                    · simp [evalAirInsts, hcv, hcvb, hbt, evalVars, htv, hjp, envBindList]
                | false =>
                    have hfaF := addCondFacts_sound slots effEnv ec cv false facts hfa hce hcvb
                    have hffF := addCondFacts_fresh nextEff ec false facts (hfr cond ec hc) hff
                    obtain ⟨rv, env', hEvF, hrf, hbase', hAirF⟩ :=
                      symExecAirRoArm_sound mod fn slots (addCondFacts ec false facts) rf m bf.insts m nextEff effEnv env aF
                        hag hfr hfr hfaF hffF hag hdisjF haF st
                    refine ⟨rv, envSet env' jp0 rv, 2, fun onCall onCut fuel => ?_, hAgSet env' rv hbase', ?_, fun f1' => ?_⟩
                    · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                      simp only [evalSymTree, hce, hcvb, Bool.false_eq_true, ite_false]; exact hEvF onCall onCut fuel
                    . intro f1 hlt; cases f1 with
                      | zero => simp [evalAirInsts] | succ f1a =>
                          cases f1a with
                          | zero => simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]; rw [hAirF]; simp [hfT, evalAirInsts]
                          | succ _ => omega
                    · simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]
                      rw [hAirF]; simp [hfT, evalAirInsts, hbt, evalVars, hrf, hjp, envBindList]
      · cases hro

def symExecAirInstsAux (mod : AirMod) (fn : AirFn) (fnMap : TvStrMap AirFn) (blkMap : NatMap AirBlk)
    (cuts : List BlockId) (inlineFns : List String)
    (recDepth : AirFn → NatMap AirBlk → List BlockId → NatMap SymExpr → List SymExpr → Nat → List AirInst → AirTerm → Option SymTree)
    (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat) : List AirInst → AirTerm → Option SymTree
  | [], term =>
      match term with
      | .ret vs => (symLookupList m vs).map .ret
      | .trap k => some (.trap k)
      | .tailcall callee args =>
          match symLookupList m args with
          | none => none
          | some eargs =>
              if inlineFns.contains callee then
                match fnMap.find? callee with
                | some cf =>
                    match cf.blks with
                    | cb0 :: _ =>
                        match symBindParams .empty cf.params eargs with
                        | some cm0 => recDepth cf (buildAirBlkMap cf.blks) [] cm0 facts nextEff cb0.insts cb0.term
                        | none => none
                    | [] => none
                | none => none
              else some (.tailcall callee eargs)
      | .jmp tgt args =>
          match symLookupList m args, blkMap.find? tgt with
          | some eargs, some b =>
              if cuts.contains tgt then
                if b.params.length == eargs.length then some (.jmp tgt eargs) else none
              else
                match symBindParams m b.params eargs with
                | some m' => recDepth fn blkMap cuts m' facts nextEff b.insts b.term
                | none => none
          | _, _ => none
      | .br cond tb fb tArgs fArgs =>
          match m.find? cond with
          | none => none
          | some ec =>
              match blkMap.find? tb, blkMap.find? fb with
              | some bt, some bf =>
                  let mergeRet? : Option (List SymExpr) :=
                    if tArgs.isEmpty && fArgs.isEmpty &&
                       bt.insts.all (fun i => (m.find? i.dst).isNone) &&
                       bf.insts.all (fun i => (m.find? i.dst).isNone) then
                      match symExecAirPureInsts m facts bt.insts,
                            symExecAirPureInsts m facts bf.insts,
                            bt.term, bf.term with
                      | some mT, some mF, .ret tRets, .ret fRets =>
                          match symLookupList mT tRets, symLookupList mF fRets with
                          | some eT, some eF =>
                              if eT.length == eF.length then some (zipNormSelect ec eT eF) else none
                          | _, _ => none
                      | _, _, _, _ => none
                    else none
                  match mergeRet? with
                  | some retEs => some (.ret retEs)
                  | none =>
                  let mergeRes? : Option (BlockId × AirBlk × List SymExpr) :=
                    if tArgs.isEmpty && fArgs.isEmpty &&
                       bt.insts.all (fun i => (m.find? i.dst).isNone) &&
                       bf.insts.all (fun i => (m.find? i.dst).isNone) then
                      match symExecAirPureInsts m facts bt.insts,
                            symExecAirPureInsts m facts bf.insts,
                            bt.term, bf.term with
                      | some mT, some mF, .jmp j1 tJArgs, .jmp j2 fJArgs =>
                          if j1 == j2 then
                            match blkMap.find? j1, symLookupList mT tJArgs, symLookupList mF fJArgs with
                            | some jBlk, some eT, some eF =>
                                if eT.length == eF.length && jBlk.params.length == eT.length then
                                  some (j1, jBlk, zipNormSelect ec eT eF)
                                else none
                            | _, _, _ => none
                          else none
                      | _, _, _, _ => none
                    else none
                  match mergeRes? with
                  | some (jId, jBlk, mergedArgs) =>
                      if cuts.contains jId then some (.jmp jId mergedArgs)
                      else
                        match symBindParams m jBlk.params mergedArgs with
                        | some mJ => recDepth fn blkMap cuts mJ facts nextEff jBlk.insts jBlk.term
                        | none => none
                  | none =>
                      match findAirRoJoin blkMap cuts m facts nextEff ec tb fb bt bf tArgs fArgs with
                      | some (jBlk, jp, armT, armF) =>
                          (recDepth fn blkMap cuts (m.insert jp (.eff nextEff)) facts (nextEff + 1) jBlk.insts jBlk.term).map
                            (.letJoin (normIte ec armT armF))
                      | none =>
                          let mT? :=
                            if tArgs.isEmpty then some m
                            else symLookupList m tArgs >>= symBindParams m bt.params
                          let mF? :=
                            if fArgs.isEmpty then some m
                            else symLookupList m fArgs >>= symBindParams m bf.params
                          match mT?, mF? with
                          | some mT, some mF =>
                              let tRes :=
                                if cuts.contains tb && tArgs.isEmpty && bt.params.isEmpty then some (.jmp tb [])
                                else recDepth fn blkMap cuts mT (addCondFacts ec true facts) nextEff bt.insts bt.term
                              let fRes :=
                                if cuts.contains fb && fArgs.isEmpty && bf.params.isEmpty then some (.jmp fb [])
                                else recDepth fn blkMap cuts mF (addCondFacts ec false facts) nextEff bf.insts bf.term
                              match tRes, fRes with
                              | some tt, some ft => some (normIte ec tt ft)
                              | _, _ => none
                          | _, _ => none
              | _, _ => none
  | ins :: rest, term =>
      match ins.op with
      | .const64 c =>
          symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.const c)) facts nextEff rest term
      | .constSym sym =>
          symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.const (tvSymAddr sym))) facts nextEff rest term
      | .copy s =>
          match m.find? s with
          | some es => symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst es) facts nextEff rest term
          | none => none
      | .bin op a b =>
          match m.find? a, m.find? b with
          | some ea, some eb =>
              symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (normBinFacts facts op ea eb)) facts nextEff rest term
          | _, _ => none
      | .un op a =>
          match m.find? a with
          | some ea =>
              symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (normUn op ea)) facts nextEff rest term
          | none => none
      | .select c t f =>
          match m.find? c, m.find? t, m.find? f with
          | some ec, some et, some ef =>
              symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (normSelect ec et ef)) facts nextEff rest term
          | _, _, _ => none
      | .divS a b =>
          match m.find? a, m.find? b with
          | some ea, some eb =>
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.divS ea eb))
          | _, _ => none
      | .remS a b =>
          match m.find? a, m.find? b with
          | some ea, some eb =>
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.remS ea eb))
          | _, _ => none
      | .checkBounds idx len =>
          match m.find? idx, m.find? len with
          | some ei, some el =>
              let eff := SymEff.checkBounds ei el
              if symEffAlwaysSafe eff then
                symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst ei) facts nextEff rest term
              else
                (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                  (.eff eff)
          | _, _ => none
      | .checkTag v tag =>
          -- Exact `ite ((ev &&& 7) == tag) cont (.trap .tagFail)` expansion matching lowered AIR-L `br` bit-for-bit!
          if tag ≥ 8 then none
          else match m.find? v with
          | some ev =>
              let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
              let facts' := if tag == 0 then ev :: facts else facts
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst ev) facts' nextEff rest term).map
                (fun cont => normIte cond cont (.trap .tagFail))
          | none => none
      | .checkSubtag v subtag =>
          -- Exact tag-5 + header-subtag check matching lowered AIR-L (`i32-vec` = 184, `i64-vec` = 136, etc.) bit-for-bit!
          if subtag ≥ 256 then none
          else match m.find? v with
          | some ev =>
              let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const 5)
              let addr := normBinFacts facts .add ev (.const (-5))
              let cSub := normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff nextEff) (.const 248)) (.const (Int64.ofNat subtag))
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst ev) facts (nextEff + 1) rest term).map
                (fun cont => normIte cTag (.eff (.load addr 8) (normIte cSub cont (.trap .tagFail))) (.trap .tagFail))
          | none => none
      | .isTag v tag =>
          if tag ≥ 8 then none
          else match m.find? v with
          | some ev =>
              let r := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
              symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst r) facts nextEff rest term
          | none => none
      | .isSubtag v subtag =>
          if subtag ≥ 256 then none
          else match m.find? v with
          | some ev =>
              let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const 5)
              if symExprEq cTag (.const 0) then
                symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.const 0)) facts nextEff rest term
              else
                let addr := normBinFacts facts .add ev (.const (-5))
                let cSub := normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff nextEff) (.const 248)) (.const (Int64.ofNat subtag))
                let lhs := normIte cTag (.eff (.load addr 8) (.ret [cSub])) (.ret [.const 0])
                (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                  (.letJoin lhs)
          | none => none
      | .load base off width =>
          match m.find? base with
          | some eb =>
              let addr := normBinFacts facts .add eb (.const off)
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.load addr width))
          | none => none
      | .loadx base idx scale off width =>
          match m.find? base, m.find? idx with
          | some eb, some ei =>
              let addr := normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.load addr width))
          | _, _ => none
      | .store base off val width =>
          match m.find? base, m.find? val with
          | some eb, some ev =>
              let addr := normBinFacts facts .add eb (.const off)
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst ev) facts (nextEff + 1) rest term).map
                (.eff (.store addr ev width))
          | _, _ => none
      | .call callee args =>
          match symLookupList m args with
          | none => none
          | some eargs =>
              if inlineFns.contains callee then
                -- Non-recursive pure/ite/trap inlining via `bindSymTree`!
                match fnMap.find? callee with
                | some cf =>
                    match cf.blks with
                    | cb0 :: _ =>
                        match symBindParams .empty cf.params eargs with
                        | some cm0 =>
                            match recDepth cf (buildAirBlkMap cf.blks) [] cm0 facts nextEff cb0.insts cb0.term with
                            | some ctree =>
                                bindSymTree (fun rv =>
                                  symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst rv) facts nextEff rest term) ctree
                            | none => none
                        | none => none
                    | [] => none
                | none => none
              else
                (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                  (.eff (.call callee eargs))
      | .callRt sym args =>
          match symLookupList m args with
          | some eargs =>
              match eargs with
              | [es] =>
                  if sym == "rt_b_len" then
                    let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd es (.const 7)) (.const 2)
                    let addr := normBinFacts facts .add es (.const 6)
                    let vLen := normBinFacts facts .shl (.eff nextEff) (.const 3)
                    match cond with
                    | .const 1 =>
                        (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst vLen) facts (nextEff + 1) rest term).map
                          (.eff (.load addr 8))
                    | .const 0 =>
                        (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                          (.eff (.callRt sym eargs))
                    | _ =>
                        match symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst vLen) facts (nextEff + 1) rest term,
                              symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                        | some cL, some cR => some (normIte cond (.eff (.load addr 8) cL) (.eff (.callRt sym eargs) cR))
                        | _, _ => none
                  else if sym == "rt_b_i64_clz" then
                    let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd es (.const 7)) (.const 0)
                    let vClz := normBinFacts facts .shl (normUn .clz (normBinFacts facts .shrS es (.const 3))) (.const 3)
                    match cond with
                    | .const 1 =>
                        symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst vClz) facts nextEff rest term
                    | _ =>
                        (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                          (.eff (.i64Clz es))
                  else
                    match tvecLenSubtag? sym with
                    | some stCode =>
                        (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                          (.eff (.tvecLen sym es stCode))
                    | none =>
                        (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                          (.eff (.callRt sym eargs))
              | _ =>
                  (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                    (.eff (.callRt sym eargs))
          | none => none
      | .strByte s idx slen =>
          -- Exact negative-index normalizing string byte lookup matching lowered AIR-L bit-for-bit!
          match m.find? s, m.find? idx with
          | some es, some eidx =>
              let ei := normBinFacts facts .shrS eidx (.const 3)
              let c1 := normBinFacts facts .ltU ei (.const slen)
              let ei2 := normBinFacts facts .add ei (.const slen)
              let c2 := normBinFacts facts .ltU ei2 (.const slen)
              let a1 := normBinFacts facts .add (normBinFacts facts .add es (.const 14)) (normBinFacts facts .mul ei (.const 1))
              let a2 := normBinFacts facts .add (normBinFacts facts .add es (.const 14)) (normBinFacts facts .mul ei2 (.const 1))
              let vRes := normBinFacts facts .shl (normUn .zext8 (.eff nextEff)) (.const 3)
              match symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst vRes) facts (nextEff + 1) rest term with
              | some cont =>
                  some (normIte c1 (.eff (.load a1 1) cont) (normIte c2 (.eff (.load a2 1) cont) (.trap .boundsFail)))
              | none => none
          | _, _ => none
      | .printI64 v =>
          match m.find? v with
          | some ev =>
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.printI64 ev))
          | none => none
      | .allocFresh sz =>
          match m.find? sz with
          | some es =>
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.allocFresh es))
          | none => none
      | .reuseInPlace buf sz =>
          match m.find? buf, m.find? sz with
          | some eb, some es =>
              (symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map
                (.eff (.reuseInPlace eb es))
          | _, _ => none
      | .nop =>
          symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns recDepth m facts nextEff rest term
      | .callIndirect _ _ | .rawPtrEq _ _ => none

def symExecAirTreeFast (mod : AirMod) (fn : AirFn) (fnMap : TvStrMap AirFn) (blkMap : NatMap AirBlk)
    (cuts : List BlockId) (inlineFns : List String) :
    Nat → NatMap SymExpr → List SymExpr → Nat → List AirInst → AirTerm → Option SymTree
  | 0, _, _, _, _, _ => none
  | depth + 1, m, facts, nextEff, insts, term =>
      symExecAirInstsAux mod fn fnMap blkMap cuts inlineFns
        (fun f' bm' c' => symExecAirTreeFast mod f' fnMap bm' c' inlineFns depth) m facts nextEff insts term

def symExecAirTree (mod : AirMod) (fn : AirFn) (cuts : List BlockId) (inlineFns : List String)
    (depth : Nat) (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat)
    (insts : List AirInst) (term : AirTerm) : Option SymTree :=
  symExecAirTreeFast mod fn (buildAirFnMap mod.funcs) (buildAirBlkMap fn.blks) cuts inlineFns depth m facts nextEff insts term

private theorem symExecAirTreeFast_eq (mod : AirMod) (fn : AirFn) (cuts : List BlockId) (inlineFns : List String)
    (depth : Nat) (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat) (insts : List AirInst) (term : AirTerm) :
    symExecAirTreeFast mod fn (buildAirFnMap mod.funcs) (buildAirBlkMap fn.blks) cuts inlineFns depth m facts nextEff insts term =
    symExecAirTree mod fn cuts inlineFns depth m facts nextEff insts term := rfl

private theorem symExecAirInstsAux_eq (mod : AirMod) (fn : AirFn) (cuts : List BlockId) (inlineFns : List String)
    (depth : Nat) (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat) (insts : List AirInst) (term : AirTerm) :
    symExecAirInstsAux mod fn (buildAirFnMap mod.funcs) (buildAirBlkMap fn.blks) cuts inlineFns
      (fun f' bm' c' => symExecAirTreeFast mod f' (buildAirFnMap mod.funcs) bm' c' inlineFns depth) m facts nextEff insts term =
    symExecAirTree mod fn cuts inlineFns (depth + 1) m facts nextEff insts term := rfl

/-- Complete two-way soundness theorem for `symExecAirTree` (handles dominator-tree SSA, `checkTag`,
    `strByte`, `low3Zero` facts, witness-guided non-recursive inlining, O(k) pure diamond merging, and cutpoints -- 0 sorry!). -/
theorem symExecAirTree_sound
    (mod : AirMod) (depth : Nat) :
    ∀ (fn : AirFn) (cuts : List BlockId) (inlineFns : List String)
      (m : NatMap SymExpr) (facts : List SymExpr) (nextEff : Nat)
      (insts : List AirInst) (term : AirTerm) (tree : SymTree)
      (slots effEnv : Nat → Option Int64) (env : AirEnv) (st : AirState),
      SymAgrees slots effEnv m env →
      MapFresh nextEff m →
      Low3FactsHold slots effEnv facts →
      (∀ e, e ∈ facts → FreshEffs nextEff e) →
      symExecAirTree mod fn cuts inlineFns depth m facts nextEff insts term = some tree →
      (∀ (onCall : String → List Int64 → AirState → Nat → EvalRes)
         (onCut : BlockId → List Int64 → AirState → Nat → EvalRes),
         (∀ nm as st' o f1 f2, f1 ≤ f2 → onCall nm as st' f1 = .done o → onCall nm as st' f2 = .done o) →
         (∀ cid as st' o f1 f2, f1 ≤ f2 → onCut cid as st' f1 = .done o → onCut cid as st' f2 = .done o) →
         (∀ o f1,
           (∀ nm as st' o' f', f' < f1 → evalAirFn mod nm as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
           (∀ c b as e0 e' st' o' f', cuts.contains c = true → findBlk? fn c = some b →
             envBindList e0 b.params as = some e' → f' < f1 →
             evalAirInsts mod fn b.insts b.term e' st' f' = .done o' → ∃ f2, onCut c as st' f2 = .done o') →
           evalAirInsts mod fn insts term env st f1 = .done o →
           ∃ f2, evalSymTree onCall onCut slots nextEff effEnv tree st f2 = .done o) ∧
         (∀ o f2,
           (∀ nm as st' o' f', f' < f2 → onCall nm as st' f' = .done o' → ∃ f1, evalAirFn mod nm as st' f1 = .done o') →
           (∀ c b as e0 e' st' o' f', cuts.contains c = true → findBlk? fn c = some b →
             envBindList e0 b.params as = some e' → f' < f2 →
             onCut c as st' f' = .done o' → ∃ f1, evalAirInsts mod fn b.insts b.term e' st' f1 = .done o') →
           evalSymTree onCall onCut slots nextEff effEnv tree st f2 = .done o →
           ∃ f1, evalAirInsts mod fn insts term env st f1 = .done o)) ∧
      (∀ cont, (bindSymTree cont tree).isSome = true → PureTreeDef slots effEnv nextEff tree) := by
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsym; simp [symExecAirTree, symExecAirTreeFast] at hsym
  | succ depth ihD =>
      intro fn cuts inlineFns m facts nextEff insts; induction insts generalizing m facts nextEff with
      | nil =>
          intro term tree slots effEnv env st hag hfr hfa hff hsym
          unfold symExecAirTree symExecAirTreeFast symExecAirInstsAux at hsym; dsimp only at hsym
          simp only [buildAirFnMap_find?, buildAirBlkMap_find?] at hsym; cases term with
          | ret vs =>
              cases hvs : symLookupList m vs with | none => simp [hvs] at hsym | some es =>
                  simp only [hvs, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vals, hm, hv⟩ := symLookupList_eval slots effEnv m env hag vs es hvs
                  refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, ?_⟩
                  · intro o f1 _ _ h1; simp only [evalAirInsts, hv] at h1; exact ⟨0, by simp only [evalSymTree, hm]; exact h1⟩
                  · intro o f2 _ _ h2; simp only [evalSymTree, hm] at h2; exact ⟨0, by simp only [evalAirInsts, hv]; exact h2⟩
                  . intro cont hbi; cases es with
                    | nil => simp [bindSymTree] at hbi | cons rv rt =>
                        cases rt with | cons _ _ => simp [bindSymTree] at hbi | nil =>
                            simp only [List.mapM_cons, List.mapM_nil] at hm; cases hrv : evalSym slots effEnv rv with
                            | none => simp [hrv] at hm
                            | some v => exact ⟨⟨v, hrv⟩, symLookupList_fresh nextEff m hfr vs [rv] hvs rv (List.Mem.head _)⟩
          | trap k =>
              simp only [Option.some.injEq] at hsym; subst hsym
              exact ⟨fun _ _ _ _ => ⟨fun _ _ _ _ h => ⟨0, by simpa [evalAirInsts, evalSymTree] using h⟩,
                                     fun _ _ _ _ h => ⟨0, by simpa [evalAirInsts, evalSymTree] using h⟩⟩, fun _ _ => trivial⟩
          | tailcall callee args =>
              cases ha : symLookupList m args with | none => simp [ha] at hsym | some eargs =>
                  simp only [ha] at hsym
                  obtain ⟨argVals, hm, hv⟩ := symLookupList_eval slots effEnv m env hag args eargs ha
                  cases hinl : inlineFns.contains callee with
                  | false =>
                      simp only [hinl, Bool.false_eq_true, ite_false, Option.some.injEq] at hsym; subst hsym
                      refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun _ hbi => by simp [bindSymTree] at hbi⟩
                      . intro o f1 hCall _ h1; cases f1 with
                        | zero => simp [evalAirInsts] at h1 | succ f1' =>
                            simp only [evalAirInsts, hv] at h1
                            obtain ⟨f2, hf2⟩ := hCall callee argVals st o f1' (Nat.lt_succ_self f1') h1
                            exact ⟨f2 + 1, by simp only [evalSymTree, hm]; exact hf2⟩
                      . intro o f2 hCall _ h2; cases f2 with
                        | zero => simp [evalSymTree] at h2 | succ f2' =>
                            simp only [evalSymTree, hm] at h2
                            obtain ⟨f1, hf1⟩ := hCall callee argVals st o f2' (Nat.lt_succ_self f2') h2
                            exact ⟨f1 + 1, by simp only [evalAirInsts, hv]; exact hf1⟩
                  | true =>
                      simp only [hinl, ite_true] at hsym; cases hcf : findFn? mod callee with
                      | none =>
                          have hcf0 : mod.funcs.find? (fun f => f.name == callee) = none := hcf; simp [hcf0] at hsym
                      | some cf =>
                          have hcf' : mod.funcs.find? (fun f => f.name == callee) = some cf := hcf
                          simp only [hcf'] at hsym; cases hblks : cf.blks with
                          | nil => simp [hblks] at hsym | cons cb0 cbrest =>
                              simp only [hblks] at hsym; cases hcm : symBindParams .empty cf.params eargs with
                              | none => simp [hcm] at hsym | some cm0 =>
                                  simp only [hcm] at hsym
                                  have hsym' : symExecAirTree mod cf [] inlineFns depth cm0 facts nextEff cb0.insts cb0.term = some tree := by
                                    unfold symExecAirTree; rw [hblks]; exact hsym
                                  have hlen : cf.params.length = argVals.length :=
                                    (symBindParams_len .empty cm0 cf.params eargs hcm).trans (list_mapM_len _ eargs argVals hm)
                                  cases hbind : envBindList emptyEnv cf.params argVals with
                                  | none =>
                                      have his := envBindList_isSome_iff emptyEnv cf.params argVals
                                      rw [hbind, hlen] at his; simp at his
                                  | some cenv0 =>
                                      have hagC : SymAgrees slots effEnv cm0 cenv0 :=
                                        symBindParams_agrees slots effEnv cf.params eargs argVals .empty cm0 emptyEnv cenv0
                                          (fun _ _ hf => by cases hf) hm hcm hbind
                                      have hfrC : MapFresh nextEff cm0 :=
                                        symBindParams_fresh nextEff cf.params eargs .empty cm0 (fun _ _ hf => by cases hf)
                                          (symLookupList_fresh nextEff m hfr args eargs ha) hcm
                                      obtain ⟨hsub, hdefC⟩ := ihD cf [] inlineFns cm0 facts nextEff cb0.insts cb0.term tree
                                        slots effEnv cenv0 st hagC hfrC hfa hff hsym'
                                      refine ⟨fun onCall onCut hCm hCutM => ?_, hdefC⟩
                                      cases (hsub onCall onCut hCm hCutM); rename_i hFwd hBwd; refine (.intro ?_ ?_)
                                      . intro o f1 hCall _ h1; cases f1 with
                                        | zero => simp [evalAirInsts] at h1 | succ f1' =>
                                            simp only [evalAirInsts, hv, evalAirFn, hcf, hblks, hbind] at h1
                                            exact hFwd o f1'
                                              (fun nm as st' o' f' hlt => hCall nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                              (fun c _ _ _ _ _ _ _ hmem => by simp at hmem) h1
                                      · intro o f2 hCall _ h2
                                        obtain ⟨f1, hf1⟩ := hBwd o f2 hCall (fun c _ _ _ _ _ _ _ hmem => by simp at hmem) h2
                                        exact ⟨f1 + 1, by simp only [evalAirInsts, hv, evalAirFn, hcf, hblks, hbind]; exact hf1⟩
          | jmp tgt args =>
              cases ha : symLookupList m args with | none => simp [ha] at hsym | some eargs =>
                  cases hb : findBlk? fn tgt with
                  | none =>
                      have hb0 : fn.blks.find? (fun b => b.blkId == tgt) = none := hb
                      simp only [ha, hb0] at hsym; cases hsym
                  | some b =>
                      have hb' : fn.blks.find? (fun b => b.blkId == tgt) = some b := hb; simp only [ha, hb'] at hsym
                      obtain ⟨argVals, hm, hv⟩ := symLookupList_eval slots effEnv m env hag args eargs ha
                      cases hcut : cuts.contains tgt with
                      | true =>
                          simp only [hcut, ite_true] at hsym; cases hlenB : (b.params.length == eargs.length) with
                          | false => simp [hlenB] at hsym | true =>
                              simp only [hlenB, ite_true, Option.some.injEq] at hsym; subst hsym
                              have hlen : b.params.length = argVals.length :=
                                (beq_iff_eq.mp hlenB).trans (list_mapM_len _ eargs argVals hm)
                              cases heb : envBindList env b.params argVals with
                              | none =>
                                  have his := envBindList_isSome_iff env b.params argVals
                                  rw [heb, hlen] at his; simp at his
                              | some env' =>
                                  refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                  . intro o f1 _ hCut h1; cases f1 with
                                    | zero => simp [evalAirInsts] at h1 | succ f1' =>
                                        simp only [evalAirInsts, hv, hb, heb] at h1
                                        obtain ⟨f2, hf2⟩ := hCut tgt b argVals env env' st o f1' hcut hb heb (Nat.lt_succ_self f1') h1
                                        exact ⟨f2 + 1, by simp only [evalSymTree, hm]; exact hf2⟩
                                  . intro o f2 _ hCut h2; cases f2 with
                                    | zero => simp [evalSymTree] at h2 | succ f2' =>
                                        simp only [evalSymTree, hm] at h2
                                        obtain ⟨f1, hf1⟩ := hCut tgt b argVals env env' st o f2' hcut hb heb (Nat.lt_succ_self f2') h2
                                        exact ⟨f1 + 1, by simp only [evalAirInsts, hv, hb, heb]; exact hf1⟩
                      | false =>
                          simp only [hcut, Bool.false_eq_true, ite_false] at hsym
                          cases hbm : symBindParams m b.params eargs with | none => simp [hbm] at hsym | some m' =>
                              simp only [hbm] at hsym; have hlen : b.params.length = argVals.length :=
                                (symBindParams_len m m' b.params eargs hbm).trans (list_mapM_len _ eargs argVals hm)
                              cases heb : envBindList env b.params argVals with
                              | none =>
                                  have his := envBindList_isSome_iff env b.params argVals
                                  rw [heb, hlen] at his; simp at his
                              | some env' =>
                                  have hag' := symBindParams_agrees slots effEnv b.params eargs argVals m m' env env' hag hm hbm heb
                                  have hfr' := symBindParams_fresh nextEff b.params eargs m m' hfr
                                    (symLookupList_fresh nextEff m hfr args eargs ha) hbm
                                  obtain ⟨hsub, hdef'⟩ := ihD fn cuts inlineFns m' facts nextEff b.insts b.term tree
                                    slots effEnv env' st hag' hfr' hfa hff hsym
                                  refine ⟨fun onCall onCut hCm hCutM => ?_, hdef'⟩
                                  cases (hsub onCall onCut hCm hCutM); rename_i hFwd hBwd; refine (.intro ?_ ?_)
                                  . intro o f1 hCall hCut h1; cases f1 with
                                    | zero => simp [evalAirInsts] at h1 | succ f1' =>
                                        simp only [evalAirInsts, hv, hb, heb] at h1; exact hFwd o f1'
                                          (fun nm as st' o' f' hlt => hCall nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                          (fun c b0 as e0 e1 st' o' f' hc hfb hbe hlt =>
                                            hCut c b0 as e0 e1 st' o' f' hc hfb hbe (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                                  . intro o f2 hCall hCut h2; cases (hBwd o f2 hCall hCut h2); rename_i f1 hf1
                                    exact ⟨f1 + 1, by simp only [evalAirInsts, hv, hb, heb]; exact hf1⟩
          | br cond tb fb tArgs fArgs =>
              cases hc : m.find? cond with | none => simp [hc] at hsym | some ec =>
                  cases hbt : findBlk? fn tb with
                  | none => have hbt0 : fn.blks.find? (fun b => b.blkId == tb) = none := hbt; simp [hc, hbt0] at hsym
                  | some bt =>
                      cases hbf : findBlk? fn fb with
                      | none =>
                          have hbt0 : fn.blks.find? (fun b => b.blkId == tb) = some bt := hbt
                          have hbf0 : fn.blks.find? (fun b => b.blkId == fb) = none := hbf
                          simp [hc, hbt0, hbf0] at hsym
                      | some bf =>
                          have hbt' : fn.blks.find? (fun b => b.blkId == tb) = some bt := hbt
                          have hbf' : fn.blks.find? (fun b => b.blkId == fb) = some bf := hbf
                          simp only [hc, hbt', hbf'] at hsym
                          obtain ⟨cv, hce, hcv⟩ := hag cond ec hc
                          cases hmr : (if tArgs.isEmpty && fArgs.isEmpty &&
                              bt.insts.all (fun i => (m.find? i.dst).isNone) &&
                              bf.insts.all (fun i => (m.find? i.dst).isNone) then
                            match symExecAirPureInsts m facts bt.insts,
                                  symExecAirPureInsts m facts bf.insts,
                                  bt.term, bf.term with
                            | some mT, some mF, .ret tRets, .ret fRets =>
                                match symLookupList mT tRets, symLookupList mF fRets with
                                | some eT, some eF =>
                                    if eT.length == eF.length then some (zipNormSelect ec eT eF) else none
                                | _, _ => none
                            | _, _, _, _ => none
                            else none) with
                        | some retEs =>
                            simp only [hmr, Option.some.injEq] at hsym; subst hsym
                            cases hAll : (tArgs.isEmpty && fArgs.isEmpty &&
                                bt.insts.all (fun i => (m.find? i.dst).isNone) &&
                                bf.insts.all (fun i => (m.find? i.dst).isNone)) with
                            | false => simp [hAll] at hmr | true =>
                                simp only [hAll, ite_true] at hmr; simp only [Bool.and_eq_true] at hAll
                                rcases hAll with ⟨⟨⟨htE, hfE⟩, hdisjT⟩, hdisjF⟩
                                cases hpT : symExecAirPureInsts m facts bt.insts with
                                | none => simp [hpT] at hmr | some mT =>
                                    cases hpF : symExecAirPureInsts m facts bf.insts with
                                    | none => simp [hpT, hpF] at hmr | some mF =>
                                        cases hbtT : bt.term with
                                        | jmp _ _ | trap _ | tailcall _ _ | br _ _ _ _ _ => simp [hpT, hpF, hbtT] at hmr
                                        | ret tRets =>
                                            cases hbfT : bf.term with
                                            | jmp _ _ | trap _ | tailcall _ _ | br _ _ _ _ _ => simp [hpT, hpF, hbtT, hbfT] at hmr
                                            | ret fRets =>
                                                simp only [hpT, hpF, hbtT, hbfT] at hmr
                                                cases hlT : symLookupList mT tRets with
                                                | none => simp [hlT] at hmr | some eT =>
                                                    cases hlF : symLookupList mF fRets with
                                                    | none => simp [hlT, hlF] at hmr | some eF =>
                                                        simp only [hlT, hlF] at hmr
                                                        cases hLen : (eT.length == eF.length) with
                                                        | false => simp [hLen] at hmr | true =>
                                                            simp only [hLen, ite_true, Option.some.injEq] at hmr; subst hmr
                                                            obtain ⟨envT, hagT, hfrT, _, hevT⟩ :=
                                                              symExecAirPureInsts_sound mod fn slots effEnv facts hfa nextEff hff m bt.insts m mT env hag hfr hag hdisjT hpT
                                                            obtain ⟨envF, hagF, hfrF, _, hevF⟩ :=
                                                              symExecAirPureInsts_sound mod fn slots effEnv facts hfa nextEff hff m bf.insts m mF env hag hfr hag hdisjF hpF
                                                            obtain ⟨vT, hmT, hvT⟩ := symLookupList_eval slots effEnv mT envT hagT tRets eT hlT
                                                            obtain ⟨vF, hmF, hvF⟩ := symLookupList_eval slots effEnv mF envF hagF fRets eF hlF
                                                            have hzm := zipNormSelect_eval slots effEnv ec cv hce eT eF vT vF hmT hmF (beq_iff_eq.mp hLen)
                                                            have hzf : ∀ e, e ∈ zipNormSelect ec eT eF → FreshEffs nextEff e :=
                                                              zipNormSelect_fresh nextEff ec (hfr cond ec hc) eT eF
                                                                (symLookupList_fresh nextEff mT hfrT tRets eT hlT)
                                                                (symLookupList_fresh nextEff mF hfrF fRets eF hlF)
                                                            refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun cont hbi => ?_⟩
                                                            . intro o f1 _ _ h1; cases f1 with
                                                              | zero => simp [evalAirInsts] at h1 | succ f1' =>
                                                                  cases hcvb : (cv != 0)
                                                                  · simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true] at h1
                                                                    rw [hevF] at h1; simp only [hbfT, evalAirInsts, hvF] at h1
                                                                    exact ⟨0, by simp only [evalSymTree, hzm, hcvb, Bool.false_eq_true, ite_false]; exact h1⟩
                                                                  · simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE] at h1
                                                                    rw [hevT] at h1; simp only [hbtT, evalAirInsts, hvT] at h1
                                                                    exact ⟨0, by simp only [evalSymTree, hzm, hcvb, ite_true]; exact h1⟩
                                                            . intro o f2 _ _ h2; simp only [evalSymTree, hzm] at h2
                                                              cases hcvb : (cv != 0)
                                                              · simp only [hcvb, Bool.false_eq_true, ite_false] at h2
                                                                refine ⟨1, ?_⟩
                                                                simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]
                                                                rw [hevF]; simp only [hbfT, evalAirInsts, hvF]; exact h2
                                                              . simp only [hcvb, ite_true] at h2; refine (.intro 1 ?_)
                                                                simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]
                                                                rw [hevT]; simp only [hbtT, evalAirInsts, hvT]; exact h2
                                                            · cases hze : zipNormSelect ec eT eF with
                                                              | nil => simp [bindSymTree, hze] at hbi | cons e0 es0 =>
                                                                  cases es0 with
                                                                  | cons _ _ => simp [bindSymTree, hze] at hbi | nil =>
                                                                      rw [hze] at hzm hzf
                                                                      simp only [List.mapM_cons, List.mapM_nil, pure] at hzm
                                                                      cases he0 : evalSym slots effEnv e0 with
                                                                      | none => simp [he0] at hzm
                                                                      | some v0 => exact ⟨⟨v0, he0⟩, hzf e0 (List.Mem.head _)⟩
                        | none =>
                          simp only [hmr] at hsym; cases hmrg : (if tArgs.isEmpty && fArgs.isEmpty &&
                              bt.insts.all (fun i => (m.find? i.dst).isNone) &&
                              bf.insts.all (fun i => (m.find? i.dst).isNone) then
                            match symExecAirPureInsts m facts bt.insts,
                                  symExecAirPureInsts m facts bf.insts,
                                  bt.term, bf.term with
                            | some mT, some mF, .jmp j1 tJArgs, .jmp j2 fJArgs =>
                                if j1 == j2 then
                                  match fn.blks.find? (fun b => b.blkId == j1), symLookupList mT tJArgs, symLookupList mF fJArgs with
                                  | some jBlk, some eT, some eF =>
                                      if eT.length == eF.length && jBlk.params.length == eT.length then
                                        some (j1, jBlk, zipNormSelect ec eT eF)
                                      else none
                                  | _, _, _ => none
                                else none
                            | _, _, _, _ => none
                            else none) with
                        | some pMrg =>
                            rcases pMrg with ⟨jId, jBlk, mergedArgs⟩
                            simp only [hmrg] at hsym; cases hAll : (tArgs.isEmpty && fArgs.isEmpty &&
                                bt.insts.all (fun i => (m.find? i.dst).isNone) &&
                                bf.insts.all (fun i => (m.find? i.dst).isNone)) with
                            | false => simp [hAll] at hmrg | true =>
                                simp only [hAll, ite_true] at hmrg; simp only [Bool.and_eq_true] at hAll
                                rcases hAll with ⟨⟨⟨htE, hfE⟩, hdisjT⟩, hdisjF⟩
                                cases hpT : symExecAirPureInsts m facts bt.insts with
                                | none => simp [hpT] at hmrg | some mT =>
                                    cases hpF : symExecAirPureInsts m facts bf.insts with
                                    | none => simp [hpT, hpF] at hmrg | some mF =>
                                        cases hbtT : bt.term with
                                        | ret _ | trap _ | tailcall _ _ | br _ _ _ _ _ => simp [hpT, hpF, hbtT] at hmrg
                                        | jmp j1 tJArgs =>
                                            cases hbfT : bf.term with
                                            | ret _ | trap _ | tailcall _ _ | br _ _ _ _ _ => simp [hpT, hpF, hbtT, hbfT] at hmrg
                                            | jmp j2 fJArgs =>
                                                simp only [hpT, hpF, hbtT, hbfT] at hmrg; cases hjEq : (j1 == j2) with
                                                | false => simp [hjEq] at hmrg | true =>
                                                    have hj12 : j1 = j2 := beq_iff_eq.mp hjEq; subst hj12
                                                    simp only [hjEq, ite_true] at hmrg
                                                    cases hjb : fn.blks.find? (fun b => b.blkId == j1) with
                                                    | none => simp [hjb] at hmrg | some jBlk0 =>
                                                        cases hlT : symLookupList mT tJArgs with
                                                        | none => simp [hjb, hlT] at hmrg | some eT =>
                                                            cases hlF : symLookupList mF fJArgs with
                                                            | none => simp [hjb, hlT, hlF] at hmrg | some eF =>
                                                                simp only [hjb, hlT, hlF] at hmrg
                                                                cases hLens : (eT.length == eF.length && jBlk0.params.length == eT.length) with
                                                                | false => simp [hLens] at hmrg | true =>
                                                                    simp only [hLens, ite_true, Option.some.injEq, Prod.mk.injEq] at hmrg
                                                                    rcases hmrg with ⟨rfl, rfl, rfl⟩
                                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hLens
                                                                    have hjb' : findBlk? fn j1 = some jBlk0 := hjb
                                                                    obtain ⟨envT, hagT, hfrT, hbaseT, hevT⟩ :=
                                                                      symExecAirPureInsts_sound mod fn slots effEnv facts hfa nextEff hff m bt.insts m mT env hag hfr hag hdisjT hpT
                                                                    obtain ⟨envF, hagF, hfrF, hbaseF, hevF⟩ :=
                                                                      symExecAirPureInsts_sound mod fn slots effEnv facts hfa nextEff hff m bf.insts m mF env hag hfr hag hdisjF hpF
                                                                    obtain ⟨vT, hmT, hvT⟩ := symLookupList_eval slots effEnv mT envT hagT tJArgs eT hlT
                                                                    obtain ⟨vF, hmF, hvF⟩ := symLookupList_eval slots effEnv mF envF hagF fJArgs eF hlF
                                                                    have hzm := zipNormSelect_eval slots effEnv ec cv hce eT eF vT vF hmT hmF hLens.1
                                                                    have hzf : ∀ e, e ∈ zipNormSelect ec eT eF → FreshEffs nextEff e :=
                                                                      zipNormSelect_fresh nextEff ec (hfr cond ec hc) eT eF
                                                                        (symLookupList_fresh nextEff mT hfrT tJArgs eT hlT)
                                                                        (symLookupList_fresh nextEff mF hfrF fJArgs eF hlF)
                                                                    let envB := if cv != 0 then envT else envF
                                                                    let argVals := if cv != 0 then vT else vF
                                                                    have hagB : SymAgrees slots effEnv m envB := by
                                                                      cases hcvb : (cv != 0)
                                                                      · simp only [envB, hcvb, Bool.false_eq_true, ite_false]; exact hbaseF
                                                                      · simp only [envB, hcvb, ite_true]; exact hbaseT
                                                                    have hlenArg : jBlk0.params.length = argVals.length := by
                                                                      cases hcvb : (cv != 0)
                                                                      · simp only [argVals, hcvb, Bool.false_eq_true, ite_false]
                                                                        exact (hLens.2.trans hLens.1).trans (list_mapM_len _ eF vF hmF)
                                                                      · simp only [argVals, hcvb, ite_true]
                                                                        exact hLens.2.trans (list_mapM_len _ eT vT hmT)
                                                                    cases heb : envBindList envB jBlk0.params argVals with
                                                                    | none =>
                                                                        have his := envBindList_isSome_iff envB jBlk0.params argVals
                                                                        rw [heb, hlenArg] at his; simp at his
                                                                    | some envJ =>
                                                                        have hEvalBr : ∀ st0 f1,
                                                                            (f1 = 0 → evalAirInsts mod fn [] (.br cond tb fb tArgs fArgs) env st0 f1 = .timeout) ∧
                                                                            (f1 = 1 → evalAirInsts mod fn [] (.br cond tb fb tArgs fArgs) env st0 f1 = .timeout) ∧
                                                                            (∀ f1', f1 = f1' + 2 →
                                                                              evalAirInsts mod fn [] (.br cond tb fb tArgs fArgs) env st0 f1 =
                                                                              evalAirInsts mod fn jBlk0.insts jBlk0.term envJ st0 f1') := by
                                                                          intro st0 f1
                                                                          refine ⟨fun h0 => by subst h0; simp [evalAirInsts], fun h1 => ?_, fun f1' h2 => ?_⟩
                                                                          . subst h1; cases hcvb : (cv != 0)
                                                                            · simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]
                                                                              rw [hevF]; simp [hbfT, evalAirInsts]
                                                                            · simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]
                                                                              rw [hevT]; simp [hbtT, evalAirInsts]
                                                                          . subst h2; cases hcvb : (cv != 0)
                                                                            · simp only [evalAirInsts, hcv, hcvb, Bool.false_eq_true, ite_false, hbf, hfE, ite_true]
                                                                              rw [hevF]; simp only [hbfT, evalAirInsts, hvF, hjb']
                                                                              have hebF : envBindList envF jBlk0.params vF = some envJ := by
                                                                                simpa [envB, argVals, hcvb] using heb
                                                                              rw [hebF]
                                                                            · simp only [evalAirInsts, hcv, hcvb, ite_true, hbt, htE]
                                                                              rw [hevT]; simp only [hbtT, evalAirInsts, hvT, hjb']
                                                                              have hebT : envBindList envT jBlk0.params vT = some envJ := by
                                                                                simpa [envB, argVals, hcvb] using heb
                                                                              rw [hebT]
                                                                        cases hcutJ : cuts.contains j1 with
                                                                        | true =>
                                                                            simp only [hcutJ, ite_true, Option.some.injEq] at hsym; subst hsym
                                                                            refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                                                            . intro o f1 _ hCut h1; cases f1 with
                                                                              | zero => rw [(hEvalBr st 0).1 rfl] at h1; cases h1
                                                                              | succ f1a =>
                                                                                  cases f1a with
                                                                                  | zero => rw [(hEvalBr st 1).2.1 rfl] at h1; cases h1
                                                                                  | succ f1' =>
                                                                                      rw [(hEvalBr st (f1' + 2)).2.2 f1' rfl] at h1
                                                                                      obtain ⟨f2, hf2⟩ := hCut j1 jBlk0 argVals envB envJ st o f1' hcutJ hjb' heb (by omega) h1
                                                                                      exact ⟨f2 + 1, by simp only [evalSymTree, hzm]; exact hf2⟩
                                                                            . intro o f2 _ hCut h2; cases f2 with
                                                                              | zero => simp [evalSymTree] at h2
                                                                              | succ f2' =>
                                                                                  simp only [evalSymTree, hzm] at h2
                                                                                  obtain ⟨f1, hf1⟩ := hCut j1 jBlk0 argVals envB envJ st o f2' hcutJ hjb' heb (Nat.lt_succ_self f2') h2
                                                                                  exact ⟨f1 + 2, by rw [(hEvalBr st (f1 + 2)).2.2 f1 rfl]; exact hf1⟩
                                                                        | false =>
                                                                            simp only [hcutJ, Bool.false_eq_true, ite_false] at hsym
                                                                            cases hbmJ : symBindParams m jBlk0.params (zipNormSelect ec eT eF) with
                                                                            | none => simp [hbmJ] at hsym | some mJ =>
                                                                                simp only [hbmJ] at hsym
                                                                                have hagJ := symBindParams_agrees slots effEnv jBlk0.params (zipNormSelect ec eT eF) argVals m mJ envB envJ hagB hzm hbmJ heb
                                                                                have hfrJ := symBindParams_fresh nextEff jBlk0.params (zipNormSelect ec eT eF) m mJ hfr hzf hbmJ
                                                                                obtain ⟨hsub, hdefJ⟩ := ihD fn cuts inlineFns mJ facts nextEff jBlk0.insts jBlk0.term tree
                                                                                  slots effEnv envJ st hagJ hfrJ hfa hff hsym
                                                                                refine ⟨fun onCall onCut hCm hCutM => ?_, hdefJ⟩
                                                                                obtain ⟨hFwd, hBwd⟩ := hsub onCall onCut hCm hCutM
                                                                                refine ⟨?_, ?_⟩
                                                                                · intro o f1 hCall hCut h1
                                                                                  cases f1 with
                                                                                  | zero => rw [(hEvalBr st 0).1 rfl] at h1; cases h1
                                                                                  | succ f1a =>
                                                                                      cases f1a with
                                                                                      | zero => rw [(hEvalBr st 1).2.1 rfl] at h1; cases h1
                                                                                      | succ f1' =>
                                                                                          rw [(hEvalBr st (f1' + 2)).2.2 f1' rfl] at h1
                                                                                          exact hFwd o f1'
                                                                                            (fun nm as st' o' f' hlt => hCall nm as st' o' f' (by omega))
                                                                                            (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt =>
                                                                                              hCut c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (by omega)) h1
                                                                                · intro o f2 hCall hCut h2
                                                                                  obtain ⟨f1, hf1⟩ := hBwd o f2 hCall hCut h2
                                                                                  exact ⟨f1 + 2, by rw [(hEvalBr st (f1 + 2)).2.2 f1 rfl]; exact hf1⟩
                        | none =>
                          simp only [hmrg] at hsym
                          cases hro : findAirRoJoin (buildAirBlkMap fn.blks) cuts m facts nextEff ec tb fb bt bf tArgs fArgs with
                          | some roTup =>
                              rcases roTup with ⟨jBlk, jp, armT, armF⟩
                              simp only [hro, symExecAirTreeFast_eq] at hsym
                              cases hcont : symExecAirTree mod fn cuts inlineFns depth (m.insert jp (.eff nextEff)) facts (nextEff + 1) jBlk.insts jBlk.term with
                              | none => simp [hcont] at hsym | some contT =>
                                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                                  obtain ⟨rv, envJ, k, hEvLhs, hagJ, hAirLt, hAirGe⟩ :=
                                    findAirRoJoin_sound mod fn slots effEnv cuts m facts nextEff cond ec cv tb fb bt bf tArgs fArgs env jBlk jp armT armF
                                      hc hce hcv hbt hbf hag hfr hfa hff hro st
                                  have hfrJ : MapFresh (nextEff + 1) (m.insert jp (.eff nextEff)) :=
                                    mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) jp (.eff nextEff) (Nat.lt_succ_self nextEff)
                                  have hfaJ := low3Facts_stepEff slots effEnv facts nextEff rv hfa hff
                                  have hffJ : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e :=
                                    fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)
                                  obtain ⟨hsub, _⟩ := ihD fn cuts inlineFns (m.insert jp (.eff nextEff)) facts (nextEff + 1) jBlk.insts jBlk.term contT
                                    slots (fun i => if i == nextEff then some rv else effEnv i) envJ st hagJ hfrJ hfaJ hffJ hcont
                                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                  cases (hsub onCall onCut hCm hCutM); rename_i hFwd hBwd; refine (.intro ?_ ?_)
                                  . intro o f1 hCall hCut h1; by_cases hlt : f1 < k
                                    · rw [hAirLt f1 hlt] at h1; cases h1
                                    · have hge : k ≤ f1 := Nat.le_of_not_lt hlt
                                      have hfk : f1 = (f1 - k) + k := (Nat.sub_add_cancel hge).symm
                                      rw [hfk, hAirGe (f1 - k)] at h1
                                      obtain ⟨f2, hf2⟩ := hFwd o (f1 - k)
                                        (fun nm as st' o' f' hlt' => hCall nm as st' o' f' (by omega))
                                        (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt' =>
                                          hCut c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (by omega)) h1
                                      exact ⟨f2, by simp only [evalSymTree, hEvLhs]; exact hf2⟩
                                  . intro o f2 hCall hCut h2; simp only [evalSymTree, hEvLhs] at h2
                                    obtain ⟨f1', hf1'⟩ := hBwd o f2 hCall hCut h2
                                    exact ⟨f1' + k, by rw [hAirGe f1']; exact hf1'⟩
                          | none =>
                          simp only [hro, symExecAirTreeFast_eq] at hsym
                          have hBranch : ∀ (bid : BlockId) (b : AirBlk) (eArgs : List VarId) (taken : Bool)
                              (mB : NatMap SymExpr) (bTree : SymTree),
                              findBlk? fn bid = some b →
                              (if eArgs.isEmpty then some m else symLookupList m eArgs >>= symBindParams m b.params) = some mB →
                              (if cuts.contains bid && eArgs.isEmpty && b.params.isEmpty then some (.jmp bid [])
                               else symExecAirTree mod fn cuts inlineFns depth mB (addCondFacts ec taken facts) nextEff b.insts b.term) = some bTree →
                              (cv != 0) = taken →
                              (∀ (onCall : String → List Int64 → AirState → Nat → EvalRes)
                                 (onCut : BlockId → List Int64 → AirState → Nat → EvalRes),
                                 (∀ nm as st' o f1 f2, f1 ≤ f2 → onCall nm as st' f1 = .done o → onCall nm as st' f2 = .done o) →
                                 (∀ cid as st' o f1 f2, f1 ≤ f2 → onCut cid as st' f1 = .done o → onCut cid as st' f2 = .done o) →
                                 (∀ o f1',
                                   (∀ nm as st' o' f', f' < f1' + 1 → evalAirFn mod nm as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
                                   (∀ c b0 as e0 e1 st' o' f', cuts.contains c = true → findBlk? fn c = some b0 →
                                     envBindList e0 b0.params as = some e1 → f' < f1' + 1 →
                                     evalAirInsts mod fn b0.insts b0.term e1 st' f' = .done o' → ∃ f2, onCut c as st' f2 = .done o') →
                                   (if eArgs.isEmpty then evalAirInsts mod fn b.insts b.term env st f1'
                                    else match evalVars env eArgs >>= envBindList env b.params with
                                      | some env' => evalAirInsts mod fn b.insts b.term env' st f1' | none => .done .ub) = .done o →
                                   ∃ f2, evalSymTree onCall onCut slots nextEff effEnv bTree st f2 = .done o) ∧
                                 (∀ o f2,
                                   (∀ nm as st' o' f', f' < f2 → onCall nm as st' f' = .done o' → ∃ f1, evalAirFn mod nm as st' f1 = .done o') →
                                   (∀ c b0 as e0 e1 st' o' f', cuts.contains c = true → findBlk? fn c = some b0 →
                                     envBindList e0 b0.params as = some e1 → f' < f2 →
                                     onCut c as st' f' = .done o' → ∃ f1, evalAirInsts mod fn b0.insts b0.term e1 st' f1 = .done o') →
                                   evalSymTree onCall onCut slots nextEff effEnv bTree st f2 = .done o →
                                   ∃ f1', (if eArgs.isEmpty then evalAirInsts mod fn b.insts b.term env st f1'
                                    else match evalVars env eArgs >>= envBindList env b.params with
                                      | some env' => evalAirInsts mod fn b.insts b.term env' st f1' | none => .done .ub) = .done o)) ∧
                              (∀ cont, (bindSymTree cont bTree).isSome = true → PureTreeDef slots effEnv nextEff bTree) := by
                            intro bid b eArgs taken mB bTree hfb hmB hbT htak
                            cases hcutB : (cuts.contains bid && eArgs.isEmpty && b.params.isEmpty) with
                            | true =>
                                simp only [hcutB, ite_true, Option.some.injEq] at hbT; subst hbT
                                simp only [Bool.and_eq_true] at hcutB
                                obtain ⟨⟨hc1, he1⟩, hp1⟩ := hcutB
                                have hpnil : b.params = [] := List.isEmpty_iff.mp hp1
                                have heb0 : envBindList env b.params [] = some env := by rw [hpnil]; rfl
                                refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                . intro o f1' _ hCut h1; simp only [he1, ite_true] at h1
                                  obtain ⟨f2, hf2⟩ := hCut bid b [] env env st o f1' hc1 hfb heb0 (Nat.lt_succ_self f1') h1
                                  exact ⟨f2 + 1, by simp only [evalSymTree, List.mapM_nil]; exact hf2⟩
                                . intro o f2 _ hCut h2; cases f2 with
                                  | zero => simp [evalSymTree] at h2 | succ f2' =>
                                      simp only [evalSymTree, List.mapM_nil] at h2
                                      obtain ⟨f1', hf1⟩ := hCut bid b [] env env st o f2' hc1 hfb heb0 (Nat.lt_succ_self f2') h2
                                      exact ⟨f1', by simp only [he1, ite_true]; exact hf1⟩
                            | false =>
                                simp only [hcutB, Bool.false_eq_true, ite_false] at hbT
                                have hfa' := addCondFacts_sound slots effEnv ec cv taken facts hfa hce htak
                                have hff' := addCondFacts_fresh nextEff ec taken facts (hfr cond ec hc) hff
                                cases heE : eArgs.isEmpty with
                                | true =>
                                    simp only [heE, ite_true, Option.some.injEq] at hmB; subst hmB
                                    obtain ⟨hsub, hdefB⟩ := ihD fn cuts inlineFns m (addCondFacts ec taken facts) nextEff
                                      b.insts b.term bTree slots effEnv env st hag hfr hfa' hff' hbT
                                    refine ⟨fun onCall onCut hCm hCutM => ?_, hdefB⟩
                                    cases (hsub onCall onCut hCm hCutM); rename_i hFwd hBwd; refine (.intro ?_ ?_)
                                    . intro o f1' hCall hCut h1; simp only [ite_true] at h1; exact hFwd o f1'
                                        (fun nm as st' o' f' hlt => hCall nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                        (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt =>
                                          hCut c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                                    . intro o f2 hCall hCut h2; cases (hBwd o f2 hCall hCut h2); rename_i f1' hf1
                                      exact ⟨f1', by simp only [ite_true]; exact hf1⟩
                                | false =>
                                    simp only [heE, Bool.false_eq_true, ite_false, Option.bind_eq_bind] at hmB
                                    cases hla : symLookupList m eArgs with | none => simp [hla] at hmB | some ees =>
                                        simp only [hla, Option.bind_some] at hmB
                                        obtain ⟨argVals, hme, hve⟩ := symLookupList_eval slots effEnv m env hag eArgs ees hla
                                        have hlen : b.params.length = argVals.length :=
                                          (symBindParams_len m mB b.params ees hmB).trans (list_mapM_len _ ees argVals hme)
                                        cases heb : envBindList env b.params argVals with
                                        | none =>
                                            have his := envBindList_isSome_iff env b.params argVals
                                            rw [heb, hlen] at his; simp at his
                                        | some env' =>
                                            have hag' := symBindParams_agrees slots effEnv b.params ees argVals m mB env env' hag hme hmB heb
                                            have hfr' := symBindParams_fresh nextEff b.params ees m mB hfr
                                              (symLookupList_fresh nextEff m hfr eArgs ees hla) hmB
                                            obtain ⟨hsub, hdefB⟩ := ihD fn cuts inlineFns mB (addCondFacts ec taken facts) nextEff
                                              b.insts b.term bTree slots effEnv env' st hag' hfr' hfa' hff' hbT
                                            refine ⟨fun onCall onCut hCm hCutM => ?_, hdefB⟩
                                            obtain ⟨hFwd, hBwd⟩ := hsub onCall onCut hCm hCutM
                                            refine ⟨?_, ?_⟩
                                            · intro o f1' hCall hCut h1
                                              simp only [Bool.false_eq_true, ite_false, Option.bind_eq_bind, hve, Option.bind_some, heb] at h1
                                              exact hFwd o f1'
                                                (fun nm as st' o' f' hlt => hCall nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                                (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt =>
                                                  hCut c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                                            · intro o f2 hCall hCut h2
                                              obtain ⟨f1', hf1⟩ := hBwd o f2 hCall hCut h2
                                              exact ⟨f1', by simp only [Bool.false_eq_true, ite_false, Option.bind_eq_bind, hve, Option.bind_some, heb]; exact hf1⟩
                          cases hmT : (if tArgs.isEmpty then some m else symLookupList m tArgs >>= symBindParams m bt.params) with
                          | none => simp only [hmT] at hsym; cases hsym | some mT =>
                              cases hmF : (if fArgs.isEmpty then some m else symLookupList m fArgs >>= symBindParams m bf.params) with
                              | none => simp only [hmT, hmF] at hsym; cases hsym | some mF =>
                                  simp only [hmT, hmF] at hsym
                                  cases htR : (if cuts.contains tb && tArgs.isEmpty && bt.params.isEmpty then some (.jmp tb [])
                                               else symExecAirTree mod fn cuts inlineFns depth mT (addCondFacts ec true facts) nextEff bt.insts bt.term) with
                                  | none => simp only [htR] at hsym; cases hsym | some tt =>
                                      cases hfR : (if cuts.contains fb && fArgs.isEmpty && bf.params.isEmpty then some (.jmp fb [])
                                                   else symExecAirTree mod fn cuts inlineFns depth mF (addCondFacts ec false facts) nextEff bf.insts bf.term) with
                                      | none => simp only [htR, hfR] at hsym; cases hsym | some ft =>
                                          simp only [htR, hfR, Option.some.injEq] at hsym; subst hsym
                                          cases hnz : (cv != 0) with
                                          | true =>
                                              obtain ⟨hsub, hdefT⟩ := hBranch tb bt tArgs true mT tt hbt hmT htR hnz
                                              have hdefAll : ∀ cont, (bindSymTree cont (normIte ec tt ft)).isSome = true →
                                                  PureTreeDef slots effEnv nextEff (normIte ec tt ft) :=
                                                fun cont hbi => pureTreeDef_of_normIte_taken hce (by simp only [hnz, ite_true]; exact hdefT) cont hbi
                                              refine ⟨fun onCall onCut hCm hCutM => ?_, hdefAll⟩
                                              obtain ⟨hFwd, hBwd⟩ := hsub onCall onCut hCm hCutM
                                              refine ⟨?_, ?_⟩
                                              . intro o f1 hCall hCut h1; cases f1 with
                                                | zero => simp [evalAirInsts] at h1 | succ f1' =>
                                                    simp only [evalAirInsts, hcv, hnz, ite_true, hbt] at h1
                                                    obtain ⟨f2, hf2⟩ := hFwd o f1' hCall hCut h1
                                                    refine ⟨f2, ?_⟩
                                                    rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                                                    simp only [evalSymTree, hce, hnz, ite_true]; exact hf2
                                              · intro o f2 hCall hCut h2
                                                rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce] at h2
                                                simp only [evalSymTree, hce, hnz, ite_true] at h2
                                                obtain ⟨f1', hf1⟩ := hBwd o f2 hCall hCut h2
                                                exact ⟨f1' + 1, by simp only [evalAirInsts, hcv, hnz, ite_true, hbt]; exact hf1⟩
                                          | false =>
                                              obtain ⟨hsub, hdefF⟩ := hBranch fb bf fArgs false mF ft hbf hmF hfR hnz
                                              have hdefAll : ∀ cont, (bindSymTree cont (normIte ec tt ft)).isSome = true →
                                                  PureTreeDef slots effEnv nextEff (normIte ec tt ft) :=
                                                fun cont hbi => pureTreeDef_of_normIte_taken hce (by simp only [hnz, Bool.false_eq_true, ite_false]; exact hdefF) cont hbi
                                              refine ⟨fun onCall onCut hCm hCutM => ?_, hdefAll⟩
                                              obtain ⟨hFwd, hBwd⟩ := hsub onCall onCut hCm hCutM
                                              refine ⟨?_, ?_⟩
                                              . intro o f1 hCall hCut h1; cases f1 with
                                                | zero => simp [evalAirInsts] at h1 | succ f1' =>
                                                    simp only [evalAirInsts, hcv, hnz, Bool.false_eq_true, ite_false, hbf] at h1
                                                    obtain ⟨f2, hf2⟩ := hFwd o f1' hCall hCut h1
                                                    refine ⟨f2, ?_⟩
                                                    rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce]
                                                    simp only [evalSymTree, hce, hnz, Bool.false_eq_true, ite_false]; exact hf2
                                              · intro o f2 hCall hCut h2
                                                rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec cv hce] at h2
                                                simp only [evalSymTree, hce, hnz, Bool.false_eq_true, ite_false] at h2
                                                obtain ⟨f1', hf1⟩ := hBwd o f2 hCall hCut h2
                                                exact ⟨f1' + 1, by simp only [evalAirInsts, hcv, hnz, Bool.false_eq_true, ite_false, hbf]; exact hf1⟩
      | cons ins rest ih =>
          intro term tree slots effEnv env st hag hfr hfa hff hsym
          have hS : forall (rv : Int64), SymAgrees slots (fun i => if i == nextEff then some rv else effEnv i)
              (m.insert ins.dst (.eff nextEff)) (envSet env ins.dst rv) /\
              MapFresh (nextEff + 1) (m.insert ins.dst (.eff nextEff)) /\
              Low3FactsHold slots (fun i => if i == nextEff then some rv else effEnv i) facts /\
              (forall e, Membership.mem facts e -> FreshEffs (nextEff + 1) e) := fun rv =>
            .intro (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst rv)
              (.intro (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst
                (.eff nextEff) (Nat.lt_succ_self nextEff)) (.intro (low3Facts_stepEff slots effEnv facts nextEff rv
                hfa hff) (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he))))
          unfold symExecAirTree symExecAirTreeFast symExecAirInstsAux at hsym; dsimp only at hsym
          cases hop : ins.op with
          | const64 c =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst c) st
                (symAgrees_insert slots effEnv m env hag ins.dst (.const c) c rfl)
                (mapFresh_insert nextEff m hfr ins.dst (.const c) trivial) hfa hff hsym
              exact ⟨fun onCall onCut hCm hCutM => by
                obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop] using h1),
                       fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop]; exact hf1⟩⟩, hdef⟩
          | constSym sym =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst (tvSymAddr sym)) st
                (symAgrees_insert slots effEnv m env hag ins.dst (.const (tvSymAddr sym)) (tvSymAddr sym) rfl)
                (mapFresh_insert nextEff m hfr ins.dst (.const (tvSymAddr sym)) trivial) hfa hff hsym
              exact ⟨fun onCall onCut hCm hCutM => by
                obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop] using h1),
                       fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop]; exact hf1⟩⟩, hdef⟩
          | copy s =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases hs : m.find? s with
              | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym; cases (hag s es hs); rename_i v hpat641; cases hpat641; rename_i hve hvv
                  obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst v) st
                    (symAgrees_insert slots effEnv m env hag ins.dst es v hve)
                    (mapFresh_insert nextEff m hfr ins.dst es (hfr s es hs)) hfa hff hsym
                  exact ⟨fun onCall onCut hCm hCutM => by
                    obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                    exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hvv] using h1),
                           fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop, hvv]; exact hf1⟩⟩, hdef⟩
          | bin op a b =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases ha : m.find? a <;> cases hb : m.find? b <;> simp only [ha, hb] at hsym; all_goals try contradiction
              rename_i ea eb; cases (hag a ea ha); rename_i va hpat642; cases hpat642; rename_i hae hav
              obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
              obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst (evalPureBin op va vb)) st
                (symAgrees_insert slots effEnv m env hag ins.dst (normBinFacts facts op ea eb) (evalPureBin op va vb)
                  (evalSym_normBinFacts slots effEnv facts hfa op ea eb va vb hae hbe))
                (mapFresh_insert nextEff m hfr ins.dst (normBinFacts facts op ea eb)
                  (normBinFacts_fresh nextEff facts op ea eb (hfr a ea ha) (hfr b eb hb))) hfa hff hsym
              exact ⟨fun onCall onCut hCm hCutM => by
                obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hav, hbv] using h1),
                       fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop, hav, hbv]; exact hf1⟩⟩, hdef⟩
          | un op a =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases ha : m.find? a with
              | none => simp [ha] at hsym | some ea =>
                  simp only [ha] at hsym; cases (hag a ea ha); rename_i va hpat644; cases hpat644; rename_i hae hav
                  obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst (evalPureUn op va)) st
                    (symAgrees_insert slots effEnv m env hag ins.dst (normUn op ea) (evalPureUn op va)
                      (evalSym_normUn slots effEnv op ea va hae))
                    (mapFresh_insert nextEff m hfr ins.dst (normUn op ea) (normUn_fresh nextEff op ea (hfr a ea ha))) hfa hff hsym
                  exact ⟨fun onCall onCut hCm hCutM => by
                    obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                    exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hav] using h1),
                           fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop, hav]; exact hf1⟩⟩, hdef⟩
          | select c t f0 =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases hc : m.find? c <;> cases ht : m.find? t <;> cases hf0 : m.find? f0 <;> simp only [hc, ht, hf0] at hsym
              all_goals try contradiction
              rename_i ec et ef; cases (hag c ec hc); rename_i vc hpat645; cases hpat645; rename_i hce hcv
              obtain ⟨vt, hte, htv⟩ := hag t et ht
              obtain ⟨vf, hfe, hfv⟩ := hag f0 ef hf0
              have hev := evalSym_normSelect slots effEnv ec et ef vc vt vf hce hte hfe
              obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst (if vc != 0 then vt else vf)) st
                (symAgrees_insert slots effEnv m env hag ins.dst (normSelect ec et ef) (if vc != 0 then vt else vf) hev)
                (mapFresh_insert nextEff m hfr ins.dst (normSelect ec et ef)
                  (normSelect_fresh nextEff ec et ef (hfr c ec hc) (hfr t et ht) (hfr f0 ef hf0))) hfa hff hsym
              exact ⟨fun onCall onCut hCm hCutM => by
                obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hcv, htv, hfv] using h1),
                       fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop, hcv, htv, hfv]; exact hf1⟩⟩, hdef⟩
          | checkTag v tag =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; by_cases hge8 : tag >= 8
              · simp [hge8] at hsym
              . simp only [hge8, ite_false] at hsym; have hlt8 : tag < 8 := by omega
                cases hv : m.find? v with | none => simp [hv] at hsym | some ev =>
                    simp only [hv] at hsym
                    cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst ev) (if tag == 0 then ev :: facts else facts) nextEff rest term with
                    | none => simp only [hcont, Option.map_none] at hsym; cases hsym | some cont =>
                        simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                        obtain ⟨vv, hve, hvv⟩ := hag v ev hv
                        let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
                        have hcond : evalSym slots effEnv cond = some (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag)) :=
                          evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const (Int64.ofNat tag)) (tvAnd64 vv 7) (Int64.ofNat tag)
                            (evalSym_normBinFacts slots effEnv facts hfa .bitAnd ev (.const 7) vv 7 hve rfl) rfl
                        have hTagIff : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) != 0) = !((vv.toUInt64 &&& 7).toNat != tag) := by
                          have h7 : (tvAnd64 vv 7 == Int64.ofNat tag) = ((vv.toUInt64 &&& 7).toNat == tag) := by
                            simp only [tvAnd64, BEq.beq]; have h1 : (vv &&& 7).toUInt64 = (vv.toUInt64 &&& 7) := rfl
                            have h2 : (Int64.ofNat tag).toUInt64.toNat = tag := by
                              change tag % 18446744073709551616 = tag; omega
                            by_cases heq : (vv &&& 7) = Int64.ofNat tag
                            · have : (vv.toUInt64 &&& 7).toNat = tag := by rw [← h1, heq]; exact h2
                              simp [heq, this]
                            · have : (vv.toUInt64 &&& 7).toNat ≠ tag := by
                                intro he2; apply heq; apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
                                change (vv.toUInt64 &&& 7).toNat = (Int64.ofNat tag).toUInt64.toNat; rw [he2, h2]
                              simp [heq]; exact this
                          simp only [tvEq64, h7]; cases h8 : ((vv.toUInt64 &&& 7).toNat == tag)
                          · simp only [bne, h8, Bool.false_eq_true, ite_false, Bool.not_false]; decide
                          · simp only [bne, h8, ite_true, Bool.not_true]; decide
                        cases hbad : ((vv.toUInt64 &&& 7).toNat != tag) with
                        | true =>
                            have hcnz : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) != 0) = false := by rw [hTagIff, hbad]; rfl
                            refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun ct hbi =>
                              pureTreeDef_of_normIte_taken hcond (by simp only [hcnz, Bool.false_eq_true, ite_false]; intro _ _; trivial) ct hbi⟩
                            . intro o f1 _ _ h1; simp only [evalAirInsts, hop, hvv, hbad, ite_true] at h1
                              refine ⟨0, ?_⟩
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond]
                              simp only [evalSymTree, hcond, hcnz, Bool.false_eq_true, ite_false]; exact h1
                            · intro o f2 _ _ h2
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond] at h2
                              simp only [evalSymTree, hcond, hcnz, Bool.false_eq_true, ite_false] at h2
                              exact ⟨0, by simp only [evalAirInsts, hop, hvv, hbad, ite_true]; exact h2⟩
                        | false =>
                            have hcnz : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) != 0) = true := by rw [hTagIff, hbad]; rfl
                            have hfa' : Low3FactsHold slots effEnv (if tag == 0 then ev :: facts else facts) := by
                              cases ht0 : (tag == 0)
                              · simp only [Bool.false_eq_true, ite_false]; exact hfa
                              . simp only [ite_true]; have ht0' : tag = 0 := beq_iff_eq.mp ht0
                                have hv0 : (vv &&& 7) = 0 := by
                                  subst ht0'; simp only [bne, Bool.not_eq_false', beq_iff_eq] at hbad
                                  apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact hbad
                                intro e he; cases he with | head => exact ⟨vv, hve, hv0⟩ | tail _ hm => exact hfa e hm
                            have hff' : ∀ e, e ∈ (if tag == 0 then ev :: facts else facts) → FreshEffs nextEff e := by
                              cases ht0 : (tag == 0)
                              · simp only [Bool.false_eq_true, ite_false]; exact hff
                              · simp only [ite_true]; intro e he; cases he with
                                | head => exact hfr v ev hv | tail _ hm => exact hff e hm
                            obtain ⟨hsub, hdefC⟩ := ih _ _ _ term cont slots effEnv (envSet env ins.dst vv) st
                              (symAgrees_insert slots effEnv m env hag ins.dst ev vv hve)
                              (mapFresh_insert nextEff m hfr ins.dst ev (hfr v ev hv)) hfa' hff' hcont
                            refine ⟨fun onCall onCut hCm hCutM => ?_, fun ct hbi =>
                              pureTreeDef_of_normIte_taken hcond (by simp only [hcnz, ite_true]; exact hdefC) ct hbi⟩
                            cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                            · intro o f1 hC hK h1
                              simp only [evalAirInsts, hop, hvv, hbad, Bool.false_eq_true, ite_false] at h1
                              cases (hF o f1 hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond]
                              simp only [evalSymTree, hcond, hcnz, ite_true]; exact hf2
                            · intro o f2 hC hK h2
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond] at h2
                              simp only [evalSymTree, hcond, hcnz, ite_true] at h2
                              obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                              exact ⟨f1, by simp only [evalAirInsts, hop, hvv, hbad, Bool.false_eq_true, ite_false]; exact hf1⟩
          | checkSubtag v subtag =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; by_cases hge256 : subtag >= 256
              · simp [hge256] at hsym
              . simp only [hge256, ite_false] at hsym; have hlt256 : subtag < 256 := by omega
                cases hv : m.find? v with | none => simp [hv] at hsym | some ev =>
                    simp only [hv] at hsym
                    cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst ev) facts (nextEff + 1) rest term with
                    | none => simp only [hcont, Option.map_none] at hsym; cases hsym | some cont =>
                        simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                        obtain ⟨vv, hve, hvv⟩ := hag v ev hv
                        let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const 5)
                        let addr := normBinFacts facts .add ev (.const (-5))
                        let cSub := normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff nextEff) (.const 248)) (.const (Int64.ofNat subtag))
                        have hcTag : evalSym slots effEnv cTag = some (tvEq64 (tvAnd64 vv 7) 5) :=
                          evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const 5) (tvAnd64 vv 7) 5
                            (evalSym_normBinFacts slots effEnv facts hfa .bitAnd ev (.const 7) vv 7 hve rfl) rfl
                        have hAddr : evalSym slots effEnv (normBinFacts facts .add ev (.const (-5))) = some (vv + (-5)) := by
                          simpa [evalPureBin, tvAdd64] using evalSym_normBinFacts slots effEnv facts hfa .add ev (.const (-5)) vv (-5) hve rfl
                        have hAndEq : ∀ (x msk : Int64) (k : Nat), k < 18446744073709551616 →
                            (tvAnd64 x msk == Int64.ofNat k) = ((x.toUInt64 &&& msk.toUInt64).toNat == k) := by
                          intro x msk k hk
                          have h1 : (x &&& msk).toUInt64 = (x.toUInt64 &&& msk.toUInt64) := rfl
                          have h2 : (Int64.ofNat k).toUInt64.toNat = k := by change k % 18446744073709551616 = k; omega
                          simp only [tvAnd64, BEq.beq]
                          by_cases heq : (x &&& msk) = Int64.ofNat k
                          · have : (x.toUInt64 &&& msk.toUInt64).toNat = k := by rw [← h1, heq]; exact h2
                            simp [heq, this]
                          · have : (x.toUInt64 &&& msk.toUInt64).toNat ≠ k := by
                              intro he2; apply heq; apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
                              change (x.toUInt64 &&& msk.toUInt64).toNat = (Int64.ofNat k).toUInt64.toNat; rw [he2, h2]
                            simp [heq]; exact this
                        have hTagIff : (tvEq64 (tvAnd64 vv 7) 5 != 0) = !((vv.toUInt64 &&& 7).toNat != 5) := by
                          have h5 : (tvAnd64 vv 7 == (5 : Int64)) = ((vv.toUInt64 &&& 7).toNat == 5) :=
                            hAndEq vv 7 5 (by decide)
                          simp only [tvEq64, h5]; cases h8 : ((vv.toUInt64 &&& 7).toNat == 5)
                          · simp only [bne, h8, Bool.false_eq_true, ite_false, Bool.not_false]; decide
                          · simp only [bne, h8, ite_true, Bool.not_true]; decide
                        cases hbad5 : ((vv.toUInt64 &&& 7).toNat != 5) with
                        | true =>
                            have hcnz : (tvEq64 (tvAnd64 vv 7) 5 != 0) = false := by rw [hTagIff, hbad5]; rfl
                            refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun ct hbi =>
                              pureTreeDef_of_normIte_taken hcTag (by simp only [hcnz, Bool.false_eq_true, ite_false]; intro _ _; trivial) ct hbi⟩
                            . intro o f1 _ _ h1; simp only [evalAirInsts, hop, hvv, hbad5, ite_true] at h1
                              refine ⟨0, ?_⟩
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag]
                              simp only [evalSymTree, hcTag, hcnz, Bool.false_eq_true, ite_false]; exact h1
                            · intro o f2 _ _ h2
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag] at h2
                              simp only [evalSymTree, hcTag, hcnz, Bool.false_eq_true, ite_false] at h2
                              exact ⟨0, by simp only [evalAirInsts, hop, hvv, hbad5, ite_true]; exact h2⟩
                        | false =>
                            have hcnz : (tvEq64 (tvAnd64 vv 7) 5 != 0) = true := by rw [hTagIff, hbad5]; rfl
                            let hdr := memReadBytes st.mem (vv + (-5)) 8
                            let effEnv' := fun i => if i == nextEff then some hdr else effEnv i
                            have hfa' := low3Facts_stepEff slots effEnv facts nextEff hdr hfa hff
                            have hcSub : evalSym slots effEnv' cSub = some (tvEq64 (tvAnd64 hdr 248) (Int64.ofNat subtag)) :=
                              evalSym_normBinFacts slots effEnv' facts hfa' .eq _ (.const (Int64.ofNat subtag)) (tvAnd64 hdr 248) (Int64.ofNat subtag)
                                (evalSym_normBinFacts slots effEnv' facts hfa' .bitAnd (.eff nextEff) (.const 248) hdr 248 (by simp [effEnv', evalSym]) rfl) rfl
                            have hSubIff : (tvEq64 (tvAnd64 hdr 248) (Int64.ofNat subtag) != 0) = !((hdr.toUInt64 &&& 248).toNat != subtag) := by
                              have hs : (tvAnd64 hdr 248 == Int64.ofNat subtag) = ((hdr.toUInt64 &&& 248).toNat == subtag) :=
                                hAndEq hdr 248 subtag (by omega)
                              simp only [tvEq64, hs]; cases h8 : ((hdr.toUInt64 &&& 248).toNat == subtag)
                              · simp only [bne, h8, Bool.false_eq_true, ite_false, Bool.not_false]; decide
                              · simp only [bne, h8, ite_true, Bool.not_true]; decide
                            have hNoBind : ∀ ct, (bindSymTree ct (normIte cTag (.eff (.load addr 8) (normIte cSub cont (.trap .tagFail))) (.trap .tagFail))).isSome = true →
                                PureTreeDef slots effEnv nextEff (normIte cTag (.eff (.load addr 8) (normIte cSub cont (.trap .tagFail))) (.trap .tagFail)) := by
                              intro ct hbi
                              exact pureTreeDef_of_normIte_taken hcTag (by
                                simp only [hcnz, ite_true]; intro ct' hbi'; simp [bindSymTree] at hbi') ct hbi
                            cases hbadS : ((hdr.toUInt64 &&& 248).toNat != subtag) with
                            | true =>
                                have hsnz : (tvEq64 (tvAnd64 hdr 248) (Int64.ofNat subtag) != 0) = false := by rw [hSubIff, hbadS]; rfl
                                refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, hNoBind⟩
                                · intro o f1 _ _ h1
                                  simp only [evalAirInsts, hop, hvv, hbad5, Bool.false_eq_true, ite_false] at h1
                                  rw [show ((memReadBytes st.mem (vv + (-5)) 8).toUInt64 &&& 248).toNat != subtag from hbadS] at h1; simp only [ite_true] at h1
                                  refine ⟨0, ?_⟩
                                  rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag]
                                  simp only [evalSymTree, hcTag, hcnz, ite_true, hAddr]
                                  change evalSymTree onCall onCut slots (nextEff + 1) effEnv' (normIte cSub cont (.trap .tagFail)) st 0 = EvalRes.done o
                                  rw [evalSymTree_normIte onCall onCut slots (nextEff + 1) effEnv' cSub _ hcSub]
                                  simp only [evalSymTree, hcSub, hsnz, Bool.false_eq_true, ite_false]; exact h1
                                · intro o f2 _ _ h2
                                  rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag] at h2
                                  simp only [evalSymTree, hcTag, hcnz, ite_true, hAddr] at h2
                                  change evalSymTree onCall onCut slots (nextEff + 1) effEnv' (normIte cSub cont (.trap .tagFail)) st f2 = EvalRes.done o at h2
                                  rw [evalSymTree_normIte onCall onCut slots (nextEff + 1) effEnv' cSub _ hcSub] at h2
                                  simp only [evalSymTree, hcSub, hsnz, Bool.false_eq_true, ite_false] at h2
                                  refine ⟨0, ?_⟩
                                  simp only [evalAirInsts, hop, hvv, hbad5, Bool.false_eq_true, ite_false]
                                  rw [show ((memReadBytes st.mem (vv + (-5)) 8).toUInt64 &&& 248).toNat != subtag from hbadS]; exact h2
                            | false =>
                                have hsnz : (tvEq64 (tvAnd64 hdr 248) (Int64.ofNat subtag) != 0) = true := by rw [hSubIff, hbadS]; rfl
                                have hag' : SymAgrees slots effEnv' (m.insert ins.dst ev) (envSet env ins.dst vv) := by
                                  intro u eu hu; rw [NatMap.find?_insert] at hu; cases hue : (u == ins.dst)
                                  · simp only [hue, Bool.false_eq_true, ↓reduceIte] at hu
                                    obtain ⟨w, hw1, hw2⟩ := hag u eu hu
                                    exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv nextEff hdr eu (hfr u eu hu)]; exact hw1, by simpa [envSet, hue] using hw2⟩
                                  · simp only [hue, ↓reduceIte, Option.some.injEq] at hu; subst hu
                                    exact ⟨vv, by rw [evalSym_setEff_irrel slots effEnv nextEff hdr ev (hfr v ev hv)]; exact hve, by simp [envSet, hue]⟩
                                obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots effEnv' (envSet env ins.dst vv) st hag'
                                  (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst ev
                                    (freshEffs_mono (Nat.le_succ nextEff) (hfr v ev hv)))
                                  hfa' (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont
                                refine ⟨fun onCall onCut hCm hCutM => ?_, hNoBind⟩
                                cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                                · intro o f1 hC hK h1
                                  simp only [evalAirInsts, hop, hvv, hbad5, Bool.false_eq_true, ite_false] at h1
                                  rw [show (((memReadBytes st.mem (vv + (-5)) 8).toUInt64 &&& 248).toNat != subtag) = false from hbadS] at h1; simp only [Bool.false_eq_true, ite_false] at h1
                                  cases (hF o f1 hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                                  rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag]
                                  simp only [evalSymTree, hcTag, hcnz, ite_true, hAddr]
                                  change evalSymTree onCall onCut slots (nextEff + 1) effEnv' (normIte cSub cont (.trap .tagFail)) st f2 = EvalRes.done o
                                  rw [evalSymTree_normIte onCall onCut slots (nextEff + 1) effEnv' cSub _ hcSub]
                                  simp only [evalSymTree, hcSub, hsnz, ite_true]; exact hf2
                                · intro o f2 hC hK h2
                                  rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag] at h2
                                  simp only [evalSymTree, hcTag, hcnz, ite_true, hAddr] at h2
                                  change evalSymTree onCall onCut slots (nextEff + 1) effEnv' (normIte cSub cont (.trap .tagFail)) st f2 = EvalRes.done o at h2
                                  rw [evalSymTree_normIte onCall onCut slots (nextEff + 1) effEnv' cSub _ hcSub] at h2
                                  simp only [evalSymTree, hcSub, hsnz, ite_true] at h2
                                  cases (hB o f2 hC hK h2); rename_i f1 hf1; refine (.intro f1 ?_)
                                  simp only [evalAirInsts, hop, hvv, hbad5, Bool.false_eq_true, ite_false]
                                  rw [show (((memReadBytes st.mem (vv + (-5)) 8).toUInt64 &&& 248).toNat != subtag) = false from hbadS]; exact hf1
          | isTag v tag =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; by_cases hge8 : tag >= 8
              · simp [hge8] at hsym
              . simp only [hge8, ite_false] at hsym; have hlt8 : tag < 8 := by omega
                cases hv : m.find? v with | none => simp [hv] at hsym | some ev =>
                    simp only [hv] at hsym; cases (hag v ev hv); rename_i vv hpat655; cases hpat655; rename_i hve hvv
                    let rSym := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
                    let rVal : Int64 := if (vv.toUInt64 &&& 7).toNat == tag then 1 else 0
                    have hEq7 : tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) = rVal := by
                      have h2 : (Int64.ofNat tag).toUInt64.toNat = tag := by
                        change tag % 18446744073709551616 = tag; omega
                      have h7 : (tvAnd64 vv 7 == Int64.ofNat tag) = ((vv.toUInt64 &&& 7).toNat == tag) := by
                        simp only [tvAnd64, BEq.beq]; have h1 : (vv &&& 7).toUInt64 = (vv.toUInt64 &&& 7) := rfl
                        by_cases heq : (vv &&& 7) = Int64.ofNat tag
                        · have : (vv.toUInt64 &&& 7).toNat = tag := by rw [← h1, heq]; exact h2
                          simp [heq, this]
                        · have : (vv.toUInt64 &&& 7).toNat ≠ tag := by
                            intro he2; apply heq; apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
                            change (vv.toUInt64 &&& 7).toNat = (Int64.ofNat tag).toUInt64.toNat; rw [he2, h2]
                          simp [heq]; exact this
                      simp only [tvEq64, rVal, h7]
                    have hev : evalSym slots effEnv rSym = some rVal := by
                      rw [← hEq7]
                      exact evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const (Int64.ofNat tag)) (tvAnd64 vv 7) (Int64.ofNat tag)
                        (evalSym_normBinFacts slots effEnv facts hfa .bitAnd ev (.const 7) vv 7 hve rfl) rfl
                    have hfrR : FreshEffs nextEff rSym :=
                      normBinFacts_fresh nextEff facts .eq _ (.const (Int64.ofNat tag))
                        (normBinFacts_fresh nextEff facts .bitAnd ev (.const 7) (hfr v ev hv) trivial) trivial
                    obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst rVal) st
                      (symAgrees_insert slots effEnv m env hag ins.dst rSym rVal hev)
                      (mapFresh_insert nextEff m hfr ins.dst rSym hfrR) hfa hff hsym
                    exact ⟨fun onCall onCut hCm hCutM => by
                      obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hvv, rVal] using h1),
                             fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simpa [evalAirInsts, hop, hvv, rVal] using hf1⟩⟩, hdef⟩
          | isSubtag v subtag =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; by_cases hge256 : subtag >= 256
              · simp [hge256] at hsym
              . simp only [hge256, ite_false] at hsym; have hlt256 : subtag < 256 := by omega
                cases hv : m.find? v with | none => simp [hv] at hsym | some ev =>
                    simp only [hv] at hsym
                    let cTag := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const 5)
                    let addr := normBinFacts facts .add ev (.const (-5))
                    let cSub := normBinFacts facts .eq (normBinFacts facts .bitAnd (.eff nextEff) (.const 248)) (.const (Int64.ofNat subtag))
                    let lhs := normIte cTag (.eff (.load addr 8) (.ret [cSub])) (.ret [.const 0])
                    obtain ⟨vv, hve, hvv⟩ := hag v ev hv
                    have hcTag : evalSym slots effEnv cTag = some (tvEq64 (tvAnd64 vv 7) 5) :=
                      evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const 5) (tvAnd64 vv 7) 5
                        (evalSym_normBinFacts slots effEnv facts hfa .bitAnd ev (.const 7) vv 7 hve rfl) rfl
                    have hAddr : evalSym slots effEnv (normBinFacts facts .add ev (.const (-5))) = some (vv + (-5)) := by
                      simpa [evalPureBin, tvAdd64] using evalSym_normBinFacts slots effEnv facts hfa .add ev (.const (-5)) vv (-5) hve rfl
                    have hAndEq : ∀ (x msk : Int64) (k : Nat), k < 18446744073709551616 →
                        (tvAnd64 x msk == Int64.ofNat k) = ((x.toUInt64 &&& msk.toUInt64).toNat == k) := by
                      intro x msk k hk
                      have h1 : (x &&& msk).toUInt64 = (x.toUInt64 &&& msk.toUInt64) := rfl
                      have h2 : (Int64.ofNat k).toUInt64.toNat = k := by change k % 18446744073709551616 = k; omega
                      simp only [tvAnd64, BEq.beq]
                      by_cases heq : (x &&& msk) = Int64.ofNat k
                      · have : (x.toUInt64 &&& msk.toUInt64).toNat = k := by rw [← h1, heq]; exact h2
                        simp [heq, this]
                      · have : (x.toUInt64 &&& msk.toUInt64).toNat ≠ k := by
                          intro he2; apply heq; apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
                          change (x.toUInt64 &&& msk.toUInt64).toNat = (Int64.ofNat k).toUInt64.toNat; rw [he2, h2]
                        simp [heq]; exact this
                    have hTagIff : (tvEq64 (tvAnd64 vv 7) 5 != 0) = ((vv.toUInt64 &&& 7).toNat == 5) := by
                      have h5 : (tvAnd64 vv 7 == (5 : Int64)) = ((vv.toUInt64 &&& 7).toNat == 5) := hAndEq vv 7 5 (by decide)
                      rw [tvEq64, h5]; cases ((vv.toUInt64 &&& 7).toNat == 5) <;> decide
                    cases hc0 : symExprEq cTag (.const 0) with
                    | true =>
                        have hc0Eq : cTag = .const 0 := symExprEq_eq cTag (.const 0) hc0
                        have hsym0 : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.const 0)) facts nextEff rest term = some tree := by
                          have h1 : symExprEq (normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const 5)) (.const 0) = true := hc0
                          simpa [h1] using hsym
                        have hEv0 : tvEq64 (tvAnd64 vv 7) 5 = 0 := by
                          rw [hc0Eq, evalSym] at hcTag; exact (Option.some.inj hcTag).symm
                        have h5f : ((vv.toUInt64 &&& 7).toNat == 5) = false := by rw [<- hTagIff, hEv0]; rfl
                        obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst 0) st
                          (symAgrees_insert slots effEnv m env hag ins.dst (.const 0) 0 rfl)
                          (mapFresh_insert nextEff m hfr ins.dst (.const 0) trivial) hfa hff hsym0
                        refine ⟨fun onCall onCut hCm hCutM => ?_, hdef⟩
                        obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                        exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simp only [evalAirInsts, hop, hvv, h5f, Bool.false_eq_true, ite_false] at h1; exact h1),
                               fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop, hvv, h5f, Bool.false_eq_true, ite_false]; exact hf1⟩⟩
                    | false =>
                        have hsymJ : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.letJoin lhs) = some tree := by
                          have h1 : symExprEq (normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const 5)) (.const 0) = false := hc0
                          simpa [h1, lhs, cTag, addr, cSub] using hsym
                        cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                        | none => simp only [hcont] at hsymJ; cases hsymJ | some cont =>
                            simp only [hcont, Option.map_some, Option.some.injEq] at hsymJ; subst hsymJ
                            let rVal : Int64 :=
                              if (vv.toUInt64 &&& 7).toNat == 5 then
                                if ((memReadBytes st.mem (vv + (-5)) 8).toUInt64 &&& 248).toNat == subtag then 1 else 0
                              else 0
                            have hLhsEv : ∀ onCall onCut fuel,
                                evalSymTree onCall onCut slots nextEff effEnv lhs st fuel = .done (.ret [rVal] st.trace) := by
                              intro onCall onCut fuel
                              dsimp only [lhs]
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cTag _ hcTag]
                              cases h5p : ((vv.toUInt64 &&& 7).toNat == 5) with
                              | false =>
                                  have hcnz : (tvEq64 (tvAnd64 vv 7) 5 != 0) = false := by rw [hTagIff, h5p]
                                  simp only [evalSymTree, hcTag, hcnz, Bool.false_eq_true, ite_false, evalSym,
                                    List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, rVal, h5p]
                              | true =>
                                  have hcnz : (tvEq64 (tvAnd64 vv 7) 5 != 0) = true := by rw [hTagIff, h5p]
                                  let hdr := memReadBytes st.mem (vv + (-5)) 8
                                  let effEnv' := fun i => if i == nextEff then some hdr else effEnv i
                                  have hfa' := low3Facts_stepEff slots effEnv facts nextEff hdr hfa hff
                                  have hEqSub : tvEq64 (tvAnd64 hdr 248) (Int64.ofNat subtag) = rVal := by
                                    have hs := hAndEq hdr 248 subtag (by omega)
                                    rw [tvEq64, hs]; simp only [rVal, h5p, ite_true]; rfl
                                  have hcSubEv : evalSym slots effEnv' cSub = some rVal := by
                                    rw [← hEqSub]
                                    exact evalSym_normBinFacts slots effEnv' facts hfa' .eq _ (.const (Int64.ofNat subtag)) (tvAnd64 hdr 248) (Int64.ofNat subtag)
                                      (evalSym_normBinFacts slots effEnv' facts hfa' .bitAnd (.eff nextEff) (.const 248) hdr 248 (by simp [effEnv', evalSym]) rfl) rfl
                                  simp only [evalSymTree, hcTag, hcnz, ite_true, addr, hAddr]
                                  change (match List.mapM (evalSym slots effEnv') [cSub] with
                                    | some vals => EvalRes.done (Obs.ret vals st.trace)
                                    | none => EvalRes.done Obs.ub) = .done (.ret [rVal] st.trace)
                                  simp only [hcSubEv, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
                            obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rVal else effEnv i)
                              (envSet env ins.dst rVal) st
                              (hS rVal).1 (hS rVal).2.1 (hS rVal).2.2.1 (hS rVal).2.2.2 hcont
                            refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                            obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                            have hAirStep : ∀ f, evalAirInsts mod fn (ins :: rest) term env st f =
                                evalAirInsts mod fn rest term (envSet env ins.dst rVal) st f := by
                              intro f
                              simp only [evalAirInsts, hop, hvv, rVal]
                            exact ⟨fun o f1 hC hK h1 => by
                                     obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by rw [← hAirStep]; exact h1)
                                     exact ⟨f2, by simp only [evalSymTree]; rw [hLhsEv onCall onCut f2]; exact hf2⟩,
                                   fun o f2 hC hK h2 => by
                                     simp only [evalSymTree] at h2; rw [hLhsEv onCall onCut f2] at h2
                                     obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                     exact ⟨f1, by rw [hAirStep]; exact hf1⟩⟩
          | divS a b =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases ha : m.find? a <;> cases hb : m.find? b <;> simp only [ha, hb] at hsym; all_goals try contradiction
              rename_i ea eb
              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨va, hae, hav⟩ := hag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some (tvDivS64 va vb) else effEnv i)
                    (envSet env ins.dst (tvDivS64 va vb)) st
                    (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst (tvDivS64 va vb))
                    (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    (low3Facts_stepEff slots effEnv facts nextEff (tvDivS64 va vb) hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont
                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                  cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                  . intro o f1 hC hK h1; simp only [evalAirInsts, hop, hav, hbv] at h1; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h1; cases (hF o f1 hC hK h1); rename_i f2 hf2
                      exact ⟨f2, by simp only [evalSymTree, hae, hbe, hz, Bool.false_eq_true, ite_false]; exact hf2⟩
                    · simp only [hz, ite_true] at h1
                      exact ⟨0, by simp only [evalSymTree, hae, hbe, hz, ite_true]; exact h1⟩
                  . intro o f2 hC hK h2; simp only [evalSymTree, hae, hbe] at h2; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                      exact ⟨f1, by simp only [evalAirInsts, hop, hav, hbv, hz, Bool.false_eq_true, ite_false]; exact hf1⟩
                    · simp only [hz, ite_true] at h2
                      exact ⟨0, by simp only [evalAirInsts, hop, hav, hbv, hz, ite_true]; exact h2⟩
          | remS a b =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases ha : m.find? a <;> cases hb : m.find? b <;> simp only [ha, hb] at hsym; all_goals try contradiction
              rename_i ea eb
              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨va, hae, hav⟩ := hag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hag b eb hb
                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some (tvRemS64 va vb) else effEnv i)
                    (envSet env ins.dst (tvRemS64 va vb)) st
                    (symAgrees_stepEff slots effEnv m env nextEff hag hfr ins.dst (tvRemS64 va vb))
                    (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    (low3Facts_stepEff slots effEnv facts nextEff (tvRemS64 va vb) hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont
                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                  cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                  . intro o f1 hC hK h1; simp only [evalAirInsts, hop, hav, hbv] at h1; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h1; cases (hF o f1 hC hK h1); rename_i f2 hf2
                      exact ⟨f2, by simp only [evalSymTree, hae, hbe, hz, Bool.false_eq_true, ite_false]; exact hf2⟩
                    · simp only [hz, ite_true] at h1
                      exact ⟨0, by simp only [evalSymTree, hae, hbe, hz, ite_true]; exact h1⟩
                  . intro o f2 hC hK h2; simp only [evalSymTree, hae, hbe] at h2; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                      exact ⟨f1, by simp only [evalAirInsts, hop, hav, hbv, hz, Bool.false_eq_true, ite_false]; exact hf1⟩
                    · simp only [hz, ite_true] at h2
                      exact ⟨0, by simp only [evalAirInsts, hop, hav, hbv, hz, ite_true]; exact h2⟩
          | checkBounds idx len =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases ha : m.find? idx <;> cases hb : m.find? len <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ei el; cases (hag idx ei ha); rename_i vi hpat666; cases hpat666; rename_i hie hiv
              obtain ⟨vl, hle, hlv⟩ := hag len el hb
              cases hsafe : symEffAlwaysSafe (.checkBounds ei el) with
              | true =>
                  simp only [hsafe, ite_true] at hsym
                  have hoob := symEffAlwaysSafe_checkBounds slots effEnv ei el vi vl hie hle hsafe
                  obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst vi) st
                    (symAgrees_insert slots effEnv m env hag ins.dst ei vi hie)
                    (mapFresh_insert nextEff m hfr ins.dst ei (hfr idx ei ha)) hfa hff hsym
                  exact ⟨fun onCall onCut hCm hCutM => by
                    obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                    exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hiv, hlv, hoob] using h1),
                           fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop, hiv, hlv, hoob, Bool.false_eq_true, ite_false]; exact hf1⟩⟩, hdef⟩
              | false =>
                  simp only [hsafe, Bool.false_eq_true, ite_false] at hsym
                  cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some vi else effEnv i)
                        (envSet env ins.dst vi) st
                        (hS vi).1 (hS vi).2.1 (hS vi).2.2.1 (hS vi).2.2.2 hcont
                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                      cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                      . intro o f1 hC hK h1; simp only [evalAirInsts, hop, hiv, hlv] at h1
                        cases hoob : (decide (vi.toInt < 0) || decide (vi.toInt ≥ vl.toInt))
                        · simp only [hoob, Bool.false_eq_true, ite_false] at h1
                          obtain ⟨f2, hf2⟩ := hF o f1 hC hK h1
                          exact ⟨f2, by simp only [evalSymTree, hie, hle, hoob, Bool.false_eq_true, ite_false]; exact hf2⟩
                        · simp only [hoob, ite_true] at h1
                          exact ⟨0, by simp only [evalSymTree, hie, hle, hoob, ite_true]; exact h1⟩
                      . intro o f2 hC hK h2; simp only [evalSymTree, hie, hle] at h2
                        cases hoob : (decide (vi.toInt < 0) || decide (vi.toInt ≥ vl.toInt))
                        · simp only [hoob, Bool.false_eq_true, ite_false] at h2
                          obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                          exact ⟨f1, by simp only [evalAirInsts, hop, hiv, hlv, hoob, Bool.false_eq_true, ite_false]; exact hf1⟩
                        · simp only [hoob, ite_true] at h2
                          exact ⟨0, by simp only [evalAirInsts, hop, hiv, hlv, hoob, ite_true]; exact h2⟩
          | load base off width =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases hb : m.find? base with
              | none => simp [hb] at hsym | some eb =>
                  simp only [hb] at hsym
                  cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨vb, hbe, hbv⟩ := hag base eb hb
                      have haddr := evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
                      let rv := memReadBytes st.mem (vb + off) width
                      obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                        (envSet env ins.dst rv) st
                        (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                      obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hbv] using h1)
                               exact ⟨f2, by simp only [evalSymTree, haddr]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, haddr] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalAirInsts, hop, hbv]; exact hf1⟩⟩
          | loadx base idx scale off width =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases hb : m.find? base <;> cases hi : m.find? idx <;> simp only [hb, hi] at hsym
              all_goals try contradiction
              rename_i eb ei
              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vb, hbe, hbv⟩ := hag base eb hb
                  obtain ⟨vi, hie, hiv⟩ := hag idx ei hi
                  have haddr : evalSym slots effEnv
                      (normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))) =
                      some (vb + off + tvMul64 vi scale) :=
                    evalSym_normBinFacts slots effEnv facts hfa .add _ _ (vb + off) (tvMul64 vi scale)
                      (evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl)
                      (evalSym_normBinFacts slots effEnv facts hfa .mul ei (.const scale) vi scale hie rfl)
                  let rv := memReadBytes st.mem (vb + off + tvMul64 vi scale) width
                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                    (envSet env ins.dst rv) st
                    (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                  obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => by
                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hbv, hiv] using h1)
                           exact ⟨f2, by simp only [evalSymTree, haddr]; exact hf2⟩,
                         fun o f2 hC hK h2 => by
                           simp only [evalSymTree, haddr] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                           exact ⟨f1, by simp only [evalAirInsts, hop, hbv, hiv]; exact hf1⟩⟩
          | store base off val width =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases hb : m.find? base <;> cases hv : m.find? val <;> simp only [hb, hv] at hsym
              all_goals try contradiction
              rename_i eb ev
              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst ev) facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vb, hbe, hbv⟩ := hag base eb hb
                  obtain ⟨vv, hve, hvv⟩ := hag val ev hv
                  have haddr := evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
                  have hag' : SymAgrees slots (fun i => if i == nextEff then some vv else effEnv i)
                      (m.insert ins.dst ev) (envSet env ins.dst vv) := by
                    intro v e' hf; rw [NatMap.find?_insert] at hf
                    by_cases hvd : v == ins.dst
                    · simp [hvd] at hf; subst hf
                      exact ⟨vv, by rw [evalSym_setEff_irrel slots effEnv nextEff vv ev (hfr val ev hv)]; exact hve, by simp [envSet, hvd]⟩
                    · simp [hvd] at hf; obtain ⟨w, hw1, hw2⟩ := hag v e' hf
                      exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv nextEff vv e' (hfr v e' hf)]; exact hw1, by simp [envSet, hvd, hw2]⟩
                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some vv else effEnv i)
                    (envSet env ins.dst vv) { st with mem := memWriteBytes st.mem (vb + off) vv width } hag'
                    (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst ev
                      (freshEffs_mono (Nat.le_succ nextEff) (hfr val ev hv)))
                    (low3Facts_stepEff slots effEnv facts nextEff vv hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont
                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                  obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => by
                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hbv, hvv] using h1)
                           exact ⟨f2, by simp only [evalSymTree, haddr, hve]; exact hf2⟩,
                         fun o f2 hC hK h2 => by
                           simp only [evalSymTree, haddr, hve] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                           exact ⟨f1, by simp only [evalAirInsts, hop, hbv, hvv]; exact hf1⟩⟩
          | call callee args =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases ha : symLookupList m args with
              | none => simp [ha] at hsym | some eargs =>
                  simp only [ha] at hsym
                  obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args eargs ha
                  cases hinl : inlineFns.contains callee with
                  | false =>
                      simp only [hinl, Bool.false_eq_true, ite_false] at hsym
                      cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                      | none => simp [hcont] at hsym | some cont =>
                          simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                          refine ⟨fun onCall onCut hCm hCutM => ⟨?_, ?_⟩, fun _ hbi => by simp [bindSymTree] at hbi⟩
                          . intro o f1 hC hK h1; cases f1 with
                            | zero => simp [evalAirInsts, hop] at h1 | succ f1' =>
                                simp only [evalAirInsts, hop, hmv] at h1
                                cases hcall : evalAirFn mod callee argVals st f1' with
                                | timeout => simp [hcall] at h1 | done co =>
                                    simp only [hcall] at h1
                                    obtain ⟨fc2, hfc2⟩ := hC callee argVals st co f1' (Nat.lt_succ_self f1') hcall
                                    cases co with
                                    | ub => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                    | trap k tr => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                    | ret rvs tr' =>
                                        cases rvs with
                                        | nil => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                        | cons rv rt =>
                                            cases rt with
                                            | cons _ _ => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                            | nil =>
                                                obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots
                                                  (fun i => if i == nextEff then some rv else effEnv i)
                                                  (envSet env ins.dst rv) { st with trace := tr' }
                                                  (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                                obtain ⟨hF, _⟩ := hsub onCall onCut hCm hCutM
                                                obtain ⟨fn2, hfn2⟩ := hF o f1'
                                                  (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                                  (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt =>
                                                    hK c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                                                let fm := Nat.max fc2 fn2
                                                have hfcM := hCm callee argVals st (.ret [rv] tr') fc2 fm (Nat.le_max_left _ _) hfc2
                                                have hfnM := evalSymTree_mono onCall onCut hCm hCutM cont
                                                  slots _ (nextEff + 1) { st with trace := tr' } o fn2 fm (Nat.le_max_right _ _) hfn2
                                                exact ⟨fm + 1, by simp only [evalSymTree, hme, hfcM]; exact hfnM⟩
                          . intro o f2 hC hK h2; cases f2 with
                            | zero => simp [evalSymTree] at h2 | succ f2' =>
                                simp only [evalSymTree, hme] at h2; cases hcall : onCall callee argVals st f2' with
                                | timeout => simp [hcall] at h2 | done co =>
                                    simp only [hcall] at h2
                                    obtain ⟨fc1, hfc1⟩ := hC callee argVals st co f2' (Nat.lt_succ_self f2') hcall
                                    cases co with
                                    | ub => exact ⟨fc1 + 1, by simp only [evalAirInsts, hop, hmv, hfc1]; exact h2⟩
                                    | trap k tr => exact ⟨fc1 + 1, by simp only [evalAirInsts, hop, hmv, hfc1]; exact h2⟩
                                    | ret rvs tr' =>
                                        cases rvs with
                                        | nil => exact ⟨fc1 + 1, by simp only [evalAirInsts, hop, hmv, hfc1]; exact h2⟩
                                        | cons rv rt =>
                                            cases rt with
                                            | cons _ _ => exact ⟨fc1 + 1, by simp only [evalAirInsts, hop, hmv, hfc1]; exact h2⟩
                                            | nil =>
                                                obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots
                                                  (fun i => if i == nextEff then some rv else effEnv i)
                                                  (envSet env ins.dst rv) { st with trace := tr' }
                                                  (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                                obtain ⟨_, hB⟩ := hsub onCall onCut hCm hCutM
                                                obtain ⟨fn1, hfn1⟩ := hB o f2'
                                                  (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f2')))
                                                  (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt =>
                                                    hK c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (Nat.lt_trans hlt (Nat.lt_succ_self f2'))) h2
                                                let fm := Nat.max fc1 fn1
                                                have hfcM := evalAirFn_mono mod callee argVals st (.ret [rv] tr') fc1 fm (Nat.le_max_left _ _) hfc1
                                                have hfnM := (evalAir_mono_aux fn1).1 mod fn rest term (envSet env ins.dst rv) { st with trace := tr' } o fm (Nat.le_max_right _ _) hfn1
                                                exact ⟨fm + 1, by simp only [evalAirInsts, hop, hmv, hfcM]; exact hfnM⟩
                  | true =>
                      simp only [hinl, ite_true, buildAirFnMap_find?] at hsym; cases hcf : findFn? mod callee with
                      | none =>
                          have hcf0 : mod.funcs.find? (fun f => f.name == callee) = none := hcf; simp [hcf0] at hsym
                      | some cf =>
                          have hcf' : mod.funcs.find? (fun f => f.name == callee) = some cf := hcf
                          simp only [hcf'] at hsym; cases hblks : cf.blks with
                          | nil => simp [hblks] at hsym | cons cb0 cbrest =>
                              simp only [hblks] at hsym; cases hcm : symBindParams .empty cf.params eargs with
                              | none => simp [hcm] at hsym | some cm0 =>
                                  simp only [hcm] at hsym
                                  have hctEq : symExecAirTreeFast mod cf (buildAirFnMap mod.funcs) (buildAirBlkMap (cb0 :: cbrest)) [] inlineFns depth cm0 facts nextEff cb0.insts cb0.term =
                                      symExecAirTree mod cf [] inlineFns depth cm0 facts nextEff cb0.insts cb0.term := by
                                    unfold symExecAirTree; rw [hblks]
                                  rw [hctEq] at hsym
                                  cases hct : symExecAirTree mod cf [] inlineFns depth cm0 facts nextEff cb0.insts cb0.term with
                                  | none => simp [hct] at hsym | some ctree =>
                                      simp only [hct] at hsym; have hlen : cf.params.length = argVals.length :=
                                        (symBindParams_len .empty cm0 cf.params eargs hcm).trans (list_mapM_len _ eargs argVals hme)
                                      cases hbind : envBindList emptyEnv cf.params argVals with
                                      | none =>
                                          have his := envBindList_isSome_iff emptyEnv cf.params argVals
                                          rw [hbind, hlen] at his; simp at his
                                      | some cenv0 =>
                                          have hagC := symBindParams_agrees slots effEnv cf.params eargs argVals .empty cm0 emptyEnv cenv0
                                            (fun _ _ hf => by cases hf) hme hcm hbind
                                          have hfrC := symBindParams_fresh nextEff cf.params eargs .empty cm0 (fun _ _ hf => by cases hf)
                                            (symLookupList_fresh nextEff m hfr args eargs ha) hcm
                                          obtain ⟨hsubC, hdefC⟩ := ihD cf [] inlineFns cm0 facts nextEff cb0.insts cb0.term ctree
                                            slots effEnv cenv0 st hagC hfrC hfa hff hct
                                          have hPureC : PureTreeDef slots effEnv nextEff ctree := hdefC _ (by rw [hsym]; rfl)
                                          have hTreeCont : ∀ e t',
                                              symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst e) facts nextEff rest term = some t' →
                                              ∀ (rv : Int64), evalSym slots effEnv e = some rv → FreshEffs nextEff e →
                                              (∀ onCall onCut,
                                                (∀ nm as st' o f1 f2, f1 ≤ f2 → onCall nm as st' f1 = .done o → onCall nm as st' f2 = .done o) →
                                                (∀ cid as st' o f1 f2, f1 ≤ f2 → onCut cid as st' f1 = .done o → onCut cid as st' f2 = .done o) →
                                                (∀ o f1,
                                                  (∀ nm as st' o' f', f' < f1 → evalAirFn mod nm as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
                                                  (∀ c b0 as e0 e1 st' o' f', cuts.contains c = true → findBlk? fn c = some b0 →
                                                    envBindList e0 b0.params as = some e1 → f' < f1 →
                                                    evalAirInsts mod fn b0.insts b0.term e1 st' f' = .done o' → ∃ f2, onCut c as st' f2 = .done o') →
                                                  evalAirInsts mod fn rest term (envSet env ins.dst rv) st f1 = .done o →
                                                  ∃ f2, evalSymTree onCall onCut slots nextEff effEnv t' st f2 = .done o) ∧
                                                (∀ o f2,
                                                  (∀ nm as st' o' f', f' < f2 → onCall nm as st' f' = .done o' → ∃ f1, evalAirFn mod nm as st' f1 = .done o') →
                                                  (∀ c b0 as e0 e1 st' o' f', cuts.contains c = true → findBlk? fn c = some b0 →
                                                    envBindList e0 b0.params as = some e1 → f' < f2 →
                                                    onCut c as st' f' = .done o' → ∃ f1, evalAirInsts mod fn b0.insts b0.term e1 st' f1 = .done o') →
                                                  evalSymTree onCall onCut slots nextEff effEnv t' st f2 = .done o →
                                                  ∃ f1, evalAirInsts mod fn rest term (envSet env ins.dst rv) st f1 = .done o)) ∧
                                              (∀ cont0, (bindSymTree cont0 t').isSome = true → PureTreeDef slots effEnv nextEff t') :=
                                            fun e t' ht' rv hve hfe =>
                                              ih _ _ _ term t' slots effEnv (envSet env ins.dst rv) st
                                                (symAgrees_insert slots effEnv m env hag ins.dst e rv hve)
                                                (mapFresh_insert nextEff m hfr ins.dst e hfe) hfa hff ht'
                                          refine ⟨fun onCall onCut hCm hCutM => ?_, ?_⟩
                                          · obtain ⟨hCF, hCB⟩ := hsubC onCall onCut hCm hCutM
                                            obtain ⟨hBS1, hBS2, _⟩ := bindSymTree_sound onCall onCut slots effEnv nextEff st ctree _ tree hPureC hsym
                                            refine ⟨?_, ?_⟩
                                            . intro o f1 hC hK h1; cases f1 with
                                              | zero => simp [evalAirInsts, hop] at h1 | succ f1' =>
                                                  simp only [evalAirInsts, hop, hmv] at h1
                                                  cases hcall : evalAirFn mod callee argVals st f1' with
                                                  | timeout => simp [hcall] at h1 | done co =>
                                                      simp only [hcall] at h1
                                                      simp only [evalAirFn, hcf, hblks, hbind] at hcall
                                                      obtain ⟨fc2, hfc2⟩ := hCF co f1'
                                                        (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                                        (fun c _ _ _ _ _ _ _ hmem => by simp at hmem) hcall
                                                      have hco := hBS1 co fc2 hfc2; cases co with
                                                      | ub => exact False.elim hco | trap k tr =>
                                                          simp only [EvalRes.done.injEq] at h1; subst h1
                                                          exact ⟨0, hco.2 0⟩
                                                      | ret rvs tr' =>
                                                          cases rvs with | nil => exact False.elim hco | cons rv rt =>
                                                              cases rt with | cons _ _ => exact False.elim hco | nil =>
                                                                  obtain ⟨htr, e, t', hve, hfe, ht', heq⟩ := hco
                                                                  dsimp only at h1
                                                                  have hst : { st with trace := tr' } = st := by cases st; simp at htr; simp [htr]
                                                                  rw [hst] at h1
                                                                  obtain ⟨hRF, _⟩ := (hTreeCont e t' ht' rv hve hfe).1 onCall onCut hCm hCutM
                                                                  obtain ⟨f2, hf2⟩ := hRF o f1'
                                                                    (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                                                    (fun c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 hlt =>
                                                                      hK c b0 as e0 e1 st' o' f' hc0 hfb0 hbe0 (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                                                                  exact ⟨f2, by rw [heq f2]; exact hf2⟩
                                            · intro o f2 hC hK h2
                                              rcases hBS2 o f2 h2 with ⟨k, ho, hctK⟩ | ⟨rv, e, t', hve, hfe, ht', hctR, ht2⟩
                                              · subst ho
                                                obtain ⟨fc1, hfc1⟩ := hCB (.trap k st.trace) 0
                                                  (fun _ _ _ _ _ hlt => by omega) (fun _ _ _ _ _ _ _ _ hmem => by simp at hmem) (hctK 0)
                                                exact ⟨fc1 + 1, by simp only [evalAirInsts, hop, hmv, evalAirFn, hcf, hblks, hbind, hfc1]⟩
                                              · obtain ⟨fc1, hfc1⟩ := hCB (.ret [rv] st.trace) 0
                                                  (fun _ _ _ _ _ hlt => by omega) (fun _ _ _ _ _ _ _ _ hmem => by simp at hmem) (hctR 0)
                                                obtain ⟨_, hRB⟩ := (hTreeCont e t' ht' rv hve hfe).1 onCall onCut hCm hCutM
                                                cases (hRB o f2 hC hK ht2); rename_i fn1 hfn1; let fm := Nat.max fc1 fn1
                                                have hfcM := (evalAir_mono_aux fc1).1 mod cf cb0.insts cb0.term cenv0 st (.ret [rv] st.trace) fm (Nat.le_max_left _ _) hfc1
                                                have hfnM := (evalAir_mono_aux fn1).1 mod fn rest term (envSet env ins.dst rv) st o fm (Nat.le_max_right _ _) hfn1
                                                exact ⟨fm + 1, by simp only [evalAirInsts, hop, hmv, evalAirFn, hcf, hblks, hbind, hfcM]; exact hfnM⟩
                                          · have hBS := (bindSymTree_sound (evalAirFn mod) (fun _ _ _ _ => .done .ub) slots effEnv nextEff st ctree _ tree hPureC hsym).2.2
                                            exact hBS (fun e t' ⟨rv, hve⟩ hfe ht' => (hTreeCont e t' ht' rv hve hfe).2)
          | callRt sym args =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases ha : symLookupList m args with
              | none => simp [ha] at hsym | some eargs =>
                  simp only [ha] at hsym; by_cases hRtLen : sym = "rt_b_len"
                  . subst hRtLen; cases eargs with
                    | nil =>
                        cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                        | none => simp [hcont] at hsym | some cont =>
                            simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                            obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args [] ha
                            have hNil : argVals = [] := by simp [List.mapM_nil] at hme; exact hme
                            subst hNil; let rv := rtCallStepVal "rt_b_len" [] st.rtSeq
                            obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                              (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                              (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                            refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                            obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                            exact ⟨fun o f1 hC hK h1 => by
                                     obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep] using h1)
                                     exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                   fun o f2 hC hK h2 => by
                                     simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                                     exact ⟨f1, by simp only [evalAirInsts, hop, hmv, evalRtCallStep]; exact hf1⟩⟩
                    | cons es etl =>
                        cases etl with
                        | cons es2 etl2 =>
                            cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                            | none => simp [hcont] at hsym | some cont =>
                                simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                                obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args (es :: es2 :: etl2) ha
                                have hLen2 : ∀ v, argVals ≠ [v] := by
                                  intro v heq
                                  have hlen := list_mapM_len (evalSym slots effEnv) (es :: es2 :: etl2) argVals hme
                                  rw [heq] at hlen; simp at hlen
                                let rv := rtCallStepVal "rt_b_len" argVals st.rtSeq
                                obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                  (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                  (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                have hStep : ∀ f, evalAirInsts mod fn (ins :: rest) term env st f =
                                    evalAirInsts mod fn rest term (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 } f := by
                                  intro f; simp only [evalAirInsts, hop, hmv, evalRtCallStep_non1 "rt_b_len" argVals st hLen2]; rfl
                                exact ⟨fun o f1 hC hK h1 => by
                                         obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by rw [← hStep]; exact h1)
                                         exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                       fun o f2 hC hK h2 => by
                                         simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                                         exact ⟨f1, by rw [hStep]; exact hf1⟩⟩
                        | nil =>
                            obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args [es] ha
                            have ⟨vs, hvs, havs⟩ : ∃ vs, evalSym slots effEnv es = some vs ∧ argVals = [vs] := by
                              simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Option.pure_def] at hme
                              cases h1 : evalSym slots effEnv es with
                              | none => simp [h1] at hme
                              | some w => simp [h1] at hme; exact ⟨w, rfl, hme.symm⟩
                            subst havs
                            let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd es (.const 7)) (.const 2)
                            let addr := normBinFacts facts .add es (.const 6)
                            let vLen := normBinFacts facts .shl (.eff nextEff) (.const 3)
                            have hCondEv : evalSym slots effEnv cond = some (tvEq64 (tvAnd64 vs 7) 2) :=
                              evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const 2) (tvAnd64 vs 7) 2
                                (evalSym_normBinFacts slots effEnv facts hfa .bitAnd es (.const 7) vs 7 hvs rfl) rfl
                            have hAddrEv : evalSym slots effEnv addr = some (vs + 6) := by
                              simpa [evalPureBin, tvAdd64] using evalSym_normBinFacts slots effEnv facts hfa .add es (.const 6) vs 6 hvs rfl
                            have hCondIff : (tvEq64 (tvAnd64 vs 7) 2 != 0) = (tvAnd64 vs 7 == 2) := by
                              simp only [tvEq64]; cases (tvAnd64 vs 7 == 2) <;> decide
                            have hVLenFr : FreshEffs (nextEff + 1) vLen :=
                              normBinFacts_fresh (nextEff + 1) facts .shl (.eff nextEff) (.const 3) (Nat.lt_succ_self nextEff) trivial
                            have hLoadAgrees : let lv := memReadBytes st.mem (vs + 6) 8
                                let rv := tvShl64 lv 3
                                let effEnv' := fun i => if i == nextEff then some lv else effEnv i
                                SymAgrees slots effEnv' (m.insert ins.dst vLen) (envSet env ins.dst rv) := by
                              intro lv rv effEnv' v ev hv; rw [NatMap.find?_insert] at hv
                              cases hveq : (v == ins.dst)
                              · simp only [hveq, Bool.false_eq_true, ↓reduceIte] at hv
                                obtain ⟨w, hw1, hw2⟩ := hag v ev hv
                                exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv nextEff lv ev (hfr v ev hv)]; exact hw1,
                                  by simpa [envSet, hveq] using hw2⟩
                              · simp only [hveq, ↓reduceIte, Option.some.injEq] at hv; subst hv
                                refine ⟨rv, ?_, by simp [envSet, hveq]⟩
                                simpa [vLen, rv, evalPureBin] using
                                  evalSym_normBinFacts slots effEnv' facts (low3Facts_stepEff slots effEnv facts nextEff lv hfa hff)
                                    .shl (.eff nextEff) (.const 3) lv 3 (by simp [effEnv', evalSym]) rfl
                            simp only at hsym; cases hCond : cond with
                            | const cv =>
                                by_cases hcv1 : cv = 1
                                . subst hcv1; have hTag : (tvAnd64 vs 7 == 2) = true := by
                                    rw [hCond] at hCondEv; simp only [evalSym, Option.some.injEq] at hCondEv
                                    rw [← hCondIff, ← hCondEv]; decide
                                  have hsym1 : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst vLen) facts (nextEff + 1) rest term).map (.eff (.load addr 8)) = some tree := by
                                    dsimp only [cond] at hCond; rw [hCond] at hsym; exact hsym
                                  cases hcL : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst vLen) facts (nextEff + 1) rest term with
                                  | none => simp [hcL] at hsym1 | some cL =>
                                      simp only [hcL, Option.map_some, Option.some.injEq] at hsym1; subst hsym1
                                      let lv := memReadBytes st.mem (vs + 6) 8; let rv := tvShl64 lv 3
                                      obtain ⟨hsub, _⟩ := ih _ _ _ term cL slots (fun i => if i == nextEff then some lv else effEnv i)
                                        (envSet env ins.dst rv) st hLoadAgrees
                                        (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst vLen hVLenFr)
                                        (low3Facts_stepEff slots effEnv facts nextEff lv hfa hff)
                                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcL
                                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                      obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                      exact ⟨fun o f1 hC hK h1 => by
                                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1)
                                               exact ⟨f2, by simp only [evalSymTree, hAddrEv]; exact hf2⟩,
                                             fun o f2 hC hK h2 => by
                                               simp only [evalSymTree, hAddrEv] at h2
                                               obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                               exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩
                                · by_cases hcv0 : cv = 0
                                  . subst hcv0; have hTag : (tvAnd64 vs 7 == 2) = false := by
                                      rw [hCond] at hCondEv; simp only [evalSym, Option.some.injEq] at hCondEv
                                      rw [← hCondIff, ← hCondEv]; decide
                                    have hsym0 : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.eff (.callRt "rt_b_len" [es])) = some tree := by
                                      dsimp only [cond] at hCond; rw [hCond] at hsym; exact hsym
                                    cases hcR : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                                    | none => simp [hcR] at hsym0 | some cR =>
                                        simp only [hcR, Option.map_some, Option.some.injEq] at hsym0; subst hsym0
                                        let rv := rtCallStepVal "rt_b_len" [vs] st.rtSeq
                                        obtain ⟨hsub, _⟩ := ih _ _ _ term cR slots (fun i => if i == nextEff then some rv else effEnv i)
                                          (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                          (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcR
                                        refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                        obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                        exact ⟨fun o f1 hC hK h1 => by
                                                 obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1)
                                                 exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                               fun o f2 hC hK h2 => by
                                                 simp only [evalSymTree, hme] at h2
                                                 obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                 exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩
                                  · exfalso
                                    rw [hCond] at hCondEv; simp only [evalSym, Option.some.injEq, tvEq64] at hCondEv
                                    by_cases hte : tvAnd64 vs 7 = 2
                                    · simp [hte] at hCondEv; exact hcv1 hCondEv
                                    · simp [hte] at hCondEv; exact hcv0 hCondEv
                            | _ =>
                                have hsymIte : (match symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst vLen) facts (nextEff + 1) rest term,
                                                      symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                                                | some cL, some cR => some (normIte cond (.eff (.load addr 8) cL) (.eff (.callRt "rt_b_len" [es]) cR))
                                                | _, _ => none) = some tree := by
                                  simpa [cond, addr, vLen, hCond] using hsym
                                cases hcL : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst vLen) facts (nextEff + 1) rest term with
                                | none => simp [hcL] at hsymIte | some cL =>
                                    cases hcR : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                                    | none => simp [hcL, hcR] at hsymIte | some cR =>
                                        simp only [hcL, hcR, Option.some.injEq] at hsymIte; subst hsymIte
                                        refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => ?_⟩
                                        · cases hTag : (tvAnd64 vs 7 == 2)
                                          · have hCz : (tvEq64 (tvAnd64 vs 7) 2 != 0) = false := by rw [hCondIff]; exact hTag
                                            let rv := rtCallStepVal "rt_b_len" [vs] st.rtSeq
                                            obtain ⟨hsub, _⟩ := ih _ _ _ term cR slots (fun i => if i == nextEff then some rv else effEnv i)
                                              (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                              (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcR
                                            obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                            exact ⟨fun o f1 hC hK h1 => by
                                                     obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1)
                                                     exact ⟨f2, by rw [evalSymTree_normIte (hc := hCondEv)]; simp only [evalSymTree, hCondEv, hCz, Bool.false_eq_true, ↓reduceIte, hme]; exact hf2⟩,
                                                   fun o f2 hC hK h2 => by
                                                     rw [evalSymTree_normIte (hc := hCondEv)] at h2; simp only [evalSymTree, hCondEv, hCz, Bool.false_eq_true, ↓reduceIte, hme] at h2
                                                     obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                     exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩
                                          · have hCnz : (tvEq64 (tvAnd64 vs 7) 2 != 0) = true := by rw [hCondIff]; exact hTag
                                            let lv := memReadBytes st.mem (vs + 6) 8; let rv := tvShl64 lv 3
                                            obtain ⟨hsub, _⟩ := ih _ _ _ term cL slots (fun i => if i == nextEff then some lv else effEnv i)
                                              (envSet env ins.dst rv) st hLoadAgrees
                                              (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst vLen hVLenFr)
                                              (low3Facts_stepEff slots effEnv facts nextEff lv hfa hff)
                                              (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcL
                                            obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                            exact ⟨fun o f1 hC hK h1 => by
                                                     obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1)
                                                     exact ⟨f2, by rw [evalSymTree_normIte (hc := hCondEv)]; simp only [evalSymTree, hCondEv, hCnz, ↓reduceIte, hAddrEv]; exact hf2⟩,
                                                   fun o f2 hC hK h2 => by
                                                     rw [evalSymTree_normIte (hc := hCondEv)] at h2; simp only [evalSymTree, hCondEv, hCnz, ↓reduceIte, hAddrEv] at h2
                                                     obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                     exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩
                                        . exfalso; rw [hCond] at hbi; simp only [normIte] at hbi; try split at hbi
                                          all_goals try split at hbi
                                          all_goals simp [bindSymTree] at hbi
                  · by_cases hRtClz : sym = "rt_b_i64_clz"
                    . subst hRtClz; cases eargs with
                      | nil =>
                          cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                          | none => simp [hcont] at hsym | some cont =>
                              simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                              obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args [] ha
                              have hNil : argVals = [] := by simp [List.mapM_nil] at hme; exact hme
                              subst hNil; let rv := rtCallStepVal "rt_b_i64_clz" [] st.rtSeq
                              obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                              refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                              obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                              exact ⟨fun o f1 hC hK h1 => by
                                       obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep] using h1)
                                       exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                     fun o f2 hC hK h2 => by
                                       simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                                       exact ⟨f1, by simp only [evalAirInsts, hop, hmv, evalRtCallStep]; exact hf1⟩⟩
                      | cons es etl =>
                          cases etl with
                          | cons es2 etl2 =>
                              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                              | none => simp [hcont] at hsym | some cont =>
                                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                                  obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args (es :: es2 :: etl2) ha
                                  have hLen2 : ∀ v, argVals ≠ [v] := by
                                    intro v heq
                                    have hlen := list_mapM_len (evalSym slots effEnv) (es :: es2 :: etl2) argVals hme
                                    rw [heq] at hlen; simp at hlen
                                  let rv := rtCallStepVal "rt_b_i64_clz" argVals st.rtSeq
                                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                    (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                    (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                  obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                  have hStep : ∀ f, evalAirInsts mod fn (ins :: rest) term env st f =
                                      evalAirInsts mod fn rest term (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 } f := by
                                    intro f; simp only [evalAirInsts, hop, hmv, evalRtCallStep_non1 "rt_b_i64_clz" argVals st hLen2]; rfl
                                  exact ⟨fun o f1 hC hK h1 => by
                                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by rw [← hStep]; exact h1)
                                           exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                         fun o f2 hC hK h2 => by
                                           simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                                           exact ⟨f1, by rw [hStep]; exact hf1⟩⟩
                          | nil =>
                              obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args [es] ha
                              have ⟨vs, hvs, havs⟩ : ∃ vs, evalSym slots effEnv es = some vs ∧ argVals = [vs] := by
                                simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Option.pure_def] at hme
                                cases h1 : evalSym slots effEnv es with
                                | none => simp [h1] at hme
                                | some w => simp [h1] at hme; exact ⟨w, rfl, hme.symm⟩
                              subst havs
                              let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd es (.const 7)) (.const 0)
                              let vClz := normBinFacts facts .shl (normUn .clz (normBinFacts facts .shrS es (.const 3))) (.const 3)
                              have hCondEv : evalSym slots effEnv cond = some (tvEq64 (tvAnd64 vs 7) 0) :=
                                evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const 0) (tvAnd64 vs 7) 0
                                  (evalSym_normBinFacts slots effEnv facts hfa .bitAnd es (.const 7) vs 7 hvs rfl) rfl
                              have hClzEv : evalSym slots effEnv vClz = some (tvShl64 (tvClz64 (tvShrS64 vs 3)) 3) := by
                                have hs3 := evalSym_normBinFacts slots effEnv facts hfa .shrS es (.const 3) vs 3 hvs rfl
                                have hcz := evalSym_normUn slots effEnv .clz _ (tvShrS64 vs 3) hs3
                                exact evalSym_normBinFacts slots effEnv facts hfa .shl _ (.const 3) (tvClz64 (tvShrS64 vs 3)) 3 hcz rfl
                              have hEsFr : FreshEffs nextEff es :=
                                symLookupList_fresh nextEff m hfr args [es] ha es (by simp)
                              have hCondFr : FreshEffs nextEff cond :=
                                normBinFacts_fresh nextEff facts .eq _ (.const 0)
                                  (normBinFacts_fresh nextEff facts .bitAnd es (.const 7) hEsFr trivial) trivial
                              have hClzFr : FreshEffs nextEff vClz :=
                                normBinFacts_fresh nextEff facts .shl
                                  (normUn .clz (normBinFacts facts .shrS es (.const 3))) (.const 3)
                                  (normUn_fresh nextEff .clz _ (normBinFacts_fresh nextEff facts .shrS es (.const 3) hEsFr trivial)) trivial
                              have hCondIff : (tvEq64 (tvAnd64 vs 7) 0 != 0) = (tvAnd64 vs 7 == 0) := by
                                simp only [tvEq64]; cases (tvAnd64 vs 7 == 0) <;> decide
                              have hNeLen : ("rt_b_i64_clz" == "rt_b_len") = false := by decide
                              simp only [hNeLen, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true] at hsym
                              by_cases hC1 : cond = .const 1
                              · have hTag : (tvAnd64 vs 7 == 0) = true := by
                                  rw [hC1] at hCondEv; simp only [evalSym, Option.some.injEq] at hCondEv
                                  rw [← hCondIff, ← hCondEv]; decide
                                have hsym1 : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst vClz) facts nextEff rest term = some tree := by
                                  dsimp only [cond] at hC1; rw [hC1] at hsym; exact hsym
                                obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv (envSet env ins.dst (tvShl64 (tvClz64 (tvShrS64 vs 3)) 3)) st
                                  (symAgrees_insert slots effEnv m env hag ins.dst vClz _ hClzEv)
                                  (mapFresh_insert nextEff m hfr ins.dst vClz hClzFr) hfa hff hsym1
                                exact ⟨fun onCall onCut hCm hCutM => by
                                  obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1),
                                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩, hdef⟩
                              · have hsymC : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.eff (.i64Clz es)) = some tree := by
                                  revert hsym; split
                                  · rename_i heq; exact False.elim (hC1 heq)
                                  · intro h; exact h
                                cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                                | none => simp [hcont] at hsymC | some cont =>
                                    simp only [hcont, Option.map_some, Option.some.injEq] at hsymC; subst hsymC
                                    cases hTag : (tvAnd64 vs 7 == 0) with
                                    | true =>
                                        let rv := tvShl64 (tvClz64 (tvShrS64 vs 3)) 3
                                        obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                          (envSet env ins.dst rv) st
                                          (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                        refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                        obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                        exact ⟨fun o f1 hC hK h1 => by
                                                 obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1)
                                                 exact ⟨f2, by simp only [evalSymTree, hvs, hTag, ite_true]; exact hf2⟩,
                                               fun o f2 hC hK h2 => by
                                                 simp only [evalSymTree, hvs, hTag, ite_true] at h2
                                                 obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                 exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩
                                    | false =>
                                        let rv := rtCallStepVal "rt_b_i64_clz" [vs] st.rtSeq
                                        obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                          (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                          (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                        refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                        obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                        exact ⟨fun o f1 hC hK h1 => by
                                                 obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using h1)
                                                 exact ⟨f2, by simp only [evalSymTree, hvs, hTag, Bool.false_eq_true, ite_false]; exact hf2⟩,
                                               fun o f2 hC hK h2 => by
                                                 simp only [evalSymTree, hvs, hTag, Bool.false_eq_true, ite_false] at h2
                                                 obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                 exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep, hTag] using hf1⟩⟩
                    · cases htv : tvecLenSubtag? sym with
                      | none =>
                          have hNotSp : isSpecialRtSym sym = false := by
                            simp only [isSpecialRtSym, htv, Option.isSome_none, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                            exact ⟨hRtLen, hRtClz⟩
                          have hsymD : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.eff (.callRt sym eargs)) = some tree := by
                            cases eargs with | nil => exact hsym | cons es etl =>
                                cases etl with | nil => simpa [hRtLen, hRtClz, htv] using hsym | cons _ _ => exact hsym
                          cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                          | none => simp [hcont] at hsymD | some cont =>
                              simp only [hcont, Option.map_some, Option.some.injEq] at hsymD; subst hsymD
                              obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args eargs ha
                              let rv := rtCallStepVal sym argVals st.rtSeq
                              obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                              refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                              obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                              exact ⟨fun o f1 hC hK h1 => by
                                       obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, evalRtCallStep_default sym argVals st hNotSp] using h1)
                                       exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                     fun o f2 hC hK h2 => by
                                       simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                                       exact ⟨f1, by simpa [evalAirInsts, hop, hmv, evalRtCallStep_default sym argVals st hNotSp] using hf1⟩⟩
                      | some stCode =>
                          cases eargs with
                          | nil =>
                              have hsymN : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.eff (.callRt sym [])) = some tree := hsym
                              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                              | none => simp [hcont] at hsymN | some cont =>
                                  simp only [hcont, Option.map_some, Option.some.injEq] at hsymN; subst hsymN
                                  obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args [] ha
                                  have hNil : argVals = [] := by simp [List.mapM_nil] at hme; exact hme
                                  subst hNil; let rv := rtCallStepVal sym [] st.rtSeq
                                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                    (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                    (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                  obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                  have hStep : ∀ f, evalAirInsts mod fn (ins :: rest) term env st f =
                                      evalAirInsts mod fn rest term (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 } f := by
                                    intro f; simp only [evalAirInsts, hop, hmv, evalRtCallStep_non1 sym [] st (fun _ h => by cases h)]; rfl
                                  exact ⟨fun o f1 hC hK h1 => by
                                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by rw [← hStep]; exact h1)
                                           exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                         fun o f2 hC hK h2 => by
                                           simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                                           exact ⟨f1, by rw [hStep]; exact hf1⟩⟩
                          | cons es etl =>
                              cases etl with
                              | cons es2 etl2 =>
                                  have hsym2 : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.eff (.callRt sym (es :: es2 :: etl2))) = some tree := hsym
                                  cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                                  | none => simp [hcont] at hsym2 | some cont =>
                                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym2; subst hsym2
                                      obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args (es :: es2 :: etl2) ha
                                      have hLen2 : ∀ v, argVals ≠ [v] := by
                                        intro v heq
                                        have hlen := list_mapM_len (evalSym slots effEnv) (es :: es2 :: etl2) argVals hme
                                        rw [heq] at hlen; simp at hlen
                                      let rv := rtCallStepVal sym argVals st.rtSeq
                                      obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                        (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                        (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                      obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                      have hStep : ∀ f, evalAirInsts mod fn (ins :: rest) term env st f =
                                          evalAirInsts mod fn rest term (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 } f := by
                                        intro f; simp only [evalAirInsts, hop, hmv, evalRtCallStep_non1 sym argVals st hLen2]; rfl
                                      exact ⟨fun o f1 hC hK h1 => by
                                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by rw [← hStep]; exact h1)
                                               exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                                             fun o f2 hC hK h2 => by
                                               simp only [evalSymTree, hme] at h2
                                               obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                               exact ⟨f1, by rw [hStep]; exact hf1⟩⟩
                              | nil =>
                                  have hsym1 : (symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term).map (.eff (.tvecLen sym es stCode)) = some tree := by
                                    simpa [hRtLen, hRtClz, htv] using hsym
                                  cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                                  | none => simp [hcont] at hsym1 | some cont =>
                                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym1; subst hsym1
                                      obtain ⟨argVals, hme, hmv⟩ := symLookupList_eval slots effEnv m env hag args [es] ha
                                      have ⟨vs, hvs, havs⟩ : ∃ vs, evalSym slots effEnv es = some vs ∧ argVals = [vs] := by
                                        simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, Option.pure_def] at hme
                                        cases h1 : evalSym slots effEnv es with
                                        | none => simp [h1] at hme
                                        | some w => simp [h1] at hme; exact ⟨w, rfl, hme.symm⟩
                                      subst havs; have hEvStep : evalRtCallStep sym [vs] st =
                                          if tvAnd64 vs 7 == 5 && tvAnd64 (memReadBytes st.mem (vs + (-5)) 8) 248 == Int64.ofNat stCode then
                                            (tvShl64 (memReadBytes st.mem (vs + 3) 8) 3, st)
                                          else (rtCallStepVal sym [vs] st.rtSeq, { st with rtSeq := st.rtSeq + 1 }) := by
                                        simp [evalRtCallStep, hRtLen, hRtClz, htv]
                                      cases hok : (tvAnd64 vs 7 == 5 && tvAnd64 (memReadBytes st.mem (vs + (-5)) 8) 248 == Int64.ofNat stCode) with
                                      | true =>
                                          let rv := tvShl64 (memReadBytes st.mem (vs + 3) 8) 3
                                          obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                            (envSet env ins.dst rv) st
                                            (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                          refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                          obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                          exact ⟨fun o f1 hC hK h1 => by
                                                   obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, hEvStep, hok] using h1)
                                                   exact ⟨f2, by simp only [evalSymTree, hvs, hok, ite_true]; exact hf2⟩,
                                                 fun o f2 hC hK h2 => by
                                                   simp only [evalSymTree, hvs, hok, ite_true] at h2
                                                   obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                   exact ⟨f1, by simpa [evalAirInsts, hop, hmv, hEvStep, hok] using hf1⟩⟩
                                      | false =>
                                          let rv := rtCallStepVal sym [vs] st.rtSeq
                                          obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                            (envSet env ins.dst rv) { st with rtSeq := st.rtSeq + 1 }
                                            (hS rv).1 (hS rv).2.1 (hS rv).2.2.1 (hS rv).2.2.2 hcont
                                          refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                                          obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                                          exact ⟨fun o f1 hC hK h1 => by
                                                   obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hmv, hEvStep, hok] using h1)
                                                   exact ⟨f2, by simp only [evalSymTree, hvs, hok, Bool.false_eq_true, ite_false]; exact hf2⟩,
                                                 fun o f2 hC hK h2 => by
                                                   simp only [evalSymTree, hvs, hok, Bool.false_eq_true, ite_false] at h2
                                                   obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                                                   exact ⟨f1, by simpa [evalAirInsts, hop, hmv, hEvStep, hok] using hf1⟩⟩
          | strByte s idx slen =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases hs : m.find? s <;> cases hi : m.find? idx <;> simp only [hs, hi] at hsym
              all_goals try contradiction
              rename_i es eidx; let ei := normBinFacts facts .shrS eidx (.const 3)
              let c1 := normBinFacts facts .ltU ei (.const slen); let ei2 := normBinFacts facts .add ei (.const slen)
              let c2 := normBinFacts facts .ltU ei2 (.const slen)
              let a1 := normBinFacts facts .add (normBinFacts facts .add es (.const 14)) (normBinFacts facts .mul ei (.const 1))
              let a2 := normBinFacts facts .add (normBinFacts facts .add es (.const 14)) (normBinFacts facts .mul ei2 (.const 1))
              let vRes := normBinFacts facts .shl (normUn .zext8 (.eff nextEff)) (.const 3)
              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst vRes) facts (nextEff + 1) rest term with
              | none => simp only [vRes] at hcont; simp only [hcont] at hsym; cases hsym | some cont =>
                  simp only [vRes] at hcont; simp only [hcont, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vs, hse, hsv⟩ := hag s es hs
                  obtain ⟨vidx, hidxe, hidxv⟩ := hag idx eidx hi
                  have hei : evalSym slots effEnv ei = some (tvShrS64 vidx 3) :=
                    evalSym_normBinFacts slots effEnv facts hfa .shrS eidx (.const 3) vidx 3 hidxe rfl
                  have hc1 : evalSym slots effEnv c1 = some (tvLtU64 (tvShrS64 vidx 3) slen) :=
                    evalSym_normBinFacts slots effEnv facts hfa .ltU ei (.const slen) (tvShrS64 vidx 3) slen hei rfl
                  have hei2 : evalSym slots effEnv ei2 = some (tvShrS64 vidx 3 + slen) :=
                    evalSym_normBinFacts slots effEnv facts hfa .add ei (.const slen) (tvShrS64 vidx 3) slen hei rfl
                  have hc2 : evalSym slots effEnv c2 = some (tvLtU64 (tvShrS64 vidx 3 + slen) slen) :=
                    evalSym_normBinFacts slots effEnv facts hfa .ltU ei2 (.const slen) (tvShrS64 vidx 3 + slen) slen hei2 rfl
                  have ha1 : evalSym slots effEnv a1 = some (vs + 14 + tvShrS64 vidx 3) := by
                    have h := evalSym_normBinFacts slots effEnv facts hfa .add _ _ (vs + 14) (tvMul64 (tvShrS64 vidx 3) 1)
                      (evalSym_normBinFacts slots effEnv facts hfa .add es (.const 14) vs 14 hse rfl)
                      (evalSym_normBinFacts slots effEnv facts hfa .mul ei (.const 1) (tvShrS64 vidx 3) 1 hei rfl)
                    simpa [evalPureBin, tvAdd64, tvMul64, Int64.mul_one] using h
                  have ha2 : evalSym slots effEnv a2 = some (vs + 14 + (tvShrS64 vidx 3 + slen)) := by
                    have h := evalSym_normBinFacts slots effEnv facts hfa .add _ _ (vs + 14) (tvMul64 (tvShrS64 vidx 3 + slen) 1)
                      (evalSym_normBinFacts slots effEnv facts hfa .add es (.const 14) vs 14 hse rfl)
                      (evalSym_normBinFacts slots effEnv facts hfa .mul ei2 (.const 1) (tvShrS64 vidx 3 + slen) 1 hei2 rfl)
                    simpa [evalPureBin, tvAdd64, tvMul64, Int64.mul_one] using h
                  have hvResFr : FreshEffs (nextEff + 1) vRes :=
                    normBinFacts_fresh (nextEff + 1) facts .shl _ (.const 3) (normUn_fresh (nextEff + 1) .zext8 (.eff nextEff) (Nat.lt_succ_self nextEff)) trivial
                  have hMkCont : ∀ (bval : Int64),
                      let rv := tvShl64 (tvZext8 bval) 3
                      let effEnv' := fun i => if i == nextEff then some bval else effEnv i
                      SymAgrees slots effEnv' (m.insert ins.dst vRes) (envSet env ins.dst rv) := by
                    intro bval rv effEnv' v e' hf; rw [NatMap.find?_insert] at hf
                    by_cases hvd : v == ins.dst
                    . simp [hvd] at hf; subst hf; refine (.intro rv (.intro ?_ (by simp [envSet, hvd])))
                      have hfa' := low3Facts_stepEff slots effEnv facts nextEff bval hfa hff
                      have hz : evalSym slots effEnv' (normUn .zext8 (.eff nextEff)) = some (tvZext8 bval) :=
                        evalSym_normUn slots effEnv' .zext8 (.eff nextEff) bval (by simp [effEnv', evalSym])
                      exact evalSym_normBinFacts slots effEnv' facts hfa' .shl _ (.const 3) (tvZext8 bval) 3 hz rfl
                    · simp [hvd] at hf; obtain ⟨w, hw1, hw2⟩ := hag v e' hf
                      exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv nextEff bval e' (hfr v e' hf)]; exact hw1, by simp [envSet, hvd, hw2]⟩
                  cases hlt1 : (decide ((tvShrS64 vidx 3).toUInt64 < slen.toUInt64)) with
                  | true =>
                      have hlt1p : (tvShrS64 vidx 3).toUInt64 < slen.toUInt64 := of_decide_eq_true hlt1
                      have hc1nz : (tvLtU64 (tvShrS64 vidx 3) slen != 0) = true := by simp [tvLtU64, hlt1p]
                      let bval := memReadBytes st.mem (vs + 14 + tvShrS64 vidx 3) 1
                      obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some bval else effEnv i)
                        (envSet env ins.dst (tvShl64 (tvZext8 bval) 3)) st (hMkCont bval)
                        (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst vRes hvResFr)
                        (low3Facts_stepEff slots effEnv facts nextEff bval hfa hff)
                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont
                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun ct hbi =>
                        pureTreeDef_of_normIte_taken hc1 (by simp only [hc1nz, ite_true]; intro _ hbi'; simp [bindSymTree] at hbi') ct hbi⟩
                      cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                      . intro o f1 hC hK h1; simp only [evalAirInsts, hop, hsv, hidxv, hlt1p, ite_true] at h1
                        cases (hF o f1 hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                        rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c1 _ hc1]
                        simp only [evalSymTree, hc1, hc1nz, ite_true]
                        change (match evalSym slots effEnv a1 with | some va => _ | none => _) = _; rw [ha1]; exact hf2
                      . intro o f2 hC hK h2; rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c1 _ hc1] at h2
                        simp only [evalSymTree, hc1, hc1nz, ite_true] at h2
                        change (match evalSym slots effEnv a1 with | some va => _ | none => _) = _ at h2; rw [ha1] at h2
                        obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                        exact ⟨f1, by simp only [evalAirInsts, hop, hsv, hidxv, hlt1p, ite_true]; exact hf1⟩
                  | false =>
                      have hlt1n : ¬ ((tvShrS64 vidx 3).toUInt64 < slen.toUInt64) := of_decide_eq_false hlt1
                      have hc1nz : (tvLtU64 (tvShrS64 vidx 3) slen != 0) = false := by simp [tvLtU64, hlt1n]
                      cases hlt2 : (decide ((tvShrS64 vidx 3 + slen).toUInt64 < slen.toUInt64)) with
                      | true =>
                          have hlt2p : (tvShrS64 vidx 3 + slen).toUInt64 < slen.toUInt64 := of_decide_eq_true hlt2
                          have hc2nz : (tvLtU64 (tvShrS64 vidx 3 + slen) slen != 0) = true := by
                            simp only [tvLtU64, hlt2p, ite_true]; decide
                          let bval := memReadBytes st.mem (vs + 14 + (tvShrS64 vidx 3 + slen)) 1
                          obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some bval else effEnv i)
                            (envSet env ins.dst (tvShl64 (tvZext8 bval) 3)) st (hMkCont bval)
                            (mapFresh_insert (nextEff + 1) m (mapFresh_mono (Nat.le_succ nextEff) hfr) ins.dst vRes hvResFr)
                            (low3Facts_stepEff slots effEnv facts nextEff bval hfa hff)
                            (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont
                          refine ⟨fun onCall onCut hCm hCutM => ?_, fun ct hbi =>
                            pureTreeDef_of_normIte_taken hc1 (by
                              simp only [hc1nz, Bool.false_eq_true, ite_false]
                              exact fun ct2 hbi2 => pureTreeDef_of_normIte_taken hc2
                                (by simp only [hc2nz, ite_true]; intro _ hbi3; simp [bindSymTree] at hbi3) ct2 hbi2) ct hbi⟩
                          cases (hsub onCall onCut hCm hCutM); rename_i hF hB; refine (.intro ?_ ?_)
                          · intro o f1 hC hK h1
                            simp only [evalAirInsts, hop, hsv, hidxv, hlt1n, ite_false, hlt2p, ite_true] at h1
                            cases (hF o f1 hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c1 _ hc1]
                            simp only [evalSymTree, hc1, hc1nz, Bool.false_eq_true, ite_false]
                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c2 _ hc2]
                            simp only [evalSymTree, hc2, hc2nz, ite_true]
                            change (match evalSym slots effEnv a2 with | some va => _ | none => _) = _
                            rw [ha2]; exact hf2
                          · intro o f2 hC hK h2
                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c1 _ hc1] at h2
                            simp only [evalSymTree, hc1, hc1nz, Bool.false_eq_true, ite_false] at h2
                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c2 _ hc2] at h2
                            simp only [evalSymTree, hc2, hc2nz, ite_true] at h2
                            change (match evalSym slots effEnv a2 with | some va => _ | none => _) = _ at h2
                            rw [ha2] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                            exact ⟨f1, by simp only [evalAirInsts, hop, hsv, hidxv, hlt1n, ite_false, hlt2p, ite_true]; exact hf1⟩
                      | false =>
                          have hlt2n : ¬ ((tvShrS64 vidx 3 + slen).toUInt64 < slen.toUInt64) := of_decide_eq_false hlt2
                          have hc2nz : (tvLtU64 (tvShrS64 vidx 3 + slen) slen != 0) = false := by
                            simp only [tvLtU64, hlt2n, ite_false]; decide
                          refine ⟨fun onCall onCut _ _ => ⟨?_, ?_⟩, fun ct hbi =>
                            pureTreeDef_of_normIte_taken hc1 (by
                              simp only [hc1nz, Bool.false_eq_true, ite_false]
                              exact fun ct2 hbi2 => pureTreeDef_of_normIte_taken hc2
                                (by simp only [hc2nz, Bool.false_eq_true, ite_false]; intro _ _; trivial) ct2 hbi2) ct hbi⟩
                          . intro o f1 _ _ h1; simp only [evalAirInsts, hop, hsv, hidxv, hlt1n, hlt2n, ite_false] at h1
                            refine (.intro 0 ?_); rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c1 _ hc1]
                            simp only [evalSymTree, hc1, hc1nz, Bool.false_eq_true, ite_false]
                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c2 _ hc2]
                            simp only [evalSymTree, hc2, hc2nz, Bool.false_eq_true, ite_false]; exact h1
                          . intro o f2 _ _ h2; rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c1 _ hc1] at h2
                            simp only [evalSymTree, hc1, hc1nz, Bool.false_eq_true, ite_false] at h2
                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv c2 _ hc2] at h2
                            simp only [evalSymTree, hc2, hc2nz, Bool.false_eq_true, ite_false] at h2
                            exact ⟨0, by simp only [evalAirInsts, hop, hsv, hidxv, hlt1n, hlt2n, ite_false]; exact h2⟩
          | printI64 v =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases hv : m.find? v with
              | none => simp [hv] at hsym | some ev =>
                  simp only [hv] at hsym
                  cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨vv, hve, hvv⟩ := hag v ev hv
                      obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some vv else effEnv i)
                        (envSet env ins.dst vv) { st with trace := st.trace ++ [vv] }
                        (hS vv).1 (hS vv).2.1 (hS vv).2.2.1 (hS vv).2.2.2 hcont
                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                      obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hvv] using h1)
                               exact ⟨f2, by simp only [evalSymTree, hve]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, hve] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalAirInsts, hop, hvv]; exact hf1⟩⟩
          | allocFresh sz =>
              simp only [hop, symExecAirInstsAux_eq] at hsym; cases hs : m.find? sz with
              | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym
                  cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨vs, hse, hsv⟩ := hag sz es hs
                      let ptr := st.nextAlloc; let nxt := ptr + (if vs.toInt > 0 then vs else 8)
                      obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some ptr else effEnv i)
                        (envSet env ins.dst ptr) { st with nextAlloc := nxt }
                        (hS ptr).1 (hS ptr).2.1 (hS ptr).2.2.1 (hS ptr).2.2.2 hcont
                      refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                      obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hsv] using h1)
                               exact ⟨f2, by simp only [evalSymTree, hse]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, hse] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalAirInsts, hop, hsv]; exact hf1⟩⟩
          | reuseInPlace buf sz =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              cases hb : m.find? buf <;> cases hs : m.find? sz <;> simp only [hb, hs] at hsym
              all_goals try contradiction
              rename_i eb es
              cases hcont : symExecAirTree mod fn cuts inlineFns (depth + 1) (m.insert ins.dst (.eff nextEff)) facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vb, hbe, hbv⟩ := hag buf eb hb
                  obtain ⟨hsub, _⟩ := ih _ _ _ term cont slots (fun i => if i == nextEff then some vb else effEnv i)
                    (envSet env ins.dst vb) st
                    (hS vb).1 (hS vb).2.1 (hS vb).2.2.1 (hS vb).2.2.2 hcont
                  refine ⟨fun onCall onCut hCm hCutM => ?_, fun _ hbi => by simp [bindSymTree] at hbi⟩
                  obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => by
                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalAirInsts, hop, hbv] using h1)
                           exact ⟨f2, by simp only [evalSymTree, hbe]; exact hf2⟩,
                         fun o f2 hC hK h2 => by
                           simp only [evalSymTree, hbe] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                           exact ⟨f1, by simp only [evalAirInsts, hop, hbv]; exact hf1⟩⟩
          | nop =>
              simp only [hop, symExecAirInstsAux_eq] at hsym
              obtain ⟨hsub, hdef⟩ := ih _ _ _ term tree slots effEnv env st hag hfr hfa hff hsym
              exact ⟨fun onCall onCut hCm hCutM => by
                obtain ⟨hF, hB⟩ := hsub onCall onCut hCm hCutM
                exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalAirInsts, hop] using h1),
                       fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalAirInsts, hop]; exact hf1⟩⟩, hdef⟩
          | callIndirect _ _ | rawPtrEq _ _ => simp only [hop] at hsym; contradiction
def evalAirCut (mod : AirMod) (fn : AirFn) (cid : BlockId) (argVals : List Int64) (st : AirState) (fuel : Nat) : EvalRes :=
  match findBlk? fn cid with
  | none => .done .ub
  | some b =>
      match envBindList emptyEnv b.params argVals with
      | none => .done .ub
      | some env' => evalAirInsts mod fn b.insts b.term env' st fuel

theorem evalAirCut_mono (mod : AirMod) (fn : AirFn) (cid : BlockId) (as : List Int64) (st : AirState)
    (o : Obs) (f1 f2 : Nat) (hle : f1 ≤ f2) (h : evalAirCut mod fn cid as st f1 = .done o) :
    evalAirCut mod fn cid as st f2 = .done o := by
  simp only [evalAirCut] at h ⊢
  cases hb : findBlk? fn cid <;> simp only [hb] at h ⊢
  · exact h
  · cases he : envBindList emptyEnv _ as <;> simp only [he] at h ⊢
    · exact h
    · exact (evalAir_mono_aux f1).1 mod fn _ _ _ st o f2 hle h

#print axioms evalPureBin_comm
#print axioms tvShl_eq_mul_pow2
#print axioms tvShl2_sub_eq_mul3
#print axioms tvShl3_add_eq_mul9
#print axioms tvShl0_id
#print axioms tvShrU0_id
#print axioms tvShrS0_id
#print axioms fixWord_tag_zero
#print axioms tvSar3_mul_shl3
#print axioms exprLow3Zero_sound
#print axioms evalSym_normBinFacts
#print axioms addCondFacts_sound
#print axioms evalSymTree_normIte
#print axioms evalSymTree_mono
#print axioms evalSymTree_sim
#print axioms evalAirCut_mono
#print axioms initSymMap_agrees_any
#print axioms symExprEq_eq
#print axioms symTreeEq_eq
#print axioms symExecAirTree_sound
#print axioms evalSym_setEff_irrel
#print axioms freshEffs_mono
#print axioms normUn_fresh
#print axioms mapFresh_insert
#print axioms mapFresh_mono
#print axioms normBinFacts_fresh
#print axioms symBindParams_len
#print axioms symBindParams_fresh
#print axioms symLookupList_fresh
#print axioms list_mapM_len
#print axioms low3Facts_stepEff
#print axioms addCondFacts_fresh
#print axioms evalSym_normUn
#print axioms evalSym_normSelect
#print axioms normSelect_fresh
#print axioms evalSym_normBin
#print axioms evalAirInsts_sym_eq
#print axioms initSymMap_fresh
#print axioms initSymMap_agrees
#print axioms evalAirInsts_empty_env_irrel
#print axioms envBindList_isSome_iff
#print axioms NatMap.find?_insert
#print axioms NatMap.find?_erase
#print axioms evalAir_mono_aux
#print axioms evalAirFn_mono
#print axioms airBehav_det
#print axioms obsRel_excludes_ub
#print axioms obsRel_trap_kind_eq
#print axioms obsRel_ret_not_diverge
#print axioms obsRel_diverge_not_ret
#print axioms obsRefines_trans
#print axioms legal_sched_exists
#print axioms checkExclusive_iff
#print axioms wasm_div_s_min_neg1_traps
#print axioms varsDistinct_cons
#print axioms buildAirBlkMap_find?
#print axioms buildAirFnMap_find?

end AlienTV
