-- Alien Runtime Soundness Proofs -- Kernel-Checked Lean 4.36.0 Formal Proofs
-- Self-contained using Lean 4 Init only: zero Mathlib, zero custom axioms, zero sorry / sorryAx.
--
-- Mechanically proves two core runtime subsystems of Alien:
--   Part A: 2-Generation Cheney Copying GC & Remembered-Set Write Barrier
--           (`rt_gc_copy`, `rt_gc_cheney`, `rt_gc_minor`, `rt_gc_major`, `rt_rem_slot`
--            in `src/xa_air_rt*.aln`)
--   Part B: Persistent 32-Way Bitmap-Indexed HAMT
--           (`rt_b_map_get`, `rt_b_map_put`, `rt_b_map_del`, `rt_b_map_merge`
--            in `src/xa_air_rt_w1_data.aln`)

namespace AlienGCHamtProofs

/-! ============================================================================
    Part A: 2-Generation Cheney Copying GC & Remembered-Set Write Barrier
    ============================================================================ -/

/-! ### A.1 Heap Model, Pointer Mapping, Reachability, and Heap Isomorphism -/

/-- Runtime heap value: either an unboxed immediate integer or a heap address pointer. -/
inductive GVal where
  | imm (n : Int)
  | ptr (a : Nat)
  deriving DecidableEq, Repr

/-- Heap-allocated object: cons cell, pointer vector, or raw byte payload (no pointers). -/
inductive GObj where
  | cons (a b : GVal)
  | vec (xs : List GVal)
  | raw (bytes : Nat)
  deriving DecidableEq, Repr

/-- Partial heap mapping addresses to heap objects. -/
abbrev GHeap := Nat → Option GObj

/-- Remap heap pointers inside a value using address map `σ`. -/
@[simp] def GVal.mapPtr (σ : Nat → Nat) : GVal → GVal
  | .imm n => .imm n
  | .ptr a => .ptr (σ a)

/-- Remap heap pointers inside an object using address map `σ`. -/
@[simp] def GObj.mapPtr (σ : Nat → Nat) : GObj → GObj
  | .cons a b => .cons (a.mapPtr σ) (b.mapPtr σ)
  | .vec xs   => .vec (xs.map (GVal.mapPtr σ))
  | .raw n    => .raw n

/-- Extract pointer address (if any) from a single value. -/
@[simp] def GVal.ptrs : GVal → List Nat
  | .imm _ => []
  | .ptr a => [a]

/-- Extract all pointer addresses from a list of values. -/
@[simp] def valsPtrs : List GVal → List Nat
  | [] => []
  | .imm _ :: xs => valsPtrs xs
  | .ptr a :: xs => a :: valsPtrs xs

/-- Extract all child pointer addresses from a heap object. -/
@[simp] def GObj.ptrs : GObj → List Nat
  | .cons a b => a.ptrs ++ b.ptrs
  | .vec xs   => valsPtrs xs
  | .raw _    => []
private theorem mem_valsPtrs_iff (xs : List GVal) (a : Nat) :
    a ∈ valsPtrs xs ↔ GVal.ptr a ∈ xs := by
  induction xs with
  | nil => simp
  | cons v vs ih => cases v with | imm n => simp [ih] | ptr b => simp only [valsPtrs, List.mem_cons, GVal.ptr.injEq, ih]
private theorem mem_valsPtrs_map (sg : Nat -> Nat) (xs : List GVal) (d : Nat) :
    Membership.mem (valsPtrs (xs.map (GVal.mapPtr sg))) d <-> exists c, Membership.mem (valsPtrs xs) c /\ sg c = d := by
  induction xs with
  | nil => simp | cons v vs ih =>
    cases v with
    | imm n => simp [ih] | ptr a =>
      simp only [List.map_cons, GVal.mapPtr, valsPtrs, List.mem_cons, ih]; constructor
      . intro h
        rcases h with rfl | ⟨c, hc, hσ⟩
        . exact .intro a (.intro (Or.inl rfl) rfl)
        · exact ⟨c, Or.inr hc, hσ⟩
      · rintro ⟨c, rfl | hc, rfl⟩
        (. exact Or.inl rfl); . exact Or.inr (.intro c (.intro hc rfl))
private theorem mem_objPtrs_map (sg : Nat -> Nat) (obj : GObj) (d : Nat) :
    Membership.mem ((obj.mapPtr sg).ptrs) d <-> exists c, Membership.mem obj.ptrs c /\ sg c = d := by
  cases obj with
  | cons a b => cases a <;> cases b <;> simp [eq_comm] | vec xs => exact mem_valsPtrs_map sg xs d
  | raw _ => simp
private theorem val_mapPtr_congr {sg1 sg2 : Nat -> Nat} (v : GVal)
    (h : forall c, Membership.mem v.ptrs c -> sg1 c = sg2 c) : v.mapPtr sg1 = v.mapPtr sg2 := by
  cases v with | imm _ => rfl | ptr a => simp [h a (by simp)]
private theorem vals_mapPtr_congr {sg1 sg2 : Nat -> Nat} (xs : List GVal)
    (h : forall c, Membership.mem (valsPtrs xs) c -> sg1 c = sg2 c) :
    xs.map (GVal.mapPtr sg1) = xs.map (GVal.mapPtr sg2) := by
  induction xs with
  | nil => rfl | cons v vs ih =>
    cases v with
    | imm _ => simp only [List.map_cons, GVal.mapPtr]; exact congrArg _ (ih h) | ptr a =>
      simp only [List.map_cons, GVal.mapPtr]; have ha : sg1 a = sg2 a := h a (by simp)
      have hvs : vs.map (GVal.mapPtr sg1) = vs.map (GVal.mapPtr sg2) := ih (fun c hc => h c (by simp [hc]))
      rw [ha, hvs]
private theorem obj_mapPtr_congr {sg1 sg2 : Nat -> Nat} (obj : GObj)
    (h : forall c, Membership.mem obj.ptrs c -> sg1 c = sg2 c) : obj.mapPtr sg1 = obj.mapPtr sg2 := by
  cases obj with
  | cons a b =>
    simp only [GObj.mapPtr]
    rw [val_mapPtr_congr a (fun c hc => h c (List.mem_append_left _ hc)),
        val_mapPtr_congr b (fun c hc => h c (List.mem_append_right _ hc))]
  | vec xs => simp only [GObj.mapPtr]; exact congrArg GObj.vec (vals_mapPtr_congr xs h) | raw _ => rfl

/-- Inductive reachability from root addresses through `cons`/`vec` child pointers. -/
inductive Reachable (H : GHeap) (roots : List Nat) : Nat → Prop where
  | root {a : Nat} : a ∈ roots → Reachable H roots a
  | step {a b : Nat} {obj : GObj} :
      Reachable H roots a →
      H a = some obj →
      b ∈ obj.ptrs →
      Reachable H roots b

/-- Graph isomorphism between heaps `H₁` and `H₂` on the live/reachable subgraph `P`:
    `σ` is injective on `P`, and every live object at `a` in `H₁` appears remapped at `σ a` in `H₂`. -/
def HeapIso (P : Nat → Prop) (σ : Nat → Nat) (H₁ H₂ : GHeap) : Prop :=
  (∀ a₁ a₂, P a₁ → P a₂ → σ a₁ = σ a₂ → a₁ = a₂) ∧
  (∀ a obj, P a → H₁ a = some obj → H₂ (σ a) = some (obj.mapPtr σ))

/-- A heap is closed if every pointer stored inside an allocated object targets an allocated object. -/
def HeapClosed (H : GHeap) : Prop :=
  ∀ a obj, H a = some obj → ∀ c ∈ obj.ptrs, ∃ o, H c = some o

/-- All root pointers target allocated objects in `H`. -/
def RootsValid (H : GHeap) (roots : List Nat) : Prop :=
  ∀ r ∈ roots, ∃ obj, H r = some obj

/-- A heap is finite with domain strictly bounded by `N`. -/
def HeapFinite (H : GHeap) (N : Nat) : Prop :=
  ∀ a, H a ≠ none → a < N

/-! ### A.2 Cheney Copying GC State & Operations -/

/-- Cheney copying GC state: forwarding table, bump-allocated to-space, and scan cursor. -/
structure CheneyState where
  fwd     : List (Nat × Nat)
  toHeap  : List GObj
  scanIdx : Nat
  deriving Repr

/-- Initial empty Cheney state. -/
@[simp] def CheneyState.empty : CheneyState :=
  { fwd := [], toHeap := [], scanIdx := 0 }

/-- View to-space array as a `GHeap`. -/
@[simp] def toSpaceHeap (toHeap : List GObj) : GHeap :=
  fun b => toHeap[b]?

/-- Lookup a from-space address in the forwarding association list. -/
def fwdLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (a', b') :: rest, a => if a' = a then some b' else fwdLookup rest a

/-- Totalized forwarding map (identity on unforwarded addresses). -/
@[simp] def fwdMap (fwd : List (Nat × Nat)) (a : Nat) : Nat :=
  (fwdLookup fwd a).getD a

/-- Copy/forward a single from-space pointer (models `rt_gc_copy`):
    returns existing to-space address if already forwarded; otherwise bump-allocates
    at `toHeap.length`, records forwarding entry, and appends object to `toHeap`. -/
def copyPtr (fromH : GHeap) (st : CheneyState) (a : Nat) : Nat × CheneyState :=
  match fwdLookup st.fwd a with
  | some b => (b, st)
  | none =>
      match fromH a with
      | some obj =>
          let nextFree := st.toHeap.length
          (nextFree, { fwd := (a, nextFree) :: st.fwd,
                       toHeap := st.toHeap ++ [obj],
                       scanIdx := st.scanIdx })
      | none => (a, st)

/-- Forward pointers inside a `GVal`. -/
def copyVal (fromH : GHeap) (st : CheneyState) : GVal → GVal × CheneyState
  | .imm n => (.imm n, st)
  | .ptr a =>
      let (b, st') := copyPtr fromH st a
      (.ptr b, st')

/-- Forward pointers inside a list of `GVal`s. -/
def copyValList (fromH : GHeap) (st : CheneyState) : List GVal → List GVal × CheneyState
  | [] => ([], st)
  | v :: vs =>
      let (v', st₁) := copyVal fromH st v
      let (vs', st₂) := copyValList fromH st₁ vs
      (v' :: vs', st₂)

/-- Forward child pointers of a `GObj`. -/
def copyObj (fromH : GHeap) (st : CheneyState) : GObj → GObj × CheneyState
  | .cons a b =>
      let (a', st₁) := copyVal fromH st a
      let (b', st₂) := copyVal fromH st₁ b
      (.cons a' b', st₂)
  | .vec xs =>
      let (xs', st') := copyValList fromH st xs
      (.vec xs', st')
  | .raw n => (.raw n, st)

/-- Forward all root addresses. -/
def copyRoots (fromH : GHeap) (st : CheneyState) : List Nat → List Nat × CheneyState
  | [] => ([], st)
  | r :: rs =>
      let (r', st₁) := copyPtr fromH st r
      let (rs', st₂) := copyRoots fromH st₁ rs
      (r' :: rs', st₂)

/-- One Cheney scan step: scan `toHeap[scanIdx]`, forward its child pointers,
    update `toHeap[scanIdx]` in place, and advance `scanIdx` (models `rt_gc_cheney`). -/
def cheneyStep (fromH : GHeap) (st : CheneyState) : CheneyState :=
  match st.toHeap[st.scanIdx]? with
  | none => st
  | some obj =>
      let (obj', st₁) := copyObj fromH st obj
      { fwd := st₁.fwd,
        toHeap := st₁.toHeap.set st.scanIdx obj',
        scanIdx := st.scanIdx + 1 }

/-- Cheney scan loop iterating until `scanIdx = toHeap.length` (bounded by `fuel`). -/
def cheneyScan (fromH : GHeap) : Nat → CheneyState → CheneyState
  | 0, st => st
  | fuel + 1, st =>
      if st.scanIdx < st.toHeap.length then
        cheneyScan fromH fuel (cheneyStep fromH st)
      else
        st

/-- Complete Cheney copying GC from `roots`. -/
def cheneyGC (fromH : GHeap) (roots : List Nat) (fuel : Nat) : List Nat × CheneyState :=
  let (roots', st₀) := copyRoots fromH CheneyState.empty roots
  (roots', cheneyScan fromH fuel st₀)

/-! ### A.3 Cheney GC Invariants & Soundness Theorems -/

/-- Well-formedness invariant of Cheney copying GC at every intermediate and final state:
    - `scanIdx ≤ toHeap.length`
    - `fwd` is a bijection between forwarded from-space addresses and `{0, ..., toHeap.length - 1}`
    - Every already-scanned slot `b < scanIdx` contains the remapped object and all its children are forwarded
    - Every unscanned slot `scanIdx ≤ b < toHeap.length` contains the exact original from-space object. -/
structure CheneyWF (fromH : GHeap) (st : CheneyState) : Prop where
  scanLe : st.scanIdx ≤ st.toHeap.length
  fwdLen : st.fwd.length = st.toHeap.length
  fwdBounds : ∀ a b, (a, b) ∈ st.fwd → b < st.toHeap.length
  fwdLookupEq : ∀ a b, (a, b) ∈ st.fwd → fwdLookup st.fwd a = some b
  fwdNoDupKeys : (st.fwd.map Prod.fst).Nodup
  fwdInj : ∀ a₁ a₂ b, (a₁, b) ∈ st.fwd → (a₂, b) ∈ st.fwd → a₁ = a₂
  fwdSurj : ∀ b, b < st.toHeap.length → ∃ a, (a, b) ∈ st.fwd
  objCorr : ∀ a b, (a, b) ∈ st.fwd →
    ∃ obj, fromH a = some obj ∧
      (if b < st.scanIdx then
         st.toHeap[b]? = some (obj.mapPtr (fwdMap st.fwd)) ∧
         ∀ c ∈ obj.ptrs, ∃ d, (c, d) ∈ st.fwd
       else
         st.toHeap[b]? = some obj)

/-- Extension relation between Cheney states during copying (forwarding grows monotonically,
    existing to-space slots and `scanIdx` are untouched). -/
structure CheneyExt (st st' : CheneyState) : Prop where
  fwdSub : ∀ p, p ∈ st.fwd → p ∈ st'.fwd
  scanEq : st'.scanIdx = st.scanIdx
  lenLe : st.toHeap.length ≤ st'.toHeap.length
  heapPrefix : ∀ j, j < st.toHeap.length → st'.toHeap[j]? = st.toHeap[j]?
private theorem cheneyExt_refl (st : CheneyState) : CheneyExt st st :=
  ⟨fun _ h => h, rfl, Nat.le_refl _, fun _ _ => rfl⟩
private theorem cheneyExt_trans {s₁ s₂ s₃ : CheneyState}
    (h₁₂ : CheneyExt s₁ s₂) (h₂₃ : CheneyExt s₂ s₃) : CheneyExt s₁ s₃ where
  fwdSub := fun p hp => h₂₃.fwdSub p (h₁₂.fwdSub p hp)
  scanEq := h₂₃.scanEq.trans h₁₂.scanEq
  lenLe := Nat.le_trans h₁₂.lenLe h₂₃.lenLe
  heapPrefix := fun j hj => by
    rw [h₂₃.heapPrefix j (Nat.lt_of_lt_of_le hj h₁₂.lenLe), h₁₂.heapPrefix j hj]
private theorem fwdLookup_some_mem {fwd : List (Nat × Nat)} {a b : Nat}
    (h : fwdLookup fwd a = some b) : (a, b) ∈ fwd := by
  induction fwd with
  | nil => simp [fwdLookup] at h | cons p rest ih =>
    cases p; rename_i a' b'; simp only [fwdLookup] at h; split at h
    . rename_i heq; (injection h with hb); subst heq; subst hb; exact List.mem_cons_self
    . exact List.mem_cons_of_mem _ (ih h)
private theorem fwdLookup_none_not_mem {fwd : List (Nat × Nat)} {a b : Nat}
    (h : fwdLookup fwd a = none) : (a, b) ∉ fwd := by
  induction fwd with
  | nil => simp | cons p rest ih =>
    cases p; rename_i a' b'; simp only [fwdLookup] at h; split at h; . contradiction
    . rename_i hne; intro hmem; rcases List.mem_cons.mp hmem with hpair | hrest
      (. (injection hpair with ha _); exact hne ha.symm); . exact ih h hrest
private theorem fwdMap_eq_of_mem {fromH : GHeap} {st : CheneyState}
    (hwf : CheneyWF fromH st) {a b : Nat} (hmem : (a, b) ∈ st.fwd) :
    fwdMap st.fwd a = b := by
  simp [fwdMap, hwf.fwdLookupEq a b hmem]
private theorem fwdMap_ext_eq {fromH : GHeap} {st st' : CheneyState}
    (hwf' : CheneyWF fromH st') (hext : CheneyExt st st')
    {a b : Nat} (hmem : (a, b) ∈ st.fwd) :
    fwdMap st'.fwd a = b :=
  fwdMap_eq_of_mem hwf' (hext.fwdSub (a, b) hmem)

/-- Empty Cheney state is trivially well-formed. -/
theorem cheneyWF_empty (fromH : GHeap) : CheneyWF fromH CheneyState.empty where
  scanLe := Nat.le_refl 0
  fwdLen := rfl
  fwdBounds := by intro a b h; simp at h
  fwdLookupEq := by intro a b h; simp at h
  fwdNoDupKeys := by simp
  fwdInj := by intro a₁ a₂ b h; simp at h
  fwdSurj := by intro b hb; simp at hb
  objCorr := by intro a b h; simp at h

/-- **Theorem 1 (`cheney_fwd_injective`)**:
    In any well-formed Cheney state, forwarding maps distinct from-space addresses to
    distinct to-space addresses — two live objects can never alias the same to-space slot. -/
theorem cheney_fwd_injective (fromH : GHeap) (st : CheneyState) (hwf : CheneyWF fromH st)
    (a₁ a₂ b : Nat) (h₁ : fwdLookup st.fwd a₁ = some b) (h₂ : fwdLookup st.fwd a₂ = some b) :
    a₁ = a₂ :=
  hwf.fwdInj a₁ a₂ b (fwdLookup_some_mem h₁) (fwdLookup_some_mem h₂)

/-- **Theorem 2 (`cheney_fwd_idempotent_sharing`)**:
    Copying the same pointer twice returns the exact same to-space address and identical
    GC state — shared DAG nodes remain shared and are never duplicated. -/
theorem cheney_fwd_idempotent_sharing (fromH : GHeap) (st : CheneyState) (a : Nat) :
    let r₁ := copyPtr fromH st a
    let r₂ := copyPtr fromH r₁.2 a
    r₂.1 = r₁.1 ∧ r₂.2 = r₁.2 := by
  unfold copyPtr; cases hfwd : fwdLookup st.fwd a with
  | some b => simp [hfwd] | none => cases hobj : fromH a with | none => simp [hfwd] | some obj => simp [fwdLookup]

/-- Helper: `copyPtr` preserves `CheneyWF`, extends state monotonically, and forwards `a`
    whenever `fromH a = some obj`. -/
theorem cheney_copyPtr_preserves_wellformed (fromH : GHeap) (st : CheneyState)
    (hwf : CheneyWF fromH st) (a : Nat) :
    let res := copyPtr fromH st a
    CheneyWF fromH res.2 ∧ CheneyExt st res.2 ∧
    (∀ obj, fromH a = some obj → (a, res.1) ∈ res.2.fwd ∧ res.1 < res.2.toHeap.length) := by
  unfold copyPtr; cases hfwd : fwdLookup st.fwd a with
  | some b =>
    (refine .intro hwf (.intro (cheneyExt_refl st) (fun _ _ => ?_))); have hmem := fwdLookup_some_mem hfwd
    exact ⟨hmem, hwf.fwdBounds a b hmem⟩
  | none =>
    cases hobj : fromH a with
    | none => (refine .intro hwf (.intro (cheneyExt_refl st) (fun obj hsome => ?_))); contradiction
    | some origObj =>
      dsimp only; let bNew := st.toHeap.length; let st' : CheneyState :=
        { fwd := (a, bNew) :: st.fwd,
          toHeap := st.toHeap ++ [origObj],
          scanIdx := st.scanIdx }
      have hlen' : st'.toHeap.length = st.toHeap.length + 1 := by simp [st']
      have haNotMem : a ∉ st.fwd.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨⟨a', b'⟩, hp, hfst⟩
        dsimp only at hfst; subst hfst; exact fwdLookup_none_not_mem hfwd hp
      have hlookup' : ∀ x y, (x, y) ∈ st'.fwd → fwdLookup st'.fwd x = some y := by
        intro x y hmem; rcases List.mem_cons.mp hmem with hpair | hrest
        . (injection hpair with hx hy); subst hx; subst hy; simp [st', fwdLookup]
        . have hne : Ne a x := by intro heq; subst heq; exact fwdLookup_none_not_mem hfwd hrest
          simp [st', fwdLookup, hne, hwf.fwdLookupEq x y hrest]
      have hwf' : CheneyWF fromH st' := {
        scanLe := by have := hwf.scanLe; rw [hlen']; change st.scanIdx <= st.toHeap.length + 1; omega
        fwdLen := by have := hwf.fwdLen; simp [st', this]
        fwdBounds := by
          intro x y hmem; rcases List.mem_cons.mp hmem with hpair | hrest
          (. (injection hpair with _ hy); subst hy; simp [st', bNew]); . have hy := hwf.fwdBounds x y hrest; omega
        fwdLookupEq := hlookup'
        fwdNoDupKeys := by simp [st', List.nodup_cons, haNotMem, hwf.fwdNoDupKeys]
        fwdInj := by
          intro x1 x2 y h1 h2; rcases List.mem_cons.mp h1 with hp1 | hr1 <;>
          rcases List.mem_cons.mp h2 with hp2 | hr2
          . injection hp1 with hx1 _; injection hp2 with hx2 _; exact hx1.trans hx2.symm
          . (injection hp1 with _ hy1); have := hwf.fwdBounds x2 y hr2; omega
          (. (injection hp2 with _ hy2); have := hwf.fwdBounds x1 y hr1; omega); . exact hwf.fwdInj x1 x2 y hr1 hr2
        fwdSurj := by
          intro y hy; rw [hlen'] at hy; by_cases hlt : y < st.toHeap.length
          . cases (hwf.fwdSurj y hlt); rename_i x hx; exact .intro x (List.mem_cons_of_mem _ hx)
          . (have hyEq : y = bNew := by omega); subst hyEq; exact .intro a List.mem_cons_self
        objCorr := by
          intro x y hmem; rcases List.mem_cons.mp hmem with hpair | hrest
          . (injection hpair with hx hy); subst hx; subst hy; refine .intro origObj (.intro hobj ?_)
            have hnotlt : Not (bNew < st'.scanIdx) := by have := hwf.scanLe; simp [st', bNew]; omega
            simp only [hnotlt, reduceIte]; change (st.toHeap ++ [origObj])[st.toHeap.length]? = some origObj
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          . cases (hwf.objCorr x y hrest); rename_i obj hT1; cases hT1; rename_i hfx hcorr
            refine .intro obj (.intro hfx ?_); have hyLt : y < st.toHeap.length := hwf.fwdBounds x y hrest
            (have hgetEq : st'.toHeap[y]? = st.toHeap[y]? := by grind); change (if y < st.scanIdx then _ else _)
            split
            . rename_i hlt; simp only [hlt, reduceIte] at hcorr; cases hcorr; rename_i hslot hchildren
              refine ⟨?_, fun c hc => ?_⟩
              . rw [hgetEq, hslot]; congr 1; apply obj_mapPtr_congr; intro c hc; cases (hchildren c hc); rename_i d hd
                have hd' : (c, d) ∈ st'.fwd := List.mem_cons_of_mem _ hd
                simp [fwdMap, hwf.fwdLookupEq c d hd, hlookup' c d hd']
              . cases (hchildren c hc); rename_i d hd; exact .intro d (List.mem_cons_of_mem _ hd)
            . rename_i hge; simp only [hge, reduceIte] at hcorr; rw [hgetEq, hcorr]
      }
      have hext : CheneyExt st st' := {
        fwdSub := fun p hp => List.mem_cons_of_mem _ hp
        scanEq := rfl
        lenLe := by omega
        heapPrefix := fun j hj => List.getElem?_append_left hj
      }; refine .intro hwf' (.intro hext (fun _ _ => (.intro List.mem_cons_self (by simp))))
private theorem copyVal_spec (fromH : GHeap) (st : CheneyState) (hwf : CheneyWF fromH st)
    (v : GVal) (hclosed : ∀ c ∈ v.ptrs, ∃ o, fromH c = some o) :
    let res := copyVal fromH st v
    CheneyWF fromH res.2 ∧ CheneyExt st res.2 ∧
    (∀ c ∈ v.ptrs, ∃ d, (c, d) ∈ res.2.fwd) ∧
    res.1 = v.mapPtr (fwdMap res.2.fwd) := by
  cases v with
  | imm n => exact .intro hwf (.intro (cheneyExt_refl st) (.intro (by simp) rfl)) | ptr a =>
    simp only [copyVal]
    rcases cheney_copyPtr_preserves_wellformed fromH st hwf a with ⟨hwf', hext, hfwdA⟩
    (cases (hclosed a (by simp)); rename_i o ho); cases (hfwdA o ho); rename_i hmem _
    refine ⟨hwf', hext, ?_, ?_⟩
    . intro c hc; simp only [GVal.ptrs, List.mem_singleton] at hc; rw [hc]; exact .intro ((copyPtr fromH st a).1) hmem
    . simp only [GVal.mapPtr, GVal.ptr.injEq]; exact (fwdMap_eq_of_mem hwf' hmem).symm
private theorem copyValList_spec (fromH : GHeap) (st : CheneyState) (hwf : CheneyWF fromH st)
    (xs : List GVal) (hclosed : ∀ c ∈ valsPtrs xs, ∃ o, fromH c = some o) :
    let res := copyValList fromH st xs
    CheneyWF fromH res.2 ∧ CheneyExt st res.2 ∧
    (∀ c ∈ valsPtrs xs, ∃ d, (c, d) ∈ res.2.fwd) ∧
    res.1 = xs.map (GVal.mapPtr (fwdMap res.2.fwd)) := by
  induction xs generalizing st with
  | nil => exact .intro hwf (.intro (cheneyExt_refl st) (.intro (by simp) rfl)) | cons v vs ih =>
    simp only [copyValList]; have hcv : forall c, Membership.mem v.ptrs c -> exists o, fromH c = some o := by
      intro c hc; apply hclosed c; cases v with | imm _ => simp at hc | ptr a => simp at hc; subst hc; simp
    have hcvs : ∀ c ∈ valsPtrs vs, ∃ o, fromH c = some o := by
      intro c hc; apply hclosed c; cases v with | imm _ => exact hc | ptr _ => exact List.mem_cons_of_mem _ hc
    rcases copyVal_spec fromH st hwf v hcv with ⟨hwf₁, hext₁, hfwdV, hvEq⟩
    rcases ih (copyVal fromH st v).2 hwf₁ hcvs with ⟨hwf₂, hext₂, hfwdVs, hvsEq⟩
    refine ⟨hwf₂, cheneyExt_trans hext₁ hext₂, ?_, ?_⟩
    . intro c hc; cases v with
      | imm _ => exact hfwdVs c hc | ptr a =>
        rcases List.mem_cons.mp hc with rfl | hrest
        . cases (hfwdV c (by simp)); rename_i d hd
          exact ⟨d, hext₂.fwdSub _ hd⟩
        . exact hfwdVs c hrest
    . simp only [List.map_cons]; rw [hvEq, hvsEq]; congr 1; apply val_mapPtr_congr; intro c hc
      rcases hfwdV c hc with ⟨d, hd⟩
      rw [fwdMap_eq_of_mem hwf₁ hd, fwdMap_ext_eq hwf₂ hext₂ hd]
private theorem copyObj_spec (fromH : GHeap) (st : CheneyState) (hwf : CheneyWF fromH st)
    (obj : GObj) (hclosed : ∀ c ∈ obj.ptrs, ∃ o, fromH c = some o) :
    let res := copyObj fromH st obj
    CheneyWF fromH res.2 ∧ CheneyExt st res.2 ∧
    (∀ c ∈ obj.ptrs, ∃ d, (c, d) ∈ res.2.fwd) ∧
    res.1 = obj.mapPtr (fwdMap res.2.fwd) := by
  cases obj with
  | cons a b =>
    simp only [copyObj]; have hca : forall c, Membership.mem a.ptrs c -> exists o, fromH c = some o :=
      fun c hc => hclosed c (List.mem_append_left _ hc)
    have hcb : ∀ c ∈ b.ptrs, ∃ o, fromH c = some o :=
      fun c hc => hclosed c (List.mem_append_right _ hc)
    rcases copyVal_spec fromH st hwf a hca with ⟨hwf₁, hext₁, hfwdA, haEq⟩
    rcases copyVal_spec fromH (copyVal fromH st a).2 hwf₁ b hcb with ⟨hwf₂, hext₂, hfwdB, hbEq⟩
    refine ⟨hwf₂, cheneyExt_trans hext₁ hext₂, ?_, ?_⟩
    . intro c hc; rcases List.mem_append.mp hc with h1 | h2
      . cases (hfwdA c h1); rename_i d hd
        exact ⟨d, hext₂.fwdSub _ hd⟩
      . exact hfwdB c h2
    . simp only [GObj.mapPtr]; rw [haEq, hbEq]; congr 1; apply val_mapPtr_congr; intro c hc
      rcases hfwdA c hc with ⟨d, hd⟩
      rw [fwdMap_eq_of_mem hwf₁ hd, fwdMap_ext_eq hwf₂ hext₂ hd]
  | vec xs =>
    simp only [copyObj]
    rcases copyValList_spec fromH st hwf xs hclosed with ⟨hwf₁, hext₁, hfwd, hxsEq⟩
    exact ⟨hwf₁, hext₁, hfwd, by simp [GObj.mapPtr, hxsEq]⟩
  | raw n => exact .intro hwf (.intro (cheneyExt_refl st) (.intro (by simp) rfl))

/-- **Theorem 3 (`cheney_step_preserves_wellformed`)**:
    Every Cheney scan step preserves the full `CheneyWF` invariant:
    `∀ (a, b) ∈ fwd, b < toHeap.length`, forwarding remains injective & surjective on
    `toHeap`, and every already-scanned slot holds remapped pointers strictly `< toHeap.length`. -/
theorem cheney_step_preserves_wellformed (fromH : GHeap) (st : CheneyState)
    (hclosed : HeapClosed fromH) (hwf : CheneyWF fromH st) :
    CheneyWF fromH (cheneyStep fromH st) := by
  unfold cheneyStep; cases hslot : st.toHeap[st.scanIdx]? with
  | none => exact hwf | some obj =>
    dsimp only; have hscanLt : st.scanIdx < st.toHeap.length := (List.getElem?_eq_some_iff.mp hslot).1
    rcases hwf.fwdSurj st.scanIdx hscanLt with ⟨a₀, ha₀Mem⟩
    rcases hwf.objCorr a₀ st.scanIdx ha₀Mem with ⟨obj₀, hfa₀, hcorr₀⟩
    have hnotlt : ¬ (st.scanIdx < st.scanIdx) := Nat.lt_irrefl _
    simp only [hnotlt, ↓reduceIte] at hcorr₀
    rw [hslot] at hcorr₀
    injection hcorr₀ with hobjEq
    subst hobjEq; have hobjClosed : forall c, Membership.mem obj.ptrs c -> exists o, fromH c = some o :=
      hclosed a₀ obj hfa₀
    rcases copyObj_spec fromH st hwf obj hobjClosed with ⟨hwf₁, hext₁, hfwdKids, hobj'Eq⟩
    let res := copyObj fromH st obj
    let st₂ : CheneyState :=
      { fwd := res.2.fwd,
        toHeap := res.2.toHeap.set st.scanIdx res.1,
        scanIdx := st.scanIdx + 1 }
    have hscanLt₁ : st.scanIdx < res.2.toHeap.length :=
      Nat.lt_of_lt_of_le hscanLt hext₁.lenLe
    have hlen₂ : st₂.toHeap.length = res.2.toHeap.length := by
      simp [st₂]
    exact {
      scanLe := by rw [hlen₂]; exact hscanLt₁
      fwdLen := by rw [hlen₂]; exact hwf₁.fwdLen
      fwdBounds := by intro a b h; rw [hlen₂]; exact hwf₁.fwdBounds a b h
      fwdLookupEq := hwf₁.fwdLookupEq
      fwdNoDupKeys := hwf₁.fwdNoDupKeys
      fwdInj := hwf₁.fwdInj
      fwdSurj := by intro b hb; rw [hlen₂] at hb; exact hwf₁.fwdSurj b hb
      objCorr := by
        intro a b hab
        rcases hwf₁.objCorr a b hab with ⟨objA, hfa, hcorrA⟩
        refine ⟨objA, hfa, ?_⟩
        rw [hext₁.scanEq] at hcorrA
        by_cases hlt : b < st.scanIdx
        . (have hlt2 : b < st.scanIdx + 1 := by omega); have hne : Ne st.scanIdx b := by omega
          simp only [hlt, reduceIte] at hcorrA; simp only [hlt2, reduceIte, List.getElem?_set_ne hne]; exact hcorrA
        . by_cases heq : b = st.scanIdx
          . subst heq
            have haEq : a = a₀ :=
              hwf₁.fwdInj a a₀ st.scanIdx hab (hext₁.fwdSub _ ha₀Mem)
            subst haEq
            rw [hfa₀] at hfa
            (injection hfa with hEqObj); subst hEqObj; have hlt2 : st.scanIdx < st.scanIdx + 1 := Nat.lt_succ_self _
            dsimp only [res] at hscanLt₁
            simp only [hlt2, ↓reduceIte]
            exact ⟨by rw [List.getElem?_set_self hscanLt₁, hobj'Eq], hfwdKids⟩
          . (have hnotlt2 : Not (b < st.scanIdx + 1) := by omega); have hne : Ne st.scanIdx b := by omega
            simp only [hlt, reduceIte] at hcorrA; simp only [hnotlt2, reduceIte, List.getElem?_set_ne hne]; exact hcorrA
    }
private theorem cheneyStep_fwdSub (fromH : GHeap) (st : CheneyState) (hwf : CheneyWF fromH st)
    (hclosed : HeapClosed fromH) :
    ∀ p ∈ st.fwd, p ∈ (cheneyStep fromH st).fwd := by
  unfold cheneyStep; cases hslot : st.toHeap[st.scanIdx]? with
  | none => intro p hp; exact hp | some obj =>
    dsimp only; have hscanLt : st.scanIdx < st.toHeap.length := (List.getElem?_eq_some_iff.mp hslot).1
    rcases hwf.fwdSurj st.scanIdx hscanLt with ⟨a₀, ha₀Mem⟩
    rcases hwf.objCorr a₀ st.scanIdx ha₀Mem with ⟨obj₀, hfa₀, hcorr₀⟩
    have hnotlt : ¬ (st.scanIdx < st.scanIdx) := Nat.lt_irrefl _
    simp only [hnotlt, ↓reduceIte] at hcorr₀
    rw [hslot] at hcorr₀
    injection hcorr₀ with hobjEq
    subst hobjEq
    rcases copyObj_spec fromH st hwf obj (hclosed a₀ obj hfa₀) with ⟨_, hext₁, _, _⟩
    exact hext₁.fwdSub
private theorem cheneyStep_scanIdx_inc (fromH : GHeap) (st : CheneyState) (hlt : st.scanIdx < st.toHeap.length) :
    (cheneyStep fromH st).scanIdx = st.scanIdx + 1 := by
  unfold cheneyStep; have hsome : exists obj, st.toHeap[st.scanIdx]? = some obj := by
    exact ⟨st.toHeap[st.scanIdx], List.getElem?_eq_getElem hlt⟩
  cases hsome; rename_i obj hslot; rw [hslot]
private theorem not_mem_erase_of_nodup [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {x : α}, l.Nodup → x ∉ l.erase x
  | [], _, _ => by simp
  | y :: ys, x, hnd => by
      simp only [List.nodup_cons] at hnd
      simp only [List.erase_cons]
      by_cases hxy : y == x
      · simp only [hxy, ↓reduceIte]
        have heq : y = x := eq_of_beq hxy
        subst heq
        exact hnd.1
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
        have hne : x ≠ y := fun heq => hxy (by subst heq; simp)
        exact ⟨hne, not_mem_erase_of_nodup hnd.2⟩

/-- Pigeonhole lemma: a duplicate-free list of naturals strictly bounded by `N` has length `≤ N`. -/
private theorem nodup_lt_length_le : ∀ (N : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, l, _, hlt => by
      cases l with
      | nil => exact Nat.le_refl 0
      | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, l, hnd, hlt => by
      by_cases hmem : N ∈ l
      · have hnd' : (l.erase N).Nodup := hnd.erase N
        have hlt' : ∀ x ∈ l.erase N, x < N := by
          intro x hx
          have hxin : x ∈ l := List.mem_of_mem_erase hx
          have hne : x ≠ N := fun heq => not_mem_erase_of_nodup hnd (heq ▸ hx)
          have := hlt x hxin
          omega
        have ih := nodup_lt_length_le N (l.erase N) hnd' hlt'
        have hlen := List.length_erase_of_mem hmem
        omega
      · have hlt' : ∀ x ∈ l, x < N := by
          intro x hx
          have hne : x ≠ N := fun heq => hmem (heq ▸ hx)
          have := hlt x hx; omega
        exact Nat.le_trans (nodup_lt_length_le N l hnd hlt') (Nat.le_succ N)
private theorem cheneyWF_toHeap_le_finite (fromH : GHeap) (N : Nat) (hfin : HeapFinite fromH N) (st : CheneyState)
    (hwf : CheneyWF fromH st) : st.toHeap.length <= N := by
  rw [<- hwf.fwdLen]; have hmapLen : (st.fwd.map Prod.fst).length = st.fwd.length := List.length_map _; rw [<- hmapLen]
  apply nodup_lt_length_le N (st.fwd.map Prod.fst) hwf.fwdNoDupKeys; intro a ha
  rcases List.mem_map.mp ha with ⟨⟨a', b'⟩, hp, hfst⟩
  dsimp only at hfst; subst hfst; cases (hwf.objCorr a' b' hp); rename_i obj hT1; cases hT1; rename_i hfa _
  exact hfin a' (by rw [hfa]; simp)
private theorem cheneyScan_spec (fromH : GHeap) (N : Nat)
    (hfin : HeapFinite fromH N) (hclosed : HeapClosed fromH)
    (fuel : Nat) (st : CheneyState) (hwf : CheneyWF fromH st)
    (hfuel : N - st.scanIdx ≤ fuel) :
    let stF := cheneyScan fromH fuel st
    CheneyWF fromH stF ∧
    (∀ p ∈ st.fwd, p ∈ stF.fwd) ∧
    stF.scanIdx = stF.toHeap.length := by
  induction fuel generalizing st with
  | zero =>
    dsimp only [cheneyScan]; have hle := cheneyWF_toHeap_le_finite fromH N hfin st hwf; have hscanLe := hwf.scanLe
    exact ⟨hwf, fun _ h => h, by omega⟩
  | succ k ih =>
    dsimp only [cheneyScan]; by_cases hlt : st.scanIdx < st.toHeap.length
    . simp only [hlt, reduceIte]; have hwf' := cheney_step_preserves_wellformed fromH st hclosed hwf
      have hsub := cheneyStep_fwdSub fromH st hwf hclosed; have hinc := cheneyStep_scanIdx_inc fromH st hlt
      have hle := cheneyWF_toHeap_le_finite fromH N hfin st hwf
      have hfuel' : N - (cheneyStep fromH st).scanIdx ≤ k := by omega
      rcases ih (cheneyStep fromH st) hwf' hfuel' with ⟨hwfF, hsubF, hdone⟩
      exact ⟨hwfF, fun p hp => hsubF p (hsub p hp), hdone⟩
    . simp only [hlt, reduceIte]; have hscanLe := hwf.scanLe; exact .intro hwf (.intro (fun _ h => h) (by omega))

/-- **Theorem 4 (`cheney_scan_terminates`)**:
    On any finite closed heap bounded by `N`, `cheneyScan` with fuel `N` preserves `CheneyWF`
    and terminates with `scanIdx = toHeap.length`. -/
theorem cheney_scan_terminates (fromH : GHeap) (N : Nat)
    (hfin : HeapFinite fromH N) (hclosed : HeapClosed fromH)
    (st : CheneyState) (hwf : CheneyWF fromH st) :
    let stF := cheneyScan fromH N st
    CheneyWF fromH stF ∧ stF.scanIdx = stF.toHeap.length := by
  rcases cheneyScan_spec fromH N hfin hclosed N st hwf (Nat.sub_le N st.scanIdx) with
    ⟨hwfF, _, hdone⟩
  exact ⟨hwfF, hdone⟩
private theorem copyRoots_spec (fromH : GHeap) (st : CheneyState) (hwf : CheneyWF fromH st)
    (roots : List Nat) (hvalid : RootsValid fromH roots) :
    let res := copyRoots fromH st roots
    CheneyWF fromH res.2 ∧ CheneyExt st res.2 ∧
    (∀ r ∈ roots, ∃ b, (r, b) ∈ res.2.fwd) ∧
    res.1 = roots.map (fwdMap res.2.fwd) := by
  induction roots generalizing st with
  | nil => exact .intro hwf (.intro (cheneyExt_refl st) (.intro (by simp) rfl)) | cons r rs ih =>
    simp only [copyRoots]; cases (hvalid r List.mem_cons_self); rename_i obj hfr
    rcases cheney_copyPtr_preserves_wellformed fromH st hwf r with ⟨hwf₁, hext₁, hfwdR⟩
    rcases hfwdR obj hfr with ⟨hrMem, _⟩
    have hvalidRs : RootsValid fromH rs := fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    rcases ih (copyPtr fromH st r).2 hwf₁ hvalidRs with ⟨hwf₂, hext₂, hfwdRs, hrsEq⟩
    refine ⟨hwf₂, cheneyExt_trans hext₁ hext₂, ?_, ?_⟩
    . intro x hx; rcases List.mem_cons.mp hx with hxr | hrest
      . rw [hxr]
        exact ⟨(copyPtr fromH st r).1, hext₂.fwdSub _ hrMem⟩
      . exact hfwdRs x hrest
    . simp only [List.map_cons]
      rw [hrsEq, fwdMap_ext_eq hwf₂ hext₂ hrMem]
private theorem copyPtr_preserves_reachable (fromH : GHeap) (roots : List Nat) (st : CheneyState)
    (hreachSt : ∀ a b, (a, b) ∈ st.fwd → Reachable fromH roots a)
    (a : Nat) (ha : Reachable fromH roots a) :
    ∀ x y, (x, y) ∈ (copyPtr fromH st a).2.fwd → Reachable fromH roots x := by
  unfold copyPtr; cases hfwd : fwdLookup st.fwd a with
  | some _ => exact hreachSt | none =>
    cases fromH a with
    | none => exact hreachSt | some _ =>
      intro x y hmem; rcases List.mem_cons.mp hmem with hpair | hrest
      (. (injection hpair with hx _); subst hx; exact ha); . exact hreachSt x y hrest
private theorem copyVal_preserves_reachable (fromH : GHeap) (roots : List Nat) (st : CheneyState)
    (hreachSt : ∀ a b, (a, b) ∈ st.fwd → Reachable fromH roots a)
    (v : GVal) (hv : ∀ c ∈ v.ptrs, Reachable fromH roots c) :
    ∀ x y, (x, y) ∈ (copyVal fromH st v).2.fwd → Reachable fromH roots x := by
  cases v with
  | imm _ => exact hreachSt | ptr a => exact copyPtr_preserves_reachable fromH roots st hreachSt a (hv a (by simp))
private theorem copyValList_preserves_reachable (fromH : GHeap) (roots : List Nat)
    (st : CheneyState) (hreachSt : ∀ a b, (a, b) ∈ st.fwd → Reachable fromH roots a)
    (xs : List GVal) (hxs : ∀ c ∈ valsPtrs xs, Reachable fromH roots c) :
    ∀ x y, (x, y) ∈ (copyValList fromH st xs).2.fwd → Reachable fromH roots x := by
  induction xs generalizing st with
  | nil => exact hreachSt | cons v vs ih =>
    simp only [copyValList]; have hv : forall c, Membership.mem v.ptrs c -> Reachable fromH roots c := by
      intro c hc; apply hxs c; cases v with | imm _ => simp at hc | ptr a => simp at hc; subst hc; simp
    have hvs : ∀ c ∈ valsPtrs vs, Reachable fromH roots c := by
      intro c hc; apply hxs c; cases v with | imm _ => exact hc | ptr _ => exact List.mem_cons_of_mem _ hc
    exact ih _ (copyVal_preserves_reachable fromH roots st hreachSt v hv) hvs
private theorem copyObj_preserves_reachable (fromH : GHeap) (roots : List Nat) (st : CheneyState)
    (hreachSt : ∀ a b, (a, b) ∈ st.fwd → Reachable fromH roots a)
    (obj : GObj) (hobj : ∀ c ∈ obj.ptrs, Reachable fromH roots c) :
    ∀ x y, (x, y) ∈ (copyObj fromH st obj).2.fwd → Reachable fromH roots x := by
  cases obj with
  | cons a b =>
    simp only [copyObj]
    have h1 := copyVal_preserves_reachable fromH roots st hreachSt a (fun c hc => hobj c (List.mem_append_left _ hc))
    exact copyVal_preserves_reachable fromH roots _ h1 b (fun c hc => hobj c (List.mem_append_right _ hc))
  | vec xs => exact copyValList_preserves_reachable fromH roots st hreachSt xs hobj | raw _ => exact hreachSt
private theorem copyRoots_preserves_reachable (fromH : GHeap) (allRoots : List Nat)
    (st : CheneyState) (hreachSt : ∀ a b, (a, b) ∈ st.fwd → Reachable fromH allRoots a)
    (rs : List Nat) (hrs : ∀ r ∈ rs, r ∈ allRoots) :
    ∀ x y, (x, y) ∈ (copyRoots fromH st rs).2.fwd → Reachable fromH allRoots x := by
  induction rs generalizing st with
  | nil => exact hreachSt | cons r rest ih =>
    simp only [copyRoots]
    have h1 := copyPtr_preserves_reachable fromH allRoots st hreachSt r (Reachable.root (hrs r List.mem_cons_self))
    exact ih _ h1 (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
private theorem cheneyStep_preserves_reachable (fromH : GHeap) (roots : List Nat) (st : CheneyState)
    (hwf : CheneyWF fromH st) (hreachSt : forall a b, Membership.mem st.fwd (a, b) -> Reachable fromH roots a) : forall
    x y, Membership.mem ((cheneyStep fromH st).fwd) (x, y) -> Reachable fromH roots x := by
  unfold cheneyStep; cases hslot : st.toHeap[st.scanIdx]? with
  | none => exact hreachSt | some obj =>
    dsimp only; have hscanLt : st.scanIdx < st.toHeap.length := (List.getElem?_eq_some_iff.mp hslot).1
    cases (hwf.fwdSurj st.scanIdx hscanLt); rename_i a0 ha0Mem
    cases (hwf.objCorr a0 st.scanIdx ha0Mem); rename_i obj0 hT1; cases hT1; rename_i hfa0 hcorr0
    have hnotlt : Not (st.scanIdx < st.scanIdx) := Nat.lt_irrefl _; simp only [hnotlt, reduceIte] at hcorr0
    rw [hslot] at hcorr0; (injection hcorr0 with hEq); subst hEq
    have hkids : ∀ c ∈ obj.ptrs, Reachable fromH roots c :=
      fun c hc => Reachable.step (hreachSt a0 st.scanIdx ha0Mem) hfa0 hc
    exact copyObj_preserves_reachable fromH roots st hreachSt obj hkids
private theorem cheneyScan_preserves_reachable (fromH : GHeap) (roots : List Nat) (hclosed : HeapClosed fromH)
    (fuel : Nat) (st : CheneyState) (hwf : CheneyWF fromH st)
    (hreachSt : forall a b, Membership.mem st.fwd (a, b) -> Reachable fromH roots a) : forall x y, Membership.mem
    ((cheneyScan fromH fuel st).fwd) (x, y) -> Reachable fromH roots x := by
  induction fuel generalizing st with
  | zero => exact hreachSt | succ k ih =>
    dsimp only [cheneyScan]; split
    · exact ih (cheneyStep fromH st)
        (cheney_step_preserves_wellformed fromH st hclosed hwf)
        (cheneyStep_preserves_reachable fromH roots st hwf hreachSt)
    . exact hreachSt

/-- **Theorem 5 (`cheney_gc_preserves_iso_and_no_dangling`)**:
    Completing Cheney GC on a finite closed heap with valid roots yields a to-space heap where:
    (a) **Zero dangling pointers**: every pointer in every to-space object (and every updated root)
        is strictly `< toHeap.length`;
    (b) **Graph isomorphism**: `toSpace` is isomorphic (`HeapIso`) to the reachable subgraph
        of `fromSpace` under `fwdMap stFinal.fwd`;
    (c) **Exact liveness**: an address is forwarded into `toSpace` iff it is `Reachable` from `roots`. -/
theorem cheney_gc_preserves_iso_and_no_dangling
    (fromH : GHeap) (roots : List Nat) (N : Nat)
    (hfin : HeapFinite fromH N) (hclosed : HeapClosed fromH) (hroots : RootsValid fromH roots) :
    let res := cheneyGC fromH roots N
    let roots' := res.1
    let stF := res.2
    -- (a) Zero dangling pointers in to-space objects and roots
    (∀ b obj', toSpaceHeap stF.toHeap b = some obj' → ∀ d ∈ obj'.ptrs, d < stF.toHeap.length) ∧
    (∀ r' ∈ roots', r' < stF.toHeap.length) ∧
    -- (b) Graph isomorphism on the reachable subgraph
    HeapIso (Reachable fromH roots) (fwdMap stF.fwd) fromH (toSpaceHeap stF.toHeap) ∧
    -- (c) Exact forwarded = reachable correspondence
    (∀ a, (∃ b, (a, b) ∈ stF.fwd) ↔ Reachable fromH roots a) := by
  dsimp only [cheneyGC]; have hcrSpec := copyRoots_spec fromH CheneyState.empty (cheneyWF_empty fromH) roots hroots
  have hreach₀ := copyRoots_preserves_reachable fromH roots CheneyState.empty
    (by intro a b h; simp at h) roots (fun _ h => h)
  cases hcr : copyRoots fromH CheneyState.empty roots with
  | mk roots' st₀ =>
    rw [hcr] at hcrSpec hreach₀
    dsimp only at hcrSpec hreach₀ ⊢
    rcases hcrSpec with ⟨hwf₀, _, hrootsFwd₀, hrootsEq₀⟩
    rcases cheneyScan_spec fromH N hfin hclosed N st₀ hwf₀ (Nat.sub_le N _) with
      ⟨hwfF, hsubF, hdoneF⟩
    have hreachF := cheneyScan_preserves_reachable fromH roots hclosed N st₀ hwf₀ hreach₀
    -- Every reachable address is forwarded in `cheneyScan fromH N st₀`
    have hreachToFwd : ∀ a, Reachable fromH roots a →
        ∃ b, (a, b) ∈ (cheneyScan fromH N st₀).fwd := by
      intro a hr
      induction hr with
      | root ha =>
        rcases hrootsFwd₀ _ ha with ⟨b, hb⟩
        exact ⟨b, hsubF _ hb⟩
      | @step x y obj _ hfx hy ih =>
        cases ih; rename_i b hb; cases (hwfF.objCorr x b hb); rename_i obj' hT1; cases hT1; rename_i hfx' hcorr
        rw [hfx] at hfx'; (injection hfx' with hEq); subst hEq
        have hblt : b < (cheneyScan fromH N st₀).scanIdx := by
          rw [hdoneF]; exact hwfF.fwdBounds x b hb
        simp only [hblt, reduceIte] at hcorr; exact hcorr.2 y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (a1) Zero dangling pointers in to-space
      intro b obj' hget d hd; simp only [toSpaceHeap] at hget
      have hblt : b < (cheneyScan fromH N st₀).toHeap.length :=
        (List.getElem?_eq_some_iff.mp hget).1
      rcases hwfF.fwdSurj b hblt with ⟨a, haMem⟩
      rcases hwfF.objCorr a b haMem with ⟨obj, _, hcorr⟩
      have hbScan : b < (cheneyScan fromH N st₀).scanIdx := by rw [hdoneF]; exact hblt
      simp only [hbScan, reduceIte] at hcorr; rw [hcorr.1] at hget; (injection hget with hobjEq); subst hobjEq
      rcases (mem_objPtrs_map (fwdMap (cheneyScan fromH N st₀).fwd) obj d).mp hd with
        ⟨c, hc, hmapEq⟩
      cases (hcorr.2 c hc); rename_i d' hd'Mem; rw [fwdMap_eq_of_mem hwfF hd'Mem] at hmapEq; subst hmapEq
      exact hwfF.fwdBounds c d' hd'Mem
    · -- (a2) All updated roots point strictly inside to-space
      intro r' hr'
      rw [hrootsEq₀] at hr'
      rcases List.mem_map.mp hr' with ⟨r, hrMem, rfl⟩
      rcases hrootsFwd₀ r hrMem with ⟨b, hbMem⟩
      rw [fwdMap_eq_of_mem hwf₀ hbMem]
      exact hwfF.fwdBounds r b (hsubF _ hbMem)
    · -- (b) HeapIso on Reachable fromH roots
      constructor
      · intro a₁ a₂ hr₁ hr₂ heq
        rcases hreachToFwd a₁ hr₁ with ⟨b₁, hb₁⟩
        rcases hreachToFwd a₂ hr₂ with ⟨b₂, hb₂⟩
        rw [fwdMap_eq_of_mem hwfF hb₁, fwdMap_eq_of_mem hwfF hb₂] at heq
        subst heq
        exact hwfF.fwdInj a₁ a₂ b₁ hb₁ hb₂
      . intro a obj hr hfa; cases (hreachToFwd a hr); rename_i b hbMem
        cases (hwfF.objCorr a b hbMem); rename_i obj' hT1; cases hT1; rename_i hfa' hcorr; rw [hfa] at hfa'
        (injection hfa' with hEq); subst hEq
        have hbScan : b < (cheneyScan fromH N st₀).scanIdx := by
          rw [hdoneF]; exact hwfF.fwdBounds a b hbMem
        simp only [hbScan, reduceIte] at hcorr; rw [fwdMap_eq_of_mem hwfF hbMem]; exact hcorr.1
    · -- (c) Exact forwarded ↔ reachable
      intro a; exact .intro (fun (.intro b hb) => hreachF a b hb) (hreachToFwd a)

/-! ### A.4 Two-Generation Nursery, Old-Gen, and Remembered-Set Write Barrier (`rt_rem_slot`) -/

/-- Nursery region predicate (`a < nurseryEnd`). -/
@[simp] def isNursery (nurseryEnd a : Nat) : Prop := a < nurseryEnd

/-- Old-generation region predicate (`a ≥ nurseryEnd`). -/
@[simp] def isOld (nurseryEnd a : Nat) : Prop := nurseryEnd ≤ a

/-- Remembered-set completeness invariant enforced by `rt_rem_slot`:
    every old-gen object slot holding a nursery pointer is recorded in `remSet`. -/
def remSetComplete (nurseryEnd : Nat) (H : GHeap) (remSet : List (Nat × GVal)) : Prop :=
  ∀ a obj b, isOld nurseryEnd a → H a = some obj →
    b ∈ obj.ptrs → isNursery nurseryEnd b → (a, GVal.ptr b) ∈ remSet

/-- Nursery root pointers extracted from the remembered set during minor GC (`rt_gc_remscan`). -/
def remSetNurseryRoots (nurseryEnd : Nat) : List (Nat × GVal) → List Nat
  | [] => []
  | (_, .ptr b) :: rest =>
      if b < nurseryEnd then b :: remSetNurseryRoots nurseryEnd rest
      else remSetNurseryRoots nurseryEnd rest
  | (_, .imm _) :: rest => remSetNurseryRoots nurseryEnd rest
private theorem mem_remSetNurseryRoots {nurseryEnd a b : Nat} {remSet : List (Nat × GVal)}
    (hmem : (a, GVal.ptr b) ∈ remSet) (hnurs : isNursery nurseryEnd b) :
    b ∈ remSetNurseryRoots nurseryEnd remSet := by
  induction remSet with
  | nil => simp at hmem | cons p rest ih =>
    cases p; rename_i a' v'; rcases List.mem_cons.mp hmem with hpair | hrest
    . (injection hpair with _ hv); subst hv; simp only [remSetNurseryRoots, isNursery] at *; simp [hnurs]
    . cases v' with
      | imm _ => exact ih hrest
      | ptr c => simp only [remSetNurseryRoots]; split; (. exact List.mem_cons_of_mem _ (ih hrest)); . exact ih hrest

/-- Reachability restricted strictly to the nursery (what minor GC traverses when `major_flag = 0`). -/
inductive NurseryReachable (nurseryEnd : Nat) (H : GHeap) (roots : List Nat) : Nat → Prop where
  | root {a : Nat} :
      a ∈ roots → isNursery nurseryEnd a → NurseryReachable nurseryEnd H roots a
  | step {a b : Nat} {obj : GObj} :
      NurseryReachable nurseryEnd H roots a →
      H a = some obj →
      b ∈ obj.ptrs →
      isNursery nurseryEnd b →
      NurseryReachable nurseryEnd H roots b

/-- Mutating the `car` slot of a `cons` object at `addr` to `val`, WITH write barrier `rt_rem_slot`. -/
def writeConsCarWithBarrier (nurseryEnd : Nat) (H : GHeap) (remSet : List (Nat × GVal))
    (addr : Nat) (val : GVal) : GHeap × List (Nat × GVal) :=
  let H' : GHeap := fun a =>
    if a = addr then
      match H addr with
      | some (.cons _ cdr) => some (.cons val cdr)
      | other => other
    else H a
  let remSet' :=
    match val with
    | .ptr b =>
        if nurseryEnd ≤ addr ∧ b < nurseryEnd then (addr, .ptr b) :: remSet
        else remSet
    | .imm _ => remSet
  (H', remSet')

/-- Mutating the `car` slot of a `cons` object at `addr` WITHOUT write barrier `rt_rem_slot`. -/
def writeConsCarUnbarriered (H : GHeap) (addr : Nat) (val : GVal) : GHeap :=
  fun a =>
    if a = addr then
      match H addr with
      | some (.cons _ cdr) => some (.cons val cdr)
      | other => other
    else H a

/-- **Theorem 6 (`rt_rem_slot_preserves_remset_complete`)**:
    Updating an object slot via the generational write barrier `rt_rem_slot` preserves
    `remSetComplete`. -/
theorem rt_rem_slot_preserves_remset_complete
    (nurseryEnd : Nat) (H : GHeap) (remSet : List (Nat × GVal))
    (hRem : remSetComplete nurseryEnd H remSet) (addr : Nat) (val : GVal) :
    let res := writeConsCarWithBarrier nurseryEnd H remSet addr val
    remSetComplete nurseryEnd res.1 res.2 := by
  dsimp only; intro a obj b hOld hHa hbPtr hNurs
  have hSub : ∀ p ∈ remSet, p ∈ (writeConsCarWithBarrier nurseryEnd H remSet addr val).2 := by
    intro p hp; unfold writeConsCarWithBarrier
    cases val with | imm _ => exact hp | ptr c => dsimp only; split; (. exact List.mem_cons_of_mem _ hp); . exact hp
  unfold writeConsCarWithBarrier at hHa; dsimp only at hHa; by_cases heq : a = addr
  . subst heq; simp only [reduceIte] at hHa; cases hOrig : H a with
    | none => rw [hOrig] at hHa; contradiction | some origObj =>
      rw [hOrig] at hHa; cases origObj with
      | cons car cdr =>
        (injection hHa with hObjEq); subst hObjEq; simp only [GObj.ptrs, List.mem_append] at hbPtr
        rcases hbPtr with hbVal | hbCdr
        . cases val with
          | imm _ => simp at hbVal | ptr c =>
            simp only [GVal.ptrs, List.mem_singleton] at hbVal; subst hbVal; unfold writeConsCarWithBarrier
            simp only [isOld, isNursery] at hOld hNurs; simp [hOld, hNurs]
        . exact hSub _ (hRem a (.cons car cdr) b hOld hOrig (List.mem_append_right _ hbCdr) hNurs)
      | vec xs => (injection hHa with hObjEq; subst hObjEq); exact hSub _ (hRem a (.vec xs) b hOld hOrig hbPtr hNurs)
      | raw n => (injection hHa with hObjEq; subst hObjEq); exact hSub _ (hRem a (.raw n) b hOld hOrig hbPtr hNurs)
  . simp only [heq, reduceIte] at hHa; exact hSub _ (hRem a obj b hOld hHa hbPtr hNurs)

/-- **Theorem 7 (`minor_gc_remset_complete_sound`)**:
    Under `remSetComplete`, EVERY nursery address reachable from `roots` via ANY chain of
    nursery and old-gen pointers is directly `NurseryReachable` from
    `roots ++ remSetNurseryRoots nurseryEnd remSet`.
    Consequently, minor GC scanning `roots ∪ remSet` NEVER frees a live nursery object. -/
theorem minor_gc_remset_complete_sound
    (nurseryEnd : Nat) (H : GHeap) (roots : List Nat) (remSet : List (Nat × GVal))
    (hRem : remSetComplete nurseryEnd H remSet) :
    ∀ a, Reachable H roots a → isNursery nurseryEnd a →
      NurseryReachable nurseryEnd H (roots ++ remSetNurseryRoots nurseryEnd remSet) a := by
  intro a hReach hNurs; induction hReach with
  | @root x hx => exact NurseryReachable.root (List.mem_append_left _ hx) hNurs | @step p c obj hReachP hHp hChild ih =>
    by_cases hp : p < nurseryEnd; . exact NurseryReachable.step (ih hp) hHp hChild hNurs
    . have hpOld : isOld nurseryEnd p := by simp only [isOld]; omega
      have hRec : (p, GVal.ptr c) ∈ remSet := hRem p obj c hpOld hHp hChild hNurs
      have hInRem : Membership.mem (remSetNurseryRoots nurseryEnd remSet) c := mem_remSetNurseryRoots hRec hNurs
      exact NurseryReachable.root (List.mem_append_right _ hInRem) hNurs

/-- **Theorem 8 (`missing_rem_slot_loses_nursery_obj`)**:
    Explicit counterexample: mutating an old-gen object (`addr = 10 ≥ 10`) to point to a
    nursery object (`addr = 0 < 10`) WITHOUT calling `rt_rem_slot` leaves `remSet = []`,
    so nursery object `0` IS reachable from `roots = [10]` yet is completely MISSED by minor GC! -/
theorem missing_rem_slot_loses_nursery_obj :
    let nurseryEnd := 10
    let H₀ : GHeap := fun a =>
      if a = 0 then some (.raw 42)
      else if a = 10 then some (.cons (.imm 0) (.imm 0))
      else none
    let roots : List Nat := [10]
    let H₁ := writeConsCarUnbarriered H₀ 10 (.ptr 0)
    let remSetMissed : List (Nat × GVal) := []
    -- Nursery object 0 is live & reachable from roots, yet minor GC misses it!
    isNursery nurseryEnd 0 ∧
    Reachable H₁ roots 0 ∧
    ¬ NurseryReachable nurseryEnd H₁ (roots ++ remSetNurseryRoots nurseryEnd remSetMissed) 0 := by
  dsimp only; refine .intro (Nat.zero_lt_succ 9) (.intro ?_ ?_)
  · have hRoot : Reachable (writeConsCarUnbarriered
        (fun a => if a = 0 then some (.raw 42)
                  else if a = 10 then some (.cons (.imm 0) (.imm 0))
                  else none) 10 (.ptr 0)) [10] 10 :=
      Reachable.root List.mem_cons_self
    exact Reachable.step hRoot (by rfl) (by simp)
  . intro hNr; have hAbsurd : forall x,
        NurseryReachable 10
          (writeConsCarUnbarriered
            (fun a => if a = 0 then some (.raw 42)
                      else if a = 10 then some (.cons (.imm 0) (.imm 0))
                      else none) 10 (.ptr 0))
          ([10] ++ remSetNurseryRoots 10 []) x → False := by
      intro x hx
      induction hx with
      | root hmem hn =>
        simp only [remSetNurseryRoots, List.append_nil, List.mem_singleton] at hmem; subst hmem
        exact Nat.lt_irrefl 10 hn
      | step _ _ _ _ ih => exact ih
    exact hAbsurd 0 hNr


/-! ============================================================================
    Part B: Persistent 32-Way Bitmap-Indexed HAMT
    ============================================================================ -/

/-! ### B.1 Exact 32-Bit Popcount & Compressed Indexing Bounds -/

/-- Exact popcount of bits `0 .. k - 1` of `bm`. -/
def popcntBelow (bm : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => popcntBelow bm k + if bm.testBit k then 1 else 0

/-- Exact popcount of the 32 bitmap bits `0 .. 31` (models x86-64 `popcnt` on 32-bit HAMT bitmap). -/
def popcnt32 (bm : Nat) : Nat :=
  popcntBelow bm 32

/-- Single-bit mask at position `i` (`1 <<< i`). -/
def bitAt (i : Nat) : Nat := 1 <<< i

/-- Compressed child-array index for slot `i` (`popcnt(bm & ((1 << i) - 1))`). -/
def compressIdx (bm : Nat) (i : Nat) : Nat :=
  popcnt32 (bm &&& (bitAt i - 1))
private theorem bitAt_eq_pow (i : Nat) : bitAt i = 2 ^ i := by simp [bitAt, Nat.shiftLeft_eq]
private theorem testBit_bitAt (i j : Nat) : (bitAt i).testBit j = decide (i = j) := by
  rw [bitAt_eq_pow, Nat.testBit_two_pow]
private theorem testBit_and_bitAt_sub_one (bm i j : Nat) : (bm &&& (bitAt i - 1)).testBit j =
    (decide (j < i) && bm.testBit j) := by rw [bitAt_eq_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
private theorem popcntBelow_and_mask (bm i k : Nat) :
    popcntBelow (bm &&& (bitAt i - 1)) k = popcntBelow bm (min k i) := by
  induction k with
  | zero => simp [popcntBelow] | succ k ih =>
    simp only [popcntBelow, testBit_and_bitAt_sub_one, ih]; by_cases hlt : k < i
    . (have hmin1 : min (k + 1) i = k + 1 := by omega); have hmin2 : min k i = k := by omega
      simp [hlt, hmin1, hmin2, popcntBelow]
    . (have hmin1 : min (k + 1) i = i := by omega); (have hmin2 : min k i = i := by omega); simp [hlt, hmin1, hmin2]
private theorem compressIdx_eq_popcntBelow (bm i : Nat) (hi : i <= 32) : compressIdx bm i = popcntBelow bm i := by
  unfold compressIdx popcnt32; rw [popcntBelow_and_mask, Nat.min_eq_right hi]
private theorem popcntBelow_mono (bm : Nat) : ∀ {a b : Nat}, a ≤ b →
    popcntBelow bm a ≤ popcntBelow bm b := by
  intro a b hab; induction b with
  | zero => (have ha : a = 0 := by omega); subst ha; exact Nat.le_refl 0 | succ b ih =>
    by_cases hle : a <= b; . have h1 := ih hle; simp only [popcntBelow]; omega
    . (have ha : a = b + 1 := by omega); subst ha; exact Nat.le_refl _

/-- **Theorem 9 (`popcnt_compress_idx_lt`)**:
    For any slot `i < 32` whose bit is set in `bm`, the compressed index is strictly less
    than `popcnt32 bm` — proving **0 out-of-bounds child array reads** in
    `rt_b_map_get` / `rt_b_map_put` / `rt_b_map_del`! -/
theorem popcnt_compress_idx_lt (bm i : Nat) (hi : i < 32) (hbit : bm.testBit i = true) :
    compressIdx bm i < popcnt32 bm := by
  (rw [compressIdx_eq_popcntBelow bm i (by omega)]); unfold popcnt32
  have hstep : popcntBelow bm (i + 1) = popcntBelow bm i + 1 := by simp [popcntBelow, hbit]
  (have hmono := popcntBelow_mono bm (a := i + 1) (b := 32) (by omega)); omega

/-- **Theorem 10 (`popcnt_compress_idx_insert_le`)**:
    For any slot `i < 32`, `compressIdx bm i ≤ popcnt32 bm` — proving the insertion index
    for `rt_hnode_insert` is always within `[0, children.length]`. -/
theorem popcnt_compress_idx_insert_le (bm i : Nat) (hi : i < 32) :
    compressIdx bm i ≤ popcnt32 bm := by
  (rw [compressIdx_eq_popcntBelow bm i (by omega)]); exact popcntBelow_mono bm (by omega)
private theorem compressIdx_lt_of_lt_bit (bm i j : Nat) (hi : i <= 32) (hj : j <= 32) (hlt : i < j)
    (hbit : bm.testBit i = true) : compressIdx bm i < compressIdx bm j := by
  rw [compressIdx_eq_popcntBelow bm i hi, compressIdx_eq_popcntBelow bm j hj]
  have hstep : popcntBelow bm (i + 1) = popcntBelow bm i + 1 := by simp [popcntBelow, hbit]
  (have hmono := popcntBelow_mono bm (a := i + 1) (b := j) (by omega)); omega
private theorem compressIdx_le_of_le (bm i j : Nat) (hi : i <= 32) (hj : j <= 32) (hle : i <= j) : compressIdx bm i <=
    compressIdx bm j := by
  rw [compressIdx_eq_popcntBelow bm i hi, compressIdx_eq_popcntBelow bm j hj]; exact popcntBelow_mono bm hle
private theorem compressIdx_ne_of_ne_set (bm i j : Nat) (hi : i < 32) (hj : j < 32) (hne : Ne i j)
    (hbi : bm.testBit i = true) (hbj : bm.testBit j = true) : Ne (compressIdx bm i) (compressIdx bm j) := by
  by_cases hlt : i < j; . exact Nat.ne_of_lt (compressIdx_lt_of_lt_bit bm i j (by omega) (by omega) hlt hbi)
  . exact Nat.ne_of_gt (compressIdx_lt_of_lt_bit bm j i (by omega) (by omega) (by omega) hbj)
private theorem popcntBelow_or_bitAt (bm i k : Nat) (hbit : bm.testBit i = false) :
    popcntBelow (bm ||| bitAt i) k = popcntBelow bm k + if i < k then 1 else 0 := by
  induction k with
  | zero => simp [popcntBelow] | succ k ih =>
    simp only [popcntBelow, Nat.testBit_or, testBit_bitAt, ih]; by_cases heq : i = k; . subst heq; simp [hbit]
    . by_cases hlt : i < k; . (have hlt' : i < k + 1 := by omega); simp [heq, hlt, hlt']; omega
      . (have hnotlt : Not (i < k + 1) := by omega); simp [heq, hlt, hnotlt]
private theorem popcntBelow_xor_bitAt (bm i k : Nat) (hbit : bm.testBit i = true) :
    popcntBelow (bm ^^^ bitAt i) k + (if i < k then 1 else 0) = popcntBelow bm k := by
  induction k with
  | zero => simp [popcntBelow] | succ k ih =>
    simp only [popcntBelow, Nat.testBit_xor, testBit_bitAt]; by_cases heq : i = k
    . subst heq; have hnotlt : Not (i < i) := Nat.lt_irrefl _; have hlt' : i < i + 1 := Nat.lt_succ_self _
      simp [hbit, hnotlt, hlt'] at ih |-; omega
    . by_cases hlt : i < k; . (have hlt' : i < k + 1 := by omega); simp [heq, hlt, hlt'] at ih |-; omega
      . (have hnotlt : Not (i < k + 1) := by omega); simp [heq, hlt, hnotlt] at ih |-; omega
private theorem popcntBelow_zero (k : Nat) : popcntBelow 0 k = 0 := by
  induction k with | zero => rfl | succ k ih => simp [popcntBelow, ih]
private theorem popcntBelow_bitAt (i k : Nat) : popcntBelow (bitAt i) k = if i < k then 1 else 0 := by
  (have h := popcntBelow_or_bitAt 0 i k (by simp)); simpa [popcntBelow_zero] using h
private theorem popcnt32_or_bitAt (bm i : Nat) (hi : i < 32) (hbit : bm.testBit i = false) :
    popcnt32 (bm ||| bitAt i) = popcnt32 bm + 1 := by
  unfold popcnt32; rw [popcntBelow_or_bitAt bm i 32 hbit]; simp [hi]
private theorem popcnt32_xor_bitAt (bm i : Nat) (hi : i < 32) (hbit : bm.testBit i = true) : popcnt32 (bm ^^^ bitAt i) +
    1 = popcnt32 bm := by unfold popcnt32; have h := popcntBelow_xor_bitAt bm i 32 hbit; simpa [hi] using h
private theorem popcntBelow_eq_zero_iff (bm k : Nat) :
    popcntBelow bm k = 0 ↔ ∀ j, j < k → bm.testBit j = false := by
  induction k with
  | zero => simp [popcntBelow] | succ k ih =>
    simp only [popcntBelow]; constructor
    . intro h j hj; have h1 : popcntBelow bm k = 0 := by omega
      (have h2 : (if bm.testBit k then 1 else 0) = 0 := by omega); by_cases hjk : j < k; . exact ih.mp h1 j hjk
      . (have hjeq : j = k := by omega); subst hjeq; cases hb : bm.testBit j <;> simp [hb] at h2 |-
    . intro hall; have h1 : popcntBelow bm k = 0 := ih.mpr (fun j hj => hall j (by omega))
      have h2 : bm.testBit k = false := hall k (Nat.lt_succ_self _); simp [h1, h2]
private theorem popcntBelow_surj (bm k : Nat) :
    ∀ idx, idx < popcntBelow bm k → ∃ i, i < k ∧ bm.testBit i = true ∧ popcntBelow bm i = idx := by
  induction k with
  | zero => intro idx hidx; simp [popcntBelow] at hidx | succ k ih =>
    intro idx hidx; simp only [popcntBelow] at hidx; cases hbk : bm.testBit k with
    | false =>
      simp [hbk] at hidx; cases (ih idx hidx); rename_i i hT1; cases hT1; rename_i hi hT2; cases hT2; rename_i hbi hcnt
      exact ⟨i, by omega, hbi, hcnt⟩
    | true =>
      simp [hbk] at hidx; by_cases heq : idx = popcntBelow bm k
      . exact .intro k (.intro (Nat.lt_succ_self k) (.intro hbk heq.symm))
      . cases (ih idx (by omega)); rename_i i hT1; cases hT1; rename_i hi hT2; cases hT2; rename_i hbi hcnt
        exact ⟨i, by omega, hbi, hcnt⟩
private theorem compressIdx_surj (bm idx : Nat) (hidx : idx < popcnt32 bm) :
    ∃ i, i < 32 ∧ bm.testBit i = true ∧ compressIdx bm i = idx := by
  rcases popcntBelow_surj bm 32 idx hidx with ⟨i, hi, hbi, hcnt⟩
  exact ⟨i, hi, hbi, by rw [compressIdx_eq_popcntBelow bm i (by omega), hcnt]⟩
private theorem bitAt_lt_pow32 {i : Nat} (hi : i < 32) : bitAt i < 2 ^ 32 := by
  rw [bitAt_eq_pow]; exact Nat.pow_lt_pow_right (by omega) hi
private theorem bitAt_lt_pow16 {i : Nat} (hi : i < 16) : bitAt i < 2 ^ 16 := by
  rw [bitAt_eq_pow]; exact Nat.pow_lt_pow_right (by omega) hi

/-! ### B.2 Persistent 32-Way Bitmap HAMT Data Type & Operations (Exact 64-Bit + Bit-32 Collision HNODE) -/

/-- Exact Alien 64-bit HAMT depth: 13 trie levels (shifts `0, 5, 10, ..., 60`;
    levels `0..11` use 5 bits each = 60 bits, level `12` uses top 4 bits `0..15`). -/
abbrev MAX_DEPTH : Nat := 13

/-- Exact Alien bit-32 collision HNODE bitmap flag (`1 <<< 32 = 4294967296`,
    matching `rt_hnode_merge2`/`rt_map_find_pair`/`rt_hnode_put`/`rt_hnode_del`
    in `src/xa_air_rt_w1_data.aln`). -/
abbrev COLLISION_FLAG : Nat := 4294967296

/-- Test whether an HNODE's 64-bit bitmap word carries bit-32 `COLLISION_FLAG`. -/
@[simp] def isCollisionBitmap (bm : Nat) : Bool :=
  (bm &&& COLLISION_FLAG) != 0

/-- Exact 64-bit hash value (`h mod 2^64`). -/
@[simp] def hash64 (h : Nat) : Nat :=
  h % (2 ^ 64)

/-- Extract the 5-bit slot index at `depth` from 64-bit hash `h`:
    `((h % 2^64) >>> (5 * depth)) &&& 31` (at `depth = 12`, yields top 4 bits `0..15`). -/
def chunkAt (h : Nat) (depth : Nat) : Nat :=
  (hash64 h >>> (5 * depth)) &&& 31

/-- Two 64-bit hashes share the exact same trie path on levels `0 .. depth - 1`. -/
def SamePathAt (depth h₁ h₂ : Nat) : Prop :=
  ∀ d, d < depth → chunkAt h₁ d = chunkAt h₂ d

/-- **Theorem (`collision_flag_disjoint_from_bitmap`)**:
    Bit-32 `COLLISION_FLAG = 4294967296` is strictly disjoint from every valid 32-bit
    branch bitmap (`bm < 2^32`), and tests true on `COLLISION_FLAG` itself. -/
theorem collision_flag_disjoint_from_bitmap (bm : Nat) (hbm : bm < 2 ^ 32) :
    isCollisionBitmap bm = false ∧ isCollisionBitmap COLLISION_FLAG = true := by
  constructor
  · have hzero : bm &&& COLLISION_FLAG = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      (have hcf : COLLISION_FLAG = 2 ^ 32 := by decide); rw [hcf, Nat.testBit_two_pow]; by_cases hi : 32 = i
      (. subst hi; have hlt : bm.testBit 32 = false := Nat.testBit_lt_two_pow hbm; simp [hlt]); . simp [hi]
    simp [isCollisionBitmap, hzero]
  . decide
private theorem chunkAt_eq_mod (h depth : Nat) : chunkAt h depth = (hash64 h >>> (5 * depth)) % 32 := by
  unfold chunkAt; (have h31 : (31 : Nat) = 2 ^ 5 - 1 := by decide); rw [h31, Nat.and_two_pow_sub_one_eq_mod]
private theorem chunkAt_lt_32 (h depth : Nat) : chunkAt h depth < 32 := by
  rw [chunkAt_eq_mod]; exact Nat.mod_lt _ (by omega)

/-- **Theorem (`chunkAt_level12_lt_16`)**:
    At the final 64-bit trie level (`depth = 12`, shift `60`), `chunkAt h 12` extracts
    strictly the top 4 hash bits (`0 .. 15`). -/
theorem chunkAt_level12_lt_16 (h : Nat) : chunkAt h 12 < 16 := by
  rw [chunkAt_eq_mod]; have h64 : hash64 h < 2 ^ 64 := Nat.mod_lt h (by decide)
  (have hshr : hash64 h >>> (5 * 12) = hash64 h / 2 ^ 60 := by rw [Nat.shiftRight_eq_div_pow]); rw [hshr]
  (have hlt16 : hash64 h / 2 ^ 60 < 16 := by omega); (rw [Nat.mod_eq_of_lt (by omega)]); exact hlt16
private theorem chunkAt_testBit (h depth r : Nat) : (chunkAt h depth).testBit r =
    (decide (r < 5) && (decide (5 * depth + r < 64) && h.testBit (5 * depth + r))) := by
  rw [chunkAt_eq_mod]; have h32 : (32 : Nat) = 2 ^ 5 := by decide
  rw [h32, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp only [hash64, Nat.testBit_mod_two_pow]
private theorem samePathAt_13_iff_hash64_eq (h1 h2 : Nat) : SamePathAt MAX_DEPTH h1 h2 <-> hash64 h1 = hash64 h2 := by
  constructor
  . intro hsame; apply Nat.eq_of_testBit_eq; intro b; simp only [hash64, Nat.testBit_mod_two_pow]; by_cases hb : b < 64
    . simp only [hb, decide_true, Bool.true_and]; let d := b / 5; let r := b % 5; have hd : d < 13 := by omega
      (have hr : r < 5 := by omega); have hbr : 5 * d + r = b := by omega
      have hc := congrArg (fun x => x.testBit r) (hsame d hd)
      simp only [chunkAt_testBit, hr, hbr, hb, decide_true, Bool.true_and] at hc; exact hc
    . simp [hb]
  . intro heq d hd; have hd13 : d < 13 := hd; apply Nat.eq_of_testBit_eq; intro r; simp only [chunkAt_testBit]
    by_cases hr : r < 5
    . by_cases hlt64 : 5 * d + r < 64
      . simp only [hr, hlt64, decide_true, Bool.true_and]; have hb := congrArg (fun x => x.testBit (5 * d + r)) heq
        simp only [hash64, Nat.testBit_mod_two_pow, hlt64, decide_true, Bool.true_and] at hb; exact hb
      . simp [hr, hlt64]
    . simp [hr]
private theorem samePathAt_zero (h1 h2 : Nat) : SamePathAt 0 h1 h2 := by intro d hd; omega
private theorem samePathAt_succ {depth h1 h2 : Nat}
    (hs : SamePathAt depth h1 h2) (hc : chunkAt h1 depth = chunkAt h2 depth) :
    SamePathAt (depth + 1) h1 h2 := by
  intro d hd; by_cases hlt : d < depth; . exact hs d hlt
  . (have hdeq : d = depth := by omega); subst hdeq; exact hc
private theorem samePathAt_symm {depth h₁ h₂ : Nat} (h : SamePathAt depth h₁ h₂) :
    SamePathAt depth h₂ h₁ := fun d hd => (h d hd).symm
private theorem samePathAt_trans {depth h₁ h₂ h₃ : Nat}
    (h₁₂ : SamePathAt depth h₁ h₂) (h₂₃ : SamePathAt depth h₂ h₃) :
    SamePathAt depth h₁ h₃ := fun d hd => (h₁₂ d hd).trans (h₂₃ d hd)
private theorem chunkAt_eq_of_hash64_eq {h1 h2 depth : Nat}
    (heq : hash64 h1 = hash64 h2) (hd : depth < MAX_DEPTH) :
    chunkAt h1 depth = chunkAt h2 depth :=
  (samePathAt_13_iff_hash64_eq h1 h2).mpr heq depth hd

/-- Persistent 32-way bitmap-indexed HAMT algebraic data type matching `src/xa_air_rt_w1_data.aln`:
    - `empty`                : `nil` (empty map root)
    - `leaf h k v`           : single `(k . v)` cons-pair leaf
    - `collision bm h bucket`: bit-32 `COLLISION_FLAG` HNODE at depth 13 holding colliding `(k, v)` pairs
    - `branch bm children`   : 32-way compressed bitmap HNODE (`bm < 2^32`) at depth `< 13`. -/
inductive Hamt (K V : Type) where
  | empty
  | leaf (h : Nat) (k : K) (v : V)
  | collision (bm : Nat) (h : Nat) (bucket : List (K × V))
  | branch (bm : Nat) (children : List (Hamt K V))

/-! #### Collision-Bucket & Compressed-Array List Helpers -/

def bucketGet [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else bucketGet rest k
def bucketPut [DecidableEq K] : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k' = k then (k, v) :: rest
      else (k', v') :: bucketPut rest k v
def bucketDel [DecidableEq K] : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k =>
      if k' = k then rest
      else (k', v') :: bucketDel rest k
private theorem bucketGet_none_of_not_mem [DecidableEq K] (b : List (K × V)) (k : K)
    (h : k ∉ b.map Prod.fst) : bucketGet b k = none := by
  induction b with
  | nil => rfl | cons p rest ih =>
    cases p; rename_i k' v'; simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [bucketGet, Ne.symm h.1, reduceIte]; exact ih h.2
private theorem bucketGet_some_mem_keys [DecidableEq K] (b : List (K × V)) (k : K) (v : V)
    (h : bucketGet b k = some v) : k ∈ b.map Prod.fst := by
  induction b with
  | nil => simp [bucketGet] at h | cons p rest ih =>
    cases p; rename_i k' v'; simp only [bucketGet] at h; split at h
    (. rename_i heq; subst heq; exact List.mem_cons_self); . exact List.mem_cons_of_mem _ (ih h)
private theorem bucketGet_append_left [DecidableEq K] (b₁ b₂ : List (K × V)) (k : K)
    (h : k ∉ b₂.map Prod.fst) : bucketGet (b₁ ++ b₂) k = bucketGet b₁ k := by
  induction b₁ with
  | nil => simp [bucketGet, bucketGet_none_of_not_mem b₂ k h]
  | cons p rest ih => cases p; rename_i k' v'; simp only [List.cons_append, bucketGet]; split; (. rfl); . exact ih
private theorem bucketGet_append_right [DecidableEq K] (b₁ b₂ : List (K × V)) (k : K)
    (h : k ∉ b₁.map Prod.fst) : bucketGet (b₁ ++ b₂) k = bucketGet b₂ k := by
  induction b₁ with
  | nil => rfl | cons p rest ih =>
    cases p; rename_i k' v'; simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, bucketGet, Ne.symm h.1, reduceIte]; exact ih h.2
private theorem bucketPut_ne_nil [DecidableEq K] (b : List (K × V)) (k : K) (v : V) :
    bucketPut b k v ≠ [] := by
  cases b with | nil => simp [bucketPut] | cons p rest => cases p; rename_i k' v'; simp only [bucketPut]; split <;> simp
private theorem mem_bucketPut [DecidableEq K] (b : List (K × V)) (k : K) (v : V) (p : K × V)
    (hp : p ∈ bucketPut b k v) : p = (k, v) ∨ p ∈ b := by
  induction b with
  | nil => simp only [bucketPut, List.mem_singleton] at hp; exact Or.inl hp | cons q rest ih =>
    cases q; rename_i k' v'; simp only [bucketPut] at hp; split at hp
    . (rcases List.mem_cons.mp hp with rfl | hr); (. exact Or.inl rfl); . exact Or.inr (List.mem_cons_of_mem _ hr)
    . (rcases List.mem_cons.mp hp with rfl | hr); . exact Or.inr List.mem_cons_self
      . (rcases ih hr with rfl | hmem); (. exact Or.inl rfl); . exact Or.inr (List.mem_cons_of_mem _ hmem)
private theorem mem_map_fst_bucketPut [DecidableEq K] (b : List (K × V)) (k : K) (v : V) (x : K) :
    x ∈ (bucketPut b k v).map Prod.fst ↔ x = k ∨ x ∈ b.map Prod.fst := by
  induction b with
  | nil => simp [bucketPut] | cons p rest ih =>
    cases p; rename_i k' v'; simp only [bucketPut]; split
    . rename_i heq; subst heq; simp only [List.map_cons, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩
    . simp only [List.map_cons, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun he => Or.inr (Or.inl he))
                             (fun h2 => h2.elim Or.inl (fun hm => Or.inr (Or.inr hm))),
             fun h => h.elim (fun he => Or.inr (Or.inl he))
                             (fun h2 => h2.elim Or.inl (fun hm => Or.inr (Or.inr hm)))⟩
private theorem bucketPut_nodup [DecidableEq K] (b : List (K × V)) (k : K) (v : V)
    (hnd : (b.map Prod.fst).Nodup) : ((bucketPut b k v).map Prod.fst).Nodup := by
  induction b with
  | nil => simp [bucketPut] | cons p rest ih =>
    cases p; rename_i k' v'; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [bucketPut]; split
    . rename_i heq; subst heq; simp [List.nodup_cons, hnd.1, hnd.2]
    . rename_i hne; simp only [List.map_cons, List.nodup_cons, mem_map_fst_bucketPut, not_or]
      exact ⟨⟨hne, hnd.1⟩, ih hnd.2⟩
private theorem bucketGet_put_same [DecidableEq K] (b : List (K × V)) (k : K) (v : V) :
    bucketGet (bucketPut b k v) k = some v := by
  induction b with
  | nil => simp [bucketPut, bucketGet] | cons p rest ih =>
    cases p; rename_i k' v'; simp only [bucketPut]; split; . simp [bucketGet]
    . rename_i hne; simp [bucketGet, hne, ih]
private theorem bucketGet_put_other [DecidableEq K] (b : List (K × V)) (k₁ k₂ : K) (v : V)
    (hne : k₁ ≠ k₂) : bucketGet (bucketPut b k₁ v) k₂ = bucketGet b k₂ := by
  induction b with
  | nil => simp [bucketPut, bucketGet, hne] | cons p rest ih =>
    cases p; rename_i k' v'; simp only [bucketPut]; split; . rename_i heq; subst heq; simp [bucketGet, hne]
    . simp only [bucketGet]; split; (. rfl); . exact ih
private theorem mem_bucketDel [DecidableEq K] (b : List (K × V)) (k : K) (p : K × V)
    (hp : p ∈ bucketDel b k) : p ∈ b := by
  induction b with
  | nil => simp [bucketDel] at hp | cons q rest ih =>
    cases q; rename_i k' v'; simp only [bucketDel] at hp; split at hp; . exact List.mem_cons_of_mem _ hp
    . (rcases List.mem_cons.mp hp with rfl | hr); (. exact List.mem_cons_self); . exact List.mem_cons_of_mem _ (ih hr)
private theorem mem_map_fst_bucketDel_sub [DecidableEq K] (b : List (K × V)) (k x : K)
    (hx : x ∈ (bucketDel b k).map Prod.fst) : x ∈ b.map Prod.fst := by
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  exact List.mem_map.mpr ⟨p, mem_bucketDel b k p hp, rfl⟩
private theorem bucketDel_nodup [DecidableEq K] (b : List (K × V)) (k : K)
    (hnd : (b.map Prod.fst).Nodup) : ((bucketDel b k).map Prod.fst).Nodup := by
  induction b with
  | nil => simp [bucketDel] | cons p rest ih =>
    cases p; rename_i k' v'; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [bucketDel]; split
    . exact hnd.2
    . simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (mem_map_fst_bucketDel_sub rest k k' hmem), ih hnd.2⟩
private theorem bucketGet_del_same [DecidableEq K] (b : List (K × V)) (k : K)
    (hnd : (b.map Prod.fst).Nodup) : bucketGet (bucketDel b k) k = none := by
  induction b with
  | nil => rfl | cons p rest ih =>
    cases p; rename_i k' v'; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [bucketDel]; split
    . rename_i heq; subst heq; exact bucketGet_none_of_not_mem rest k' hnd.1
    . rename_i hne; simp [bucketGet, hne, ih hnd.2]
private theorem bucketGet_del_other [DecidableEq K] (b : List (K × V)) (k₁ k₂ : K)
    (hne : k₁ ≠ k₂) : bucketGet (bucketDel b k₁) k₂ = bucketGet b k₂ := by
  induction b with
  | nil => rfl | cons p rest ih =>
    cases p; rename_i k' v'; simp only [bucketDel]; split; . rename_i heq; subst heq; simp [bucketGet, hne]
    . simp only [bucketGet]; split; (. rfl); . exact ih

/-- Replace element at index `n` in a list (models `rt_hnode_replace`). -/
def listReplaceAt : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listReplaceAt xs n v

/-- Insert element at index `n` in a list (models `rt_hnode_insert`). -/
def listInsertAt : List α → Nat → α → List α
  | xs, 0, v => v :: xs
  | [], _ + 1, v => [v]
  | x :: xs, n + 1, v => x :: listInsertAt xs n v

/-- Remove element at index `n` from a list (models `rt_hnode_remove`). -/
def listRemoveAt : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: listRemoveAt xs n
private theorem listReplaceAt_length (xs : List a) (n : Nat) (v : a) : (listReplaceAt xs n v).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl | cons x xs ih => cases n with | zero => rfl | succ n => simp [listReplaceAt, ih]
private theorem listReplaceAt_getElem?_self (xs : List a) (n : Nat) (v : a)
    (hn : n < xs.length) : (listReplaceAt xs n v)[n]? = some v := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih => cases n with | zero => rfl | succ n => simp only [List.length_cons] at hn; exact ih n (by omega)
private theorem listReplaceAt_getElem?_ne (xs : List a) (n j : Nat) (v : a)
    (hne : j ≠ n) : (listReplaceAt xs n v)[j]? = xs[j]? := by
  induction xs generalizing n j with
  | nil => rfl | cons x xs ih =>
    cases n with
    | zero => cases j with | zero => exact absurd rfl hne | succ j => rfl
    | succ n => cases j with | zero => rfl | succ j => exact ih n j (by omega)
private theorem mem_listReplaceAt (xs : List a) (n : Nat) (v y : a)
    (hy : y ∈ listReplaceAt xs n v) : y = v ∨ y ∈ xs := by
  induction xs generalizing n with
  | nil => simp [listReplaceAt] at hy | cons x xs ih =>
    cases n with
    | zero =>
      (rcases List.mem_cons.mp hy with rfl | hr); (. exact Or.inl rfl); . exact Or.inr (List.mem_cons_of_mem _ hr)
    | succ n =>
      (rcases List.mem_cons.mp hy with rfl | hr); . exact Or.inr List.mem_cons_self
      . (rcases ih n hr with rfl | hmem); (. exact Or.inl rfl); . exact Or.inr (List.mem_cons_of_mem _ hmem)
private theorem listInsertAt_length (xs : List a) (n : Nat) (v : a)
    (hn : n ≤ xs.length) : (listInsertAt xs n v).length = xs.length + 1 := by
  induction xs generalizing n with
  | nil => (have : n = 0 := by simp at hn; exact hn); subst this; rfl | cons x xs ih =>
    cases n with | zero => rfl | succ n => simp only [List.length_cons] at hn; simp [listInsertAt, ih n (by omega)]
private theorem listInsertAt_getElem?_self (xs : List a) (n : Nat) (v : a)
    (hn : n ≤ xs.length) : (listInsertAt xs n v)[n]? = some v := by
  induction xs generalizing n with
  | nil => (have : n = 0 := by simp at hn; exact hn); subst this; rfl
  | cons x xs ih => cases n with | zero => rfl | succ n => simp only [List.length_cons] at hn; exact ih n (by omega)
private theorem listInsertAt_getElem?_lt (xs : List a) (n j : Nat) (v : a)
    (hj : j < n) (hn : n ≤ xs.length) : (listInsertAt xs n v)[j]? = xs[j]? := by
  induction xs generalizing n j with
  | nil => simp at hn; omega | cons x xs ih =>
    cases n with
    | zero => omega | succ n =>
      cases j with | zero => rfl | succ j => simp only [List.length_cons] at hn; exact ih n j (by omega) (by omega)
private theorem listInsertAt_getElem?_ge (xs : List a) (n j : Nat) (v : a)
    (hj : n ≤ j) (hn : n ≤ xs.length) : (listInsertAt xs n v)[j + 1]? = xs[j]? := by
  induction xs generalizing n j with
  | nil => (have : n = 0 := by simp at hn; exact hn); subst this; rfl | cons x xs ih =>
    cases n with
    | zero => rfl | succ n =>
      cases j with | zero => omega | succ j => simp only [List.length_cons] at hn; exact ih n j (by omega) (by omega)
private theorem mem_listInsertAt (xs : List a) (n : Nat) (v y : a)
    (hy : y ∈ listInsertAt xs n v) : y = v ∨ y ∈ xs := by
  induction xs generalizing n with
  | nil => cases n <;> simp [listInsertAt] at hy <;> exact Or.inl hy | cons x xs ih =>
    cases n with
    | zero => (rcases List.mem_cons.mp hy with rfl | hr); (. exact Or.inl rfl); . exact Or.inr hr
    | succ n =>
      (rcases List.mem_cons.mp hy with rfl | hr); . exact Or.inr List.mem_cons_self
      . (rcases ih n hr with rfl | hmem); (. exact Or.inl rfl); . exact Or.inr (List.mem_cons_of_mem _ hmem)
private theorem listRemoveAt_length (xs : List a) (n : Nat)
    (hn : n < xs.length) : (listRemoveAt xs n).length + 1 = xs.length := by
  induction xs generalizing n with
  | nil => simp at hn | cons x xs ih =>
    cases n with
    | zero => simp [listRemoveAt]
    | succ n => simp only [List.length_cons] at hn; (have h := ih n (by omega)); simp [listRemoveAt]; omega
private theorem listRemoveAt_getElem?_lt (xs : List a) (n j : Nat) (hj : j < n) : (listRemoveAt xs n)[j]? = xs[j]? := by
  induction xs generalizing n j with
  | nil => rfl | cons x xs ih =>
    cases n with | zero => omega | succ n => cases j with | zero => rfl | succ j => exact ih n j (by omega)
private theorem listRemoveAt_getElem?_ge (xs : List a) (n j : Nat)
    (hj : n ≤ j) : (listRemoveAt xs n)[j]? = xs[j + 1]? := by
  induction xs generalizing n j with
  | nil => rfl | cons x xs ih =>
    cases n with | zero => rfl | succ n => cases j with | zero => omega | succ j => exact ih n j (by omega)
private theorem mem_listRemoveAt (xs : List a) (n : Nat) (y : a)
    (hy : y ∈ listRemoveAt xs n) : y ∈ xs := by
  induction xs generalizing n with
  | nil => simp [listRemoveAt] at hy | cons x xs ih =>
    cases n with
    | zero => exact List.mem_cons_of_mem _ hy | succ n =>
      (rcases List.mem_cons.mp hy with rfl | hr); . exact List.mem_cons_self
      . exact List.mem_cons_of_mem _ (ih n hr)

/-! #### Structural Invariants `AllLeaves`, `ValidHamtAt`, `ValidHamt` -/

/-- Every `leaf h _ _` and `collision _ h _` inside a HAMT subtree satisfies predicate `P h`. -/
def AllLeaves (P : Nat → Prop) : Hamt K V → Prop
  | .empty => True
  | .leaf h _ _ => P h
  | .collision _ h _ => P h
  | .branch _ children => AllLeavesList P children
where
  AllLeavesList (P : Nat → Prop) : List (Hamt K V) → Prop
    | [] => True
    | c :: cs => AllLeaves P c ∧ AllLeavesList P cs
private theorem allLeavesList_iff (P : Nat → Prop) (cs : List (Hamt K V)) :
    AllLeaves.AllLeavesList P cs ↔ ∀ c ∈ cs, AllLeaves P c := by
  induction cs with
  | nil => simp [AllLeaves.AllLeavesList] | cons c cs ih =>
    simp only [AllLeaves.AllLeavesList, ih, List.mem_cons]
    exact ⟨fun ⟨hc, hcs⟩ x hx => hx.elim (fun he => he ▸ hc) (hcs x),
           fun h => ⟨h c (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩
private theorem allLeaves_mono {P Q : Nat → Prop} (himp : ∀ h, P h → Q h) :
    ∀ m : Hamt K V, AllLeaves P m → AllLeaves Q m
  | .empty, _ => trivial
  | .leaf h _ _, hp => himp h hp
  | .collision _ h _, hp => himp h hp
  | .branch _ children, hp => by
      simp only [AllLeaves, allLeavesList_iff] at hp ⊢
      intro c hc
      exact allLeaves_mono himp c (hp c hc)
termination_by m => sizeOf m
private theorem allLeaves_and {P Q : Nat → Prop} :
    ∀ m : Hamt K V, AllLeaves P m → AllLeaves Q m → AllLeaves (fun h => P h ∧ Q h) m
  | .empty, _, _ => trivial
  | .leaf _ _ _, hp, hq => ⟨hp, hq⟩
  | .collision _ _ _, hp, hq => ⟨hp, hq⟩
  | .branch _ children, hp, hq => by
      simp only [AllLeaves, allLeavesList_iff] at hp hq ⊢
      intro c hc
      exact allLeaves_and c (hp c hc) (hq c hc)
termination_by m => sizeOf m

/-- Structural validity of a 64-bit HAMT subtree at trie `depth`:
    - `depth ≤ 13` (branches strictly `< 13`: levels `0..11` use 5 bits, level `12` uses 4 bits `0..15`)
    - `leaf h k v`: single `(k . v)` pair whose 64-bit hash matches `hash64 h`
    - `collision bm h bucket`: bit-32 `COLLISION_FLAG` (`4294967296`) HNODE strictly at `depth = 13`,
      non-empty, duplicate-free bucket where all keys share the exact same 64-bit hash `hash64 h`
    - `branch bm children`: 32-bit bitmap (`bm < 2^32`, bit 32 clear; at `depth = 12`, `bm < 2^16`),
      `children.length = popcnt32 bm`, every present child at slot `i` is valid at `depth + 1`
      and all its leaves/collisions have `chunkAt h depth = i`. -/
def ValidHamtAt (hash : K → Nat) (depth : Nat) : Hamt K V → Prop
  | .empty => depth ≤ MAX_DEPTH
  | .leaf h k _ =>
      depth ≤ MAX_DEPTH ∧
      hash64 (hash k) = hash64 h
  | .collision bm h bucket =>
      depth = MAX_DEPTH ∧
      bm = COLLISION_FLAG ∧
      bucket ≠ [] ∧
      (bucket.map Prod.fst).Nodup ∧
      ∀ p ∈ bucket, hash64 (hash p.1) = hash64 h
  | .branch bm children =>
      if _h : depth < MAX_DEPTH then
        bm < 2 ^ 32 ∧
        (depth = 12 → bm < 2 ^ 16) ∧
        children.length = popcnt32 bm ∧
        ∀ i, i < 32 → bm.testBit i = true →
          ∃ c, children[compressIdx bm i]? = some c ∧
            ValidHamtAt hash (depth + 1) c ∧
            AllLeaves (fun h => chunkAt h depth = i) c
      else
        False
termination_by MAX_DEPTH - depth

/-- Root-level HAMT structural validity (`depth = 0`). -/
def ValidHamt (hash : K → Nat) (m : Hamt K V) : Prop :=
  ValidHamtAt hash 0 m

/-- Predicate indicating whether a HAMT contains a bit-32 `COLLISION_FLAG` collision HNODE. -/
def containsCollisionHNode : Hamt K V → Prop
  | .empty => False
  | .leaf _ _ _ => False
  | .collision bm _ _ => bm = COLLISION_FLAG ∧ isCollisionBitmap bm = true
  | .branch _ children => containsCollisionHNodeList children
where
  containsCollisionHNodeList : List (Hamt K V) → Prop
    | [] => False
    | c :: cs => containsCollisionHNode c ∨ containsCollisionHNodeList cs

/-! #### HAMT Operations (`hamtGet`, `hamtPut`, `hamtDel`, `hamtMerge`) -/

/-- Build a 2-child branch at distinct slots `i₁ ≠ i₂` in sorted compressed-index order
    (models `rt_hnode_mk2` in `rt_hnode_merge2`). -/
def makeTwoBranch (i₁ i₂ : Nat) (c₁ c₂ : Hamt K V) : Hamt K V :=
  let bm := bitAt i₁ ||| bitAt i₂
  if i₁ < i₂ then .branch bm [c₁, c₂]
  else .branch bm [c₂, c₁]

/-- Split two distinct-key leaves into a minimal 64-bit trie subtree, falling back at
    `depth = 13` (`shift = 65`) to a bit-32 `COLLISION_FLAG = 4294967296` collision HNODE
    (models `rt_hnode_merge2` in `src/xa_air_rt_w1_data.aln`). -/
def splitLeaves (depth : Nat) (h₁ : Nat) (k₁ : K) (v₁ : V)
    (h₂ : Nat) (k₂ : K) (v₂ : V) : Hamt K V :=
  if _h : depth < MAX_DEPTH then
    let i₁ := chunkAt h₁ depth
    let i₂ := chunkAt h₂ depth
    if i₁ = i₂ then
      .branch (bitAt i₁) [splitLeaves (depth + 1) h₁ k₁ v₁ h₂ k₂ v₂]
    else
      makeTwoBranch i₁ i₂ (.leaf h₁ k₁ v₁) (.leaf h₂ k₂ v₂)
  else
    .collision COLLISION_FLAG h₁ [(k₁, v₁), (k₂, v₂)]
termination_by MAX_DEPTH - depth

/-- HAMT lookup at `depth` (models `rt_map_find_pair` / `rt_b_map_get`). -/
def hamtGetAt [DecidableEq K] (hash : K → Nat) (depth : Nat) : Hamt K V → K → Option V
  | .empty, _ => none
  | .leaf _ k' v', k => if k' = k then some v' else none
  | .collision bm _ bucket, k =>
      if isCollisionBitmap bm then bucketGet bucket k else none
  | .branch bm children, k =>
      if _h : depth < MAX_DEPTH then
        if isCollisionBitmap bm then none
        else
          let i := chunkAt (hash k) depth
          if bm.testBit i then
            match children[compressIdx bm i]? with
            | some child => hamtGetAt hash (depth + 1) child k
            | none => none
          else
            none
      else
        none
termination_by MAX_DEPTH - depth

/-- Root-level HAMT lookup (`rt_b_map_get`). -/
def hamtGet [DecidableEq K] (hash : K → Nat) (m : Hamt K V) (k : K) : Option V :=
  hamtGetAt hash 0 m k

/-- Persistent HAMT insertion/update at `depth` (models `rt_hnode_put` / `rt_b_map_put`). -/
def hamtPutAt [DecidableEq K] (hash : K → Nat) (depth : Nat) : Hamt K V → K → V → Hamt K V
  | .empty, k, v => .leaf (hash k) k v
  | .leaf h k' v', k, v =>
      if k' = k then
        .leaf h k v
      else
        splitLeaves depth h k' v' (hash k) k v
  | .collision bm h bucket, k, v =>
      if isCollisionBitmap bm then
        .collision COLLISION_FLAG h (bucketPut bucket k v)
      else
        .collision bm h bucket
  | .branch bm children, k, v =>
      if _h : depth < MAX_DEPTH then
        let i := chunkAt (hash k) depth
        let idx := compressIdx bm i
        if bm.testBit i then
          match children[idx]? with
          | some child =>
              let child' := hamtPutAt hash (depth + 1) child k v
              .branch bm (listReplaceAt children idx child')
          | none => .branch bm children
        else
          let bm' := bm ||| bitAt i
          let child' := .leaf (hash k) k v
          .branch bm' (listInsertAt children idx child')
      else
        .branch bm children
termination_by MAX_DEPTH - depth

/-- Root-level persistent HAMT insertion/update (`rt_b_map_put`). -/
def hamtPut [DecidableEq K] (hash : K → Nat) (m : Hamt K V) (k : K) (v : V) : Hamt K V :=
  hamtPutAt hash 0 m k v

/-- Persistent HAMT deletion at `depth` (models `rt_hnode_del` / `rt_b_map_del`). -/
def hamtDelAt [DecidableEq K] (hash : K → Nat) (depth : Nat) : Hamt K V → K → Hamt K V
  | .empty, _ => .empty
  | .leaf h k' v', k =>
      if k' = k then .empty else .leaf h k' v'
  | .collision bm h bucket, k =>
      if isCollisionBitmap bm then
        match bucketDel bucket k with
        | [] => .empty
        | [(k', v')] => .leaf h k' v'
        | bucket' => .collision COLLISION_FLAG h bucket'
      else
        .collision bm h bucket
  | .branch bm children, k =>
      if _h : depth < MAX_DEPTH then
        let i := chunkAt (hash k) depth
        let idx := compressIdx bm i
        if bm.testBit i then
          match children[idx]? with
          | some child =>
              let child' := hamtDelAt hash (depth + 1) child k
              match child' with
              | .empty =>
                  let bm' := bm ^^^ bitAt i
                  let children' := listRemoveAt children idx
                  if children'.isEmpty then .empty else .branch bm' children'
              | _ =>
                  .branch bm (listReplaceAt children idx child')
          | none => .branch bm children
        else
          .branch bm children
      else
        .branch bm children
termination_by MAX_DEPTH - depth

/-- Root-level persistent HAMT deletion (`rt_b_map_del`). -/
def hamtDel [DecidableEq K] (hash : K → Nat) (m : Hamt K V) (k : K) : Hamt K V :=
  hamtDelAt hash 0 m k

/-- Flatten all `(K, V)` entries stored in a HAMT (models `rt_hnode_merge_into` traversal). -/
def hamtEntries : Hamt K V → List (K × V)
  | .empty => []
  | .leaf _ k v => [(k, v)]
  | .collision _ _ bucket => bucket
  | .branch _ children => hamtEntriesList children
where
  hamtEntriesList : List (Hamt K V) → List (K × V)
    | [] => []
    | c :: cs => hamtEntries c ++ hamtEntriesList cs

/-- Fold a list of `(K, V)` pairs into a HAMT via `hamtPut`. -/
def hamtPutList [DecidableEq K] (hash : K → Nat) (m : Hamt K V) : List (K × V) → Hamt K V
  | [] => m
  | (k, v) :: rest => hamtPutList hash (hamtPut hash m k v) rest

/-- Right-biased persistent HAMT merge (`b` overrides `a`), matching `rt_b_map_merge`. -/
def hamtMerge [DecidableEq K] (hash : K → Nat) (a b : Hamt K V) : Hamt K V :=
  hamtPutList hash a (hamtEntries b)

/-! ### B.3 Structural Validity & `AllLeaves` Preservation -/

private theorem ite_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split; (. rfl); . contradiction
private theorem ite_neg {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split; (. contradiction); . rfl
private theorem makeTwoBranch_valid (hash : K -> Nat) (depth i1 i2 : Nat)
    (hd : depth < MAX_DEPTH) (hi1 : i1 < 32) (hi2 : i2 < 32)
    (hi112 : depth = 12 -> i1 < 16) (hi212 : depth = 12 -> i2 < 16) (hne : Ne i1 i2)
    (c1 c2 : Hamt K V)
    (hv1 : ValidHamtAt hash (depth + 1) c1) (hv2 : ValidHamtAt hash (depth + 1) c2)
    (hl1 : AllLeaves (fun h => chunkAt h depth = i1) c1)
    (hl2 : AllLeaves (fun h => chunkAt h depth = i2) c2) :
    ValidHamtAt hash depth (makeTwoBranch i1 i2 c1 c2) := by
  unfold makeTwoBranch
  have hbmLt : (bitAt i1 ||| bitAt i2) < 2 ^ 32 := Nat.or_lt_two_pow (bitAt_lt_pow32 hi1) (bitAt_lt_pow32 hi2)
  have hbm12 : depth = 12 -> (bitAt i1 ||| bitAt i2) < 2 ^ 16 := fun h12 =>
    Nat.or_lt_two_pow (bitAt_lt_pow16 (hi112 h12)) (bitAt_lt_pow16 (hi212 h12))
  have hbit12 : (bitAt i1).testBit i2 = false := by rw [testBit_bitAt]; simp [hne]
  have hpop : popcnt32 (bitAt i1 ||| bitAt i2) = 2 := by
    rw [popcnt32_or_bitAt (bitAt i1) i2 hi2 hbit12]; unfold popcnt32; rw [popcntBelow_bitAt]; simp [hi1]
  split
  . rename_i hlt; rw [ValidHamtAt.eq_def]; simp only [hd, reduceDIte]
    refine ⟨hbmLt, hbm12, by simp [hpop], fun j hj hbj => ?_⟩
    rw [Nat.testBit_or, testBit_bitAt, testBit_bitAt] at hbj; have hcases : j = i1 \/ j = i2 := by grind
    rcases hcases with hj1 | hj2
    . subst j; have hidx : compressIdx (bitAt i1 ||| bitAt i2) i1 = 0 := by
        rw [compressIdx_eq_popcntBelow _ i1 (by omega), popcntBelow_or_bitAt (bitAt i1) i2 i1 hbit12, popcntBelow_bitAt]
        have hnot1 : Not (i1 < i1) := Nat.lt_irrefl _; (have hnot2 : Not (i2 < i1) := by omega); simp [hnot1, hnot2]
      exact .intro c1 (.intro (by rw [hidx]; rfl) (.intro hv1 hl1))
    . subst j; have hidx : compressIdx (bitAt i1 ||| bitAt i2) i2 = 1 := by
        rw [compressIdx_eq_popcntBelow _ i2 (by omega), popcntBelow_or_bitAt (bitAt i1) i2 i2 hbit12, popcntBelow_bitAt]
        have hnot2 : Not (i2 < i2) := Nat.lt_irrefl _; simp [hlt, hnot2]
      exact .intro c2 (.intro (by rw [hidx]; rfl) (.intro hv2 hl2))
  . rename_i hge; (have hgt : i2 < i1 := by omega); rw [ValidHamtAt.eq_def]; simp only [hd, reduceDIte]
    refine ⟨hbmLt, hbm12, by simp [hpop], fun j hj hbj => ?_⟩
    rw [Nat.testBit_or, testBit_bitAt, testBit_bitAt] at hbj; have hcases : j = i1 \/ j = i2 := by grind
    rcases hcases with hj1 | hj2
    . subst j; have hidx : compressIdx (bitAt i1 ||| bitAt i2) i1 = 1 := by
        rw [compressIdx_eq_popcntBelow _ i1 (by omega), popcntBelow_or_bitAt (bitAt i1) i2 i1 hbit12, popcntBelow_bitAt]
        have hnot1 : Not (i1 < i1) := Nat.lt_irrefl _; simp [hnot1, hgt]
      exact .intro c1 (.intro (by rw [hidx]; rfl) (.intro hv1 hl1))
    . subst j; have hidx : compressIdx (bitAt i1 ||| bitAt i2) i2 = 0 := by
        rw [compressIdx_eq_popcntBelow _ i2 (by omega), popcntBelow_or_bitAt (bitAt i1) i2 i2 hbit12, popcntBelow_bitAt]
        (have hnot1 : Not (i1 < i2) := by omega); have hnot2 : Not (i2 < i2) := Nat.lt_irrefl _; simp [hnot1, hnot2]
      exact .intro c2 (.intro (by rw [hidx]; rfl) (.intro hv2 hl2))
private theorem makeTwoBranch_allLeaves (P : Nat -> Prop) (i1 i2 : Nat) (c1 c2 : Hamt K V) (h1 : AllLeaves P c1)
    (h2 : AllLeaves P c2) : AllLeaves P (makeTwoBranch i1 i2 c1 c2) := by
  unfold makeTwoBranch; split <;> simp [AllLeaves, AllLeaves.AllLeavesList, h1, h2]
private theorem splitLeaves_allLeaves (P : Nat -> Prop) (depth h1 : Nat) (k1 : K) (v1 : V) (h2 : Nat) (k2 : K) (v2 : V)
    (hp1 : P h1) (hp2 : P h2) : AllLeaves P (splitLeaves depth h1 k1 v1 h2 k2 v2) := by
  unfold splitLeaves; split
  . dsimp only; split
    . simp only [AllLeaves, AllLeaves.AllLeavesList]
      exact .intro (splitLeaves_allLeaves P (depth + 1) h1 k1 v1 h2 k2 v2 hp1 hp2) trivial
    . exact makeTwoBranch_allLeaves P _ _ _ _ hp1 hp2
  . exact hp1
termination_by MAX_DEPTH - depth
private theorem splitLeaves_valid (hash : K -> Nat) (depth h1 : Nat) (k1 : K) (v1 : V) (h2 : Nat) (k2 : K) (v2 : V)
    (hd : depth <= MAX_DEPTH) (hsame : SamePathAt depth h1 h2) (hkne : Ne k1 k2) (hh1 : hash64 (hash k1) = hash64 h1)
    (hh2 : hash64 (hash k2) = hash64 h2) : ValidHamtAt hash depth (splitLeaves depth h1 k1 v1 h2 k2 v2) := by
  unfold splitLeaves; by_cases hlt : depth < MAX_DEPTH
  . simp only [hlt, reduceDIte]; by_cases hchk : chunkAt h1 depth = chunkAt h2 depth
    . rw [ite_pos hchk]; have hsame' : SamePathAt (depth + 1) h1 h2 := samePathAt_succ hsame hchk
      have hrec := splitLeaves_valid hash (depth + 1) h1 k1 v1 h2 k2 v2 (by omega) hsame' hkne hh1 hh2
      have hall := splitLeaves_allLeaves (fun h => chunkAt h depth = chunkAt h1 depth)
        (depth + 1) h1 k1 v1 h2 k2 v2 rfl hchk.symm
      have hi1Lt : chunkAt h1 depth < 32 := chunkAt_lt_32 h1 depth
      have hbm12 : depth = 12 -> bitAt (chunkAt h1 depth) < 2 ^ 16 := fun h12 => by
        subst h12; exact bitAt_lt_pow16 (chunkAt_level12_lt_16 h1)
      rw [ValidHamtAt.eq_def]; simp only [hlt, reduceDIte]
      refine ⟨bitAt_lt_pow32 hi1Lt, hbm12, ?_, fun j hj hbj => ?_⟩
      . unfold popcnt32; rw [popcntBelow_bitAt]; simp [hi1Lt]
      . rw [testBit_bitAt] at hbj; have hjeq : j = chunkAt h1 depth := (of_decide_eq_true hbj).symm; subst hjeq
        have hidx : compressIdx (bitAt (chunkAt h1 depth)) (chunkAt h1 depth) = 0 := by
          (rw [compressIdx_eq_popcntBelow _ _ (by omega), popcntBelow_bitAt]); simp
        exact .intro (splitLeaves (depth + 1) h1 k1 v1 h2 k2 v2) (.intro (by rw [hidx]; rfl) (.intro hrec hall))
    . rw [ite_neg hchk]; have hv1' : ValidHamtAt hash (depth + 1) (.leaf h1 k1 v1) := by
        rw [ValidHamtAt.eq_def]; exact .intro (by omega) hh1
      have hv2' : ValidHamtAt hash (depth + 1) (.leaf h2 k2 v2) := by
        rw [ValidHamtAt.eq_def]; exact .intro (by omega) hh2
      exact makeTwoBranch_valid hash depth (chunkAt h1 depth) (chunkAt h2 depth)
        hlt (chunkAt_lt_32 h1 depth) (chunkAt_lt_32 h2 depth)
        (fun h12 => by subst h12; exact chunkAt_level12_lt_16 h1)
        (fun h12 => by subst h12; exact chunkAt_level12_lt_16 h2)
        hchk (.leaf h1 k1 v1) (.leaf h2 k2 v2) hv1' hv2' rfl rfl
  . (have hdeq : depth = MAX_DEPTH := by omega); subst hdeq
    have hhEq : hash64 h1 = hash64 h2 := (samePathAt_13_iff_hash64_eq h1 h2).mp hsame; rw [ValidHamtAt.eq_def]
    (refine .intro rfl (.intro rfl (.intro (by simp) (.intro ?_ ?_)))); . simp [hkne]
    . intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; (rcases hp with rfl | rfl); . exact hh1
      . exact hh2.trans hhEq.symm
termination_by MAX_DEPTH - depth
private theorem hamtPutAt_allLeaves [DecidableEq K] (hash : K -> Nat) (P : Nat -> Prop) (depth : Nat) (m : Hamt K V)
    (k : K) (v : V) (hm : AllLeaves P m) (hk : P (hash k)) : AllLeaves P (hamtPutAt hash depth m k v) := by
  cases m with
  | empty => rw [hamtPutAt.eq_def]; exact hk | leaf h k' v' =>
    rw [hamtPutAt.eq_def]; dsimp only; split; . exact hm
    . exact splitLeaves_allLeaves P depth h k' v' (hash k) k v hm hk
  | collision bm h bucket => rw [hamtPutAt.eq_def]; dsimp only; split <;> exact hm | branch bm children =>
    rw [hamtPutAt.eq_def]; dsimp only; split
    . split
      . cases hget : children[compressIdx bm (chunkAt (hash k) depth)]? with
        | none => exact hm | some child =>
          simp only [AllLeaves, allLeavesList_iff] at hm |-; intro c hc
          rcases mem_listReplaceAt children _ _ c hc with rfl | hmem
          . have hcmem : Membership.mem children child := List.mem_of_getElem? hget
            exact hamtPutAt_allLeaves hash P (depth + 1) child k v (hm child hcmem) hk
          . exact hm c hmem
      . simp only [AllLeaves, allLeavesList_iff] at hm |-; intro c hc
        (rcases mem_listInsertAt children _ _ c hc with rfl | hmem); (. exact hk); . exact hm c hmem
    . exact hm
termination_by MAX_DEPTH - depth
private theorem hamtDelAt_allLeaves [DecidableEq K] (hash : K -> Nat) (P : Nat -> Prop) (depth : Nat) (m : Hamt K V)
    (k : K) (hm : AllLeaves P m) : AllLeaves P (hamtDelAt hash depth m k) := by
  cases m with
  | empty => rw [hamtDelAt.eq_def]; trivial
  | leaf h k' v' => rw [hamtDelAt.eq_def]; dsimp only; split; (. trivial); . exact hm | collision bm h bucket =>
    rw [hamtDelAt.eq_def]; dsimp only; split
    . cases bucketDel bucket k with
      | nil => trivial | cons p rest => cases rest with | nil => exact hm | cons _ _ => exact hm
    . exact hm
  | branch bm children =>
    rw [hamtDelAt.eq_def]; dsimp only; split
    . split
      . cases hget : children[compressIdx bm (chunkAt (hash k) depth)]? with
        | none => exact hm | some child =>
          have hcmem : child ∈ children := List.mem_of_getElem? hget
          have hrec := hamtDelAt_allLeaves hash P (depth + 1) child k ((allLeavesList_iff P children).mp hm child hcmem)
          dsimp only; split
          . split; . trivial
            . simp only [AllLeaves, allLeavesList_iff] at hm |-; intro c hc
              exact hm c (mem_listRemoveAt children _ c hc)
          . simp only [AllLeaves, allLeavesList_iff] at hm |-; intro c hc
            (rcases mem_listReplaceAt children _ _ c hc with rfl | hmem); (. exact hrec); . exact hm c hmem
      . exact hm
    . exact hm
termination_by MAX_DEPTH - depth

/-- Replacing the child at a set bitmap slot by a valid, correctly-routed subtree keeps a branch valid. -/
private theorem valid_branch_replace (hash : K -> Nat) {depth bm i : Nat} {children : List (Hamt K V)}
    {c : Hamt K V} (hlt : depth < MAX_DEPTH) (hbmLt : bm < 2 ^ 32) (hbm12 : depth = 12 -> bm < 2 ^ 16)
    (hlen : children.length = popcnt32 bm)
    (hkids : forall j, j < 32 -> bm.testBit j = true -> exists c, children[compressIdx bm j]? = some c /\
      ValidHamtAt hash (depth + 1) c /\ AllLeaves (fun h => chunkAt h depth = j) c)
    (hiLt : i < 32) (hbi : bm.testBit i = true)
    (hv : ValidHamtAt hash (depth + 1) c) (hl : AllLeaves (fun h => chunkAt h depth = i) c) :
    ValidHamtAt hash depth (.branch bm (listReplaceAt children (compressIdx bm i) c)) := by
  have hidxLt : compressIdx bm i < children.length := by rw [hlen]; exact popcnt_compress_idx_lt bm i hiLt hbi
  rw [ValidHamtAt.eq_def]; simp only [hlt, reduceDIte]
  refine And.intro hbmLt (And.intro hbm12 (And.intro (by rw [listReplaceAt_length, hlen]) fun j hj hbj => ?_))
  by_cases hji : j = i
  . subst hji; exact .intro c (And.intro (listReplaceAt_getElem?_self children _ _ hidxLt) (And.intro hv hl))
  . have hk := hkids j hj hbj; cases hk; rename_i cj hcj; refine .intro cj (And.intro ?_ hcj.2)
    rw [listReplaceAt_getElem?_ne children _ _ _ (compressIdx_ne_of_ne_set bm j i hj hiLt hji hbj hbi)]; exact hcj.1
private theorem hamtPutAt_valid [DecidableEq K] (hash : K -> Nat) (depth : Nat) (m : Hamt K V) (k : K) (v : V)
    (hv : ValidHamtAt hash depth m) (hpath : AllLeaves (SamePathAt depth (hash k)) m) : ValidHamtAt hash depth
    (hamtPutAt hash depth m k v) := by
  cases m with
  | empty => rw [ValidHamtAt.eq_def] at hv; rw [hamtPutAt.eq_def, ValidHamtAt.eq_def]; exact .intro hv rfl
  | leaf h k' v' =>
    rw [ValidHamtAt.eq_def] at hv; cases hv; rename_i hd hhash; rw [hamtPutAt.eq_def]; dsimp only; split
    . rename_i heq; subst heq; rw [ValidHamtAt.eq_def]; exact .intro hd hhash
    . rename_i hne; exact splitLeaves_valid hash depth h k' v' (hash k) k v hd (samePathAt_symm hpath) hne hhash rfl
  | collision bm h bucket =>
    rw [ValidHamtAt.eq_def] at hv
    rcases hv with ⟨hd, hbm, _, hnd, hhash⟩
    subst hd; subst hbm; have hcf : isCollisionBitmap COLLISION_FLAG = true := by decide
    have hhEq : hash64 (hash k) = hash64 h := (samePathAt_13_iff_hash64_eq (hash k) h).mp hpath; rw [hamtPutAt.eq_def]
    simp only [hcf, reduceIte]; rw [ValidHamtAt.eq_def]
    refine ⟨rfl, rfl, bucketPut_ne_nil bucket k v, bucketPut_nodup bucket k v hnd, ?_⟩
    intro p hp; (rcases mem_bucketPut bucket k v p hp with rfl | hmem); (. exact hhEq); . exact hhash p hmem
  | branch bm children =>
    rw [ValidHamtAt.eq_def] at hv; by_cases hlt : depth < MAX_DEPTH
    . simp only [hlt, reduceDIte] at hv
      cases hv; rename_i hbmLt hT1; cases hT1; rename_i hbm12 hT2; cases hT2; rename_i hlen hkids; rw [hamtPutAt.eq_def]
      simp only [hlt, reduceDIte]; let i := chunkAt (hash k) depth; let idx := compressIdx bm i
      have hiLt : i < 32 := chunkAt_lt_32 (hash k) depth; cases hbi : bm.testBit i with
      | true =>
        simp only [↓reduceIte]
        rcases hkids i hiLt hbi with ⟨child, hget, hvChild, hlChild⟩
        simp only [i] at hget |-; rw [hget]; dsimp only
        have hchildMem : child ∈ children := List.mem_of_getElem? hget
        have hpathChild : AllLeaves (SamePathAt depth (hash k)) child :=
          (allLeavesList_iff _ children).mp hpath child hchildMem
        have hpathChild' : AllLeaves (SamePathAt (depth + 1) (hash k)) child := by
          have hand := allLeaves_and child hpathChild hlChild
          exact allLeaves_mono (fun h ⟨hs, hc⟩ => samePathAt_succ hs hc.symm) child hand
        have hvChild' := hamtPutAt_valid hash (depth + 1) child k v hvChild hpathChild'
        have hlChild' := hamtPutAt_allLeaves hash (fun h => chunkAt h depth = i) (depth + 1) child k v hlChild rfl
        exact valid_branch_replace hash hlt hbmLt hbm12 hlen hkids hiLt hbi hvChild' hlChild'
      | false =>
        simp only [Bool.false_eq_true, reduceIte]; let bm' := bm ||| bitAt i
        let leafNew : Hamt K V := .leaf (hash k) k v
        have hbm'Lt : bm' < 2 ^ 32 := Nat.or_lt_two_pow hbmLt (bitAt_lt_pow32 hiLt)
        have hbm'12 : depth = 12 → bm' < 2 ^ 16 := fun h12 => by
          have hi16 : i < 16 := by dsimp only [i]; rw [h12]; exact chunkAt_level12_lt_16 (hash k)
          exact Nat.or_lt_two_pow (hbm12 h12) (bitAt_lt_pow16 hi16)
        have hidxLe : idx <= children.length := by rw [hlen]; exact popcnt_compress_idx_insert_le bm i hiLt
        have hpop' : popcnt32 bm' = popcnt32 bm + 1 := popcnt32_or_bitAt bm i hiLt hbi
        have hlen' : (listInsertAt children idx leafNew).length = popcnt32 bm' := by
          rw [listInsertAt_length children idx leafNew hidxLe, hlen, hpop']
        rw [ValidHamtAt.eq_def]; simp only [hlt, reduceDIte]
        (refine .intro hbm'Lt (.intro hbm'12 (.intro hlen' (fun j hj hbj => ?_)))); by_cases hji : j = i
        . subst hji; have hcompEq : compressIdx bm' i = idx := by
            dsimp only [idx]
            rw [compressIdx_eq_popcntBelow bm' i (by omega),
                popcntBelow_or_bitAt bm i i hbi,
                compressIdx_eq_popcntBelow bm i (by omega)]
            simp
          have hvLeaf : ValidHamtAt hash (depth + 1) leafNew := by rw [ValidHamtAt.eq_def]; exact .intro (by omega) rfl
          exact ⟨leafNew, by rw [hcompEq]; exact listInsertAt_getElem?_self children idx leafNew hidxLe,
            hvLeaf, rfl⟩
        · have hbjOld : bm.testBit j = true := by
            rw [Nat.testBit_or, testBit_bitAt] at hbj; have hne : Ne (chunkAt (hash k) depth) j := Ne.symm hji
            simpa [hne] using hbj
          rcases hkids j hj hbjOld with ⟨cj, hgetJ, hvJ, hlJ⟩
          by_cases hjlt : j < i
          · have hcompEq : compressIdx bm' j = compressIdx bm j := by
              rw [compressIdx_eq_popcntBelow bm' j (by omega),
                  popcntBelow_or_bitAt bm i j hbi,
                  compressIdx_eq_popcntBelow bm j (by omega)]
              (have hnotlt : Not (i < j) := by omega); simp [hnotlt]
            have hltIdx : compressIdx bm j < idx := compressIdx_lt_of_lt_bit bm j i (by omega) (by omega) hjlt hbjOld
            exact ⟨cj, by rw [hcompEq, listInsertAt_getElem?_lt children idx _ _ hltIdx hidxLe, hgetJ],
              hvJ, hlJ⟩
          . (have hjgt : i < j := by omega); have hcompEq : compressIdx bm' j = compressIdx bm j + 1 := by
              rw [compressIdx_eq_popcntBelow bm' j (by omega),
                  popcntBelow_or_bitAt bm i j hbi,
                  compressIdx_eq_popcntBelow bm j (by omega)]
              simp [hjgt]
            have hgeIdx : idx <= compressIdx bm j := compressIdx_le_of_le bm i j (by omega) (by omega) (by omega)
            exact ⟨cj, by rw [hcompEq, listInsertAt_getElem?_ge children idx _ _ hgeIdx hidxLe, hgetJ],
              hvJ, hlJ⟩
    . simp only [hlt, reduceDIte] at hv
termination_by MAX_DEPTH - depth
private theorem allLeaves_of_forall {P : Nat → Prop} (hP : ∀ h, P h) :
    ∀ m : Hamt K V, AllLeaves P m
  | .empty => trivial
  | .leaf h _ _ => hP h
  | .collision _ h _ => hP h
  | .branch _ children => by
      simp only [AllLeaves, allLeavesList_iff]
      intro c hc
      have _ : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
      exact allLeaves_of_forall hP c
termination_by m => sizeOf m

/-- **Theorem 11 (`hamt_put_preserves_valid`)**:
    `hamtPut` preserves the full 64-bit + bit-32 collision HNODE `ValidHamt` invariant
    for any `DecidableEq K` and any `hash`. -/
theorem hamt_put_preserves_valid [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (k : K) (v : V) (hv : ValidHamt hash m) :
    ValidHamt hash (hamtPut hash m k v) :=
  hamtPutAt_valid hash 0 m k v hv (allLeaves_of_forall (fun h => samePathAt_zero (hash k) h) m)
private theorem hamtDelAt_valid [DecidableEq K] (hash : K -> Nat) (depth : Nat) (m : Hamt K V) (k : K)
    (hv : ValidHamtAt hash depth m) : ValidHamtAt hash depth (hamtDelAt hash depth m k) := by
  cases m with
  | empty => rw [hamtDelAt.eq_def]; exact hv | leaf h k' v' =>
    rw [ValidHamtAt.eq_def] at hv; cases hv; rename_i hd hhash; rw [hamtDelAt.eq_def]; dsimp only; split
    (. rw [ValidHamtAt.eq_def]; exact hd); . rw [ValidHamtAt.eq_def]; exact .intro hd hhash
  | collision bm h bucket =>
    rw [ValidHamtAt.eq_def] at hv
    rcases hv with ⟨hd, hbm, _, hnd, hhash⟩
    subst hd; subst hbm; (have hcf : isCollisionBitmap COLLISION_FLAG = true := by decide); rw [hamtDelAt.eq_def]
    simp only [hcf, reduceIte]; cases hdel : bucketDel bucket k with
    | nil => rw [ValidHamtAt.eq_def]; exact Nat.le_refl _ | cons p1 rest =>
      cases rest with
      | nil =>
        cases p1; rename_i k' v'; rw [ValidHamtAt.eq_def]; refine .intro (Nat.le_refl _) ?_
        have hmem : (k', v') ∈ bucketDel bucket k := by rw [hdel]; exact List.mem_cons_self
        exact hhash (k', v') (mem_bucketDel bucket k (k', v') hmem)
      | cons p2 tl =>
        rw [ValidHamtAt.eq_def]; refine .intro rfl (.intro rfl (.intro (by simp) (.intro ?_ ?_)))
        . rw [<- hdel]; exact bucketDel_nodup bucket k hnd
        . intro p hp; rw [<- hdel] at hp; exact hhash p (mem_bucketDel bucket k p hp)
  | branch bm children =>
    rw [ValidHamtAt.eq_def] at hv; by_cases hlt : depth < MAX_DEPTH
    . simp only [hlt, reduceDIte] at hv
      cases hv; rename_i hbmLt hT1; cases hT1; rename_i hbm12 hT2; cases hT2; rename_i hlen hkids; rw [hamtDelAt.eq_def]
      simp only [hlt, reduceDIte]; let i := chunkAt (hash k) depth; let idx := compressIdx bm i
      have hiLt : i < 32 := chunkAt_lt_32 (hash k) depth; cases hbi : bm.testBit i with
      | false =>
        simp only [Bool.false_eq_true, reduceIte]; rw [ValidHamtAt.eq_def]; simp only [hlt, reduceDIte]
        exact ⟨hbmLt, hbm12, hlen, hkids⟩
      | true =>
        simp only [↓reduceIte]
        rcases hkids i hiLt hbi with ⟨child, hget, hvChild, hlChild⟩
        simp only [i] at hget |-; rw [hget]; dsimp only
        have hvChild' := hamtDelAt_valid hash (depth + 1) child k hvChild
        have hlChild' := hamtDelAt_allLeaves hash (fun h => chunkAt h depth = i) (depth + 1) child k hlChild
        (have hidxLt : idx < children.length := by rw [hlen]; exact popcnt_compress_idx_lt bm i hiLt hbi); split
        . let bm' := bm ^^^ bitAt i; cases hrem : listRemoveAt children idx with
          | nil => simp only [List.isEmpty_nil, reduceIte]; rw [ValidHamtAt.eq_def]; omega | cons c0 cs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hbm'Lt : bm' < 2 ^ 32 := Nat.xor_lt_two_pow hbmLt (bitAt_lt_pow32 hiLt)
            have hbm'12 : depth = 12 → bm' < 2 ^ 16 := fun h12 => by
              have hi16 : i < 16 := by dsimp only [i]; rw [h12]; exact chunkAt_level12_lt_16 (hash k)
              exact Nat.xor_lt_two_pow (hbm12 h12) (bitAt_lt_pow16 hi16)
            have hlenRem : (c0 :: cs).length + 1 = children.length := by
              rw [← hrem]; exact listRemoveAt_length children idx hidxLt
            have hpop' : popcnt32 bm' + 1 = popcnt32 bm := popcnt32_xor_bitAt bm i hiLt hbi
            (have hlen' : (c0 :: cs).length = popcnt32 bm' := by omega); rw [ValidHamtAt.eq_def]
            simp only [hlt, reduceDIte]; refine .intro hbm'Lt (.intro hbm'12 (.intro hlen' (fun j hj hbj => ?_)))
            have hji : j ≠ i := by
              intro heq; subst heq; rw [Nat.testBit_xor, testBit_bitAt] at hbj; simp [hbi] at hbj; exact hbj rfl
            have hbjOld : bm.testBit j = true := by
              rw [Nat.testBit_xor, testBit_bitAt] at hbj; have hne : Ne (chunkAt (hash k) depth) j := Ne.symm hji
              simpa [hne] using hbj
            rcases hkids j hj hbjOld with ⟨cj, hgetJ, hvJ, hlJ⟩
            rw [<- hrem]; by_cases hjlt : j < i
            · have hcompEq : compressIdx bm' j = compressIdx bm j := by
                have h := popcntBelow_xor_bitAt bm i j hbi; have hnotlt : Not (i < j) := by omega
                simp only [hnotlt, ↓reduceIte, Nat.add_zero] at h
                rw [compressIdx_eq_popcntBelow bm' j (by omega), compressIdx_eq_popcntBelow bm j (by omega), h]
              have hltIdx : compressIdx bm j < idx := compressIdx_lt_of_lt_bit bm j i (by omega) (by omega) hjlt hbjOld
              exact ⟨cj, by rw [hcompEq, listRemoveAt_getElem?_lt children idx _ hltIdx, hgetJ],
                hvJ, hlJ⟩
            . (have hjgt : i < j := by omega); have hcompEq : compressIdx bm' j + 1 = compressIdx bm j := by
                have h := popcntBelow_xor_bitAt bm i j hbi; simp only [hjgt, reduceIte] at h
                rw [compressIdx_eq_popcntBelow bm' j (by omega), compressIdx_eq_popcntBelow bm j (by omega), h]
              have hgtIdx : idx < compressIdx bm j := compressIdx_lt_of_lt_bit bm i j (by omega) (by omega) hjgt hbi
              have hgeIdx : idx ≤ compressIdx bm' j := by omega
              exact ⟨cj, by
                rw [listRemoveAt_getElem?_ge children idx _ hgeIdx, hcompEq, hgetJ],
                hvJ, hlJ⟩
        . exact valid_branch_replace hash hlt hbmLt hbm12 hlen hkids hiLt hbi hvChild' hlChild'
    . simp only [hlt, reduceDIte] at hv
termination_by MAX_DEPTH - depth

/-- **Theorem 12 (`hamt_del_preserves_valid`)**:
    `hamtDel` preserves the full `ValidHamt` invariant for any `DecidableEq K` and any `hash`. -/
theorem hamt_del_preserves_valid [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (k : K) (hv : ValidHamt hash m) :
    ValidHamt hash (hamtDel hash m k) :=
  hamtDelAt_valid hash 0 m k hv
private theorem hamtPutList_valid [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (entries : List (K × V)) (hv : ValidHamt hash m) :
    ValidHamt hash (hamtPutList hash m entries) := by
  induction entries generalizing m with
  | nil => exact hv | cons p rest ih => exact ih (hamtPut hash m p.1 p.2) (hamt_put_preserves_valid hash m p.1 p.2 hv)

/-- **Theorem 13 (`hamt_merge_preserves_valid`)**:
    `hamtMerge` preserves `ValidHamt` whenever the base map `a` is valid. -/
theorem hamt_merge_preserves_valid [DecidableEq K] (hash : K → Nat)
    (a b : Hamt K V) (ha : ValidHamt hash a) :
    ValidHamt hash (hamtMerge hash a b) :=
  hamtPutList_valid hash a (hamtEntries b) ha

/-! ### B.4 Persistent Map Axioms (`get`/`put`/`del`/`merge`/Persistence/Collisions) -/

private theorem makeTwoBranch_get [DecidableEq K] (hash : K -> Nat) (depth i1 i2 : Nat) (hd : depth < MAX_DEPTH)
    (hi1 : i1 < 32) (hi2 : i2 < 32) (hne : Ne i1 i2) (c1 c2 : Hamt K V) (k : K) : hamtGetAt hash depth
    (makeTwoBranch i1 i2 c1 c2) k = if chunkAt (hash k) depth = i1 then hamtGetAt hash (depth + 1) c1 k else if chunkAt
    (hash k) depth = i2 then hamtGetAt hash (depth + 1) c2 k else none := by
  unfold makeTwoBranch
  have hbmLt : (bitAt i1 ||| bitAt i2) < 2 ^ 32 := Nat.or_lt_two_pow (bitAt_lt_pow32 hi1) (bitAt_lt_pow32 hi2)
  have hnotColl : isCollisionBitmap (bitAt i1 ||| bitAt i2) = false := (collision_flag_disjoint_from_bitmap _ hbmLt).1
  (have hbit12 : (bitAt i1).testBit i2 = false := by rw [testBit_bitAt]; simp [hne]); let ik := chunkAt (hash k) depth
  split
  . rename_i hlt; rw [hamtGetAt.eq_def]; simp only [hd, reduceDIte, hnotColl, Bool.false_eq_true, reduceIte]
    by_cases h1 : ik = i1
    . have hbi : (bitAt i1 ||| bitAt i2).testBit ik = true := by
        rw [h1, Nat.testBit_or, testBit_bitAt]; simp
      have hidx : compressIdx (bitAt i1 ||| bitAt i2) ik = 0 := by
        rw [h1, compressIdx_eq_popcntBelow _ i1 (by omega),
            popcntBelow_or_bitAt (bitAt i1) i2 i1 hbit12, popcntBelow_bitAt]
        have hnot1 : Not (i1 < i1) := Nat.lt_irrefl _; (have hnot2 : Not (i2 < i1) := by omega); simp [hnot1, hnot2]
      dsimp only [ik] at h1 hbi hidx; rw [ite_pos hbi, hidx, ite_pos h1]; rfl
    . by_cases h2 : ik = i2
      . have hbi : (bitAt i1 ||| bitAt i2).testBit ik = true := by
          rw [h2, Nat.testBit_or, testBit_bitAt, testBit_bitAt]; simp
        have hidx : compressIdx (bitAt i1 ||| bitAt i2) ik = 1 := by
          rw [h2, compressIdx_eq_popcntBelow _ i2 (by omega),
              popcntBelow_or_bitAt (bitAt i1) i2 i2 hbit12, popcntBelow_bitAt]
          have hnot2 : Not (i2 < i2) := Nat.lt_irrefl _; simp [hlt, hnot2]
        dsimp only [ik] at h1 h2 hbi hidx; rw [ite_pos hbi, hidx, ite_neg h1, ite_pos h2]; rfl
      . have hbi : (bitAt i1 ||| bitAt i2).testBit ik = false := by
          rw [Nat.testBit_or, testBit_bitAt, testBit_bitAt]; have h1' : Ne i1 ik := Ne.symm h1
          have h2' : Ne i2 ik := Ne.symm h2; simp [h1', h2']
        dsimp only [ik] at h1 h2 hbi; rw [ite_neg (by simp [hbi]), ite_neg h1, ite_neg h2]
  . rename_i hge; (have hgt : i2 < i1 := by omega); rw [hamtGetAt.eq_def]
    simp only [hd, reduceDIte, hnotColl, Bool.false_eq_true, reduceIte]; by_cases h1 : ik = i1
    . have hbi : (bitAt i1 ||| bitAt i2).testBit ik = true := by
        rw [h1, Nat.testBit_or, testBit_bitAt]; simp
      have hidx : compressIdx (bitAt i1 ||| bitAt i2) ik = 1 := by
        rw [h1, compressIdx_eq_popcntBelow _ i1 (by omega),
            popcntBelow_or_bitAt (bitAt i1) i2 i1 hbit12, popcntBelow_bitAt]
        have hnot1 : Not (i1 < i1) := Nat.lt_irrefl _; simp [hnot1, hgt]
      dsimp only [ik] at h1 hbi hidx; rw [ite_pos hbi, hidx, ite_pos h1]; rfl
    . by_cases h2 : ik = i2
      . have hbi : (bitAt i1 ||| bitAt i2).testBit ik = true := by
          rw [h2, Nat.testBit_or, testBit_bitAt, testBit_bitAt]; simp
        have hidx : compressIdx (bitAt i1 ||| bitAt i2) ik = 0 := by
          rw [h2, compressIdx_eq_popcntBelow _ i2 (by omega),
              popcntBelow_or_bitAt (bitAt i1) i2 i2 hbit12, popcntBelow_bitAt]
          (have hnot1 : Not (i1 < i2) := by omega); have hnot2 : Not (i2 < i2) := Nat.lt_irrefl _; simp [hnot1, hnot2]
        dsimp only [ik] at h1 h2 hbi hidx; rw [ite_pos hbi, hidx, ite_neg h1, ite_pos h2]; rfl
      . have hbi : (bitAt i1 ||| bitAt i2).testBit ik = false := by
          rw [Nat.testBit_or, testBit_bitAt, testBit_bitAt]; have h1' : Ne i1 ik := Ne.symm h1
          have h2' : Ne i2 ik := Ne.symm h2; simp [h1', h2']
        dsimp only [ik] at h1 h2 hbi; rw [ite_neg (by simp [hbi]), ite_neg h1, ite_neg h2]
private theorem splitLeaves_get [DecidableEq K] (hash : K -> Nat) (depth h1 : Nat) (k1 : K) (v1 : V) (h2 : Nat) (k2 : K)
    (v2 : V) (k : K) (_hd : depth <= MAX_DEPTH) (hneK : Ne k1 k2) (hh1 : hash64 (hash k1) = hash64 h1)
    (hh2 : hash64 (hash k2) = hash64 h2) : hamtGetAt hash depth (splitLeaves depth h1 k1 v1 h2 k2 v2) k = if k2 = k then
    some v2 else if k1 = k then some v1 else none := by
  unfold splitLeaves; by_cases hlt : depth < MAX_DEPTH
  . simp only [hlt, reduceDIte]; by_cases hchk : chunkAt h1 depth = chunkAt h2 depth
    . rw [ite_pos hchk]; rw [hamtGetAt.eq_def]; have hnotColl : isCollisionBitmap (bitAt (chunkAt h1 depth)) = false :=
        (collision_flag_disjoint_from_bitmap _ (bitAt_lt_pow32 (chunkAt_lt_32 h1 depth))).1
      simp only [hlt, ↓reduceDIte, hnotColl, Bool.false_eq_true, ↓reduceIte]
      by_cases hkchk : chunkAt (hash k) depth = chunkAt h1 depth
      . have hbi : (bitAt (chunkAt h1 depth)).testBit (chunkAt (hash k) depth) = true := by
          rw [hkchk, testBit_bitAt]; simp
        have hidx : compressIdx (bitAt (chunkAt h1 depth)) (chunkAt (hash k) depth) = 0 := by
          rw [hkchk, compressIdx_eq_popcntBelow _ _ (by have := chunkAt_lt_32 h1 depth; omega), popcntBelow_bitAt]
          simp
        rw [ite_pos hbi, hidx]; dsimp only [List.getElem?_cons_zero]
        exact splitLeaves_get hash (depth + 1) h1 k1 v1 h2 k2 v2 k (by omega) hneK hh1 hh2
      . have hbi : (bitAt (chunkAt h1 depth)).testBit (chunkAt (hash k) depth) = false := by
          rw [testBit_bitAt]; simp [Ne.symm hkchk]
        rw [ite_neg (by simp [hbi])]
        have hne1 : Ne k1 k := by intro heq; subst heq; exact hkchk (chunkAt_eq_of_hash64_eq hh1 hlt)
        have hne2 : Ne k2 k := by intro heq; subst heq; exact hkchk ((chunkAt_eq_of_hash64_eq hh2 hlt).trans hchk.symm)
        simp [hne1, hne2]
    . rw [ite_neg hchk]
      rw [makeTwoBranch_get hash depth (chunkAt h1 depth) (chunkAt h2 depth)
          hlt (chunkAt_lt_32 h1 depth) (chunkAt_lt_32 h2 depth) hchk
          (.leaf h1 k1 v1) (.leaf h2 k2 v2) k]
      by_cases hk1 : chunkAt (hash k) depth = chunkAt h1 depth
      . rw [ite_pos hk1]; rw [hamtGetAt.eq_def]
        have hne2 : Ne k2 k := by intro heq; subst heq; exact hchk (hk1.symm.trans (chunkAt_eq_of_hash64_eq hh2 hlt))
        simp [hne2]
      . by_cases hk2 : chunkAt (hash k) depth = chunkAt h2 depth
        . rw [ite_neg hk1, ite_pos hk2]; rw [hamtGetAt.eq_def]
          (have hne1 : Ne k1 k := by intro heq; subst heq; exact hk1 (chunkAt_eq_of_hash64_eq hh1 hlt)); simp [hne1]
        . rw [ite_neg hk1, ite_neg hk2]
          have hne1 : Ne k1 k := by intro heq; subst heq; exact hk1 (chunkAt_eq_of_hash64_eq hh1 hlt)
          have hne2 : Ne k2 k := by intro heq; subst heq; exact hk2 (chunkAt_eq_of_hash64_eq hh2 hlt)
          simp [hne1, hne2]
  . simp only [hlt, reduceDIte]; rw [hamtGetAt.eq_def]
    (have hcf : isCollisionBitmap COLLISION_FLAG = true := by decide); simp only [hcf, reduceIte, bucketGet]
    by_cases hk2 : k2 = k; (. subst hk2; simp [hneK]); . simp [hk2]
termination_by MAX_DEPTH - depth
private theorem hamtGetAt_branch_replace [DecidableEq K] (hash : K -> Nat) (depth bm : Nat)
    (children : List (Hamt K V)) (k1 k2 : K) (child c' : Hamt K V) (r : Option V) (hlt : depth < MAX_DEPTH)
    (hnotColl : isCollisionBitmap bm = false) (hbi1 : bm.testBit (chunkAt (hash k1) depth) = true)
    (hget1 : children[compressIdx bm (chunkAt (hash k1) depth)]? = some child)
    (hidx1Lt : compressIdx bm (chunkAt (hash k1) depth) < children.length)
    (hih : hamtGetAt hash (depth + 1) c' k2 = if k1 = k2 then r else hamtGetAt hash (depth + 1) child k2) :
    hamtGetAt hash depth (.branch bm (listReplaceAt children (compressIdx bm (chunkAt (hash k1) depth)) c')) k2 =
      if k1 = k2 then r else hamtGetAt hash depth (.branch bm children) k2 := by
  rw [hamtGetAt.eq_def, hamtGetAt.eq_def]; simp only [hlt, reduceDIte, hnotColl, Bool.false_eq_true, reduceIte]
  by_cases hsameI : chunkAt (hash k2) depth = chunkAt (hash k1) depth
  . have hbi2 : bm.testBit (chunkAt (hash k2) depth) = true := by rw [hsameI]; exact hbi1
    rw [ite_pos hbi2, ite_pos hbi2, hsameI, listReplaceAt_getElem?_self children _ _ hidx1Lt, hget1]; exact hih
  . rw [ite_neg (show Not (k1 = k2) from fun heq => hsameI (by subst heq; rfl))]
    cases hbi2 : bm.testBit (chunkAt (hash k2) depth) with
    | false => simp only [Bool.false_eq_true, reduceIte] | true =>
      simp only [reduceIte]; rw [listReplaceAt_getElem?_ne children _ _ _ (compressIdx_ne_of_ne_set bm _ _
        (chunkAt_lt_32 _ _) (chunkAt_lt_32 _ _) hsameI hbi2 hbi1)]
private theorem hamtGetAt_put [DecidableEq K] (hash : K -> Nat) (depth : Nat) (m : Hamt K V) (k1 k2 : K) (v : V)
    (hv : ValidHamtAt hash depth m) : hamtGetAt hash depth (hamtPutAt hash depth m k1 v) k2 = if k1 = k2 then some v
    else hamtGetAt hash depth m k2 := by
  cases m with
  | empty => rw [hamtPutAt.eq_def, hamtGetAt.eq_def, hamtGetAt.eq_def] | leaf h k' v' =>
    rw [ValidHamtAt.eq_def] at hv; cases hv; rename_i hd hhash; rw [hamtPutAt.eq_def]; dsimp only
    by_cases hk' : k' = k1
    . rw [ite_pos hk', hamtGetAt.eq_def, hamtGetAt.eq_def]; subst hk'; by_cases h12 : k' = k2 <;> simp [h12]
    . rw [ite_neg hk']; rw [splitLeaves_get hash depth h k' v' (hash k1) k1 v k2 hd hk' hhash rfl]
      rw [hamtGetAt.eq_def]
  | collision bm h bucket =>
    rw [ValidHamtAt.eq_def] at hv
    cases hv; rename_i _ hT1; cases hT1; rename_i hbm hT2; cases hT2; rename_i _ hT3; cases hT3; subst hbm
    (have hcf : isCollisionBitmap COLLISION_FLAG = true := by decide); rw [hamtPutAt.eq_def]; simp only [hcf, reduceIte]
    rw [hamtGetAt.eq_def, hamtGetAt.eq_def]; simp only [hcf, reduceIte]; by_cases hk : k1 = k2
    (. subst hk; simp [bucketGet_put_same]); . simp [hk, bucketGet_put_other bucket k1 k2 v hk]
  | branch bm children =>
    rw [ValidHamtAt.eq_def] at hv; by_cases hlt : depth < MAX_DEPTH
    . simp only [hlt, reduceDIte] at hv
      rcases hv with ⟨hbmLt, _, hlen, hkids⟩
      have hnotColl : isCollisionBitmap bm = false := (collision_flag_disjoint_from_bitmap bm hbmLt).1
      rw [hamtPutAt.eq_def]; simp only [hlt, reduceDIte]; let i1 := chunkAt (hash k1) depth
      let i2 := chunkAt (hash k2) depth; let idx1 := compressIdx bm i1
      have hi1Lt : i1 < 32 := chunkAt_lt_32 (hash k1) depth; have hi2Lt : i2 < 32 := chunkAt_lt_32 (hash k2) depth
      cases hbi1 : bm.testBit i1 with
      | true =>
        simp only [↓reduceIte]
        cases (hkids i1 hi1Lt hbi1); rename_i child hT1; cases hT1; rename_i hget1 hT2; cases hT2; rename_i hvChild _
        simp only [i1] at hget1 |-; rw [hget1]; dsimp only
        have hidx1Lt : idx1 < children.length := by rw [hlen]; exact popcnt_compress_idx_lt bm i1 hi1Lt hbi1
        exact hamtGetAt_branch_replace hash depth bm children k1 k2 child _ _ hlt hnotColl hbi1 hget1 hidx1Lt
          (hamtGetAt_put hash (depth + 1) child k1 k2 v hvChild)
      | false =>
        simp only [Bool.false_eq_true, reduceIte]; let bm' := bm ||| bitAt i1
        let leafNew : Hamt K V := .leaf (hash k1) k1 v
        have hbm'Lt : bm' < 2 ^ 32 := Nat.or_lt_two_pow hbmLt (bitAt_lt_pow32 hi1Lt)
        have hnotColl' : isCollisionBitmap bm' = false := (collision_flag_disjoint_from_bitmap bm' hbm'Lt).1
        have hidx1Le : idx1 <= children.length := by rw [hlen]; exact popcnt_compress_idx_insert_le bm i1 hi1Lt
        rw [hamtGetAt.eq_def, hamtGetAt.eq_def]; dsimp only [i1, bm'] at hnotColl'
        simp only [hlt, reduceDIte, hnotColl, hnotColl', Bool.false_eq_true, reduceIte]; by_cases hsameI : i2 = i1
        . have hbi2' : bm'.testBit i2 = true := by
            rw [hsameI, Nat.testBit_or, testBit_bitAt]; simp
          have hbi2Old : bm.testBit i2 = false := by rw [hsameI]; exact hbi1
          have hcompEq : compressIdx bm' i2 = idx1 := by
            dsimp only [idx1]
            rw [hsameI, compressIdx_eq_popcntBelow bm' i1 (by omega),
                popcntBelow_or_bitAt bm i1 i1 hbi1,
                compressIdx_eq_popcntBelow bm i1 (by omega)]
            simp
          have hgetNew : (listInsertAt children idx1 leafNew)[compressIdx bm' i2]? = some leafNew := by
            rw [hcompEq]; exact listInsertAt_getElem?_self children idx1 leafNew hidx1Le
          dsimp only [i1, i2, idx1, bm', leafNew] at hbi2' hbi2Old hgetNew; rw [hbi2', hbi2Old]
          simp only [reduceIte, Bool.false_eq_true]; rw [hgetNew]; dsimp only; rw [hamtGetAt.eq_def]
        . (have hkNe : Ne k1 k2 := fun heq => hsameI (by subst heq; rfl)); rw [ite_neg hkNe]
          have hbi2Eq : bm'.testBit i2 = bm.testBit i2 := by
            rw [Nat.testBit_or, testBit_bitAt]; have hne : Ne i1 i2 := Ne.symm hsameI; simp [hne]
          cases hbi2 : bm.testBit i2 with
          | false =>
            have hbi2' : bm'.testBit i2 = false := hbi2Eq.trans hbi2; dsimp only [i1, i2, bm'] at hbi2'; rw [hbi2']
            simp only [Bool.false_eq_true, ↓reduceIte]
          | true =>
            have hbi2' : bm'.testBit i2 = true := hbi2Eq.trans hbi2
            have hgetEq : (listInsertAt children idx1 leafNew)[compressIdx bm' i2]? =
                children[compressIdx bm i2]? := by
              by_cases hltI : i2 < i1
              . have hcompEq : compressIdx bm' i2 = compressIdx bm i2 := by
                  rw [compressIdx_eq_popcntBelow bm' i2 (by omega),
                      popcntBelow_or_bitAt bm i1 i2 hbi1,
                      compressIdx_eq_popcntBelow bm i2 (by omega)]
                  (have hnotlt : Not (i1 < i2) := by omega); simp [hnotlt]
                have hltIdx : compressIdx bm i2 < idx1 :=
                  compressIdx_lt_of_lt_bit bm i2 i1 (by omega) (by omega) hltI hbi2
                rw [hcompEq]; exact listInsertAt_getElem?_lt children idx1 _ leafNew hltIdx hidx1Le
              . (have hgtI : i1 < i2 := by omega); have hcompEq : compressIdx bm' i2 = compressIdx bm i2 + 1 := by
                  rw [compressIdx_eq_popcntBelow bm' i2 (by omega),
                      popcntBelow_or_bitAt bm i1 i2 hbi1,
                      compressIdx_eq_popcntBelow bm i2 (by omega)]
                  simp [hgtI]
                have hgeIdx : idx1 <= compressIdx bm i2 :=
                  compressIdx_le_of_le bm i1 i2 (by omega) (by omega) (by omega)
                rw [hcompEq]; exact listInsertAt_getElem?_ge children idx1 _ leafNew hgeIdx hidx1Le
            dsimp only [i1, i2, idx1, bm', leafNew] at hbi2' hgetEq; rw [hbi2']; simp only [reduceIte]; rw [hgetEq]
    . simp only [hlt, reduceDIte] at hv
termination_by MAX_DEPTH - depth

/-- **Theorem 14 (`hamt_get_put_same`)**:
    Looking up key `k` immediately after `hamtPut hash m k v` always returns `some v`. -/
theorem hamt_get_put_same [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (k : K) (v : V) (hv : ValidHamt hash m) :
    hamtGet hash (hamtPut hash m k v) k = some v := by
  have h := hamtGetAt_put hash 0 m k k v hv; simpa [hamtGet, hamtPut] using h

/-- **Theorem 15 (`hamt_get_put_other`)**:
    Updating key `k₁` leaves lookups for any distinct key `k₂ ≠ k₁` completely unchanged
    (even under full 64-bit hash collisions!). -/
theorem hamt_get_put_other [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (k₁ k₂ : K) (v : V) (hv : ValidHamt hash m) (hne : k₁ ≠ k₂) :
    hamtGet hash (hamtPut hash m k₁ v) k₂ = hamtGet hash m k₂ := by
  have h := hamtGetAt_put hash 0 m k₁ k₂ v hv
  simpa [hamtGet, hamtPut, hne] using h
private theorem hamtGetAt_del [DecidableEq K] (hash : K -> Nat) (depth : Nat) (m : Hamt K V) (k1 k2 : K)
    (hv : ValidHamtAt hash depth m) : hamtGetAt hash depth (hamtDelAt hash depth m k1) k2 = if k1 = k2 then none else
    hamtGetAt hash depth m k2 := by
  cases m with
  | empty => rw [hamtDelAt.eq_def]; dsimp only; rw [hamtGetAt.eq_def]; dsimp only; split <;> rfl | leaf h k' v' =>
    rw [hamtDelAt.eq_def]; dsimp only; by_cases hk' : k' = k1
    . rw [ite_pos hk', hamtGetAt.eq_def, hamtGetAt.eq_def]; subst hk'; by_cases h12 : k' = k2 <;> simp [h12]
    . rw [ite_neg hk', hamtGetAt.eq_def]; by_cases h12 : k1 = k2; (. subst h12; simp [hk']); . simp [h12]
  | collision bm h bucket =>
    rw [ValidHamtAt.eq_def] at hv
    rcases hv with ⟨_, hbm, _, hnd, _⟩
    subst hbm; (have hcf : isCollisionBitmap COLLISION_FLAG = true := by decide); rw [hamtDelAt.eq_def]
    simp only [hcf, reduceIte]; cases hdel : bucketDel bucket k1 with
    | nil =>
      rw [hamtGetAt.eq_def, hamtGetAt.eq_def]; simp only [hcf, reduceIte]; by_cases hk : k1 = k2; . simp [hk]
      . simp only [hk, reduceIte]; have hother := bucketGet_del_other bucket k1 k2 hk; rw [hdel] at hother; exact hother
    | cons p1 tl =>
      cases tl with
      | nil =>
        cases p1; rename_i k' v'; rw [hamtGetAt.eq_def, hamtGetAt.eq_def]; simp only [hcf, reduceIte]
        have hsub : (if k' = k2 then some v' else none) = bucketGet (bucketDel bucket k1) k2 := by rw [hdel]; rfl
        rw [hsub]; by_cases hk : k1 = k2; . subst hk; simp [bucketGet_del_same bucket k1 hnd]
        . simp [hk, bucketGet_del_other bucket k1 k2 hk]
      | cons p2 rest =>
        rw [hamtGetAt.eq_def, hamtGetAt.eq_def]; simp only [hcf, reduceIte]; rw [<- hdel]; by_cases hk : k1 = k2
        (. subst hk; simp [bucketGet_del_same bucket k1 hnd]); . simp [hk, bucketGet_del_other bucket k1 k2 hk]
  | branch bm children =>
    rw [ValidHamtAt.eq_def] at hv; by_cases hlt : depth < MAX_DEPTH
    . simp only [hlt, reduceDIte] at hv
      rcases hv with ⟨hbmLt, _, hlen, hkids⟩
      have hnotColl : isCollisionBitmap bm = false := (collision_flag_disjoint_from_bitmap bm hbmLt).1
      rw [hamtDelAt.eq_def]; simp only [hlt, reduceDIte]; let i1 := chunkAt (hash k1) depth
      let i2 := chunkAt (hash k2) depth; let idx1 := compressIdx bm i1
      have hi1Lt : i1 < 32 := chunkAt_lt_32 (hash k1) depth; have hi2Lt : i2 < 32 := chunkAt_lt_32 (hash k2) depth
      cases hbi1 : bm.testBit i1 with
      | false =>
        simp only [Bool.false_eq_true, reduceIte]; by_cases hk : k1 = k2
        . subst hk; rw [ite_pos rfl, hamtGetAt.eq_def]
          simp only [hlt, reduceDIte, hnotColl, Bool.false_eq_true, reduceIte]; dsimp only [i1] at hbi1
          rw [ite_neg (by simp [hbi1])]
        . rw [ite_neg hk]
      | true =>
        simp only [↓reduceIte]
        cases (hkids i1 hi1Lt hbi1); rename_i child hT1; cases hT1; rename_i hget1 hT2; cases hT2; rename_i hvChild _
        simp only [i1] at hget1 |-; rw [hget1]; dsimp only
        have hidx1Lt : idx1 < children.length := by rw [hlen]; exact popcnt_compress_idx_lt bm i1 hi1Lt hbi1
        have hih := hamtGetAt_del hash (depth + 1) child k1 k2 hvChild
        cases hchild' : hamtDelAt hash (depth + 1) child k1 with
        | empty =>
          rw [hchild'] at hih; rw [hamtGetAt.eq_def] at hih; dsimp only; let bm' := bm ^^^ bitAt i1
          have hbm'Lt : bm' < 2 ^ 32 := Nat.xor_lt_two_pow hbmLt (bitAt_lt_pow32 hi1Lt)
          have hnotColl' : isCollisionBitmap bm' = false := (collision_flag_disjoint_from_bitmap bm' hbm'Lt).1
          cases hrem : listRemoveAt children idx1 with
          | nil =>
            simp only [List.isEmpty_nil, reduceIte]; rw [hamtGetAt.eq_def]; by_cases hk : k1 = k2; . simp [hk]
            . simp only [hk, reduceIte] at hih |-; rw [hamtGetAt.eq_def]
              simp only [hlt, reduceDIte, hnotColl, Bool.false_eq_true, reduceIte]; by_cases hsameI : i2 = i1
              . have hgetOld : children[compressIdx bm i2]? = some child := by
                  rw [hsameI]; exact hget1
                (have hbi2 : bm.testBit i2 = true := by rw [hsameI]; exact hbi1); dsimp only [i2] at hbi2 hgetOld
                rw [ite_pos hbi2, hgetOld]; exact hih
              . have hlenRem : (listRemoveAt children idx1).length + 1 = children.length :=
                  listRemoveAt_length children idx1 hidx1Lt
                have hpop' : popcnt32 bm' + 1 = popcnt32 bm := popcnt32_xor_bitAt bm i1 hi1Lt hbi1
                have hzero : popcnt32 bm' = 0 := by
                  (have : (listRemoveAt children idx1).length = 0 := by rw [hrem]; rfl); omega
                have hbit0 : bm'.testBit i2 = false := (popcntBelow_eq_zero_iff bm' 32).mp hzero i2 hi2Lt
                have hbi2 : bm.testBit i2 = false := by
                  rw [Nat.testBit_xor, testBit_bitAt] at hbit0; have hne : Ne i1 i2 := Ne.symm hsameI
                  simpa [hne] using hbit0
                dsimp only [i2] at hbi2; rw [ite_neg (by simp [hbi2])]
          | cons c0 cs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, reduceIte]; rw [hamtGetAt.eq_def, hamtGetAt.eq_def]
            dsimp only [i1, bm'] at hnotColl'
            simp only [hlt, reduceDIte, hnotColl, hnotColl', Bool.false_eq_true, reduceIte]; by_cases hsameI : i2 = i1
            . have hbi2' : bm'.testBit i2 = false := by rw [hsameI, Nat.testBit_xor, testBit_bitAt]; simp [hbi1]
              have hbi2Old : bm.testBit i2 = true := by rw [hsameI]; exact hbi1
              have hgetOld : children[compressIdx bm i2]? = some child := by rw [hsameI]; exact hget1
              dsimp only [i1, i2, bm'] at hbi2' hbi2Old hgetOld
              (rw [ite_neg (by simp [hbi2']), ite_pos hbi2Old, hgetOld]); by_cases hk : k1 = k2; . simp [hk]
              . simp only [hk, reduceIte] at hih |-; exact hih
            . (have hkNe : Ne k1 k2 := fun heq => hsameI (by subst heq; rfl)); rw [ite_neg hkNe]
              have hbi2Eq : bm'.testBit i2 = bm.testBit i2 := by
                rw [Nat.testBit_xor, testBit_bitAt]; have hne : Ne i1 i2 := Ne.symm hsameI; simp [hne]
              cases hbi2 : bm.testBit i2 with
              | false =>
                have hbi2' : bm'.testBit i2 = false := hbi2Eq.trans hbi2; dsimp only [i1, i2, bm'] at hbi2'; rw [hbi2']
                simp only [Bool.false_eq_true, ↓reduceIte]
              | true =>
                have hbi2' : bm'.testBit i2 = true := hbi2Eq.trans hbi2
                have hgetEq : (c0 :: cs)[compressIdx bm' i2]? = children[compressIdx bm i2]? := by
                  rw [<- hrem]; by_cases hltI : i2 < i1
                  . have hcompEq : compressIdx bm' i2 = compressIdx bm i2 := by
                      have h := popcntBelow_xor_bitAt bm i1 i2 hbi1; have hnotlt : Not (i1 < i2) := by omega
                      simp only [hnotlt, ↓reduceIte, Nat.add_zero] at h
                      rw [compressIdx_eq_popcntBelow bm' i2 (by omega), compressIdx_eq_popcntBelow bm i2 (by omega), h]
                    have hltIdx : compressIdx bm i2 < idx1 :=
                      compressIdx_lt_of_lt_bit bm i2 i1 (by omega) (by omega) hltI hbi2
                    rw [hcompEq]; exact listRemoveAt_getElem?_lt children idx1 _ hltIdx
                  . (have hgtI : i1 < i2 := by omega); have hcompEq : compressIdx bm' i2 + 1 = compressIdx bm i2 := by
                      have h := popcntBelow_xor_bitAt bm i1 i2 hbi1; simp only [hgtI, reduceIte] at h
                      rw [compressIdx_eq_popcntBelow bm' i2 (by omega), compressIdx_eq_popcntBelow bm i2 (by omega), h]
                    have hgtIdx : idx1 < compressIdx bm i2 :=
                      compressIdx_lt_of_lt_bit bm i1 i2 (by omega) (by omega) hgtI hbi1
                    have hgeIdx : idx1 <= compressIdx bm' i2 := by omega
                    rw [listRemoveAt_getElem?_ge children idx1 _ hgeIdx, hcompEq]
                dsimp only [i1, i2, bm'] at hbi2' hgetEq; rw [hbi2']; simp only [reduceIte]; rw [hgetEq]
        | leaf h' k' v' | collision bm' h' b' | branch bm' cs' =>
          rw [hchild'] at hih
          exact hamtGetAt_branch_replace hash depth bm children k1 k2 child _ _ hlt hnotColl hbi1 hget1 hidx1Lt hih
    . simp only [hlt, reduceDIte] at hv
termination_by MAX_DEPTH - depth

/-- **Theorem 16 (`hamt_get_del_same`)**:
    Looking up key `k` immediately after `hamtDel hash m k` always returns `none`. -/
theorem hamt_get_del_same [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (k : K) (hv : ValidHamt hash m) :
    hamtGet hash (hamtDel hash m k) k = none := by
  have h := hamtGetAt_del hash 0 m k k hv; simpa [hamtGet, hamtDel] using h

/-- **Theorem 17 (`hamt_get_del_other`)**:
    Deleting key `k₁` leaves lookups for any distinct key `k₂ ≠ k₁` completely unchanged
    (even under full 64-bit hash collisions!). -/
theorem hamt_get_del_other [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (k₁ k₂ : K) (hv : ValidHamt hash m) (hne : k₁ ≠ k₂) :
    hamtGet hash (hamtDel hash m k₁) k₂ = hamtGet hash m k₂ := by
  have h := hamtGetAt_del hash 0 m k₁ k₂ hv
  simpa [hamtGet, hamtDel, hne] using h

/-- **Theorem 18 (`hamt_persistence_immutability`)**:
    `hamtPut` and `hamtDel` are strictly persistent (path-copying): deriving `mPut` and `mDel`
    from `m` leaves the prior version `m` observationally unchanged for all keys, while each
    derived version reflects only its own update without interfering with `m` or the other. -/
theorem hamt_persistence_immutability [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (hv : ValidHamt hash m) (k₁ k₂ : K) (v : V) :
    let snap : K → Option V := fun k => hamtGet hash m k
    let mPut := hamtPut hash m k₁ v
    let mDel := hamtDel hash m k₂
    (∀ k, hamtGet hash m k = snap k) ∧
    (hamtGet hash mPut k₁ = some v) ∧
    (∀ k, k ≠ k₁ → hamtGet hash mPut k = snap k) ∧
    (hamtGet hash mDel k₂ = none) ∧
    (∀ k, k ≠ k₂ → hamtGet hash mDel k = snap k) := by
  refine ⟨fun _ => rfl,
          hamt_get_put_same hash m k₁ v hv,
          fun k hk => hamt_get_put_other hash m k₁ k v hv (Ne.symm hk),
          hamt_get_del_same hash m k₂ hv,
          fun k hk => hamt_get_del_other hash m k₂ k hv (Ne.symm hk)⟩

/-! #### Entry Flattening Equivalence & `hamt_get_merge` -/

private theorem hamtEntries_allLeaves (hash : K -> Nat) (depth : Nat) (P : Nat -> Prop) (m : Hamt K V)
    (hv : ValidHamtAt hash depth m) (hal : AllLeaves P m) : forall p, Membership.mem (hamtEntries m) p -> exists h, P h
    /\ hash64 (hash p.1) = hash64 h := by
  cases m with
  | empty => intro p hp; simp [hamtEntries] at hp | leaf h k v =>
    rw [ValidHamtAt.eq_def] at hv; intro p hp; simp only [hamtEntries, List.mem_singleton] at hp; subst hp
    exact ⟨h, hal, hv.2⟩
  | collision bm h bucket => rw [ValidHamtAt.eq_def] at hv; intro p hp; exact .intro h (.intro hal (hv.2.2.2.2 p hp))
  | branch bm children =>
    rw [ValidHamtAt.eq_def] at hv; by_cases hlt : depth < MAX_DEPTH
    . simp only [hlt, reduceDIte] at hv
      cases hv; rename_i _ hT1; cases hT1; rename_i _ hT2; cases hT2; rename_i hlen hkids; intro p hp
      have hmemC : ∃ c ∈ children, p ∈ hamtEntries c := by
        clear hlen hkids hal; induction children with
        | nil => simp [hamtEntries, hamtEntries.hamtEntriesList] at hp | cons c cs ih =>
          simp only [hamtEntries, hamtEntries.hamtEntriesList, List.mem_append] at hp; rcases hp with hc | hcs
          . exact .intro c (.intro List.mem_cons_self hc)
          . cases (ih hcs); rename_i c' hT1; cases hT1; rename_i hc' hp'
            exact ⟨c', List.mem_cons_of_mem _ hc', hp'⟩
      rcases hmemC with ⟨c, hcMem, hpC⟩
      rcases List.getElem_of_mem hcMem with ⟨idx, hidxLt, hcEq⟩
      have hidxPop : idx < popcnt32 bm := by rw [← hlen]; exact hidxLt
      rcases compressIdx_surj bm idx hidxPop with ⟨i, hiLt, hbi, hcompEq⟩
      rcases hkids i hiLt hbi with ⟨c', hget', hvC', _⟩
      have hgetC : children[idx]? = some c := by rw [List.getElem?_eq_getElem hidxLt, hcEq]
      rw [hcompEq, hgetC] at hget'; (injection hget' with hcEq'); subst hcEq'
      exact hamtEntries_allLeaves hash (depth + 1) P c hvC' ((allLeavesList_iff P children).mp hal c hcMem) p hpC
    . simp only [hlt, reduceDIte] at hv
termination_by MAX_DEPTH - depth
private theorem hamtEntriesList_eq_flatten (cs : List (Hamt K V)) :
    hamtEntries.hamtEntriesList cs = (cs.map hamtEntries).flatten := by
  induction cs with | nil => rfl | cons c cs ih => simp [hamtEntries.hamtEntriesList, ih]
private theorem flatten_nodup_and_bucketGet [DecidableEq K] (ls : List (List (K × V)))
    (hndEach : ∀ b ∈ ls, (b.map Prod.fst).Nodup)
    (hdisj : ∀ (idx₁ idx₂ : Nat) (b₁ b₂ : List (K × V)), idx₁ ≠ idx₂ →
      ls[idx₁]? = some b₁ → ls[idx₂]? = some b₂ →
      ∀ k, k ∈ b₁.map Prod.fst → k ∉ b₂.map Prod.fst) :
    (ls.flatten.map Prod.fst).Nodup ∧
    (∀ (idx : Nat) (b : List (K × V)) (k : K), ls[idx]? = some b → k ∈ b.map Prod.fst →
      bucketGet ls.flatten k = bucketGet b k) ∧
    (∀ k, (∀ b ∈ ls, k ∉ b.map Prod.fst) → bucketGet ls.flatten k = none) := by
  induction ls with
  | nil => refine .intro (by simp) (.intro (fun idx b k hget _ => by simp at hget) (fun _ _ => rfl))
  | cons b rest ih =>
    have hndB : (b.map Prod.fst).Nodup := hndEach b List.mem_cons_self
    have hndRest : ∀ b' ∈ rest, (b'.map Prod.fst).Nodup :=
      fun b' hb' => hndEach b' (List.mem_cons_of_mem _ hb')
    have hdisjRest : ∀ (idx₁ idx₂ : Nat) (b₁ b₂ : List (K × V)), idx₁ ≠ idx₂ →
        rest[idx₁]? = some b₁ → rest[idx₂]? = some b₂ →
        ∀ k, k ∈ b₁.map Prod.fst → k ∉ b₂.map Prod.fst := by
      intro idx₁ idx₂ b₁ b₂ hne h₁ h₂ k hk
      exact hdisj (idx₁ + 1) (idx₂ + 1) b₁ b₂ (by omega) h₁ h₂ k hk
    rcases ih hndRest hdisjRest with ⟨hndFlat, hgetFlat, hnoneFlat⟩
    have hdisjHead : ∀ k, k ∈ b.map Prod.fst → k ∉ rest.flatten.map Prod.fst := by
      intro k hk hmem; cases (List.mem_map.mp hmem); rename_i p hT1; cases hT1; rename_i hpFlat hT2; subst hT2
      rcases List.mem_flatten.mp hpFlat with ⟨b', hb'Mem, hpB'⟩
      rcases List.getElem_of_mem hb'Mem with ⟨j, hjLt, hb'Eq⟩
      have hgetJ : (b :: rest)[j + 1]? = some b' := by simp [List.getElem?_eq_getElem hjLt, hb'Eq]
      have hkB' : p.1 ∈ b'.map Prod.fst := List.mem_map.mpr ⟨p, hpB', rfl⟩
      exact hdisj 0 (j + 1) b b' (by omega) rfl hgetJ p.1 hk hkB'
    refine ⟨?_, ?_, ?_⟩
    . simp only [List.flatten_cons, List.map_append, List.nodup_append]
      exact ⟨hndB, hndFlat, fun k₁ hk₁ k₂ hk₂ heq => hdisjHead k₁ hk₁ (heq ▸ hk₂)⟩
    . intro idx b0 k hget hk; cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; simp only [List.flatten_cons]
        exact bucketGet_append_left b rest.flatten k (hdisjHead k hk)
      | succ j =>
        simp only [List.getElem?_cons_succ] at hget; have hkNotB : Not (Membership.mem (b.map Prod.fst) k) := fun hkb =>
          hdisj 0 (j + 1) b b0 (by omega) rfl hget k hkb hk
        simp only [List.flatten_cons]; rw [bucketGet_append_right b rest.flatten k hkNotB]
        exact hgetFlat j b0 k hget hk
    . intro k hnot; simp only [List.flatten_cons]
      have hkNotB : k ∉ b.map Prod.fst := hnot b List.mem_cons_self
      rw [bucketGet_append_right b rest.flatten k hkNotB]
      exact hnoneFlat k (fun b' hb' => hnot b' (List.mem_cons_of_mem _ hb'))
private theorem hamtEntries_spec [DecidableEq K] (hash : K -> Nat) (depth : Nat) (m : Hamt K V)
    (hv : ValidHamtAt hash depth m) : ((hamtEntries m).map Prod.fst).Nodup /\
    (forall k, bucketGet (hamtEntries m) k = hamtGetAt hash depth m k) := by
  cases m with
  | empty => exact .intro (by simp [hamtEntries]) (fun k => by rw [hamtGetAt.eq_def]; rfl)
  | leaf h k' v' => exact .intro (by simp [hamtEntries]) (fun k => by rw [hamtGetAt.eq_def]; rfl)
  | collision bm h bucket =>
    rw [ValidHamtAt.eq_def] at hv
    rcases hv with ⟨_, hbm, _, hnd, _⟩
    subst hbm; (refine .intro hnd (fun k => ?_)); rw [hamtGetAt.eq_def]; simp [hamtEntries]
  | branch bm children =>
    rw [ValidHamtAt.eq_def] at hv; by_cases hlt : depth < MAX_DEPTH
    . simp only [hlt, reduceDIte] at hv
      rcases hv with ⟨hbmLt, _, hlen, hkids⟩
      have hnotColl : isCollisionBitmap bm = false := (collision_flag_disjoint_from_bitmap bm hbmLt).1
      -- Map each child to its entries list and apply `flatten_nodup_and_bucketGet`
      have hchildProp : ∀ idx c, children[idx]? = some c →
          ∃ i, i < 32 ∧ bm.testBit i = true ∧ compressIdx bm i = idx ∧
            ValidHamtAt hash (depth + 1) c ∧
            AllLeaves (fun h => chunkAt h depth = i) c := by
        intro idx c hget
        have hidxLt : idx < children.length := (List.getElem?_eq_some_iff.mp hget).1
        have hidxPop : idx < popcnt32 bm := by rw [← hlen]; exact hidxLt
        rcases compressIdx_surj bm idx hidxPop with ⟨i, hiLt, hbi, hcompEq⟩
        rcases hkids i hiLt hbi with ⟨c', hget', hv', hl'⟩
        rw [hcompEq, hget] at hget'
        injection hget' with hcEq
        subst hcEq
        exact ⟨i, hiLt, hbi, hcompEq, hv', hl'⟩
      have hndEach : ∀ b ∈ children.map hamtEntries, (b.map Prod.fst).Nodup := by
        intro b hb; cases (List.mem_map.mp hb); rename_i c hT1; cases hT1; rename_i hcMem hT2; subst hT2
        rcases List.getElem_of_mem hcMem with ⟨idx, hidxLt, hcEq⟩
        have hget : children[idx]? = some c := by rw [List.getElem?_eq_getElem hidxLt, hcEq]
        rcases hchildProp idx c hget with ⟨_, _, _, _, hvC, _⟩
        exact (hamtEntries_spec hash (depth + 1) c hvC).1
      have hdisj : ∀ (idx₁ idx₂ : Nat) (b₁ b₂ : List (K × V)), idx₁ ≠ idx₂ →
          (children.map hamtEntries)[idx₁]? = some b₁ →
          (children.map hamtEntries)[idx₂]? = some b₂ →
          ∀ k, k ∈ b₁.map Prod.fst → k ∉ b₂.map Prod.fst := by
        intro idx₁ idx₂ b₁ b₂ hne h₁ h₂ k hk₁ hk₂
        rw [List.getElem?_map] at h₁ h₂
        cases hc₁ : children[idx₁]? with
        | none => rw [hc₁] at h₁; simp at h₁
        | some c₁ =>
          cases hc₂ : children[idx₂]? with
          | none => rw [hc₂] at h₂; simp at h₂
          | some c₂ =>
            rw [hc₁] at h₁; rw [hc₂] at h₂
            simp only [Option.map_some, Option.some.injEq] at h₁ h₂
            subst h₁; subst h₂
            rcases hchildProp idx₁ c₁ hc₁ with ⟨i₁, _, _, hcomp₁, hv₁, hl₁⟩
            rcases hchildProp idx₂ c₂ hc₂ with ⟨i₂, _, _, hcomp₂, hv₂, hl₂⟩
            rcases List.mem_map.mp hk₁ with ⟨p₁, hp₁, hpk₁⟩
            rcases List.mem_map.mp hk₂ with ⟨p₂, hp₂, hpk₂⟩
            rcases hamtEntries_allLeaves hash (depth + 1) _ c₁ hv₁ hl₁ p₁ hp₁ with ⟨h₁', hchk₁, hh64₁⟩
            rcases hamtEntries_allLeaves hash (depth + 1) _ c₂ hv₂ hl₂ p₂ hp₂ with ⟨h₂', hchk₂, hh64₂⟩
            have hc1 : chunkAt (hash k) depth = i₁ := by
              rw [← hpk₁, chunkAt_eq_of_hash64_eq hh64₁ hlt, hchk₁]
            have hc2 : chunkAt (hash k) depth = i₂ := by
              rw [← hpk₂, chunkAt_eq_of_hash64_eq hh64₂ hlt, hchk₂]
            have hiEq : i₁ = i₂ := hc1.symm.trans hc2
            subst hiEq
            exact hne (hcomp₁.symm.trans hcomp₂)
      rcases flatten_nodup_and_bucketGet (children.map hamtEntries) hndEach hdisj with
        ⟨hndFlat, hgetFlat, hnoneFlat⟩
      refine .intro ?_ ?_; . simp only [hamtEntries, hamtEntriesList_eq_flatten]; exact hndFlat
      . intro k; simp only [hamtEntries, hamtEntriesList_eq_flatten]; rw [hamtGetAt.eq_def]
        simp only [hlt, reduceDIte, hnotColl, Bool.false_eq_true, reduceIte]; let i := chunkAt (hash k) depth
        have hiLt : i < 32 := chunkAt_lt_32 (hash k) depth; cases hbi : bm.testBit i with
        | false =>
          simp only [Bool.false_eq_true, reduceIte]; apply hnoneFlat k; intro b hb hkB
          rcases List.mem_map.mp hb with ⟨c, hcMem, rfl⟩
          rcases List.getElem_of_mem hcMem with ⟨idx, hidxLt, hcEq⟩
          have hget : children[idx]? = some c := by rw [List.getElem?_eq_getElem hidxLt, hcEq]
          rcases hchildProp idx c hget with ⟨j, _, hbj, _, hvC, hlC⟩
          rcases List.mem_map.mp hkB with ⟨p, hp, hpk⟩
          rcases hamtEntries_allLeaves hash (depth + 1) _ c hvC hlC p hp with ⟨h', hchk, hh64⟩
          have hiEqJ : i = j := by
            (show chunkAt (hash k) depth = j); rw [<- hpk, chunkAt_eq_of_hash64_eq hh64 hlt, hchk]
          rw [hiEqJ] at hbi; rw [hbj] at hbi; contradiction
        | true =>
          rcases hkids i hiLt hbi with ⟨child, hgetC, hvC, hlC⟩
          dsimp only [i] at hgetC; simp only [reduceIte]; rw [hgetC]; dsimp only
          have hih := (hamtEntries_spec hash (depth + 1) child hvC).2 k
          by_cases hkIn : k ∈ (hamtEntries child).map Prod.fst
          · have hmapGet : (children.map hamtEntries)[compressIdx bm i]? = some (hamtEntries child) := by
              rw [List.getElem?_map]; dsimp only [i]; rw [hgetC]; rfl
            rw [hgetFlat (compressIdx bm i) (hamtEntries child) k hmapGet hkIn, hih]
          · have hchildNone : bucketGet (hamtEntries child) k = none :=
              bucketGet_none_of_not_mem (hamtEntries child) k hkIn
            rw [<- hih, hchildNone]; apply hnoneFlat k; intro b hb hkB
            rcases List.mem_map.mp hb with ⟨c, hcMem, rfl⟩
            rcases List.getElem_of_mem hcMem with ⟨idx, hidxLt, hcEq⟩
            have hget : children[idx]? = some c := by rw [List.getElem?_eq_getElem hidxLt, hcEq]
            rcases hchildProp idx c hget with ⟨j, _, _, hcompJ, hvC', hlC'⟩
            rcases List.mem_map.mp hkB with ⟨p, hp, hpk⟩
            rcases hamtEntries_allLeaves hash (depth + 1) _ c hvC' hlC' p hp with ⟨h', hchk, hh64⟩
            have hiEqJ : chunkAt (hash k) depth = j := by rw [<- hpk, chunkAt_eq_of_hash64_eq hh64 hlt, hchk]
            rw [<- hiEqJ] at hcompJ; rw [hcompJ, hget] at hgetC; (injection hgetC with hcEq'); subst hcEq'
            exact hkIn hkB
    . simp only [hlt, reduceDIte] at hv
termination_by MAX_DEPTH - depth
private theorem hamtGet_putList_not_mem [DecidableEq K] (hash : K → Nat)
    (m : Hamt K V) (entries : List (K × V)) (k : K)
    (hv : ValidHamt hash m) (hnot : k ∉ entries.map Prod.fst) :
    hamtGet hash (hamtPutList hash m entries) k = hamtGet hash m k := by
  induction entries generalizing m with
  | nil => rfl | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot; simp only [hamtPutList]
    rw [ih (hamtPut hash m p.1 p.2) (hamt_put_preserves_valid hash m p.1 p.2 hv) hnot.2]
    exact hamt_get_put_other hash m p.1 k p.2 hv (Ne.symm hnot.1)
private theorem hamtGet_putList [DecidableEq K] (hash : K → Nat)
    (a : Hamt K V) (entries : List (K × V)) (k : K)
    (ha : ValidHamt hash a) (hnd : (entries.map Prod.fst).Nodup) :
    hamtGet hash (hamtPutList hash a entries) k =
      (bucketGet entries k).orElse (fun _ => hamtGet hash a k) := by
  induction entries generalizing a with
  | nil => rfl | cons p rest ih =>
    cases p; rename_i k1 v1; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [hamtPutList, bucketGet]
    by_cases hk : k1 = k
    . subst hk; simp only [reduceIte, Option.orElse]
      rw [hamtGet_putList_not_mem hash (hamtPut hash a k1 v1) rest k1 (hamt_put_preserves_valid hash a k1 v1 ha) hnd.1]
      exact hamt_get_put_same hash a k1 v1 ha
    . simp only [hk, reduceIte]; rw [ih (hamtPut hash a k1 v1) (hamt_put_preserves_valid hash a k1 v1 ha) hnd.2]
      cases bucketGet rest k with
      | some v => rfl | none => simp only [Option.orElse]; exact hamt_get_put_other hash a k1 k v1 ha hk

/-- **Theorem 19 (`hamt_get_merge`)**:
    Right-biased persistent HAMT merge: looking up `k` in `hamtMerge hash a b` returns
    `b`'s binding if present, otherwise falling back to `a`'s binding. -/
theorem hamt_get_merge [DecidableEq K] (hash : K → Nat)
    (a b : Hamt K V) (k : K) (ha : ValidHamt hash a) (hb : ValidHamt hash b) :
    hamtGet hash (hamtMerge hash a b) k =
      (hamtGet hash b k).orElse (fun _ => hamtGet hash a k) := by
  unfold hamtMerge; cases (hamtEntries_spec hash 0 b hb); rename_i hnd hgetEq
  rw [hamtGet_putList hash a (hamtEntries b) k ha hnd, hgetEq k]; rfl
private theorem splitLeaves_containsCollisionHNode (depth h1 : Nat) (k1 : K) (v1 : V)
    (h2 : Nat) (k2 : K) (v2 : V) (_hd : depth <= MAX_DEPTH) (heq : hash64 h1 = hash64 h2) :
    containsCollisionHNode (splitLeaves depth h1 k1 v1 h2 k2 v2) := by
  unfold splitLeaves; by_cases hlt : depth < MAX_DEPTH
  . simp only [hlt, reduceDIte]; have hchk : chunkAt h1 depth = chunkAt h2 depth := chunkAt_eq_of_hash64_eq heq hlt
    rw [ite_pos hchk]; exact Or.inl (splitLeaves_containsCollisionHNode (depth + 1) h1 k1 v1 h2 k2 v2 (by omega) heq)
  . simp only [hlt, reduceDIte, containsCollisionHNode]; exact .intro trivial (by decide)
termination_by MAX_DEPTH - depth
private theorem splitLeaves_no_collision_of_hash64_ne (depth h1 : Nat) (k1 : K) (v1 : V) (h2 : Nat) (k2 : K) (v2 : V)
    (hd : depth <= MAX_DEPTH) (hsame : SamePathAt depth h1 h2) (hne : Ne (hash64 h1) (hash64 h2)) : Not
    (containsCollisionHNode (splitLeaves depth h1 k1 v1 h2 k2 v2)) := by
  unfold splitLeaves; by_cases hlt : depth < MAX_DEPTH
  . simp only [hlt, reduceDIte]; by_cases hchk : chunkAt h1 depth = chunkAt h2 depth
    . rw [ite_pos hchk]; simp only [containsCollisionHNode, containsCollisionHNode.containsCollisionHNodeList, or_false]
      exact splitLeaves_no_collision_of_hash64_ne (depth + 1) h1 k1 v1 h2 k2 v2
        (by omega) (samePathAt_succ hsame hchk) hne
    . rw [ite_neg hchk]; unfold makeTwoBranch
      split <;> simp [containsCollisionHNode, containsCollisionHNode.containsCollisionHNodeList]
  . (have hdeq : depth = MAX_DEPTH := by omega); subst hdeq
    exact absurd ((samePathAt_13_iff_hash64_eq h1 h2).mp hsame) hne
termination_by MAX_DEPTH - depth

/-- **Theorem 20 (`hamt_hash_collision_sound`)**:
    Even under a maximally colliding constant 64-bit hash (`fun _ => 0`), inserting distinct
    keys `k₁ ≠ k₂` descends all 13 trie levels into a bit-32 `COLLISION_FLAG = 4294967296`
    collision HNODE (`containsCollisionHNode m₂`), preserving `ValidHamt` and exact
    `hamtGet`/`hamtDel` behavior (including collapsing the collision node back to a single
    leaf upon deletion of `k₁`). -/
theorem hamt_hash_collision_sound [DecidableEq K] (k₁ k₂ : K) (v₁ v₂ : V) (hne : k₁ ≠ k₂) :
    let constHash : K → Nat := fun _ => 0
    let m₀ : Hamt K V := .empty
    let m₁ := hamtPut constHash m₀ k₁ v₁
    let m₂ := hamtPut constHash m₁ k₂ v₂
    let m₃ := hamtDel constHash m₂ k₁
    ValidHamt constHash m₂ ∧
    containsCollisionHNode m₂ ∧
    hamtGet constHash m₂ k₁ = some v₁ ∧
    hamtGet constHash m₂ k₂ = some v₂ ∧
    hamtGet constHash m₃ k₁ = none ∧
    hamtGet constHash m₃ k₂ = some v₂ := by
  have hv₀ : ValidHamt (fun (_ : K) => (0 : Nat)) (Hamt.empty : Hamt K V) := by
    rw [ValidHamt, ValidHamtAt.eq_def]; omega
  have hv₁ := hamt_put_preserves_valid (fun _ => 0) Hamt.empty k₁ v₁ hv₀
  have hv₂ := hamt_put_preserves_valid (fun _ => 0) _ k₂ v₂ hv₁
  have hcoll : containsCollisionHNode (hamtPut (fun _ => 0) (hamtPut (fun _ => 0) Hamt.empty k₁ v₁) k₂ v₂) := by
    change containsCollisionHNode (hamtPutAt (fun _ => 0) 0 (hamtPutAt (fun _ => 0) 0 .empty k₁ v₁) k₂ v₂)
    rw [hamtPutAt.eq_def]; dsimp only; rw [hamtPutAt.eq_def]; simp only [hne, reduceIte]
    exact splitLeaves_containsCollisionHNode 0 0 k₁ v₁ 0 k₂ v₂ (by omega) rfl
  refine ⟨hv₂, hcoll, ?_, ?_, ?_, ?_⟩
  · rw [hamt_get_put_other _ _ k₂ k₁ v₂ hv₁ (Ne.symm hne)]
    exact hamt_get_put_same _ _ k₁ v₁ hv₀
  · exact hamt_get_put_same _ _ k₂ v₂ hv₁
  · exact hamt_get_del_same _ _ k₁ hv₂
  · rw [hamt_get_del_other _ _ k₁ k₂ hv₂ hne]
    exact hamt_get_put_same _ _ k₂ v₂ hv₁

/-- **Theorem 21 (`hamt_64bit_top4bits_distinguish`)**:
    Keys whose 64-bit hashes agree on all lower 60 bits (`0` vs `1 <<< 60`) are separated
    at trie level 12 (`shift = 60`, top 4 bits `0 ≠ 1`) without creating a collision HNODE,
    proving exact 64-bit discrimination across all 13 levels (`0..12`). -/
theorem hamt_64bit_top4bits_distinguish [DecidableEq K] (k₁ k₂ : K) (v₁ v₂ : V) (hne : k₁ ≠ k₂) :
    let topHash : K → Nat := fun k => if k = k₁ then 0 else (1 <<< 60)
    let m₁ := hamtPut topHash (Hamt.empty : Hamt K V) k₁ v₁
    let m₂ := hamtPut topHash m₁ k₂ v₂
    chunkAt (topHash k₁) 12 = 0 ∧
    chunkAt (topHash k₂) 12 = 1 ∧
    ValidHamt topHash m₂ ∧
    ¬ containsCollisionHNode m₂ ∧
    hamtGet topHash m₂ k₁ = some v₁ ∧
    hamtGet topHash m₂ k₂ = some v₂ := by
  let topHash : K → Nat := fun k => if k = k₁ then 0 else (1 <<< 60)
  have h1 : topHash k₁ = 0 := by simp [topHash]
  have h2 : topHash k₂ = 1 <<< 60 := by simp [topHash, Ne.symm hne]
  have hchk1 : chunkAt (topHash k₁) 12 = 0 := by rw [h1]; decide
  have hchk2 : chunkAt (topHash k₂) 12 = 1 := by rw [h2]; decide
  have hv₀ : ValidHamt topHash (Hamt.empty : Hamt K V) := by
    rw [ValidHamt, ValidHamtAt.eq_def]; omega
  have hv₁ := hamt_put_preserves_valid topHash Hamt.empty k₁ v₁ hv₀
  have hv₂ := hamt_put_preserves_valid topHash _ k₂ v₂ hv₁
  have hnoColl : ¬ containsCollisionHNode (hamtPut topHash (hamtPut topHash Hamt.empty k₁ v₁) k₂ v₂) := by
    change ¬ containsCollisionHNode (hamtPutAt topHash 0 (hamtPutAt topHash 0 .empty k₁ v₁) k₂ v₂)
    rw [hamtPutAt.eq_def]; dsimp only; rw [hamtPutAt.eq_def]; simp only [hne, reduceIte, h1, h2]
    exact splitLeaves_no_collision_of_hash64_ne 0 0 k₁ v₁ (1 <<< 60) k₂ v₂
      (by omega) (samePathAt_zero 0 (1 <<< 60)) (by decide)
  refine ⟨hchk1, hchk2, hv₂, hnoColl, ?_, ?_⟩
  · rw [hamt_get_put_other topHash _ k₂ k₁ v₂ hv₁ (Ne.symm hne)]
    exact hamt_get_put_same topHash _ k₁ v₁ hv₀
  · exact hamt_get_put_same topHash _ k₂ v₂ hv₁


/-! ============================================================================
    Axiom Footprint Certification (must contain ZERO sorryAx, ZERO custom axioms)
    ============================================================================ -/

#print axioms cheneyWF_empty
#print axioms cheney_fwd_injective
#print axioms cheney_fwd_idempotent_sharing
#print axioms cheney_copyPtr_preserves_wellformed
#print axioms cheney_step_preserves_wellformed
#print axioms cheney_scan_terminates
#print axioms cheney_gc_preserves_iso_and_no_dangling
#print axioms rt_rem_slot_preserves_remset_complete
#print axioms minor_gc_remset_complete_sound
#print axioms missing_rem_slot_loses_nursery_obj
#print axioms popcnt_compress_idx_lt
#print axioms popcnt_compress_idx_insert_le
#print axioms collision_flag_disjoint_from_bitmap
#print axioms chunkAt_level12_lt_16
#print axioms hamt_put_preserves_valid
#print axioms hamt_del_preserves_valid
#print axioms hamt_merge_preserves_valid
#print axioms hamt_get_put_same
#print axioms hamt_get_put_other
#print axioms hamt_get_del_same
#print axioms hamt_get_del_other
#print axioms hamt_persistence_immutability
#print axioms hamt_get_merge
#print axioms hamt_hash_collision_sound
#print axioms hamt_64bit_top4bits_distinguish

end AlienGCHamtProofs

