/-
  X64Mir.lean -- Clean-room Lean 4.36.0 (Init-only) concrete x86-64 MIR, `SafePrefixTree`,
  verifier-owned `X64HelperAbi`, unified plain-overwrite TC-interval store authorization,
  generalized balanced `FrameState`, provenance-tagged `ProjProcObs` / `flattenFdBytes`,
  heap-parameterized sequenced `AirLauncherObs`, and relocation-aware `X64RuntimeContract`.

  Design inspired by anthropics/rattle (https://github.com/anthropics/rattle, Anthropic PBC,
  Apache-2.0); implemented 100% clean-room from scratch.
  Zero sorry, standard Lean axioms only, Init-only.
-/

import X64Elf

namespace Alien.Tv.X64

/-! ### 1. Lazy `SafePrefixTree` (`O(log K)` Point Writes, `O(1)` Prefix Query & Reset) -/

/-- Static-shape balanced binary tree over `[0, extra_argc_max)` with lazy `.allFalse` subtrees
    and cached `prefixLen` per node. Delivers worst-case `O(log(2 + K))` point writes even
    under adversarial alternating slot-0 rewrites, `O(1)` `gs:[200] := K` publication/call checks,
    and `O(1)` full extra-arg reset via `.allFalse len`. -/
inductive SafePrefixTree where
  | allFalse (len : Nat)
  | leaf     (safe : Bool)
  | node     (len leftLen prefLen : Nat) (l r : SafePrefixTree)
  deriving DecidableEq, Repr

namespace SafePrefixTree

@[inline] def byteSpan : SafePrefixTree → Nat
  | .allFalse n        => n
  | .leaf _            => 1
  | .node n _ _ _ _    => n

@[inline] def prefixLen : SafePrefixTree → Nat
  | .allFalse _        => 0
  | .leaf b            => if b then 1 else 0
  | .node _ _ p _ _    => p

@[inline] def mkNode (l r : SafePrefixTree) : SafePrefixTree :=
  let ln := l.byteSpan
  let rn := r.byteSpan
  let lp := l.prefixLen
  let p  := if lp == ln then ln + r.prefixLen else lp
  .node (ln + rn) ln p l r

/-- `O(1)` full logical reset of all extra-arg slots. -/
@[inline] def reset (len : Nat) : SafePrefixTree := .allFalse len

/-- Point lookup (`O(log K)`). -/
def getSlot : SafePrefixTree → Nat → Bool
  | .allFalse _, _      => false
  | .leaf b, 0          => b
  | .leaf _, _ + 1      => false
  | .node _ ln _ l r, i => if i < ln then l.getSlot i else r.getSlot (i - ln)

/-- Structural well-formedness asserting exact cached `len`, `leftLen`, and `prefixLen`. -/
def wf : SafePrefixTree → Prop
  | .allFalse _ => True
  | .leaf _     => True
  | .node n ln p l r =>
    n = l.byteSpan + r.byteSpan ∧
    ln = l.byteSpan ∧
    p = (if l.prefixLen == l.byteSpan then l.byteSpan + r.prefixLen else l.prefixLen) ∧
    l.wf ∧ r.wf

/-- Structurally recursive helper expanding `.allFalse n` along the single root-to-leaf path for `i` (`O(log n)`, pure kernel-reducible). -/
def setAllFalseAux : Nat → Nat → Nat → SafePrefixTree
  | 0, n, _ => if n ≤ 1 then .leaf true else .allFalse n
  | fuel + 1, n, i =>
    if n ≤ 1 then .leaf true
    else if i < n / 2 then
      mkNode (setAllFalseAux fuel (n / 2) i) (.allFalse (n - n / 2))
    else
      mkNode (.allFalse (n / 2)) (setAllFalseAux fuel (n - n / 2) (i - n / 2))

/-- Point update (`O(log K)` worst-case, expanding `.allFalse` lazily only along the root-to-leaf path; structural recursion for kernel `rfl`/`decide`). -/
def setSlot : SafePrefixTree → Nat → Bool → SafePrefixTree
  | .allFalse n, i, v =>
    if i ≥ n then .allFalse n
    else if !v then .allFalse n
    else setAllFalseAux n n i
  | .leaf b, i, v =>
    if i == 0 then .leaf v else .leaf b
  | .node n ln p l r, i, v =>
    if i ≥ n then .node n ln p l r
    else if i < ln then mkNode (l.setSlot i v) r
    else mkNode l (r.setSlot (i - ln) v)

/-- Build a `SafePrefixTree` over `[0, len)` from a list of initially safe slot indices. -/
def ofIndices (len : Nat) (idxs : List Nat) : SafePrefixTree :=
  idxs.foldl (fun t i => t.setSlot i true) (.allFalse len)

/-- Pointwise subset check (`a ⊆ b`), skipping `.allFalse` subtrees in `O(1)`. -/
def subset : SafePrefixTree → SafePrefixTree → Bool
  | .allFalse _, _ => true
  | .leaf false, _ => true
  | .leaf true, b  => b.getSlot 0
  | .node _ ln _ la ra, .allFalse _ =>
    subset la (.allFalse ln) && subset ra (.allFalse (la.byteSpan + ra.byteSpan - ln))
  | .node _ _ _ la ra, .node _ _ _ lb rb =>
    subset la lb && subset ra rb
  | _, _ => false

theorem prefixLen_le_span (t : SafePrefixTree) (hwf : t.wf) : t.prefixLen ≤ t.byteSpan := by
  induction t with
  | allFalse n => simp [prefixLen]
  | leaf b => cases b <;> simp [prefixLen, byteSpan]
  | node n ln p l r ihl ihr =>
    obtain ⟨hn, _, hp, hwl, hwr⟩ := hwf
    have hl := ihl hwl
    have hr := ihr hwr
    change p ≤ n
    rw [hn, hp]
    split <;> omega

/-- **Proved `SafePrefixTree` prefix soundness (`0 sorry`):**
    every index strictly below `t.prefixLen` is guaranteed `.valSafe` (`t.getSlot i = true`). -/
theorem prefixLen_sound (t : SafePrefixTree) (hwf : t.wf) :
    ∀ i, i < t.prefixLen → t.getSlot i = true := by
  induction t with
  | allFalse n => intro i hi; simp [prefixLen] at hi
  | leaf b =>
    intro i hi
    cases b
    · simp [prefixLen] at hi
    · simp [prefixLen] at hi
      have : i = 0 := by omega
      subst this; rfl
  | node n ln p l r ihl ihr =>
    obtain ⟨hn, hln, hp, hwl, hwr⟩ := hwf
    intro i hi
    change i < p at hi
    rw [hp] at hi
    change (if i < ln then l.getSlot i else r.getSlot (i - ln)) = true
    rw [hln]
    by_cases hFull : (l.prefixLen == l.byteSpan) = true
    · simp only [hFull, ↓reduceIte] at hi
      have hFull' : l.prefixLen = l.byteSpan := by simpa using hFull
      by_cases hlt : i < l.byteSpan
      · simp only [hlt, ↓reduceIte]; exact ihl hwl i (by omega)
      · simp only [hlt, ↓reduceIte]; exact ihr hwr (i - l.byteSpan) (by omega)
    · simp only [hFull, Bool.false_eq_true, ↓reduceIte] at hi
      have hlLe := prefixLen_le_span l hwl
      have hlt : i < l.byteSpan := by omega
      simp only [hlt, ↓reduceIte]
      exact ihl hwl i hi

theorem mkNode_wf (l r : SafePrefixTree) (hl : l.wf) (hr : r.wf) : (mkNode l r).wf :=
  ⟨rfl, rfl, rfl, hl, hr⟩

private theorem setAllFalseAux_span (fuel n i : Nat) (hPos : 0 < n) :
    (setAllFalseAux fuel n i).byteSpan = n := by
  induction fuel generalizing n i with
  | zero =>
    unfold setAllFalseAux
    split
    · have : n = 1 := by omega
      simp [byteSpan, this]
    · rfl
  | succ f ih =>
    unfold setAllFalseAux
    split
    · have : n = 1 := by omega
      simp [byteSpan, this]
    · rename_i hGt1
      split
      · change (setAllFalseAux f (n / 2) i).byteSpan + (n - n / 2) = n
        rw [ih (n / 2) i (by omega)]; omega
      · change n / 2 + (setAllFalseAux f (n - n / 2) (i - n / 2)).byteSpan = n
        rw [ih (n - n / 2) (i - n / 2) (by omega)]; omega

theorem set_allFalse_span (n i : Nat) (v : Bool) : (setSlot (.allFalse n) i v).byteSpan = n := by
  unfold setSlot
  split; · rfl
  · split; · rfl
    · exact setAllFalseAux_span n n i (by omega)

theorem set_span (t : SafePrefixTree) (hwf : t.wf) (i : Nat) (v : Bool) :
    (t.setSlot i v).byteSpan = t.byteSpan := by
  induction t generalizing i with
  | allFalse n => exact set_allFalse_span n i v
  | leaf b => unfold setSlot; split <;> rfl
  | node n ln p l r ihl ihr =>
    obtain ⟨hn, hln, _, hwl, hwr⟩ := hwf
    unfold setSlot
    split; · rfl
    · split
      · change (l.setSlot i v).byteSpan + r.byteSpan = n
        rw [ihl hwl i, hn]
      · change l.byteSpan + (r.setSlot (i - ln) v).byteSpan = n
        rw [ihr hwr (i - ln), hn]

private theorem setAllFalseAux_wf (fuel n i : Nat) : (setAllFalseAux fuel n i).wf := by
  induction fuel generalizing n i with
  | zero => unfold setAllFalseAux; split <;> trivial
  | succ f ih =>
    unfold setAllFalseAux
    split; · trivial
    · split
      · exact mkNode_wf _ _ (ih (n / 2) i) trivial
      · exact mkNode_wf _ _ trivial (ih (n - n / 2) (i - n / 2))

theorem set_allFalse_wf (n i : Nat) (v : Bool) : (setSlot (.allFalse n) i v).wf := by
  unfold setSlot
  split; · trivial
  · split; · trivial
    · exact setAllFalseAux_wf n n i

/-- **Proved `SafePrefixTree.set` well-formedness preservation (`0 sorry`).** -/
theorem set_wf (t : SafePrefixTree) (hwf : t.wf) (i : Nat) (v : Bool) :
    (t.setSlot i v).wf := by
  induction t generalizing i with
  | allFalse n => exact set_allFalse_wf n i v
  | leaf b => unfold setSlot; split <;> trivial
  | node n ln p l r ihl ihr =>
    obtain ⟨hn, hln, hp, hwl, hwr⟩ := hwf
    unfold setSlot
    split
    · exact ⟨hn, hln, hp, hwl, hwr⟩
    · split
      · exact mkNode_wf _ _ (ihl hwl i) hwr
      · exact mkNode_wf _ _ hwl (ihr hwr (i - ln))

private theorem get_setAllFalseAux_same (fuel n i : Nat) (hFuel : n ≤ fuel) (hi : i < n) :
    (setAllFalseAux fuel n i).getSlot i = true := by
  induction fuel generalizing n i with
  | zero => omega
  | succ f ih =>
    unfold setAllFalseAux
    split
    · rename_i hLe1; have : i = 0 := by omega
      subst this; rfl
    · rename_i hGt1
      split
      · rename_i hlt
        change (if i < (setAllFalseAux f (n / 2) i).byteSpan then (setAllFalseAux f (n / 2) i).getSlot i else _) = true
        rw [setAllFalseAux_span f (n / 2) i (by omega)]; simp only [hlt, ↓reduceIte]
        exact ih (n / 2) i (by omega) hlt
      · rename_i hge
        change (if i < n / 2 then _ else (setAllFalseAux f (n - n / 2) (i - n / 2)).getSlot (i - n / 2)) = true
        simp only [hge, ↓reduceIte]
        exact ih (n - n / 2) (i - n / 2) (by omega) (by omega)

theorem get_set_allFalse_same (n i : Nat) (v : Bool) (hi : i < n) :
    (setSlot (.allFalse n) i v).getSlot i = v := by
  cases v
  · unfold setSlot; have hNotGe : ¬ (i ≥ n) := by omega
    simp [hNotGe, getSlot]
  · unfold setSlot
    have hNotGe : ¬ (i ≥ n) := by omega
    simp only [hNotGe, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    exact get_setAllFalseAux_same n n i (Nat.le_refl n) hi

/-- **Proved `SafePrefixTree` read-after-write same-index correctness (`0 sorry`).** -/
theorem get_set_same (t : SafePrefixTree) (hwf : t.wf) (i : Nat) (v : Bool) (hi : i < t.byteSpan) :
    (t.setSlot i v).getSlot i = v := by
  induction t generalizing i with
  | allFalse n => exact get_set_allFalse_same n i v hi
  | leaf b =>
    have : i = 0 := by simp [byteSpan] at hi; omega
    subst this; simp [setSlot, getSlot]
  | node n ln p l r ihl ihr =>
    obtain ⟨hn, hln, _, hwl, hwr⟩ := hwf
    unfold setSlot
    have hNotGe : ¬ (i ≥ n) := by simp [byteSpan] at hi; omega
    simp only [hNotGe, ↓reduceIte]
    by_cases hlt : i < ln
    · simp only [hlt, ↓reduceIte]
      change (if i < (l.setSlot i v).byteSpan then (l.setSlot i v).getSlot i else _) = v
      rw [set_span l hwl i v, ← hln]; simp only [hlt, ↓reduceIte]
      exact ihl hwl i (by omega)
    · simp only [hlt, ↓reduceIte]
      change (if i < l.byteSpan then _ else (r.setSlot (i - ln) v).getSlot (i - l.byteSpan)) = v
      rw [← hln]; simp only [hlt, ↓reduceIte]
      exact ihr hwr (i - ln) (by simp [byteSpan] at hi; omega)

private theorem get_setAllFalseAux_other (fuel n i j : Nat) (hi : i < n) (hne : j ≠ i) :
    (setAllFalseAux fuel n i).getSlot j = false := by
  induction fuel generalizing n i j with
  | zero =>
    unfold setAllFalseAux
    split
    · cases j
      · exfalso; omega
      · rfl
    · rfl
  | succ f ih =>
    unfold setAllFalseAux
    split
    · cases j
      · exfalso; omega
      · rfl
    · rename_i hGt1
      split
      · rename_i hlt
        change (if j < (setAllFalseAux f (n / 2) i).byteSpan then (setAllFalseAux f (n / 2) i).getSlot j else false) = false
        rw [setAllFalseAux_span f (n / 2) i (by omega)]
        split
        · exact ih (n / 2) i j hlt hne
        · rfl
      · rename_i hge
        change (if j < n / 2 then false else (setAllFalseAux f (n - n / 2) (i - n / 2)).getSlot (j - n / 2)) = false
        split
        · rfl
        · rename_i hjge; exact ih (n - n / 2) (i - n / 2) (j - n / 2) (by omega) (by omega)

theorem get_set_allFalse_other (n i j : Nat) (v : Bool) (hne : j ≠ i) :
    (setSlot (.allFalse n) i v).getSlot j = false := by
  cases v
  · unfold setSlot; split <;> rfl
  · unfold setSlot
    split; · rfl
    · rename_i hNotGe
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact get_setAllFalseAux_other n n i j (by omega) hne

/-- **Proved `SafePrefixTree` read-after-write other-index frame correctness (`0 sorry`).** -/
theorem get_set_other (t : SafePrefixTree) (hwf : t.wf) (i j : Nat) (v : Bool) (hne : j ≠ i) :
    (t.setSlot i v).getSlot j = t.getSlot j := by
  induction t generalizing i j with
  | allFalse n => exact get_set_allFalse_other n i j v hne
  | leaf b =>
    unfold setSlot
    split
    · rename_i hi0
      have hi0' : i = 0 := by simpa using hi0
      cases j
      · exact absurd hi0'.symm hne
      · rfl
    · rfl
  | node n ln p l r ihl ihr =>
    obtain ⟨hn, hln, _, hwl, hwr⟩ := hwf
    unfold setSlot
    split; · rfl
    · split
      · rename_i _ hilt
        change (if j < (l.setSlot i v).byteSpan then (l.setSlot i v).getSlot j else r.getSlot (j - (l.setSlot i v).byteSpan)) =
               if j < ln then l.getSlot j else r.getSlot (j - ln)
        rw [set_span l hwl i v, ← hln]
        split
        · exact ihl hwl i j hne
        · rfl
      · rename_i _ hige
        change (if j < l.byteSpan then l.getSlot j else (r.setSlot (i - ln) v).getSlot (j - l.byteSpan)) =
               if j < ln then l.getSlot j else r.getSlot (j - ln)
        rw [← hln]
        split
        · rfl
        · rename_i hjge; exact ihr hwr (i - ln) (j - ln) (by omega)

theorem reset_wf (len : Nat) : (reset len).wf := trivial
theorem reset_prefixLen (len : Nat) : (reset len).prefixLen = 0 := rfl

end SafePrefixTree

/-! ### 2. Verifier-Owned `X64HelperAbi` & Pinned Runtime Registry -/

/-- Per-symbol trap payload specification (`ObsRel` / `OptValRel` alignment). -/
inductive TrapPayloadSpec where
  | none
  | noPayload  (kind : TrapKind)
  | regPayload (kind : TrapKind) (reg : Reg64)
  deriving DecidableEq, Repr

/-- Verifier-owned ABI signature for every grounded runtime helper.
    Note: `clobbersExtraBank` is strictly separated from `mayCollect` (every collecting helper
    and every template helper not proved free of `gs:[200]`/`gs:[512..)` writes sets
    `clobbersExtraBank := true`, requiring `curExtraArgc == 0` at entry and resetting
    `extraSafe := .allFalse extra_argc_max` in `O(1)` on return). -/
structure X64HelperAbi where
  sym               : String
  mayCollect        : Bool
  noReturn          : Bool
  requiresAlign16   : Bool
  clobbersExtraBank : Bool
  trapPayload       : TrapPayloadSpec
  argRegs           : List Reg64
  retRegs           : List Reg64
  clobberRegs       : List Reg64
  deriving DecidableEq, Repr

/-- Closed verifier-owned helper ABI registry.
    Explicitly rejects `rt_err_val` (allocating formatter, `XM28`) and `rt_b_xa_try`
    (callback/unwind helper) fail-closed in H1 v1 by returning `none`. -/
def lookupHelperAbi (sym : String) : Option X64HelperAbi :=
  match sym with
  -- Pinned zero-push assembly write-barrier slow path (`src/xa_comp_mod_tramp.aln:388-405`)
  | "rt_x64_wr_slow" => some
    { sym := sym, mayCollect := false, noReturn := false, requiresAlign16 := false
    , clobbersExtraBank := false, trapPayload := .none
    , argRegs := [Reg64.r10], retRegs := [Reg64.r10], clobberRegs := [Reg64.r10, Reg64.r11] }
  -- Collecting allocator / GC slow paths (`curExtraArgc == 0` required at entry, returns `gs:[200] == 0`;
  -- Claude C2: real `rt_alloc_slow` and `rt_gc_entry` mutate `r12` (`hp`) and `r13` (`hl`)!)
  | "rt_alloc_slow" | "rt_gc_entry" => some
    { sym := sym, mayCollect := true, noReturn := false, requiresAlign16 := true
    , clobbersExtraBank := true, trapPayload := .none
    , argRegs := [Reg64.rdi], retRegs := [Reg64.rax]
    , clobberRegs := [Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.rsi, Reg64.rdi,
                      Reg64.r8, Reg64.r9, Reg64.r10, Reg64.r11, Reg64.r12, Reg64.r13] }
  -- Non-collecting noreturn payload-less trap stubs (`src/xa_air_rt_core.aln:236-304`)
  | "rt_div_zero"       => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .div0,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_prim_oob"       => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .bounds, argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_prim_oob_val"   => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .bounds, argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_pair"       => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .pair,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_pair_val"   => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .pair,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_type"       => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .type,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_type_val"   => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .type,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_not_str_val"=> some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .type,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_not_num_val"=> some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .type,   argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_err_str_big_val"=> some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .cap,    argRegs := [], retRegs := [], clobberRegs := [] }
  | "rt_sb_stack_err"   => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .noPayload .stack,  argRegs := [], retRegs := [], clobberRegs := [] }
  -- Non-collecting noreturn payload-bearing trap stub (`src/xa_be_x64_term.aln:1420-1433`)
  | "rt_err_i64_val"    => some { sym := sym, mayCollect := false, noReturn := true, requiresAlign16 := false, clobbersExtraBank := true, trapPayload := .regPayload .i64 Reg64.rdi, argRegs := [Reg64.rdi], retRegs := [], clobberRegs := [] }
  -- Explicit v1 exclusions (`rt_err_val` allocates via `rt_b_format_sexp`, `rt_b_xa_try` re-enters callbacks)
  | _ => none

/-! ### 3. Unified Plain-Overwrite Resolved-TC-Byte-Interval Transfer & Proved Zero JIT-Table Invariant -/

/-- Static classification of the source value written by a TC plain-overwrite store. -/
inductive TcStoreVal where
  | constNat (k : Nat) (isValSafe : Bool) -- known constant (e.g. `mov-gsi64` or compacted `mov-gsr` after `mov-ri` / self-`xor`)
  | valSafe                               -- proved GC-safe tagged `.val` word
  | heapReg (r : Reg64)                   -- `r12` (`hp`) or `r13` (`hl`)
  | raw                                   -- arbitrary raw word (invalidates root slots)
  deriving DecidableEq, Repr

/-- Closed AOT TC allowlist intervals:
    `[200, 208)` (`extra_argc`), `[216, 264)` (MV count/marker + 4 MV roots `[232, 264)`),
    `[512, 8704)` (1024 extra-arg words), `[70016, 70024)` (`hp`), `[70024, 70032)` (`hl`). -/
def tcIntervalAllowed (off width : Nat) : Bool :=
  let hi := off + width
  width > 0 &&
  ((200 ≤ off && hi ≤ 208) ||
   (216 ≤ off && hi ≤ 264) ||
   (512 ≤ off && hi ≤ 8704) ||
   (70016 ≤ off && hi ≤ 70024) ||
   (70024 ≤ off && hi ≤ 70032))

/-- Two half-open byte intervals `[a1, b1)` and `[a2, b2)` overlap iff `a1 < b2 ∧ a2 < b1`. -/
@[inline] def byteIntervalsOverlap (a1 b1 a2 b2 : Nat) : Bool :=
  a1 < b2 && a2 < b1

/-- Invalidate every MV-root bit `j ∈ {0, 1, 2, 3}` whose 8-byte word `[232 + 8*j, 240 + 8*j)`
    overlaps `[off, off + width)`. -/
def invalidateMvOverlaps (mvSafe : BitVec 4) (off width : Nat) : BitVec 4 :=
  let hi := off + width
  let clr (m : BitVec 4) (j : Nat) : BitVec 4 :=
    if byteIntervalsOverlap off hi (232 + 8 * j) (240 + 8 * j) then m &&& ~~~(1#4 <<< j) else m
  clr (clr (clr (clr mvSafe 0) 1) 2) 3

/-- Invalidate every extra-arg slot `i` whose 8-byte word `[512 + 8*i, 520 + 8*i)` overlaps `[off, off + width)`. -/
def invalidateExtraOverlaps (extra : SafePrefixTree) (off width : Nat) : SafePrefixTree :=
  let hi := off + width
  if hi ≤ 512 || off ≥ 8704 then extra
  else
    let loIdx := if off ≤ 512 then 0 else (off - 512) / 8
    let hiIdx := (min hi 8704 - 512 + 7) / 8
    let rec go (t : SafePrefixTree) (idx : Nat) : Nat → SafePrefixTree
      | 0     => t
      | k + 1 => go (t.setSlot idx false) (idx + 1) k
    go extra loIdx (hiIdx - loIdx)

/-- Unified checked TC store transfer on resolved byte interval `[off, off + width)`.
    - Rejects RMW (`!ins.isPlainStore`, e.g. `aluIdxMR64` numeric `190`) unconditionally.
    - Rejects any byte outside the closed AOT TC allowlist (`XM29a`).
    - Any overlap with `[200, 208)` MUST be exact 8-byte store to `off = 200` with proved constant
      `0 ≤ K ≤ 1024` AND `K ≤ extraSafe.prefixLen` (`XM35c`, `XM37a`).
    - Any overlap with `[232, 264)` / `[512, 8704)` invalidates EVERY overlapping root word
      unless exact 8-byte aligned plain overwrite (`off % 8 = 0 ∧ width = 8`) of a proved `.valSafe` word (`XM37b`). -/
def checkTcStoreTransfer (ins : X64Inst) (off width : Nat) (sv : TcStoreVal)
    (curExtraArgc : Nat) (mvSafe : BitVec 4) (extraSafe : SafePrefixTree) :
    Option (Nat × BitVec 4 × SafePrefixTree) :=
  if !ins.isPlainStore then none
  else if !tcIntervalAllowed off width then none
  else if byteIntervalsOverlap off (off + width) 200 208 then
    if off == 200 && width == 8 then
      match sv with
      | .constNat k _ =>
        if k ≤ 1024 && k ≤ extraSafe.prefixLen then some (k, mvSafe, extraSafe) else none
      | _ => none
    else none
  else if byteIntervalsOverlap off (off + width) 70016 70024 then
    if off == 70016 && width == 8 && sv == .heapReg Reg64.r12 then some (curExtraArgc, mvSafe, extraSafe) else none
  else if byteIntervalsOverlap off (off + width) 70024 70032 then
    if off == 70024 && width == 8 && sv == .heapReg Reg64.r13 then some (curExtraArgc, mvSafe, extraSafe) else none
  else if byteIntervalsOverlap off (off + width) 232 264 then
    let mvCleared := invalidateMvOverlaps mvSafe off width
    let isSafeVal := match sv with | .valSafe => true | .constNat _ b => b | _ => false
    if off % 8 == 0 && width == 8 && isSafeVal && 232 ≤ off && off < 264 then
      let j := (off - 232) / 8
      some (curExtraArgc, mvCleared ||| (1#4 <<< j), extraSafe)
    else
      some (curExtraArgc, mvCleared, extraSafe)
  else if byteIntervalsOverlap off (off + width) 512 8704 then
    let exCleared := invalidateExtraOverlaps extraSafe off width
    let isSafeVal := match sv with | .valSafe => true | .constNat _ b => b | _ => false
    if off % 8 == 0 && width == 8 && isSafeVal && 512 ≤ off && off < 8704 then
      let i := (off - 512) / 8
      some (curExtraArgc, mvSafe, exCleared.setSlot i true)
    else
      some (curExtraArgc, mvSafe, exCleared)
  else
    some (curExtraArgc, mvSafe, extraSafe)

/-- **Proved Zero JIT-Table Invariant across ALL certified user TC stores (`0 sorry`):**
    every TC store accepted by `checkTcStoreTransfer` is strictly disjoint from `[296, 312)`
    (`jit_exp` at `tc[296]` and `jit_end` at `tc[304]`), and rejects all RMW opcodes. -/
theorem checkTcStoreTransfer_preserves_jit_zero (ins : X64Inst) (off width : Nat)
    (sv : TcStoreVal) (curExtra : Nat) (mv : BitVec 4) (ex : SafePrefixTree) (res : Nat × BitVec 4 × SafePrefixTree)
    (hOk : checkTcStoreTransfer ins off width sv curExtra mv ex = some res) :
    ins.isRmwMem = false ∧ byteIntervalsOverlap off (off + width) 296 312 = false := by
  unfold checkTcStoreTransfer at hOk
  split at hOk; · contradiction
  rename_i hPlain
  split at hOk; · contradiction
  rename_i hAllow
  have hPlainT : ins.isPlainStore = true := by cases hc : ins.isPlainStore <;> simp_all
  have hNotRmw : ins.isRmwMem = false := by
    cases hr : ins.isRmwMem
    · rfl
    · exfalso; have := X64Inst.isRmwMem_not_plainStore ins hr; rw [hPlainT] at this; contradiction
  have hAllowT : tcIntervalAllowed off width = true := by cases hc : tcIntervalAllowed off width <;> simp_all
  simp only [tcIntervalAllowed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAllowT
  have hDisj : byteIntervalsOverlap off (off + width) 296 312 = false := by
    simp only [byteIntervalsOverlap, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases hAllowT.2 with (((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨h3, _⟩) | ⟨h4, _⟩) | ⟨h5, _⟩ <;> omega
  exact ⟨hNotRmw, hDisj⟩

/-! ### 4. Generalized Balanced Canonical `FrameState` & Universal 4-Region Root Checking -/

inductive FrameMode where
  | unframed
  | framed
  | trapTail
  deriving DecidableEq, Repr

inductive HdrState where
  | absent
  | allocatedUninit
  | liveHeader (gcSlots : Nat)
  deriving DecidableEq, Repr

/-- SysV x86-64 callee-saved GPR predicate (`rbx`, `r12`, `r13`, `r14`, `r15`). -/
@[inline] def isCalleeSaved (r : Reg64) : Bool :=
  r == Reg64.rbx || r == Reg64.r12 || r == Reg64.r13 || r == Reg64.r14 || r == Reg64.r15

/-- Alien x86-64 call-preserved callee-saved GPR predicate across collecting/allocating calls
    (`rbx`, `rbp`, `r14`, `r15` ONLY; strictly excludes `r12` (`hp`) and `r13` (`hl`), closing Claude C2!). -/
@[inline] def isCallPreservedCallee (r : Reg64) : Bool :=
  r == Reg64.rbx || r == Reg64.rbp || r == Reg64.r14 || r == Reg64.r15

/-- SysV x86-64 caller-saved GPR predicate (`rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8`..`r11`). -/
@[inline] def isCallerSaved (r : Reg64) : Bool :=
  r == Reg64.rax || r == Reg64.rcx || r == Reg64.rdx || r == Reg64.rsi ||
  r == Reg64.rdi || r == Reg64.r8  || r == Reg64.r9  || r == Reg64.r10 || r == Reg64.r11

@[inline] def calleeBitMask (r : Reg64) : BitVec 5 :=
  if r == Reg64.rbx then 1#5
  else if r == Reg64.r12 then 2#5
  else if r == Reg64.r13 then 4#5
  else if r == Reg64.r14 then 8#5
  else if r == Reg64.r15 then 16#5
  else 0#5

@[inline] def isCalleeIntact (ci : BitVec 5) (r : Reg64) : Bool :=
  let m := calleeBitMask r
  m != 0#5 && (ci &&& m) == m

@[inline] def updateCalleeIntact (ci : BitVec 5) (r : Reg64) (intact : Bool) : BitVec 5 :=
  let m := calleeBitMask r
  if m == 0#5 then ci
  else if intact then ci ||| m
  else ci &&& ~~~m

/-- Update live `hp`/`hl` validity bitmask (`bit 0 = r12`, `bit 1 = r13`) on user register writes. -/
@[inline] def updateHpHlValid (hh : BitVec 2) (r : Reg64) (valid : Bool) : BitVec 2 :=
  if r == Reg64.r12 then (if valid then hh ||| 1#2 else hh &&& ~~~1#2)
  else if r == Reg64.r13 then (if valid then hh ||| 2#2 else hh &&& ~~~2#2)
  else hh

/-- Fixed-width per-block frame & root summary state joined by exact equality across CFG merges. -/
structure FrameState where
  mode          : FrameMode
  stkDepth      : Int
  rbpRel        : Option Int
  frameMinDepth : Int
  hdrState      : HdrState
  rootRegSafe   : BitVec 3   -- bits 0,1,2 = `rbx`, `r14`, `r15`
  tcMvSafe      : BitVec 4   -- bits 0..3  = TC MV-root slots `[232, 264)`
  curExtraArgc  : Nat        -- currently published `gs:[200]` (`0..1024`)
  calleeIntact  : BitVec 5 := 31#5 -- bits 0..4 = `rbx`, `r12`, `r13`, `r14`, `r15` hold caller entry values
  hpHlValid     : BitVec 2 := 3#2  -- bits 0..1 = `r12` (`hp`), `r13` (`hl`) hold live uncorrupted bump-allocator values
  deriving DecidableEq, Repr

/-- Initial function-entry `FrameState` (matching stock AOT entry ABI). -/
def FrameState.entry (arity : Nat) : FrameState :=
  { mode          := .unframed
  , stkDepth      := 0
  , rbpRel        := none
  , frameMinDepth := 0
  , hdrState      := .absent
  , rootRegSafe   := 7#3
  , tcMvSafe      := 15#4
  , curExtraArgc  := if arity > 6 then arity - 6 else 0
  , calleeIntact  := 31#5
  , hpHlValid     := 3#2 }

/-- `O(n)` prefix check on sorted duplicate-free `stackInit`: verifies `{0, 1, ..., n - 1} ⊆ stackInit`. -/
def hasPrefix0ToN : List Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | x :: xs, expected, rem + 1 =>
    x == expected && hasPrefix0ToN xs (expected + 1) rem

/-- Check that every counted stack slot `0 ≤ k < n` is present in sorted duplicate-free `stackInit` (`O(n)`). -/
def allCountedSlotsSafe (stackInit : List Nat) (n : Nat) : Bool :=
  hasPrefix0ToN stackInit 0 n

/-- Universal 4-region user-call check (ALL user calls treated uniformly as `mayCollect = true` in H1 v1):
    requires `.framed`, `.liveHeader n` with all `0 ≤ k < n` in `stackInit`,
    `rootRegSafe == 7#3`, `tcMvSafe == 15#4`, `hpHlValid == 3#2`,
    `curExtraArgc == max(0, calleeArity - 6)`, `curExtraArgc ≤ extraSafe.prefixLen`,
    and SysV 16-byte stack alignment (`stkDepth % 16 = -8`).
    On return: drops unscanned stack slots `k ≥ n`, resets `extraSafe := .allFalse extraMax` in `O(1)`,
    sets `curExtraArgc := 0`, restores `tcMvSafe := 15#4`, and drops `calleeIntact` for `r12`/`r13`
    (since the callee may allocate/collect and mutate `hp`/`hl`, closing Claude C2). -/
def checkUserCallBoundary (fs : FrameState) (stackInit : List Nat) (extraSafe : SafePrefixTree)
    (extraMax calleeArity : Nat) : Option (FrameState × List Nat × SafePrefixTree) :=
  let needExtra := if calleeArity > 6 then calleeArity - 6 else 0
  match fs.mode, fs.hdrState with
  | .framed, .liveHeader n =>
    let aligned := (fs.stkDepth % 16 == 8) || (fs.stkDepth % 16 == -8)
    if aligned && allCountedSlotsSafe stackInit n &&
       fs.rootRegSafe == 7#3 && fs.tcMvSafe == 15#4 && fs.hpHlValid == 3#2 &&
       fs.curExtraArgc == needExtra && needExtra ≤ extraSafe.prefixLen then
      let stackPost := stackInit.filter (fun k => k < n)
      let fsPost := { fs with curExtraArgc := 0, tcMvSafe := 15#4, calleeIntact := fs.calleeIntact &&& ~~~6#5 }
      some (fsPost, stackPost, SafePrefixTree.reset extraMax)
    else none
  | _, _ => none

/-- Check grounded runtime helper call boundary per verifier-owned `X64HelperAbi`:
    - Collecting helpers require `.framed`, `.liveHeader n`, all `0 ≤ k < n` in `stackInit`,
      `rootRegSafe == 7#3`, `tcMvSafe == 15#4`, `hpHlValid == 3#2`, AND `curExtraArgc == 0` (`XM35f`);
      on return, drop `calleeIntact` for `r12`/`r13` (Claude C2).
    - Non-collecting `clobbersExtraBank` helpers require `curExtraArgc == 0` and reset `extraSafe` in `O(1)`.
    - Non-collecting non-clobbering helpers (`rt_x64_wr_slow`) preserve `stackInit`/`extraSafe`/`curExtraArgc`/`calleeIntact`. -/
def checkHelperCallBoundary (abi : X64HelperAbi) (fs : FrameState) (stackInit : List Nat)
    (extraSafe : SafePrefixTree) (extraMax : Nat) : Option (FrameState × List Nat × SafePrefixTree) :=
  let alignOk := !abi.requiresAlign16 || (fs.stkDepth % 16 == 8) || (fs.stkDepth % 16 == -8)
  if !alignOk then none
  else if abi.mayCollect then
    match fs.mode, fs.hdrState with
    | .framed, .liveHeader n =>
      if allCountedSlotsSafe stackInit n && fs.rootRegSafe == 7#3 &&
         fs.tcMvSafe == 15#4 && fs.hpHlValid == 3#2 && fs.curExtraArgc == 0 then
        some ({ fs with curExtraArgc := 0, tcMvSafe := 15#4, calleeIntact := fs.calleeIntact &&& ~~~6#5 },
              stackInit.filter (fun k => k < n), SafePrefixTree.reset extraMax)
      else none
    | _, _ => none
  else if abi.noReturn then
    -- Walker-safe header required on every framed trapping transfer (`.trapTail` admitted only frameless)
    match fs.mode, fs.hdrState with
    | .framed, .liveHeader _ => some (fs, stackInit, extraSafe)
    | .trapTail, .absent     => some (fs, stackInit, extraSafe)
    | _, _                   => none
  else if abi.clobbersExtraBank then
    if fs.curExtraArgc == 0 then some (fs, stackInit, SafePrefixTree.reset extraMax) else none
  else
    some (fs, stackInit, extraSafe)

/-- Universal 4-region tail-call boundary check (`src/xa_be_x64_term.aln:1329-1343`, `XM35d`, M3, Claude C2):
    requires `rbx`/`r14`/`r15` intact (`calleeIntact &&& 25#5 == 25#5`) and live uncorrupted `hp`/`hl` (`hpHlValid == 3#2`). -/
def checkTailCallBoundary (fs : FrameState) (extraSafe : SafePrefixTree) (calleeArity : Nat) : Bool :=
  let needExtra := if calleeArity > 6 then calleeArity - 6 else 0
  fs.mode == .unframed && fs.stkDepth == 0 && fs.rbpRel.isNone && fs.hdrState == .absent &&
  fs.rootRegSafe == 7#3 && fs.tcMvSafe == 15#4 &&
  (fs.calleeIntact &&& 25#5) == 25#5 && fs.hpHlValid == 3#2 &&
  fs.curExtraArgc == needExtra && needExtra ≤ extraSafe.prefixLen

/-- Universal function-return boundary check (`ret`, M3, Claude C2):
    requires `rbx`/`r14`/`r15` intact (`calleeIntact &&& 25#5 == 25#5`) and live uncorrupted `hp`/`hl` (`hpHlValid == 3#2`). -/
def checkRetBoundary (fs : FrameState) : Bool :=
  fs.mode == .unframed && fs.stkDepth == 0 && fs.rbpRel.isNone && fs.hdrState == .absent &&
  fs.rootRegSafe == 7#3 && fs.tcMvSafe == 15#4 &&
  (fs.calleeIntact &&& 25#5) == 25#5 && fs.hpHlValid == 3#2 &&
  fs.curExtraArgc == 0

/-! ### 5. Concrete Numeric x86-64 MIR (`X64MirMod`) -/

/-- Concrete numeric x86-64 MIR instruction (107 Tier-1 opcodes + 9 layout/data pseudo-ops). -/
inductive X64MirItem where
  | inst       (ins : X64Inst) (symTarget : Option String := none)
  | label      (name : String)
  | quadData   (val : BitVec 64)
  | quadLabel  (lbl : String)
  | ascii      (bytes : List UInt8)
  | zeroBytes  (count : Nat)
  | alignPad   (align : Nat)  -- 8, 16, 32, or 64
  deriving DecidableEq, Repr

/-- One certified concrete x86-64 MIR function bound to its decoded ELF code span. -/
structure X64MirFn where
  name         : String
  codeStartVA  : BitVec 64
  codeEndVA    : BitVec 64
  arity        : Nat
  retShape     : Nat
  maxGcSlots   : Nat
  items        : List X64MirItem
  deriving DecidableEq, Repr

/-- Complete concrete numeric x86-64 MIR module (Layer 3A semantic target). -/
structure X64MirMod where
  fns      : List X64MirFn
  initRoot : Option String
  deriving DecidableEq, Repr

/-! ### 6. Provenance-Tagged `ProjProcObs`, `flattenFdBytes` & Sequenced `AirLauncherObs` -/

/-- Write provenance separating user/postlude semantic I/O from runtime trap diagnostics. -/
inductive WriteOrigin where
  | userOrPostlude
  | trapDiag
  deriving DecidableEq, Repr

structure RawWriteEvent where
  fd     : Nat
  origin : WriteOrigin
  bytes  : List UInt8
  deriving DecidableEq, Repr

/-- Flatten provenance-filtered `WriteOrigin.userOrPostlude` write events into an ordered
    `(fd, byte)` stream, erasing zero-length writes and never reordering across fds. -/
def flattenFdBytes : List RawWriteEvent → List (Nat × UInt8)
  | []      => []
  | e :: rs =>
    match e.origin with
    | .trapDiag       => flattenFdBytes rs
    | .userOrPostlude => e.bytes.map (fun b => (e.fd, b)) ++ flattenFdBytes rs

/-- **Proved append homomorphism of `flattenFdBytes` (`0 sorry`).** -/
theorem flattenFdBytes_append (a b : List RawWriteEvent) :
    flattenFdBytes (a ++ b) = flattenFdBytes a ++ flattenFdBytes b := by
  induction a with
  | nil => rfl
  | cons e rs ih =>
    cases ho : e.origin <;> simp [flattenFdBytes, ho, ih, List.append_assoc]

/-- **Proved `List.IsPrefix` monotonicity of `flattenFdBytes` (`0 sorry`).** -/
theorem flattenFdBytes_prefix_mono (a b : List RawWriteEvent) (h : a <+: b) :
    flattenFdBytes a <+: flattenFdBytes b := by
  obtain ⟨suf, rfl⟩ := h
  rw [flattenFdBytes_append]
  exact ⟨flattenFdBytes suf, rfl⟩

/-- **Proved zero-length write erasure (`0 sorry`).** -/
theorem flattenFdBytes_erases_empty (e : RawWriteEvent) (rs : List RawWriteEvent) (h : e.bytes = []) :
    flattenFdBytes (e :: rs) = flattenFdBytes rs := by
  cases ho : e.origin <;> simp [flattenFdBytes, ho, h]

/-- **Proved trap-diagnostic provenance isolation (`0 sorry`):**
    `WriteOrigin.trapDiag` writes are excluded purely by provenance (never by stderr text content). -/
theorem flattenFdBytes_ignores_trapDiag (e : RawWriteEvent) (rs : List RawWriteEvent)
    (h : e.origin = .trapDiag) :
    flattenFdBytes (e :: rs) = flattenFdBytes rs := by
  simp [flattenFdBytes, h]

/-- Projected process observation (`ProjProcObs`), separating AIR semantic traps from
    dedicated launcher postlude formatter traps (`LauncherPostludeTrap`). -/
inductive ProjOutcome where
  | exitCode     (wexit : UInt8)
  | rtTrap       (kind : TrapKind) (payload : Option Val64)
  | postludeTrap (pt : LauncherPostludeTrap)
  | hwFault      (f : X64HwFault)
  | diverge
  deriving DecidableEq, Repr

structure ProjProcObs where
  ioBytes : List (Nat × UInt8)
  outcome : ProjOutcome
  deriving DecidableEq, Repr

/-- Concrete operational execution state tracking architectural x86-64 state, raw I/O event log,
    termination/trap/fault outcome, and UB flag (shared by MIR and ELF operational semantics). -/
structure ExecState where
  mach   : X64State
  ioLog  : List RawWriteEvent
  status : Option ProjOutcome := none
  hasUb  : Bool := false

/-- Alias emphasizing the concrete MIR execution state paired with ELF execution. -/
abbrev MirExecState := ExecState

/-- Canonical entry `MirExecState` at startup with empty I/O log, active status (`none`),
    empty call stack, and zero UB. -/
@[inline] def initialMirExecState (st : X64State) : MirExecState :=
  { mach := st, ioLog := [], status := none, hasUb := false }

/-- Sequenced `(init, root, postlude)` launcher observation parameterized by `fmt : RouteBFormatter`
    and explicit post-root heap `H_post` (`AirLauncherObs`). -/
def projectRouteOutcome (route : ParsedCliRoute) (fmt : RouteBFormatter)
    (initTrapped : Option (TrapKind × Option Val64))
    (rootRes : Option (Val64 × HeapModel))
    (rootTrapped : Option (TrapKind × Option Val64))
    (userWrites : List RawWriteEvent) : ProjProcObs :=
  let baseIo := flattenFdBytes userWrites
  match initTrapped with
  | some (k, p) => { ioBytes := baseIo, outcome := .rtTrap k p }
  | none =>
    match rootTrapped with
    | some (k, p) => { ioBytes := baseIo, outcome := .rtTrap k p }
    | none =>
      match route, rootRes with
      | .routeC _, _ => { ioBytes := baseIo, outcome := .exitCode 0 }
      | .routeA, some (res0, _) =>
        let rawCode : UInt8 :=
          if res0.isDefined && res0.val.extractLsb' 0 3 == 0#3 then
            UInt8.ofNat ((BitVec.sshiftRight res0.val 3).toNat % 256)
          else 0
        { ioBytes := baseIo, outcome := .exitCode rawCode }
      | .routeB _ _, some (res0, hPost) =>
        match formatRouteB fmt res0 hPost with
        | .ok bs =>
          let postEvt : RawWriteEvent := { fd := 1, origin := .userOrPostlude, bytes := bs ++ [0x0A] }
          { ioBytes := flattenFdBytes (userWrites ++ [postEvt]), outcome := .exitCode 0 }
        | .error pt =>
          { ioBytes := baseIo, outcome := .postludeTrap pt }
      | _, none => { ioBytes := baseIo, outcome := .diverge }

/-! ### 7. Relocation-Aware `X64RuntimeContract`, `HelperOutcome`, `RuntimeCallStep` & Non-Vacuity Proof -/

/-- Explicit 3-way disjoint runtime helper execution outcome (GPT-A C2):
    distinguishes normal return, terminal runtime trap (`exit_group(1)` with `stderr`
    `WriteOrigin.trapDiag` provenance), and divergence so returning helpers (`rt_alloc_slow`,
    `rt_gc_entry`, `rt_x64_wr_slow`) cannot vacuously satisfy `clause2HelperSim` by returning `none`. -/
inductive HelperOutcome where
  | returning    (stAfter : X64State) (io : List RawWriteEvent)
  | terminalTrap (exitStatus : UInt8) (diagIo : List RawWriteEvent)
  | diverging

/-- Abstract relocation-aware runtime oracle parameterizing `checkX64ElfStage3_sound`.
    `stepHelper` models the high-level heap/value helper transition; `applyState` models the
    concrete x86-64 architectural state transition on a returning runtime helper call;
    `helperOutcome` explicitly classifies every helper call into `.returning`, `.terminalTrap`,
    or `.diverging`. -/
structure X64RuntimeOracle where
  stepHelper    : String → List Val64 → HeapModel → Option (List Val64 × HeapModel × List RawWriteEvent)
  applyState    : String → List Val64 → X64State → Option (X64State × List RawWriteEvent)
  helperOutcome : String → List Val64 → X64State → HelperOutcome

/-- Read `n` consecutive bytes from concrete machine memory `mem` starting at `va`. -/
def X64Mem.readBytesAt (mem : X64Mem) (va : BitVec 64) : Nat → Option (List UInt8)
  | 0     => some []
  | n + 1 =>
    match mem.readU8 false va with
    | .ok b =>
      match mem.readBytesAt (va + 1#64) n with
      | some rest => some (UInt8.ofBitVec b :: rest)
      | none      => none
    | .error _ => none

/-- Single-step raw Tier-1 x86-64 machine execution fetching directly from `img.elfBT`'s
    RX segment `[elfBaseVA + codeOff, elfBaseVA + textEnd)` and stepping via `X64Sem.stepX64`. -/
def stepX64ElfRaw (img : Elf64Image) (hw : CpuFeatures) (st : X64State) : Option X64State :=
  let pc := st.rip.toNat
  if pc < elfBaseVA + img.codeOff || pc ≥ elfBaseVA + img.textEnd then none
  else
    let off := pc - elfBaseVA
    match decodeInst img.elfBT off img.textEnd with
    | none => none
    | some (ins, nextPos) =>
      if nextPos ≤ off || nextPos > img.textEnd then none
      else
        match stepX64 hw st ins (nextPos - off) with
        | .ok st' => some st'
        | _       => none

/-- Bounded `n`-step concrete machine execution of grounded RX bytes in `img.elfBT` via `stepX64`. -/
def execX64ElfN (img : Elf64Image) (hw : CpuFeatures) : Nat → X64State → Option X64State
  | 0, st     => some st
  | n + 1, st =>
    match stepX64ElfRaw img hw st with
    | some st' => execX64ElfN img hw n st'
    | none     => none

/-- Concrete Linux x86-64 terminal trap syscall trace (`write(2, diagBytes)` + `exit_group(exitStatus)`),
    grounded directly in `execX64ElfN` execution of `img.elfBT`'s RX trap stub bytes (GPT-A #1,
    Gemini L1, Claude L-1):
    1. `n1` concrete decoded `stepX64` instructions from `s_entry` reach `s_write` whose RIP points to
       a `0x0F 0x05` (`syscall`) in `img.elfBT` with `rax = 1` (`SYS_write`), `rdi = 2` (stderr),
       `rsi = msgVA`, `rdx = diagBytes.length`, and `s_write.mem.readBytesAt msgVA diagBytes.length = some diagBytes`.
    2. For ANY kernel-returned `retRax` and Linux x86-64 `syscall`-clobbered `rcxClob`, `r11Clob`,
       advancing past the 2-byte `syscall` and executing `n2` concrete decoded `stepX64` instructions
       reaches `s_exit` whose RIP points to a `0x0F 0x05` (`syscall`) in `img.elfBT` with
       `rax = 231` (`SYS_exit_group`) and `rdi = exitStatus`.
    3. `diagIo` records the exact single `fd = 2`, `WriteOrigin.trapDiag` write event carrying `diagBytes`. -/
inductive TerminalSyscallTrace
    (img : Elf64Image) (hw : CpuFeatures) (s_entry : X64State)
    (exitStatus : UInt8) (diagIo : List RawWriteEvent) : Prop where
  | mk
      (n1 n2 : Nat) (s_write : X64State)
      (msgVA : BitVec 64) (diagBytes : List UInt8)
      (diagNonEmpty : !diagBytes.isEmpty)
      (execWrite    : execX64ElfN img hw n1 s_entry = some s_write)
      (writeInRx    : elfBaseVA + img.codeOff ≤ s_write.rip.toNat ∧ s_write.rip.toNat + 2 ≤ elfBaseVA + img.textEnd)
      (writeOpc     : checkBytesEqBT img.elfBT (s_write.rip.toNat - elfBaseVA) [0x0F, 0x05] = true)
      (writeRax     : s_write.regs Reg64.rax = Val64.defined 1#64)
      (writeRdi     : s_write.regs Reg64.rdi = Val64.defined 2#64)
      (writeRsi     : s_write.regs Reg64.rsi = Val64.defined msgVA)
      (writeRdx     : s_write.regs Reg64.rdx = Val64.defined (BitVec.ofNat 64 diagBytes.length))
      (writeMem     : s_write.mem.readBytesAt msgVA diagBytes.length = some diagBytes)
      (execExit     : ∀ (retRax rcxClob r11Clob : Val64),
                        ∃ s_exit,
                          execX64ElfN img hw n2
                            ((((({ s_write with rip := s_write.rip + 2#64 }).setReg Reg64.rax retRax).setReg Reg64.rcx rcxClob).setReg Reg64.r11 r11Clob))
                            = some s_exit ∧
                          (elfBaseVA + img.codeOff ≤ s_exit.rip.toNat ∧ s_exit.rip.toNat + 2 ≤ elfBaseVA + img.textEnd) ∧
                          checkBytesEqBT img.elfBT (s_exit.rip.toNat - elfBaseVA) [0x0F, 0x05] = true ∧
                          s_exit.regs Reg64.rax = Val64.defined 231#64 ∧
                          s_exit.regs Reg64.rdi = Val64.defined (BitVec.zeroExtend 64 exitStatus.toBitVec))
      (ioMatches    : diagIo = [{ fd := 2, origin := .trapDiag, bytes := diagBytes }]) :
      TerminalSyscallTrace img hw s_entry exitStatus diagIo

/-- Architectural call-entry state precondition for invoking a grounded helper at `entryVA` from
    caller state `st`: `s_entry.rip = entryVA`, `s_entry.rsp = st.rsp - 8` with `retAddr` stored at
    `[s_entry.rsp]`, defined caller `rsp`/`rbp`, writable 8-byte prologue save slot
    `[s_entry.rsp - 8, s_entry.rsp)`, intact RX/TC and caller memory everywhere outside the pushed
    8-byte return slot `[st.rsp - 8, st.rsp)`, and defined ABI arguments loaded in `abi.argRegs`. -/
structure CallFrameReady
    (img : Elf64Image) (st : X64State) (retAddr : BitVec 64)
    (args : List Val64) (entryVA : BitVec 64) (abi : X64HelperAbi)
    (s_entry : X64State) : Prop where
  ripEntry   : s_entry.rip = entryVA
  rspVal     : s_entry.regs Reg64.rsp = Val64.defined ((st.regs Reg64.rsp).val - 8#64)
  rspDef     : (st.regs Reg64.rsp).isDefined = true
  rbpDef     : (st.regs Reg64.rbp).isDefined = true
  rspCanonical : 16 ≤ (st.regs Reg64.rsp).val.toNat ∧ (st.regs Reg64.rsp).val.toNat + 8 ≤ 0x800000000000
  retOnStack : s_entry.mem.readU64 true ((st.regs Reg64.rsp).val - 8#64) = .ok retAddr
  slotWritable : ∀ off : Nat, off < 8 →
                 ∃ b, s_entry.mem.bytes (((st.regs Reg64.rsp).val - 16#64) + BitVec.ofNat 64 off) = some (b, .rw)
  rxIntact   : ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < img.rxMappedEndVA →
                 s_entry.mem.bytes a = img.readImageByte a
  tcEq       : s_entry.mem.tc = st.mem.tc
  memBelow   : ∀ a : BitVec 64, a.toNat + 8 < (st.regs Reg64.rsp).val.toNat →
                 s_entry.mem.bytes a = st.mem.bytes a
  memAbove   : ∀ a : BitVec 64, (st.regs Reg64.rsp).val.toNat ≤ a.toNat →
                 s_entry.mem.bytes a = st.mem.bytes a
  argsLoaded : ∀ i (hi : i < abi.argRegs.length) (hai : i < args.length),
                 s_entry.regs (abi.argRegs[i]'hi) = (args[i]'hai)
  otherRegs  : ∀ r : Reg64, r ≠ Reg64.rsp → r ∉ abi.argRegs → s_entry.regs r = st.regs r

/-- Concrete helper machine-execution predicate grounded directly in `X64Sem.stepX64` / `execX64ElfN`
    (closing GPT-A #1, Gemini M1, Claude M-3, GPT M2, Claude L-3):
    - `.returning stAfter io`: a concrete `execX64ElfN` Tier-1 decoded instruction trace
      from `s_entry` (with `io = []`, `s_entry.rip = entryVA`, `s_entry.mem` containing `img`'s RX
      bytes, and return address on `[s_entry.rsp]`) reaches `s_ret` matching `stAfter` on `rip`,
      `rsp`, all ABI-preserved and return registers (and BOTH `r12` and `r13` on `rt_alloc_slow`
      and `rt_gc_entry`), TC state, and ALL memory outside the callee's bounded scratch stack frame
      `[stAfter.rsp - scratchBytes, stAfter.rsp)` (`scratchBytes <= 65536`).
    - `.terminalTrap exitStatus diagIo`: requires a concrete `TerminalSyscallTrace` executing the
      grounded RX trap stub bytes via `execX64ElfN` to Linux `write(2, diagBytes)` + `exit_group(1)`
      (for arbitrary kernel-clobbered `rax`, `rcx`, `r11`) with matching fd-2 `.trapDiag` provenance!
    - `.diverging`: `s_entry.rip = entryVA` and `entryVA` lies in `img`'s RX segment. -/
inductive HelperMachineExec
    (img : Elf64Image) (hw : CpuFeatures) (sym : String) (entryVA : BitVec 64)
    (s_entry : X64State) : HelperOutcome → Prop where
  | tier1Returning
      {stAfter s_ret : X64State} {io : List RawWriteEvent} {n : Nat}
      (hIoEmpty      : io = [])
      (hInRx         : elfBaseVA + img.codeOff ≤ entryVA.toNat ∧ entryVA.toNat < elfBaseVA + img.textEnd)
      (hRipEntry     : s_entry.rip = entryVA)
      (hRxMem        : ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < img.rxMappedEndVA →
                         s_entry.mem.bytes a = img.readImageByte a)
      (hStepsPos     : 0 < n)
      (hExec         : execX64ElfN img hw n s_entry = some s_ret)
      (hRetRip       : s_ret.rip = stAfter.rip)
      (hRspEq        : s_ret.regs Reg64.rsp = stAfter.regs Reg64.rsp)
      (hAbiMatch     : ∀ abi, lookupHelperAbi sym = some abi →
                         (∀ r, r ∉ abi.clobberRegs → s_ret.regs r = stAfter.regs r) ∧
                         (∀ r ∈ abi.retRegs, s_ret.regs r = stAfter.regs r) ∧
                         ((sym = "rt_alloc_slow" ∨ sym = "rt_gc_entry") →
                           s_ret.regs Reg64.r12 = stAfter.regs Reg64.r12 ∧
                           s_ret.regs Reg64.r13 = stAfter.regs Reg64.r13))
      (hTcEq         : s_ret.mem.tc = stAfter.mem.tc)
      (hMemPreserved : ∃ scratchBytes, scratchBytes ≤ 65536 ∧
                         ∀ a : BitVec 64,
                           a.toNat + scratchBytes < (stAfter.regs Reg64.rsp).val.toNat ∨
                           (stAfter.regs Reg64.rsp).val.toNat ≤ a.toNat →
                             s_ret.mem.bytes a = stAfter.mem.bytes a) :
      HelperMachineExec img hw sym entryVA s_entry (.returning stAfter io)
  | terminalTrapExec
      {exitStatus : UInt8} {diagIo : List RawWriteEvent}
      (hInRx     : elfBaseVA + img.codeOff ≤ entryVA.toNat ∧ entryVA.toNat < elfBaseVA + img.textEnd)
      (hRipEntry : s_entry.rip = entryVA)
      (hRxMem    : ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < img.rxMappedEndVA →
                     s_entry.mem.bytes a = img.readImageByte a)
      (hTrace    : TerminalSyscallTrace img hw s_entry exitStatus diagIo) :
      HelperMachineExec img hw sym entryVA s_entry (.terminalTrap exitStatus diagIo)
  | divergingExec
      (hInRx     : elfBaseVA + img.codeOff ≤ entryVA.toNat ∧ entryVA.toNat < elfBaseVA + img.textEnd)
      (hRipEntry : s_entry.rip = entryVA) :
      HelperMachineExec img hw sym entryVA s_entry .diverging

/-- Explicit runtime-call step transition connecting `stBefore` and `stAfter` via oracle `R`,
    grounded against `img`, `info`, and the closed verifier-owned helper ABI registry. -/
def RuntimeCallStep
    (img : Elf64Image) (info : GroundedLauncherInfo) (R : X64RuntimeOracle)
    (sym : String) (args : List Val64)
    (stBefore stAfter : X64State) (io : List RawWriteEvent) : Prop :=
  img.rxMappedEndVA ≤ img.rwStartVA ∧
  info.exportsTableVA.toNat ≥ img.rwStartVA ∧
  lookupHelperAbi sym ≠ none ∧
  R.applyState sym args stBefore = some (stAfter, io)

/-- Three explicit runtime-world completion premises printed verbatim in `tv-report-v1`. -/
structure RuntimeCompletionPremises where
  marshallingCompletes        : Prop  -- Route B pre-dispatch boxing, `rt_b_reverse`, `rt_apply_list`, `rt_call_clo` (`k<=16`) / `rt_call_clo_vec` (`k>16`), `.Lm4b_cclo_unpack` (`k>6`) complete without OOM/fault
  ioWritesTerminateAndSucceed : Prop  -- every `rt_write_all` terminates with `off == n` (finite `-EINTR` retries, zero non-`EINTR` `rc <= 0`)
  postludeAndTrapComplete     : Prop  -- grounded formatter alias & non-collecting trap stubs complete without OOM/fault/divergence

/-- Launcher return sentinel VA pushed by `_start` onto `[rsp, rsp + 8)` on root entry (`< elfBaseVA`). -/
def launcherRetVA : BitVec 64 := 0#64

/-- SysV x86-64 integer argument registers for the first `min arity 6` root parameters. -/
def routeArgRegs (arity : Nat) : List Reg64 :=
  [Reg64.rdi, Reg64.rsi, Reg64.rdx, Reg64.rcx, Reg64.r8, Reg64.r9].take arity

/-- Hardware `rbp` saved-frame chain predicate: `bp` is a framed caller's base pointer at depth `<= d`
    whose 16-byte `[bp, bp + 16)` header holds `(saved_rbp, ret_addr)`. -/
def IsSavedChainWord (st : X64State) : BitVec 64 → Nat → Prop
  | _, 0     => False
  | bp, d + 1 =>
    bp = (st.regs Reg64.rbp).val ∨
    ∃ bpPrev, IsSavedChainWord st bpPrev d ∧ st.mem.readU64 true bpPrev = .ok bp

/-- Concrete startup stack & unmapped guard-page layout specification supplied by `_start`
    for entry into a certified root function (GPT-A C1, Claude M-1). -/
structure StartupStackSpec
    (dataSpec : X64StaticDataSpec) (bmi2FlagVA : BitVec 64) where
  stackLo    : Nat
  stackHi    : Nat
  entryRsp   : Nat
  guardSpace : 65544 ≤ stackLo
  nonEmpty   : stackLo + 16 ≤ stackHi
  canonical  : stackHi ≤ 0x800000000000
  aboveRwC   : ∀ iv ∈ dataSpec.rwConst, iv.endVA ≤ stackLo - 65544
  aboveBmi2  : bmi2FlagVA.toNat + 8 ≤ stackLo - 65544
  rspInRange : stackLo ≤ entryRsp ∧ entryRsp + 8 ≤ stackHi
  rspAlign16 : entryRsp % 16 = 8

/-- Startup-initialized architectural state predicate supplying the complete initial ABI &
    memory separation facts needed by `InductiveFrameInv` for the selected entry function
    (GPT-A C1, Claude M-1): concrete `StartupStackSpec` with unmapped guard page & SysV 16-byte
    entry-aligned `rsp`, TC-region disjointness from stack/heap/RX/`rwConst`/`rwInitCpu`,
    `tc[296] == 0 ∧ tc[304] == 0`, `gs:[200] == 0`, `r12`/`r13` matching initial heap `hp`/`hl`,
    initial `rwInitCpu` consistent with `hw`, root launcher return sentinel, and exact initial
    `MirExecState` (`mirInit`) at entry block `0` with empty call stack. -/
structure StartupInitialized
    (img : Elf64Image) (dataSpec : X64StaticDataSpec)
    (bmi2FlagVA : BitVec 64) (hw : CpuFeatures)
    (st : X64State) (s_m : MirExecState := initialMirExecState st) : Prop where
  stackLayoutOk   : ∃ (spec : StartupStackSpec dataSpec bmi2FlagVA) (entryRbp : Val64),
                    (st.regs Reg64.rsp).val = BitVec.ofNat 64 spec.entryRsp ∧
                    st.regs Reg64.rbp = entryRbp ∧ entryRbp.isDefined = true ∧
                    st.mem.readU64 true (BitVec.ofNat 64 spec.entryRsp) = .ok launcherRetVA ∧
                    (∀ a : BitVec 64, spec.stackLo - 65544 ≤ a.toNat → a.toNat < spec.stackLo →
                      st.mem.bytes a = none) ∧
                    (∀ a : Nat,
                      (st.regs Reg64.r12).val.toNat ≤ a → a < (st.regs Reg64.r13).val.toNat →
                      ¬ (elfBaseVA ≤ a ∧ a < img.rxMappedEndVA) ∧
                      (∀ iv ∈ dataSpec.rwConst, iv.containsAddr a = false) ∧
                      ¬ (bmi2FlagVA.toNat ≤ a ∧ a < bmi2FlagVA.toNat + 8) ∧
                      (a < spec.stackLo - 65544 ∨ spec.stackHi + 8 ≤ a) ∧
                      (∀ bp d, IsSavedChainWord st bp d → ¬ (bp.toNat ≤ a ∧ a < bp.toNat + 16))) ∧
                    (∀ tcVA, st.mem.readTc64 0#32 = .ok tcVA →
                      ∀ off : Nat, (off < 8704 ∨ (70016 ≤ off ∧ off < 70032)) →
                        let a := (tcVA + BitVec.ofNat 64 off).toNat
                        ¬ (elfBaseVA ≤ a ∧ a < img.rxMappedEndVA) ∧
                        (∀ iv ∈ dataSpec.rwConst, iv.containsAddr a = false) ∧
                        ¬ (bmi2FlagVA.toNat ≤ a ∧ a < bmi2FlagVA.toNat + 8) ∧
                        ¬ ((st.regs Reg64.r12).val.toNat ≤ a ∧ a < (st.regs Reg64.r13).val.toNat) ∧
                        a < spec.stackLo - 65544)
  mirInitMatches  : s_m = initialMirExecState st
  bmi2ByteSet     : st.mem.readU8  false bmi2FlagVA = .ok (if hw.hasBmi2 then 1#8  else 0#8)
  bmi2WordSet     : st.mem.readU64 false bmi2FlagVA = .ok (if hw.hasBmi2 then 1#64 else 0#64)
  jitZero296      : st.mem.readTc64 296#32 = .ok 0#64
  jitZero304      : st.mem.readTc64 304#32 = .ok 0#64
  extraArgcZero   : st.mem.readTc64 200#32 = .ok 0#64
  heapRegsMatchTc : st.mem.readTc64 70016#32 = .ok (st.regs Reg64.r12).val ∧
                    st.mem.readTc64 70024#32 = .ok (st.regs Reg64.r13).val ∧
                    (st.regs Reg64.r12).val.toNat ≤ (st.regs Reg64.r13).val.toNat
  rxIntact        : ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < img.rxMappedEndVA →
                    st.mem.bytes a = img.readImageByte a
  rwConstIntact   : ∀ iv ∈ dataSpec.rwConst, ∀ a : BitVec 64, iv.containsAddr a.toNat = true →
                    st.mem.bytes a = img.readImageByte a
  calleeDef       : ∀ r : Reg64, isCalleeSaved r = true → (st.regs r).isDefined = true
  regsDef         : ∀ r : Reg64, (st.regs r).isDefined = true
  retSentinel     : st.mem.readU64 true (st.regs Reg64.rsp).val = .ok launcherRetVA

/-- Visible relocation-aware runtime contract separating Clause 1 (startup, runtime JIT-table
    preservation & route-indexed transfer to a `StartupInitialized` state at the selected
    certified root's `codeVA` with defined ABI argument registers, GPT-A C2) from Clause 2
    (grounded helper ABI simulation over the 3 caller-live user root regions with `r12`/`r13`
    allowed to mutate on collecting helpers, hardware `rbp` chain preservation, unmapped guard
    preservation, contracted `noReturn` traps via `R.stepHelper`, and moving-GC `ValRel ρ`
    binding concrete return registers to `R.stepHelper`). -/
structure X64RuntimeContract
    (img : Elf64Image) (info : GroundedLauncherInfo) (dataSpec : X64StaticDataSpec)
    (initRoot : Option String) (routeTable : LauncherRouteTable)
    (bmi2FlagVA : BitVec 64) (stubEntry : String → Option (BitVec 64))
    (hw : CpuFeatures) (R : X64RuntimeOracle)
    (P : RuntimeCompletionPremises) : Prop where
  marshallingOk               : P.marshallingCompletes
  ioWritesOk                  : P.ioWritesTerminateAndSucceed
  postludeTrapOk              : P.postludeAndTrapComplete
  staticDataValid             : checkStaticDataSpec img dataSpec = true
  exportsValid                : checkGroundedExports img dataSpec info.exportsTableVA info.exports info.btbl2.isEmpty = some info.btbl2VA
  btbl2Valid                  : checkBtbl2Table img dataSpec info.btbl2VA info.btbl2 = true
  coverageNonempty            : launcherCoverageNonempty routeTable = true
  bmi2DetectSound             : ∀ (st : X64State) (v : BitVec 64),
                                StartupInitialized img dataSpec bmi2FlagVA hw st →
                                st.mem.readU64 false bmi2FlagVA = .ok v → v ≠ 0#64 → hw.hasBmi2 = true
  runtimePreservesBmi2Flag    : ∀ sym args stBefore stAfter io,
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                stAfter.mem.readU8  false bmi2FlagVA = stBefore.mem.readU8  false bmi2FlagVA ∧
                                stAfter.mem.readU64 false bmi2FlagVA = stBefore.mem.readU64 false bmi2FlagVA
  runtimePreservesJitZero     : ∀ sym args stBefore stAfter io,
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                stBefore.mem.readTc64 296#32 = .ok 0#64 →
                                stBefore.mem.readTc64 304#32 = .ok 0#64 →
                                stAfter.mem.readTc64 296#32 = .ok 0#64 ∧ stAfter.mem.readTc64 304#32 = .ok 0#64 ∧
                                stAfter.mem.readTc64 0#32 = stBefore.mem.readTc64 0#32
  runtimePreservesRx          : ∀ sym args stBefore stAfter io,
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < img.rxMappedEndVA →
                                  stAfter.mem.bytes a = stBefore.mem.bytes a
  runtimePreservesRwConst     : ∀ sym args stBefore stAfter io,
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                ∀ iv ∈ dataSpec.rwConst, ∀ a : BitVec 64, iv.containsAddr a.toNat = true →
                                  stAfter.mem.bytes a = stBefore.mem.bytes a
  runtimePreservesUnmapped    : ∀ sym args stBefore stAfter io,
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                ∀ a : BitVec 64, stBefore.mem.bytes a = none → stAfter.mem.bytes a = none
  runtimePreservesFrameChain  : ∀ sym abi args stBefore stAfter io,
                                lookupHelperAbi sym = some abi →
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                (abi.mayCollect = false →
                                  ∀ a : BitVec 64, (stBefore.regs Reg64.rsp).val.toNat ≤ a.toNat →
                                    stAfter.mem.bytes a = stBefore.mem.bytes a) ∧
                                (abi.mayCollect = true →
                                  ∀ bp d, IsSavedChainWord stBefore bp d →
                                    ∀ off : Nat, off < 16 →
                                      stAfter.mem.bytes (bp + BitVec.ofNat 64 off) =
                                        stBefore.mem.bytes (bp + BitVec.ofNat 64 off))
  runtimePreservesCalleeSaved : ∀ sym abi args stBefore stAfter io,
                                lookupHelperAbi sym = some abi →
                                RuntimeCallStep img info R sym args stBefore stAfter io →
                                ∀ r : Reg64,
                                  (isCallPreservedCallee r = true ∨ (abi.mayCollect = false ∧ isCalleeSaved r = true)) →
                                  stAfter.regs r = stBefore.regs r
  runtimePreservesStateEq     : ∀ sym args s1 s2 s1' io,
                                RuntimeCallStep img info R sym args s1 s1' io →
                                StateEqOn (fun r => r != Reg64.r11) FlagMask.empty s1 s2 →
                                ∃ s2', RuntimeCallStep img info R sym args s2 s2' io ∧
                                       StateEqOn (fun r => r != Reg64.r11) FlagMask.empty s1' s2'
  runtimeNoneCompat           : ∀ sym args s1 s2,
                                StateEqOn (fun r => r != Reg64.r11) FlagMask.empty s1 s2 →
                                R.applyState sym args s1 = none →
                                R.applyState sym args s2 = none
  clause1StartupTransfer      : ∀ argv route, ParsedCliInvocation info routeTable argv route →
                                fitsLinuxLaunchEnvelope argv = true ∧
                                ∃ rootVA stInit,
                                  routeSelectedCodeVA info route = some rootVA ∧
                                  StartupInitialized img dataSpec bmi2FlagVA hw stInit ∧
                                  stInit.rip = rootVA ∧
                                  (∀ r ∈ routeArgRegs route.arityOf, (stInit.regs r).isDefined = true)
  clause2HelperSim            : ∀ sym abi, lookupHelperAbi sym = some abi →
                                (abi.mayCollect = true → abi.clobbersExtraBank = true) ∧
                                (abi.noReturn = true →
                                  abi.trapPayload ≠ .none ∧
                                  ∀ args stBefore,
                                    ∃ diagIo,
                                      R.helperOutcome sym args stBefore = .terminalTrap 1 diagIo ∧
                                      (∀ e ∈ diagIo, e.origin = .trapDiag ∧ e.fd = 2) ∧
                                      R.applyState sym args stBefore = none ∧
                                      (∀ h0, ∃ res h1, R.stepHelper sym args h0 = some (res, h1, diagIo))) ∧
                                (abi.noReturn = false →
                                  (∀ args stBefore,
                                    match R.helperOutcome sym args stBefore with
                                    | .returning stAfter io =>
                                      R.applyState sym args stBefore = some (stAfter, io)
                                    | .terminalTrap code diagIo =>
                                      code = 1 ∧ (∀ e ∈ diagIo, e.origin = .trapDiag ∧ e.fd = 2) ∧
                                      R.applyState sym args stBefore = none
                                    | .diverging =>
                                      R.applyState sym args stBefore = none) ∧
                                  (∃ args stBefore stAfter io,
                                    R.helperOutcome sym args stBefore = .returning stAfter io ∧
                                    RuntimeCallStep img info R sym args stBefore stAfter io) ∧
                                  (sym = "rt_alloc_slow" →
                                    ∀ stInit, StartupInitialized img dataSpec bmi2FlagVA hw stInit →
                                    ∀ sz : BitVec 64, 0 < sz.toNat → sz.toNat ≤ 65536 →
                                    (stInit.regs Reg64.r12).val.toNat + sz.toNat ≤ (stInit.regs Reg64.r13).val.toNat →
                                    ∃ stAfter io,
                                      R.helperOutcome "rt_alloc_slow" [Val64.defined sz] stInit = .returning stAfter io ∧
                                      (stAfter.regs Reg64.rax).val = (stInit.regs Reg64.r12).val ∧
                                      (stAfter.regs Reg64.r12).val = (stInit.regs Reg64.r12).val + sz)) ∧
                                (∀ args stBefore stAfter io,
                                  RuntimeCallStep img info R sym args stBefore stAfter io →
                                  abi.noReturn = false ∧
                                  stAfter.rip = stBefore.rip ∧
                                  (∀ r : Reg64, (stBefore.regs r).isDefined = true → (stAfter.regs r).isDefined = true) ∧
                                  (∀ r : Reg64, r ∉ abi.clobberRegs → stAfter.regs r = stBefore.regs r) ∧
                                  stAfter.regs Reg64.rsp = stBefore.regs Reg64.rsp ∧
                                  (sym = "rt_alloc_slow" → ∀ sz : BitVec 64, args = [Val64.defined sz] →
                                    sz.toNat ≤ 65536 → ∀ off : Nat, off < sz.toNat →
                                      let addr := (stAfter.regs Reg64.rax).val + BitVec.ofNat 64 off
                                      (∀ iv ∈ dataSpec.rwConst, iv.containsAddr addr.toNat = false) ∧
                                      ¬ (bmi2FlagVA.toNat ≤ addr.toNat ∧ addr.toNat < bmi2FlagVA.toNat + 8) ∧
                                      (∀ bp d, IsSavedChainWord stBefore bp d →
                                        ¬ (bp.toNat ≤ addr.toNat ∧ addr.toNat < bp.toNat + 16)) ∧
                                      ¬ ((stBefore.regs Reg64.rsp).val.toNat ≤ addr.toNat ∧
                                         addr.toNat < (stBefore.regs Reg64.rsp).val.toNat + 16)) ∧
                                  (∃ (h0 : HeapModel) (res : List Val64) (h1 : HeapModel) (ρ : BitVec 64 → BitVec 64),
                                    R.stepHelper sym args h0 = some (res, h1, io) ∧
                                    res.length = abi.retRegs.length ∧
                                    (∀ i (hi : i < abi.retRegs.length) (hri : i < res.length),
                                      ValRel ρ (stAfter.regs (abi.retRegs[i]'hi)) (res[i]'hri)) ∧
                                    (abi.mayCollect = false → ρ = id))) ∧
                                -- GPT-A #1 + Claude M-3: concrete machine execution witness bound strictly to `stubEntry sym` in `img`'s RX bytes via `stepX64` / `execX64ElfN`
                                (∃ entryVA,
                                  stubEntry sym = some entryVA ∧
                                  elfBaseVA + img.codeOff ≤ entryVA.toNat ∧
                                  entryVA.toNat < elfBaseVA + img.textEnd ∧
                                  (abi.noReturn = true →
                                    ∀ args stInit, StartupInitialized img dataSpec bmi2FlagVA hw stInit →
                                      ∃ diagIo,
                                        R.helperOutcome sym args stInit = .terminalTrap 1 diagIo ∧
                                        HelperMachineExec img hw sym entryVA { stInit with rip := entryVA } (.terminalTrap 1 diagIo)) ∧
                                  (abi.noReturn = false →
                                    (∀ args stBefore stAfter io s_entry,
                                      RuntimeCallStep img info R sym args stBefore stAfter io →
                                      CallFrameReady img stBefore stBefore.rip args entryVA abi s_entry →
                                      HelperMachineExec img hw sym entryVA s_entry (.returning stAfter io)) ∧
                                    (∃ args stBefore stAfter io s_entry,
                                      R.helperOutcome sym args stBefore = .returning stAfter io ∧
                                      RuntimeCallStep img info R sym args stBefore stAfter io ∧
                                      CallFrameReady img stBefore stBefore.rip args entryVA abi s_entry ∧
                                      HelperMachineExec img hw sym entryVA s_entry (.returning stAfter io)) ∧
                                    (sym = "rt_alloc_slow" →
                                      ∀ stInit, StartupInitialized img dataSpec bmi2FlagVA hw stInit →
                                      ∀ sz : BitVec 64, 0 < sz.toNat → sz.toNat ≤ 65536 →
                                      (stInit.regs Reg64.r12).val.toNat + sz.toNat ≤ (stInit.regs Reg64.r13).val.toNat →
                                      ∀ s_entry, CallFrameReady img stInit stInit.rip [Val64.defined sz] entryVA abi s_entry →
                                      ∃ stAfter io,
                                        R.helperOutcome "rt_alloc_slow" [Val64.defined sz] stInit = .returning stAfter io ∧
                                        HelperMachineExec img hw "rt_alloc_slow" entryVA s_entry (.returning stAfter io))))

/-! ### 8. Concrete Machine-Execution Witnesses & Non-Vacuity Proofs (`X64RuntimeContract_satisfiable`, `_v1`) -/

private def witPutU16   (off v : Nat) : Nat := (v % 65536) <<< (8 * off)
private def witPutU32   (off v : Nat) : Nat := (v % 4294967296) <<< (8 * off)
private def witPutU64   (off v : Nat) : Nat := (v % 18446744073709551616) <<< (8 * off)
private def witPutBytes (off : Nat) (bs : List UInt8) : Nat := (ByteTree.packChunk bs) <<< (8 * off)

private def witZeroLeaf256 : ByteTree := .leaf 256 0

private def witMid3328 : ByteTree :=
  let z2 := ByteTree.node 512  witZeroLeaf256 witZeroLeaf256
  let z4 := ByteTree.node 1024 z2 z2
  let z8 := ByteTree.node 2048 z4 z4
  let z5 := ByteTree.node 1280 z4 witZeroLeaf256
  ByteTree.node 3328 z5 z8

/-- Real encoded 4-byte Tier-1 `rt_x64_wr_slow` stub at `0x4000C8`: `xor r10, r10; ret`. -/
def witWrSlowBytes : List UInt8 :=
  [0x4D, 0x31, 0xD2, 0xC3]

/-- Real encoded 19-byte Tier-1 framed `rt_alloc_slow` stub at `0x4000D0` with verified `@LBL` reloc:
    `push rbp; mov rbp, rsp; lea rcx, [rip + 0xF9D] (0x401078); mov rax, r12; add r12, rdi; pop rbp; ret`. -/
def witAllocSlowBytes : List UInt8 :=
  [0x55, 0x48, 0x89, 0xE5, 0x48, 0x8D, 0x0D, 0x9D, 0x0F, 0x00, 0x00, 0x4C, 0x89, 0xE0, 0x49, 0x01, 0xFC, 0x5D, 0xC3]

/-- Real encoded 16-byte Tier-1 framed `rt_gc_entry` stub at `0x4000E4` with verified `@LBL` reloc:
    `push rbp; mov rbp, rsp; lea rcx, [rip + 0xF89] (0x401078); xor rax, rax; pop rbp; ret`. -/
def witGcEntryBytes : List UInt8 :=
  [0x55, 0x48, 0x89, 0xE5, 0x48, 0x8D, 0x0D, 0x89, 0x0F, 0x00, 0x00, 0x48, 0x31, 0xC0, 0x5D, 0xC3]

/-- Build a 12-byte Tier-1 trap stub at `stubVA` loading `msgVA` into `rdi` and jumping to `rt_fatal_exit` (`0x400110`). -/
def mkWitTrapBytes (stubVA msgVA : BitVec 64) : List UInt8 :=
  let leaDisp : BitVec 32 := BitVec.truncate 32 (msgVA - (stubVA + 7#64))
  let jmpDisp : BitVec 32 := BitVec.truncate 32 (0x400110#64 - (stubVA + 12#64))
  [0x48, 0x8D, 0x3D] ++ encodeU32LE leaDisp ++ [0xE9] ++ encodeU32LE jmpDisp

/-- Real encoded 12-byte Tier-1 `rt_div_zero` trap stub at `0x400100`:
    `lea rdi, [rip + 0xF69] (0x401070 "div0\n"); jmp 0x400110 (rt_fatal_exit)`. -/
def witDivZeroBytes : List UInt8 :=
  mkWitTrapBytes 0x400100#64 0x401070#64

/-- Real encoded 34-byte Tier-2 Linux `write(2, rdi, 5); exit_group(1); ud2` stub at `0x400110`. -/
def witFatalExitBytes : List UInt8 :=
  [ 0x48, 0x89, 0xFE, 0xBF, 0x02, 0x00, 0x00, 0x00, 0xBA, 0x05, 0x00, 0x00, 0x00
  , 0xB8, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05
  , 0xB8, 0xE7, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x0F, 0x0B ]

/-- Real encoded 16-byte framed Tier-2 syscall stub (`push rbp; mov rbp, rsp; sub rsp, 8; syscall; add rsp, 8; pop rbp; ret`). -/
def witFramedStub16 : List UInt8 :=
  [0x55, 0x48, 0x89, 0xE5, 0x48, 0x83, 0xEC, 0x08, 0x0F, 0x05, 0x48, 0x83, 0xC4, 0x08, 0x5D, 0xC3]

/-- 12 distinct 5-byte diagnostic messages grounded in `rwConst` (`0x401070` and `0x401080..0x4010B7`). -/
def witDiv0MsgBytes    : List UInt8 := [0x64, 0x69, 0x76, 0x30, 0x0A] -- "div0\n" at 0x401070
def witOob0MsgBytes    : List UInt8 := [0x6F, 0x6F, 0x62, 0x30, 0x0A] -- "oob0\n" at 0x401080
def witOob1MsgBytes    : List UInt8 := [0x6F, 0x6F, 0x62, 0x31, 0x0A] -- "oob1\n" at 0x401085
def witPar0MsgBytes    : List UInt8 := [0x70, 0x61, 0x72, 0x30, 0x0A] -- "par0\n" at 0x40108A
def witPar1MsgBytes    : List UInt8 := [0x70, 0x61, 0x72, 0x31, 0x0A] -- "par1\n" at 0x40108F
def witTyp0MsgBytes    : List UInt8 := [0x74, 0x79, 0x70, 0x30, 0x0A] -- "typ0\n" at 0x401094
def witTyp1MsgBytes    : List UInt8 := [0x74, 0x79, 0x70, 0x31, 0x0A] -- "typ1\n" at 0x401099
def witStr1MsgBytes    : List UInt8 := [0x73, 0x74, 0x72, 0x31, 0x0A] -- "str1\n" at 0x40109E
def witNum1MsgBytes    : List UInt8 := [0x6E, 0x75, 0x6D, 0x31, 0x0A] -- "num1\n" at 0x4010A3
def witBig1MsgBytes    : List UInt8 := [0x62, 0x69, 0x67, 0x31, 0x0A] -- "big1\n" at 0x4010A8
def witStk0MsgBytes    : List UInt8 := [0x73, 0x74, 0x6B, 0x30, 0x0A] -- "stk0\n" at 0x4010AD
def witI641MsgBytes    : List UInt8 := [0x69, 0x36, 0x34, 0x31, 0x0A] -- "i641\n" at 0x4010B2

/-- Exact stub entry VA map for all 15 contracted helpers in `witImg` (Claude M-3: each of the 12
    `noReturn` traps has its OWN distinct stub VA and diagnostic message!). -/
def witStubEntry (sym : String) : Option (BitVec 64) :=
  match sym with
  | "rt_x64_wr_slow"     => some 0x4000C8#64
  | "rt_alloc_slow"      => some 0x4000D0#64
  | "rt_gc_entry"        => some 0x4000E4#64
  | "rt_div_zero"        => some 0x400100#64
  | "rt_prim_oob"        => some 0x400200#64
  | "rt_prim_oob_val"    => some 0x400210#64
  | "rt_err_pair"        => some 0x400220#64
  | "rt_err_pair_val"    => some 0x400230#64
  | "rt_err_type"        => some 0x400240#64
  | "rt_err_type_val"    => some 0x400250#64
  | "rt_err_not_str_val" => some 0x400260#64
  | "rt_err_not_num_val" => some 0x400270#64
  | "rt_err_str_big_val" => some 0x400280#64
  | "rt_sb_stack_err"    => some 0x400290#64
  | "rt_err_i64_val"     => some 0x4002A0#64
  | _                    => none

/-- Distinct 5-byte diagnostic message bytes per contracted `noReturn` trap stub in `witImg`. -/
def witTrapMsgBytesFor (sym : String) : List UInt8 :=
  match sym with
  | "rt_div_zero"        => witDiv0MsgBytes
  | "rt_prim_oob"        => witOob0MsgBytes
  | "rt_prim_oob_val"    => witOob1MsgBytes
  | "rt_err_pair"        => witPar0MsgBytes
  | "rt_err_pair_val"    => witPar1MsgBytes
  | "rt_err_type"        => witTyp0MsgBytes
  | "rt_err_type_val"    => witTyp1MsgBytes
  | "rt_err_not_str_val" => witStr1MsgBytes
  | "rt_err_not_num_val" => witNum1MsgBytes
  | "rt_err_str_big_val" => witBig1MsgBytes
  | "rt_sb_stack_err"    => witStk0MsgBytes
  | "rt_err_i64_val"     => witI641MsgBytes
  | _                    => witDiv0MsgBytes

/-- Complete Stage-3-valid packed ELF64 image (768B RX across 3 x 256B `ByteTree` leaves) with real
    encoded x86-64 helper stubs in RX (`rt_x64_wr_slow` at `0x4000C8`, `rt_alloc_slow` at `0x4000D0`,
    `rt_gc_entry` at `0x4000E4`, `rt_div_zero` at `0x400100`, `rt_fatal_exit` at `0x400110`,
    `xa_init_program` at `0x400160`, `rt_freeze_noop` at `0x400170`, 7 16-byte alias stubs at
    `0x400178..0x4001E8`, and all 11 remaining distinct `noReturn` trap stubs at `0x400200..0x4002A0`),
    12 distinct 5-byte diagnostic messages in `rwConst` (`0x401070`, `0x401080..0x4010B7`),
    `BTBL2` at `0x401030`, and 40-byte closure descriptor at `0x4010B8`. -/
def witElfBT : ByteTree :=
  let w0 :=
    witPutBytes 0 [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] +
    witPutU16 16 2 + witPutU16 18 62 + witPutU32 20 1 +
    witPutU64 24 0x4000C0 + witPutU64 32 64 + witPutU64 40 0 + witPutU32 48 0 +
    witPutU16 52 64 + witPutU16 54 56 + witPutU16 56 2 +
    witPutU32 64 1 + witPutU32 68 5 + witPutU64 72 0 + witPutU64 80 0x400000 +
    witPutU64 88 0x400000 + witPutU64 96 768 + witPutU64 104 768 + witPutU64 112 4096 +
    witPutU32 120 1 + witPutU32 124 6 + witPutU64 128 4096 + witPutU64 136 0x401000 +
    witPutU64 144 0x401000 + witPutU64 152 256 + witPutU64 160 256 + witPutU64 168 4096 +
    witPutBytes 192 [0xC3] +
    witPutBytes 200 witWrSlowBytes +
    witPutBytes 208 witAllocSlowBytes +
    witPutBytes 228 witGcEntryBytes
  let w1 :=
    witPutBytes 0x00 witDivZeroBytes +
    witPutBytes 0x10 witFatalExitBytes +
    witPutBytes 0x60 [0xC3] +
    witPutBytes 0x70 [0xC3] +
    witPutBytes 0x78 witFramedStub16 +
    witPutBytes 0x88 witFramedStub16 +
    witPutBytes 0x98 witFramedStub16 +
    witPutBytes 0xA8 witFramedStub16 +
    witPutBytes 0xB8 witFramedStub16 +
    witPutBytes 0xC8 witFramedStub16 +
    witPutBytes 0xD8 witFramedStub16
  let w2 :=
    witPutBytes 0x00 (mkWitTrapBytes 0x400200#64 0x401080#64) +
    witPutBytes 0x10 (mkWitTrapBytes 0x400210#64 0x401085#64) +
    witPutBytes 0x20 (mkWitTrapBytes 0x400220#64 0x40108A#64) +
    witPutBytes 0x30 (mkWitTrapBytes 0x400230#64 0x40108F#64) +
    witPutBytes 0x40 (mkWitTrapBytes 0x400240#64 0x401094#64) +
    witPutBytes 0x50 (mkWitTrapBytes 0x400250#64 0x401099#64) +
    witPutBytes 0x60 (mkWitTrapBytes 0x400260#64 0x40109E#64) +
    witPutBytes 0x70 (mkWitTrapBytes 0x400270#64 0x4010A3#64) +
    witPutBytes 0x80 (mkWitTrapBytes 0x400280#64 0x4010A8#64) +
    witPutBytes 0x90 (mkWitTrapBytes 0x400290#64 0x4010AD#64) +
    witPutBytes 0xA0 (mkWitTrapBytes 0x4002A0#64 0x4010B2#64)
  let rx := ByteTree.node 768 (ByteTree.node 512 (.leaf 256 w0) (.leaf 256 w1)) (.leaf 256 w2)
  let rw := .leaf 256 (
    witPutU64 0x00 0x401060 + witPutU64 0x08 0x4010B8 + witPutU64 0x10 0 +
    witPutU64 0x18 0 + witPutU64 0x20 1112817987 + witPutU64 0x28 0 +
    witPutU64 0x30 0x401060 + witPutU64 0x38 0x4000C0 +
    witPutBytes 0x60 cliMainTok +
    witPutBytes 0x70 witDiv0MsgBytes +
    witPutBytes 0x80 witOob0MsgBytes +
    witPutBytes 0x85 witOob1MsgBytes +
    witPutBytes 0x8A witPar0MsgBytes +
    witPutBytes 0x8F witPar1MsgBytes +
    witPutBytes 0x94 witTyp0MsgBytes +
    witPutBytes 0x99 witTyp1MsgBytes +
    witPutBytes 0x9E witStr1MsgBytes +
    witPutBytes 0xA3 witNum1MsgBytes +
    witPutBytes 0xA8 witBig1MsgBytes +
    witPutBytes 0xAD witStk0MsgBytes +
    witPutBytes 0xB2 witI641MsgBytes +
    witPutU64 0xB8 10272 + witPutU64 0xC0 0x4000C0 + witPutU64 0xC8 0 +
    witPutU64 0xD0 0 + witPutU64 0xD8 7)
  ByteTree.node 4352 (ByteTree.node 4096 rx witMid3328) rw

def witImg : Elf64Image :=
  { elfBT      := witElfBT
  , entryVA    := 0x4000C0#64
  , phnum      := 2
  , codeOff    := 192
  , textEnd    := 768
  , dataOff    := 4096
  , dataFilesz := 256
  , dataMemsz  := 256
  , hasJitNote := false }

def witDataSpec : X64StaticDataSpec :=
  { rwConst      := [⟨0x401000, 0x4010E0⟩]
  , rwInitCpu    := [⟨0x4010E0, 0x4010E8⟩]
  , rwInitConst  := []
  , rwRuntimeMut := [⟨0x4010E8, 0x401100⟩]
  , freezeAlias  := .noop }

def witInfo : GroundedLauncherInfo :=
  { exportsTableVA  := 0x401000#64
  , exports         := [{ nameBytes := cliMainTok, arity := 0, cloPtr := 0x4010B8#64, codePtr := 0x4000C0#64, retShape := 1 }]
  , btbl2VA         := 0x401030#64
  , btbl2           := [{ namePtr := 0x401060#64, fnStart := 0x4000C0#64 }]
  , initProgramVA   := 0x400160#64
  , initCallTarget  := none
  , formatterAlias  := .generic
  , applyListAlias  := .full
  , marshallingReal := true }

def witRouteTable : LauncherRouteTable :=
  { routeA := some "xa-cli-main", routeB := [], routeC := none }

/-- Distinct diagnostic `stderr` trap event emitted by contracted `noReturn` runtime trap helper `sym`. -/
def witTrapDiagEvtFor (sym : String) : RawWriteEvent :=
  { fd := 2, origin := .trapDiag, bytes := witTrapMsgBytesFor sym }

/-- Diagnostic `stderr` trap event emitted by `rt_div_zero` (`"div0\n"`). -/
def witTrapDiagEvt : RawWriteEvent :=
  witTrapDiagEvtFor "rt_div_zero"

/-- Safe bump-allocation precondition for `rt_alloc_slow` on state `st` and requested byte count `sz`:
    `hp + sz ≤ hl` without 64-bit wraparound, and every byte in `[hp, hp + sz)` is disjoint from
    `witDataSpec.rwConst`, `0x4010E0..0x4010E8` (`rt_has_bmi2`), `[rsp, rsp + 16)`, and every
    hardware saved-frame header `[bp, bp + 16)` reachable via `IsSavedChainWord st bp d`.
    Depends ONLY on `st.mem` and `st.regs` for `r ∈ {r12, r13, rsp, rbp}` (never `r11` or `flags`). -/
private def witAllocSafe (st : X64State) (sz : BitVec 64) : Prop :=
  (st.regs Reg64.r12).isDefined = true ∧
  sz.toNat ≤ 65536 ∧
  (st.regs Reg64.r12).val.toNat + sz.toNat ≤ (st.regs Reg64.r13).val.toNat ∧
  (st.regs Reg64.r12).val.toNat + sz.toNat < 18446744073709551616 ∧
  ∀ off : Nat, off < sz.toNat →
    let addr := (st.regs Reg64.r12).val + BitVec.ofNat 64 off
    (∀ iv ∈ witDataSpec.rwConst, iv.containsAddr addr.toNat = false) ∧
    ¬ ((0x4010E0#64 : BitVec 64).toNat ≤ addr.toNat ∧ addr.toNat < (0x4010E0#64 : BitVec 64).toNat + 8) ∧
    (∀ bp d, IsSavedChainWord st bp d → ¬ (bp.toNat ≤ addr.toNat ∧ addr.toNat < bp.toNat + 16)) ∧
    ¬ ((st.regs Reg64.rsp).val.toNat ≤ addr.toNat ∧ addr.toNat < (st.regs Reg64.rsp).val.toNat + 16)

private theorem isSavedChainWord_congr {s1 s2 : X64State}
    (hMem : s1.mem = s2.mem) (hRbp : s1.regs Reg64.rbp = s2.regs Reg64.rbp)
    (bp : BitVec 64) (d : Nat) :
    IsSavedChainWord s1 bp d ↔ IsSavedChainWord s2 bp d := by
  induction d generalizing bp with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · rintro (hEq | ⟨bpP, hP, hRd⟩)
      · exact Or.inl (by rw [← hRbp]; exact hEq)
      · exact Or.inr ⟨bpP, (ih bpP).mp hP, by rw [← hMem]; exact hRd⟩
    · rintro (hEq | ⟨bpP, hP, hRd⟩)
      · exact Or.inl (by rw [hRbp]; exact hEq)
      · exact Or.inr ⟨bpP, (ih bpP).mpr hP, by rw [hMem]; exact hRd⟩

private theorem witAllocSafe_congr {s1 s2 : X64State} (sz : BitVec 64)
    (hEq : StateEqOn (fun r => r != Reg64.r11) FlagMask.empty s1 s2) :
    witAllocSafe s1 sz ↔ witAllocSafe s2 sz := by
  have hMem : s1.mem = s2.mem := hEq.2.1
  have hR12 : s1.regs Reg64.r12 = s2.regs Reg64.r12 := hEq.2.2.1 Reg64.r12 (by decide)
  have hR13 : s1.regs Reg64.r13 = s2.regs Reg64.r13 := hEq.2.2.1 Reg64.r13 (by decide)
  have hRsp : s1.regs Reg64.rsp = s2.regs Reg64.rsp := hEq.2.2.1 Reg64.rsp (by decide)
  have hRbp : s1.regs Reg64.rbp = s2.regs Reg64.rbp := hEq.2.2.1 Reg64.rbp (by decide)
  unfold witAllocSafe
  rw [hR12, hR13, hRsp]
  constructor
  · intro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, h1, h2, h3, fun off hoff => ?_⟩
    obtain ⟨ha, hb, hc, hd⟩ := h4 off hoff
    exact ⟨ha, hb, fun bp d hCh => hc bp d ((isSavedChainWord_congr hMem hRbp bp d).mpr hCh), hd⟩
  · intro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, h1, h2, h3, fun off hoff => ?_⟩
    obtain ⟨ha, hb, hc, hd⟩ := h4 off hoff
    exact ⟨ha, hb, fun bp d hCh => hc bp d ((isSavedChainWord_congr hMem hRbp bp d).mp hCh), hd⟩

/-- Concrete state transition for `witOracle.helperOutcome` covering ALL contracted returning
    helpers (`rt_x64_wr_slow`, `rt_alloc_slow` advancing `hp` in `r12` and returning `rax = old_hp`,
    `rt_gc_entry`) AND ALL contracted `noReturn` trap helpers (`rt_div_zero`, `rt_err_*`, etc.)
    executing to `exit_group(1)` with `WriteOrigin.trapDiag` `stderr` provenance. -/
private noncomputable def witHelperOutcome (sym : String) (args : List Val64) (st : X64State) : HelperOutcome :=
  if sym == "rt_x64_wr_slow" then
    .returning (st.setReg Reg64.r10 (Val64.defined 0#64)) []
  else if sym == "rt_alloc_slow" then
    match args with
    | [v] =>
      if v.isDefined then
        let sz := v.val
        @ite _ (witAllocSafe st sz) (Classical.propDecidable _)
          (let hp := (st.regs Reg64.r12).val
           .returning ((st.setReg Reg64.rax (Val64.defined hp)).setReg Reg64.r12 (Val64.defined (hp + sz))) [])
          .diverging
      else .diverging
    | _ => .diverging
  else if sym == "rt_gc_entry" then
    .returning (st.setReg Reg64.rax (Val64.defined 0#64)) []
  else
    match lookupHelperAbi sym with
    | some abi => if abi.noReturn then .terminalTrap 1 [witTrapDiagEvtFor sym] else .diverging
    | none     => .diverging

/-- Non-trivial helper witness exercising ALL contracted returning helpers (`rt_x64_wr_slow`,
    `rt_alloc_slow`, `rt_gc_entry`) AND all 12 distinct grounded `noReturn` trap stubs (`rt_div_zero`,
    `rt_prim_oob*`, `rt_err_*`, `rt_sb_stack_err`) via `HelperOutcome` + `applyState` + `stepHelper`. -/
noncomputable def witOracle : X64RuntimeOracle :=
  { stepHelper := fun sym _args h0 =>
      if sym == "rt_x64_wr_slow" then some ([Val64.defined 0#64], h0, [])
      else if sym == "rt_alloc_slow" then
        let hp := match h0 0#64 with
          | some (.vecObj n) => BitVec.ofNat 64 n
          | _                => 0x20000000#64
        some ([Val64.defined hp], h0, [])
      else if sym == "rt_gc_entry" then some ([Val64.defined 0#64], h0, [])
      else
        match lookupHelperAbi sym with
        | some abi => if abi.noReturn then some ([], h0, [witTrapDiagEvtFor sym]) else none
        | none     => none
  , applyState := fun sym args st =>
      match witHelperOutcome sym args st with
      | .returning stAfter io => some (stAfter, io)
      | .terminalTrap _ _     => none
      | .diverging            => none
  , helperOutcome := witHelperOutcome }

def witPremises : RuntimeCompletionPremises :=
  { marshallingCompletes        := True
  , ioWritesTerminateAndSucceed := True
  , postludeAndTrapComplete     := True }

private def witStackSpec : StartupStackSpec witDataSpec 0x4010E0#64 :=
  { stackLo    := 0x7FFE0000
  , stackHi    := 0x7FFF1000
  , entryRsp   := 0x7FFF0008
  , guardSpace := by decide
  , nonEmpty   := by decide
  , canonical  := by decide
  , aboveRwC   := fun iv hiv => by
      simp only [witDataSpec, List.mem_singleton] at hiv; subst hiv; decide
  , aboveBmi2  := by decide
  , rspInRange := by decide
  , rspAlign16 := by decide }

private def witTcInit (off : BitVec 32) : Option UInt8 :=
  let o := off.toNat
  if o < 8 then
    some (UInt8.ofNat ((0x10000000 >>> (8 * o)) % 256))
  else if 70016 ≤ o && o < 70024 then
    some (UInt8.ofNat ((0x20000000 >>> (8 * (o - 70016))) % 256))
  else if 70024 ≤ o && o < 70032 then
    some (UInt8.ofNat ((0x28000000 >>> (8 * (o - 70024))) % 256))
  else some 0

private def witStateForBmi2 (hasBmi2 : Bool) : X64State :=
  { rip   := 0x4000C0#64
  , regs  := fun r =>
      if r == Reg64.rsp then Val64.defined 0x7FFF0008#64
      else if r == Reg64.rbp then Val64.defined 0x7FFF0010#64
      else if r == Reg64.r12 then Val64.defined 0x20000000#64
      else if r == Reg64.r13 then Val64.defined 0x28000000#64
      else Val64.defined 0#64
  , flags := X64Flags.allUndef
  , mem   :=
    { bytes := fun a =>
        if a == 0x4010E0#64 then some (if hasBmi2 then 1 else 0, .rw)
        else if 0x4010E0 < a.toNat && a.toNat < 0x4010E8 then some (0, .rw)
        else if 0x7FFE0000 ≤ a.toNat && a.toNat < 0x7FFF1000 then some (0, .rw)
        else witImg.readImageByte a
    , tc := witTcInit } }

def witStateFor (hw : CpuFeatures) : X64State :=
  witStateForBmi2 hw.hasBmi2

/-- Concrete call-entry machine state for `rt_alloc_slow` (`0x4000D0`) invoked from `witStateFor hw`
    with argument `rdi = sz`, return address `0x4000C0` pushed at `[rsp = 0x7FFF0000]`. -/
def witAllocEntryState (hw : CpuFeatures) (sz : BitVec 64) : X64State :=
  let base := witStateFor hw
  let m1 :=
    match base.mem.writeBytes true 0x7FFF0000#64 (encodeU64LE 0x4000C0#64) with
    | .ok m => m
    | .error _ => base.mem
  { base with
    rip  := 0x4000D0#64
    regs := fun r =>
      if r == Reg64.rsp then Val64.defined 0x7FFF0000#64
      else if r == Reg64.rdi then Val64.defined sz
      else base.regs r
    mem  := m1 }

/-- Concrete call-entry machine state for `rt_x64_wr_slow` (`0x4000C8`) invoked from `witStateFor hw`. -/
def witWrSlowEntryState (hw : CpuFeatures) : X64State :=
  let base := witStateFor hw
  let m1 :=
    match base.mem.writeBytes true 0x7FFF0000#64 (encodeU64LE 0x4000C0#64) with
    | .ok m => m
    | .error _ => base.mem
  { base with
    rip  := 0x4000C8#64
    regs := fun r =>
      if r == Reg64.rsp then Val64.defined 0x7FFF0000#64
      else if r == Reg64.r10 then Val64.defined 1#64
      else base.regs r
    mem  := m1 }

/-- Concrete call-entry machine state for `rt_gc_entry` (`0x4000E4`) invoked from `witStateFor hw`. -/
def witGcEntryState (hw : CpuFeatures) : X64State :=
  let base := witStateFor hw
  let m1 :=
    match base.mem.writeBytes true 0x7FFF0000#64 (encodeU64LE 0x4000C0#64) with
    | .ok m => m
    | .error _ => base.mem
  { base with
    rip  := 0x4000E4#64
    regs := fun r =>
      if r == Reg64.rsp then Val64.defined 0x7FFF0000#64
      else if r == Reg64.rdi then Val64.defined 0#64
      else base.regs r
    mem  := m1 }

/-- Concrete entry machine state for `rt_div_zero` (`0x400100`) from `witStateFor hw`. -/
def witDivZeroEntryState (hw : CpuFeatures) : X64State :=
  { witStateFor hw with rip := 0x400100#64 }

private theorem witStateForBmi2_u8_true :
    (witStateForBmi2 true).mem.readU8 false 0x4010E0#64 = .ok 1#8 := rfl

private theorem witStateForBmi2_u8_false :
    (witStateForBmi2 false).mem.readU8 false 0x4010E0#64 = .ok 0#8 := rfl

private theorem witStateForBmi2_u64_true :
    (witStateForBmi2 true).mem.readU64 false 0x4010E0#64 = .ok 1#64 := rfl

private theorem witStateForBmi2_u64_false :
    (witStateForBmi2 false).mem.readU64 false 0x4010E0#64 = .ok 0#64 := rfl

private theorem witStateForBmi2_tc0 (b : Bool) :
    (witStateForBmi2 b).mem.readTc64 0#32 = .ok 0x10000000#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_tc200 (b : Bool) :
    (witStateForBmi2 b).mem.readTc64 200#32 = .ok 0#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_tc296 (b : Bool) :
    (witStateForBmi2 b).mem.readTc64 296#32 = .ok 0#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_tc304 (b : Bool) :
    (witStateForBmi2 b).mem.readTc64 304#32 = .ok 0#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_tc70016 (b : Bool) :
    (witStateForBmi2 b).mem.readTc64 70016#32 = .ok 0x20000000#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_tc70024 (b : Bool) :
    (witStateForBmi2 b).mem.readTc64 70024#32 = .ok 0x28000000#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_ret (b : Bool) :
    (witStateForBmi2 b).mem.readU64 true 0x7FFF0008#64 = .ok launcherRetVA := by
  cases b <;> rfl

private theorem witStateForBmi2_readU64_rbp (b : Bool) :
    (witStateForBmi2 b).mem.readU64 true 0x7FFF0010#64 = .ok 0#64 := by
  cases b <;> rfl

private theorem witStateForBmi2_readU64_zero (b : Bool) :
    (witStateForBmi2 b).mem.readU64 true 0#64 = .error .pageFault := by
  cases b <;> rfl

private theorem witStateForBmi2_savedChain (b : Bool) (bp : BitVec 64) (d : Nat)
    (h : IsSavedChainWord (witStateForBmi2 b) bp d) :
    bp = 0x7FFF0010#64 ∨ bp = 0#64 := by
  induction d generalizing bp with
  | zero => cases h
  | succ k ih =>
    rcases h with hEq | ⟨bpP, hP, hRd⟩
    · exact Or.inl hEq
    · rcases ih bpP hP with rfl | rfl
      · rw [witStateForBmi2_readU64_rbp b] at hRd; cases hRd; exact Or.inr rfl
      · rw [witStateForBmi2_readU64_zero b] at hRd; cases hRd

private theorem witStateFor_u8 (hw : CpuFeatures) :
    (witStateFor hw).mem.readU8 false 0x4010E0#64 = .ok (if hw.hasBmi2 then 1#8 else 0#8) := by
  unfold witStateFor; cases hw.hasBmi2
  · exact witStateForBmi2_u8_false
  · exact witStateForBmi2_u8_true

private theorem witStateFor_u64 (hw : CpuFeatures) :
    (witStateFor hw).mem.readU64 false 0x4010E0#64 = .ok (if hw.hasBmi2 then 1#64 else 0#64) := by
  unfold witStateFor; cases hw.hasBmi2
  · exact witStateForBmi2_u64_false
  · exact witStateForBmi2_u64_true

private theorem witStateFor_rx (hw : CpuFeatures) (a : BitVec 64)
    (_ : elfBaseVA ≤ a.toNat) (h2 : a.toNat < witImg.rxMappedEndVA) :
    (witStateFor hw).mem.bytes a = witImg.readImageByte a := by
  have hRxEnd : witImg.rxMappedEndVA = 0x401000 := rfl
  rw [hRxEnd] at h2
  have h1 : (a == 0x4010E0#64) = false := by
    apply beq_false_of_ne; intro hEq; subst hEq; simp at h2
  have h2' : (decide (0x4010E0 < a.toNat) && decide (a.toNat < 0x4010E8)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h3' : (decide (0x7FFE0000 ≤ a.toNat) && decide (a.toNat < 0x7FFF1000)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  change (if (a == 0x4010E0#64) = true then some (if hw.hasBmi2 then 1 else 0, .rw)
          else if (decide (0x4010E0 < a.toNat) && decide (a.toNat < 0x4010E8)) = true then some (0, .rw)
          else if (decide (0x7FFE0000 ≤ a.toNat) && decide (a.toNat < 0x7FFF1000)) = true then some (0, .rw)
          else witImg.readImageByte a) = witImg.readImageByte a
  rw [h1, h2', h3']; rfl

private theorem witStateFor_rwConst (hw : CpuFeatures) (iv : VaInterval) (hiv : iv ∈ witDataSpec.rwConst)
    (a : BitVec 64) (ha : iv.containsAddr a.toNat = true) :
    (witStateFor hw).mem.bytes a = witImg.readImageByte a := by
  have hivEq : iv = ⟨0x401000, 0x4010E0⟩ := by
    simp only [witDataSpec, List.mem_singleton] at hiv; exact hiv
  subst hivEq
  simp only [VaInterval.containsAddr, Bool.and_eq_true, decide_eq_true_eq] at ha
  have h1 : (a == 0x4010E0#64) = false := by
    apply beq_false_of_ne; intro hEq; subst hEq; simp at ha
  have h2' : (decide (0x4010E0 < a.toNat) && decide (a.toNat < 0x4010E8)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have h3' : (decide (0x7FFE0000 ≤ a.toNat) && decide (a.toNat < 0x7FFF1000)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  change (if (a == 0x4010E0#64) = true then some (if hw.hasBmi2 then 1 else 0, .rw)
          else if (decide (0x4010E0 < a.toNat) && decide (a.toNat < 0x4010E8)) = true then some (0, .rw)
          else if (decide (0x7FFE0000 ≤ a.toNat) && decide (a.toNat < 0x7FFF1000)) = true then some (0, .rw)
          else witImg.readImageByte a) = witImg.readImageByte a
  rw [h1, h2', h3']; rfl

private theorem witStateFor_guard (hw : CpuFeatures) (a : BitVec 64)
    (h1 : witStackSpec.stackLo - 65544 ≤ a.toNat) (h2 : a.toNat < witStackSpec.stackLo) :
    (witStateFor hw).mem.bytes a = none := by
  dsimp only [witStackSpec] at h1 h2
  have hb1 : (a == 0x4010E0#64) = false := by
    apply beq_false_of_ne; intro hEq; subst hEq; simp at h1
  have hb2 : (decide (0x4010E0 < a.toNat) && decide (a.toNat < 0x4010E8)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hb3 : (decide (0x7FFE0000 ≤ a.toNat) && decide (a.toNat < 0x7FFF1000)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  change (if (a == 0x4010E0#64) = true then some (if hw.hasBmi2 then 1 else 0, .rw)
          else if (decide (0x4010E0 < a.toNat) && decide (a.toNat < 0x4010E8)) = true then some (0, .rw)
          else if (decide (0x7FFE0000 ≤ a.toNat) && decide (a.toNat < 0x7FFF1000)) = true then some (0, .rw)
          else witImg.readImageByte a) = none
  rw [hb1, hb2, hb3]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Elf64Image.readImageByte
  have hNotRx : (decide (elfBaseVA ≤ a.toNat) && decide (a.toNat < witImg.rxMappedEndVA)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right
    have : witImg.rxMappedEndVA = 0x401000 := rfl; omega
  have hNotRw : (decide (witImg.rwStartVA ≤ a.toNat) && decide (a.toNat < witImg.rwMappedEndVA)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right
    have : witImg.rwMappedEndVA = 0x402000 := rfl; omega
  simp only [hNotRx, hNotRw, Bool.false_eq_true, ↓reduceIte]

private theorem val64_defined_isDefined (v : BitVec 64) : (Val64.defined v).isDefined = true :=
  beq_self_eq_true (BitVec.allOnes 64)

private theorem witStateFor_regsDef (hw : CpuFeatures) :
    ∀ r : Reg64, ((witStateFor hw).regs r).isDefined = true := by
  intro r; dsimp only [witStateFor, witStateForBmi2]
  split
  · exact val64_defined_isDefined _
  · split
    · exact val64_defined_isDefined _
    · split
      · exact val64_defined_isDefined _
      · split
        · exact val64_defined_isDefined _
        · exact val64_defined_isDefined _

theorem witStateFor_startupInit (hw : CpuFeatures) :
    StartupInitialized witImg witDataSpec 0x4010E0#64 hw (witStateFor hw) := by
  refine
    { stackLayoutOk   := ⟨witStackSpec, Val64.defined 0x7FFF0010#64, rfl, rfl, val64_defined_isDefined _,
                          witStateForBmi2_ret hw.hasBmi2, witStateFor_guard hw, ?_, ?_⟩
    , mirInitMatches  := rfl
    , bmi2ByteSet     := witStateFor_u8 hw
    , bmi2WordSet     := witStateFor_u64 hw
    , jitZero296      := witStateForBmi2_tc296 hw.hasBmi2
    , jitZero304      := witStateForBmi2_tc304 hw.hasBmi2
    , extraArgcZero   := witStateForBmi2_tc200 hw.hasBmi2
    , heapRegsMatchTc := ⟨witStateForBmi2_tc70016 hw.hasBmi2, witStateForBmi2_tc70024 hw.hasBmi2,
                          show (0x20000000#64 : BitVec 64).toNat ≤ (0x28000000#64 : BitVec 64).toNat by decide⟩
    , rxIntact        := witStateFor_rx hw
    , rwConstIntact   := witStateFor_rwConst hw
    , calleeDef       := fun r _ => witStateFor_regsDef hw r
    , regsDef         := witStateFor_regsDef hw
    , retSentinel     := witStateForBmi2_ret hw.hasBmi2 }
  · intro a h1 h2
    have hR12 : ((witStateFor hw).regs Reg64.r12).val.toNat = 0x20000000 := rfl
    have hR13 : ((witStateFor hw).regs Reg64.r13).val.toNat = 0x28000000 := rfl
    rw [hR12] at h1; rw [hR13] at h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : witImg.rxMappedEndVA = 0x401000 := rfl; omega
    · intro iv hiv
      simp only [witDataSpec, List.mem_singleton] at hiv; subst hiv
      simp only [VaInterval.containsAddr, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    · have : (0x4010E0#64 : BitVec 64).toNat = 0x4010E0 := rfl; omega
    · left; show a < 0x7FFE0000 - 65544; omega
    · intro bp d hCh
      rcases witStateForBmi2_savedChain hw.hasBmi2 bp d hCh with rfl | rfl
      · have : (0x7FFF0010#64 : BitVec 64).toNat = 0x7FFF0010 := rfl; omega
      · have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  · intro tcVA hTc off hoff
    have hTc0 := witStateForBmi2_tc0 hw.hasBmi2
    change (witStateForBmi2 hw.hasBmi2).mem.readTc64 0#32 = .ok tcVA at hTc
    rw [hTc0] at hTc; cases hTc
    have hOffLt : off < 70032 := by omega
    have hA : (0x10000000#64 + BitVec.ofNat 64 off).toNat = 0x10000000 + off := by
      have h1 : (0x10000000#64 : BitVec 64).toNat = 0x10000000 := rfl
      rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hA]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : witImg.rxMappedEndVA = 0x401000 := rfl; omega
    · intro iv hiv
      simp only [witDataSpec, List.mem_singleton] at hiv; subst hiv
      simp only [VaInterval.containsAddr, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    · have : (0x4010E0#64 : BitVec 64).toNat = 0x4010E0 := rfl; omega
    · have : ((witStateFor hw).regs Reg64.r12).val.toNat = 0x20000000 := rfl; omega
    · show 0x10000000 + off < 0x7FFE0000 - 65544; omega

private theorem witAllocSafe_of_startupInit (hw : CpuFeatures) (st : X64State)
    (hInit : StartupInitialized witImg witDataSpec 0x4010E0#64 hw st)
    (sz : BitVec 64) (hSzLe : sz.toNat ≤ 65536)
    (hFits : (st.regs Reg64.r12).val.toNat + sz.toNat ≤ (st.regs Reg64.r13).val.toNat) :
    witAllocSafe st sz := by
  obtain ⟨spec, _, hRsp, _, _, _, _, hHeapDisj, _⟩ := hInit.stackLayoutOk
  have hR13Lt : (st.regs Reg64.r13).val.toNat < 18446744073709551616 := (st.regs Reg64.r13).val.isLt
  refine ⟨hInit.regsDef Reg64.r12, hSzLe, hFits, by omega, fun off hoff => ?_⟩
  have hAddrNat : ((st.regs Reg64.r12).val + BitVec.ofNat 64 off).toNat =
      (st.regs Reg64.r12).val.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hInHeap1 : (st.regs Reg64.r12).val.toNat ≤ ((st.regs Reg64.r12).val + BitVec.ofNat 64 off).toNat := by omega
  have hInHeap2 : ((st.regs Reg64.r12).val + BitVec.ofNat 64 off).toNat < (st.regs Reg64.r13).val.toNat := by omega
  obtain ⟨_, hRwC, hBmi, hStk, hCh⟩ := hHeapDisj _ hInHeap1 hInHeap2
  refine ⟨hRwC, hBmi, hCh, ?_⟩
  have hRspVal : (st.regs Reg64.rsp).val.toNat = spec.entryRsp := by
    rw [hRsp, BitVec.toNat_ofNat]
    have hCan := spec.canonical
    have hInR := spec.rspInRange
    exact Nat.mod_eq_of_lt (by omega)
  have hInR := spec.rspInRange
  have hG := spec.guardSpace
  rcases hStk with hLt | hGe <;> omega

/-! #### Concrete `execX64ElfN` & `TerminalSyscallTrace` Helper Machine-Execution Lemmas (GPT-A #1) -/

private theorem execX64ElfN_succ (img : Elf64Image) (hw : CpuFeatures) (n : Nat) (st st1 st2 : X64State)
    (h1 : stepX64ElfRaw img hw st = some st1)
    (h2 : execX64ElfN img hw n st1 = some st2) :
    execX64ElfN img hw (n + 1) st = some st2 := by
  unfold execX64ElfN; rw [h1]; exact h2

private theorem stepX64ElfRaw_at (img : Elf64Image) (hw : CpuFeatures) (st : X64State)
    (off nextPos : Nat) (ins : X64Inst) (st' : X64State)
    (hLo  : elfBaseVA + img.codeOff ≤ st.rip.toNat)
    (hHi  : st.rip.toNat < elfBaseVA + img.textEnd)
    (hOff : st.rip.toNat - elfBaseVA = off)
    (hDec : decodeInst img.elfBT off img.textEnd = some (ins, nextPos))
    (hPos : off < nextPos ∧ nextPos ≤ img.textEnd)
    (hSt  : stepX64 hw st ins (nextPos - off) = .ok st') :
    stepX64ElfRaw img hw st = some st' := by
  unfold stepX64ElfRaw
  have h1 : (decide (st.rip.toNat < elfBaseVA + img.codeOff) || decide (st.rip.toNat ≥ elfBaseVA + img.textEnd)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have h2 : (decide (nextPos ≤ off) || decide (nextPos > img.textEnd)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hOff, hDec, h2, hSt]

private theorem witImg_codeOff : witImg.codeOff = 192 := rfl
private theorem witImg_textEnd : witImg.textEnd = 768 := rfl

private theorem witStateFor_rsp (hw : CpuFeatures) :
    (witStateFor hw).regs Reg64.rsp = Val64.defined 0x7FFF0008#64 := rfl

private theorem stepX64ElfRaw_wit (hw : CpuFeatures) (st : X64State)
    (ripVA : BitVec 64) (off nextPos : Nat) (ins : X64Inst) (st' : X64State)
    (hRip : st.rip = ripVA)
    (hLo  : elfBaseVA + 192 ≤ ripVA.toNat)
    (hHi  : ripVA.toNat < elfBaseVA + 768)
    (hOff : ripVA.toNat - elfBaseVA = off)
    (hDec : decodeInst witImg.elfBT off witImg.textEnd = some (ins, nextPos))
    (hPos : off < nextPos ∧ nextPos ≤ 768)
    (hSt  : stepX64 hw st ins (nextPos - off) = .ok st') :
    stepX64ElfRaw witImg hw st = some st' :=
  stepX64ElfRaw_at witImg hw st off nextPos ins st'
    (by rw [witImg_codeOff, hRip]; exact hLo) (by rw [witImg_textEnd, hRip]; exact hHi)
    (by rw [hRip]; exact hOff) hDec (by rw [witImg_textEnd]; exact hPos) hSt

private theorem wit_decode_wr0 : decodeInst witImg.elfBT 200 witImg.textEnd = some (.aluRR64 .xor_ Reg64.r10 Reg64.r10, 203) := rfl
private theorem wit_decode_wr1 : decodeInst witImg.elfBT 203 witImg.textEnd = some (.ret, 204) := rfl

private theorem wit_decode_al0 : decodeInst witImg.elfBT 208 witImg.textEnd = some (.pushReg Reg64.rbp, 209) := rfl
private theorem wit_decode_al1 : decodeInst witImg.elfBT 209 witImg.textEnd = some (.movRR64 Reg64.rbp Reg64.rsp, 212) := rfl
private theorem wit_decode_al2 : decodeInst witImg.elfBT 212 witImg.textEnd = some (.leaRip Reg64.rcx 0xF9D#32, 219) := rfl
private theorem wit_decode_al3 : decodeInst witImg.elfBT 219 witImg.textEnd = some (.movRR64 Reg64.rax Reg64.r12, 222) := rfl
private theorem wit_decode_al4 : decodeInst witImg.elfBT 222 witImg.textEnd = some (.aluRR64 .add Reg64.r12 Reg64.rdi, 225) := rfl
private theorem wit_decode_al5 : decodeInst witImg.elfBT 225 witImg.textEnd = some (.popReg Reg64.rbp, 226) := rfl
private theorem wit_decode_al6 : decodeInst witImg.elfBT 226 witImg.textEnd = some (.ret, 227) := rfl

private theorem wit_decode_gc0 : decodeInst witImg.elfBT 228 witImg.textEnd = some (.pushReg Reg64.rbp, 229) := rfl
private theorem wit_decode_gc1 : decodeInst witImg.elfBT 229 witImg.textEnd = some (.movRR64 Reg64.rbp Reg64.rsp, 232) := rfl
private theorem wit_decode_gc2 : decodeInst witImg.elfBT 232 witImg.textEnd = some (.leaRip Reg64.rcx 0xF89#32, 239) := rfl
private theorem wit_decode_gc3 : decodeInst witImg.elfBT 239 witImg.textEnd = some (.aluRR64 .xor_ Reg64.rax Reg64.rax, 242) := rfl
private theorem wit_decode_gc4 : decodeInst witImg.elfBT 242 witImg.textEnd = some (.popReg Reg64.rbp, 243) := rfl
private theorem wit_decode_gc5 : decodeInst witImg.elfBT 243 witImg.textEnd = some (.ret, 244) := rfl

private theorem wit_decode_dz0 : decodeInst witImg.elfBT 256 witImg.textEnd = some (.leaRip Reg64.rdi 0xF69#32, 263) := rfl
private theorem wit_decode_dz1 : decodeInst witImg.elfBT 263 witImg.textEnd = some (.jmpRel32 0x04#32, 268) := rfl
private theorem wit_decode_t1_0  : decodeInst witImg.elfBT 512 witImg.textEnd = some (.leaRip Reg64.rdi 0xE79#32, 519) := rfl
private theorem wit_decode_t1_1  : decodeInst witImg.elfBT 519 witImg.textEnd = some (.jmpRel32 0xFFFFFF04#32, 524) := rfl
private theorem wit_decode_t2_0  : decodeInst witImg.elfBT 528 witImg.textEnd = some (.leaRip Reg64.rdi 0xE6E#32, 535) := rfl
private theorem wit_decode_t2_1  : decodeInst witImg.elfBT 535 witImg.textEnd = some (.jmpRel32 0xFFFFFEF4#32, 540) := rfl
private theorem wit_decode_t3_0  : decodeInst witImg.elfBT 544 witImg.textEnd = some (.leaRip Reg64.rdi 0xE63#32, 551) := rfl
private theorem wit_decode_t3_1  : decodeInst witImg.elfBT 551 witImg.textEnd = some (.jmpRel32 0xFFFFFEE4#32, 556) := rfl
private theorem wit_decode_t4_0  : decodeInst witImg.elfBT 560 witImg.textEnd = some (.leaRip Reg64.rdi 0xE58#32, 567) := rfl
private theorem wit_decode_t4_1  : decodeInst witImg.elfBT 567 witImg.textEnd = some (.jmpRel32 0xFFFFFED4#32, 572) := rfl
private theorem wit_decode_t5_0  : decodeInst witImg.elfBT 576 witImg.textEnd = some (.leaRip Reg64.rdi 0xE4D#32, 583) := rfl
private theorem wit_decode_t5_1  : decodeInst witImg.elfBT 583 witImg.textEnd = some (.jmpRel32 0xFFFFFEC4#32, 588) := rfl
private theorem wit_decode_t6_0  : decodeInst witImg.elfBT 592 witImg.textEnd = some (.leaRip Reg64.rdi 0xE42#32, 599) := rfl
private theorem wit_decode_t6_1  : decodeInst witImg.elfBT 599 witImg.textEnd = some (.jmpRel32 0xFFFFFEB4#32, 604) := rfl
private theorem wit_decode_t7_0  : decodeInst witImg.elfBT 608 witImg.textEnd = some (.leaRip Reg64.rdi 0xE37#32, 615) := rfl
private theorem wit_decode_t7_1  : decodeInst witImg.elfBT 615 witImg.textEnd = some (.jmpRel32 0xFFFFFEA4#32, 620) := rfl
private theorem wit_decode_t8_0  : decodeInst witImg.elfBT 624 witImg.textEnd = some (.leaRip Reg64.rdi 0xE2C#32, 631) := rfl
private theorem wit_decode_t8_1  : decodeInst witImg.elfBT 631 witImg.textEnd = some (.jmpRel32 0xFFFFFE94#32, 636) := rfl
private theorem wit_decode_t9_0  : decodeInst witImg.elfBT 640 witImg.textEnd = some (.leaRip Reg64.rdi 0xE21#32, 647) := rfl
private theorem wit_decode_t9_1  : decodeInst witImg.elfBT 647 witImg.textEnd = some (.jmpRel32 0xFFFFFE84#32, 652) := rfl
private theorem wit_decode_t10_0 : decodeInst witImg.elfBT 656 witImg.textEnd = some (.leaRip Reg64.rdi 0xE16#32, 663) := rfl
private theorem wit_decode_t10_1 : decodeInst witImg.elfBT 663 witImg.textEnd = some (.jmpRel32 0xFFFFFE74#32, 668) := rfl
private theorem wit_decode_t11_0 : decodeInst witImg.elfBT 672 witImg.textEnd = some (.leaRip Reg64.rdi 0xE0B#32, 679) := rfl
private theorem wit_decode_t11_1 : decodeInst witImg.elfBT 679 witImg.textEnd = some (.jmpRel32 0xFFFFFE64#32, 684) := rfl
private theorem wit_decode_fe0 : decodeInst witImg.elfBT 272 witImg.textEnd = some (.movRR64 Reg64.rsi Reg64.rdi, 275) := rfl
private theorem wit_decode_fe1 : decodeInst witImg.elfBT 275 witImg.textEnd = some (.movImm32Z Reg64.rdi 2#32, 280) := rfl
private theorem wit_decode_fe2 : decodeInst witImg.elfBT 280 witImg.textEnd = some (.movImm32Z Reg64.rdx 5#32, 285) := rfl
private theorem wit_decode_fe3 : decodeInst witImg.elfBT 285 witImg.textEnd = some (.movImm32Z Reg64.rax 1#32, 290) := rfl
private theorem wit_decode_fe4 : decodeInst witImg.elfBT 292 witImg.textEnd = some (.movImm32Z Reg64.rax 231#32, 297) := rfl
private theorem wit_decode_fe5 : decodeInst witImg.elfBT 297 witImg.textEnd = some (.movImm32Z Reg64.rdi 1#32, 302) := rfl

private theorem wit_check_sys_write : checkBytesEqBT witImg.elfBT 290 [0x0F, 0x05] = true := rfl
private theorem wit_check_sys_exit  : checkBytesEqBT witImg.elfBT 302 [0x0F, 0x05] = true := rfl

private theorem wit_img_div0_bytes :
    witImg.readImageByte 0x401070#64 = some (0x64, .rw) ∧
    witImg.readImageByte 0x401071#64 = some (0x69, .rw) ∧
    witImg.readImageByte 0x401072#64 = some (0x76, .rw) ∧
    witImg.readImageByte 0x401073#64 = some (0x30, .rw) ∧
    witImg.readImageByte 0x401074#64 = some (0x0A, .rw) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Writing 8 bytes to a canonical RW slot `[addr, addr + 8)` succeeds, reads back `v`,
    preserves `tc`, and leaves every byte outside `[addr, addr + 8)` unchanged. -/
private theorem isCanonicalLA48_of_lt (a : BitVec 64) (ha : a.toNat < 0x800000000000) :
    isCanonicalLA48 a = true := by
  unfold isCanonicalLA48
  simp only [Bool.or_eq_true, beq_iff_eq]
  left
  apply BitVec.eq_of_toNat_eq
  change (a.toNat >>> 47) % 2 ^ 17 = 0
  have hDiv : a.toNat / 2 ^ 47 = 0 := Nat.div_eq_of_lt (by simpa using ha)
  rw [Nat.shiftRight_eq_div_pow, hDiv]

private theorem writeU64_rw_props (mem : X64Mem) (addr v : BitVec 64)
    (hCan : addr.toNat + 8 ≤ 0x800000000000)
    (hWr  : ∀ off : Nat, off < 8 → ∃ b, mem.bytes (addr + BitVec.ofNat 64 off) = some (b, .rw)) :
    ∃ m1, mem.writeBytes true addr (encodeU64LE v) = .ok m1 ∧
          m1.tc = mem.tc ∧
          m1.readU64 true addr = .ok v ∧
          (∀ x : BitVec 64, (x.toNat < addr.toNat ∨ addr.toNat + 8 ≤ x.toNat) → m1.bytes x = mem.bytes x) := by
  have hCanK : ∀ k : Nat, k < 8 → isCanonicalLA48 (addr + BitVec.ofNat 64 k) = true := by
    intro k hk
    apply isCanonicalLA48_of_lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hA0 : addr + 0#64 = addr := by bv_omega
  have hA2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have hA3 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  have hA4 : addr + 3#64 + 1#64 = addr + 4#64 := by bv_omega
  have hA5 : addr + 4#64 + 1#64 = addr + 5#64 := by bv_omega
  have hA6 : addr + 5#64 + 1#64 = addr + 6#64 := by bv_omega
  have hA7 : addr + 6#64 + 1#64 = addr + 7#64 := by bv_omega
  have hCan0 : isCanonicalLA48 addr = true := by simpa [hA0] using hCanK 0 (by omega)
  have hCanBool : isIntervalCanonicalLA48 addr 8 = true := by
    simp only [isIntervalCanonicalLA48, hCan0, hCanK 1 (by omega), hA2, hCanK 2 (by omega),
               hA3, hCanK 3 (by omega), hA4, hCanK 4 (by omega), hA5, hCanK 5 (by omega),
               hA6, hCanK 6 (by omega), hA7, hCanK 7 (by omega), Bool.and_self]
  obtain ⟨b0, hb0⟩ := hWr 0 (by omega)
  obtain ⟨b1, hb1⟩ := hWr 1 (by omega)
  obtain ⟨b2, hb2⟩ := hWr 2 (by omega)
  obtain ⟨b3, hb3⟩ := hWr 3 (by omega)
  obtain ⟨b4, hb4⟩ := hWr 4 (by omega)
  obtain ⟨b5, hb5⟩ := hWr 5 (by omega)
  obtain ⟨b6, hb6⟩ := hWr 6 (by omega)
  obtain ⟨b7, hb7⟩ := hWr 7 (by omega)
  rw [hA0] at hb0
  let lo := v.extractLsb' 0 32
  let hi := v.extractLsb' 32 32
  let u0 := UInt8.ofBitVec (lo.extractLsb' 0 8)
  let u1 := UInt8.ofBitVec (lo.extractLsb' 8 8)
  let u2 := UInt8.ofBitVec (lo.extractLsb' 16 8)
  let u3 := UInt8.ofBitVec (lo.extractLsb' 24 8)
  let u4 := UInt8.ofBitVec (hi.extractLsb' 0 8)
  let u5 := UInt8.ofBitVec (hi.extractLsb' 8 8)
  let u6 := UInt8.ofBitVec (hi.extractLsb' 16 8)
  let u7 := UInt8.ofBitVec (hi.extractLsb' 24 8)
  have hEncEq : encodeU64LE v = [u0, u1, u2, u3, u4, u5, u6, u7] := rfl
  have hDec : decodeU64LE u0 u1 u2 u3 u4 u5 u6 u7 = v := decodeU64LE_encodeU64LE v
  unfold X64Mem.writeBytes
  rw [hEncEq]
  simp only [List.length_cons, List.length_nil, hCanBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hChk : X64Mem.writeBytes.checkWritable mem addr 8 = true := by
    simp only [X64Mem.writeBytes.checkWritable, hb0, hb1, hA2, hb2, hA3, hb3, hA4, hb4, hA5, hb5, hA6, hb6, hA7, hb7]
  simp only [hChk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · -- Readback: `m1.readU64 true addr = .ok v`
    unfold X64Mem.readU64 X64Mem.readBytes
    simp only [hCanBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNe : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
        ((addr + BitVec.ofNat 64 i) == (addr + BitVec.ofNat 64 j)) = false := by
      intro i j hi hj hne
      apply beq_false_of_ne; intro hEq
      have hTi : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hTj : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have := congrArg BitVec.toNat hEq; omega
    have hNe0 : ∀ j : Nat, 1 ≤ j → j < 8 → (addr == (addr + BitVec.ofNat 64 j)) = false := by
      intro j hj1 hj2; simpa [hA0] using hNe 0 j (by omega) hj2 (by omega)
    let f := X64Mem.writeBytes.upd mem.bytes addr [u0, u1, u2, u3, u4, u5, u6, u7]
    have hG0 : f addr = some (u0, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7, hNe0 7 (by omega) (by omega),
                 hNe0 6 (by omega) (by omega), hNe0 5 (by omega) (by omega),
                 hNe0 4 (by omega) (by omega), hNe0 3 (by omega) (by omega),
                 hNe0 2 (by omega) (by omega), hNe0 1 (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG1 : f (addr + 1#64) = some (u1, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7,
                 hNe 1 7 (by omega) (by omega) (by omega), hNe 1 6 (by omega) (by omega) (by omega),
                 hNe 1 5 (by omega) (by omega) (by omega), hNe 1 4 (by omega) (by omega) (by omega),
                 hNe 1 3 (by omega) (by omega) (by omega), hNe 1 2 (by omega) (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG2 : f (addr + 2#64) = some (u2, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7,
                 hNe 2 7 (by omega) (by omega) (by omega), hNe 2 6 (by omega) (by omega) (by omega),
                 hNe 2 5 (by omega) (by omega) (by omega), hNe 2 4 (by omega) (by omega) (by omega),
                 hNe 2 3 (by omega) (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG3 : f (addr + 3#64) = some (u3, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7,
                 hNe 3 7 (by omega) (by omega) (by omega), hNe 3 6 (by omega) (by omega) (by omega),
                 hNe 3 5 (by omega) (by omega) (by omega), hNe 3 4 (by omega) (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG4 : f (addr + 4#64) = some (u4, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7,
                 hNe 4 7 (by omega) (by omega) (by omega), hNe 4 6 (by omega) (by omega) (by omega),
                 hNe 4 5 (by omega) (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG5 : f (addr + 5#64) = some (u5, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7,
                 hNe 5 7 (by omega) (by omega) (by omega), hNe 5 6 (by omega) (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG6 : f (addr + 6#64) = some (u6, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7,
                 hNe 6 7 (by omega) (by omega) (by omega),
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hG7 : f (addr + 7#64) = some (u7, .rw) := by
      dsimp only [f, X64Mem.writeBytes.upd]
      simp only [hA2, hA3, hA4, hA5, hA6, hA7, beq_self_eq_true, ↓reduceIte]
    have hReadGo : X64Mem.readBytes.go { mem with bytes := f } addr 8 = Except.ok [u0, u1, u2, u3, u4, u5, u6, u7] := by
      simp only [X64Mem.readBytes.go, hG0, hG1, hA2, hG2, hA3, hG3, hA4, hG4, hA5, hG5, hA6, hG6, hA7, hG7]
    change (match X64Mem.readBytes.go { mem with bytes := f } addr 8 with
            | Except.error err => Except.error err
            | Except.ok [b0, b1, b2, b3, b4, b5, b6, b7] => Except.ok (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7)
            | Except.ok _ => Except.error .pageFault) = Except.ok v
    rw [hReadGo]; exact congrArg Except.ok hDec
  · -- Disjointness: outside `[addr, addr + 8)`, `m1.bytes x = mem.bytes x`
    intro x hx
    have hNeX : ∀ i : Nat, i < 8 → (x == (addr + BitVec.ofNat 64 i)) = false := by
      intro i hi
      apply beq_false_of_ne; intro hEq
      have hTi : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have := congrArg BitVec.toNat hEq; omega
    have hNeX0 : (x == addr) = false := by simpa [hA0] using hNeX 0 (by omega)
    dsimp only [X64Mem.writeBytes.upd]
    simp only [hA2, hA3, hA4, hA5, hA6, hA7, hNeX0,
               hNeX 1 (by omega), hNeX 2 (by omega), hNeX 3 (by omega),
               hNeX 4 (by omega), hNeX 5 (by omega), hNeX 6 (by omega), hNeX 7 (by omega),
               Bool.false_eq_true, ↓reduceIte]

private theorem bv64_add_one (a : BitVec 64) (k : Nat) :
    (a + BitVec.ofNat 64 k) + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem readU64_eq_of_bytes_eq (m1 m2 : X64Mem) (isStk : Bool) (addr : BitVec 64)
    (h : ∀ k : Nat, k < 8 → m1.bytes (addr + BitVec.ofNat 64 k) = m2.bytes (addr + BitVec.ofNat 64 k)) :
    m1.readU64 isStk addr = m2.readU64 isStk addr := by
  have hGo : ∀ (n : Nat) (k : Nat), k + n = 8 →
      X64Mem.readBytes.go m1 (addr + BitVec.ofNat 64 k) n =
      X64Mem.readBytes.go m2 (addr + BitVec.ofNat 64 k) n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro k hk
      unfold X64Mem.readBytes.go
      rw [h k (by omega), bv64_add_one, ih (k + 1) (by omega)]
  have hA0 : addr + BitVec.ofNat 64 0 = addr := BitVec.add_zero addr
  have hGo0 : X64Mem.readBytes.go m1 addr 8 = X64Mem.readBytes.go m2 addr 8 := by
    simpa [hA0] using hGo 8 0 rfl
  unfold X64Mem.readU64 X64Mem.readBytes
  rw [hGo0]

/-- Concrete 7-step `execX64ElfN` machine execution of grounded `rt_alloc_slow` (`0x4000D0`) on ANY
    `CallFrameReady` state `s_entry`, advancing `r12' = r12 + sz`, returning `rax = old_r12`,
    restoring `rbp`/`rsp`, and returning to caller `retAddr`! -/
private theorem wit_exec_alloc_slow (hw : CpuFeatures) (st : X64State) (sz : BitVec 64)
    (hRspDef : (st.regs Reg64.rsp).isDefined = true)
    (hRbpDef : (st.regs Reg64.rbp).isDefined = true)
    (hR12Def : (st.regs Reg64.r12).isDefined = true)
    (abi : X64HelperAbi) (hAbi : lookupHelperAbi "rt_alloc_slow" = some abi)
    (s_entry : X64State) (hReady : CallFrameReady witImg st st.rip [Val64.defined sz] 0x4000D0#64 abi s_entry) :
    let hp := (st.regs Reg64.r12).val
    let stAfter := (st.setReg Reg64.rax (Val64.defined hp)).setReg Reg64.r12 (Val64.defined (hp + sz))
    HelperMachineExec witImg hw "rt_alloc_slow" 0x4000D0#64 s_entry (.returning stAfter []) := by
  intro hp stAfter
  have hA0 := hAbi; unfold lookupHelperAbi at hA0; cases hA0
  have hRdi : s_entry.regs Reg64.rdi = Val64.defined sz := hReady.argsLoaded 0 Nat.zero_lt_one Nat.zero_lt_one
  have hRbp : s_entry.regs Reg64.rbp = st.regs Reg64.rbp := hReady.otherRegs Reg64.rbp (by decide) (by decide)
  have hR12 : s_entry.regs Reg64.r12 = st.regs Reg64.r12 := hReady.otherRegs Reg64.r12 (by decide) (by decide)
  have hRsp := hReady.rspVal
  have hCan := hReady.rspCanonical
  let slotAddr : BitVec 64 := (st.regs Reg64.rsp).val - 16#64
  have hSlotEq : ((st.regs Reg64.rsp).val - 8#64) - 8#64 = slotAddr := by dsimp only [slotAddr]; bv_omega
  have hSlotNat : slotAddr.toNat = (st.regs Reg64.rsp).val.toNat - 16 := by
    dsimp only [slotAddr]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h16]; exact hCan.1)), h16]
  have hSlotCan : slotAddr.toNat + 8 ≤ 0x800000000000 := by omega
  obtain ⟨m1, hWrM1, hM1Tc, hM1RdSlot, hM1Disj⟩ :=
    writeU64_rw_props s_entry.mem slotAddr (st.regs Reg64.rbp).val hSlotCan hReady.slotWritable
  -- Prove `m1.readU64 true (rsp - 8) = .ok st.rip` since `[rsp - 8, rsp)` is disjoint from `[rsp - 16, rsp - 8)`
  have hRetAddrEq : (st.regs Reg64.rsp).val - 8#64 = slotAddr + 8#64 := by dsimp only [slotAddr]; bv_omega
  have hM1RdRet : m1.readU64 true ((st.regs Reg64.rsp).val - 8#64) = .ok st.rip := by
    rw [readU64_eq_of_bytes_eq m1 s_entry.mem true ((st.regs Reg64.rsp).val - 8#64)]
    · exact hReady.retOnStack
    · intro k hk
      apply hM1Disj; right
      have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
      have hSub : ((st.regs Reg64.rsp).val - 8#64).toNat = (st.regs Reg64.rsp).val.toNat - 8 :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h8]; omega))
      have hAdd : (((st.regs Reg64.rsp).val - 8#64) + BitVec.ofNat 64 k).toNat =
                  (st.regs Reg64.rsp).val.toNat - 8 + k := by
        rw [BitVec.toNat_add, hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  -- Step 1..7 concrete `execX64ElfN` execution
  let s1 : X64State := { (s_entry.setReg Reg64.rsp (Val64.defined slotAddr)) with rip := 0x4000D1#64, mem := m1 }
  let s2 : X64State := { (s1.setReg Reg64.rbp (Val64.defined slotAddr)) with rip := 0x4000D4#64 }
  let s3 : X64State := { (s2.setReg Reg64.rcx (Val64.defined (0x4000DB#64 + BitVec.signExtend 64 0xF9D#32))) with rip := 0x4000DB#64 }
  let s4 : X64State := { (s3.setReg Reg64.rax (st.regs Reg64.r12)) with rip := 0x4000DE#64 }
  let s5 : X64State := { (s4.setReg Reg64.r12 (Val64.defined (hp + sz))) with
                         rip := 0x4000E1#64, flags := X64Flags.addFlags64 hp sz }
  let s6 : X64State := { ((s5.setReg Reg64.rsp (Val64.defined (slotAddr + 8#64))).setReg Reg64.rbp
                          (Val64.defined (st.regs Reg64.rbp).val)) with rip := 0x4000E2#64 }
  let s7 : X64State := { (s6.setReg Reg64.rsp (Val64.defined ((slotAddr + 8#64) + 8#64))) with rip := st.rip }
  have hS1 : stepX64ElfRaw witImg hw s_entry = some s1 := by
    apply stepX64ElfRaw_wit hw s_entry 0x4000D0#64 208 209 (.pushReg Reg64.rbp) s1
      hReady.ripEntry (by decide) (by decide) rfl wit_decode_al0 (by decide)
    unfold stepX64; dsimp only
    rw [hRsp, hRbp, val64_defined_isDefined, hRbpDef]
    dsimp only [Val64.defined]
    rw [hSlotEq, hWrM1, hReady.ripEntry]; rfl
  have hS2 : stepX64ElfRaw witImg hw s1 = some s2 := by
    apply stepX64ElfRaw_wit hw s1 0x4000D1#64 209 212 (.movRR64 Reg64.rbp Reg64.rsp) s2
      rfl (by decide) (by decide) rfl wit_decode_al1 (by decide)
    unfold stepX64; dsimp only
    have hR : s1.regs Reg64.rsp = Val64.defined slotAddr := rfl
    have hP : s1.rip = 0x4000D1#64 := rfl
    rw [hR, hP]; rfl
  have hS3 : stepX64ElfRaw witImg hw s2 = some s3 := by
    apply stepX64ElfRaw_wit hw s2 0x4000D4#64 212 219 (.leaRip Reg64.rcx 0xF9D#32) s3
      rfl (by decide) (by decide) rfl wit_decode_al2 (by decide)
    unfold stepX64; dsimp only
    have hP : s2.rip = 0x4000D4#64 := rfl
    rw [hP]; rfl
  have hS4 : stepX64ElfRaw witImg hw s3 = some s4 := by
    apply stepX64ElfRaw_wit hw s3 0x4000DB#64 219 222 (.movRR64 Reg64.rax Reg64.r12) s4
      rfl (by decide) (by decide) rfl wit_decode_al3 (by decide)
    unfold stepX64; dsimp only
    have hR : s3.regs Reg64.r12 = st.regs Reg64.r12 := hR12
    have hP : s3.rip = 0x4000DB#64 := rfl
    rw [hR, hP]; rfl
  have hS5 : stepX64ElfRaw witImg hw s4 = some s5 := by
    apply stepX64ElfRaw_wit hw s4 0x4000DE#64 222 225 (.aluRR64 .add Reg64.r12 Reg64.rdi) s5
      rfl (by decide) (by decide) rfl wit_decode_al4 (by decide)
    unfold stepX64; dsimp only
    have h12 : s4.regs Reg64.r12 = st.regs Reg64.r12 := hR12
    have hDi : s4.regs Reg64.rdi = Val64.defined sz := hRdi
    have hP  : s4.rip = 0x4000DE#64 := rfl
    rw [h12, hDi, hR12Def, val64_defined_isDefined, hP]; rfl
  have hS6 : stepX64ElfRaw witImg hw s5 = some s6 := by
    apply stepX64ElfRaw_wit hw s5 0x4000E1#64 225 226 (.popReg Reg64.rbp) s6
      rfl (by decide) (by decide) rfl wit_decode_al5 (by decide)
    unfold stepX64; dsimp only
    have hSp : s5.regs Reg64.rsp = Val64.defined slotAddr := rfl
    have hM  : s5.mem = m1 := rfl
    have hP  : s5.rip = 0x4000E1#64 := rfl
    rw [hSp, val64_defined_isDefined, hM]; dsimp only [Val64.defined]; rw [hM1RdSlot, hP]; rfl
  have hS7 : stepX64ElfRaw witImg hw s6 = some s7 := by
    apply stepX64ElfRaw_wit hw s6 0x4000E2#64 226 227 .ret s7
      rfl (by decide) (by decide) rfl wit_decode_al6 (by decide)
    unfold stepX64; dsimp only
    have hSp : s6.regs Reg64.rsp = Val64.defined (slotAddr + 8#64) := rfl
    have hM  : s6.mem = m1 := rfl
    rw [hSp, val64_defined_isDefined, hM]; dsimp only [Val64.defined]; rw [← hRetAddrEq, hM1RdRet, hRetAddrEq]
    rfl
  have hExec7 : execX64ElfN witImg hw 7 s_entry = some s7 :=
    execX64ElfN_succ _ _ 6 _ _ _ hS1
      (execX64ElfN_succ _ _ 5 _ _ _ hS2
        (execX64ElfN_succ _ _ 4 _ _ _ hS3
          (execX64ElfN_succ _ _ 3 _ _ _ hS4
            (execX64ElfN_succ _ _ 2 _ _ _ hS5
              (execX64ElfN_succ _ _ 1 _ _ _ hS6
                (execX64ElfN_succ _ _ 0 _ _ _ hS7 rfl))))))
  have hRspBack : (slotAddr + 8#64) + 8#64 = (st.regs Reg64.rsp).val := by dsimp only [slotAddr]; bv_omega
  have hValEq : ∀ v : Val64, v.isDefined = true → Val64.defined v.val = v := by
    intro ⟨val, dm⟩ hd
    unfold Val64.isDefined at hd
    have hDm : dm = BitVec.allOnes 64 := beq_iff_eq.mp hd
    subst hDm; rfl
  refine HelperMachineExec.tier1Returning (n := 7) (s_ret := s7)
    rfl (by decide) hReady.ripEntry hReady.rxIntact (by decide) hExec7 rfl ?_ ?_ ?_ ?_
  · -- `s7.regs rsp = stAfter.regs rsp`
    change Val64.defined ((slotAddr + 8#64) + 8#64) = stAfter.regs Reg64.rsp
    rw [hRspBack, hValEq _ hRspDef]; rfl
  · -- `hAbiMatch`
    intro abi' hAbi'
    have hEqAbi : abi' = { sym := "rt_alloc_slow", mayCollect := true, noReturn := false
                         , requiresAlign16 := true, clobbersExtraBank := true, trapPayload := .none
                         , argRegs := [Reg64.rdi], retRegs := [Reg64.rax]
                         , clobberRegs := [Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.rsi, Reg64.rdi,
                                           Reg64.r8, Reg64.r9, Reg64.r10, Reg64.r11, Reg64.r12, Reg64.r13] } := by
      unfold lookupHelperAbi at hAbi'; cases hAbi'; rfl
    subst hEqAbi
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hNeAx  : (r == Reg64.rax) = false := beq_false_of_ne (fun h => hr (by simp [h]))
      have hNeCx  : (r == Reg64.rcx) = false := beq_false_of_ne (fun h => hr (by simp [h]))
      have hNeDi  : r ≠ Reg64.rdi := fun h => hr (by simp [h])
      have hNeR12 : (r == Reg64.r12) = false := beq_false_of_ne (fun h => hr (by simp [h]))
      dsimp only [s7, s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
      by_cases hSp : r = Reg64.rsp
      · subst hSp; simp [hRspBack, hValEq _ hRspDef, hNeR12, hNeAx]
      · have hNeSp : (r == Reg64.rsp) = false := beq_false_of_ne hSp
        by_cases hBp : r = Reg64.rbp
        · subst hBp; simp [hValEq _ hRbpDef, hNeSp, hNeR12, hNeAx]
        · have hNeBp : (r == Reg64.rbp) = false := beq_false_of_ne hBp
          simp only [hNeSp, hNeBp, hNeR12, hNeAx, hNeCx, Bool.false_eq_true, ↓reduceIte]
          exact hReady.otherRegs r hSp (by simp [hNeDi])
    · intro r hr
      simp only [List.mem_singleton] at hr; subst hr
      dsimp only [s7, s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
      simp only [show (Reg64.rax == Reg64.rsp) = false from rfl,
                 show (Reg64.rax == Reg64.rbp) = false from rfl,
                 show (Reg64.rax == Reg64.r12) = false from rfl,
                 beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact (hValEq _ hR12Def).symm
    · intro _
      refine ⟨?_, ?_⟩
      · dsimp only [s7, s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
        simp only [show (Reg64.r12 == Reg64.rsp) = false from rfl,
                   show (Reg64.r12 == Reg64.rbp) = false from rfl,
                   beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [s7, s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
        simp only [show (Reg64.r13 == Reg64.rsp) = false from rfl,
                   show (Reg64.r13 == Reg64.rbp) = false from rfl,
                   show (Reg64.r13 == Reg64.r12) = false from rfl,
                   show (Reg64.r13 == Reg64.rax) = false from rfl,
                   show (Reg64.r13 == Reg64.rcx) = false from rfl,
                   Bool.false_eq_true, ↓reduceIte]
        exact hReady.otherRegs Reg64.r13 (by decide) (by decide)
  · -- `s7.mem.tc = stAfter.mem.tc`
    exact hM1Tc.trans hReady.tcEq
  · -- `s7.mem.bytes a = stAfter.mem.bytes a` everywhere outside `[stAfter.rsp - 16, stAfter.rsp)`
    refine ⟨16, by decide, fun a ha => ?_⟩
    rcases ha with hLt | hGe
    · have hLt' : a.toNat + 16 < (st.regs Reg64.rsp).val.toNat := hLt
      have hDisj : a.toNat < slotAddr.toNat ∨ slotAddr.toNat + 8 ≤ a.toNat := Or.inl (by omega)
      exact (hM1Disj a hDisj).trans (hReady.memBelow a (by omega))
    · have hGe' : (st.regs Reg64.rsp).val.toNat ≤ a.toNat := hGe
      have hDisj : a.toNat < slotAddr.toNat ∨ slotAddr.toNat + 8 ≤ a.toNat := Or.inr (by omega)
      exact (hM1Disj a hDisj).trans (hReady.memAbove a hGe')

/-- Concrete `CallFrameReady` witness for `witAllocEntryState hw sz`. -/
private theorem witAllocEntry_ready (hw : CpuFeatures) (sz : BitVec 64)
    (abi : X64HelperAbi) (hAbi : lookupHelperAbi "rt_alloc_slow" = some abi) :
    CallFrameReady witImg (witStateFor hw) 0x4000C0#64 [Val64.defined sz] 0x4000D0#64 abi (witAllocEntryState hw sz) := by
  have hA0 := hAbi; unfold lookupHelperAbi at hA0; cases hA0
  have hWrInit : ∀ off : Nat, off < 8 →
      ∃ b, (witStateFor hw).mem.bytes (0x7FFF0000#64 + BitVec.ofNat 64 off) = some (b, .rw) := by
    intro off hoff
    refine ⟨0, ?_⟩
    have hA : (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat = 0x7FFF0000 + off := by
      have h0 : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hNe : ((0x7FFF0000#64 + BitVec.ofNat 64 off) == 0x4010E0#64) = false :=
      beq_false_of_ne (fun hc => by have := congrArg BitVec.toNat hc; rw [hA] at this; simp at this; omega)
    have h1 : (decide (0x4010E0 < (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFF0000#64 + BitVec.ofNat 64 off).toNat < 0x4010E8)) = false := by
      rw [hA]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    have h2 : (decide (0x7FFE0000 ≤ (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFF0000#64 + BitVec.ofNat 64 off).toNat < 0x7FFF1000)) = true := by
      rw [hA]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    dsimp only [witStateFor, witStateForBmi2]
    simp only [hNe, h1, h2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m1, hWrM1, hM1Tc, hM1Rd, hM1Disj⟩ :=
    writeU64_rw_props (witStateFor hw).mem 0x7FFF0000#64 0x4000C0#64 (by decide) hWrInit
  have hMemEq : (witAllocEntryState hw sz).mem = m1 := by
    unfold witAllocEntryState; simp only [hWrM1]
  have hRspSub : ((witStateFor hw).regs Reg64.rsp).val - 8#64 = 0x7FFF0000#64 := by
    rw [witStateFor_rsp]; rfl
  refine
    { ripEntry     := rfl
    , rspVal       := by rw [hRspSub]; rfl
    , rspDef       := witStateFor_regsDef hw Reg64.rsp
    , rbpDef       := witStateFor_regsDef hw Reg64.rbp
    , rspCanonical := show 16 ≤ (0x7FFF0008#64 : BitVec 64).toNat ∧ (0x7FFF0008#64 : BitVec 64).toNat + 8 ≤ 0x800000000000 by decide
    , retOnStack   := by rw [hMemEq, hRspSub]; exact hM1Rd
    , slotWritable := ?_
    , rxIntact     := ?_
    , tcEq         := by rw [hMemEq]; exact hM1Tc
    , memBelow     := fun a ha => by
        rw [hMemEq]
        have hLt : a.toNat + 8 < 0x7FFF0008 := ha
        exact hM1Disj a (Or.inl (by show a.toNat < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))
    , memAbove     := ?_
    , argsLoaded   := ?_
    , otherRegs    := ?_ }
  · intro off hoff
    rw [hMemEq]
    have hSub : ((witStateFor hw).regs Reg64.rsp).val - 16#64 = 0x7FFEFFF8#64 := by
      rw [witStateFor_rsp]; rfl
    rw [hSub]
    have hA : (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat = 0x7FFEFFF8 + off := by
      have h0 : (0x7FFEFFF8#64 : BitVec 64).toNat = 0x7FFEFFF8 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hM1Disj _ (Or.inl (by rw [hA]; show 0x7FFEFFF8 + off < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))]
    refine ⟨0, ?_⟩
    have hNe : ((0x7FFEFFF8#64 + BitVec.ofNat 64 off) == 0x4010E0#64) = false :=
      beq_false_of_ne (fun hc => by have := congrArg BitVec.toNat hc; rw [hA] at this; simp at this; omega)
    have h1 : (decide (0x4010E0 < (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat < 0x4010E8)) = false := by
      rw [hA]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    have h2 : (decide (0x7FFE0000 ≤ (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat < 0x7FFF1000)) = true := by
      rw [hA]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    dsimp only [witStateFor, witStateForBmi2]
    simp only [hNe, h1, h2, Bool.false_eq_true, ↓reduceIte]
  · intro a h1 h2
    rw [hMemEq]
    have hRxEnd : witImg.rxMappedEndVA = 0x401000 := rfl
    rw [hM1Disj a (Or.inl (by rw [hRxEnd] at h2; show a.toNat < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))]
    exact witStateFor_rx hw a h1 h2
  · intro a ha
    rw [hMemEq]
    have hGe : 0x7FFF0008 ≤ a.toNat := ha
    exact hM1Disj a (Or.inr (by show (0x7FFF0000#64 : BitVec 64).toNat + 8 ≤ a.toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))
  · intro i hi hri
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  · intro r hNeSp hNotArg
    have hNeDi : r ≠ Reg64.rdi := fun h => hNotArg (by simp [h])
    dsimp only [witAllocEntryState]
    simp [beq_false_of_ne hNeSp, beq_false_of_ne hNeDi]

/-- Concrete 2-step `execX64ElfN` machine execution of grounded `rt_x64_wr_slow` (`0x4000C8`) on ANY
    `CallFrameReady` state `s_entry` (GPT H3). -/
private theorem wit_exec_wr_slow_gen (hw : CpuFeatures) (st : X64State) (args : List Val64)
    (abi : X64HelperAbi) (hAbi : lookupHelperAbi "rt_x64_wr_slow" = some abi)
    (s_entry : X64State) (hReady : CallFrameReady witImg st st.rip args 0x4000C8#64 abi s_entry) :
    HelperMachineExec witImg hw "rt_x64_wr_slow" 0x4000C8#64 s_entry
      (.returning (st.setReg Reg64.r10 (Val64.defined 0#64)) []) := by
  have hA0 := hAbi; unfold lookupHelperAbi at hA0; cases hA0
  have hRsp := hReady.rspVal
  let stAfter := st.setReg Reg64.r10 (Val64.defined 0#64)
  let s1 : X64State := { (s_entry.setReg Reg64.r10 (Val64.defined 0#64)) with
                         rip := 0x4000CB#64, flags := X64Flags.logicFlags64 0#64 }
  let s2 : X64State := { (s1.setReg Reg64.rsp (Val64.defined (((st.regs Reg64.rsp).val - 8#64) + 8#64))) with rip := st.rip }
  have hS1 : stepX64ElfRaw witImg hw s_entry = some s1 := by
    apply stepX64ElfRaw_wit hw s_entry 0x4000C8#64 200 203 (.aluRR64 .xor_ Reg64.r10 Reg64.r10) s1
      hReady.ripEntry (by decide) (by decide) rfl wit_decode_wr0 (by decide)
    unfold stepX64; dsimp only
    rw [hReady.ripEntry]; rfl
  have hS2 : stepX64ElfRaw witImg hw s1 = some s2 := by
    apply stepX64ElfRaw_wit hw s1 0x4000CB#64 203 204 .ret s2
      rfl (by decide) (by decide) rfl wit_decode_wr1 (by decide)
    unfold stepX64; dsimp only
    have hSp : s1.regs Reg64.rsp = Val64.defined ((st.regs Reg64.rsp).val - 8#64) := hRsp
    have hM  : s1.mem = s_entry.mem := rfl
    rw [hSp, val64_defined_isDefined, hM]; dsimp only [Val64.defined]
    rw [hReady.retOnStack]; rfl
  have hExec2 : execX64ElfN witImg hw 2 s_entry = some s2 :=
    execX64ElfN_succ _ _ 1 _ _ _ hS1 (execX64ElfN_succ _ _ 0 _ _ _ hS2 rfl)
  have hRspBack : ((st.regs Reg64.rsp).val - 8#64) + 8#64 = (st.regs Reg64.rsp).val := by bv_omega
  have hValEq : ∀ v : Val64, v.isDefined = true → Val64.defined v.val = v := by
    intro ⟨val, dm⟩ hd
    unfold Val64.isDefined at hd
    have hDm : dm = BitVec.allOnes 64 := beq_iff_eq.mp hd
    subst hDm; rfl
  refine HelperMachineExec.tier1Returning (n := 2) (s_ret := s2)
    rfl (by decide) hReady.ripEntry hReady.rxIntact (by decide) hExec2 rfl ?_ ?_ hReady.tcEq ?_
  · change Val64.defined (((st.regs Reg64.rsp).val - 8#64) + 8#64) = stAfter.regs Reg64.rsp
    rw [hRspBack, hValEq _ hReady.rspDef]; rfl
  · intro abi' hAbi'
    have hEqAbi : abi' = { sym := "rt_x64_wr_slow", mayCollect := false, noReturn := false
                         , requiresAlign16 := false, clobbersExtraBank := false, trapPayload := .none
                         , argRegs := [Reg64.r10], retRegs := [Reg64.r10], clobberRegs := [Reg64.r10, Reg64.r11] } := by
      unfold lookupHelperAbi at hAbi'; cases hAbi'; rfl
    subst hEqAbi
    refine ⟨?_, ?_, fun hc => by rcases hc with hc | hc <;> exact absurd hc (by decide)⟩
    · intro r hr
      have hNe10 : r ≠ Reg64.r10 := fun h => hr (by simp [h])
      dsimp only [s2, s1, stAfter, X64State.setReg]
      by_cases hSp : r = Reg64.rsp
      · subst hSp; simp [hRspBack, hValEq _ hReady.rspDef, beq_false_of_ne hNe10]
      · simp only [beq_false_of_ne hSp, beq_false_of_ne hNe10, Bool.false_eq_true, ↓reduceIte]
        exact hReady.otherRegs r hSp (by simp [hNe10])
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rfl
  · refine ⟨16, by decide, fun a ha => ?_⟩
    rcases ha with hLt | hGe
    · have hLt' : a.toNat + 16 < (st.regs Reg64.rsp).val.toNat := hLt
      exact hReady.memBelow a (by omega)
    · exact hReady.memAbove a hGe

/-- Concrete 2-step `execX64ElfN` machine execution of grounded `rt_x64_wr_slow` (`0x4000C8`) on `witStateFor hw`. -/
private theorem wit_exec_wr_slow (hw : CpuFeatures)
    (abi : X64HelperAbi) (hAbi : lookupHelperAbi "rt_x64_wr_slow" = some abi) :
    CallFrameReady witImg (witStateFor hw) 0x4000C0#64 [Val64.defined 1#64] 0x4000C8#64 abi (witWrSlowEntryState hw) ∧
    HelperMachineExec witImg hw "rt_x64_wr_slow" 0x4000C8#64 (witWrSlowEntryState hw)
      (.returning ((witStateFor hw).setReg Reg64.r10 (Val64.defined 0#64)) []) := by
  have hA0 := hAbi; unfold lookupHelperAbi at hA0; cases hA0
  have hWrInit : ∀ off : Nat, off < 8 →
      ∃ b, (witStateFor hw).mem.bytes (0x7FFF0000#64 + BitVec.ofNat 64 off) = some (b, .rw) := by
    intro off hoff
    refine ⟨0, ?_⟩
    have hA : (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat = 0x7FFF0000 + off := by
      have h0 : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hNe : ((0x7FFF0000#64 + BitVec.ofNat 64 off) == 0x4010E0#64) = false :=
      beq_false_of_ne (fun hc => by have := congrArg BitVec.toNat hc; rw [hA] at this; simp at this; omega)
    have h1 : (decide (0x4010E0 < (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFF0000#64 + BitVec.ofNat 64 off).toNat < 0x4010E8)) = false := by
      rw [hA]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    have h2 : (decide (0x7FFE0000 ≤ (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFF0000#64 + BitVec.ofNat 64 off).toNat < 0x7FFF1000)) = true := by
      rw [hA]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    dsimp only [witStateFor, witStateForBmi2]
    simp only [hNe, h1, h2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m1, hWrM1, hM1Tc, hM1Rd, hM1Disj⟩ :=
    writeU64_rw_props (witStateFor hw).mem 0x7FFF0000#64 0x4000C0#64 (by decide) hWrInit
  have hMemEq : (witWrSlowEntryState hw).mem = m1 := by
    unfold witWrSlowEntryState; simp only [hWrM1]
  have hRxIntact : ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < witImg.rxMappedEndVA →
      (witWrSlowEntryState hw).mem.bytes a = witImg.readImageByte a := by
    intro a h1 h2; rw [hMemEq]
    have hRxEnd : witImg.rxMappedEndVA = 0x401000 := rfl
    rw [hM1Disj a (Or.inl (by rw [hRxEnd] at h2; show a.toNat < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))]
    exact witStateFor_rx hw a h1 h2
  have hRspSub : ((witStateFor hw).regs Reg64.rsp).val - 8#64 = 0x7FFF0000#64 := by
    rw [witStateFor_rsp]; rfl
  have hReady : CallFrameReady witImg (witStateFor hw) 0x4000C0#64 [Val64.defined 1#64] 0x4000C8#64
      { sym := "rt_x64_wr_slow", mayCollect := false, noReturn := false
      , requiresAlign16 := false, clobbersExtraBank := false, trapPayload := .none
      , argRegs := [Reg64.r10], retRegs := [Reg64.r10], clobberRegs := [Reg64.r10, Reg64.r11] }
      (witWrSlowEntryState hw) := by
    refine ⟨rfl, by rw [hRspSub]; rfl, witStateFor_regsDef hw Reg64.rsp, witStateFor_regsDef hw Reg64.rbp,
            show 16 ≤ (0x7FFF0008#64 : BitVec 64).toNat ∧ (0x7FFF0008#64 : BitVec 64).toNat + 8 ≤ 0x800000000000 by decide,
            by rw [hMemEq, hRspSub]; exact hM1Rd, ?_, hRxIntact, by rw [hMemEq]; exact hM1Tc, ?_, ?_, ?_, ?_⟩
    · intro off hoff; rw [hMemEq]
      have hSub : ((witStateFor hw).regs Reg64.rsp).val - 16#64 = 0x7FFEFFF8#64 := by
        rw [witStateFor_rsp]; rfl
      rw [hSub]
      have hA : (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat = 0x7FFEFFF8 + off := by
        have h0 : (0x7FFEFFF8#64 : BitVec 64).toNat = 0x7FFEFFF8 := rfl
        rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hM1Disj _ (Or.inl (by rw [hA]; show 0x7FFEFFF8 + off < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))]
      refine ⟨0, ?_⟩
      have hNe : ((0x7FFEFFF8#64 + BitVec.ofNat 64 off) == 0x4010E0#64) = false :=
        beq_false_of_ne (fun hc => by have := congrArg BitVec.toNat hc; rw [hA] at this; simp at this; omega)
      have h1 : (decide (0x4010E0 < (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat) &&
                 decide ((0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat < 0x4010E8)) = false := by
        rw [hA]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      have h2 : (decide (0x7FFE0000 ≤ (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat) &&
                 decide ((0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat < 0x7FFF1000)) = true := by
        rw [hA]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      dsimp only [witStateFor, witStateForBmi2]
      simp only [hNe, h1, h2, Bool.false_eq_true, ↓reduceIte]
    · intro a ha; rw [hMemEq]
      have hLt : a.toNat + 8 < 0x7FFF0008 := ha
      exact hM1Disj a (Or.inl (by show a.toNat < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))
    · intro a ha; rw [hMemEq]
      have hGe : 0x7FFF0008 ≤ a.toNat := ha
      exact hM1Disj a (Or.inr (by show (0x7FFF0000#64 : BitVec 64).toNat + 8 ≤ a.toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))
    · intro i hi _; have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; rfl
    · intro r hNeSp hNotArg
      have hNe10 : r ≠ Reg64.r10 := fun h => hNotArg (by simp [h])
      dsimp only [witWrSlowEntryState]; simp [beq_false_of_ne hNeSp, beq_false_of_ne hNe10]
  exact ⟨hReady, wit_exec_wr_slow_gen hw (witStateFor hw) [Val64.defined 1#64] _ hAbi (witWrSlowEntryState hw) hReady⟩

/-- Concrete 6-step `execX64ElfN` machine execution of grounded `rt_gc_entry` (`0x4000E4`) on ANY
    `CallFrameReady` state `s_entry` (GPT H3). -/
private theorem wit_exec_gc_entry_gen (hw : CpuFeatures) (st : X64State) (args : List Val64)
    (abi : X64HelperAbi) (hAbi : lookupHelperAbi "rt_gc_entry" = some abi)
    (s_entry : X64State) (hReady : CallFrameReady witImg st st.rip args 0x4000E4#64 abi s_entry) :
    HelperMachineExec witImg hw "rt_gc_entry" 0x4000E4#64 s_entry
      (.returning (st.setReg Reg64.rax (Val64.defined 0#64)) []) := by
  have hA0 := hAbi; unfold lookupHelperAbi at hA0; cases hA0
  have hRbp : s_entry.regs Reg64.rbp = st.regs Reg64.rbp := hReady.otherRegs Reg64.rbp (by decide) (by decide)
  have hRsp := hReady.rspVal
  have hCan := hReady.rspCanonical
  let slotAddr : BitVec 64 := (st.regs Reg64.rsp).val - 16#64
  have hSlotEq : ((st.regs Reg64.rsp).val - 8#64) - 8#64 = slotAddr := by dsimp only [slotAddr]; bv_omega
  have hSlotNat : slotAddr.toNat = (st.regs Reg64.rsp).val.toNat - 16 := by
    dsimp only [slotAddr]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h16]; exact hCan.1)), h16]
  have hSlotCan : slotAddr.toNat + 8 ≤ 0x800000000000 := by omega
  obtain ⟨m1, hWrM1, hM1Tc, hM1RdSlot, hM1Disj⟩ :=
    writeU64_rw_props s_entry.mem slotAddr (st.regs Reg64.rbp).val hSlotCan hReady.slotWritable
  have hRetAddrEq : (st.regs Reg64.rsp).val - 8#64 = slotAddr + 8#64 := by dsimp only [slotAddr]; bv_omega
  have hM1RdRet : m1.readU64 true ((st.regs Reg64.rsp).val - 8#64) = .ok st.rip := by
    rw [readU64_eq_of_bytes_eq m1 s_entry.mem true ((st.regs Reg64.rsp).val - 8#64)]
    · exact hReady.retOnStack
    · intro k hk
      apply hM1Disj; right
      have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
      have hSub : ((st.regs Reg64.rsp).val - 8#64).toNat = (st.regs Reg64.rsp).val.toNat - 8 :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h8]; omega))
      have hAdd : (((st.regs Reg64.rsp).val - 8#64) + BitVec.ofNat 64 k).toNat =
                  (st.regs Reg64.rsp).val.toNat - 8 + k := by
        rw [BitVec.toNat_add, hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  let stAfter := st.setReg Reg64.rax (Val64.defined 0#64)
  let s1 : X64State := { (s_entry.setReg Reg64.rsp (Val64.defined slotAddr)) with rip := 0x4000E5#64, mem := m1 }
  let s2 : X64State := { (s1.setReg Reg64.rbp (Val64.defined slotAddr)) with rip := 0x4000E8#64 }
  let s3 : X64State := { (s2.setReg Reg64.rcx (Val64.defined (0x4000EF#64 + BitVec.signExtend 64 0xF89#32))) with rip := 0x4000EF#64 }
  let s4 : X64State := { (s3.setReg Reg64.rax (Val64.defined 0#64)) with rip := 0x4000F2#64, flags := X64Flags.logicFlags64 0#64 }
  let s5 : X64State := { ((s4.setReg Reg64.rsp (Val64.defined (slotAddr + 8#64))).setReg Reg64.rbp
                          (Val64.defined (st.regs Reg64.rbp).val)) with rip := 0x4000F3#64 }
  let s6 : X64State := { (s5.setReg Reg64.rsp (Val64.defined ((slotAddr + 8#64) + 8#64))) with rip := st.rip }
  have hS1 : stepX64ElfRaw witImg hw s_entry = some s1 := by
    apply stepX64ElfRaw_wit hw s_entry 0x4000E4#64 228 229 (.pushReg Reg64.rbp) s1
      hReady.ripEntry (by decide) (by decide) rfl wit_decode_gc0 (by decide)
    unfold stepX64; dsimp only
    rw [hRsp, hRbp, val64_defined_isDefined, hReady.rbpDef]
    dsimp only [Val64.defined]
    rw [hSlotEq, hWrM1, hReady.ripEntry]; rfl
  have hS2 : stepX64ElfRaw witImg hw s1 = some s2 := by
    apply stepX64ElfRaw_wit hw s1 0x4000E5#64 229 232 (.movRR64 Reg64.rbp Reg64.rsp) s2
      rfl (by decide) (by decide) rfl wit_decode_gc1 (by decide)
    unfold stepX64; dsimp only
    have hR : s1.regs Reg64.rsp = Val64.defined slotAddr := rfl
    have hP : s1.rip = 0x4000E5#64 := rfl
    rw [hR, hP]; rfl
  have hS3 : stepX64ElfRaw witImg hw s2 = some s3 := by
    apply stepX64ElfRaw_wit hw s2 0x4000E8#64 232 239 (.leaRip Reg64.rcx 0xF89#32) s3
      rfl (by decide) (by decide) rfl wit_decode_gc2 (by decide)
    unfold stepX64; dsimp only
    have hP : s2.rip = 0x4000E8#64 := rfl
    rw [hP]; rfl
  have hS4 : stepX64ElfRaw witImg hw s3 = some s4 := by
    apply stepX64ElfRaw_wit hw s3 0x4000EF#64 239 242 (.aluRR64 .xor_ Reg64.rax Reg64.rax) s4
      rfl (by decide) (by decide) rfl wit_decode_gc3 (by decide)
    unfold stepX64; dsimp only
    have hP : s3.rip = 0x4000EF#64 := rfl
    rw [hP]; rfl
  have hS5 : stepX64ElfRaw witImg hw s4 = some s5 := by
    apply stepX64ElfRaw_wit hw s4 0x4000F2#64 242 243 (.popReg Reg64.rbp) s5
      rfl (by decide) (by decide) rfl wit_decode_gc4 (by decide)
    unfold stepX64; dsimp only
    have hSp : s4.regs Reg64.rsp = Val64.defined slotAddr := rfl
    have hM  : s4.mem = m1 := rfl
    have hP  : s4.rip = 0x4000F2#64 := rfl
    rw [hSp, val64_defined_isDefined, hM]; dsimp only [Val64.defined]; rw [hM1RdSlot, hP]; rfl
  have hS6 : stepX64ElfRaw witImg hw s5 = some s6 := by
    apply stepX64ElfRaw_wit hw s5 0x4000F3#64 243 244 .ret s6
      rfl (by decide) (by decide) rfl wit_decode_gc5 (by decide)
    unfold stepX64; dsimp only
    have hSp : s5.regs Reg64.rsp = Val64.defined (slotAddr + 8#64) := rfl
    have hM  : s5.mem = m1 := rfl
    rw [hSp, val64_defined_isDefined, hM]; dsimp only [Val64.defined]; rw [← hRetAddrEq, hM1RdRet, hRetAddrEq]; rfl
  have hExec6 : execX64ElfN witImg hw 6 s_entry = some s6 :=
    execX64ElfN_succ _ _ 5 _ _ _ hS1
      (execX64ElfN_succ _ _ 4 _ _ _ hS2
        (execX64ElfN_succ _ _ 3 _ _ _ hS3
          (execX64ElfN_succ _ _ 2 _ _ _ hS4
            (execX64ElfN_succ _ _ 1 _ _ _ hS5
              (execX64ElfN_succ _ _ 0 _ _ _ hS6 rfl)))))
  have hRspBack : (slotAddr + 8#64) + 8#64 = (st.regs Reg64.rsp).val := by dsimp only [slotAddr]; bv_omega
  have hValEq : ∀ v : Val64, v.isDefined = true → Val64.defined v.val = v := by
    intro ⟨val, dm⟩ hd
    unfold Val64.isDefined at hd
    have hDm : dm = BitVec.allOnes 64 := beq_iff_eq.mp hd
    subst hDm; rfl
  refine HelperMachineExec.tier1Returning (n := 6) (s_ret := s6)
    rfl (by decide) hReady.ripEntry hReady.rxIntact (by decide) hExec6 rfl ?_ ?_ (hM1Tc.trans hReady.tcEq) ?_
  · change Val64.defined ((slotAddr + 8#64) + 8#64) = stAfter.regs Reg64.rsp
    rw [hRspBack, hValEq _ hReady.rspDef]; rfl
  · intro abi' hAbi'
    have hEqAbi : abi' = { sym := "rt_gc_entry", mayCollect := true, noReturn := false
                         , requiresAlign16 := true, clobbersExtraBank := true, trapPayload := .none
                         , argRegs := [Reg64.rdi], retRegs := [Reg64.rax]
                         , clobberRegs := [Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.rsi, Reg64.rdi,
                                           Reg64.r8, Reg64.r9, Reg64.r10, Reg64.r11, Reg64.r12, Reg64.r13] } := by
      unfold lookupHelperAbi at hAbi'; cases hAbi'; rfl
    subst hEqAbi
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hNeAx : (r == Reg64.rax) = false := beq_false_of_ne (fun h => hr (by simp [h]))
      have hNeCx : (r == Reg64.rcx) = false := beq_false_of_ne (fun h => hr (by simp [h]))
      have hNeDi : r ≠ Reg64.rdi := fun h => hr (by simp [h])
      dsimp only [s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
      by_cases hSp : r = Reg64.rsp
      · subst hSp; simp [hRspBack, hValEq _ hReady.rspDef, hNeAx]
      · have hNeSp : (r == Reg64.rsp) = false := beq_false_of_ne hSp
        by_cases hBp : r = Reg64.rbp
        · subst hBp; simp [hValEq _ hReady.rbpDef, hNeSp, hNeAx]
        · have hNeBp : (r == Reg64.rbp) = false := beq_false_of_ne hBp
          simp only [hNeSp, hNeBp, hNeAx, hNeCx, Bool.false_eq_true, ↓reduceIte]
          exact hReady.otherRegs r hSp (by simp [hNeDi])
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rfl
    · intro _
      refine ⟨?_, ?_⟩
      · dsimp only [s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
        simp only [show (Reg64.r12 == Reg64.rsp) = false from rfl,
                   show (Reg64.r12 == Reg64.rbp) = false from rfl,
                   show (Reg64.r12 == Reg64.rax) = false from rfl,
                   show (Reg64.r12 == Reg64.rcx) = false from rfl,
                   Bool.false_eq_true, ↓reduceIte]
        exact hReady.otherRegs Reg64.r12 (by decide) (by decide)
      · dsimp only [s6, s5, s4, s3, s2, s1, stAfter, X64State.setReg]
        simp only [show (Reg64.r13 == Reg64.rsp) = false from rfl,
                   show (Reg64.r13 == Reg64.rbp) = false from rfl,
                   show (Reg64.r13 == Reg64.rax) = false from rfl,
                   show (Reg64.r13 == Reg64.rcx) = false from rfl,
                   Bool.false_eq_true, ↓reduceIte]
        exact hReady.otherRegs Reg64.r13 (by decide) (by decide)
  · refine ⟨16, by decide, fun a ha => ?_⟩
    rcases ha with hLt | hGe
    · have hLt' : a.toNat + 16 < (st.regs Reg64.rsp).val.toNat := hLt
      have hDisj : a.toNat < slotAddr.toNat ∨ slotAddr.toNat + 8 ≤ a.toNat := Or.inl (by omega)
      exact (hM1Disj a hDisj).trans (hReady.memBelow a (by omega))
    · have hGe' : (st.regs Reg64.rsp).val.toNat ≤ a.toNat := hGe
      have hDisj : a.toNat < slotAddr.toNat ∨ slotAddr.toNat + 8 ≤ a.toNat := Or.inr (by omega)
      exact (hM1Disj a hDisj).trans (hReady.memAbove a hGe')

/-- Concrete 6-step `execX64ElfN` machine execution of grounded `rt_gc_entry` (`0x4000E4`) on `witStateFor hw`. -/
private theorem wit_exec_gc_entry (hw : CpuFeatures)
    (abi : X64HelperAbi) (hAbi : lookupHelperAbi "rt_gc_entry" = some abi) :
    CallFrameReady witImg (witStateFor hw) 0x4000C0#64 [Val64.defined 0#64] 0x4000E4#64 abi (witGcEntryState hw) ∧
    HelperMachineExec witImg hw "rt_gc_entry" 0x4000E4#64 (witGcEntryState hw)
      (.returning ((witStateFor hw).setReg Reg64.rax (Val64.defined 0#64)) []) := by
  have hA0 := hAbi; unfold lookupHelperAbi at hA0; cases hA0
  have hWrInit : ∀ off : Nat, off < 8 →
      ∃ b, (witStateFor hw).mem.bytes (0x7FFF0000#64 + BitVec.ofNat 64 off) = some (b, .rw) := by
    intro off hoff
    refine ⟨0, ?_⟩
    have hA : (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat = 0x7FFF0000 + off := by
      have h0 : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hNe : ((0x7FFF0000#64 + BitVec.ofNat 64 off) == 0x4010E0#64) = false :=
      beq_false_of_ne (fun hc => by have := congrArg BitVec.toNat hc; rw [hA] at this; simp at this; omega)
    have h1 : (decide (0x4010E0 < (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFF0000#64 + BitVec.ofNat 64 off).toNat < 0x4010E8)) = false := by
      rw [hA]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    have h2 : (decide (0x7FFE0000 ≤ (0x7FFF0000#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFF0000#64 + BitVec.ofNat 64 off).toNat < 0x7FFF1000)) = true := by
      rw [hA]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    dsimp only [witStateFor, witStateForBmi2]
    simp only [hNe, h1, h2, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m1, hWrM1, hM1Tc, hM1Rd, hM1Disj⟩ :=
    writeU64_rw_props (witStateFor hw).mem 0x7FFF0000#64 0x4000C0#64 (by decide) hWrInit
  have hMemEq : (witGcEntryState hw).mem = m1 := by
    unfold witGcEntryState; simp only [hWrM1]
  have hSlotWr : ∀ off : Nat, off < 8 →
      ∃ b, m1.bytes (0x7FFEFFF8#64 + BitVec.ofNat 64 off) = some (b, .rw) := by
    intro off hoff
    have hA : (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat = 0x7FFEFFF8 + off := by
      have h0 : (0x7FFEFFF8#64 : BitVec 64).toNat = 0x7FFEFFF8 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hM1Disj _ (Or.inl (by rw [hA]; show 0x7FFEFFF8 + off < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))]
    refine ⟨0, ?_⟩
    have hNe : ((0x7FFEFFF8#64 + BitVec.ofNat 64 off) == 0x4010E0#64) = false :=
      beq_false_of_ne (fun hc => by have := congrArg BitVec.toNat hc; rw [hA] at this; simp at this; omega)
    have h1 : (decide (0x4010E0 < (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat < 0x4010E8)) = false := by
      rw [hA]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    have h2 : (decide (0x7FFE0000 ≤ (0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat) &&
               decide ((0x7FFEFFF8#64 + BitVec.ofNat 64 off).toNat < 0x7FFF1000)) = true := by
      rw [hA]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    dsimp only [witStateFor, witStateForBmi2]
    simp only [hNe, h1, h2, Bool.false_eq_true, ↓reduceIte]
  have hRxIntact : ∀ a : BitVec 64, elfBaseVA ≤ a.toNat → a.toNat < witImg.rxMappedEndVA →
      (witGcEntryState hw).mem.bytes a = witImg.readImageByte a := by
    intro a h1 h2; rw [hMemEq]
    have hRxEnd : witImg.rxMappedEndVA = 0x401000 := rfl
    rw [hM1Disj a (Or.inl (by rw [hRxEnd] at h2; show a.toNat < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))]
    exact witStateFor_rx hw a h1 h2
  have hRspSub : ((witStateFor hw).regs Reg64.rsp).val - 8#64 = 0x7FFF0000#64 := by
    rw [witStateFor_rsp]; rfl
  have hReady : CallFrameReady witImg (witStateFor hw) 0x4000C0#64 [Val64.defined 0#64] 0x4000E4#64
      { sym := "rt_gc_entry", mayCollect := true, noReturn := false
      , requiresAlign16 := true, clobbersExtraBank := true, trapPayload := .none
      , argRegs := [Reg64.rdi], retRegs := [Reg64.rax]
      , clobberRegs := [Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.rsi, Reg64.rdi,
                        Reg64.r8, Reg64.r9, Reg64.r10, Reg64.r11, Reg64.r12, Reg64.r13] }
      (witGcEntryState hw) := by
    refine ⟨rfl, by rw [hRspSub]; rfl, witStateFor_regsDef hw Reg64.rsp, witStateFor_regsDef hw Reg64.rbp,
            show 16 ≤ (0x7FFF0008#64 : BitVec 64).toNat ∧ (0x7FFF0008#64 : BitVec 64).toNat + 8 ≤ 0x800000000000 by decide,
            by rw [hMemEq, hRspSub]; exact hM1Rd, ?_, hRxIntact, by rw [hMemEq]; exact hM1Tc, ?_, ?_, ?_, ?_⟩
    · intro off hoff; rw [hMemEq]
      have hSub : ((witStateFor hw).regs Reg64.rsp).val - 16#64 = 0x7FFEFFF8#64 := by
        rw [witStateFor_rsp]; rfl
      rw [hSub]; exact hSlotWr off hoff
    · intro a ha; rw [hMemEq]
      have hLt : a.toNat + 8 < 0x7FFF0008 := ha
      exact hM1Disj a (Or.inl (by show a.toNat < (0x7FFF0000#64 : BitVec 64).toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))
    · intro a ha; rw [hMemEq]
      have hGe : 0x7FFF0008 ≤ a.toNat := ha
      exact hM1Disj a (Or.inr (by show (0x7FFF0000#64 : BitVec 64).toNat + 8 ≤ a.toNat; have : (0x7FFF0000#64 : BitVec 64).toNat = 0x7FFF0000 := rfl; omega))
    · intro i hi _; have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; rfl
    · intro r hNeSp hNotArg
      have hNeDi : r ≠ Reg64.rdi := fun h => hNotArg (by simp [h])
      dsimp only [witGcEntryState]; simp [beq_false_of_ne hNeSp, beq_false_of_ne hNeDi]
  exact ⟨hReady, wit_exec_gc_entry_gen hw (witStateFor hw) [Val64.defined 0#64] _ hAbi (witGcEntryState hw) hReady⟩

/-- Generic concrete `TerminalSyscallTrace` execution proof for any 12-byte trap stub at `stubVA`
    loading its own distinct 5-byte message `msgBs` at `msgVA` in `rwConst` and jumping to
    `rt_fatal_exit` (`0x400110`), quantified over arbitrary kernel-clobbered `rax`, `rcx`, `r11`
    after `SYS_write` (Claude M-3, Gemini L1, Claude L-1). -/
private theorem wit_exec_trap_stub (hw : CpuFeatures) (sym : String)
    (stubVA msgVA : BitVec 64) (leaDisp jmpDisp : BitVec 32)
    (b0 b1 b2 b3 b4 : UInt8) (stInit : X64State)
    (hInit : StartupInitialized witImg witDataSpec 0x4010E0#64 hw stInit)
    (hStubLo : elfBaseVA + 192 ≤ stubVA.toNat)
    (hStubHi : stubVA.toNat + 12 ≤ elfBaseVA + 768)
    (hDec0 : decodeInst witImg.elfBT (stubVA.toNat - elfBaseVA) witImg.textEnd =
             some (.leaRip Reg64.rdi leaDisp, stubVA.toNat - elfBaseVA + 7))
    (hDec1 : decodeInst witImg.elfBT (stubVA.toNat - elfBaseVA + 7) witImg.textEnd =
             some (.jmpRel32 jmpDisp, stubVA.toNat - elfBaseVA + 12))
    (hLeaEq : (stubVA + 7#64) + BitVec.signExtend 64 leaDisp = msgVA)
    (hJmpEq : ((stubVA + 7#64) + 5#64) + BitVec.signExtend 64 jmpDisp = 0x400110#64)
    (hMsgLo : 0x401000 ≤ msgVA.toNat)
    (hMsgHi : msgVA.toNat + 5 ≤ 0x4010E0)
    (hImgBs : witImg.readImageByte msgVA = some (b0, .rw) ∧
              witImg.readImageByte (msgVA + 1#64) = some (b1, .rw) ∧
              witImg.readImageByte (msgVA + 2#64) = some (b2, .rw) ∧
              witImg.readImageByte (msgVA + 3#64) = some (b3, .rw) ∧
              witImg.readImageByte (msgVA + 4#64) = some (b4, .rw)) :
    HelperMachineExec witImg hw sym stubVA { stInit with rip := stubVA }
      (.terminalTrap 1 [{ fd := 2, origin := .trapDiag, bytes := [b0, b1, b2, b3, b4] }]) := by
  let off0 := stubVA.toNat - elfBaseVA
  let s0 : X64State := { stInit with rip := stubVA }
  let s1 : X64State := { (s0.setReg Reg64.rdi (Val64.defined msgVA)) with rip := stubVA + 7#64 }
  let s2 : X64State := { s1 with rip := 0x400110#64 }
  let s3 : X64State := { (s2.setReg Reg64.rsi (Val64.defined msgVA)) with rip := 0x400113#64 }
  let s4 : X64State := { (s3.setReg Reg64.rdi (Val64.defined 2#64)) with rip := 0x400118#64 }
  let s5 : X64State := { (s4.setReg Reg64.rdx (Val64.defined 5#64)) with rip := 0x40011D#64 }
  let s6 : X64State := { (s5.setReg Reg64.rax (Val64.defined 1#64)) with rip := 0x400122#64 }
  have hBase : elfBaseVA = 0x400000 := rfl
  have hStub7ToNat : (stubVA + 7#64).toNat = stubVA.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hS1 : stepX64ElfRaw witImg hw s0 = some s1 := by
    apply stepX64ElfRaw_wit hw s0 stubVA off0 (off0 + 7) (.leaRip Reg64.rdi leaDisp) s1
      rfl hStubLo (by omega) rfl hDec0 (by omega)
    have hDiff : off0 + 7 - off0 = 7 := by omega
    rw [hDiff]
    unfold stepX64; dsimp only [s0, s1]; rw [hLeaEq]
  have hS2 : stepX64ElfRaw witImg hw s1 = some s2 := by
    apply stepX64ElfRaw_wit hw s1 (stubVA + 7#64) (off0 + 7) (off0 + 12) (.jmpRel32 jmpDisp) s2
      rfl (by omega) (by omega) (by omega) hDec1 (by omega)
    have hDiff : off0 + 12 - (off0 + 7) = 5 := by omega
    rw [hDiff]
    unfold stepX64; dsimp only [s1, s2]; rw [hJmpEq]
  have hS3 : stepX64ElfRaw witImg hw s2 = some s3 := by
    apply stepX64ElfRaw_wit hw s2 0x400110#64 272 275 (.movRR64 Reg64.rsi Reg64.rdi) s3
      rfl (by decide) (by decide) rfl wit_decode_fe0 (by decide)
    unfold stepX64; dsimp only [s2, s3, s1, X64State.setReg]; rfl
  have hS4 : stepX64ElfRaw witImg hw s3 = some s4 := by
    apply stepX64ElfRaw_wit hw s3 0x400113#64 275 280 (.movImm32Z Reg64.rdi 2#32) s4
      rfl (by decide) (by decide) rfl wit_decode_fe1 (by decide)
    unfold stepX64; dsimp only [s3, s4]; rfl
  have hS5 : stepX64ElfRaw witImg hw s4 = some s5 := by
    apply stepX64ElfRaw_wit hw s4 0x400118#64 280 285 (.movImm32Z Reg64.rdx 5#32) s5
      rfl (by decide) (by decide) rfl wit_decode_fe2 (by decide)
    unfold stepX64; dsimp only [s4, s5]; rfl
  have hS6 : stepX64ElfRaw witImg hw s5 = some s6 := by
    apply stepX64ElfRaw_wit hw s5 0x40011D#64 285 290 (.movImm32Z Reg64.rax 1#32) s6
      rfl (by decide) (by decide) rfl wit_decode_fe3 (by decide)
    unfold stepX64; dsimp only [s5, s6]; rfl
  have hExecW : execX64ElfN witImg hw 6 s0 = some s6 :=
    execX64ElfN_succ _ _ 5 _ _ _ hS1
      (execX64ElfN_succ _ _ 4 _ _ _ hS2
        (execX64ElfN_succ _ _ 3 _ _ _ hS3
          (execX64ElfN_succ _ _ 2 _ _ _ hS4
            (execX64ElfN_succ _ _ 1 _ _ _ hS5
              (execX64ElfN_succ _ _ 0 _ _ _ hS6 rfl)))))
  have hRwC : ∀ a : BitVec 64, 0x401000 ≤ a.toNat → a.toNat < 0x4010E0 →
      stInit.mem.bytes a = witImg.readImageByte a := by
    intro a h1 h2
    exact hInit.rwConstIntact ⟨0x401000, 0x4010E0⟩ (by simp [witDataSpec]) a
      (by simp [VaInterval.containsAddr, h1, h2])
  have hMsgK : ∀ k : Nat, k < 5 → (msgVA + BitVec.ofNat 64 k).toNat = msgVA.toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hCanK : ∀ k : Nat, k < 5 → isIntervalCanonicalLA48 (msgVA + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    have hCan : isCanonicalLA48 (msgVA + BitVec.ofNat 64 k) = true :=
      isCanonicalLA48_of_lt _ (by rw [hMsgK k hk]; omega)
    simpa [isIntervalCanonicalLA48] using hCan
  have hA0 : msgVA + 0#64 = msgVA := by bv_omega
  have hA2 : msgVA + 1#64 + 1#64 = msgVA + 2#64 := by bv_omega
  have hA3 : msgVA + 2#64 + 1#64 = msgVA + 3#64 := by bv_omega
  have hA4 : msgVA + 3#64 + 1#64 = msgVA + 4#64 := by bv_omega
  have hCan0 : isIntervalCanonicalLA48 msgVA 1 = true := by simpa [hA0] using hCanK 0 (by omega)
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hImgBs
  have hB0 : stInit.mem.bytes msgVA = some (b0, .rw) :=
    (hRwC msgVA hMsgLo (by omega)).trans hd0
  have hB1 : stInit.mem.bytes (msgVA + 1#64) = some (b1, .rw) :=
    (hRwC (msgVA + 1#64) (by rw [hMsgK 1 (by omega)]; omega) (by rw [hMsgK 1 (by omega)]; omega)).trans hd1
  have hB2 : stInit.mem.bytes (msgVA + 2#64) = some (b2, .rw) :=
    (hRwC (msgVA + 2#64) (by rw [hMsgK 2 (by omega)]; omega) (by rw [hMsgK 2 (by omega)]; omega)).trans hd2
  have hB3 : stInit.mem.bytes (msgVA + 3#64) = some (b3, .rw) :=
    (hRwC (msgVA + 3#64) (by rw [hMsgK 3 (by omega)]; omega) (by rw [hMsgK 3 (by omega)]; omega)).trans hd3
  have hB4 : stInit.mem.bytes (msgVA + 4#64) = some (b4, .rw) :=
    (hRwC (msgVA + 4#64) (by rw [hMsgK 4 (by omega)]; omega) (by rw [hMsgK 4 (by omega)]; omega)).trans hd4
  have hReadMsg : s6.mem.readBytesAt msgVA 5 = some [b0, b1, b2, b3, b4] := by
    change stInit.mem.readBytesAt msgVA 5 = some [b0, b1, b2, b3, b4]
    simp only [X64Mem.readBytesAt, X64Mem.readU8, X64Mem.readBytes, X64Mem.readBytes.go,
               hA2, hA3, hA4, hCan0, hCanK 1 (by omega), hCanK 2 (by omega),
               hCanK 3 (by omega), hCanK 4 (by omega),
               Bool.not_true, Bool.false_eq_true, ↓reduceIte, hB0, hB1, hB2, hB3, hB4]
  have hExecExit : ∀ (retRax rcxClob r11Clob : Val64),
      ∃ s_exit,
        execX64ElfN witImg hw 2
          ((((({ s6 with rip := s6.rip + 2#64 }).setReg Reg64.rax retRax).setReg Reg64.rcx rcxClob).setReg Reg64.r11 r11Clob))
          = some s_exit ∧
        (elfBaseVA + witImg.codeOff ≤ s_exit.rip.toNat ∧ s_exit.rip.toNat + 2 ≤ elfBaseVA + witImg.textEnd) ∧
        checkBytesEqBT witImg.elfBT (s_exit.rip.toNat - elfBaseVA) [0x0F, 0x05] = true ∧
        s_exit.regs Reg64.rax = Val64.defined 231#64 ∧
        s_exit.regs Reg64.rdi = Val64.defined (BitVec.zeroExtend 64 (1 : UInt8).toBitVec) := by
    intro retRax rcxClob r11Clob
    let s6c : X64State := (((({ s6 with rip := s6.rip + 2#64 }).setReg Reg64.rax retRax).setReg Reg64.rcx rcxClob).setReg Reg64.r11 r11Clob)
    let s7 : X64State := { (s6c.setReg Reg64.rax (Val64.defined 231#64)) with rip := 0x400129#64 }
    let s8 : X64State := { (s7.setReg Reg64.rdi (Val64.defined 1#64)) with rip := 0x40012E#64 }
    have hS7 : stepX64ElfRaw witImg hw s6c = some s7 := by
      apply stepX64ElfRaw_wit hw s6c 0x400124#64 292 297 (.movImm32Z Reg64.rax 231#32) s7
        rfl (by decide) (by decide) rfl wit_decode_fe4 (by decide)
      unfold stepX64; dsimp only [s6c, s7]; rfl
    have hS8 : stepX64ElfRaw witImg hw s7 = some s8 := by
      apply stepX64ElfRaw_wit hw s7 0x400129#64 297 302 (.movImm32Z Reg64.rdi 1#32) s8
        rfl (by decide) (by decide) rfl wit_decode_fe5 (by decide)
      unfold stepX64; dsimp only [s7, s8]; rfl
    have hS8Rip : s8.rip = 0x40012E#64 := rfl
    exact ⟨s8, execX64ElfN_succ _ _ 1 _ _ _ hS7 (execX64ElfN_succ _ _ 0 _ _ _ hS8 rfl),
           by rw [witImg_codeOff, witImg_textEnd, hS8Rip]; decide,
           by rw [hS8Rip]; exact wit_check_sys_exit, rfl, rfl⟩
  have hS6Rip : s6.rip = 0x400122#64 := rfl
  refine HelperMachineExec.terminalTrapExec
    (by rw [witImg_codeOff, witImg_textEnd]; omega) rfl hInit.rxIntact
    (TerminalSyscallTrace.mk 6 2 s6 msgVA [b0, b1, b2, b3, b4] rfl
      hExecW (by rw [witImg_codeOff, witImg_textEnd, hS6Rip]; decide)
      (by rw [hS6Rip]; exact wit_check_sys_write) rfl rfl rfl rfl hReadMsg hExecExit rfl)

/-- Concrete `TerminalSyscallTrace` execution of grounded `rt_div_zero` (`0x400100`) -> `rt_fatal_exit` (`0x400110`)
    on ANY `StartupInitialized` state `stInit`: executes 6 concrete `stepX64` instructions to Linux
    `SYS_write(2, 0x401070 "div0\n", 5)` (verifying exact `"div0\n"` bytes in `rwConst`), then executes
    2 concrete `stepX64` instructions to Linux `SYS_exit_group(1)` for arbitrary kernel-clobbered
    `rax`, `rcx`, `r11`! -/
theorem wit_exec_div_zero (hw : CpuFeatures) (sym : String) (stInit : X64State)
    (hInit : StartupInitialized witImg witDataSpec 0x4010E0#64 hw stInit) :
    HelperMachineExec witImg hw sym 0x400100#64 { stInit with rip := 0x400100#64 }
      (.terminalTrap 1 [witTrapDiagEvt]) :=
  wit_exec_trap_stub hw sym 0x400100#64 0x401070#64 0xF69#32 0x04#32
    0x64 0x69 0x76 0x30 0x0A stInit hInit (by decide) (by decide)
    wit_decode_dz0 wit_decode_dz1 rfl rfl (by decide) (by decide) wit_img_div0_bytes

/-- Concrete `HelperMachineExec` proof for `witAllocEntryState hw 32#64` (reusable in Stage-3 witness). -/
theorem wit_exec_alloc_slow_32 (hw : CpuFeatures) :
    let st0 := witStateFor hw
    let st1 := (st0.setReg Reg64.rax (Val64.defined 0x20000000#64)).setReg Reg64.r12 (Val64.defined (0x20000000#64 + 32#64))
    witOracle.helperOutcome "rt_alloc_slow" [Val64.defined 32#64] st0 = .returning st1 [] ∧
    HelperMachineExec witImg hw "rt_alloc_slow" 0x4000D0#64 (witAllocEntryState hw 32#64) (.returning st1 []) := by
  have hAbi : lookupHelperAbi "rt_alloc_slow" = some
      { sym := "rt_alloc_slow", mayCollect := true, noReturn := false
      , requiresAlign16 := true, clobbersExtraBank := true, trapPayload := .none
      , argRegs := [Reg64.rdi], retRegs := [Reg64.rax]
      , clobberRegs := [Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.rsi, Reg64.rdi,
                        Reg64.r8, Reg64.r9, Reg64.r10, Reg64.r11, Reg64.r12, Reg64.r13] } := rfl
  have hSafe : witAllocSafe (witStateFor hw) 32#64 :=
    witAllocSafe_of_startupInit hw (witStateFor hw) (witStateFor_startupInit hw) 32#64 (by decide)
      (show (0x20000000#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat ≤ (0x28000000#64 : BitVec 64).toNat by decide)
  refine ⟨?_, wit_exec_alloc_slow hw (witStateFor hw) 32#64
    (witStateFor_regsDef hw Reg64.rsp) (witStateFor_regsDef hw Reg64.rbp) (witStateFor_regsDef hw Reg64.r12)
    _ hAbi (witAllocEntryState hw 32#64) (witAllocEntry_ready hw 32#64 _ hAbi)⟩
  dsimp only [witOracle, witHelperOutcome]
  simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
             beq_self_eq_true, val64_defined_isDefined,
             show (Val64.defined 32#64).val = 32#64 from rfl, hSafe]
  rfl

private theorem lookupHelperAbi_clause2_wit (hw : CpuFeatures) (sym : String) (abi : X64HelperAbi)
    (h : lookupHelperAbi sym = some abi) :
    (abi.mayCollect = true → abi.clobbersExtraBank = true) ∧
    (abi.noReturn = true →
      abi.trapPayload ≠ .none ∧
      ∀ args stBefore,
        ∃ diagIo,
          witOracle.helperOutcome sym args stBefore = .terminalTrap 1 diagIo ∧
          (∀ e ∈ diagIo, e.origin = .trapDiag ∧ e.fd = 2) ∧
          witOracle.applyState sym args stBefore = none ∧
          (∀ h0, ∃ res h1, witOracle.stepHelper sym args h0 = some (res, h1, diagIo))) ∧
    (abi.noReturn = false →
      (∀ args stBefore,
        match witOracle.helperOutcome sym args stBefore with
        | .returning stAfter io =>
          witOracle.applyState sym args stBefore = some (stAfter, io)
        | .terminalTrap code diagIo =>
          code = 1 ∧ (∀ e ∈ diagIo, e.origin = .trapDiag ∧ e.fd = 2) ∧
          witOracle.applyState sym args stBefore = none
        | .diverging =>
          witOracle.applyState sym args stBefore = none) ∧
      (∃ args stBefore stAfter io,
        witOracle.helperOutcome sym args stBefore = .returning stAfter io ∧
        RuntimeCallStep witImg witInfo witOracle sym args stBefore stAfter io) ∧
      (sym = "rt_alloc_slow" →
        ∀ stInit, StartupInitialized witImg witDataSpec 0x4010E0#64 hw stInit →
        ∀ sz : BitVec 64, 0 < sz.toNat → sz.toNat ≤ 65536 →
        (stInit.regs Reg64.r12).val.toNat + sz.toNat ≤ (stInit.regs Reg64.r13).val.toNat →
        ∃ stAfter io,
          witOracle.helperOutcome "rt_alloc_slow" [Val64.defined sz] stInit = .returning stAfter io ∧
          (stAfter.regs Reg64.rax).val = (stInit.regs Reg64.r12).val ∧
          (stAfter.regs Reg64.r12).val = (stInit.regs Reg64.r12).val + sz)) ∧
    (∀ args stBefore stAfter io,
      RuntimeCallStep witImg witInfo witOracle sym args stBefore stAfter io →
      abi.noReturn = false ∧
      stAfter.rip = stBefore.rip ∧
      (∀ r : Reg64, (stBefore.regs r).isDefined = true → (stAfter.regs r).isDefined = true) ∧
      (∀ r : Reg64, r ∉ abi.clobberRegs → stAfter.regs r = stBefore.regs r) ∧
      stAfter.regs Reg64.rsp = stBefore.regs Reg64.rsp ∧
      (sym = "rt_alloc_slow" → ∀ sz : BitVec 64, args = [Val64.defined sz] →
        sz.toNat ≤ 65536 → ∀ off : Nat, off < sz.toNat →
          let addr := (stAfter.regs Reg64.rax).val + BitVec.ofNat 64 off
          (∀ iv ∈ witDataSpec.rwConst, iv.containsAddr addr.toNat = false) ∧
          ¬ ((0x4010E0#64 : BitVec 64).toNat ≤ addr.toNat ∧ addr.toNat < (0x4010E0#64 : BitVec 64).toNat + 8) ∧
          (∀ bp d, IsSavedChainWord stBefore bp d →
            ¬ (bp.toNat ≤ addr.toNat ∧ addr.toNat < bp.toNat + 16)) ∧
          ¬ ((stBefore.regs Reg64.rsp).val.toNat ≤ addr.toNat ∧
             addr.toNat < (stBefore.regs Reg64.rsp).val.toNat + 16)) ∧
      (∃ (h0 : HeapModel) (res : List Val64) (h1 : HeapModel) (ρ : BitVec 64 → BitVec 64),
        witOracle.stepHelper sym args h0 = some (res, h1, io) ∧
        res.length = abi.retRegs.length ∧
        (∀ i (hi : i < abi.retRegs.length) (hri : i < res.length),
          ValRel ρ (stAfter.regs (abi.retRegs[i]'hi)) (res[i]'hri)) ∧
        (abi.mayCollect = false → ρ = id))) ∧
    (∃ entryVA,
      witStubEntry sym = some entryVA ∧
      elfBaseVA + witImg.codeOff ≤ entryVA.toNat ∧
      entryVA.toNat < elfBaseVA + witImg.textEnd ∧
      (abi.noReturn = true →
        ∀ args stInit, StartupInitialized witImg witDataSpec 0x4010E0#64 hw stInit →
          ∃ diagIo,
            witOracle.helperOutcome sym args stInit = .terminalTrap 1 diagIo ∧
            HelperMachineExec witImg hw sym entryVA { stInit with rip := entryVA } (.terminalTrap 1 diagIo)) ∧
      (abi.noReturn = false →
        (∀ args stBefore stAfter io s_entry,
          RuntimeCallStep witImg witInfo witOracle sym args stBefore stAfter io →
          CallFrameReady witImg stBefore stBefore.rip args entryVA abi s_entry →
          HelperMachineExec witImg hw sym entryVA s_entry (.returning stAfter io)) ∧
        (∃ args stBefore stAfter io s_entry,
          witOracle.helperOutcome sym args stBefore = .returning stAfter io ∧
          RuntimeCallStep witImg witInfo witOracle sym args stBefore stAfter io ∧
          CallFrameReady witImg stBefore stBefore.rip args entryVA abi s_entry ∧
          HelperMachineExec witImg hw sym entryVA s_entry (.returning stAfter io)) ∧
        (sym = "rt_alloc_slow" →
          ∀ stInit, StartupInitialized witImg witDataSpec 0x4010E0#64 hw stInit →
          ∀ sz : BitVec 64, 0 < sz.toNat → sz.toNat ≤ 65536 →
          (stInit.regs Reg64.r12).val.toNat + sz.toNat ≤ (stInit.regs Reg64.r13).val.toNat →
          ∀ s_entry, CallFrameReady witImg stInit stInit.rip [Val64.defined sz] entryVA abi s_entry →
          ∃ stAfter io,
            witOracle.helperOutcome "rt_alloc_slow" [Val64.defined sz] stInit = .returning stAfter io ∧
            HelperMachineExec witImg hw "rt_alloc_slow" entryVA s_entry (.returning stAfter io)))) := by
  have hBase : (abi.mayCollect = true → abi.clobbersExtraBank = true) ∧
               (abi.noReturn = true → abi.trapPayload ≠ .none) ∧
               (abi.noReturn = false → sym = "rt_x64_wr_slow" ∨ sym = "rt_alloc_slow" ∨ sym = "rt_gc_entry") := by
    unfold lookupHelperAbi at h
    split at h <;> cases h <;> simp
  refine ⟨hBase.1, ?_, ?_, ?_, ?_⟩
  · intro hNR
    refine ⟨hBase.2.1 hNR, fun args stBefore => ?_⟩
    have hNeWr : (sym == "rt_x64_wr_slow") = false := by
      apply beq_false_of_ne; intro hEq; subst hEq; unfold lookupHelperAbi at h; cases h; cases hNR
    have hNeAlloc : (sym == "rt_alloc_slow") = false := by
      apply beq_false_of_ne; intro hEq; subst hEq; unfold lookupHelperAbi at h; cases h; cases hNR
    have hNeGc : (sym == "rt_gc_entry") = false := by
      apply beq_false_of_ne; intro hEq; subst hEq; unfold lookupHelperAbi at h; cases h; cases hNR
    refine ⟨[witTrapDiagEvtFor sym], ?_, ?_, ?_, fun h0 => ⟨[], h0, ?_⟩⟩
    · dsimp only [witOracle, witHelperOutcome]
      simp [hNeWr, hNeAlloc, hNeGc, h, hNR]
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩
    · dsimp only [witOracle, witHelperOutcome]
      simp [hNeWr, hNeAlloc, hNeGc, h, hNR]
    · dsimp only [witOracle]
      simp [hNeWr, hNeAlloc, hNeGc, h, hNR]
  · intro hRet
    have hRetCases := hBase.2.2 hRet
    refine ⟨?_, ?_, ?_⟩
    · intro args stBefore
      dsimp only [witOracle]
      cases hOut : witHelperOutcome sym args stBefore with
      | returning stA io => rfl
      | terminalTrap code diagIo =>
        exfalso
        unfold witHelperOutcome at hOut
        rcases hRetCases with rfl | rfl | rfl
        · simp at hOut
        · simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                     beq_self_eq_true] at hOut
          cases args with
          | nil => cases hOut
          | cons v vs =>
            cases vs with
            | cons _ _ => cases hOut
            | nil =>
              dsimp only at hOut
              cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut
              · cases hOut
              · by_cases hs : witAllocSafe stBefore v.val
                · simp only [hs, ↓reduceIte] at hOut; cases hOut
                · simp only [hs, ↓reduceIte] at hOut; cases hOut
        · simp at hOut
      | diverging => rfl
    · rcases hRetCases with rfl | rfl | rfl
      · refine ⟨[Val64.defined 1#64], witStateFor hw, (witStateFor hw).setReg Reg64.r10 (Val64.defined 0#64), [], rfl,
                ⟨by decide, by decide, by decide, rfl⟩⟩
      · have hSafe : witAllocSafe (witStateFor hw) 32#64 :=
          witAllocSafe_of_startupInit hw (witStateFor hw) (witStateFor_startupInit hw) 32#64 (by decide)
            (show (0x20000000#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat ≤ (0x28000000#64 : BitVec 64).toNat by decide)
        let stAfter := ((witStateFor hw).setReg Reg64.rax (Val64.defined 0x20000000#64)).setReg Reg64.r12 (Val64.defined (0x20000000#64 + 32#64))
        have hOutEq : witHelperOutcome "rt_alloc_slow" [Val64.defined 32#64] (witStateFor hw) = .returning stAfter [] := by
          unfold witHelperOutcome
          simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                     beq_self_eq_true, val64_defined_isDefined,
                     show (Val64.defined 32#64).val = 32#64 from rfl, hSafe]
          rfl
        refine ⟨[Val64.defined 32#64], witStateFor hw, stAfter, [], hOutEq,
                ⟨by decide, by decide, by decide, ?_⟩⟩
        dsimp only [witOracle]; rw [hOutEq]
      · refine ⟨[Val64.defined 0#64], witStateFor hw, (witStateFor hw).setReg Reg64.rax (Val64.defined 0#64), [], rfl,
                ⟨by decide, by decide, by decide, rfl⟩⟩
    · intro hSym stInit hInit sz _ hSzLe hFits
      subst hSym
      have hSafe := witAllocSafe_of_startupInit hw stInit hInit sz hSzLe hFits
      let hp := (stInit.regs Reg64.r12).val
      let stAfter := (stInit.setReg Reg64.rax (Val64.defined hp)).setReg Reg64.r12 (Val64.defined (hp + sz))
      have hOutEq : witHelperOutcome "rt_alloc_slow" [Val64.defined sz] stInit = .returning stAfter [] := by
        unfold witHelperOutcome
        simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                   beq_self_eq_true, val64_defined_isDefined,
                   show (Val64.defined sz).val = sz from rfl, hSafe]
        rfl
      exact ⟨stAfter, [], hOutEq, rfl, rfl⟩
  · intro args stBefore stAfter io hStep
    obtain ⟨_, _, _, hApp⟩ := hStep
    dsimp only [witOracle] at hApp
    cases hOut : witHelperOutcome sym args stBefore with
    | terminalTrap _ _ => rw [hOut] at hApp; cases hApp
    | diverging => rw [hOut] at hApp; cases hApp
    | returning stA ioA =>
      rw [hOut] at hApp; cases hApp
      unfold witHelperOutcome at hOut
      by_cases hWr : (sym == "rt_x64_wr_slow") = true
      · simp only [hWr, ↓reduceIte] at hOut
        have hSymEq : sym = "rt_x64_wr_slow" := beq_iff_eq.mp hWr
        subst hSymEq; cases hOut
        have hA0 := h; unfold lookupHelperAbi at hA0; cases hA0
        refine ⟨rfl, rfl, ?_, ?_, ?_, (fun hc => absurd hc (by decide)), ?_⟩
        · intro r hr; dsimp only [X64State.setReg]; split
          · exact val64_defined_isDefined _
          · exact hr
        · intro r hNotIn
          have hNe10 : r ≠ Reg64.r10 := fun hEq => hNotIn (by simp [hEq])
          simp [X64State.setReg, hNe10]
        · rfl
        · refine ⟨(fun _ => none), [Val64.defined 0#64], (fun _ => none), id, rfl, rfl, ?_, fun _ => rfl⟩
          intro i hi hri
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact ⟨val64_defined_isDefined _, val64_defined_isDefined _, rfl, rfl, rfl⟩
      · have hWrF : (sym == "rt_x64_wr_slow") = false := Bool.eq_false_iff.mpr hWr
        simp only [hWrF, Bool.false_eq_true, ↓reduceIte] at hOut
        by_cases hAl : (sym == "rt_alloc_slow") = true
        · simp only [hAl, ↓reduceIte] at hOut
          have hSymEq : sym = "rt_alloc_slow" := beq_iff_eq.mp hAl
          subst hSymEq
          have hA0 := h; unfold lookupHelperAbi at hA0; cases hA0
          cases args with
          | nil => cases hOut
          | cons v vs =>
            cases vs with
            | cons _ _ => cases hOut
            | nil =>
              dsimp only at hOut
              cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut
              · cases hOut
              · by_cases hSafe : witAllocSafe stBefore v.val
                · simp only [hSafe, ↓reduceIte] at hOut
                  cases hOut
                  let hp := (stBefore.regs Reg64.r12).val
                  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
                  · intro r hr; dsimp only [X64State.setReg]
                    split
                    · exact val64_defined_isDefined _
                    · split
                      · exact val64_defined_isDefined _
                      · exact hr
                  · intro r hNotIn
                    have hNe12 : r ≠ Reg64.r12 := fun hEq => hNotIn (by simp [hEq])
                    have hNeAx : r ≠ Reg64.rax := fun hEq => hNotIn (by simp [hEq])
                    simp [X64State.setReg, hNe12, hNeAx]
                  · rfl
                  · intro _ sz hArgs _ off hoff
                    injection hArgs with hvEq
                    have hSzEq : sz = v.val := by rw [hvEq]; rfl
                    subst hSzEq
                    exact hSafe.2.2.2.2 off hoff
                  · let h0 : HeapModel := fun p => if p == 0#64 then some (.vecObj hp.toNat) else none
                    have hStepEq : witOracle.stepHelper "rt_alloc_slow" [v] h0 = some ([Val64.defined (BitVec.ofNat 64 hp.toNat)], h0, []) := by
                      dsimp only [witOracle, h0]; rfl
                    refine ⟨h0, [Val64.defined (BitVec.ofNat 64 hp.toNat)], h0, id, hStepEq, rfl, ?_, fun hc => nomatch hc⟩
                    intro i hi hri
                    have hi0 : i = 0 := by simp at hi; omega
                    subst hi0
                    change ValRel id (Val64.defined hp) (Val64.defined (BitVec.ofNat 64 hp.toNat))
                    rw [BitVec.ofNat_toNat]
                    unfold ValRel; refine ⟨val64_defined_isDefined _, val64_defined_isDefined _, rfl, rfl, ?_⟩
                    split <;> rfl
                · simp only [hSafe, ↓reduceIte] at hOut; cases hOut
        · have hAlF : (sym == "rt_alloc_slow") = false := Bool.eq_false_iff.mpr hAl
          simp only [hAlF, Bool.false_eq_true, ↓reduceIte] at hOut
          by_cases hGc : (sym == "rt_gc_entry") = true
          · simp only [hGc, ↓reduceIte] at hOut
            have hSymEq : sym = "rt_gc_entry" := beq_iff_eq.mp hGc
            subst hSymEq; cases hOut
            have hA0 := h; unfold lookupHelperAbi at hA0; cases hA0
            refine ⟨rfl, rfl, ?_, ?_, ?_, (fun hc => absurd hc (by decide)), ?_⟩
            · intro r hr; dsimp only [X64State.setReg]; split
              · exact val64_defined_isDefined _
              · exact hr
            · intro r hNotIn
              have hNeAx : r ≠ Reg64.rax := fun hEq => hNotIn (by simp [hEq])
              simp [X64State.setReg, hNeAx]
            · rfl
            · refine ⟨(fun _ => none), [Val64.defined 0#64], (fun _ => none), id, rfl, rfl, ?_, fun hc => nomatch hc⟩
              intro i hi hri
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              exact ⟨val64_defined_isDefined _, val64_defined_isDefined _, rfl, rfl, rfl⟩
          · have hGcF : (sym == "rt_gc_entry") = false := Bool.eq_false_iff.mpr hGc
            simp only [hGcF, Bool.false_eq_true, ↓reduceIte, h] at hOut
            cases hNR : abi.noReturn <;> simp [hNR] at hOut
  · -- 5th conjunct (GPT-A #1 + Claude M-3): concrete `HelperMachineExec` witness bound to `witStubEntry sym`
    cases hNR : abi.noReturn with
    | true =>
      unfold lookupHelperAbi at h
      split at h <;> cases h <;> (try cases hNR)
      · refine ⟨0x400100#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_div_zero"], rfl, wit_exec_div_zero hw "rt_div_zero" stInit hInit⟩
      · refine ⟨0x400200#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_prim_oob"], rfl,
          wit_exec_trap_stub hw "rt_prim_oob" 0x400200#64 0x401080#64 0xE79#32 0xFFFFFF04#32
            0x6F 0x6F 0x62 0x30 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t1_0 wit_decode_t1_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400210#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_prim_oob_val"], rfl,
          wit_exec_trap_stub hw "rt_prim_oob_val" 0x400210#64 0x401085#64 0xE6E#32 0xFFFFFEF4#32
            0x6F 0x6F 0x62 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t2_0 wit_decode_t2_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400220#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_pair"], rfl,
          wit_exec_trap_stub hw "rt_err_pair" 0x400220#64 0x40108A#64 0xE63#32 0xFFFFFEE4#32
            0x70 0x61 0x72 0x30 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t3_0 wit_decode_t3_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400230#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_pair_val"], rfl,
          wit_exec_trap_stub hw "rt_err_pair_val" 0x400230#64 0x40108F#64 0xE58#32 0xFFFFFED4#32
            0x70 0x61 0x72 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t4_0 wit_decode_t4_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400240#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_type"], rfl,
          wit_exec_trap_stub hw "rt_err_type" 0x400240#64 0x401094#64 0xE4D#32 0xFFFFFEC4#32
            0x74 0x79 0x70 0x30 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t5_0 wit_decode_t5_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400250#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_type_val"], rfl,
          wit_exec_trap_stub hw "rt_err_type_val" 0x400250#64 0x401099#64 0xE42#32 0xFFFFFEB4#32
            0x74 0x79 0x70 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t6_0 wit_decode_t6_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400260#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_not_str_val"], rfl,
          wit_exec_trap_stub hw "rt_err_not_str_val" 0x400260#64 0x40109E#64 0xE37#32 0xFFFFFEA4#32
            0x73 0x74 0x72 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t7_0 wit_decode_t7_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400270#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_not_num_val"], rfl,
          wit_exec_trap_stub hw "rt_err_not_num_val" 0x400270#64 0x4010A3#64 0xE2C#32 0xFFFFFE94#32
            0x6E 0x75 0x6D 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t8_0 wit_decode_t8_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400280#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_str_big_val"], rfl,
          wit_exec_trap_stub hw "rt_err_str_big_val" 0x400280#64 0x4010A8#64 0xE21#32 0xFFFFFE84#32
            0x62 0x69 0x67 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t9_0 wit_decode_t9_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x400290#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_sb_stack_err"], rfl,
          wit_exec_trap_stub hw "rt_sb_stack_err" 0x400290#64 0x4010AD#64 0xE16#32 0xFFFFFE74#32
            0x73 0x74 0x6B 0x30 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t10_0 wit_decode_t10_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
      · refine ⟨0x4002A0#64, rfl, by decide, by decide, ?_, fun hF => nomatch hF⟩
        intro _ args stInit hInit
        exact ⟨[witTrapDiagEvtFor "rt_err_i64_val"], rfl,
          wit_exec_trap_stub hw "rt_err_i64_val" 0x4002A0#64 0x4010B2#64 0xE0B#32 0xFFFFFE64#32
            0x69 0x36 0x34 0x31 0x0A stInit hInit (by decide) (by decide)
            wit_decode_t11_0 wit_decode_t11_1 rfl rfl (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
    | false =>
      rcases hBase.2.2 hNR with rfl | rfl | rfl
      · refine ⟨0x4000C8#64, rfl, by decide, by decide, (fun hT => nomatch hT), ?_⟩
        intro _
        obtain ⟨hReady, hExec⟩ := wit_exec_wr_slow hw abi h
        refine ⟨?_, ⟨[Val64.defined 1#64], witStateFor hw, (witStateFor hw).setReg Reg64.r10 (Val64.defined 0#64),
                 [], witWrSlowEntryState hw, rfl, ⟨by decide, by decide, by decide, rfl⟩, hReady, hExec⟩,
                fun hc => absurd hc (by decide)⟩
        · intro args stBefore stAfter io s_entry hStep hRdy
          obtain ⟨_, _, _, hApp⟩ := hStep
          dsimp only [witOracle, witHelperOutcome] at hApp
          cases hApp
          exact wit_exec_wr_slow_gen hw stBefore args abi h s_entry hRdy
      · refine ⟨0x4000D0#64, rfl, by decide, by decide, (fun hT => nomatch hT), ?_⟩
        intro _
        refine ⟨?_, ?_, ?_⟩
        · intro args stBefore stAfter io s_entry hStep hRdy
          obtain ⟨_, _, _, hApp⟩ := hStep
          dsimp only [witOracle] at hApp
          cases hOut : witHelperOutcome "rt_alloc_slow" args stBefore with
          | terminalTrap _ _ => rw [hOut] at hApp; cases hApp
          | diverging => rw [hOut] at hApp; cases hApp
          | returning stA ioA =>
            rw [hOut] at hApp; cases hApp
            unfold witHelperOutcome at hOut
            simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                       beq_self_eq_true] at hOut
            cases args with
            | nil => cases hOut
            | cons v vs =>
              cases vs with
              | cons _ _ => cases hOut
              | nil =>
                dsimp only at hOut
                cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut
                · cases hOut
                · by_cases hSafe : witAllocSafe stBefore v.val
                  · simp only [hSafe, ↓reduceIte] at hOut; cases hOut
                    have hVEq : v = Val64.defined v.val := by
                      cases v with
                      | mk val dm =>
                        unfold Val64.isDefined at hv
                        have hDm : dm = BitVec.allOnes 64 := beq_iff_eq.mp hv
                        subst hDm; rfl
                    rw [hVEq] at hRdy
                    exact wit_exec_alloc_slow hw stBefore v.val hRdy.rspDef hRdy.rbpDef hSafe.1 abi h s_entry hRdy
                  · simp only [hSafe, ↓reduceIte] at hOut; cases hOut
        · have hSafe : witAllocSafe (witStateFor hw) 32#64 :=
            witAllocSafe_of_startupInit hw (witStateFor hw) (witStateFor_startupInit hw) 32#64 (by decide)
              (show (0x20000000#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat ≤ (0x28000000#64 : BitVec 64).toNat by decide)
          let stAfter := ((witStateFor hw).setReg Reg64.rax (Val64.defined 0x20000000#64)).setReg Reg64.r12 (Val64.defined (0x20000000#64 + 32#64))
          have hOutEq : witHelperOutcome "rt_alloc_slow" [Val64.defined 32#64] (witStateFor hw) = .returning stAfter [] := by
            unfold witHelperOutcome
            simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                       beq_self_eq_true, val64_defined_isDefined,
                       show (Val64.defined 32#64).val = 32#64 from rfl, hSafe]
            rfl
          have hReady := witAllocEntry_ready hw 32#64 abi h
          have hExec := wit_exec_alloc_slow hw (witStateFor hw) 32#64
            (witStateFor_regsDef hw Reg64.rsp) (witStateFor_regsDef hw Reg64.rbp) (witStateFor_regsDef hw Reg64.r12)
            abi h (witAllocEntryState hw 32#64) hReady
          exact ⟨[Val64.defined 32#64], witStateFor hw, stAfter, [], witAllocEntryState hw 32#64,
                 hOutEq, ⟨by decide, by decide, by decide, by dsimp only [witOracle]; rw [hOutEq]⟩, hReady, hExec⟩
        · intro _ stInit hInit sz _ hSzLe hFits s_entry hReady
          have hSafe := witAllocSafe_of_startupInit hw stInit hInit sz hSzLe hFits
          let hp := (stInit.regs Reg64.r12).val
          let stAfter := (stInit.setReg Reg64.rax (Val64.defined hp)).setReg Reg64.r12 (Val64.defined (hp + sz))
          have hOutEq : witHelperOutcome "rt_alloc_slow" [Val64.defined sz] stInit = .returning stAfter [] := by
            unfold witHelperOutcome
            simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                       beq_self_eq_true, val64_defined_isDefined,
                       show (Val64.defined sz).val = sz from rfl, hSafe]
            rfl
          have hExec := wit_exec_alloc_slow hw stInit sz
            (hInit.regsDef Reg64.rsp) (hInit.regsDef Reg64.rbp) (hInit.regsDef Reg64.r12)
            abi h s_entry hReady
          exact ⟨stAfter, [], hOutEq, hExec⟩
      · refine ⟨0x4000E4#64, rfl, by decide, by decide, (fun hT => nomatch hT), ?_⟩
        intro _
        obtain ⟨hReady, hExec⟩ := wit_exec_gc_entry hw abi h
        refine ⟨?_, ⟨[Val64.defined 0#64], witStateFor hw, (witStateFor hw).setReg Reg64.rax (Val64.defined 0#64),
                 [], witGcEntryState hw, rfl, ⟨by decide, by decide, by decide, rfl⟩, hReady, hExec⟩,
                fun hc => absurd hc (by decide)⟩
        · intro args stBefore stAfter io s_entry hStep hRdy
          obtain ⟨_, _, _, hApp⟩ := hStep
          dsimp only [witOracle, witHelperOutcome] at hApp
          cases hApp
          exact wit_exec_gc_entry_gen hw stBefore args abi h s_entry hRdy

private theorem witOracle_applyState_mem_eq (sym : String) (args : List Val64)
    (stB stA : X64State) (io : List RawWriteEvent)
    (hApp : witOracle.applyState sym args stB = some (stA, io)) :
    stA.mem = stB.mem ∧
    (sym = "rt_x64_wr_slow" ∨ sym = "rt_alloc_slow" ∨ sym = "rt_gc_entry") := by
  dsimp only [witOracle] at hApp
  cases hOut : witHelperOutcome sym args stB with
  | terminalTrap _ _ => rw [hOut] at hApp; cases hApp
  | diverging => rw [hOut] at hApp; cases hApp
  | returning s io' =>
    rw [hOut] at hApp; cases hApp
    unfold witHelperOutcome at hOut
    by_cases h1 : (sym == "rt_x64_wr_slow") = true
    · simp only [h1, ↓reduceIte] at hOut; cases hOut; exact ⟨rfl, Or.inl (beq_iff_eq.mp h1)⟩
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hOut
      by_cases h2 : (sym == "rt_alloc_slow") = true
      · simp only [h2, ↓reduceIte] at hOut
        cases args with
        | nil => cases hOut
        | cons v vs =>
          cases vs with
          | cons _ _ => cases hOut
          | nil =>
            dsimp only at hOut
            cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut
            · cases hOut
            · by_cases hs : witAllocSafe stB v.val
              · simp only [hs, ↓reduceIte] at hOut; cases hOut; exact ⟨rfl, Or.inr (Or.inl (beq_iff_eq.mp h2))⟩
              · simp only [hs, ↓reduceIte] at hOut; cases hOut
      · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hOut
        by_cases h3 : (sym == "rt_gc_entry") = true
        · simp only [h3, ↓reduceIte] at hOut; cases hOut; exact ⟨rfl, Or.inr (Or.inr (beq_iff_eq.mp h3))⟩
        · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at hOut
          cases hL : lookupHelperAbi sym with
          | none => rw [hL] at hOut; cases hOut
          | some abi => rw [hL] at hOut; dsimp only at hOut; cases hNR : abi.noReturn <;> simp [hNR] at hOut

/-- Reusable concrete `X64RuntimeContract` witness on `witImg` for arbitrary `hw : CpuFeatures`
    (including non-BMI2 `x86_64_v1_base`), directly reused by `X64RuntimeContract_satisfiable_stage3`. -/
theorem witRuntimeContract_holds (hw : CpuFeatures) :
    X64RuntimeContract witImg witInfo witDataSpec none witRouteTable 0x4010E0#64 witStubEntry hw witOracle witPremises := by
  refine
    { marshallingOk               := trivial
    , ioWritesOk                  := trivial
    , postludeTrapOk              := trivial
    , staticDataValid             := by decide
    , exportsValid                := by decide
    , btbl2Valid                  := by decide
    , coverageNonempty            := rfl
    , bmi2DetectSound             := ?_
    , runtimePreservesBmi2Flag    := ?_
    , runtimePreservesJitZero     := ?_
    , runtimePreservesRx          := ?_
    , runtimePreservesRwConst     := ?_
    , runtimePreservesUnmapped    := ?_
    , runtimePreservesFrameChain  := ?_
    , runtimePreservesCalleeSaved := ?_
    , runtimePreservesStateEq     := ?_
    , runtimeNoneCompat           := ?_
    , clause1StartupTransfer      := ?_
    , clause2HelperSim            := lookupHelperAbi_clause2_wit hw }
  · intro st v hInit hRead hNe
    have hWord := hInit.bmi2WordSet
    rw [hWord] at hRead
    injection hRead with hEq
    cases hB : hw.hasBmi2
    · rw [hB] at hEq; simp at hEq; exact absurd hEq.symm hNe
    · rfl
  · intro sym args stB stA io hStep
    obtain ⟨hMem, _⟩ := witOracle_applyState_mem_eq sym args stB stA io hStep.2.2.2
    rw [hMem]; exact ⟨rfl, rfl⟩
  · intro sym args stB stA io hStep h296 h304
    obtain ⟨hMem, _⟩ := witOracle_applyState_mem_eq sym args stB stA io hStep.2.2.2
    rw [hMem]; exact ⟨h296, h304, rfl⟩
  · intro sym args stB stA io hStep a _ _
    obtain ⟨hMem, _⟩ := witOracle_applyState_mem_eq sym args stB stA io hStep.2.2.2
    rw [hMem]
  · intro sym args stB stA io hStep iv _ a _
    obtain ⟨hMem, _⟩ := witOracle_applyState_mem_eq sym args stB stA io hStep.2.2.2
    rw [hMem]
  · intro sym args stB stA io hStep a ha
    obtain ⟨hMem, _⟩ := witOracle_applyState_mem_eq sym args stB stA io hStep.2.2.2
    rw [hMem]; exact ha
  · intro sym abi args stB stA io _ hStep
    obtain ⟨hMem, _⟩ := witOracle_applyState_mem_eq sym args stB stA io hStep.2.2.2
    rw [hMem]; exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  · intro sym abi args stB stA io hAbi hStep r hr
    obtain ⟨_, _, _, hApp⟩ := hStep
    dsimp only [witOracle] at hApp
    cases hOut : witHelperOutcome sym args stB with
    | terminalTrap _ _ => rw [hOut] at hApp; cases hApp
    | diverging => rw [hOut] at hApp; cases hApp
    | returning s io' =>
      rw [hOut] at hApp; cases hApp
      unfold witHelperOutcome at hOut
      by_cases h1 : (sym == "rt_x64_wr_slow") = true
      · simp only [h1, ↓reduceIte] at hOut; cases hOut
        have hNe10 : r ≠ Reg64.r10 := by
          rcases hr with hA | ⟨_, hB⟩
          · revert hA; revert r; decide
          · revert hB; revert r; decide
        simp [X64State.setReg, hNe10]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hOut
        by_cases h2 : (sym == "rt_alloc_slow") = true
        · simp only [h2, ↓reduceIte] at hOut
          have hSymEq : sym = "rt_alloc_slow" := beq_iff_eq.mp h2
          subst hSymEq
          have hCol : abi.mayCollect = true := by unfold lookupHelperAbi at hAbi; cases hAbi; rfl
          have hCallP : isCallPreservedCallee r = true := by
            rcases hr with hA | ⟨hF, _⟩
            · exact hA
            · rw [hCol] at hF; cases hF
          have hNe12 : r ≠ Reg64.r12 := fun hEq => by rw [hEq] at hCallP; cases hCallP
          have hNeAx : r ≠ Reg64.rax := fun hEq => by rw [hEq] at hCallP; cases hCallP
          cases args with
          | nil => cases hOut
          | cons v vs =>
            cases vs with
            | cons _ _ => cases hOut
            | nil =>
              dsimp only at hOut
              cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut
              · cases hOut
              · by_cases hs : witAllocSafe stB v.val
                · simp only [hs, ↓reduceIte] at hOut; cases hOut; simp [X64State.setReg, hNe12, hNeAx]
                · simp only [hs, ↓reduceIte] at hOut; cases hOut
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hOut
          by_cases h3 : (sym == "rt_gc_entry") = true
          · simp only [h3, ↓reduceIte] at hOut; cases hOut
            have hNeAx : r ≠ Reg64.rax := by
              rcases hr with hA | ⟨_, hB⟩
              · revert hA; revert r; decide
              · revert hB; revert r; decide
            simp [X64State.setReg, hNeAx]
          · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte, hAbi] at hOut
            cases hNR : abi.noReturn <;> simp [hNR] at hOut
  · intro sym args s1 s2 s1' io hStep hEq
    obtain ⟨hDisj, hExp, hAbi, hApp⟩ := hStep
    dsimp only [witOracle] at hApp
    cases hOut : witHelperOutcome sym args s1 with
    | terminalTrap _ _ => rw [hOut] at hApp; cases hApp
    | diverging => rw [hOut] at hApp; cases hApp
    | returning s io' =>
      rw [hOut] at hApp; cases hApp
      unfold witHelperOutcome at hOut
      by_cases h1 : (sym == "rt_x64_wr_slow") = true
      · simp only [h1, ↓reduceIte] at hOut; cases hOut
        have hS2 : witHelperOutcome sym args s2 = .returning (s2.setReg Reg64.r10 (Val64.defined 0#64)) [] := by
          unfold witHelperOutcome; simp [h1]
        refine ⟨s2.setReg Reg64.r10 (Val64.defined 0#64),
          ⟨hDisj, hExp, hAbi, by dsimp only [witOracle]; rw [hS2]⟩, ?_⟩
        refine ⟨hEq.1, hEq.2.1, ?_, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1,
                hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.2⟩
        intro r hr; dsimp only [X64State.setReg]; split
        · rfl
        · exact hEq.2.2.1 r hr
      · have h1F : (sym == "rt_x64_wr_slow") = false := Bool.eq_false_iff.mpr h1
        simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hOut
        by_cases h2 : (sym == "rt_alloc_slow") = true
        · simp only [h2, ↓reduceIte] at hOut
          cases args with
          | nil => cases hOut
          | cons v vs =>
            cases vs with
            | cons _ _ => cases hOut
            | nil =>
              dsimp only at hOut
              cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut
              · cases hOut
              · by_cases hSafe1 : witAllocSafe s1 v.val
                · simp only [hSafe1, ↓reduceIte] at hOut; cases hOut
                  have hSafe2 : witAllocSafe s2 v.val := (witAllocSafe_congr v.val hEq).mp hSafe1
                  have hR12Eq : s1.regs Reg64.r12 = s2.regs Reg64.r12 := hEq.2.2.1 Reg64.r12 (by decide)
                  let hp1 := (s1.regs Reg64.r12).val
                  let hp2 := (s2.regs Reg64.r12).val
                  have hHpEq : hp1 = hp2 := congrArg Val64.val hR12Eq
                  let s2' := (s2.setReg Reg64.rax (Val64.defined hp2)).setReg Reg64.r12 (Val64.defined (hp2 + v.val))
                  have hS2 : witHelperOutcome sym [v] s2 = .returning s2' [] := by
                    unfold witHelperOutcome; simp only [h1F, Bool.false_eq_true, ↓reduceIte, h2, hv, hSafe2]; rfl
                  refine ⟨s2', ⟨hDisj, hExp, hAbi, by dsimp only [witOracle]; rw [hS2]⟩, ?_⟩
                  refine ⟨hEq.1, hEq.2.1, ?_, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1,
                          hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.2⟩
                  intro r hr; dsimp only [s2', X64State.setReg]
                  split
                  · rw [congrArg Val64.val hR12Eq]
                  · split
                    · rw [congrArg Val64.val hR12Eq]
                    · exact hEq.2.2.1 r hr
                · simp only [hSafe1, ↓reduceIte] at hOut; cases hOut
        · have h2F : (sym == "rt_alloc_slow") = false := Bool.eq_false_iff.mpr h2
          simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hOut
          by_cases h3 : (sym == "rt_gc_entry") = true
          · simp only [h3, ↓reduceIte] at hOut; cases hOut
            have hS2 : witHelperOutcome sym args s2 = .returning (s2.setReg Reg64.rax (Val64.defined 0#64)) [] := by
              unfold witHelperOutcome; simp [h1F, h2F, h3]
            refine ⟨s2.setReg Reg64.rax (Val64.defined 0#64),
              ⟨hDisj, hExp, hAbi, by dsimp only [witOracle]; rw [hS2]⟩, ?_⟩
            refine ⟨hEq.1, hEq.2.1, ?_, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1,
                    hEq.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.2⟩
            intro r hr; dsimp only [X64State.setReg]; split
            · rfl
            · exact hEq.2.2.1 r hr
          · have h3F : (sym == "rt_gc_entry") = false := Bool.eq_false_iff.mpr h3
            simp only [h3F, Bool.false_eq_true, ↓reduceIte] at hOut
            cases hL : lookupHelperAbi sym with
            | none => rw [hL] at hOut; cases hOut
            | some abi => rw [hL] at hOut; dsimp only at hOut; cases hNR : abi.noReturn <;> simp [hNR] at hOut
  · intro sym args s1 s2 hEq hNone
    dsimp only [witOracle] at hNone ⊢
    cases hOut1 : witHelperOutcome sym args s1 with
    | returning s io => rw [hOut1] at hNone; cases hNone
    | terminalTrap _ _ =>
      unfold witHelperOutcome at hOut1 ⊢
      by_cases h1 : (sym == "rt_x64_wr_slow") = true
      · simp [h1] at hOut1
      · have h1F : (sym == "rt_x64_wr_slow") = false := Bool.eq_false_iff.mpr h1
        simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
        by_cases h2 : (sym == "rt_alloc_slow") = true
        · simp only [h2, ↓reduceIte] at hOut1
          cases args with
          | nil => cases hOut1
          | cons v vs =>
            cases vs with
            | cons _ _ => cases hOut1
            | nil =>
              dsimp only at hOut1
              cases hv : v.isDefined <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut1
              · cases hOut1
              · by_cases hs : witAllocSafe s1 v.val
                · simp only [hs, ↓reduceIte] at hOut1; cases hOut1
                · simp only [hs, ↓reduceIte] at hOut1; cases hOut1
        · have h2F : (sym == "rt_alloc_slow") = false := Bool.eq_false_iff.mpr h2
          simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
          by_cases h3 : (sym == "rt_gc_entry") = true
          · simp [h3] at hOut1
          · have h3F : (sym == "rt_gc_entry") = false := Bool.eq_false_iff.mpr h3
            simp only [h3F, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
            cases hL : lookupHelperAbi sym with
            | none => simp [hL] at hOut1
            | some abi =>
              rw [hL] at hOut1; dsimp only at hOut1 ⊢
              cases hNR : abi.noReturn with
              | false => simp only [hNR, Bool.false_eq_true, ↓reduceIte] at hOut1; cases hOut1
              | true => simp only [hNR, ↓reduceIte] at hOut1 ⊢
    | diverging =>
      unfold witHelperOutcome at hOut1 ⊢
      by_cases h1 : (sym == "rt_x64_wr_slow") = true
      · simp [h1] at hOut1
      · have h1F : (sym == "rt_x64_wr_slow") = false := Bool.eq_false_iff.mpr h1
        simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
        by_cases h2 : (sym == "rt_alloc_slow") = true
        · simp only [h2, ↓reduceIte] at hOut1 ⊢
          cases args with
          | nil => rfl
          | cons v vs =>
            cases vs with
            | cons _ _ => rfl
            | nil =>
              dsimp only at hOut1 ⊢
              cases hv : v.isDefined with
              | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
              | true =>
                simp only [hv, ↓reduceIte] at hOut1 ⊢
                by_cases hSafe1 : witAllocSafe s1 v.val
                · simp only [hSafe1, ↓reduceIte] at hOut1; cases hOut1
                · have hNotSafe2 : ¬ witAllocSafe s2 v.val := fun h2 => hSafe1 ((witAllocSafe_congr v.val hEq).mpr h2)
                  simp only [hNotSafe2, ↓reduceIte]
        · have h2F : (sym == "rt_alloc_slow") = false := Bool.eq_false_iff.mpr h2
          simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
          by_cases h3 : (sym == "rt_gc_entry") = true
          · simp [h3] at hOut1
          · have h3F : (sym == "rt_gc_entry") = false := Bool.eq_false_iff.mpr h3
            simp only [h3F, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
            cases hL : lookupHelperAbi sym with
            | none => rfl
            | some abi =>
              rw [hL] at hOut1; dsimp only at hOut1 ⊢
              cases hNR : abi.noReturn with
              | false => simp only [hNR, Bool.false_eq_true, ↓reduceIte] at hOut1 ⊢
              | true => simp only [hNR, ↓reduceIte] at hOut1; cases hOut1
  · intro argv route hInv
    refine ⟨hInv.1, 0x4000C0#64, witStateFor hw, ?_, witStateFor_startupInit hw, rfl,
            fun r _ => witStateFor_regsDef hw r⟩
    cases route with
    | routeA => rfl
    | routeB nm ar => simp [ParsedCliInvocation, witRouteTable] at hInv
    | routeC sym => simp [ParsedCliInvocation, witRouteTable] at hInv

/-- **Proved General Non-Vacuity Theorem (`X64RuntimeContract_satisfiable`, `0 sorry`):**
  for ANY `hw : CpuFeatures` (including `x86_64_v1_base` with `hasBmi2 = false` AND full BMI2 CPUs),
  constructively exhibits a parsed `Elf64Image`, grounded `info`/`dataSpec`/`routeTable`,
  and a genuinely non-trivial runtime oracle `R` inhabiting `X64RuntimeContract` AND executing:
  1. `rt_x64_wr_slow` returning cleanly via concrete `execX64ElfN` (`xor r10, r10; ret`),
  2. `rt_alloc_slow` executing step-by-step via concrete `execX64ElfN` (`push rbp; mov rbp, rsp;
     lea rcx, [rip+...]; mov rax, r12; add r12, rdi; pop rbp; ret`) returning `rax = r12` and
     `r12' = r12 + 32` (`HelperMachineExec`),
  3. `rt_gc_entry` returning cleanly via concrete `execX64ElfN`, AND
  4. `rt_div_zero` executing step-by-step via concrete `TerminalSyscallTrace` (`execX64ElfN` to
     Linux `write(2, "div0\n", 5)` + `exit_group(1)` with fd-2 `.trapDiag` provenance). -/
theorem X64RuntimeContract_satisfiable (hw : CpuFeatures) :
    ∃ img info dataSpec initRoot routeTable bmi2FlagVA stubEntry R P,
      parseElf64Packed img.elfBT = some img ∧
      X64RuntimeContract img info dataSpec initRoot routeTable bmi2FlagVA stubEntry hw R P ∧
      (∃ sym args h0 res h1 io st0 st1,
        R.stepHelper sym args h0 = some (res, h1, io) ∧
        RuntimeCallStep img info R sym args st0 st1 io) ∧
      (∃ allocVA sEntry st0 st1 io,
        stubEntry "rt_alloc_slow" = some allocVA ∧
        R.helperOutcome "rt_alloc_slow" [Val64.defined 32#64] st0 = .returning st1 io ∧
        RuntimeCallStep img info R "rt_alloc_slow" [Val64.defined 32#64] st0 st1 io ∧
        HelperMachineExec img hw "rt_alloc_slow" allocVA sEntry (.returning st1 io) ∧
        (st1.regs Reg64.rax).val = (st0.regs Reg64.r12).val ∧
        (st1.regs Reg64.r12).val = (st0.regs Reg64.r12).val + 32#64) ∧
      (∃ div0VA sEntry st0 diagIo,
        stubEntry "rt_div_zero" = some div0VA ∧
        R.helperOutcome "rt_div_zero" [] st0 = .terminalTrap 1 diagIo ∧
        HelperMachineExec img hw "rt_div_zero" div0VA sEntry (.terminalTrap 1 diagIo) ∧
        ∀ e ∈ diagIo, e.origin = .trapDiag ∧ e.fd = 2) := by
  refine ⟨witImg, witInfo, witDataSpec, none, witRouteTable, 0x4010E0#64, witStubEntry, witOracle, witPremises,
          rfl, witRuntimeContract_holds hw, ?_, ?_, ?_⟩
  · refine ⟨"rt_x64_wr_slow", [Val64.defined 1#64], (fun _ => none), [Val64.defined 0#64],
            (fun _ => none), [], witStateFor hw, (witStateFor hw).setReg Reg64.r10 (Val64.defined 0#64), rfl, ?_⟩
    exact ⟨by decide, by decide, by decide, rfl⟩
  · have hSafe : witAllocSafe (witStateFor hw) 32#64 :=
      witAllocSafe_of_startupInit hw (witStateFor hw) (witStateFor_startupInit hw) 32#64 (by decide)
        (show (0x20000000#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat ≤ (0x28000000#64 : BitVec 64).toNat by decide)
    let st1 := ((witStateFor hw).setReg Reg64.rax (Val64.defined 0x20000000#64)).setReg Reg64.r12 (Val64.defined (0x20000000#64 + 32#64))
    have hOutEq : witHelperOutcome "rt_alloc_slow" [Val64.defined 32#64] (witStateFor hw) = .returning st1 [] := by
      unfold witHelperOutcome
      simp only [show ("rt_alloc_slow" == "rt_x64_wr_slow") = false from rfl, Bool.false_eq_true, ↓reduceIte,
                 beq_self_eq_true, val64_defined_isDefined,
                 show (Val64.defined 32#64).val = 32#64 from rfl, hSafe]
      rfl
    refine ⟨0x4000D0#64, witAllocEntryState hw 32#64, witStateFor hw, st1, [],
            rfl, hOutEq, ⟨by decide, by decide, by decide, ?_⟩, (wit_exec_alloc_slow_32 hw).2, rfl, rfl⟩
    dsimp only [witOracle]; rw [hOutEq]
  · refine ⟨0x400100#64, witDivZeroEntryState hw, witStateFor hw, [witTrapDiagEvt], rfl, rfl,
            wit_exec_div_zero hw "rt_div_zero" (witStateFor hw) (witStateFor_startupInit hw),
            fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩

/-- **Proved Non-BMI2 Baseline Satisfiability Theorem (`X64RuntimeContract_satisfiable_v1`, `0 sorry`):**
    constructively inhabits `X64RuntimeContract` specifically for the `x86_64_v1_base` profile
    `hw := { hasPopcnt := false, hasBmi1 := false, hasBmi2 := false }` (closing Claude H1 + GPT-A #1),
    exercising concrete `execX64ElfN` execution of grounded `rt_alloc_slow` (advancing `hp` in `r12`
    by 32) AND concrete `TerminalSyscallTrace` execution of grounded `rt_div_zero` (`write(2, "div0\n")`
    + `exit_group(1)` with fd-2 `.trapDiag` provenance). -/
theorem X64RuntimeContract_satisfiable_v1 :
    let hw : CpuFeatures := { hasPopcnt := false, hasBmi1 := false, hasBmi2 := false }
    ∃ img info dataSpec initRoot routeTable bmi2FlagVA stubEntry R P,
      parseElf64Packed img.elfBT = some img ∧
      X64RuntimeContract img info dataSpec initRoot routeTable bmi2FlagVA stubEntry hw R P ∧
      (∃ sym args h0 res h1 io st0 st1,
        R.stepHelper sym args h0 = some (res, h1, io) ∧
        RuntimeCallStep img info R sym args st0 st1 io) ∧
      (∃ allocVA sEntry st0 st1 io,
        stubEntry "rt_alloc_slow" = some allocVA ∧
        R.helperOutcome "rt_alloc_slow" [Val64.defined 32#64] st0 = .returning st1 io ∧
        RuntimeCallStep img info R "rt_alloc_slow" [Val64.defined 32#64] st0 st1 io ∧
        HelperMachineExec img hw "rt_alloc_slow" allocVA sEntry (.returning st1 io) ∧
        (st1.regs Reg64.rax).val = (st0.regs Reg64.r12).val ∧
        (st1.regs Reg64.r12).val = (st0.regs Reg64.r12).val + 32#64) ∧
      (∃ div0VA sEntry st0 diagIo,
        stubEntry "rt_div_zero" = some div0VA ∧
        R.helperOutcome "rt_div_zero" [] st0 = .terminalTrap 1 diagIo ∧
        HelperMachineExec img hw "rt_div_zero" div0VA sEntry (.terminalTrap 1 diagIo) ∧
        ∀ e ∈ diagIo, e.origin = .trapDiag ∧ e.fd = 2) :=
  X64RuntimeContract_satisfiable { hasPopcnt := false, hasBmi1 := false, hasBmi2 := false }

end Alien.Tv.X64

#print axioms Alien.Tv.X64.SafePrefixTree.prefixLen_le_span
#print axioms Alien.Tv.X64.SafePrefixTree.prefixLen_sound
#print axioms Alien.Tv.X64.SafePrefixTree.mkNode_wf
#print axioms Alien.Tv.X64.SafePrefixTree.set_allFalse_span
#print axioms Alien.Tv.X64.SafePrefixTree.set_span
#print axioms Alien.Tv.X64.SafePrefixTree.set_allFalse_wf
#print axioms Alien.Tv.X64.SafePrefixTree.set_wf
#print axioms Alien.Tv.X64.SafePrefixTree.get_set_allFalse_same
#print axioms Alien.Tv.X64.SafePrefixTree.get_set_same
#print axioms Alien.Tv.X64.SafePrefixTree.get_set_allFalse_other
#print axioms Alien.Tv.X64.SafePrefixTree.get_set_other
#print axioms Alien.Tv.X64.SafePrefixTree.reset_wf
#print axioms Alien.Tv.X64.SafePrefixTree.reset_prefixLen
#print axioms Alien.Tv.X64.checkTcStoreTransfer_preserves_jit_zero
#print axioms Alien.Tv.X64.flattenFdBytes_append
#print axioms Alien.Tv.X64.flattenFdBytes_prefix_mono
#print axioms Alien.Tv.X64.flattenFdBytes_erases_empty
#print axioms Alien.Tv.X64.flattenFdBytes_ignores_trapDiag
#print axioms Alien.Tv.X64.witStateFor_startupInit
#print axioms Alien.Tv.X64.wit_exec_div_zero
#print axioms Alien.Tv.X64.wit_exec_alloc_slow_32
#print axioms Alien.Tv.X64.witRuntimeContract_holds
#print axioms Alien.Tv.X64.X64RuntimeContract_satisfiable
#print axioms Alien.Tv.X64.X64RuntimeContract_satisfiable_v1
