-- Clean-room Init-only Lean 4.36.0 universal specification for Alien's Dual-Body
-- Verified Hardware-Leaf convention (docs/VERIFIED-HARDWARE-LEAVES.md):
--   1. Exact single-tier dual-body dispatch (`DualBodyLeaf`) and sequential composition
--   2. Multi-tier capability/opt-out bitmask cascades (`FastTier` / `tieredDispatch`,
--      modeling `ALIEN_NO_HW_AEAD={1,2,3}` and `ALIEN_NO_HW_MEDIA={1,2,3}`)
--   3. Precision-bounded / ULP / tolerance refinement (`MetricBound`, modeling
--      CPU 0-ULP bit-exact tiers and GPU FP32/BF16 / Metal-FTZ error bounds)
--   4. Fail-closed partial-domain error/rejection parity (`Except` / `isErr`)
--   5. Concrete Init-only witnesses (3-tier SIMD capability cascade mask witness
--      and integer absolute-error `MetricBound` instantiation)
--
-- Pure `Init`-only (zero project-local imports) so any pillar (`crypto`, `audio_rt`,
-- `media`, `ml`, `ml_mobile`, `alien_s`) can import and instantiate these theorems.
--
-- Design inspiration credit: https://github.com/anthropics/rattle (Anthropic PBC,
-- Apache-2.0) for the dual-body verified hardware-leaf (`asm fn`) pattern; authored
-- 100% clean-room in Lean 4.36.0 with zero verbatim copying.
-- Zero sorry, zero sorryAx, zero bv_decide, zero native_decide, zero custom axioms.

namespace AlienRuntime.DualBodyLeafContract

-- =============================================================================
-- Section 1: Exact Single-Tier Dual-Body Hardware Leaf
-- =============================================================================

/-- A dual-body hardware leaf pairing a mathematical specification `spec`, a pure
    portable reference body `refBody`, and a fast hardware leaf `fastBody`. -/
structure DualBodyLeaf (α β : Type) where
  spec     : α → β
  refBody  : α → β
  fastBody : α → β

/-- Deterministic capability-gated dispatch with fail-closed opt-out switch:
    uses `fastBody` iff the hardware capability probe succeeds and `optOut` is false. -/
def DualBodyLeaf.dispatch {α β : Type} (l : DualBodyLeaf α β)
    (hwCap optOut : Bool) (x : α) : β :=
  if hwCap && !optOut then l.fastBody x else l.refBody x

/-- Setting the opt-out switch unconditionally forces execution onto `refBody`. -/
theorem dual_body_dispatch_opt_out_is_ref {α β : Type} (l : DualBodyLeaf α β)
    (hwCap : Bool) (x : α) :
    l.dispatch hwCap true x = l.refBody x := by
  unfold DualBodyLeaf.dispatch; cases hwCap <;> rfl

/-- When the hardware capability probe fails, dispatch unconditionally falls back to `refBody`. -/
theorem dual_body_dispatch_no_cap_is_ref {α β : Type} (l : DualBodyLeaf α β)
    (optOut : Bool) (x : α) :
    l.dispatch false optOut x = l.refBody x := by
  rfl

/-- When capability is present and opt-out is clear, dispatch runs `fastBody`. -/
theorem dual_body_dispatch_fast_when_enabled {α β : Type} (l : DualBodyLeaf α β)
    (x : α) :
    l.dispatch true false x = l.fastBody x := by
  rfl

/-- Core Dual-Body Refinement Theorem: if `refBody` refines `spec` and `fastBody`
    has exact A/B parity with `refBody`, then `dispatch` refines `spec` across
    every `(hwCap, optOut)` configuration. -/
theorem dual_body_dispatch_refines_spec {α β : Type} (l : DualBodyLeaf α β)
    (href : ∀ x, l.refBody x = l.spec x)
    (hab : ∀ x, l.fastBody x = l.refBody x)
    (hwCap optOut : Bool) (x : α) :
    l.dispatch hwCap optOut x = l.spec x := by
  unfold DualBodyLeaf.dispatch; cases hwCap <;> cases optOut <;> simp [hab x, href x]

/-- Observational Invariance: exact A/B parity makes hardware capability and
    opt-out toggles observationally invisible to every caller. -/
theorem dual_body_dispatch_config_invariant {α β : Type} (l : DualBodyLeaf α β)
    (hab : ∀ x, l.fastBody x = l.refBody x)
    (c1 c2 o1 o2 : Bool) (x : α) :
    l.dispatch c1 o1 x = l.dispatch c2 o2 x := by
  have h1 : ∀ c o, l.dispatch c o x = l.refBody x := by
    intro c o; unfold DualBodyLeaf.dispatch; cases c <;> cases o <;> simp [hab x]
  rw [h1 c1 o1, h1 c2 o2]

/-- Sequential composition of two independent dual-body leaves refines the
    composed specification under arbitrary independent `(hwCap, optOut)` settings. -/
theorem dual_body_dispatch_composition {α β γ : Type}
    (l1 : DualBodyLeaf α β) (l2 : DualBodyLeaf β γ)
    (href1 : ∀ x, l1.refBody x = l1.spec x)
    (hab1 : ∀ x, l1.fastBody x = l1.refBody x)
    (href2 : ∀ y, l2.refBody y = l2.spec y)
    (hab2 : ∀ y, l2.fastBody y = l2.refBody y)
    (c1 o1 c2 o2 : Bool) (x : α) :
    l2.dispatch c2 o2 (l1.dispatch c1 o1 x) = l2.spec (l1.spec x) := by
  rw [dual_body_dispatch_refines_spec l1 href1 hab1 c1 o1 x]
  exact dual_body_dispatch_refines_spec l2 href2 hab2 c2 o2 (l1.spec x)

-- =============================================================================
-- Section 2: Multi-Tier Capability & Opt-Out Bitmask Cascade
-- =============================================================================

/-- One hardware tier in a priority cascade (e.g., AVX-512 -> AVX2/AES-NI -> SSSE3). -/
structure FastTier (α β : Type) where
  needMask : Nat
  body     : α → β

/-- A tier with non-zero requirement `need` is enabled iff every required feature
    bit is present in both the live hardware mask `hwMask` and the runtime
    `allowMask` (where `allowMask = 0` represents full portable opt-out `=1`). -/
def maskAllows (hwMask allowMask need : Nat) : Bool :=
  decide (need ≠ 0 ∧ ((hwMask &&& allowMask) &&& need) = need)

/-- Walk priority-ordered hardware tiers and fall back to `refBody` when none
    matches `(hwMask, allowMask)`. -/
def tieredDispatch {α β : Type} :
    List (FastTier α β) → (α → β) → Nat → Nat → α → β
  | [], refBody, _, _, x => refBody x
  | t :: rest, refBody, hwMask, allowMask, x =>
      if maskAllows hwMask allowMask t.needMask then t.body x
      else tieredDispatch rest refBody hwMask allowMask x

/-- `allowMask = 0` disables every hardware tier. -/
theorem maskAllows_zero_allow_false (hwMask need : Nat) :
    maskAllows hwMask 0 need = false := by
  unfold maskAllows; simp; omega

/-- `hwMask = 0` disables every hardware tier (fail-closed capability probe). -/
theorem maskAllows_zero_hw_false (allowMask need : Nat) :
    maskAllows 0 allowMask need = false := by
  unfold maskAllows; simp; omega

/-- Full portable opt-out (`allowMask = 0`) always selects `refBody`. -/
theorem tiered_dispatch_zero_allow_is_ref {α β : Type}
    (tiers : List (FastTier α β)) (refBody : α → β) (hwMask : Nat) (x : α) :
    tieredDispatch tiers refBody hwMask 0 x = refBody x := by
  induction tiers with
  | nil => rfl
  | cons t rest ih => unfold tieredDispatch; rw [maskAllows_zero_allow_false]; exact ih

/-- Absent hardware capabilities (`hwMask = 0`) always fall back to `refBody`. -/
theorem tiered_dispatch_zero_hw_is_ref {α β : Type}
    (tiers : List (FastTier α β)) (refBody : α → β) (allowMask : Nat) (x : α) :
    tieredDispatch tiers refBody 0 allowMask x = refBody x := by
  induction tiers with
  | nil => rfl
  | cons t rest ih => unfold tieredDispatch; rw [maskAllows_zero_hw_false]; exact ih

/-- Multi-Tier Refinement Theorem: if `refBody` refines `spec` and every tier
    body has exact A/B parity with `refBody`, then `tieredDispatch` refines
    `spec` for every `(hwMask, allowMask)` bitmask pair. -/
theorem tiered_dispatch_refines_spec {α β : Type}
    (tiers : List (FastTier α β)) (spec refBody : α → β)
    (href : ∀ x, refBody x = spec x)
    (hab : ∀ t ∈ tiers, ∀ x, t.body x = refBody x)
    (hwMask allowMask : Nat) (x : α) :
    tieredDispatch tiers refBody hwMask allowMask x = spec x := by
  induction tiers with
  | nil => exact href x
  | cons t rest ih =>
      unfold tieredDispatch; cases maskAllows hwMask allowMask t.needMask <;> simp
      · exact ih (fun u hu => hab u (List.mem_cons_of_mem t hu))
      · rw [hab t (List.mem_cons_self ..) x, href x]

/-- Multi-Tier Mask Invariance: when every tier matches `refBody`, any two
    `(hwMask, allowMask)` configurations produce identical outputs. -/
theorem tiered_dispatch_mask_invariant {α β : Type}
    (tiers : List (FastTier α β)) (refBody : α → β)
    (hab : ∀ t ∈ tiers, ∀ x, t.body x = refBody x)
    (hw1 al1 hw2 al2 : Nat) (x : α) :
    tieredDispatch tiers refBody hw1 al1 x = tieredDispatch tiers refBody hw2 al2 x := by
  have h1 := tiered_dispatch_refines_spec tiers refBody refBody (fun _ => rfl) hab hw1 al1 x
  have h2 := tiered_dispatch_refines_spec tiers refBody refBody (fun _ => rfl) hab hw2 al2 x; rw [h1, h2]

-- =============================================================================
-- Section 3: Precision-Bounded / ULP / Tolerance Dual-Body Refinement
-- =============================================================================

/-- Non-negative integer error metric (ULP distance, scaled fixed-point residual,
    or quantized element-wise bound) satisfying reflexivity and triangle inequality. -/
structure MetricBound (β : Type) where
  dist      : β → β → Nat
  dist_refl : ∀ a, dist a a = 0
  dist_tri  : ∀ a b c, dist a c ≤ dist a b + dist b c

/-- Triangle-inequality bound for single-tier approximate dual-body leaves:
    reference accuracy `epsRef` plus A/B parity bound `epsAB` bounds `dispatch`
    within `epsRef + epsAB` across every `(hwCap, optOut)` configuration. -/
theorem approx_dual_body_dispatch_bound {α β : Type}
    (M : MetricBound β) (l : DualBodyLeaf α β) (epsRef epsAB : Nat)
    (href : ∀ x, M.dist (l.refBody x) (l.spec x) ≤ epsRef)
    (hab : ∀ x, M.dist (l.fastBody x) (l.refBody x) ≤ epsAB)
    (hwCap optOut : Bool) (x : α) :
    M.dist (l.dispatch hwCap optOut x) (l.spec x) ≤ epsRef + epsAB := by
  unfold DualBodyLeaf.dispatch; cases hwCap <;> cases optOut <;> simp
  · have h := href x; omega
  · have h := href x; omega
  . have htri := M.dist_tri (l.fastBody x) (l.refBody x) (l.spec x); have h1 := hab x; have h2 := href x; omega
  · have h := href x; omega

/-- Zero-ULP specialization: exact A/B parity (`fastBody = refBody`) introduces
    zero additional error beyond the reference bound `epsRef`. -/
theorem approx_dual_body_zero_ulp_exact {α β : Type}
    (M : MetricBound β) (l : DualBodyLeaf α β) (epsRef : Nat)
    (href : ∀ x, M.dist (l.refBody x) (l.spec x) ≤ epsRef)
    (hab : ∀ x, l.fastBody x = l.refBody x)
    (hwCap optOut : Bool) (x : α) :
    M.dist (l.dispatch hwCap optOut x) (l.spec x) ≤ epsRef := by
  have h := approx_dual_body_dispatch_bound M l epsRef 0 href
    (fun y => by rw [hab y, M.dist_refl]; exact Nat.le_refl 0) hwCap optOut x
  omega

/-- Multi-tier precision-bounded refinement across arbitrary `(hwMask, allowMask)`. -/
theorem approx_tiered_dispatch_bound {α β : Type}
    (M : MetricBound β) (tiers : List (FastTier α β)) (spec refBody : α → β)
    (epsRef epsAB : Nat)
    (href : ∀ x, M.dist (refBody x) (spec x) ≤ epsRef)
    (hab : ∀ t ∈ tiers, ∀ x, M.dist (t.body x) (refBody x) ≤ epsAB)
    (hwMask allowMask : Nat) (x : α) :
    M.dist (tieredDispatch tiers refBody hwMask allowMask x) (spec x) ≤ epsRef + epsAB := by
  induction tiers with
  | nil => unfold tieredDispatch; have h := href x; omega
  | cons t rest ih =>
      unfold tieredDispatch; cases maskAllows hwMask allowMask t.needMask <;> simp
      · exact ih (fun u hu => hab u (List.mem_cons_of_mem t hu))
      · have htri := M.dist_tri (t.body x) (refBody x) (spec x)
        have h1 := hab t (List.mem_cons_self ..) x; have h2 := href x; omega

-- =============================================================================
-- Section 4: Fail-Closed Partial-Domain Error & Rejection Parity
-- =============================================================================

/-- Boolean classifier for `Except` error outcomes. -/
def isErr {ε β : Type} : Except ε β → Bool
  | .error _ => true
  | .ok _    => false

/-- Exact refinement for fallible (`Except ε β`) dual-body leaves covering both
    valid inputs and hostile/out-of-bounds error paths. -/
theorem checked_dual_body_refines_spec {α ε β : Type}
    (l : DualBodyLeaf α (Except ε β))
    (href : ∀ x, l.refBody x = l.spec x)
    (hab : ∀ x, l.fastBody x = l.refBody x)
    (hwCap optOut : Bool) (x : α) :
    l.dispatch hwCap optOut x = l.spec x :=
  dual_body_dispatch_refines_spec l href hab hwCap optOut x

/-- Fail-closed rejection parity: if `fastBody` and `refBody` reject the same
    inputs, no hardware/opt-out configuration can accept an invalid input or
    spuriously reject a valid input. -/
theorem checked_dual_body_rejection_parity {α ε β : Type}
    (l : DualBodyLeaf α (Except ε β))
    (hrej : ∀ x, isErr (l.fastBody x) = isErr (l.refBody x))
    (hwCap optOut : Bool) (x : α) :
    isErr (l.dispatch hwCap optOut x) = isErr (l.refBody x) := by
  unfold DualBodyLeaf.dispatch; cases hwCap <;> cases optOut <;> simp [hrej x]

/-- Multi-tier fail-closed rejection parity across every `(hwMask, allowMask)`. -/
theorem checked_tiered_rejection_parity {α ε β : Type}
    (tiers : List (FastTier α (Except ε β))) (refBody : α → Except ε β)
    (hrej : ∀ t ∈ tiers, ∀ x, isErr (t.body x) = isErr (refBody x))
    (hwMask allowMask : Nat) (x : α) :
    isErr (tieredDispatch tiers refBody hwMask allowMask x) = isErr (refBody x) := by
  induction tiers with
  | nil => rfl
  | cons t rest ih =>
      unfold tieredDispatch; cases maskAllows hwMask allowMask t.needMask
      · exact ih (fun u hu => hrej u (List.mem_cons_of_mem t hu))
      · exact hrej t (List.mem_cons_self ..) x

-- =============================================================================
-- Section 5: Concrete Constructive Witnesses
-- =============================================================================

/-- Standard integer absolute-difference metric for fixed-point / quantized bounds. -/
def intAbsMetric : MetricBound Int where
  dist a b := Int.natAbs (a - b)
  dist_refl a := by simp
  dist_tri a b c := by
    have h : a - c = (a - b) + (b - c) := by omega
    rw [h]
    exact Int.natAbs_add_le (a - b) (b - c)

/-- Concrete 3-tier SIMD capability cascade witness modeling a descending
    hardware bitmask ladder (analogous to `ALIEN_NO_HW_MEDIA={unset,3,2,1}` and
    `ALIEN_NO_HW_AEAD={unset,3,2,1}`): top tier (`need = 24`) -> mid tier
    (`need = 4`) -> baseline SIMD tier (`need = 2`) -> portable `refBody`. -/
def threeTierSimdCascade {α β : Type} (avx512 avx2 ssse3 : α → β) :
    List (FastTier α β) :=
  [⟨24, avx512⟩, ⟨4, avx2⟩, ⟨2, ssse3⟩]

/-- On a host with all three tiers enabled (`hwMask = 30`), `allowMask = 30`
    selects tier 1, `allowMask = 6` selects tier 2, `allowMask = 2` selects
    tier 3, and `allowMask = 0` (full opt-out) selects `refBody`. -/
theorem three_tier_simd_cascade_selects_expected {α β : Type}
    (avx512 avx2 ssse3 refBody : α → β) (x : α) :
    tieredDispatch (threeTierSimdCascade avx512 avx2 ssse3) refBody 30 30 x = avx512 x ∧
    tieredDispatch (threeTierSimdCascade avx512 avx2 ssse3) refBody 30 6 x = avx2 x ∧
    tieredDispatch (threeTierSimdCascade avx512 avx2 ssse3) refBody 30 2 x = ssse3 x ∧
    tieredDispatch (threeTierSimdCascade avx512 avx2 ssse3) refBody 30 0 x = refBody x := by
  simp [threeTierSimdCascade, tieredDispatch, maskAllows]

/-- Concrete integer-metric tolerance witness: combining a reference within `epsRef`
    and an A/B-tested fast leaf within `epsAB` bounds `|dispatch - spec| ≤ epsRef + epsAB`. -/
theorem int_abs_dual_body_bound {α : Type} (l : DualBodyLeaf α Int) (epsRef epsAB : Nat)
    (href : ∀ x, Int.natAbs (l.refBody x - l.spec x) ≤ epsRef)
    (hab : ∀ x, Int.natAbs (l.fastBody x - l.refBody x) ≤ epsAB)
    (hwCap optOut : Bool) (x : α) :
    Int.natAbs (l.dispatch hwCap optOut x - l.spec x) ≤ epsRef + epsAB :=
  approx_dual_body_dispatch_bound intAbsMetric l epsRef epsAB href hab hwCap optOut x

end AlienRuntime.DualBodyLeafContract

#print axioms AlienRuntime.DualBodyLeafContract.dual_body_dispatch_opt_out_is_ref
#print axioms AlienRuntime.DualBodyLeafContract.dual_body_dispatch_no_cap_is_ref
#print axioms AlienRuntime.DualBodyLeafContract.dual_body_dispatch_fast_when_enabled
#print axioms AlienRuntime.DualBodyLeafContract.dual_body_dispatch_refines_spec
#print axioms AlienRuntime.DualBodyLeafContract.dual_body_dispatch_config_invariant
#print axioms AlienRuntime.DualBodyLeafContract.dual_body_dispatch_composition
#print axioms AlienRuntime.DualBodyLeafContract.maskAllows_zero_allow_false
#print axioms AlienRuntime.DualBodyLeafContract.maskAllows_zero_hw_false
#print axioms AlienRuntime.DualBodyLeafContract.tiered_dispatch_zero_allow_is_ref
#print axioms AlienRuntime.DualBodyLeafContract.tiered_dispatch_zero_hw_is_ref
#print axioms AlienRuntime.DualBodyLeafContract.tiered_dispatch_refines_spec
#print axioms AlienRuntime.DualBodyLeafContract.tiered_dispatch_mask_invariant
#print axioms AlienRuntime.DualBodyLeafContract.approx_dual_body_dispatch_bound
#print axioms AlienRuntime.DualBodyLeafContract.approx_dual_body_zero_ulp_exact
#print axioms AlienRuntime.DualBodyLeafContract.approx_tiered_dispatch_bound
#print axioms AlienRuntime.DualBodyLeafContract.checked_dual_body_refines_spec
#print axioms AlienRuntime.DualBodyLeafContract.checked_dual_body_rejection_parity
#print axioms AlienRuntime.DualBodyLeafContract.checked_tiered_rejection_parity
#print axioms AlienRuntime.DualBodyLeafContract.three_tier_simd_cascade_selects_expected
#print axioms AlienRuntime.DualBodyLeafContract.int_abs_dual_body_bound
