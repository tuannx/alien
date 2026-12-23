/- Wave 13G ACR formal verification (Proof #16):
   1. Wave 13B (`5b818f887`) compile-time subsystem pruning soundness (`TreeShakeSafety`):
      feature lattice, monotone fixed-point scan `xa-acr-feature-reach`, open-world descriptor
      preservation, ASM leaf pruning, runtime invariants `NoReactorInv` / `NoNodeInv`, exact
      observational bisimulation across all 14 `acr-no-reactor` and 4 `acr-no-node` sites, an
      end-to-end composition theorem linking `xa-acr-feature-reach` (under manifest completeness)
      to `bisim_trace`, and two graph-derived model-level negative controls.
   2. Wave 13E (`c1bcf2ac3`) browser network partitioning and fail-closed pool safety
      (`HttpPoolIsolationSafety`): inhabited fixed-width (32-byte) hash abstraction `FixedHash`
      (`fixedHash_inhabited`, plus Init-only pigeonhole guard `every_fixedHash_collides` proving
      global `¬ HashCollision H.digest` is unsatisfiable) with localized finite-preimage
      collision-extraction reductions (`CollisionIn` over `tlsScopeHashInputs` and
      `dialHashInputs`) for `dial-origin-key` and `tls-scope-digest`;
      unconditional pinned-vs-legacy disjointness and transient-option invariance;
      `'session-ticket` and `Host` stripping; fail-closed input validation
      (`http-pool-dial-error`, `https-fetch-dial-impl` including `request-target-ok-p`);
      interleaved coordinator `LeaseConservationInv` with `had-lease`, `closing`, and non-empty
      ticket (`cacheNonEmptyTicket`) guards, faithful `splitNil` ticket threading,
      post-close-draining abstraction `originsDrainedP`, zero-leak `tls-connect-safe` recovery,
      and three mutation counterexamples matching the live review PoCs.
   3. Kernel-reduced end-to-end witnesses (`TreeShakePoolWitnesses`) verified by `decide` /
      `decide +kernel`, including a machine-checked non-vacuity instantiation of
      `cross_site_psk_never_shared` via `¬ CollisionIn concreteHash32.digest ...`.

   Dependency-free Lean 4 (core Init only, no imports, no Lake, no Mathlib). 0 sorry, 0 axiom,
   0 admit, 0 native_decide, 0 partial, 0 unsafe.

   Compiler and runtime sources modeled:
   - `src/xa_acr_driver.aln`: `xa-acr-feature-target` (:649), `xa-acr-reached-reactor-p` (:659),
     `xa-acr-stock-node-ref-p` (:665), `xa-acr-reached-node-p` (:672), `xa-acr-feature-reach`
     (:681), `xa-acr-reactor-asm-leaves` (:691), `xa-acr-optional-asm-leaves` (:698),
     `xa-acr-prune-asm-leaves` (:702), `xa-acr-shake-asm` (:715), `xa-acr-shake-opt-bundle` (:720).
   - `src/xa_acr_compile.aln` (:432, :458) and `src/xa_acr_compile_a64.aln` (:781, :838).
   - `src/xa_acr_runtime.aln`: `rt_acr_send` remote path (:1423, `acr-no-node` at :1442),
     `rt_acr_monitor` remote path (:2005, `acr-no-node` at :2075, `rt_acr_reactor_ensure` at :2083),
     `xa-acr-rt-gate-cancel` (:2112, `acr-no-reactor` at :2120), `xa-acr-rt-gate-demonitor`
     (:2127, `acr-no-node` at :2130), `xa-acr-rt-gate-links` (:2134).
   - `src/xa_acr_runtime_core.aln`: `rt_acr_slab_reclaim_yield` (:288, :294),
     `xa-acr-rt-core-idle-epfd` (:300, :301), `rt_acr_slab_reclaim_idle` (:320),
     `rt_acr_claim_worker_wake_ex` (:2153, :2164), `rt_acr_signal_worker` (:2209, :2213),
     `rt_acr_cap_reclaim_idle` (:2509).
   - `src/xa_acr_runtime_sched.aln`: `rt_acr_reap_actor` (:530, `acr-no-node` at :642),
     worker periodic tick poll (:783), idle smode selection (:799), Dekker recheck (:824),
     idle steal poll (:839), peer deadline fold into `min_dl` (:862), smode=2 poll (:900),
     adaptive spin guard (:1080), `rt_acr_worker_entry` `oa_i`/`pdl_i` slot alloc (:1108, :1120),
     `xa-acr-rt-sched-worker-poll` (:2837, :2838).

   Library sources modeled (at `c1bcf2ac3`):
   - `lib/acr_http_pool.aln`: `HttpPoolDial` (:71), `tls-scope-digest` (:175), `origin-key-for`
     (:186), `visible-p` (:199), `strip-host-headers` (:206), `dial-origin-key` (:214),
     `PoolLease` (:242), `drain-h2-slots-on-close` (:438), `begin-close-origins` (:449),
     `origins-drained-p` (:464), `track-lease` (:474), `untrack-lease` (:486),
     `coord-checkout-h1` (:536), `coord-checkout-h2` (:573), `coord-release-h1` (:674),
     `coord-h2-register` (:694), `coord-h2-done` (:767), `build-tls-opts` (:932),
     `run-fresh-https` (:1025, `tls-connect-safe` at :1033), `connect-h2-one` (:1133,
     `tls-connect-safe` at :1150, `gt/tls-split` nil ticket return at :1159-1160),
     `run-h2-on-slot` (:1247, max-body stream reset at :1268), `http-pool-dial-error` (:1341),
     `http-pool-request-pinned` (:1368, `'session-ticket` strip at :1375-1376).
   - `lib/acr_http_client.aln`: `dec-val` (:248), `dec-ok-p` (:255), `ipv4-octets-p` (:262),
     `http-ipv4-literal-p` (:271), `host-chars-p` (:275), `http-authority-split` (:284),
     `request-target-ok-p` (:316), `tls-connect-safe` (:333), `https-fetch-dial-impl` (:342).
   - `lib/acr_http_parse.aln`: `tchar-p` (:366), `token-range-p` (:384), `wire-atom-p` (:402),
     `http-token-range-p` (:1059).

   Modeling boundaries (see `bench/verify/acr/README.md`):
   - Pillar 1 models the closed-world feature lattice, the call-graph fixed-point scan (abstracted
     over any monotone worklist plus a concrete finite-graph instantiation), ASM label pruning,
     a single-worker/single-actor sequential abstraction of all 14 `acr-no-reactor` and 4
     `acr-no-node` sites (including `:862` peer-deadline fold into `min_dl` and `:1120` `oa_i`/
     `pdl_i` slot allocation staying 0; `derefsSlots` / `noReactor_never_derefs_null_slots`
     verifies a source-audited table matching `sched.aln:839,862,900,1080,2838`), and an
     end-to-end composition theorem (`featureReach_sound_bisim_trace`) assuming `ManifestComplete`
     over the 7 feature-gated action trigger symbols. Both Pillar 1 mutations (Mut1 and Mut2) are model-level
     defense-in-depth negative controls (see section 1.7 docstrings). Multi-worker memory-ordering
     interleavings are orthogonal (`reactorInited = false`, `rmonHead = 0`, `rwatchCnt = 0` are
     constant zero globals with zero writers in pruned images).
   - Pillar 2 parameterizes SHA-256 as an inhabited fixed-width (`32`-element) function
     `FixedHash` (inhabited by `concreteHash32`, proved via `fixedHash_inhabited`). By
     pigeonhole (`every_fixedHash_collides`), every `FixedHash` has a global collision, so global
     `¬ HashCollision H.digest` is provably unsatisfiable (`global_noCollision_unsat`). Instead,
     every keying/isolation theorem is a non-vacuous localized collision-extraction reduction
     parameterized by `CollisionIn H.digest inputs1 inputs2` over the explicit finite preimage
     lists `tlsScopeHashInputs` and `dialHashInputs` evaluated by `H.digest` (decidable and
     witnessed non-vacuously on `concreteHash32` in `wit_site_a_vs_site_b_no_local_collision` and
     `wit_cross_site_psk_nonvacuous_instantiation`). `Bytes := List Char` models ASCII byte rules
     exactly for code points `< 128` (non-ASCII multi-byte UTF-8 strings and raw non-UTF-8
     32-byte binary SPKI pins are abstracted over `List Char`, counting characters rather than
     UTF-8 octets). `pinnedEffectiveTlsOpts` abstracts `fresh-ticket-or-empty`
     (`lib/acr_http_pool.aln:936`) into `cachedOriginTicket : Option String` (omitting wall-clock
     ticket expiry). The coordinator models arbitrary interleaved H1/H2 checkouts, `had-lease`,
     `closing`, and non-empty ticket (`(fx> (len ticket) 0)`, `:683,711`) guards, `splitNil`
     ticket preservation, and `originsDrainedP` as a post-close-draining abstraction (after
     `begin-close-origins` / `drain-h2-slots-on-close` clears idle H2 slots). Lease identity
     assumption: live `untrack-lease` (`lib/acr_http_pool.aln:486-494`) keys on `(holder, tok)`
     regardless of lease kind or origin, whereas the model's `had-lease` checks `(kind, origin)`
     membership, so live conservation also depends on callers releasing with the same lease kind
     and origin they checked out with. Waiter queues, waiter handoff in `release-h1-core` /
     `h2-wake-waiters`, holder `'down` reclamation, socket I/O bytes, TLS crypto internals, and
     idle TTL timers are abstract / unmodeled. -/

/-- Point update on a function (shared across both pillars). -/
def upd {α : Type} {β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- Reading the updated point returns the new value. -/
theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

/-- Reading any distinct point returns the old value. -/
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by simp_all [upd]

/-- Updating the same key twice overwrites the first update. -/
theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b c : β) :
    upd (upd f a b) a c = upd f a c := by grind [upd]

/-- Updating a key to its current value is a no-op. -/
theorem upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) :
    upd f a (f a) = f := by grind [upd]

/-! ============================================================================
    Section 1: Pillar 1 - Wave 13B Compile-Time Subsystem Pruning Soundness
    (`TreeShakeSafety`)
    ============================================================================ -/

namespace TreeShakeSafety

/-- Two-bit feature lattice `(hasReactor, hasNode)` tracked by `xa-acr-feature-reach`
    (`src/xa_acr_driver.aln:681`). `false` enables the corresponding `acr-no-*` specialization arm. -/
structure FeatureState where
  hasReactor : Bool
  hasNode : Bool
  deriving DecidableEq, Repr

/-- Componentwise order on `FeatureState`: features can only be enabled (`false <= true`). -/
def FeatureState.le (a b : FeatureState) : Prop :=
  (a.hasReactor = true → b.hasReactor = true) ∧ (a.hasNode = true → b.hasNode = true)

/-- Valid closed-world feature invariant: node transport requires the epoll reactor
    (`reactor1 = reactor-p || node1 || ...`, `src/xa_acr_driver.aln:685`). -/
def ValidFeature (f : FeatureState) : Prop :=
  f.hasNode = true → f.hasReactor = true

/-- Bottom of the feature lattice: actor-only closed image (`acr-no-reactor` and `acr-no-node`). -/
def FeatureState.bot : FeatureState := ⟨false, false⟩

/-- Middle valid state: reactor enabled, node transport pruned (`acr-no-node` only). -/
def FeatureState.reactorOnly : FeatureState := ⟨true, false⟩

/-- Top of the feature lattice: full portable runtime (both reactor and node enabled). -/
def FeatureState.top : FeatureState := ⟨true, true⟩

/-- Componentwise order is reflexive. -/
theorem feature_le_refl (a : FeatureState) : FeatureState.le a a :=
  ⟨fun h => h, fun h => h⟩

/-- Componentwise order is transitive. -/
theorem feature_le_trans {a b c : FeatureState}
    (hab : FeatureState.le a b) (hbc : FeatureState.le b c) : FeatureState.le a c :=
  ⟨fun h => hbc.1 (hab.1 h), fun h => hbc.2 (hab.2 h)⟩

/-- Componentwise order is antisymmetric. -/
theorem feature_le_antisymm {a b : FeatureState}
    (hab : FeatureState.le a b) (hba : FeatureState.le b a) : a = b := by
  cases a with
  | mk ra na =>
    cases b with
    | mk rb nb =>
      simp only [FeatureState.le] at hab hba
      cases ra <;> cases rb <;> cases na <;> cases nb <;> simp_all

/-- `bot` is below every feature state. -/
theorem feature_bot_le (a : FeatureState) : FeatureState.le FeatureState.bot a := by
  simp [FeatureState.le, FeatureState.bot]

/-- Every feature state is below `top`. -/
theorem feature_le_top (a : FeatureState) : FeatureState.le a FeatureState.top := by
  simp [FeatureState.le, FeatureState.top]

/-- Every valid feature state is one of the three linearly ordered states `bot`, `reactorOnly`,
    or `top` (the invalid state `⟨false, true⟩` is excluded). -/
theorem valid_feature_trichotomy (f : FeatureState) (hv : ValidFeature f) :
    f = FeatureState.bot ∨ f = FeatureState.reactorOnly ∨ f = FeatureState.top := by
  cases f with
  | mk r n =>
    cases r <;> cases n
    · left; rfl
    · exfalso; exact Bool.false_ne_true (hv rfl)
    · right; left; rfl
    · right; right; rfl

/-- Compilation target classification matching `(pairp target)` in `xa-acr-shake-opt-bundle`
    (`src/xa_acr_driver.aln:733`): closed ELF builds pass a legacy ISA string (`"x86-64"` or
    `"aarch64"`), whereas `--acr --lib`, Apple Mach-O, and Android object/linker builds pass a
    descriptor list. -/
inductive TargetKind where
  | closedElf (isaChain : List String)
  | descriptor (descChain : List String)
  deriving DecidableEq, Repr

/-- Underlying ISA/PAL impl-chain of a target before feature specialization. -/
def TargetKind.baseChain : TargetKind → List String
  | .closedElf ch => ch
  | .descriptor ch => ch

/-- True iff the target is an open-world descriptor (`--acr --lib`, Apple, Android). -/
def TargetKind.isDescriptor : TargetKind → Bool
  | .closedElf _ => false
  | .descriptor _ => true

/-- Model of `xa-acr-feature-target` (`src/xa_acr_driver.aln:649-656`): preserves the base ISA/PAL
    chain and prepends only the disabled ACR feature arms (`"acr-no-reactor"`, `"acr-no-node"`). -/
def featureTarget (tk : TargetKind) (f : FeatureState) : List String :=
  let chain := tk.baseChain
  if f.hasNode && f.hasReactor then
    chain
  else
    let r := if f.hasReactor then chain else "acr-no-reactor" :: chain
    if f.hasNode then r else "acr-no-node" :: r

/-- Initial feature state computed by `xa-acr-shake-opt-bundle` (`src/xa_acr_driver.aln:733-734`):
    open-world descriptor targets or explicit stock node builtin roots start at `(true, true)`. -/
def initialFeature (tk : TargetKind) (stockNodeRef : Bool) : FeatureState :=
  let p := tk.isDescriptor || stockNodeRef
  ⟨p, p⟩

/-- `initialFeature` always satisfies `ValidFeature`. -/
theorem initialFeature_valid (tk : TargetKind) (stockNodeRef : Bool) :
    ValidFeature (initialFeature tk stockNodeRef) := by
  intro h; exact h

/-- When both features are enabled, `featureTarget` leaves the ISA/PAL chain unchanged. -/
theorem featureTarget_full_unchanged (tk : TargetKind) :
    featureTarget tk FeatureState.top = tk.baseChain := by rfl

/-- Actor-only `featureTarget` prepends `"acr-no-node"` and `"acr-no-reactor"` ahead of `baseChain`. -/
theorem featureTarget_actor_only (tk : TargetKind) :
    featureTarget tk FeatureState.bot = "acr-no-node" :: "acr-no-reactor" :: tk.baseChain := by rfl

/-- Reactor-only `featureTarget` prepends only `"acr-no-node"` ahead of `baseChain`. -/
theorem featureTarget_reactor_only (tk : TargetKind) :
    featureTarget tk FeatureState.reactorOnly = "acr-no-node" :: tk.baseChain := by rfl

/-- `"acr-no-reactor"` is in `featureTarget tk f` whenever `f.hasReactor = false`. -/
theorem featureTarget_no_reactor_mem (tk : TargetKind) (f : FeatureState)
    (hr : f.hasReactor = false) : "acr-no-reactor" ∈ featureTarget tk f := by
  grind [featureTarget]

/-- `"acr-no-node"` is in `featureTarget tk f` whenever `f.hasNode = false`. -/
theorem featureTarget_no_node_mem (tk : TargetKind) (f : FeatureState)
    (hn : f.hasNode = false) : "acr-no-node" ∈ featureTarget tk f := by
  simp_all [featureTarget]

/-- Every ISA/PAL entry in `tk.baseChain` is preserved in `featureTarget tk f`. -/
theorem featureTarget_preserves_base (tk : TargetKind) (f : FeatureState) (x : String)
    (hx : x ∈ tk.baseChain) : x ∈ featureTarget tk f := by
  grind [featureTarget]

/-- Open-world descriptor targets (`--acr --lib`, Apple, Android) start with both features enabled. -/
theorem descriptor_initial_top (ch : List String) (stockNodeRef : Bool) :
    initialFeature (.descriptor ch) stockNodeRef = FeatureState.top := by rfl

/-- Stock node builtin roots (`rt_b_node_listen`, `rt_b_node_connect`, and their closure records)
    immediately start at `top`. -/
theorem stockNodeRef_initial_top (tk : TargetKind) :
    initialFeature tk true = FeatureState.top := by simp [FeatureState.top, initialFeature]

/-! ### 1.2 Monotone Call-Graph Reachability & `xa-acr-feature-reach` Fixed Point -/

/-- Abstract symbol identifier for call-graph reachability. -/
abbrev SymId := Nat

/-- Worklist monotonicity property: enabling features (`a <= b`) only exposes additional `portable`
    `impl` arms and never removes a previously reachable symbol. -/
def MonoReach (reach : FeatureState → List SymId) : Prop :=
  ∀ a b : FeatureState, FeatureState.le a b → ∀ s : SymId, s ∈ reach a → s ∈ reach b

/-- One scan iteration of `xa-acr-feature-reach` (`src/xa_acr_driver.aln:681-688`). -/
def reachStep (isReactor isNode : SymId → Bool) (reach : FeatureState → List SymId)
    (f : FeatureState) : FeatureState :=
  let seen := reach f
  let node1 := f.hasNode || seen.any isNode
  let reactor1 := f.hasReactor || node1 || seen.any isReactor
  ⟨reactor1, node1⟩

/-- Bounded fixed-point loop matching `xa-acr-feature-reach` termination check
    (`src/xa_acr_driver.aln:686-688`). -/
def featureReachFuel (isReactor isNode : SymId → Bool) (reach : FeatureState → List SymId) :
    Nat → FeatureState → FeatureState
  | 0, f => f
  | fuel + 1, f =>
    let f1 := reachStep isReactor isNode reach f
    if f1 = f then f else featureReachFuel isReactor isNode reach fuel f1

/-- Exact fixed-point scan with 3 probes (initial probe + at most 2 rescans). -/
def featureReach (isReactor isNode : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) : FeatureState :=
  featureReachFuel isReactor isNode reach 3 f0

/-- `reachStep` is inflationary: features can only be added (`f <= reachStep f`). -/
theorem reachStep_extensive (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f : FeatureState) : FeatureState.le f (reachStep isR isN reach f) := by
  refine ⟨?_, ?_⟩
  all_goals simp_all [reachStep]

/-- `reachStep` always produces a valid feature state (`hasNode -> hasReactor`). -/
theorem reachStep_valid (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f : FeatureState) : ValidFeature (reachStep isR isN reach f) := by intro hn <;> simp_all [reachStep]

/-- Helper: if `seen1 ⊆ seen2` and `seen1.any p = true`, then `seen2.any p = true`. -/
private theorem list_any_mono {p : SymId → Bool} {xs ys : List SymId}
    (hsub : ∀ x, x ∈ xs → x ∈ ys) (h : xs.any p = true) : ys.any p = true := by
  grind

/-- `reachStep` is monotone with respect to `FeatureState.le` whenever `reach` is monotone. -/
theorem reachStep_monotone (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (hm : MonoReach reach) {a b : FeatureState} (hab : FeatureState.le a b) :
    FeatureState.le (reachStep isR isN reach a) (reachStep isR isN reach b) := by
  refine ⟨?_, ?_⟩
  · intro hr
    simp only [reachStep, Bool.or_eq_true] at hr ⊢
    rcases hr with (hra | hna | hnaAny) | hrAny
    · left; left; exact hab.1 hra
    · left; right; left; exact hab.2 hna
    · left; right; right; exact list_any_mono (hm a b hab) hnaAny
    · right; exact list_any_mono (hm a b hab) hrAny
  · intro hn
    simp only [reachStep, Bool.or_eq_true] at hn ⊢
    rcases hn with hna | hnaAny
    · left; exact hab.2 hna
    · right; exact list_any_mono (hm a b hab) hnaAny

/-- `reachStep` preserves `top`: once both features are enabled, no further change occurs. -/
theorem reachStep_top (isR isN : SymId → Bool) (reach : FeatureState → List SymId) :
    reachStep isR isN reach FeatureState.top = FeatureState.top := by rfl

/-- Termination in at most 2 rescans: starting from any `ValidFeature f0`, two iterations
    reach a fixed point (`reachStep (reachStep (reachStep f0)) = reachStep (reachStep f0)`). -/
theorem reachStep_terminates_in_2_rescans (isR isN : SymId → Bool)
    (reach : FeatureState → List SymId) (f0 : FeatureState) (hv : ValidFeature f0) :
    let f1 := reachStep isR isN reach f0
    let f2 := reachStep isR isN reach f1
    reachStep isR isN reach f2 = f2 := by
  intro f1 f2; have hv1 : ValidFeature f1 := reachStep_valid isR isN reach f0
  have hv2 : ValidFeature f2 := reachStep_valid isR isN reach f1
  have h01 : FeatureState.le f0 f1 := reachStep_extensive isR isN reach f0
  have h12 : FeatureState.le f1 f2 := reachStep_extensive isR isN reach f1
  rcases valid_feature_trichotomy f0 hv with rfl | rfl | rfl
  · rcases valid_feature_trichotomy f1 hv1 with hf1 | hf1 | hf1
    . grind
    · rcases valid_feature_trichotomy f2 hv2 with hf2 | hf2 | hf2
      · exfalso; rw [hf1, hf2] at h12; exact Bool.false_ne_true (h12.1 rfl)
      . grind
      · rw [hf2]; exact reachStep_top isR isN reach
    · have hf2 : f2 = FeatureState.top := by
        change reachStep isR isN reach f1 = FeatureState.top
        rw [hf1]; exact reachStep_top isR isN reach
      rw [hf2]; exact reachStep_top isR isN reach
  · rcases valid_feature_trichotomy f1 hv1 with hf1 | hf1 | hf1
    · exfalso; rw [hf1] at h01; exact Bool.false_ne_true (h01.1 rfl)
    . grind
    · have hf2 : f2 = FeatureState.top := by
        change reachStep isR isN reach f1 = FeatureState.top
        rw [hf1]; exact reachStep_top isR isN reach
      rw [hf2]; exact reachStep_top isR isN reach
  . rfl

/-- `featureReachFuel` is extensive for any fuel bound. -/
theorem featureReachFuel_extensive (isR isN : SymId → Bool) (reach : FeatureState → List SymId) :
    ∀ k f, FeatureState.le f (featureReachFuel isR isN reach k f)
  | 0, f => feature_le_refl f
  | k + 1, f => by
    simp only [featureReachFuel]
    split
    · exact feature_le_refl f
    · exact feature_le_trans (reachStep_extensive isR isN reach f)
        (featureReachFuel_extensive isR isN reach k _)

/-- `featureReach` always extends the initial feature state `f0`. -/
theorem featureReach_extensive (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) : FeatureState.le f0 (featureReach isR isN reach f0) :=
  featureReachFuel_extensive isR isN reach 3 f0

/-- `featureReach` is guaranteed to return an exact fixed point of `reachStep` for any valid `f0`. -/
theorem featureReach_is_fixedpoint (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) :
    reachStep isR isN reach (featureReach isR isN reach f0) = featureReach isR isN reach f0 := by
  grind [featureReach, featureReachFuel, reachStep_terminates_in_2_rescans]

/-- `featureReach` always maintains `hasNode -> hasReactor`. -/
theorem featureReach_valid (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) :
    ValidFeature (featureReach isR isN reach f0) := by grind [featureReach_is_fixedpoint, reachStep_valid]

/-- Fixed-point soundness for reactor: if any symbol reachable at the fixed point is a reactor
    trigger, then `hasReactor = true`. -/
theorem featureReach_closed_reactor (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) (s : SymId)
    (hmem : s ∈ reach (featureReach isR isN reach f0)) (hR : isR s = true) :
    (featureReach isR isN reach f0).hasReactor = true := by
  have hfp := featureReach_is_fixedpoint isR isN reach f0 hv
  have h1 := congrArg FeatureState.hasReactor hfp; simp only [reachStep] at h1
  have hany : (reach (featureReach isR isN reach f0)).any isR = true :=
    List.any_eq_true.mpr ⟨s, hmem, hR⟩
  simp_all

/-- Fixed-point soundness for node: if any symbol reachable at the fixed point is a node trigger
    (`rt_acr_node_*`, `rt_acr_rmon_add`, or `rt_acr_rwatch_attach`), then `hasNode = true`
    (and therefore `hasReactor = true`). -/
theorem featureReach_closed_node (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) (s : SymId)
    (hmem : s ∈ reach (featureReach isR isN reach f0)) (hN : isN s = true) :
    (featureReach isR isN reach f0).hasNode = true ∧
    (featureReach isR isN reach f0).hasReactor = true := by
  have hfp := featureReach_is_fixedpoint isR isN reach f0 hv
  have h1 := congrArg FeatureState.hasNode hfp; simp only [reachStep] at h1
  have hnode : (featureReach isR isN reach f0).hasNode = true := by grind
  exact ⟨hnode, featureReach_valid isR isN reach f0 hv hnode⟩

/-- Helper: every bounded step stays below any pre-fixed point `g >= f0`. -/
private theorem featureReachFuel_least (isR isN : SymId → Bool)
    (reach : FeatureState → List SymId) (hm : MonoReach reach) (g : FeatureState)
    (hg : FeatureState.le (reachStep isR isN reach g) g) :
    ∀ k f, FeatureState.le f g → FeatureState.le (featureReachFuel isR isN reach k f) g
  | 0, _, hfg => hfg
  | k + 1, f, hfg => by
    simp only [featureReachFuel]
    split
    · exact hfg
    · apply featureReachFuel_least isR isN reach hm g hg k
      exact feature_le_trans (reachStep_monotone isR isN reach hm hfg) hg

/-- Least fixed-point optimality: `featureReach` never over-approximates beyond the minimal
    closed feature state above `f0`. -/
theorem featureReach_least_fixedpoint (isR isN : SymId → Bool)
    (reach : FeatureState → List SymId) (hm : MonoReach reach) (f0 g : FeatureState)
    (h0g : FeatureState.le f0 g) (hg : reachStep isR isN reach g = g) :
    FeatureState.le (featureReach isR isN reach f0) g :=
  featureReachFuel_least isR isN reach hm g (by rw [hg]; exact feature_le_refl g) 3 f0 h0g

/-- Open-world descriptor safety: `--acr --lib`, Apple, and Android descriptor targets NEVER
    specialize away either reactor or node hooks, for any call graph. -/
theorem descriptor_featureReach_always_top (isR isN : SymId → Bool)
    (reach : FeatureState → List SymId) (ch : List String) (stockNodeRef : Bool) :
    featureReach isR isN reach (initialFeature (.descriptor ch) stockNodeRef) = FeatureState.top ∧
    featureTarget (.descriptor ch)
      (featureReach isR isN reach (initialFeature (.descriptor ch) stockNodeRef)) = ch := by trivial

/-- Stock node builtin roots always converge immediately to `top`. -/
theorem stockNodeRef_featureReach_top (isR isN : SymId → Bool)
    (reach : FeatureState → List SymId) (tk : TargetKind) :
    featureReach isR isN reach (initialFeature tk true) = FeatureState.top := by
  simp_all [featureReach, featureReachFuel, reachStep_top, stockNodeRef_initial_top]

/-- Pure-actor closed image: if no symbol reached at `bot` triggers reactor or node,
    `featureReach` stays at `bot` (both `acr-no-reactor` and `acr-no-node` active). -/
theorem featureReach_no_triggers_stays_bot (isR isN : SymId → Bool)
    (reach : FeatureState → List SymId)
    (hnoR : (reach FeatureState.bot).any isR = false)
    (hnoN : (reach FeatureState.bot).any isN = false) :
    featureReach isR isN reach FeatureState.bot = FeatureState.bot := by
  simp_all [FeatureState.bot, featureReach, featureReachFuel, reachStep]

/-! ### 1.3 Concrete Executable Call-Graph Worklist (Discharging `MonoReach`) -/

/-- A gated call edge in the lowered ACR runtime: `always` is present in all builds,
    `needsReactor` is gated by `(impl (acr-no-reactor (progn)) (portable ...))`, and `needsNode`
    is gated by `(impl (acr-no-node ...) (portable ...))`. -/
inductive EdgeGate where
  | always
  | needsReactor
  | needsNode
  deriving DecidableEq, Repr

/-- True iff an edge gate is active under feature state `f`. -/
def EdgeGate.enabled (f : FeatureState) : EdgeGate → Bool
  | .always => true
  | .needsReactor => f.hasReactor
  | .needsNode => f.hasNode

/-- Enabling features preserves edge activation. -/
theorem edgeGate_mono {a b : FeatureState} (hab : FeatureState.le a b) (g : EdgeGate)
    (he : g.enabled a = true) : g.enabled b = true := by
  cases g with
  | always => rfl
  | needsReactor => exact hab.1 he
  | needsNode => exact hab.2 he

/-- Concrete finite call graph with gated edges. -/
abbrev CallGraph := List (SymId × EdgeGate × SymId)

/-- Direct enabled callees of node `u` in graph `G` under feature state `f`. -/
def graphStep (G : CallGraph) (f : FeatureState) (frontier : List SymId) : List SymId :=
  frontier ++ (G.filter (fun e => frontier.contains e.1 && e.2.1.enabled f)).map (fun e => e.2.2)

/-- Bounded BFS reachability over `G` from `roots` (executable for kernel witnesses). -/
def concreteReach (G : CallGraph) (roots : List SymId) (steps : Nat) (f : FeatureState) :
    List SymId :=
  match steps with
  | 0 => roots
  | n + 1 => graphStep G f (concreteReach G roots n f)

/-- Helper: `graphStep` is monotone in both the feature state and the frontier set. -/
private theorem graphStep_mono (G : CallGraph) {a b : FeatureState} (hab : FeatureState.le a b)
    {xs ys : List SymId} (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    ∀ s, s ∈ graphStep G a xs → s ∈ graphStep G b ys := by
  intro s hs
  simp only [graphStep, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hs ⊢
  rcases hs with hxs | ⟨e, ⟨heG, heIn, heEn⟩, rfl⟩
  · left; exact hsub s hxs
  · right
    exact ⟨e, ⟨heG, hsub e.1 heIn, edgeGate_mono hab e.2.1 heEn⟩, rfl⟩

/-- Concrete call-graph reachability satisfies `MonoReach` for every graph `G`, `roots`, and depth. -/
theorem concreteReach_mono (G : CallGraph) (roots : List SymId) :
    ∀ steps, MonoReach (concreteReach G roots steps)
  | 0 => fun _ _ _ _ h => h
  | n + 1 => fun a b hab s hs =>
      graphStep_mono G hab (concreteReach_mono G roots n a b hab) s hs

/-- Every root symbol remains in `concreteReach G roots steps f` for all depths `steps`. -/
theorem concreteReach_roots_mem (G : CallGraph) (roots : List SymId) (f : FeatureState) :
    ∀ steps s, s ∈ roots → s ∈ concreteReach G roots steps f
  | 0, _, hs => hs
  | n + 1, s, hs => by
    simp only [concreteReach, graphStep, List.mem_append]
    left
    exact concreteReach_roots_mem G roots f n s hs

/-- Combined concrete worklist + fixed-point theorem: for any finite call graph `G`, `featureReach`
    over `concreteReach` finds the least fixed point above `f0` and satisfies `ValidFeature`. -/
theorem concreteReach_featureReach_optimal (G : CallGraph) (roots : List SymId) (steps : Nat)
    (isR isN : SymId → Bool) (f0 : FeatureState) (hv : ValidFeature f0) :
    let fp := featureReach isR isN (concreteReach G roots steps) f0
    ValidFeature fp ∧
    reachStep isR isN (concreteReach G roots steps) fp = fp ∧
    (∀ g, FeatureState.le f0 g →
      reachStep isR isN (concreteReach G roots steps) g = g → FeatureState.le fp g) :=
  by simp_all [concreteReach_mono, featureReach_is_fixedpoint, featureReach_least_fixedpoint, featureReach_valid]

/-! ### 1.4 ASM Syscall Leaf Pruning (`xa-acr-prune-asm-leaves`, `src/xa_acr_driver.aln:702`) -/

/-- Minimal assembly IR stream item: either a label definition or a body instruction. -/
inductive AsmItem where
  | lbl (name : String)
  | inst (op : String)
  deriving DecidableEq, Repr

/-- Exact model of `xa-acr-prune-asm-leaves` (`src/xa_acr_driver.aln:702-713`): omits optional
    reactor syscall stub bodies (`leaves`) that were not visited, keeps all non-leaf labels, and
    preserves the enclosing keep state across the local `"rt_acr_signal_return_failed"` label. -/
def pruneAsmLeaves (leaves visited : List String) : Bool → List AsmItem → List AsmItem
  | _, [] => []
  | keep, ins :: rest =>
    let keep1 :=
      match ins with
      | .lbl nm =>
        if nm = "rt_acr_signal_return_failed" then keep
        else if leaves.contains nm then visited.contains nm
        else true
      | .inst _ => keep
    let tl := pruneAsmLeaves leaves visited keep1 rest
    if keep1 then ins :: tl else tl

/-- Pruning an empty ASM stream returns empty. -/
theorem pruneAsm_empty (leaves visited : List String) (keep : Bool) :
    pruneAsmLeaves leaves visited keep [] = [] := rfl

/-- Unvisited optional syscall leaves (such as `rt_acr_sys_eventfd2`, `rt_acr_sys_epoll_pwait`)
    and their immediately following instructions are dropped. -/
theorem pruneAsm_drops_unvisited_leaf (leaves visited : List String) (keep : Bool)
    (nm op : String) (rest : List AsmItem)
    (hne : nm ≠ "rt_acr_signal_return_failed")
    (hleaf : leaves.contains nm = true) (hvis : visited.contains nm = false) :
    pruneAsmLeaves leaves visited keep (.lbl nm :: .inst op :: rest) =
      pruneAsmLeaves leaves visited false rest := by simp_all [pruneAsmLeaves]

/-- Visited optional syscall leaves and their instructions are retained. -/
theorem pruneAsm_keeps_visited_leaf (leaves visited : List String) (keep : Bool)
    (nm op : String) (rest : List AsmItem)
    (hne : nm ≠ "rt_acr_signal_return_failed")
    (hleaf : leaves.contains nm = true) (hvis : visited.contains nm = true) :
    pruneAsmLeaves leaves visited keep (.lbl nm :: .inst op :: rest) =
      .lbl nm :: .inst op :: pruneAsmLeaves leaves visited true rest := by simp_all [pruneAsmLeaves]

/-- Core non-leaf labels (such as `rt_acr_ctx_switch`) are always retained, even if a preceding
    unvisited leaf turned `keep = false`. -/
theorem pruneAsm_keeps_nonleaf (leaves visited : List String) (keep : Bool)
    (nm op : String) (rest : List AsmItem)
    (hne : nm ≠ "rt_acr_signal_return_failed") (hleaf : leaves.contains nm = false) :
    pruneAsmLeaves leaves visited keep (.lbl nm :: .inst op :: rest) =
      .lbl nm :: .inst op :: pruneAsmLeaves leaves visited true rest := by simp_all [pruneAsmLeaves]

/-- The local label `"rt_acr_signal_return_failed"` inherits the enclosing stub's `keep` flag
    (dropped inside an unvisited `rt_acr_sys_rt_sigreturn`, kept inside a visited one). -/
theorem pruneAsm_sigreturn_local_inherits_keep (leaves visited : List String) (keep : Bool)
    (rest : List AsmItem) :
    pruneAsmLeaves leaves visited keep (.lbl "rt_acr_signal_return_failed" :: rest) =
      if keep then .lbl "rt_acr_signal_return_failed" :: pruneAsmLeaves leaves visited keep rest
      else pruneAsmLeaves leaves visited keep rest := by simp [pruneAsmLeaves]

/-- No unvisited optional syscall leaf label ever appears in the pruned ASM output. -/
theorem pruneAsm_unvisited_leaf_absent (leaves visited : List String) (nm : String)
    (hne : nm ≠ "rt_acr_signal_return_failed")
    (hleaf : leaves.contains nm = true) (hvis : visited.contains nm = false) :
    ∀ keep ir, AsmItem.lbl nm ∉ pruneAsmLeaves leaves visited keep ir
  | _, [] => by simp [pruneAsmLeaves]
  | keep, ins :: rest => by
    rw [pruneAsmLeaves.eq_def]
    dsimp only
    cases ins with
    | inst op =>
      cases keep
      · exact pruneAsm_unvisited_leaf_absent leaves visited nm hne hleaf hvis false rest
      · simp only [↓reduceIte, List.mem_cons, reduceCtorEq, false_or]
        exact pruneAsm_unvisited_leaf_absent leaves visited nm hne hleaf hvis true rest
    | lbl nm' =>
      by_cases heq : nm' = nm
      · subst heq
        simp only [hne, ↓reduceIte, hleaf, hvis]
        exact pruneAsm_unvisited_leaf_absent leaves visited nm' hne hleaf hvis false rest
      · simp only
        generalize hk1 :
          (if nm' = "rt_acr_signal_return_failed" then keep
           else if leaves.contains nm' then visited.contains nm'
           else true) = k1
        cases k1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact pruneAsm_unvisited_leaf_absent leaves visited nm hne hleaf hvis false rest
        · simp only [↓reduceIte, List.mem_cons, AsmItem.lbl.injEq, Ne.symm heq, false_or]
          exact pruneAsm_unvisited_leaf_absent leaves visited nm hne hleaf hvis true rest

/-! ### 1.5 Runtime State Invariants & Exact Observational Bisimulation (All 14 + 4 Sites) -/

/-- Compilation mode: `.portable` retains every reactor/node hook; `.specialized` activates the
    Wave 13B `acr-no-reactor` / `acr-no-node` impl arms according to `f`. -/
inductive SpecMode where
  | portable
  | specialized
  deriving DecidableEq, Repr

/-- Abstract ACR runtime state covering every global and worker/actor field touched by all
    14 `acr-no-reactor` and 4 `acr-no-node` sites. `slotsAlloc` tracks the internal `oa_i`/`pdl_i`
    stack-slot allocation at `src/xa_acr_runtime_sched.aln:1120`. -/
structure RtState where
  reactorInited : Bool      -- `acr_reactor_wshards != 0`
  shardWaiters : Nat        -- count of waiters on worker epoll shards
  peerDeadline : Nat        -- `pdl_i` peer shard deadline
  minDl : Nat               -- idle sleep timeout deadline `min_dl` (`sched.aln:862`)
  slotsAlloc : Bool         -- whether `oa_i`/`pdl_i` stack slots were allocated (`sched.aln:1120`)
  smode : Nat               -- worker sleep mode `w+176`: 0 awake, 1 futex, 2 epoll_pwait
  rmonHead : Nat            -- `acr_rmon_head` active remote monitor count
  rwatchCnt : Nat           -- `acr_rwatch_cnt` active remote watcher count
  peerConnected : Bool      -- `rt_w2p_peer_lookup(dst) != 0`
  actorMarkedIo : Bool      -- `marked != 0` reactor cancellation flag in `rt_acr_otp_force_exit`
  epfd : Int                -- idle reclaimer `epfd` (`-1` when absent)
  nextRef : Nat             -- `acr_rmon_next_ref`
  reclaimedYield : Bool     -- last `rt_acr_slab_reclaim_yield` decision
  spinAllowed : Bool        -- last adaptive spin decision
  kickedFutex : Nat         -- count of futex wakes (`kind == 1`)
  kickedReactor : Nat       -- count of reactor kicks (`kind == 2`)
  cancelledIo : Nat         -- count of `rt_acr_reactor_cancel_actor` calls
  purgedRmon : Nat          -- count of `rt_acr_rmon_purge_watcher` / `rwatch_on_exit` cleanups
  deriving DecidableEq, Repr

/-- Initial ACR runtime state before any reactor or node routine runs (all BSS globals zero,
    `epfd = -1`, `smode = 0`, `slotsAlloc = false`). -/
def RtState.init : RtState :=
  { reactorInited := false
    shardWaiters := 0
    peerDeadline := 0
    minDl := 0
    slotsAlloc := false
    smode := 0
    rmonHead := 0
    rwatchCnt := 0
    peerConnected := false
    actorMarkedIo := false
    epfd := -1
    nextRef := 1
    reclaimedYield := false
    spinAllowed := true
    kickedFutex := 0
    kickedReactor := 0
    cancelledIo := 0
    purgedRmon := 0 }

/-- Observational state equivalence: agrees on every architectural field, ignoring only the
    internal `oa_i`/`pdl_i` stack-slot allocation bit (`slotsAlloc`), which is never dereferenced
    in specialized `acr-no-reactor` mode (`noReactor_never_derefs_null_slots`). -/
def RtState.obsEq (s1 s2 : RtState) : Prop :=
  { s1 with slotsAlloc := false } = { s2 with slotsAlloc := false }

/-- Observable effect of a runtime step (matching user-visible return values and side effects). -/
inductive RtObs where
  | silent
  | fdEventDelivered                 -- epoll shard poll drained a pending reactor/node fd waiter
  | sleepDeadline (dl : Nat)         -- idle sleep `min_dl` after `pdl_i` fold (`sched.aln:862`)
  | fatalNoPeer                      -- `rt_fatal_str "acr_d_node_msg_no_peer"`
  | sentRemote                       -- `rt_acr_node_send_remote` delivered to peer
  | monitorDownNoConn (ref : Nat)    -- `:down ref pid :noconnection` (reason 3)
  | monitorSentReq (ref : Nat)       -- `rt_acr_node_send_mon_req` sent to peer
  | demonitorRes (ok : Bool)         -- `rt_acr_demonitor` return value (after cap 32 check)
  | capDenied                        -- `rt_w1s_chk_cap 32` rejected before `impl` gate
  | wakeClaimed (kind : Nat)         -- `rt_acr_claim_worker_wake_ex` return (0, 1, or 2)
  deriving DecidableEq, Repr

/-- Runtime actions spanning all 14 `acr-no-reactor` hooks, all 4 `acr-no-node` hooks, plus the
    feature-gated reactor and node mutators. -/
inductive RtAct where
  -- Core passive reactor observer/slot sites (all 14 `acr-no-reactor` sites)
  | workerPreStealPoll (sim : Bool)      -- 1. `xa-acr-rt-sched-worker-poll` (`sched.aln:2838`)
  | workerTickPoll (sim : Bool)          -- 2. periodic tick poll (`sched.aln:783`)
  | workerChooseSleep (sim : Bool)       -- 3. idle smode select (`sched.aln:799`)
  | workerDekkerRecheck (sim : Bool)     -- 4. Dekker recheck (`sched.aln:824`)
  | workerIdleStealPoll (sim : Bool)     -- 5. idle steal poll (`sched.aln:839`)
  | workerFoldPeerDl (curMinDl : Nat)    -- 6. peer-shard `pdl_i` fold into `min_dl` (`sched.aln:862`)
  | workerSleepWait                      -- 7. smode=2 epoll_pwait vs futex (`sched.aln:900`)
  | workerSpinCheck (sim : Bool)         -- 8. adaptive spin guard (`sched.aln:1080`)
  | workerAllocSlots                     -- 9. `oa_i`/`pdl_i` stack slot alloc (`sched.aln:1120`)
  | claimWake                            -- 10. `rt_acr_claim_worker_wake_ex` (`core.aln:2164`)
  | signalWorker (kind : Nat)            -- 11. `rt_acr_signal_worker` (`core.aln:2213`)
  | reclaimIdleEpfd                      -- 12. `xa-acr-rt-core-idle-epfd` (`core.aln:301`)
  | reclaimYield                         -- 13. `rt_acr_slab_reclaim_yield` (`core.aln:294`)
  | forceExitCancel                      -- 14. `rt_acr_otp_force_exit` (`runtime.aln:2120`)
  -- Core actor remote ABI + reap hooks (all 4 `acr-no-node` sites)
  | remoteSend                           -- 1. `rt_acr_send` remote branch (`runtime.aln:1442`)
  | remoteMonitor                        -- 2. `rt_acr_monitor` remote branch (`runtime.aln:2075`)
  | demonitor (hasCap32 : Bool)          -- 3. `rt_acr_demonitor` (`runtime.aln:2130`, cap guard at :2142)
  | reapActorCleanup                     -- 4. `rt_acr_reap_actor` (`sched.aln:642`)
  -- Reactor mutators (reachable ONLY when `f.hasReactor = true`)
  | reactorEnsure                        -- `rt_acr_reactor_ensure`
  | reactorAddWaiter (n : Nat)           -- registers fd waiter on worker shard
  | reactorSetPeerDeadline (dl : Nat)    -- peer shard sets `pdl_i`
  | reactorMarkActorIo                   -- marks actor blocked on reactor IO
  -- Node mutators (reachable ONLY when `f.hasNode = true`)
  | nodeConnectPeer                      -- `rt_acr_node_connect` / `rt_acr_node_listen`
  | rmonAdd                              -- `rt_acr_rmon_add`
  | rwatchAttach                         -- `rt_acr_rwatch_attach`
  deriving DecidableEq, Repr

/-- Source-audited table of whether executing `a` under `(mode, f)` loads or stores the
    `oa_i`/`pdl_i` stack slots (`src/xa_acr_runtime_sched.aln:839, 862, 900, 1080, 2838`).
    Every such site sits inside an `acr-no-reactor` gate in the live source; note that
    `stepRtRaw` does not read `slotsAlloc`, so this table records the audited source gating
    directly rather than deriving pointer safety from `stepRtRaw`. -/
def derefsSlots (mode : SpecMode) (f : FeatureState) (a : RtAct) : Bool :=
  let noR := mode == .specialized && !f.hasReactor
  if noR then false
  else
    match a with
    | .workerPreStealPoll _ => true
    | .workerIdleStealPoll _ => true
    | .workerFoldPeerDl _ => true
    | .workerSleepWait => true
    | .workerSpinCheck _ => true
    | _ => false

/-- Source-audited table check: in any specialized `acr-no-reactor` image (`f.hasReactor = false`),
    `derefsSlots` returns `false` across every action (matching the audited `acr-no-reactor` gates
    at `src/xa_acr_runtime_sched.aln:839, 862, 900, 1080, 2838` for `:1120` `oa_i = pdl_i = 0`). -/
theorem noReactor_never_derefs_null_slots (f : FeatureState) (hr : f.hasReactor = false)
    (a : RtAct) : derefsSlots .specialized f a = false := by simp_all [derefsSlots]

/-- Feature-indexed reachability predicate on `RtAct` (connected to `xa-acr-feature-reach` via
    `featureReach_actInSeen_implies_actReachable` under `ManifestComplete`). -/
def actReachable (f : FeatureState) : RtAct → Bool
  | .reactorEnsure => f.hasReactor
  | .reactorAddWaiter _ => f.hasReactor
  | .reactorSetPeerDeadline _ => f.hasReactor
  | .reactorMarkActorIo => f.hasReactor
  | .nodeConnectPeer => f.hasNode
  | .rmonAdd => f.hasNode
  | .rwatchAttach => f.hasNode
  | _ => true

/-- Raw single-step transition of compiled runtime code under `(mode, f)` (shared by both
    feature-gated `stepRt` and call-graph-gated `stepRtGraph`). -/
def stepRtRaw (mode : SpecMode) (f : FeatureState) (s : RtState) (a : RtAct) : RtState × RtObs :=
  let noR := mode == .specialized && !f.hasReactor
  let noN := mode == .specialized && !f.hasNode
  match a with
  | .workerPreStealPoll sim =>
    if noR || sim then (s, .silent)
    else if s.shardWaiters > 0 then ({ s with shardWaiters := s.shardWaiters - 1 }, .fdEventDelivered)
    else (s, .silent)
  | .workerTickPoll sim =>
    if noR || sim || !s.reactorInited then (s, .silent)
    else if s.shardWaiters > 0 then ({ s with shardWaiters := s.shardWaiters - 1 }, .silent)
    else (s, .silent)
  | .workerChooseSleep sim =>
    let sm := if !noR && !sim && s.shardWaiters > 0 then 2 else 1
    ({ s with smode := sm }, .silent)
  | .workerDekkerRecheck sim =>
    if noR then (s, .silent)
    else if s.smode == 1 && !sim && s.shardWaiters > 0 then
      ({ s with smode := 0 }, .silent)
    else (s, .silent)
  | .workerIdleStealPoll sim =>
    if noR || sim then (s, .silent)
    else if s.peerDeadline > 0 then ({ s with peerDeadline := 0 }, .silent)
    else (s, .silent)
  | .workerFoldPeerDl curMinDl =>
    let dl :=
      if !noR && s.peerDeadline > 0 && (curMinDl == 0 || s.peerDeadline < curMinDl) then
        s.peerDeadline
      else curMinDl
    ({ s with minDl := dl }, .sleepDeadline dl)
  | .workerSleepWait =>
    if s.smode == 2 then
      if noR then (s, .silent)
      else ({ s with smode := 0, shardWaiters := 0 }, .silent)
    else
      ({ s with smode := 0 }, .silent)
  | .workerSpinCheck sim =>
    if sim then (s, .silent)
    else
      let ok := if noR then true else (s.shardWaiters == 0 && s.peerDeadline == 0)
      ({ s with spinAllowed := ok }, .silent)
  | .workerAllocSlots =>
    ({ s with slotsAlloc := !noR }, .silent)
  | .claimWake =>
    if s.smode == 1 then
      ({ s with smode := 0 }, .wakeClaimed 1)
    else if !noR && s.smode == 2 then
      ({ s with smode := 0 }, .wakeClaimed 2)
    else
      (s, .wakeClaimed 0)
  | .signalWorker kind =>
    if kind == 1 then
      ({ s with kickedFutex := s.kickedFutex + 1 }, .silent)
    else if !noR && kind == 2 && s.reactorInited then
      ({ s with kickedReactor := s.kickedReactor + 1 }, .silent)
    else
      (s, .silent)
  | .reclaimIdleEpfd =>
    if noR then ({ s with epfd := -1 }, .silent)
    else if s.reactorInited && s.shardWaiters > 0 then ({ s with epfd := 7 }, .silent)
    else ({ s with epfd := -1 }, .silent)
  | .reclaimYield =>
    if noR then ({ s with reclaimedYield := false }, .silent)
    else if s.epfd >= 0 then ({ s with reclaimedYield := true }, .silent)
    else ({ s with reclaimedYield := false }, .silent)
  | .forceExitCancel =>
    if noR then (s, .silent)
    else if s.actorMarkedIo then
      ({ s with actorMarkedIo := false, cancelledIo := s.cancelledIo + 1 }, .silent)
    else (s, .silent)
  | .remoteSend =>
    if noN then (s, .fatalNoPeer)
    else if s.peerConnected then (s, .sentRemote)
    else (s, .fatalNoPeer)
  | .remoteMonitor =>
    let ref := s.nextRef
    let s0 := { s with nextRef := ref + 1 }
    if noN then
      (s0, .monitorDownNoConn ref)
    else if !s.peerConnected then
      (s0, .monitorDownNoConn ref)
    else
      -- Portable remote monitor calls `rt_acr_reactor_ensure` (`src/xa_acr_runtime.aln:2083`)
      -- and registers the remote monitor (`rmonHead + 1`).
      ({ s0 with reactorInited := true, rmonHead := s0.rmonHead + 1 }, .monitorSentReq ref)
  | .demonitor hasCap32 =>
    if !hasCap32 then (s, .capDenied)
    else if noN then (s, .demonitorRes true)
    else if s.rmonHead > 0 then ({ s with rmonHead := s.rmonHead - 1 }, .demonitorRes true)
    else (s, .demonitorRes true)
  | .reapActorCleanup =>
    if noN then (s, .silent)
    else if s.rwatchCnt > 0 || s.rmonHead > 0 then
      ({ s with rwatchCnt := 0, rmonHead := 0, purgedRmon := s.purgedRmon + 1 }, .silent)
    else (s, .silent)
  | .reactorEnsure =>
    ({ s with reactorInited := true }, .silent)
  | .reactorAddWaiter n =>
    ({ s with reactorInited := true, shardWaiters := s.shardWaiters + n }, .silent)
  | .reactorSetPeerDeadline dl =>
    ({ s with reactorInited := true, peerDeadline := dl }, .silent)
  | .reactorMarkActorIo =>
    ({ s with reactorInited := true, actorMarkedIo := true }, .silent)
  | .nodeConnectPeer =>
    -- Connecting a remote node peer initializes the reactor and registers its transport socket fd.
    ({ s with reactorInited := true, peerConnected := true, shardWaiters := s.shardWaiters + 1 }, .silent)
  | .rmonAdd =>
    ({ s with rmonHead := s.rmonHead + 1 }, .silent)
  | .rwatchAttach =>
    ({ s with rwatchCnt := s.rwatchCnt + 1 }, .silent)

/-- Single-step operational semantics of both the `.portable` and `.specialized` ACR runtimes.
    Returns `none` when an action is unreachable in the closed image. -/
def stepRt (mode : SpecMode) (f : FeatureState) (s : RtState) (a : RtAct) :
    Option (RtState × RtObs) :=
  if !actReachable f a then none
  else some (stepRtRaw mode f s a)

/-- Multi-step execution recording the final state and observation log. -/
def runRt (mode : SpecMode) (f : FeatureState) :
    RtState → List RtAct → Option (RtState × List RtObs)
  | s, [] => some (s, [])
  | s, a :: rest =>
    match stepRt mode f s a with
    | none => none
    | some (s1, obs) =>
      match runRt mode f s1 rest with
      | none => none
      | some (s2, obss) => some (s2, obs :: obss)

/-- Observation log produced by `runRt`. -/
def runRtObs (mode : SpecMode) (f : FeatureState) (s : RtState) (tr : List RtAct) :
    Option (List RtObs) :=
  (runRt mode f s tr).map Prod.snd

/-- Lift `RtState.obsEq` to single-step results. -/
def StepObsEq : Option (RtState × RtObs) → Option (RtState × RtObs) → Prop
  | none, none => True
  | some (s1, o1), some (s2, o2) => RtState.obsEq s1 s2 ∧ o1 = o2
  | _, _ => False

/-- Lift `RtState.obsEq` to multi-step trace results. -/
def RunObsEq : Option (RtState × List RtObs) → Option (RtState × List RtObs) → Prop
  | none, none => True
  | some (s1, os1), some (s2, os2) => RtState.obsEq s1 s2 ∧ os1 = os2
  | _, _ => False

/-- Reachability predicate for runtime states under `(mode, f)`. -/
inductive RtReachable (mode : SpecMode) (f : FeatureState) : RtState → Prop where
  | init : RtReachable mode f RtState.init
  | step {s s' : RtState} {a : RtAct} {obs : RtObs} :
      RtReachable mode f s → stepRt mode f s a = some (s', obs) → RtReachable mode f s'

/-- Inductive invariant when `f.hasReactor = false` (closed `acr-no-reactor` image):
    the epoll reactor is never initialized, no shard waiters or peer deadlines exist,
    worker sleep mode is never `2`, no actor is marked for reactor IO cancellation, and `epfd = -1`. -/
def NoReactorInv (s : RtState) : Prop :=
  s.reactorInited = false ∧
  s.shardWaiters = 0 ∧
  s.peerDeadline = 0 ∧
  s.smode ≠ 2 ∧
  s.actorMarkedIo = false ∧
  s.epfd = -1

/-- Inductive invariant when `f.hasNode = false` (closed `acr-no-node` image):
    `acr_rmon_head == 0`, `acr_rwatch_cnt == 0`, and no remote peer is connected. -/
def NoNodeInv (s : RtState) : Prop :=
  s.rmonHead = 0 ∧
  s.rwatchCnt = 0 ∧
  s.peerConnected = false

/-- Combined feature-indexed runtime invariant. -/
def FeatureRtInv (f : FeatureState) (s : RtState) : Prop :=
  (f.hasReactor = false → NoReactorInv s) ∧ (f.hasNode = false → NoNodeInv s)

/-- `RtState.init` satisfies `NoReactorInv`. -/
theorem init_noReactorInv : NoReactorInv RtState.init := by
  simp [NoReactorInv, RtState.init]

/-- `RtState.init` satisfies `NoNodeInv`. -/
theorem init_noNodeInv : NoNodeInv RtState.init := by
  simp [NoNodeInv, RtState.init]

/-- `RtState.init` satisfies `FeatureRtInv f` for every feature state `f`. -/
theorem init_featureRtInv (f : FeatureState) : FeatureRtInv f RtState.init :=
  ⟨fun _ => init_noReactorInv, fun _ => init_noNodeInv⟩

/-- `RtState.obsEq` is reflexive. -/
theorem obsEq_refl (s : RtState) : RtState.obsEq s s := rfl

/-- Helper: `FeatureRtInv f` depends only on observable architectural fields, not `slotsAlloc`. -/
private theorem obsEq_featureRtInv {f : FeatureState} {s1 s2 : RtState}
    (heq : RtState.obsEq s1 s2) (hinv : FeatureRtInv f s1) : FeatureRtInv f s2 := by
  cases s1; cases s2
  obtain ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  exact hinv

/-- When `f.hasNode = false`, every reachable step preserves `NoNodeInv` under BOTH `.portable`
    and `.specialized` modes (independently of `f.hasReactor`). -/
theorem step_preserves_noNodeInv (mode : SpecMode) (f : FeatureState) (hn : f.hasNode = false)
    {s s' : RtState} {a : RtAct} {obs : RtObs}
    (hinv : NoNodeInv s) (hstep : stepRt mode f s a = some (s', obs)) :
    NoNodeInv s' := by
  obtain ⟨hrm, hrw, hpc⟩ := hinv
  cases a <;>
    simp only [stepRt, stepRtRaw, actReachable, hn, hrm, hrw, hpc, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hstep
  all_goals
    repeat (first
      | (split at hstep)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at hstep;
         obtain ⟨rfl, _⟩ := hstep; first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨hrm, hrw, hpc⟩)
      | cases hstep)

/-- When `f.hasReactor = false` and `ValidFeature f` (hence `f.hasNode = false`), every reachable
    step preserves `NoReactorInv` given `NoReactorInv s ∧ NoNodeInv s` (the dependence on
    `NoNodeInv` is essential because portable `rt_acr_monitor` calls `rt_acr_reactor_ensure`
    when `peerConnected = true`). -/
theorem step_preserves_noReactorInv (mode : SpecMode) (f : FeatureState) (hv : ValidFeature f)
    (hr : f.hasReactor = false) {s s' : RtState} {a : RtAct} {obs : RtObs}
    (hinvR : NoReactorInv s) (hinvN : NoNodeInv s)
    (hstep : stepRt mode f s a = some (s', obs)) :
    NoReactorInv s' := by
  have hn : f.hasNode = false := by
    cases h : f.hasNode
    · rfl
    · exfalso; exact Bool.false_ne_true (hr ▸ hv h)
  obtain ⟨hri, hsw, hpdl, hsm, hio, hep⟩ := hinvR
  obtain ⟨hrm, hrw, hpc⟩ := hinvN
  have hne2 : (s.smode == 2) = false := beq_false_of_ne hsm
  cases a <;>
    simp only [stepRt, stepRtRaw, actReachable, hr, hn, hri, hsw, hpdl, hio, hep, hrm, hrw, hpc,
      hne2, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.and_false,
      Nat.lt_irrefl, decide_false, ↓reduceIte] at hstep
  all_goals
    repeat (first
      | (split at hstep)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at hstep;
         obtain ⟨rfl, _⟩ := hstep;
         dsimp only [NoReactorInv];
         first
         | exact ⟨hri, hsw, hpdl, hsm, hio, hep⟩
         | exact ⟨rfl, rfl, rfl, hsm, rfl, rfl⟩
         | exact ⟨rfl, rfl, rfl, by decide, rfl, rfl⟩)
      | cases hstep)

/-- Every reachable step preserves the combined `FeatureRtInv f` whenever `ValidFeature f`. -/
theorem step_preserves_featureRtInv (mode : SpecMode) (f : FeatureState) (hv : ValidFeature f)
    {s s' : RtState} {a : RtAct} {obs : RtObs}
    (hinv : FeatureRtInv f s) (hstep : stepRt mode f s a = some (s', obs)) :
    FeatureRtInv f s' := by
  refine ⟨fun hr => ?_, fun hn => ?_⟩
  · have hn : f.hasNode = false := by
      cases h : f.hasNode
      · rfl
      · exfalso; exact Bool.false_ne_true (hr ▸ hv h)
    exact step_preserves_noReactorInv mode f hv hr (hinv.1 hr) (hinv.2 hn) hstep
  · exact step_preserves_noNodeInv mode f hn (hinv.2 hn) hstep

/-- Inductive invariance: every state reachable under a valid feature state `f` satisfies
    `FeatureRtInv f`. -/
theorem reachable_featureRtInv (mode : SpecMode) (f : FeatureState) (hv : ValidFeature f)
    {s : RtState} (hreach : RtReachable mode f s) : FeatureRtInv f s := by
  induction hreach with
  | init => exact init_featureRtInv f
  | step _ hstep ih => exact step_preserves_featureRtInv mode f hv ih hstep

/-- Corollary: in any `acr-no-reactor` closed image, `reactorInited = false`, `shardWaiters = 0`,
    `smode ≠ 2`, and `epfd = -1` hold inductively at every reachable state. -/
theorem noReactor_invariants_reachable (mode : SpecMode) (f : FeatureState) (hv : ValidFeature f)
    (hr : f.hasReactor = false) {s : RtState} (hreach : RtReachable mode f s) :
    s.reactorInited = false ∧ s.shardWaiters = 0 ∧ s.smode ≠ 2 ∧ s.epfd = -1 := by
  have h := (reachable_featureRtInv mode f hv hreach).1 hr
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- In any specialized `acr-no-reactor` image, `slotsAlloc` stays `false` (`oa_i = pdl_i = 0` at
    `src/xa_acr_runtime_sched.aln:1120`) at every reachable state, and by
    `noReactor_never_derefs_null_slots` no action ever dereferences them. -/
theorem noReactor_slots_unallocated_reachable (f : FeatureState) (hr : f.hasReactor = false)
    {s : RtState} (hreach : RtReachable .specialized f s) :
    s.slotsAlloc = false := by
  induction hreach with
  | init => rfl
  | @step s0 s1 a obs _ hstep ih =>
    unfold stepRt at hstep; split at hstep
    · cases hstep
    · simp only [Option.some.injEq] at hstep
      have h1 : (stepRtRaw .specialized f s0 a).1 = s1 := congrArg Prod.fst hstep; rw [<- h1]
      cases a <;> simp only [stepRtRaw, hr, Bool.not_false, Bool.not_true,
        beq_self_eq_true, Bool.true_and, Bool.true_or, ↓reduceIte] <;>
        repeat (first | split | rfl | exact ih)

/-- Corollary: in any `acr-no-node` closed image, `rmonHead = 0`, `rwatchCnt = 0`, and
    `peerConnected = false` hold inductively at every reachable state. -/
theorem noNode_invariants_reachable (mode : SpecMode) (f : FeatureState) (hv : ValidFeature f)
    (hn : f.hasNode = false) {s : RtState} (hreach : RtReachable mode f s) :
    s.rmonHead = 0 ∧ s.rwatchCnt = 0 ∧ s.peerConnected = false :=
  (reachable_featureRtInv mode f hv hreach).2 hn

/-- Helper: `stepRtRaw` never reads `slotsAlloc`, so clearing `slotsAlloc` commutes with
    every single-step transition and leaves `RtObs` unchanged. -/
private theorem stepRtRaw_ignores_slotsAlloc (mode : SpecMode) (f : FeatureState) (s : RtState)
    (a : RtAct) :
    RtState.obsEq (stepRtRaw mode f s a).1 (stepRtRaw mode f { s with slotsAlloc := false } a).1 ∧
    (stepRtRaw mode f s a).2 = (stepRtRaw mode f { s with slotsAlloc := false } a).2 := by
  cases a <;>
    simp only [stepRtRaw] <;>
    repeat (first | split | simp [RtState.obsEq])

/-- Helper: single-step bisimulation from the same state `s` satisfying `FeatureRtInv f s`. -/
private theorem bisim_step_same (f : FeatureState) (s : RtState) (a : RtAct)
    (hinv : FeatureRtInv f s) :
    StepObsEq (stepRt .specialized f s a) (stepRt .portable f s a) := by
  by_cases ha : actReachable f a = true
  · simp only [stepRt, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StepObsEq]
    cases hr : f.hasReactor <;> cases hn : f.hasNode
    · obtain ⟨hri, hsw, hpdl, hsm, hio, hep⟩ := hinv.1 hr
      obtain ⟨hrm, hrw, hpc⟩ := hinv.2 hn
      have hne2 : (s.smode == 2) = false := beq_false_of_ne hsm
      cases a <;>
        first
        | (simp [stepRtRaw, RtState.obsEq, hr, hn, hri, hsw, hpdl, hio, hep, hrm, hrw, hpc, hne2]; done)
        | simp [actReachable, hr] at ha
    · obtain ⟨hri, hsw, hpdl, hsm, hio, hep⟩ := hinv.1 hr
      have hne2 : (s.smode == 2) = false := beq_false_of_ne hsm
      cases a <;>
        first
        | (simp [stepRtRaw, RtState.obsEq, hr, hn, hri, hsw, hpdl, hio, hep, hne2]; done)
        | simp [actReachable, hr] at ha
    · obtain ⟨hrm, hrw, hpc⟩ := hinv.2 hn
      cases a <;> simp [stepRtRaw, RtState.obsEq, hr, hn, hrm, hrw, hpc]
    · cases a <;> simp [stepRtRaw, RtState.obsEq, hr, hn]
  . have haf := Bool.eq_false_iff.mpr ha; simp [stepRt, haf, StepObsEq]

/-- Exact single-step observational bisimulation across all 14 `acr-no-reactor` and 4 `acr-no-node`
    sites: whenever `RtState.obsEq s1 s2` and `FeatureRtInv f s1`, `.specialized` and `.portable`
    take matching steps with identical observations and `obsEq` successor states. -/
theorem bisim_step (f : FeatureState) (s1 s2 : RtState) (a : RtAct)
    (heq : RtState.obsEq s1 s2) (hinv : FeatureRtInv f s1) :
    StepObsEq (stepRt .specialized f s1 a) (stepRt .portable f s2 a) := by
  by_cases ha : actReachable f a = true
  · have hsame := bisim_step_same f { s1 with slotsAlloc := false } a
      (obsEq_featureRtInv (s1 := s1) (s2 := { s1 with slotsAlloc := false }) rfl hinv)
    simp only [stepRt, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StepObsEq] at hsame ⊢
    have h1 := stepRtRaw_ignores_slotsAlloc .specialized f s1 a
    have h2 := stepRtRaw_ignores_slotsAlloc .portable f s2 a
    have h2' : RtState.obsEq (stepRtRaw .portable f s2 a).1
        (stepRtRaw .portable f { s1 with slotsAlloc := false } a).1 ∧
      (stepRtRaw .portable f s2 a).2 =
        (stepRtRaw .portable f { s1 with slotsAlloc := false } a).2 := by
      rw [heq] <;> omega
    exact ⟨Eq.trans h1.1 (Eq.trans hsame.1 h2'.1.symm),
           Eq.trans h1.2 (Eq.trans hsame.2 h2'.2.symm)⟩
  . have haf := Bool.eq_false_iff.mpr ha; simp [stepRt, haf, StepObsEq]

/-- Multi-step bisimulation from any `obsEq` pair satisfying `FeatureRtInv f`. -/
theorem bisim_run_from (f : FeatureState) (hv : ValidFeature f) :
    ∀ (tr : List RtAct) (s1 s2 : RtState), RtState.obsEq s1 s2 → FeatureRtInv f s1 →
      RunObsEq (runRt .specialized f s1 tr) (runRt .portable f s2 tr)
  | [], _, _, heq, _ => ⟨heq, rfl⟩
  | a :: rest, s1, s2, heq, hinv => by
    have hst := bisim_step f s1 s2 a heq hinv
    simp only [runRt]
    cases hs1 : stepRt .specialized f s1 a with
    | none =>
      cases hs2 : stepRt .portable f s2 a with
      | none => trivial
      | some _ => rw [hs1, hs2] at hst; exact hst.elim
    | some p1 =>
      cases hs2 : stepRt .portable f s2 a with
      | none => rw [hs1, hs2] at hst; exact hst.elim
      | some p2 =>
        rw [hs1, hs2] at hst
        obtain ⟨heq1, hobs1⟩ := hst
        have hinv1 := step_preserves_featureRtInv .specialized f hv hinv hs1
        have hrec := bisim_run_from f hv rest p1.1 p2.1 heq1 hinv1
        dsimp only
        cases hr1 : runRt .specialized f p1.1 rest with
        | none =>
          cases hr2 : runRt .portable f p2.1 rest with
          | none => trivial
          | some _ => rw [hr1, hr2] at hrec; exact hrec.elim
        | some q1 =>
          cases hr2 : runRt .portable f p2.1 rest with
          | none => rw [hr1, hr2] at hrec; exact hrec.elim
          | some q2 =>
            rw [hr1, hr2] at hrec
            exact ⟨hrec.1, by rw [hobs1, hrec.2]⟩

/-- Full-trace observational equivalence: for EVERY valid feature state `f` (actor-only,
    reactor-only, or full) and EVERY trace `tr`, `.specialized` and `.portable` produce
    `obsEq` final states and identical observation logs from `RtState.init`. -/
theorem bisim_trace (f : FeatureState) (hv : ValidFeature f) (tr : List RtAct) :
    RunObsEq (runRt .specialized f RtState.init tr) (runRt .portable f RtState.init tr) :=
  bisim_run_from f hv tr RtState.init RtState.init rfl (init_featureRtInv f)

/-- Exact observation-log equality corollary for `bisim_trace`. -/
theorem bisim_trace_obs_eq (f : FeatureState) (hv : ValidFeature f) (tr : List RtAct) :
    runRtObs .specialized f RtState.init tr = runRtObs .portable f RtState.init tr := by
  have h := bisim_trace f hv tr; unfold runRtObs
  cases hr1 : runRt .specialized f RtState.init tr with
  | none =>
    cases hr2 : runRt .portable f RtState.init tr with
    | none => rfl
    | some _ => rw [hr1, hr2] at h; exact h.elim
  | some q1 =>
    cases hr2 : runRt .portable f RtState.init tr with
    | none => rw [hr1, hr2] at h; exact h.elim
    | some q2 =>
      rw [hr1, hr2] at h; simp [h.2]

/-- Specialized corollary for closed actor-only images (`acr-no-reactor` + `acr-no-node`). -/
theorem bisim_actor_only_trace (tr : List RtAct) :
    runRtObs .specialized FeatureState.bot RtState.init tr =
      runRtObs .portable FeatureState.bot RtState.init tr :=
  bisim_trace_obs_eq FeatureState.bot (by intro h; cases h) tr

/-- Specialized corollary for closed reactor-only images (`acr-no-node` only). -/
theorem bisim_reactor_only_trace (tr : List RtAct) :
    runRtObs .specialized FeatureState.reactorOnly RtState.init tr =
      runRtObs .portable FeatureState.reactorOnly RtState.init tr :=
  bisim_trace_obs_eq FeatureState.reactorOnly (by intro h; cases h) tr

/-- Unconditional exact identity when both features are enabled (`FeatureState.top`). -/
theorem bisim_full_unconditional (s : RtState) (a : RtAct) :
    stepRt .specialized FeatureState.top s a = stepRt .portable FeatureState.top s a := by rfl

/-- In an `acr-no-node` image, remote `rt_acr_send` produces the exact portable catchable error
    (`fatalNoPeer`), leaving state unchanged. -/
theorem noNode_remote_send_portable_parity (f : FeatureState) (hn : f.hasNode = false)
    (s : RtState) (hinv : NoNodeInv s) :
    stepRt .specialized f s .remoteSend = some (s, .fatalNoPeer) ∧
    stepRt .portable f s .remoteSend = some (s, .fatalNoPeer) := by
  simp [stepRt, stepRtRaw, actReachable, hn, hinv.2.2]

/-- In an `acr-no-node` image, remote `rt_acr_monitor` bumps `nextRef` and delivers exact
    `:down ref pid :noconnection` (reason 3) in both specialized and portable modes. -/
theorem noNode_remote_monitor_portable_parity (f : FeatureState) (hn : f.hasNode = false)
    (s : RtState) (hinv : NoNodeInv s) :
    stepRt .specialized f s .remoteMonitor =
      some ({ s with nextRef := s.nextRef + 1 }, .monitorDownNoConn s.nextRef) ∧
    stepRt .portable f s .remoteMonitor =
      some ({ s with nextRef := s.nextRef + 1 }, .monitorDownNoConn s.nextRef) := by
  simp [stepRt, stepRtRaw, actReachable, hn, hinv.2.2]

/-- In an `acr-no-node` image, `rt_acr_demonitor` preserves the `rt_w1s_chk_cap 32` capability
    guard (`hasCap32 = false` denies in both modes) and returns `true` when permitted. -/
theorem noNode_demonitor_portable_parity (f : FeatureState) (hn : f.hasNode = false)
    (s : RtState) (hinv : NoNodeInv s) :
    stepRt .specialized f s (.demonitor true) = some (s, .demonitorRes true) ∧
    stepRt .portable f s (.demonitor true) = some (s, .demonitorRes true) ∧
    stepRt .specialized f s (.demonitor false) = some (s, .capDenied) ∧
    stepRt .portable f s (.demonitor false) = some (s, .capDenied) := by
  simp [stepRt, stepRtRaw, actReachable, hn, hinv.1]

/-- In an `acr-no-node` image, `rt_acr_reap_actor`'s remote cleanup hook is observationally dead. -/
theorem noNode_reap_cleanup_dead (f : FeatureState) (hn : f.hasNode = false)
    (s : RtState) (hinv : NoNodeInv s) :
    stepRt .specialized f s .reapActorCleanup = some (s, .silent) ∧
    stepRt .portable f s .reapActorCleanup = some (s, .silent) := by
  simp [stepRt, stepRtRaw, actReachable, hn, hinv.1, hinv.2.1]

/-- In an `acr-no-reactor` image, `rt_acr_otp_force_exit`'s reactor cancellation hook is
    observationally dead (`cancelledIo` never increments). -/
theorem noReactor_forceExitCancel_dead (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (hinv : NoReactorInv s) :
    stepRt .specialized f s .forceExitCancel = some (s, .silent) ∧
    stepRt .portable f s .forceExitCancel = some (s, .silent) := by
  simp [stepRt, stepRtRaw, actReachable, hr, hinv.2.2.2.2.1]

/-- In an `acr-no-reactor` image, worker idle sleep always chooses futex mode (`smode = 1`),
    never epoll sleep (`smode = 2`). -/
theorem noReactor_chooseSleep_always_futex (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (sim : Bool) (hinv : NoReactorInv s) :
    stepRt .specialized f s (.workerChooseSleep sim) = some ({ s with smode := 1 }, .silent) ∧
    stepRt .portable f s (.workerChooseSleep sim) = some ({ s with smode := 1 }, .silent) := by
  simp [stepRt, stepRtRaw, actReachable, hr, hinv.2.1]

/-- In an `acr-no-reactor` image, folding `pdl_i` into `min_dl` (`src/xa_acr_runtime_sched.aln:862`)
    leaves `curMinDl` unchanged in both `.specialized` and `.portable` modes. -/
theorem noReactor_foldPeerDl_parity (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (curMinDl : Nat) (hinv : NoReactorInv s) :
    stepRt .specialized f s (.workerFoldPeerDl curMinDl) =
      some ({ s with minDl := curMinDl }, .sleepDeadline curMinDl) ∧
    stepRt .portable f s (.workerFoldPeerDl curMinDl) =
      some ({ s with minDl := curMinDl }, .sleepDeadline curMinDl) := by
  simp [stepRt, stepRtRaw, actReachable, hr, hinv.2.2.1]

/-- In an `acr-no-reactor` image, `rt_acr_claim_worker_wake_ex` never claims sleep mode 2. -/
theorem noReactor_claimWake_never_2 (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (hinv : NoReactorInv s) :
    stepRt .specialized f s .claimWake = stepRt .portable f s .claimWake ∧
    (∀ s' k, stepRt .portable f s .claimWake = some (s', .wakeClaimed k) → k ≠ 2) := by
  have hne2 : (s.smode == 2) = false := beq_false_of_ne hinv.2.2.2.1
  refine ⟨?_, ?_⟩
  · simp [stepRt, stepRtRaw, actReachable, hr, hne2]
  · intro s' k hk
    simp only [stepRt, stepRtRaw, actReachable, hr, hne2, Bool.not_true, Bool.false_eq_true,
      Bool.and_false, ↓reduceIte] at hk
    split at hk <;> simp only [Option.some.injEq, Prod.mk.injEq, RtObs.wakeClaimed.injEq] at hk <;> omega

/-- In an `acr-no-reactor` image, `rt_acr_signal_worker` never invokes `rt_acr_reactor_kick_worker`. -/
theorem noReactor_signalWorker_never_kicks_reactor (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (kind : Nat) (hinv : NoReactorInv s) :
    stepRt .specialized f s (.signalWorker kind) = stepRt .portable f s (.signalWorker kind) ∧
    (∀ s' obs, stepRt .portable f s (.signalWorker kind) = some (s', obs) →
      s'.kickedReactor = s.kickedReactor) := by
  refine ⟨?_, ?_⟩
  · simp [stepRt, stepRtRaw, actReachable, hr, hinv.1]
  · intro s' obs hk
    simp only [stepRt, stepRtRaw, actReachable, hr, hinv.1, Bool.not_true, Bool.false_eq_true,
      Bool.and_false, reduceIte] at hk <;> grind

/-- In an `acr-no-reactor` image, idle slab/cap reclamation always sees `epfd = -1` and never
    yields early for epoll events. -/
theorem noReactor_reclaim_epfd_and_yield (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (hinv : NoReactorInv s) :
    stepRt .specialized f s .reclaimIdleEpfd = some ({ s with epfd := -1 }, .silent) ∧
    stepRt .portable f s .reclaimIdleEpfd = some ({ s with epfd := -1 }, .silent) ∧
    stepRt .specialized f s .reclaimYield = some ({ s with reclaimedYield := false }, .silent) ∧
    stepRt .portable f s .reclaimYield = some ({ s with reclaimedYield := false }, .silent) := by
  simp [stepRt, stepRtRaw, actReachable, hr, hinv.1, hinv.2.2.2.2.2]

/-- In an `acr-no-reactor` image, worker pre-steal poll, periodic tick poll, Dekker recheck, and
    idle steal poll are all observationally dead (no-ops in both modes). -/
theorem noReactor_worker_polls_dead (f : FeatureState) (hr : f.hasReactor = false)
    (s : RtState) (sim : Bool) (hinv : NoReactorInv s) :
    stepRt .specialized f s (.workerPreStealPoll sim) = some (s, .silent) ∧
    stepRt .portable f s (.workerPreStealPoll sim) = some (s, .silent) ∧
    stepRt .specialized f s (.workerTickPoll sim) = some (s, .silent) ∧
    stepRt .portable f s (.workerTickPoll sim) = some (s, .silent) ∧
    stepRt .specialized f s (.workerDekkerRecheck sim) = some (s, .silent) ∧
    stepRt .portable f s (.workerDekkerRecheck sim) = some (s, .silent) ∧
    stepRt .specialized f s (.workerIdleStealPoll sim) = some (s, .silent) ∧
    stepRt .portable f s (.workerIdleStealPoll sim) = some (s, .silent) := by
  simp [stepRt, stepRtRaw, actReachable, hr, hinv.1, hinv.2.1, hinv.2.2.1]

/-! ### 1.6 End-to-End Composition Linking `featureReach` to `bisim_trace` -/

/-- Call-graph trigger symbols for all 7 feature-gated runtime actions (4 reactor triggers and
    3 node triggers). -/
structure TriggerSyms where
  symReactorEnsure : SymId
  symReactorAddWaiter : SymId
  symReactorSetPeerDl : SymId
  symReactorMarkIo : SymId
  symNodeConnect : SymId
  symRmonAdd : SymId
  symRwatchAttach : SymId
  deriving DecidableEq, Repr

/-- Maps each `RtAct` to the call-graph trigger symbol required for it to be callable in a closed
    image (`none` for always-present core scheduler/actor hooks). -/
def triggerSymOf (tm : TriggerSyms) : RtAct → Option SymId
  | .reactorEnsure => some tm.symReactorEnsure
  | .reactorAddWaiter _ => some tm.symReactorAddWaiter
  | .reactorSetPeerDeadline _ => some tm.symReactorSetPeerDl
  | .reactorMarkActorIo => some tm.symReactorMarkIo
  | .nodeConnectPeer => some tm.symNodeConnect
  | .rmonAdd => some tm.symRmonAdd
  | .rwatchAttach => some tm.symRwatchAttach
  | _ => none

/-- Manifest completeness assumption: `isR` (modeling `xa-acr-reactor-expected-sigs`) recognizes
    every reactor mutator trigger, and `isN` (modeling `xa-acr-reached-node-p`) recognizes every
    node mutator trigger. -/
def ManifestComplete (tm : TriggerSyms) (isR isN : SymId → Bool) : Prop :=
  isR tm.symReactorEnsure = true ∧
  isR tm.symReactorAddWaiter = true ∧
  isR tm.symReactorSetPeerDl = true ∧
  isR tm.symReactorMarkIo = true ∧
  isN tm.symNodeConnect = true ∧
  isN tm.symRmonAdd = true ∧
  isN tm.symRwatchAttach = true

/-- Call-graph-derived action reachability (no feature-bit fiat): an action is callable in the
    compiled image iff it is an always-present core hook or its trigger symbol was visited by the
    call-graph worklist `seen`. -/
def actInSeen (tm : TriggerSyms) (seen : List SymId) (a : RtAct) : Bool :=
  match triggerSymOf tm a with
  | none => true
  | some s => seen.contains s

/-- Single-step execution gated directly by the call-graph worklist `seen`. -/
def stepRtGraph (tm : TriggerSyms) (seen : List SymId) (mode : SpecMode) (f : FeatureState)
    (s : RtState) (a : RtAct) : Option (RtState × RtObs) :=
  if !actInSeen tm seen a then none
  else some (stepRtRaw mode f s a)

/-- Multi-step call-graph-gated runtime execution. -/
def runRtGraph (tm : TriggerSyms) (seen : List SymId) (mode : SpecMode) (f : FeatureState) :
    RtState → List RtAct → Option (RtState × List RtObs)
  | s, [] => some (s, [])
  | s, a :: rest =>
    match stepRtGraph tm seen mode f s a with
    | none => none
    | some (s1, obs) =>
      match runRtGraph tm seen mode f s1 rest with
      | none => none
      | some (s2, obss) => some (s2, obs :: obss)

/-- Observation log produced by `runRtGraph`. -/
def runRtGraphObs (tm : TriggerSyms) (seen : List SymId) (mode : SpecMode) (f : FeatureState)
    (s : RtState) (tr : List RtAct) : Option (List RtObs) :=
  (runRtGraph tm seen mode f s tr).map Prod.snd

/-- Bridge lemma: under `ManifestComplete`, every action whose trigger symbol is in `reach fp`
    at the `featureReach` fixed point satisfies `actReachable fp a = true`. -/
theorem featureReach_actInSeen_implies_actReachable
    (tm : TriggerSyms) (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) (hmc : ManifestComplete tm isR isN)
    (a : RtAct) (hseen : actInSeen tm (reach (featureReach isR isN reach f0)) a = true) :
    actReachable (featureReach isR isN reach f0) a = true := by
  obtain ⟨hr1, hr2, hr3, hr4, hn1, hn2, hn3⟩ := hmc
  cases a with
  | reactorEnsure =>
    have hmem : tm.symReactorEnsure ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact featureReach_closed_reactor isR isN reach f0 hv _ hmem hr1
  | reactorAddWaiter _ =>
    have hmem : tm.symReactorAddWaiter ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact featureReach_closed_reactor isR isN reach f0 hv _ hmem hr2
  | reactorSetPeerDeadline _ =>
    have hmem : tm.symReactorSetPeerDl ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact featureReach_closed_reactor isR isN reach f0 hv _ hmem hr3
  | reactorMarkActorIo =>
    have hmem : tm.symReactorMarkIo ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact featureReach_closed_reactor isR isN reach f0 hv _ hmem hr4
  | nodeConnectPeer =>
    have hmem : tm.symNodeConnect ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact (featureReach_closed_node isR isN reach f0 hv _ hmem hn1).1
  | rmonAdd =>
    have hmem : tm.symRmonAdd ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact (featureReach_closed_node isR isN reach f0 hv _ hmem hn2).1
  | rwatchAttach =>
    have hmem : tm.symRwatchAttach ∈ reach (featureReach isR isN reach f0) := by
      simpa [actInSeen, triggerSymOf, List.contains_eq_mem] using hseen
    exact (featureReach_closed_node isR isN reach f0 hv _ hmem hn3).1
  | _ => rfl

/-- Helper: multi-step call-graph-gated bisimulation from any `obsEq` pair satisfying
    `FeatureRtInv fp`. -/
private theorem runRtGraph_bisim_from
    (tm : TriggerSyms) (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) (hmc : ManifestComplete tm isR isN) :
    let fp := featureReach isR isN reach f0
    let seen := reach fp
    ∀ (tr : List RtAct) (s1 s2 : RtState), RtState.obsEq s1 s2 → FeatureRtInv fp s1 →
      RunObsEq (runRtGraph tm seen .specialized fp s1 tr)
               (runRtGraph tm seen .portable fp s2 tr) := by
  intro fp seen tr; have hvfp : ValidFeature fp := featureReach_valid isR isN reach f0 hv
  induction tr with
  | nil =>
    intro s1 s2 heq _ <;> trivial
  | cons a rest ih =>
    intro s1 s2 heq hinv; simp only [runRtGraph]; by_cases hseen : actInSeen tm seen a = true
    · have hact : actReachable fp a = true :=
        featureReach_actInSeen_implies_actReachable tm isR isN reach f0 hv hmc a hseen
      have hstSpec : stepRtGraph tm seen .specialized fp s1 a = stepRt .specialized fp s1 a := by
        simp [stepRtGraph, stepRt, hseen, hact]
      have hstPort : stepRtGraph tm seen .portable fp s2 a = stepRt .portable fp s2 a := by
        simp [stepRtGraph, stepRt, hseen, hact]
      rw [hstSpec, hstPort]; have hst := bisim_step fp s1 s2 a heq hinv
      cases hs1 : stepRt .specialized fp s1 a with
      | none =>
        cases hs2 : stepRt .portable fp s2 a with
        | none => trivial
        | some _ => rw [hs1, hs2] at hst; exact hst.elim
      | some p1 =>
        cases hs2 : stepRt .portable fp s2 a with
        | none => rw [hs1, hs2] at hst; exact hst.elim
        | some p2 =>
          rw [hs1, hs2] at hst
          obtain ⟨heq1, hobs1⟩ := hst
          have hinv1 := step_preserves_featureRtInv .specialized fp hvfp hinv hs1
          have hrec := ih p1.1 p2.1 heq1 hinv1; dsimp only
          cases hr1 : runRtGraph tm seen .specialized fp p1.1 rest with
          | none =>
            cases hr2 : runRtGraph tm seen .portable fp p2.1 rest with
            | none => trivial
            | some _ => rw [hr1, hr2] at hrec; exact hrec.elim
          | some q1 =>
            cases hr2 : runRtGraph tm seen .portable fp p2.1 rest with
            | none => rw [hr1, hr2] at hrec; exact hrec.elim
            | some q2 =>
              rw [hr1, hr2] at hrec
              exact ⟨hrec.1, by rw [hobs1, hrec.2]⟩
    · have hsf : actInSeen tm seen a = false := Bool.eq_false_iff.mpr hseen
      simp [stepRtGraph, hsf, RunObsEq]

/-- End-to-end compile-to-runtime soundness theorem:
    if `fp := featureReach isR isN reach f0` is the fixed point of `xa-acr-feature-reach` from any
    valid initial state `f0` and the trigger manifest is complete (`ManifestComplete tm isR isN`),
    then EVERY trace of call-graph-reachable actions (`runRtGraph tm (reach fp)`) yields `obsEq`
    final states and IDENTICAL observation logs between `.specialized` and `.portable` runtimes. -/
theorem featureReach_sound_bisim_trace
    (tm : TriggerSyms) (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) (hv : ValidFeature f0) (hmc : ManifestComplete tm isR isN)
    (tr : List RtAct) :
    let fp := featureReach isR isN reach f0
    let seen := reach fp
    RunObsEq (runRtGraph tm seen .specialized fp RtState.init tr)
             (runRtGraph tm seen .portable fp RtState.init tr) ∧
    runRtGraphObs tm seen .specialized fp RtState.init tr =
      runRtGraphObs tm seen .portable fp RtState.init tr := by
  intro fp seen
  have hrun := runRtGraph_bisim_from tm isR isN reach f0 hv hmc tr RtState.init RtState.init
    rfl (init_featureRtInv fp)
  refine ⟨hrun, ?_⟩
  unfold runRtGraphObs
  cases hr1 : runRtGraph tm seen .specialized fp RtState.init tr with
  | none =>
    cases hr2 : runRtGraph tm seen .portable fp RtState.init tr with
    | none => rfl
    | some _ => rw [hr1, hr2] at hrun; exact hrun.elim
  | some q1 =>
    cases hr2 : runRtGraph tm seen .portable fp RtState.init tr with
    | none => rw [hr1, hr2] at hrun; exact hrun.elim
    | some q2 =>
      rw [hr1, hr2] at hrun; simp [hrun.2]

/-- End-to-end soundness instantiated on any concrete finite `CallGraph` and compilation target:
    combines `initialFeature_valid`, `concreteReach_featureReach_optimal`, and
    `featureReach_sound_bisim_trace`. -/
theorem concreteReach_sound_bisim_trace
    (G : CallGraph) (roots : List SymId) (steps : Nat)
    (tm : TriggerSyms) (isR isN : SymId → Bool) (hmc : ManifestComplete tm isR isN)
    (tk : TargetKind) (stockNodeRef : Bool) (tr : List RtAct) :
    let f0 := initialFeature tk stockNodeRef
    let fp := featureReach isR isN (concreteReach G roots steps) f0
    let seen := concreteReach G roots steps fp
    runRtGraphObs tm seen .specialized fp RtState.init tr =
      runRtGraphObs tm seen .portable fp RtState.init tr :=
  (featureReach_sound_bisim_trace tm isR isN (concreteReach G roots steps)
    (initialFeature tk stockNodeRef) (initialFeature_valid tk stockNodeRef) hmc tr).2

/-! ### 1.7 Pillar 1 Graph-Derived Mutation Counterexamples -/

/-- Mutated `reachStep` omitting the `|| node1` implication in `reactor1`
    (`src/xa_acr_driver.aln:685`). -/
def reachStepNoNodeImpliesR (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f : FeatureState) : FeatureState :=
  let seen := reach f
  let node1 := f.hasNode || seen.any isN
  let reactor1 := f.hasReactor || seen.any isR
  ⟨reactor1, node1⟩

/-- Bounded fixed-point loop for mutated `reachStepNoNodeImpliesR`. -/
def featureReachFuelNoNodeImpliesR (isR isN : SymId → Bool) (reach : FeatureState → List SymId) :
    Nat → FeatureState → FeatureState
  | 0, f => f
  | fuel + 1, f =>
    let f1 := reachStepNoNodeImpliesR isR isN reach f
    if f1 = f then f else featureReachFuelNoNodeImpliesR isR isN reach fuel f1

/-- Mutated `featureReach` omitting `hasNode -> hasReactor`. -/
def featureReachNoNodeImpliesR (isR isN : SymId → Bool) (reach : FeatureState → List SymId)
    (f0 : FeatureState) : FeatureState :=
  featureReachFuelNoNodeImpliesR isR isN reach 3 f0

/-- Concrete trigger-symbol assignment shared by the Pillar 1 mutation counterexamples. -/
def mutTriggerSyms : TriggerSyms :=
  { symReactorEnsure := 10
    symReactorAddWaiter := 11
    symReactorSetPeerDl := 12
    symReactorMarkIo := 13
    symNodeConnect := 20
    symRmonAdd := 21
    symRwatchAttach := 22 }

/-- Faithful reactor manifest predicate on `mutTriggerSyms`. -/
def mutIsReactor (s : SymId) : Bool :=
  s == 10 || s == 11 || s == 12 || s == 13

/-- Faithful node manifest predicate on `mutTriggerSyms` (`rt_acr_node_*`, `rt_acr_rmon_add`,
    `rt_acr_rwatch_attach`). -/
def mutIsNode (s : SymId) : Bool :=
  s == 20 || s == 21 || s == 22

/-- Mutated node manifest predicate omitting the non-`"rt_acr_node_"`-prefixed helper `symRmonAdd`
    (`21`). -/
def mutIsNodeOmitRmon (s : SymId) : Bool :=
  s == 20 || s == 22

/-- Mutation 1 (model-level defense-in-depth negative control, derived from mutated
    `featureReachNoNodeImpliesR`): in the current live call graph, `rt_acr_node_connect`
    (`src/xa_acr_reactor_node.aln:1357`) and `rt_acr_node_send_remote` (`:303`) call
    `rt_acr_reactor_ensure` (`src/xa_acr_reactor.aln:909`, listed in `xa-acr-reactor-core-sigs`)
    ungated, so dropping `|| node1` at `src/xa_acr_driver.aln:685` is currently masked on the
    live call graph by the third disjunct. This model-level negative control shows why `|| node1`
    is essential defense-in-depth for any future or gated node helper that does not directly reach
    a reactor-manifest symbol: on `G_mut1` where `main` calls `nodeConnect` (`20`) and
    `rt_acr_reactor_ensure` (`10`) sits behind `.needsReactor`, the mutated analysis derives
    `fpBad = ⟨false, true⟩` (`¬ ValidFeature`). Running `[.nodeConnectPeer, .workerPreStealPoll false]`
    through `runRtGraph`:
    - `.portable` polls the registered peer socket fd and delivers `.fdEventDelivered`
      (`shardWaiters = 0`),
    - `.specialized` compiles out the poll (`acr-no-reactor`), emitting `.silent` and leaving the
      peer fd stranded (`shardWaiters = 1`, remote message never delivered).
    Meanwhile, faithful `featureReach` on the exact same `G_mut1` derives `FeatureState.top` and
    both modes emit `[.silent, .fdEventDelivered]`. -/
theorem mut1_model_control_omit_node_implies_reactor_hangs_delivery :
    let G : CallGraph := [(0, .always, 20), (20, .needsReactor, 10)]
    let reach := concreteReach G [0] 4
    let fpBad := featureReachNoNodeImpliesR mutIsReactor mutIsNode reach FeatureState.bot
    let fpGood := featureReach mutIsReactor mutIsNode reach FeatureState.bot
    let tr : List RtAct := [.nodeConnectPeer, .workerPreStealPoll false]
    fpBad = ⟨false, true⟩ ∧
    ¬ ValidFeature fpBad ∧
    fpGood = FeatureState.top ∧
    runRtGraphObs mutTriggerSyms (reach fpBad) .specialized fpBad RtState.init tr =
      some [.silent, .silent] ∧
    runRtGraphObs mutTriggerSyms (reach fpBad) .portable fpBad RtState.init tr =
      some [.silent, .fdEventDelivered] ∧
    runRtGraphObs mutTriggerSyms (reach fpGood) .specialized fpGood RtState.init tr =
      some [.silent, .fdEventDelivered] ∧
    runRtGraphObs mutTriggerSyms (reach fpGood) .portable fpGood RtState.init tr =
      some [.silent, .fdEventDelivered] := by
  refine ⟨by decide, fun h => Bool.false_ne_true (h rfl), by decide, by decide, by decide,
          by decide, by decide⟩

/-- Mutation 1 (model-level defense-in-depth negative control, state-level invariant breakdown):
    on `G_mut1` (where `rt_acr_reactor_ensure` sits behind `.needsReactor`), `featureReachNoNodeImpliesR`
    derives `fpBad = ⟨false, true⟩`, from which `nodeConnectPeer` reaches a state violating
    `NoReactorInv` (`reactorInited = true`, `shardWaiters = 1`) despite `fpBad.hasReactor = false`. -/
theorem mut1_model_control_omit_node_implies_reactor_breaks_inv :
    let G : CallGraph := [(0, .always, 20), (20, .needsReactor, 10)]
    let fpBad := featureReachNoNodeImpliesR mutIsReactor mutIsNode
      (concreteReach G [0] 4) FeatureState.bot
    ∃ s, RtReachable .specialized fpBad s ∧ ¬ NoReactorInv s := by
  refine ⟨{ RtState.init with reactorInited := true, peerConnected := true, shardWaiters := 1 },
          ?_, ?_⟩
  · exact RtReachable.step RtReachable.init (a := .nodeConnectPeer) (obs := .silent) (by decide)
  · intro h; exact Bool.false_ne_true h.1.symm

/-- Mutation 2 (model-level trigger-omission control, derived from mutated `mutIsNodeOmitRmon`):
    in the current live call graph, `rt_acr_rmon_add` is called only by `rt_acr_node_send_mon_req`
    (`src/xa_acr_reactor_node.aln:323,334`), which already matches the `"rt_acr_node_"` prefix
    check at `src/xa_acr_driver.aln:674`. This model-level negative control demonstrates why
    `xa-acr-reached-node-p` (`:675`) must explicitly list any non-`"rt_acr_node_"`-prefixed remote
    helper: on a graph `G_mut2` where `main` directly calls `symRmonAdd` (`21`) without a
    `rt_acr_node_*` wrapper, omitting `21` from `isNode` derives `fpBad = FeatureState.bot` while
    `21 ∈ reach fpBad`. Running `[.rmonAdd, .reapActorCleanup]` via `runRtGraph` then leaks
    `rmonHead = 1` in `.specialized` while `.portable` purges it (`rmonHead = 0, purgedRmon = 1`),
    whereas faithful `mutIsNode` derives `FeatureState.top` and both modes match! -/
theorem mut2_model_control_omit_nonprefix_node_trigger_leaks_on_exit :
    let G : CallGraph := [(0, .always, 21)]
    let reach := concreteReach G [0] 4
    let fpBad := featureReach mutIsReactor mutIsNodeOmitRmon reach FeatureState.bot
    let fpGood := featureReach mutIsReactor mutIsNode reach FeatureState.bot
    let tr : List RtAct := [.rmonAdd, .reapActorCleanup]
    fpBad = FeatureState.bot ∧
    fpGood = FeatureState.top ∧
    runRtGraph mutTriggerSyms (reach fpBad) .specialized fpBad RtState.init tr =
      some ({ RtState.init with rmonHead := 1 }, [.silent, .silent]) ∧
    runRtGraph mutTriggerSyms (reach fpBad) .portable fpBad RtState.init tr =
      some ({ RtState.init with rmonHead := 0, purgedRmon := 1 }, [.silent, .silent]) ∧
    runRtGraph mutTriggerSyms (reach fpGood) .specialized fpGood RtState.init tr =
      runRtGraph mutTriggerSyms (reach fpGood) .portable fpGood RtState.init tr := by decide +kernel

end TreeShakeSafety

/-! ============================================================================
    Section 2: Pillar 2 - Wave 13E Browser Network Partitioning & Fail-Closed
    Pool Safety (`HttpPoolIsolationSafety`)
    ============================================================================ -/

namespace HttpPoolIsolationSafety

/-- Byte-string representation as character lists (exact ASCII byte rules for code points `< 128`;
    multi-byte UTF-8 and raw non-UTF-8 binary strings are abstracted by character length). -/
abbrev Bytes := List Char

/-- Fixed-width (32-byte) hash function abstraction modeling SHA-256 WITHOUT assuming impossible
    global injectivity on an infinite domain (`List Char`). -/
structure FixedHash where
  digest : Bytes → Bytes
  fixedLen : ∀ x, (digest x).length = 32

/-- Global hash collision predicate on `d`: two distinct inputs mapping to the same digest.
    Proven unconditionally `True` for every `FixedHash` by pigeonhole (`every_fixedHash_collides`),
    so global `¬ HashCollision H.digest` is unsatisfiable (`global_noCollision_unsat`) and is NEVER
    assumed by any isolation theorem in this file; all reductions use localized `CollisionIn`. -/
def HashCollision (d : Bytes → Bytes) : Prop :=
  ∃ x y : Bytes, x ≠ y ∧ d x = d y

/-- Localized cryptographic hash collision over two finite preimage lists `xs` and `ys`:
    there exist distinct preimages `x ∈ xs` and `y ∈ ys` with equal digests `d x = d y`.
    Unlike global `HashCollision d`, `¬ CollisionIn d xs ys` is genuinely satisfiable and
    decidable on concrete finite preimage lists (witnessed on `concreteHash32` in
    `wit_site_a_vs_site_b_no_local_collision`). -/
def CollisionIn (d : Bytes → Bytes) (xs ys : List Bytes) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ ys, x ≠ y ∧ d x = d y

/-- Monotonicity of `CollisionIn`: enlarging either preimage list preserves any local collision. -/
theorem collisionIn_mono {d : Bytes → Bytes} {xs xs' ys ys' : List Bytes}
    (hxs : ∀ x, x ∈ xs → x ∈ xs') (hys : ∀ y, y ∈ ys → y ∈ ys')
    (hcol : CollisionIn d xs ys) : CollisionIn d xs' ys' := by
  obtain ⟨x, hx, y, hy, hne, heq⟩ := hcol
  exact ⟨x, hxs x hx, y, hys y hy, hne, heq⟩

/-- Any localized collision witnesses a global `HashCollision`. -/
theorem collisionIn_implies_global {d : Bytes → Bytes} {xs ys : List Bytes}
    (h : CollisionIn d xs ys) : HashCollision d := by
  obtain ⟨x, _, y, _, hne, heq⟩ := h
  exact ⟨x, y, hne, heq⟩

/-- Helper: Init-only finite pigeonhole principle on `Nat`: any map from `{0, ..., n}` into
    `{0, ..., n - 1}` collides on two distinct inputs. -/
private theorem php_nat : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i, i < n + 1 → f i < n) →
    ∃ i j, i < n + 1 ∧ j < n + 1 ∧ i ≠ j ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (by omega)) (by omega)
  | n + 1, f, hf => by
    by_cases hhit : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · obtain ⟨i, hi, heq⟩ := hhit
      exact ⟨i, n + 1, by omega, by omega, by omega, heq⟩
    · let c := f (n + 1)
      let g : Nat → Nat := fun i => if f i < c then f i else f i - 1
      have hg : ∀ i, i < n + 1 → g i < n := by
        intro i hi
        have hlt : f i < n + 1 := hf i (by omega)
        have hc : c < n + 1 := hf (n + 1) (by omega)
        have hne : f i ≠ c := fun h => hhit ⟨i, hi, h⟩
        dsimp only [g]
        split <;> omega
      obtain ⟨i, j, hi, hj, hij, hgeq⟩ := php_nat n g hg
      have hne_i : f i ≠ c := fun h => hhit ⟨i, hi, h⟩
      have hne_j : f j ≠ c := fun h => hhit ⟨j, hj, h⟩
      dsimp only [g] at hgeq
      have hfeq : f i = f j := by
        split at hgeq <;> split at hgeq <;> omega
      exact ⟨i, j, by omega, by omega, hij, hfeq⟩

/-- Helper: base-`2^32` positional encoding of `Bytes` into `Nat` (injective on fixed-length
    lists and bounded by `(2^32) ^ bs.length`). -/
private def encBytes : Bytes → Nat
  | [] => 0
  | c :: cs => c.toNat + 4294967296 * encBytes cs

/-- Helper: `encBytes bs` is strictly bounded by `4294967296 ^ bs.length`. -/
private theorem encBytes_lt : ∀ (bs : Bytes), encBytes bs < 4294967296 ^ bs.length
  | [] => by decide
  | c :: cs => by
    have hc : c.toNat < 4294967296 := c.val.toNat_lt
    have hcs : encBytes cs < 4294967296 ^ cs.length := encBytes_lt cs
    have hmul : 4294967296 * (encBytes cs + 1) ≤ 4294967296 * 4294967296 ^ cs.length :=
      Nat.mul_le_mul_left 4294967296 hcs
    have hpow : 4294967296 ^ (cs.length + 1) = 4294967296 * 4294967296 ^ cs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [encBytes, List.length_cons, hpow] <;> omega

/-- Helper: `encBytes` is injective on equal-length `Bytes` lists. -/
private theorem encBytes_inj : ∀ {xs ys : Bytes},
    xs.length = ys.length → encBytes xs = encBytes ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | cx :: xs, cy :: ys, hlen, heq => by
    have hcx : cx.toNat < 4294967296 := cx.val.toNat_lt
    have hcy : cy.toNat < 4294967296 := cy.val.toNat_lt
    simp only [encBytes] at heq
    have hnat : cx.toNat = cy.toNat := by omega
    have htl : encBytes xs = encBytes ys := by omega
    have hch : cx = cy := Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat))
    have hlen' : xs.length = ys.length := by simpa using hlen
    rw [hch, encBytes_inj hlen' htl]

/-- Pigeonhole regression guard: EVERY fixed-width 32-byte hash function `H : FixedHash` has a
    global collision on `Bytes`. This permanently guards against ever reintroducing vacuous
    global `¬ HashCollision H.digest` hypotheses. -/
theorem every_fixedHash_collides (H : FixedHash) : HashCollision H.digest := by
  let N : Nat := 4294967296 ^ 32
  let f : Nat → Nat := fun i => encBytes (H.digest (List.replicate i 'a'))
  have hf : ∀ i, i < N + 1 → f i < N := by
    intro i _; have hlt := encBytes_lt (H.digest (List.replicate i 'a'))
    rw [H.fixedLen] at hlt <;> omega
  obtain ⟨i, j, _, _, hij, hfeq⟩ := php_nat N f hf
  refine ⟨List.replicate i 'a', List.replicate j 'a', ?_, ?_⟩
  . simp_all
  · exact encBytes_inj (by rw [H.fixedLen, H.fixedLen]) hfeq

/-- Regression guard corollary: global `¬ HashCollision H.digest` is provably uninhabited for
    every `H : FixedHash`. -/
theorem global_noCollision_unsat (H : FixedHash) : ¬ (¬ HashCollision H.digest) :=
  fun hcr => hcr (every_fixedHash_collides H)

/-- Helper: lowercase hex digit for `n % 16`. -/
private def hexDigit (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Helper: fixed-length (`k`-character) hex encoding of `n`. -/
private def natToHexAux : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => hexDigit n :: natToHexAux k (n / 16)

/-- Helper: `natToHexAux k n` always has exact length `k`. -/
private theorem natToHexAux_length : ∀ k n, (natToHexAux k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (natToHexAux_length k (n / 16))

/-- Helper: concrete rolling byte-mixing lane (mod `2^32`) used by `concreteHash32`. -/
private def mixBytes32 (seed : Nat) (bs : Bytes) : Nat :=
  bs.foldl (fun acc c => (acc * 131 + c.toNat + 1) % 4294967296) seed

/-- Concrete inhabited `FixedHash` instance (4 independent 32-bit mixing lanes -> 32 hex chars),
    used to witness `fixedHash_inhabited`, check localized collision-freeness via `decide +kernel`,
    and instantiate `cross_site_psk_never_shared` non-vacuously in Section 3. -/
def concreteHash32 : FixedHash where
  digest bs :=
    natToHexAux 8 (mixBytes32 0x811c9dc5 bs) ++
    natToHexAux 8 (mixBytes32 0x9e3779b9 bs) ++
    natToHexAux 8 (mixBytes32 0x243f6a88 bs) ++
    natToHexAux 8 (mixBytes32 0xb7e15162 bs)
  fixedLen bs := by
    simp [natToHexAux_length]

/-- Non-vacuity theorem: `FixedHash` is constructively inhabited (ruling out vacuous
    hash-hypothesis assumptions). -/
theorem fixedHash_inhabited : Nonempty FixedHash := ⟨concreteHash32⟩

/-- Prefix injectivity for equal-length list concatenation. -/
theorem fixed_append_inj {α : Type} {a1 a2 b1 b2 : List α}
    (hlen : a1.length = a2.length) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 :=
  ⟨List.append_inj_left heq hlen, List.append_inj_right heq hlen⟩

/-- Suffix injectivity for equal-length list concatenation. -/
theorem fixed_append_inj_right {α : Type} {a1 a2 b1 b2 : List α}
    (hlen : b1.length = b2.length) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  have hrev : b1.reverse ++ a1.reverse = b2.reverse ++ a2.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, heq]
  have hrlen : b1.reverse.length = b2.reverse.length := by simp [hlen]
  have ⟨hb, ha⟩ := fixed_append_inj hrlen hrev
  exact ⟨List.reverse_inj.mp ha, List.reverse_inj.mp hb⟩

/-- Localized collision extraction on a single digest equality: equal digests imply either equal
    inputs or a `CollisionIn H.digest [x1] [x2]` directly on `(x1, x2)`. -/
theorem hash_eq_or_local_collision (H : FixedHash) {x1 x2 : Bytes}
    (heq : H.digest x1 = H.digest x2) : x1 = x2 ∨ CollisionIn H.digest [x1] [x2] := by
  by_cases hx : x1 = x2
  · exact Or.inl hx
  · exact Or.inr ⟨x1, by simp, x2, by simp, hx, heq⟩

/-- Stripping one leading fixed-width `H.digest` block yields exact tail equality AND either input
    equality or an explicit localized collision `CollisionIn H.digest [x1] [x2]`. -/
theorem hash_append_inj (H : FixedHash) {x1 x2 b1 b2 : Bytes}
    (heq : H.digest x1 ++ b1 = H.digest x2 ++ b2) :
    b1 = b2 ∧ (x1 = x2 ∨ CollisionIn H.digest [x1] [x2]) := by
  have hlen : (H.digest x1).length = (H.digest x2).length := by rw [H.fixedLen, H.fixedLen]
  have ⟨hh, hb⟩ := fixed_append_inj hlen heq
  exact ⟨hb, hash_eq_or_local_collision H hh⟩

/-- Exact finite list of `H.digest` preimages evaluated when hashing a key-value pair list. -/
def pairListHashInputs (xs : List (String × String)) : List Bytes :=
  xs.flatMap (fun kv => [kv.1.toList, kv.2.toList])

/-- Localized collision-extraction reduction for key-value digest lists: equal concatenations of
    `H.digest k ++ H.digest v` blocks (each 64 bytes) imply either identical key-value lists or a
    localized `CollisionIn H.digest (pairListHashInputs xs) (pairListHashInputs ys)`. -/
theorem hash_pair_list_inj (H : FixedHash) :
    ∀ (xs ys : List (String × String)),
      xs.flatMap (fun kv => H.digest kv.1.toList ++ H.digest kv.2.toList) =
      ys.flatMap (fun kv => H.digest kv.1.toList ++ H.digest kv.2.toList) →
      xs = ys ∨ CollisionIn H.digest (pairListHashInputs xs) (pairListHashInputs ys)
  | [], [], _ => Or.inl rfl
  | [], (ky, vy) :: ys, h => by
    have hlen := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
      H.fixedLen] at hlen
    omega
  | (kx, vx) :: xs, [], h => by
    have hlen := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
      H.fixedLen] at hlen
    omega
  | (kx, vx) :: xs, (ky, vy) :: ys, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    have ⟨hrest1, hk⟩ := hash_append_inj H h
    rcases hk with hk | hcol
    · have ⟨hrest2, hv⟩ := hash_append_inj H hrest1
      rcases hv with hv | hcol
      · rcases hash_pair_list_inj H xs ys hrest2 with htail | hcol
        · left
          have hkx : kx = ky := String.toList_inj.mp hk
          have hvx : vx = vy := String.toList_inj.mp hv
          rw [hkx, hvx, htail]
        · exact Or.inr (collisionIn_mono
            (fun z hz => by
              simp only [pairListHashInputs, List.flatMap_cons, List.mem_append]
              exact Or.inr hz)
            (fun z hz => by
              simp only [pairListHashInputs, List.flatMap_cons, List.mem_append]
              exact Or.inr hz) hcol)
      · exact Or.inr (collisionIn_mono
          (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [pairListHashInputs])
          (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [pairListHashInputs])
          hcol)
    · exact Or.inr (collisionIn_mono
        (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [pairListHashInputs])
        (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [pairListHashInputs])
        hcol)

/-- Canonical reversed ASCII decimal encoding of a natural number. -/
def natDecRev (n : Nat) : Bytes :=
  if h : n < 10 then [Char.ofNat (48 + n)]
  else Char.ofNat (48 + n % 10) :: natDecRev (n / 10)
termination_by n
decreasing_by omega

/-- Canonical ASCII decimal encoding of a natural number (matching `(str port)` / `(str cap)`). -/
def natDec (n : Nat) : Bytes := (natDecRev n).reverse

/-- Helper: ASCII digit `Char.ofNat (48 + d)` is injective for `d < 10`. -/
private theorem digit_char_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (heq : Char.ofNat (48 + a) = Char.ofNat (48 + b)) : a = b := by
  have hall : ∀ x < 10, ∀ y < 10, Char.ofNat (48 + x) = Char.ofNat (48 + y) → x = y := by decide
  exact hall a ha b hb heq

/-- Helper: `natDecRev` is never empty. -/
private theorem natDecRev_ne_nil (n : Nat) : natDecRev n ≠ [] := by
  grind [natDecRev]

/-- `natDecRev` is injective on `Nat`. -/
theorem natDecRev_inj : ∀ n m : Nat, natDecRev n = natDecRev m → n = m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m heq; rw [natDecRev.eq_def n, natDecRev.eq_def m] at heq
    by_cases hn : n < 10 <;> by_cases hm : m < 10
    · simp only [hn, hm, ↓reduceDIte, List.cons.injEq, and_true] at heq
      exact digit_char_inj hn hm heq
    · simp only [hn, hm, ↓reduceDIte, List.cons.injEq] at heq
      exact (natDecRev_ne_nil (m / 10) heq.2.symm).elim
    · simp only [hn, hm, ↓reduceDIte, List.cons.injEq] at heq
      exact (natDecRev_ne_nil (n / 10) heq.2).elim
    · simp only [hn, hm, ↓reduceDIte, List.cons.injEq] at heq
      have hmod : n % 10 = m % 10 :=
        digit_char_inj (Nat.mod_lt n (by decide)) (Nat.mod_lt m (by decide)) heq.1
      have hdiv : n / 10 = m / 10 := ih (n / 10) (by omega) (m / 10) heq.2
      omega

/-- `natDec` is injective on `Nat`: distinct ports or response caps always have distinct decimal
    byte encodings. -/
theorem natDec_inj {n m : Nat} (h : natDec n = natDec m) : n = m :=
  natDecRev_inj n m (List.reverse_inj.mp h)

/-! ### 2.2 Canonical Sorted TLS Option Maps & `tls-scope-digest` (`lib/acr_http_pool.aln:142-183`) -/

/-- Association-list map for TLS symbol options `(map sym str)`. -/
abbrev OptMap := List (String × String)

/-- Lookup the first binding for key `k` in `m`. -/
def lookupOpt : OptMap → String → Option String
  | [], _ => none
  | (k', v) :: rest, k => if k' = k then some v else lookupOpt rest k

/-- Lookup with default value (`get-or`). -/
def lookupOptOr (m : OptMap) (k dflt : String) : String :=
  match lookupOpt m k with
  | some v => v
  | none => dflt

/-- Delete all bindings for key `k` (`del`). -/
def delOpt (m : OptMap) (k : String) : OptMap :=
  m.filter (fun kv => kv.1 != k)

/-- Put `(k, v)` replacing any prior binding for `k` (`put`). -/
def putOpt (m : OptMap) (k v : String) : OptMap :=
  (k, v) :: delOpt m k

/-- Overlay `src` onto `dst` (`merge-sym-map`, `lib/acr_http_pool.aln:927`). -/
def mergeOpts (dst src : OptMap) : OptMap :=
  src.foldl (fun acc kv => putOpt acc kv.1 kv.2) dst

/-- Looking up `k` after `delOpt m k` always returns `none`. -/
theorem lookupOpt_delOpt_same (m : OptMap) (k : String) :
    lookupOpt (delOpt m k) k = none := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    cases kv with
    | mk k' v' =>
      by_cases h : k' = k
      · subst h; simp only [delOpt, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact ih
      . simp_all [delOpt, lookupOpt]

/-- Looking up `k2 ≠ k1` after `delOpt m k1` is unchanged. -/
theorem lookupOpt_delOpt_other (m : OptMap) {k1 k2 : String} (hne : k2 ≠ k1) :
    lookupOpt (delOpt m k1) k2 = lookupOpt m k2 := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    cases kv with
    | mk k' v' =>
      by_cases h1 : k' = k1
      · subst h1
        have h12 : k' ≠ k2 := Ne.symm hne
        simp only [delOpt, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          lookupOpt, h12] <;> trivial
      . have hb : (k' != k1) = true := bne_iff_ne.mpr h1; by_cases h2 : k' = k2
        · subst h2; simp only [delOpt, List.filter_cons, hb, ↓reduceIte, lookupOpt]
        . simp only [delOpt, List.filter_cons, hb, reduceIte, lookupOpt, h2]; exact ih

/-- Looking up `k` after `putOpt m k v` returns `some v`. -/
theorem lookupOpt_putOpt_same (m : OptMap) (k v : String) :
    lookupOpt (putOpt m k v) k = some v := by simp [lookupOpt, putOpt]

/-- Looking up `k2 ≠ k1` after `putOpt m k1 v` returns `lookupOpt m k2`. -/
theorem lookupOpt_putOpt_other (m : OptMap) {k1 k2 : String} (v : String) (hne : k2 ≠ k1) :
    lookupOpt (putOpt m k1 v) k2 = lookupOpt m k2 := by grind [lookupOpt, putOpt, lookupOpt_delOpt_other]

/-- Deleting the same key twice is idempotent. -/
theorem delOpt_idem (m : OptMap) (k : String) :
    delOpt (delOpt m k) k = delOpt m k := by simp [delOpt]

/-- Deleting `k` after `putOpt m k v` equals `delOpt m k`. -/
theorem delOpt_putOpt_same (m : OptMap) (k v : String) :
    delOpt (putOpt m k v) k = delOpt m k := by simp [delOpt, putOpt]

/-- Deleting two distinct keys commutes. -/
theorem delOpt_comm (m : OptMap) (k1 k2 : String) :
    delOpt (delOpt m k1) k2 = delOpt (delOpt m k2) k1 := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    cases kv with
    | mk k' v' =>
      by_cases h1 : k' = k1 <;> by_cases h2 : k' = k2
      . simp_all
      . subst h1; have hb2 : (k' != k2) = true := bne_iff_ne.mpr h2
        simp only [delOpt, List.filter_cons, bne_self_eq_false, hb2, Bool.false_eq_true, reduceIte] <;> trivial
      . subst h2; have hb1 : (k' != k1) = true := bne_iff_ne.mpr h1
        simp only [delOpt, List.filter_cons, bne_self_eq_false, hb1, Bool.false_eq_true, reduceIte] <;> trivial
      · have hb1 : (k' != k1) = true := bne_iff_ne.mpr h1
        have hb2 : (k' != k2) = true := bne_iff_ne.mpr h2
        simp only [delOpt, List.filter_cons, hb1, hb2, ↓reduceIte]
        exact congrArg (List.cons (k', v')) ih

/-- Lexicographic order on `Bytes` matching `str-lt-loop` (`lib/acr_http_pool.aln:142-149`). -/
def bytesLt : Bytes → Bytes → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat > b.toNat then false
    else bytesLt as bs

/-- String comparison matching `str-lt-loop`. -/
def strLt (a b : String) : Bool := bytesLt a.toList b.toList

/-- Insert `(k, v)` into a key-sorted map, replacing any existing entry with key `k`. -/
def insertCanon (k v : String) : OptMap → OptMap
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k = k' then (k, v) :: rest
    else if strLt k k' then (k, v) :: (k', v') :: rest
    else (k', v') :: insertCanon k v rest

/-- Canonical sorted map (strictly ascending unique keys, matching `sort-sym-keys` on `(map sym str)`). -/
def canonize : OptMap → OptMap
  | [] => []
  | (k, v) :: rest => insertCanon k v (canonize rest)

/-- Helper: `insertCanon k v xs` preserves `lookupOpt` at `k`. -/
private theorem lookupOpt_insertCanon_same (k v : String) :
    ∀ xs, lookupOpt (insertCanon k v xs) k = some v
  | [] => by simp [insertCanon, lookupOpt]
  | (k', v') :: rest => by
    unfold insertCanon
    by_cases heq : k = k'
    · subst heq; simp [lookupOpt]
    · by_cases hlt : strLt k k'
      · simp [heq, hlt, lookupOpt]
      · simp [heq, hlt, lookupOpt, Ne.symm heq, lookupOpt_insertCanon_same k v rest]

/-- Helper: `insertCanon k1 v xs` preserves `lookupOpt` at any `k2 ≠ k1`. -/
private theorem lookupOpt_insertCanon_other (k1 v : String) {k2 : String} (hne : k2 ≠ k1) :
    ∀ xs, lookupOpt (insertCanon k1 v xs) k2 = lookupOpt xs k2
  | [] => by simp [insertCanon, lookupOpt, Ne.symm hne]
  | (k', v') :: rest => by
    unfold insertCanon
    by_cases heq : k1 = k'
    · subst heq; simp [lookupOpt, Ne.symm hne]
    · by_cases hlt : strLt k1 k'
      · simp [heq, hlt, lookupOpt, Ne.symm hne]
      · by_cases h2 : k' = k2
        · subst h2; simp [heq, hlt, lookupOpt]
        · simp [heq, hlt, lookupOpt, h2, lookupOpt_insertCanon_other k1 v hne rest]

/-- `canonize` preserves every key lookup (`lookupOpt (canonize m) k = lookupOpt m k`). -/
theorem lookupOpt_canonize (m : OptMap) (k : String) :
    lookupOpt (canonize m) k = lookupOpt m k := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    cases kv with
    | mk k' v' =>
      by_cases h : k' = k
      · subst h; simp [canonize, lookupOpt, lookupOpt_insertCanon_same]
      · simp [canonize, lookupOpt, h, lookupOpt_insertCanon_other k' v' (Ne.symm h), ih]

/-- Exact normalization inside `tls-scope-digest` (`lib/acr_http_pool.aln:175-180`):
    strips transient `'session-ticket` and `'timeout-ms`, installs canonical `'sni`, `'alpn`,
    and `'insecure-skip-verify`, and sorts keys deterministically. -/
def normalizeTlsScopeOpts (host : String) (topts : OptMap) (alpn : String) : OptMap :=
  let sni := lookupOptOr topts "sni" host
  let insec := if lookupOptOr topts "insecure-skip-verify" "false" == "true" then "true" else "false"
  let m0 := delOpt (delOpt topts "session-ticket") "timeout-ms"
  let m1 := putOpt (putOpt (putOpt m0 "sni" sni) "alpn" alpn) "insecure-skip-verify" insec
  canonize m1

/-- Preimage buffer hashed by `tlsScopeDigest` (`lib/acr_http_pool.aln:175-183`). -/
def tlsScopeDigestBody (H : FixedHash) (scheme host : String) (port : Nat)
    (topts : OptMap) (alpn : String) : Bytes :=
  let sorted := normalizeTlsScopeOpts host topts alpn
  let hdr := "alien-http-pool-tls-scope-v1".toList ++
             H.digest scheme.toList ++ H.digest host.toList ++ H.digest (natDec port)
  let body := sorted.flatMap (fun kv => H.digest kv.1.toList ++ H.digest kv.2.toList)
  hdr ++ body

/-- Exact model of `tls-scope-digest` (`lib/acr_http_pool.aln:175-183`). -/
def tlsScopeDigest (H : FixedHash) (scheme host : String) (port : Nat)
    (topts : OptMap) (alpn : String) : Bytes :=
  H.digest (tlsScopeDigestBody H scheme host port topts alpn)

/-- Exact finite list of every `Bytes` preimage evaluated by `H.digest` inside `tlsScopeDigest`. -/
def tlsScopeHashInputs (H : FixedHash) (scheme host : String) (port : Nat)
    (topts : OptMap) (alpn : String) : List Bytes :=
  tlsScopeDigestBody H scheme host port topts alpn ::
  scheme.toList :: host.toList :: natDec port ::
  pairListHashInputs (normalizeTlsScopeOpts host topts alpn)

/-- `tlsScopeDigest` unconditionally produces a fixed 32-byte digest for any `FixedHash`. -/
theorem tlsScopeDigest_fixedLen (H : FixedHash) (scheme host : String) (port : Nat)
    (topts : OptMap) (alpn : String) :
    (tlsScopeDigest H scheme host port topts alpn).length = 32 :=
  H.fixedLen _

/-- Localized collision-extraction reduction for `tlsScopeDigest`: equal digests imply either
    identical `(scheme, host, port, normalizeTlsScopeOpts)` OR a concrete localized collision
    `CollisionIn H.digest (tlsScopeHashInputs ...) (tlsScopeHashInputs ...)` among the actual
    finite preimages hashed by `tlsScopeDigest`. -/
theorem tlsScopeDigest_inj (H : FixedHash) {s1 s2 h1 h2 a1 a2 : String} {p1 p2 : Nat}
    {t1 t2 : OptMap}
    (heq : tlsScopeDigest H s1 h1 p1 t1 a1 = tlsScopeDigest H s2 h2 p2 t2 a2) :
    (s1 = s2 ∧ h1 = h2 ∧ p1 = p2 ∧
     normalizeTlsScopeOpts h1 t1 a1 = normalizeTlsScopeOpts h2 t2 a2) ∨
    CollisionIn H.digest
      (tlsScopeHashInputs H s1 h1 p1 t1 a1)
      (tlsScopeHashInputs H s2 h2 p2 t2 a2) := by
  rcases hash_eq_or_local_collision H heq with hin | hcol
  . dsimp only [tlsScopeDigestBody] at hin; simp only [List.append_assoc] at hin
    have hdom : ("alien-http-pool-tls-scope-v1".toList).length =
        ("alien-http-pool-tls-scope-v1".toList).length := rfl
    have ⟨_, r1⟩ := fixed_append_inj hdom hin
    have ⟨r2, hs⟩ := hash_append_inj H r1
    rcases hs with hs | hcol
    · have ⟨r3, hh⟩ := hash_append_inj H r2
      rcases hh with hh | hcol
      · have ⟨r4, hp⟩ := hash_append_inj H r3
        rcases hp with hp | hcol
        · rcases hash_pair_list_inj H _ _ r4 with hsorted | hcol
          · exact Or.inl ⟨String.toList_inj.mp hs, String.toList_inj.mp hh, natDec_inj hp, hsorted⟩
          · exact Or.inr (collisionIn_mono
              (fun z hz => by simp [tlsScopeHashInputs, hz])
              (fun z hz => by simp [tlsScopeHashInputs, hz]) hcol)
        · exact Or.inr (collisionIn_mono
            (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
            (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
            hcol)
      · exact Or.inr (collisionIn_mono
          (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
          (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
          hcol)
    · exact Or.inr (collisionIn_mono
        (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
        (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
        hcol)
  · exact Or.inr (collisionIn_mono
      (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
      (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [tlsScopeHashInputs])
      hcol)

/-- Looking up `"sni"` in `normalizeTlsScopeOpts` returns `lookupOptOr topts "sni" host`. -/
theorem normalizeTls_lookup_sni (host : String) (topts : OptMap) (alpn : String) :
    lookupOpt (normalizeTlsScopeOpts host topts alpn) "sni" =
      some (lookupOptOr topts "sni" host) := by
  simp_all [normalizeTlsScopeOpts, lookupOpt_canonize, lookupOpt_putOpt_other, lookupOpt_putOpt_same]

/-- Looking up `"alpn"` in `normalizeTlsScopeOpts` returns `some alpn`. -/
theorem normalizeTls_lookup_alpn (host : String) (topts : OptMap) (alpn : String) :
    lookupOpt (normalizeTlsScopeOpts host topts alpn) "alpn" = some alpn := by
  simp_all [normalizeTlsScopeOpts, lookupOpt_canonize, lookupOpt_putOpt_other, lookupOpt_putOpt_same]

/-- Looking up `"insecure-skip-verify"` in `normalizeTlsScopeOpts` returns the canonical boolean. -/
theorem normalizeTls_lookup_insec (host : String) (topts : OptMap) (alpn : String) :
    lookupOpt (normalizeTlsScopeOpts host topts alpn) "insecure-skip-verify" =
      some (if lookupOptOr topts "insecure-skip-verify" "false" == "true" then "true" else "false") := by
  simp_all [normalizeTlsScopeOpts, lookupOpt_canonize, lookupOpt_putOpt_same]

/-- Looking up any security option `k ∉ {"session-ticket", "timeout-ms", "sni", "alpn",
    "insecure-skip-verify"}` (such as `"pin"`, `"ca-pem"`, `"client-cert-pem"`, `"client-key-pem"`)
    in `normalizeTlsScopeOpts` returns `lookupOpt topts k`. -/
theorem normalizeTls_lookup_security_opt (host : String) (topts : OptMap) (alpn k : String)
    (h1 : k ≠ "session-ticket") (h2 : k ≠ "timeout-ms") (h3 : k ≠ "sni")
    (h4 : k ≠ "alpn") (h5 : k ≠ "insecure-skip-verify") :
    lookupOpt (normalizeTlsScopeOpts host topts alpn) k = lookupOpt topts k := by
  simp_all [normalizeTlsScopeOpts, lookupOpt_canonize, lookupOpt_delOpt_other, lookupOpt_putOpt_other]

/-- Unconditional invariance (zero collision-resistance assumption): `tlsScopeDigest` is
    unchanged by inserting or modifying `'session-ticket`. -/
theorem tlsScopeDigest_ignores_sessionTicket (H : FixedHash) (scheme host : String) (port : Nat)
    (topts : OptMap) (alpn tkt : String) :
    tlsScopeDigest H scheme host port (putOpt topts "session-ticket" tkt) alpn =
      tlsScopeDigest H scheme host port topts alpn := by
  have hsni : lookupOptOr (putOpt topts "session-ticket" tkt) "sni" host =
      lookupOptOr topts "sni" host := by
    simp [lookupOptOr, lookupOpt_putOpt_other _ _ (by decide : "sni" ≠ "session-ticket")]
  have hinsec : lookupOptOr (putOpt topts "session-ticket" tkt) "insecure-skip-verify" "false" =
      lookupOptOr topts "insecure-skip-verify" "false" := by
    simp [lookupOptOr, lookupOpt_putOpt_other _ _ (by decide : "insecure-skip-verify" ≠ "session-ticket")]
  simp [tlsScopeDigest, tlsScopeDigestBody, normalizeTlsScopeOpts, hsni, hinsec, delOpt_putOpt_same]

/-- Unconditional invariance (zero collision-resistance assumption): `tlsScopeDigest` is
    unchanged by inserting or modifying `'timeout-ms`. -/
theorem tlsScopeDigest_ignores_timeoutMs (H : FixedHash) (scheme host : String) (port : Nat)
    (topts : OptMap) (alpn tmo : String) :
    tlsScopeDigest H scheme host port (putOpt topts "timeout-ms" tmo) alpn =
      tlsScopeDigest H scheme host port topts alpn := by
  have hsni : lookupOptOr (putOpt topts "timeout-ms" tmo) "sni" host =
      lookupOptOr topts "sni" host := by
    simp [lookupOptOr, lookupOpt_putOpt_other _ _ (by decide : "sni" ≠ "timeout-ms")]
  have hinsec : lookupOptOr (putOpt topts "timeout-ms" tmo) "insecure-skip-verify" "false" =
      lookupOptOr topts "insecure-skip-verify" "false" := by
    simp [lookupOptOr, lookupOpt_putOpt_other _ _ (by decide : "insecure-skip-verify" ≠ "timeout-ms")]
  have hdel : delOpt (delOpt (putOpt topts "timeout-ms" tmo) "session-ticket") "timeout-ms" =
      delOpt (delOpt topts "session-ticket") "timeout-ms" := by
    rw [delOpt_comm, delOpt_putOpt_same, delOpt_comm]
  simp [tlsScopeDigest, tlsScopeDigestBody, normalizeTlsScopeOpts, hsni, hinsec, hdel]

/-- Localized collision-extraction isolation for `'alpn`: differing ALPN values produce distinct
    `tlsScopeDigest` values unless `H.digest` collides on their finite `tlsScopeHashInputs`. -/
theorem tlsScopeDigest_alpn_isolated (H : FixedHash) (scheme host : String) (port : Nat)
    (t1 t2 : OptMap) {a1 a2 : String}
    (hcr : ¬ CollisionIn H.digest
      (tlsScopeHashInputs H scheme host port t1 a1)
      (tlsScopeHashInputs H scheme host port t2 a2))
    (hne : a1 ≠ a2) :
    tlsScopeDigest H scheme host port t1 a1 ≠ tlsScopeDigest H scheme host port t2 a2 := by
  intro heq
  rcases tlsScopeDigest_inj H heq with ⟨_, _, _, hnorm⟩ | hcol
  · have hl := congrArg (fun m => lookupOpt m "alpn") hnorm
    rw [normalizeTls_lookup_alpn, normalizeTls_lookup_alpn] at hl <;> simp_all
  · exact hcr hcol

/-- Localized collision-extraction isolation for `'sni`: differing effective SNI values produce
    distinct `tlsScopeDigest` values unless `H.digest` collides on their finite
    `tlsScopeHashInputs`. -/
theorem tlsScopeDigest_sni_isolated (H : FixedHash) (scheme host : String) (port : Nat)
    (t1 t2 : OptMap) (alpn : String)
    (hcr : ¬ CollisionIn H.digest
      (tlsScopeHashInputs H scheme host port t1 alpn)
      (tlsScopeHashInputs H scheme host port t2 alpn))
    (hne : lookupOptOr t1 "sni" host ≠ lookupOptOr t2 "sni" host) :
    tlsScopeDigest H scheme host port t1 alpn ≠ tlsScopeDigest H scheme host port t2 alpn := by
  intro heq
  rcases tlsScopeDigest_inj H heq with ⟨_, _, _, hnorm⟩ | hcol
  · have hl := congrArg (fun m => lookupOpt m "sni") hnorm
    rw [normalizeTls_lookup_sni, normalizeTls_lookup_sni] at hl <;> simp_all
  · exact hcr hcol

/-- Localized collision-extraction isolation for `'pin`: differing pin policies produce distinct
    `tlsScopeDigest` values unless `H.digest` collides on their finite `tlsScopeHashInputs`. -/
theorem tlsScopeDigest_pin_isolated (H : FixedHash) (scheme host : String) (port : Nat)
    (t1 t2 : OptMap) (alpn : String)
    (hcr : ¬ CollisionIn H.digest
      (tlsScopeHashInputs H scheme host port t1 alpn)
      (tlsScopeHashInputs H scheme host port t2 alpn))
    (hne : lookupOpt t1 "pin" ≠ lookupOpt t2 "pin") :
    tlsScopeDigest H scheme host port t1 alpn ≠ tlsScopeDigest H scheme host port t2 alpn := by
  intro heq
  rcases tlsScopeDigest_inj H heq with ⟨_, _, _, hnorm⟩ | hcol
  · have hl := congrArg (fun m => lookupOpt m "pin") hnorm
    rw [normalizeTls_lookup_security_opt _ _ _ "pin" (by decide) (by decide) (by decide) (by decide) (by decide),
        normalizeTls_lookup_security_opt _ _ _ "pin" (by decide) (by decide) (by decide) (by decide) (by decide)] at hl
    exact hne hl
  · exact hcr hcol

/-- Localized collision-extraction isolation for `'ca-pem`: differing CA trust anchors produce
    distinct `tlsScopeDigest` values unless `H.digest` collides on their finite
    `tlsScopeHashInputs`. -/
theorem tlsScopeDigest_caPem_isolated (H : FixedHash) (scheme host : String) (port : Nat)
    (t1 t2 : OptMap) (alpn : String)
    (hcr : ¬ CollisionIn H.digest
      (tlsScopeHashInputs H scheme host port t1 alpn)
      (tlsScopeHashInputs H scheme host port t2 alpn))
    (hne : lookupOpt t1 "ca-pem" ≠ lookupOpt t2 "ca-pem") :
    tlsScopeDigest H scheme host port t1 alpn ≠ tlsScopeDigest H scheme host port t2 alpn := by
  intro heq
  rcases tlsScopeDigest_inj H heq with ⟨_, _, _, hnorm⟩ | hcol
  · have hl := congrArg (fun m => lookupOpt m "ca-pem") hnorm
    rw [normalizeTls_lookup_security_opt _ _ _ "ca-pem" (by decide) (by decide) (by decide) (by decide) (by decide),
        normalizeTls_lookup_security_opt _ _ _ "ca-pem" (by decide) (by decide) (by decide) (by decide) (by decide)] at hl
    exact hne hl
  · exact hcr hcol

/-- Localized collision-extraction isolation for `'client-cert-pem`: differing mTLS identities
    produce distinct `tlsScopeDigest` values unless `H.digest` collides on their finite
    `tlsScopeHashInputs`. -/
theorem tlsScopeDigest_clientCert_isolated (H : FixedHash) (scheme host : String) (port : Nat)
    (t1 t2 : OptMap) (alpn : String)
    (hcr : ¬ CollisionIn H.digest
      (tlsScopeHashInputs H scheme host port t1 alpn)
      (tlsScopeHashInputs H scheme host port t2 alpn))
    (hne : lookupOpt t1 "client-cert-pem" ≠ lookupOpt t2 "client-cert-pem") :
    tlsScopeDigest H scheme host port t1 alpn ≠ tlsScopeDigest H scheme host port t2 alpn := by
  intro heq
  rcases tlsScopeDigest_inj H heq with ⟨_, _, _, hnorm⟩ | hcol
  · have hl := congrArg (fun m => lookupOpt m "client-cert-pem") hnorm
    rw [normalizeTls_lookup_security_opt _ _ _ "client-cert-pem" (by decide) (by decide) (by decide) (by decide) (by decide),
        normalizeTls_lookup_security_opt _ _ _ "client-cert-pem" (by decide) (by decide) (by decide) (by decide) (by decide)] at hl
    exact hne hl
  · exact hcr hcol

/-! ### 2.3 Domain-Separated `dial-origin-key` vs Legacy `origin-key-for` (`lib/acr_http_pool.aln:186-222`) -/

/-- Exact model of legacy `origin-key-for` (`lib/acr_http_pool.aln:186-192`). -/
def legacyOriginKey (H : FixedHash) (scheme host : String) (port : Nat) (topts : OptMap) : Bytes :=
  if scheme = "https" then
    "https://".toList ++ host.toList ++ ":".toList ++ natDec port ++ "#".toList ++
      tlsScopeDigest H "https" host port topts "http/1.1"
  else if scheme = "h2" then
    "h2://".toList ++ host.toList ++ ":".toList ++ natDec port ++ "#".toList ++
      tlsScopeDigest H "h2" host port topts "h2"
  else
    scheme.toList ++ "://".toList ++ host.toList ++ ":".toList ++ natDec port

/-- TLS digest component computed inside `dial-origin-key` (`lib/acr_http_pool.aln:216-219`). -/
def dialTlsDigest (H : FixedHash) (scheme ip : String) (port : Nat) (topts : OptMap) : Bytes :=
  if scheme = "https" then tlsScopeDigest H "https" ip port topts "http/1.1"
  else if scheme = "h2" then tlsScopeDigest H "h2" ip port topts "h2"
  else []

/-- Exact finite list of `H.digest` preimages evaluated inside `dialTlsDigest`. -/
def dialTlsHashInputs (H : FixedHash) (scheme ip : String) (port : Nat)
    (topts : OptMap) : List Bytes :=
  if scheme = "https" then tlsScopeHashInputs H "https" ip port topts "http/1.1"
  else if scheme = "h2" then tlsScopeHashInputs H "h2" ip port topts "h2"
  else []

/-- Outer preimage buffer hashed by `dialOriginKey` (`lib/acr_http_pool.aln:214-222`). -/
def dialOriginKeyBody (H : FixedHash) (scheme ip : String) (port : Nat)
    (auth part : String) (topts : OptMap) (cap : Nat) : Bytes :=
  let tlsD := dialTlsDigest H scheme ip port topts
  "alien-http-pool-dial-v1".toList ++
  H.digest scheme.toList ++
  H.digest ip.toList ++
  H.digest (natDec port) ++
  H.digest auth.toList ++
  H.digest part.toList ++
  H.digest tlsD ++
  H.digest (natDec cap)

/-- Exact model of `dial-origin-key` (`lib/acr_http_pool.aln:214-222`): domain-separated `"dial:"`
    prefix plus fixed-width SHA-256 of all 7 individually hashed components. -/
def dialOriginKey (H : FixedHash) (scheme ip : String) (port : Nat)
    (auth part : String) (topts : OptMap) (cap : Nat) : Bytes :=
  let inner := H.digest (dialOriginKeyBody H scheme ip port auth part topts cap)
  "dial:".toList ++ scheme.toList ++ "://".toList ++ ip.toList ++ ":".toList ++
    natDec port ++ "#".toList ++ inner

/-- Exact finite list of every `Bytes` preimage evaluated by `H.digest` when computing
    `dialOriginKey` (outer body, all 7 top-level component inputs, plus nested `tlsScopeHashInputs`). -/
def dialHashInputs (H : FixedHash) (scheme ip : String) (port : Nat)
    (auth part : String) (topts : OptMap) (cap : Nat) : List Bytes :=
  dialOriginKeyBody H scheme ip port auth part topts cap ::
  scheme.toList :: ip.toList :: natDec port :: auth.toList :: part.toList ::
  dialTlsDigest H scheme ip port topts :: natDec cap ::
  dialTlsHashInputs H scheme ip port topts

/-- Unconditional pinned-vs-legacy disjointness (ZERO collision-resistance assumption): a
    `"dial:"`-prefixed pinned key NEVER equals a legacy `origin-key-for` key for any valid scheme
    (`"http"`, `"https"`, `"h2c"`, `"h2"`) and ANY `FixedHash` `H`. -/
theorem dial_disjoint_from_legacy (H : FixedHash) (s1 ip1 : String) (p1 : Nat)
    (auth part : String) (t1 : OptMap) (cap : Nat)
    (s2 host2 : String) (p2 : Nat) (t2 : OptMap)
    (hs2 : s2 = "http" ∨ s2 = "https" ∨ s2 = "h2c" ∨ s2 = "h2") :
    dialOriginKey H s1 ip1 p1 auth part t1 cap ≠ legacyOriginKey H s2 host2 p2 t2 := by
  intro heq
  rcases hs2 with rfl | rfl | rfl | rfl
  . simp_all [dialOriginKey, legacyOriginKey]
  . simp_all [dialOriginKey, legacyOriginKey]
  . simp_all [dialOriginKey, legacyOriginKey]
  . simp_all [dialOriginKey, legacyOriginKey]

/-- Full 7-component localized collision-extraction reduction for `dialOriginKey`: equal pinned
    pool keys imply either ALL 7 components `(scheme, dial-ip, port, authority, partition-key,
    dialTlsDigest, max-response-bytes)` are equal OR a localized collision
    `CollisionIn H.digest (dialHashInputs ...) (dialHashInputs ...)` among the actual finite
    preimages hashed by `dialOriginKey`. -/
theorem dialOriginKey_inj (H : FixedHash)
    {s1 s2 ip1 ip2 a1 a2 pk1 pk2 : String} {p1 p2 c1 c2 : Nat} {t1 t2 : OptMap}
    (heq : dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 = dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2) :
    (s1 = s2 ∧ ip1 = ip2 ∧ p1 = p2 ∧ a1 = a2 ∧ pk1 = pk2 ∧
     dialTlsDigest H s1 ip1 p1 t1 = dialTlsDigest H s2 ip2 p2 t2 ∧ c1 = c2) ∨
    CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2) := by
  have hlen : (H.digest (dialOriginKeyBody H s1 ip1 p1 a1 pk1 t1 c1)).length =
    (H.digest (dialOriginKeyBody H s2 ip2 p2 a2 pk2 t2 c2)).length := by
    rw [H.fixedLen, H.fixedLen]
  have ⟨_, hinner⟩ := fixed_append_inj_right hlen heq
  rcases hash_eq_or_local_collision H hinner with hin | hcol
  . dsimp only [dialOriginKeyBody] at hin; simp only [List.append_assoc] at hin
    have ⟨_, r1⟩ := fixed_append_inj (rfl : ("alien-http-pool-dial-v1".toList).length = _) hin
    have ⟨r2, hs⟩ := hash_append_inj H r1
    rcases hs with hs | hcol
    · have ⟨r3, hip⟩ := hash_append_inj H r2
      rcases hip with hip | hcol
      · have ⟨r4, hp⟩ := hash_append_inj H r3
        rcases hp with hp | hcol
        · have ⟨r5, ha⟩ := hash_append_inj H r4
          rcases ha with ha | hcol
          · have ⟨r6, hpk⟩ := hash_append_inj H r5
            rcases hpk with hpk | hcol
            · have ⟨r7, htls⟩ := hash_append_inj H r6
              rcases htls with htls | hcol
              · rcases hash_eq_or_local_collision H r7 with hc | hcol
                · exact Or.inl ⟨String.toList_inj.mp hs, String.toList_inj.mp hip, natDec_inj hp,
                    String.toList_inj.mp ha, String.toList_inj.mp hpk, htls, natDec_inj hc⟩
                · exact Or.inr (collisionIn_mono
                    (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
                    (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
                    hcol)
              · exact Or.inr (collisionIn_mono
                  (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
                  (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
                  hcol)
            · exact Or.inr (collisionIn_mono
                (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
                (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
                hcol)
          · exact Or.inr (collisionIn_mono
              (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
              (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
              hcol)
        · exact Or.inr (collisionIn_mono
            (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
            (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
            hcol)
      · exact Or.inr (collisionIn_mono
          (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
          (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
          hcol)
    · exact Or.inr (collisionIn_mono
        (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
        (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
        hcol)
  · exact Or.inr (collisionIn_mono
      (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
      (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [dialHashInputs])
      hcol)

/-- Zero cross-site coalescing (localized collision-extraction form): differing `partition-key`
    produces distinct pool keys unless `H.digest` collides on their finite `dialHashInputs`. -/
theorem dial_diff_partition_disjoint (H : FixedHash)
    (s1 s2 ip1 ip2 a1 a2 : String) {pk1 pk2 : String} (p1 p2 c1 c2 : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2))
    (hne : pk1 ≠ pk2) :
    dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 ≠ dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2 := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol <;> simp_all

/-- Zero cross-vhost coalescing (localized collision-extraction form): differing `authority`
    produces distinct pool keys unless `H.digest` collides on their finite `dialHashInputs`. -/
theorem dial_diff_authority_disjoint (H : FixedHash)
    (s1 s2 ip1 ip2 : String) {a1 a2 : String} (pk1 pk2 : String) (p1 p2 c1 c2 : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2))
    (hne : a1 ≠ a2) :
    dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 ≠ dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2 := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol <;> simp_all

/-- Zero cross-IP coalescing (localized collision-extraction form): differing `dial-ip` produces
    distinct pool keys unless `H.digest` collides on their finite `dialHashInputs`. -/
theorem dial_diff_ip_disjoint (H : FixedHash)
    (s1 s2 : String) {ip1 ip2 : String} (a1 a2 pk1 pk2 : String) (p1 p2 c1 c2 : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2))
    (hne : ip1 ≠ ip2) :
    dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 ≠ dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2 := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol <;> simp_all

/-- Zero cross-port coalescing (localized collision-extraction form): differing `port` produces
    distinct pool keys unless `H.digest` collides on their finite `dialHashInputs`. -/
theorem dial_diff_port_disjoint (H : FixedHash)
    (s1 s2 ip1 ip2 a1 a2 pk1 pk2 : String) {p1 p2 : Nat} (c1 c2 : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2))
    (hne : p1 ≠ p2) :
    dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 ≠ dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2 := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol <;> simp_all

/-- Zero cross-scheme coalescing (localized collision-extraction form): differing `scheme` produces
    distinct pool keys unless `H.digest` collides on their finite `dialHashInputs`. -/
theorem dial_diff_scheme_disjoint (H : FixedHash)
    {s1 s2 : String} (ip1 ip2 a1 a2 pk1 pk2 : String) (p1 p2 c1 c2 : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2))
    (hne : s1 ≠ s2) :
    dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 ≠ dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2 := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol <;> simp_all

/-- Zero cross-cap coalescing (localized collision-extraction form): differing `max-response-bytes`
    cap produces distinct pool keys unless `H.digest` collides on their finite `dialHashInputs`. -/
theorem dial_diff_cap_disjoint (H : FixedHash)
    (s1 s2 ip1 ip2 a1 a2 pk1 pk2 : String) (p1 p2 : Nat) {c1 c2 : Nat} (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H s1 ip1 p1 a1 pk1 t1 c1)
      (dialHashInputs H s2 ip2 p2 a2 pk2 t2 c2))
    (hne : c1 ≠ c2) :
    dialOriginKey H s1 ip1 p1 a1 pk1 t1 c1 ≠ dialOriginKey H s2 ip2 p2 a2 pk2 t2 c2 := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol <;> simp_all

/-- Helper: localized collision-freeness over `dialHashInputs` implies localized
    collision-freeness over the nested `tlsScopeHashInputs` for `"https"` and `"h2"`. -/
private theorem noCollision_dial_implies_https_tls (H : FixedHash)
    (ip auth part : String) (port cap : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H "https" ip port auth part t1 cap)
      (dialHashInputs H "https" ip port auth part t2 cap)) :
    ¬ CollisionIn H.digest
      (tlsScopeHashInputs H "https" ip port t1 "http/1.1")
      (tlsScopeHashInputs H "https" ip port t2 "http/1.1") := by
  intro hcol
  exact hcr (collisionIn_mono
    (fun z hz => by simp [dialHashInputs, dialTlsHashInputs, hz])
    (fun z hz => by simp [dialHashInputs, dialTlsHashInputs, hz]) hcol)

/-- Helper: localized collision-freeness over `dialHashInputs` implies localized
    collision-freeness over the nested `tlsScopeHashInputs` for `"h2"`. -/
private theorem noCollision_dial_implies_h2_tls (H : FixedHash)
    (ip auth part : String) (port cap : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H "h2" ip port auth part t1 cap)
      (dialHashInputs H "h2" ip port auth part t2 cap)) :
    ¬ CollisionIn H.digest
      (tlsScopeHashInputs H "h2" ip port t1 "h2")
      (tlsScopeHashInputs H "h2" ip port t2 "h2") := by
  intro hcol
  exact hcr (collisionIn_mono
    (fun z hz => by simp [dialHashInputs, dialTlsHashInputs, hz])
    (fun z hz => by simp [dialHashInputs, dialTlsHashInputs, hz]) hcol)

/-- Zero cross-pin coalescing on HTTPS or H2 (localized collision-extraction form): differing
    `'pin` produces distinct pool keys unless `H.digest` collides on their finite
    `dialHashInputs`. -/
theorem dial_tls_diff_pin_disjoint (H : FixedHash)
    (scheme ip auth part : String) (port cap : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H scheme ip port auth part t1 cap)
      (dialHashInputs H scheme ip port auth part t2 cap))
    (hsch : scheme = "https" ∨ scheme = "h2")
    (hne : lookupOpt t1 "pin" ≠ lookupOpt t2 "pin") :
    dialOriginKey H scheme ip port auth part t1 cap ≠
      dialOriginKey H scheme ip port auth part t2 cap := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol
  · have htls := h.2.2.2.2.2.1
    rcases hsch with rfl | rfl
    · simp only [dialTlsDigest, ↓reduceIte] at htls
      exact tlsScopeDigest_pin_isolated H "https" ip port t1 t2 "http/1.1"
        (noCollision_dial_implies_https_tls H ip auth part port cap t1 t2 hcr) hne htls
    · simp only [dialTlsDigest, String.reduceEq, ↓reduceIte] at htls
      exact tlsScopeDigest_pin_isolated H "h2" ip port t1 t2 "h2"
        (noCollision_dial_implies_h2_tls H ip auth part port cap t1 t2 hcr) hne htls
  · exact hcr hcol

/-- Zero cross-CA coalescing on HTTPS or H2 (localized collision-extraction form): differing
    `'ca-pem` produces distinct pool keys unless `H.digest` collides on their finite
    `dialHashInputs`. -/
theorem dial_tls_diff_caPem_disjoint (H : FixedHash)
    (scheme ip auth part : String) (port cap : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H scheme ip port auth part t1 cap)
      (dialHashInputs H scheme ip port auth part t2 cap))
    (hsch : scheme = "https" ∨ scheme = "h2")
    (hne : lookupOpt t1 "ca-pem" ≠ lookupOpt t2 "ca-pem") :
    dialOriginKey H scheme ip port auth part t1 cap ≠
      dialOriginKey H scheme ip port auth part t2 cap := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol
  · have htls := h.2.2.2.2.2.1
    rcases hsch with rfl | rfl
    · simp only [dialTlsDigest, ↓reduceIte] at htls
      exact tlsScopeDigest_caPem_isolated H "https" ip port t1 t2 "http/1.1"
        (noCollision_dial_implies_https_tls H ip auth part port cap t1 t2 hcr) hne htls
    · simp only [dialTlsDigest, String.reduceEq, ↓reduceIte] at htls
      exact tlsScopeDigest_caPem_isolated H "h2" ip port t1 t2 "h2"
        (noCollision_dial_implies_h2_tls H ip auth part port cap t1 t2 hcr) hne htls
  · exact hcr hcol

/-- Zero cross-client-cert coalescing on HTTPS or H2 (localized collision-extraction form):
    differing `'client-cert-pem` produces distinct pool keys unless `H.digest` collides on their
    finite `dialHashInputs`. -/
theorem dial_tls_diff_clientCert_disjoint (H : FixedHash)
    (scheme ip auth part : String) (port cap : Nat) (t1 t2 : OptMap)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H scheme ip port auth part t1 cap)
      (dialHashInputs H scheme ip port auth part t2 cap))
    (hsch : scheme = "https" ∨ scheme = "h2")
    (hne : lookupOpt t1 "client-cert-pem" ≠ lookupOpt t2 "client-cert-pem") :
    dialOriginKey H scheme ip port auth part t1 cap ≠
      dialOriginKey H scheme ip port auth part t2 cap := by
  intro heq
  rcases dialOriginKey_inj H heq with h | hcol
  · have htls := h.2.2.2.2.2.1
    rcases hsch with rfl | rfl
    · simp only [dialTlsDigest, ↓reduceIte] at htls
      exact tlsScopeDigest_clientCert_isolated H "https" ip port t1 t2 "http/1.1"
        (noCollision_dial_implies_https_tls H ip auth part port cap t1 t2 hcr) hne htls
    · simp only [dialTlsDigest, String.reduceEq, ↓reduceIte] at htls
      exact tlsScopeDigest_clientCert_isolated H "h2" ip port t1 t2 "h2"
        (noCollision_dial_implies_h2_tls H ip auth part port cap t1 t2 hcr) hne htls
  · exact hcr hcol

/-! ### 2.4 Ticket-Strip & Host-Header-Strip Isolation (`lib/acr_http_pool.aln:206, 932, 1375-1384`) -/

/-- Effective TLS options constructed by `http-pool-request-pinned` (`:1375-1377`) followed by
    `build-tls-opts` (`:932-937`) in `run-fresh-https` / `connect-h2-one`.
    `stripTicket = true` is faithful (`(del ... 'session-ticket)`); `false` models pre-`LOW-1`.
    Note: `cachedOriginTicket : Option String` abstracts the output of `fresh-ticket-or-empty`
    (`lib/acr_http_pool.aln:936`), where an expired or malformed ticket maps to `none` (wall-clock
    expiration checks are abstracted). -/
def pinnedEffectiveTlsOpts (stripTicket : Bool) (poolBase dialOpts : OptMap)
    (authHost : String) (cachedOriginTicket : Option String) (alpn : String) : OptMap :=
  let merged := mergeOpts poolBase dialOpts
  let m0 := if stripTicket then delOpt merged "session-ticket" else merged
  let m1 := putOpt m0 "sni" authHost
  let m2 := if alpn.length > 0 then putOpt m1 "alpn" alpn else m1
  match cachedOriginTicket with
  | some t => putOpt m2 "session-ticket" t
  | none => m2

/-- Ticket-strip isolation (no cached origin ticket): with `(del ... 'session-ticket)` enabled,
    when the target origin slot has no cached PSK ticket (`none`), the offered `'session-ticket`
    is ALWAYS `none`, regardless of any `'session-ticket` in `poolBase` or `dialOpts`. -/
theorem pinned_strips_pool_and_dial_ticket (poolBase dialOpts : OptMap)
    (authHost alpn : String) :
    lookupOpt (pinnedEffectiveTlsOpts true poolBase dialOpts authHost none alpn)
      "session-ticket" = none := by grind [pinnedEffectiveTlsOpts, lookupOpt_delOpt_same, lookupOpt_putOpt_other]

/-- Ticket provenance invariant: in faithful `http-pool-request-pinned`, the `'session-ticket`
    offered on the wire is ALWAYS equal to `cachedOriginTicket` (the per-origin-key slot), never
    a pool-default or caller-injected ticket. -/
theorem pinned_ticket_eq_cached_origin_slot (poolBase dialOpts : OptMap)
    (authHost alpn : String) (cachedOriginTicket : Option String) :
    lookupOpt (pinnedEffectiveTlsOpts true poolBase dialOpts authHost cachedOriginTicket alpn)
      "session-ticket" = cachedOriginTicket := by
  cases cachedOriginTicket with
  | none => exact pinned_strips_pool_and_dial_ticket poolBase dialOpts authHost alpn
  | some t => simp [pinnedEffectiveTlsOpts, lookupOpt_putOpt_same]

/-- Faithful `pinnedEffectiveTlsOpts` always binds `'sni` to the parsed authority host. -/
theorem pinned_sets_sni_to_authority_host (poolBase dialOpts : OptMap)
    (authHost alpn : String) (cachedOriginTicket : Option String) :
    lookupOpt (pinnedEffectiveTlsOpts true poolBase dialOpts authHost cachedOriginTicket alpn)
      "sni" = some authHost := by
  unfold pinnedEffectiveTlsOpts
  cases cachedOriginTicket with
  | none =>
    dsimp only
    split <;> trivial
  | some t =>
    rw [lookupOpt_putOpt_other _ _ (by decide : "sni" ≠ "session-ticket")]
    split <;> trivial

/-- ASCII lowercase on one character. -/
def asciiLowerChar (c : Char) : Char :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

/-- Trim HTTP OWS (SP `0x20` and HTAB `0x09`) from the front of a character list. -/
def trimOwsFront : Bytes → Bytes
  | [] => []
  | c :: cs => if c = ' ' || c = '\t' then trimOwsFront cs else c :: cs

/-- Trim HTTP OWS from both ends and lowercase ASCII (`http-ascii-lower (http-trim-ows k)`). -/
def normHeaderName (k : String) : Bytes :=
  ((trimOwsFront (trimOwsFront k.toList).reverse).reverse).map asciiLowerChar

/-- True iff header name `k` normalizes to `"host"`. -/
def isHostHeaderName (k : String) : Bool :=
  normHeaderName k == "host".toList

/-- Exact model of `strip-host-headers` (`lib/acr_http_pool.aln:206-210`). -/
def stripHostHeaders (hdrs : OptMap) : OptMap :=
  hdrs.filter (fun kv => !isHostHeaderName kv.1)

/-- Headers emitted by `http-pool-request-pinned` for HTTP/1.1 (`lib/acr_http_pool.aln:1384`). -/
def pinnedH1Headers (hdrs : OptMap) (auth : String) : OptMap :=
  ("Host", auth) :: stripHostHeaders hdrs

/-- `stripHostHeaders` removes every caller header whose OWS-trimmed lowercase name is `"host"`. -/
theorem stripHostHeaders_no_host (hdrs : OptMap) (k v : String)
    (hmem : (k, v) ∈ stripHostHeaders hdrs) : isHostHeaderName k = false := by
  simp_all [stripHostHeaders]

/-- In `pinnedH1Headers hdrs auth`, every header normalizing to `"host"` has exact name `"Host"`
    and exact value `auth` (no duplicate or spoofed `Host` header can survive). -/
theorem pinnedH1Headers_unique_host (hdrs : OptMap) (auth k v : String)
    (hmem : (k, v) ∈ pinnedH1Headers hdrs auth) (hhost : isHostHeaderName k = true) :
    k = "Host" ∧ v = auth := by
  grind [pinnedH1Headers, stripHostHeaders_no_host]

/-! ### 2.5 Fail-Closed Input Validation (`http-ipv4-literal-p`, `http-authority-split`,
    `http-pool-dial-error`, `https-fetch-dial-impl`) -/

/-- Exact model of `dec-val` (`lib/acr_http_client.aln:248-252`): decimal value of ASCII digits,
    or `none` if any byte is not `'0'..'9'`. -/
def decValAux : Bytes → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then decValAux cs (acc * 10 + (c.toNat - 48))
    else none

/-- Exact model of `dec-ok-p` (`lib/acr_http_client.aln:255-259`): 1-5 ASCII digits, no leading
    zero (unless length 1), value in `[minV, maxV]`. -/
def decOkP (bs : Bytes) (minV maxV : Nat) : Bool :=
  let n := bs.length
  if n == 0 || n > 5 then false
  else if n > 1 && bs.head? == some '0' then false
  else
    match decValAux bs 0 with
    | some v => minV ≤ v && v ≤ maxV
    | none => false

/-- Split a `Bytes` list on the first occurrence of delimiter byte `sep`. -/
def splitFirst (sep : Char) : Bytes → Bytes × Option Bytes
  | [] => ([], none)
  | c :: cs =>
    if c = sep then ([], some cs)
    else
      let (l, r) := splitFirst sep cs
      (c :: l, r)

/-- Exact model of `ipv4-octets-p` (`lib/acr_http_client.aln:262-268`), structurally recursive
    on the remaining dot count (`3` down to `0`) so `decide` reduces cleanly in the kernel. -/
def ipv4OctetsRem : Nat → Bytes → Bool
  | 0, bs =>
    match splitFirst '.' bs with
    | (seg, none) => decOkP seg 0 255
    | (_, some _) => false
  | rem + 1, bs =>
    match splitFirst '.' bs with
    | (_, none) => false
    | (seg, some rest) => decOkP seg 0 255 && ipv4OctetsRem rem rest

/-- Exact model of `http-ipv4-literal-p` (`lib/acr_http_client.aln:271-272`). -/
def httpIpv4LiteralP (ip : String) : Bool :=
  ip.toList.length ≤ 15 && ipv4OctetsRem 3 ip.toList

/-- Exact model of `host-chars-p` (`lib/acr_http_client.aln:275-280`). -/
def hostCharOk (v6 : Bool) (c : Char) : Bool :=
  let b := c.toNat
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) ||
  b == 46 || (if v6 then b == 58 else (b == 45 || b == 95))

/-- True when every character in `bs` satisfies `hostCharOk v6`. -/
def hostCharsP (v6 : Bool) (bs : Bytes) : Bool :=
  bs.all (hostCharOk v6)

/-- Exact model of `http-authority-split` (`lib/acr_http_client.aln:284-301`): splits `"host[:port]"`
    or `"[v6][:port]"` into `(host, port)`, returning `("", 0)` when invalid. -/
def httpAuthoritySplit (a : String) : String × Nat :=
  let bs := a.toList
  let n := bs.length
  if n == 0 || n > 262 then ("", 0)
  else
    match bs with
    | '[' :: rest =>
      match splitFirst ']' rest with
      | (_, none) => ("", 0)
      | (inner, some after) =>
        if inner.length == 0 || !hostCharsP true inner then ("", 0)
        else
          match after with
          | [] => (String.ofList inner, 0)
          | ':' :: pbs =>
            if decOkP pbs 1 65535 then
              match decValAux pbs 0 with
              | some p => (String.ofList inner, p)
              | none => ("", 0)
            else ("", 0)
          | _ => ("", 0)
    | _ =>
      match splitFirst ':' bs with
      | (_, none) =>
        if hostCharsP false bs then (a, 0) else ("", 0)
      | (hbs, some pbs) =>
        if hbs.length > 0 && hostCharsP false hbs && decOkP pbs 1 65535 then
          match decValAux pbs 0 with
          | some p => (String.ofList hbs, p)
          | none => ("", 0)
        else ("", 0)

/-- ASCII-byte model of `visible-p` (`lib/acr_http_pool.aln:199-203`): no char `<= 32` or `== 127`. -/
def visibleP (s : String) : Bool :=
  s.toList.all (fun c => c.toNat > 32 && c.toNat != 127)

/-- RFC 9110 `tchar` predicate (`tchar-p`, `lib/acr_http_parse.aln:366-372`). -/
def tcharP (c : Char) : Bool :=
  let b := c.toNat
  (97 ≤ b && b ≤ 122) || b == 124 || b == 126 ||
  (65 ≤ b && b ≤ 90) || b == 94 || b == 95 || b == 96 ||
  (48 ≤ b && b ≤ 57) ||
  b == 45 || b == 46 || b == 33 || b == 35 || b == 36 || b == 37 ||
  b == 38 || b == 39 || b == 42 || b == 43

/-- Non-empty RFC 9110 token (`http-token-range-p`, `lib/acr_http_parse.aln:384,1059`). -/
def httpTokenP (s : String) : Bool :=
  s.toList.length > 0 && s.toList.all tcharP

/-- Non-empty HTTP wire atom without SP/HTAB/CTL/DEL (`wire-atom-p`, `lib/acr_http_parse.aln:402`). -/
def wireAtomP (s : String) : Bool :=
  s.toList.length > 0 && visibleP s

/-- ASCII-byte model of `request-target-ok-p` (`lib/acr_http_client.aln:316-317`). -/
def requestTargetOkP (method reqPath : String) : Bool :=
  httpTokenP method && wireAtomP reqPath

/-- Model of `struct HttpPoolDial` (`lib/acr_http_pool.aln:71-76`). -/
structure HttpPoolDial where
  dialIp : String
  authority : String
  partitionKey : String
  tlsOpts : OptMap
  maxResponseBytes : Int
  deriving DecidableEq, Repr

/-- ASCII-byte model of `http-pool-dial-error` (`lib/acr_http_pool.aln:1341-1360`), returning `""`
    when valid or the first `ERR_POOL_*` code when invalid (length bounds count `List Char`
    characters, matching byte length on ASCII inputs `< 128`). -/
def httpPoolDialError (poolTlsOpts : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int) :
    String :=
  let asp := httpAuthoritySplit d.authority
  let ah := asp.1
  let ap : Int := Int.ofNat asp.2
  let to := mergeOpts poolTlsOpts d.tlsOpts
  let pin := lookupOptOr to "pin" ""
  let caPem := lookupOptOr to "ca-pem" ""
  if !(scheme == "http" || scheme == "https" || scheme == "h2c" || scheme == "h2") then
    "ERR_POOL_SCHEME"
  else if !(port > 0 && port ≤ 65535) then
    "ERR_POOL_PORT"
  else if !httpIpv4LiteralP d.dialIp then
    "ERR_POOL_DIAL_IP"
  else if ah == "" || !(ap == 0 || ap == port) then
    "ERR_POOL_AUTHORITY"
  else if !(d.partitionKey.toList.length ≤ 2048 && visibleP d.partitionKey) then
    "ERR_POOL_PARTITION"
  else if d.maxResponseBytes < 0 then
    "ERR_POOL_LIMIT"
  else if scheme == "http" || scheme == "h2c" then
    ""
  else if d.authority.toList.head? == some '[' || !(lookupOptOr to "sni" ah == ah) then
    "ERR_POOL_SNI"
  else if !(lookupOptOr to "insecure-skip-verify" "false" == "false") then
    "ERR_POOL_TLS_INSECURE"
  else if !(pin.toList.length == 32 || (pin == "" && caPem.toList.length > 0)) then
    "ERR_POOL_TLS_TRUST"
  else
    ""

/-- ASCII-byte model of the full input gate in `https-fetch-dial-impl`
    (`lib/acr_http_client.aln:342-354`), including `request-target-ok-p` (`:316, :347`).
    `requireNonEmptySni = true` is faithful (`(fx> (len sni) 0)`); `false` models pre-`MEDIUM-1`. -/
def httpsFetchDialValid (requireNonEmptySni : Bool) (dialIp : String) (port : Int)
    (sni method path : String) (tlsOpts : OptMap) : Bool :=
  let reqPath := if path.toList.length > 0 then path else "/"
  let pin := lookupOptOr tlsOpts "pin" ""
  let caPem := lookupOptOr tlsOpts "ca-pem" ""
  requestTargetOkP method reqPath &&
  httpIpv4LiteralP dialIp &&
  (port > 0 && port ≤ 65535) &&
  (!requireNonEmptySni || sni.toList.length > 0) &&
  (httpAuthoritySplit sni == (sni, 0)) &&
  (lookupOptOr tlsOpts "insecure-skip-verify" "false" == "false") &&
  (pin.toList.length == 32 || (pin == "" && caPem.toList.length > 0))

/-- Key fact behind pre-`MEDIUM-1`: `httpAuthoritySplit ""` returns `("", 0)`, which equals
    `(sni, 0)` when `sni = ""`! -/
theorem authoritySplit_empty : httpAuthoritySplit "" = ("", 0) := by decide +kernel

/-- Helper: decompose `httpPoolDialError = ""` top-down into the 6 common preconditions plus
    the remaining clear/TLS tail. -/
private theorem dialError_ok_common (poolTls : OptMap) (scheme : String) (d : HttpPoolDial)
    (port : Int) (hok : httpPoolDialError poolTls scheme d port = "") :
    (scheme == "http" || scheme == "https" || scheme == "h2c" || scheme == "h2") = true ∧
    (port > 0 && port ≤ 65535) = true ∧
    httpIpv4LiteralP d.dialIp = true ∧
    ((httpAuthoritySplit d.authority).1 == "" ||
      !(Int.ofNat (httpAuthoritySplit d.authority).2 == 0 ||
        Int.ofNat (httpAuthoritySplit d.authority).2 == port)) = false ∧
    (d.partitionKey.toList.length ≤ 2048 && visibleP d.partitionKey) = true ∧
    ¬(d.maxResponseBytes < 0) := by
  unfold httpPoolDialError at hok
  by_cases h1 : (scheme == "http" || scheme == "https" || scheme == "h2c" || scheme == "h2") = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : (decide (port > 0) && decide (port ≤ 65535)) = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : httpIpv4LiteralP d.dialIp = true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h4 : ((httpAuthoritySplit d.authority).1 == "" ||
            !(Int.ofNat (httpAuthoritySplit d.authority).2 == 0 ||
              Int.ofNat (httpAuthoritySplit d.authority).2 == port)) = true
        · simp only [h4, ↓reduceIte] at hok; exact absurd hok (by decide)
        · have h4f : ((httpAuthoritySplit d.authority).1 == "" ||
              !(Int.ofNat (httpAuthoritySplit d.authority).2 == 0 ||
                Int.ofNat (httpAuthoritySplit d.authority).2 == port)) = false :=
            Bool.eq_false_iff.mpr h4
          simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases h5 : (decide (d.partitionKey.toList.length ≤ 2048) && visibleP d.partitionKey) = true
          · simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases h6 : d.maxResponseBytes < 0
            · simp only [h6, ↓reduceIte] at hok; exact absurd hok (by decide)
            · exact ⟨h1, h2, h3, h4f, h5, h6⟩
          . simp_all
      . simp_all
    . simp_all
  . simp_all

/-- Valid pinned dial implies `scheme` is one of `"http"`, `"https"`, `"h2c"`, `"h2"`. -/
theorem dialError_ok_scheme (poolTls : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int)
    (hok : httpPoolDialError poolTls scheme d port = "") :
    scheme = "http" ∨ scheme = "https" ∨ scheme = "h2c" ∨ scheme = "h2" := by
  have h1 := (dialError_ok_common poolTls scheme d port hok).1
  simp only [Bool.or_eq_true, beq_iff_eq] at h1 <;> grind

/-- Valid pinned dial implies `0 < port <= 65535`. -/
theorem dialError_ok_port (poolTls : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int)
    (hok : httpPoolDialError poolTls scheme d port = "") :
    port > 0 ∧ port ≤ 65535 := by
  have h2 := (dialError_ok_common poolTls scheme d port hok).2.1; simp_all

/-- Valid pinned dial implies `dialIp` is a canonical IPv4 dotted quad. -/
theorem dialError_ok_ipv4 (poolTls : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int)
    (hok : httpPoolDialError poolTls scheme d port = "") :
    httpIpv4LiteralP d.dialIp = true :=
  (dialError_ok_common poolTls scheme d port hok).2.2.1

/-- Valid pinned dial implies non-empty authority host and matching authority port (0 or `port`). -/
theorem dialError_ok_authority (poolTls : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int)
    (hok : httpPoolDialError poolTls scheme d port = "") :
    (httpAuthoritySplit d.authority).1 ≠ "" ∧
    (Int.ofNat (httpAuthoritySplit d.authority).2 = 0 ∨
     Int.ofNat (httpAuthoritySplit d.authority).2 = port) := by
  have h4 := (dialError_ok_common poolTls scheme d port hok).2.2.2.1
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, Bool.or_eq_true,
    beq_iff_eq] at h4 <;> omega

/-- Valid pinned dial implies `partitionKey` is visible and at most 2,048 bytes. -/
theorem dialError_ok_partition (poolTls : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int)
    (hok : httpPoolDialError poolTls scheme d port = "") :
    d.partitionKey.toList.length ≤ 2048 ∧ visibleP d.partitionKey = true := by
  have h5 := (dialError_ok_common poolTls scheme d port hok).2.2.2.2.1; simp_all

/-- Valid pinned dial implies non-negative `maxResponseBytes`. -/
theorem dialError_ok_limit (poolTls : OptMap) (scheme : String) (d : HttpPoolDial) (port : Int)
    (hok : httpPoolDialError poolTls scheme d port = "") :
    d.maxResponseBytes ≥ 0 := by
  have h6 := (dialError_ok_common poolTls scheme d port hok).2.2.2.2.2; omega

/-- TLS pinned dials (`"https"` or `"h2"`) reject bracketed IPv6 SNI authorities, require SNI to
    match the authority host, reject `'insecure-skip-verify != "false"`, and require explicit
    trust (32-byte `'pin` or empty `'pin` with non-empty `'ca-pem`). -/
theorem dialError_tls_security_invariants (poolTls : OptMap) (scheme : String)
    (d : HttpPoolDial) (port : Int)
    (hsch : scheme = "https" ∨ scheme = "h2")
    (hok : httpPoolDialError poolTls scheme d port = "") :
    let to := mergeOpts poolTls d.tlsOpts
    let ah := (httpAuthoritySplit d.authority).1
    let pin := lookupOptOr to "pin" ""
    let caPem := lookupOptOr to "ca-pem" ""
    d.authority.toList.head? ≠ some '[' ∧
    lookupOptOr to "sni" ah = ah ∧
    lookupOptOr to "insecure-skip-verify" "false" = "false" ∧
    (pin.toList.length = 32 ∨ (pin = "" ∧ caPem.toList.length > 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dialError_ok_common poolTls scheme d port hok
  have hnotClear : (scheme == "http" || scheme == "h2c") = false := by
    rcases hsch with rfl | rfl <;> decide
  unfold httpPoolDialError at hok
  dsimp only at hok
  simp only [h1, h2, h3, h4, h5, h6, hnotClear, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  dsimp only
  by_cases h7 : (d.authority.toList.head? == some '[' ||
      !(lookupOptOr (mergeOpts poolTls d.tlsOpts) "sni" (httpAuthoritySplit d.authority).1 ==
        (httpAuthoritySplit d.authority).1)) = true
  · simp only [h7, ↓reduceIte] at hok; exact absurd hok (by decide)
  · have h7f := Bool.eq_false_iff.mpr h7
    simp only [h7f, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h8 : (!(lookupOptOr (mergeOpts poolTls d.tlsOpts) "insecure-skip-verify" "false" == "false")) = true
    · simp only [h8, ↓reduceIte] at hok; exact absurd hok (by decide)
    · have h8f := Bool.eq_false_iff.mpr h8
      simp only [h8f, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h9 : (!((lookupOptOr (mergeOpts poolTls d.tlsOpts) "pin" "").toList.length == 32 ||
          (lookupOptOr (mergeOpts poolTls d.tlsOpts) "pin" "" == "" &&
            decide ((lookupOptOr (mergeOpts poolTls d.tlsOpts) "ca-pem" "").toList.length > 0)))) = true
      · simp only [h9, ↓reduceIte] at hok; exact absurd hok (by decide)
      · have h9f := Bool.eq_false_iff.mpr h9
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, beq_iff_eq] at h7f
        simp only [Bool.not_eq_false', beq_iff_eq] at h8f
        simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at h9f
        exact ⟨h7f.1, h7f.2, h8f, h9f⟩

/-- A non-empty malformed `'pin` (length ≠ 32) is ALWAYS rejected on TLS pinned dials, even if
    `'ca-pem` is also supplied (fail-closed pin enforcement). -/
theorem dialError_tls_rejects_bad_pin_even_with_ca (poolTls : OptMap) (scheme : String)
    (d : HttpPoolDial) (port : Int) (hsch : scheme = "https" ∨ scheme = "h2")
    (hne : lookupOptOr (mergeOpts poolTls d.tlsOpts) "pin" "" ≠ "")
    (hlen : (lookupOptOr (mergeOpts poolTls d.tlsOpts) "pin" "").toList.length ≠ 32) :
    httpPoolDialError poolTls scheme d port ≠ "" := by
  intro hok; have htr := (dialError_tls_security_invariants poolTls scheme d port hsch hok).2.2.2
  simp_all

/-- Faithful `https-fetch-dial-impl` ALWAYS rejects `sni = ""` before opening any socket. -/
theorem httpsFetchDial_rejects_empty_sni (dialIp method path : String) (port : Int)
    (tlsOpts : OptMap) :
    httpsFetchDialValid true dialIp port "" method path tlsOpts = false := by simp [httpsFetchDialValid]

/-- Faithful `https-fetch-dial-impl` rejects any invalid HTTP request method or target
    (`request-target-ok-p`, `lib/acr_http_client.aln:347`). -/
theorem httpsFetchDial_rejects_bad_request_target (dialIp sni method path : String) (port : Int)
    (tlsOpts : OptMap)
    (hbad : requestTargetOkP method (if path.toList.length > 0 then path else "/") = false) :
    httpsFetchDialValid true dialIp port sni method path tlsOpts = false := by simp_all [httpsFetchDialValid]

/-- Faithful `https-fetch-dial-impl` acceptance implies valid `request-target-ok-p`, canonical
    IPv4, valid port, non-empty DNS SNI without port/brackets, `'insecure-skip-verify = "false"`,
    and valid pin or CA trust. -/
theorem httpsFetchDial_ok_invariants (dialIp : String) (port : Int) (sni method path : String)
    (tlsOpts : OptMap)
    (hok : httpsFetchDialValid true dialIp port sni method path tlsOpts = true) :
    requestTargetOkP method (if path.toList.length > 0 then path else "/") = true ∧
    httpIpv4LiteralP dialIp = true ∧
    (port > 0 ∧ port ≤ 65535) ∧
    sni ≠ "" ∧
    httpAuthoritySplit sni = (sni, 0) ∧
    lookupOptOr tlsOpts "insecure-skip-verify" "false" = "false" ∧
    ((lookupOptOr tlsOpts "pin" "").toList.length = 32 ∨
     (lookupOptOr tlsOpts "pin" "" = "" ∧
      (lookupOptOr tlsOpts "ca-pem" "").toList.length > 0)) := by
  simp only [httpsFetchDialValid, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hrt, hip⟩, hport⟩, hlen⟩, hsp⟩, hinsec⟩, htrust⟩ := hok
  refine ⟨hrt, hip, hport, ?_, hsp, hinsec, htrust⟩
  intro hempty <;> simp_all

/-! ### 2.6 Interleaved Coordinator Lease Machine & Fail-Closed Zero-Leak Recovery -/

/-- TLS connect wrapper mode: `.safe` models `tls-connect-safe` (`xa-try` at
    `lib/acr_http_client.aln:333`); `.unguarded` models pre-`HIGH-1` direct `acr-tls-connect-opts`. -/
inductive TlsWrapMode where
  | safe
  | unguarded
  deriving DecidableEq, Repr

/-- Possible outcomes of a TLS/H2 handshake attempt.
    Note: `splitNil` carries `newTicket : Option String` matching `connect-h2-one` returning
    `(vec nil resumed tkt)` when `gt/tls-split` returns `nil` (`lib/acr_http_pool.aln:1159-1160`). -/
inductive ConnectOutcome where
  | ok (resumed : Bool) (newTicket : Option String)
  | alpnMismatch                       -- negotiated ALPN != "h2" (`connect-h2-one` :1153)
  | splitNil (newTicket : Option String) -- `gt/tls-split` returned `nil` (`connect-h2-one` :1159)
  | connectNil                         -- TCP/TLS connect returned `nil` cleanly
  | throwBadCa                         -- malformed `'ca-pem` throws inside `acr-tls-connect-opts`
  | throwBadClientCert                 -- missing/bad `'client-cert-pem` throws
  | throwWrongPin                      -- pin verification failure throws/fails
  deriving DecidableEq, Repr

/-- True iff `out` is any connection/trust failure (not `.ok`). -/
def ConnectOutcome.isFail : ConnectOutcome → Bool
  | .ok _ _ => false
  | _ => true

/-- True iff `out` throws an exception inside unguarded `acr-tls-connect-opts`. -/
def ConnectOutcome.isThrow : ConnectOutcome → Bool
  | .throwBadCa => true
  | .throwBadClientCert => true
  | .throwWrongPin => true
  | _ => false

/-- Result of `tls-connect-safe` vs unguarded `acr-tls-connect-opts`.
    `failedNil` carries any same-origin session ticket obtained before `gt/tls-split` failed. -/
inductive ConnectResult where
  | connected (resumed : Bool) (newTicket : Option String)
  | failedNil (newTicket : Option String)
  | unwoundThrow
  deriving DecidableEq, Repr

/-- Exact behavior of `tls-connect-safe` (`.safe`, catches every throw to `failedNil none`) vs
    unguarded `acr-tls-connect-opts` (`.unguarded`, lets throws unwind the caller). -/
def evalTlsConnect (wm : TlsWrapMode) (out : ConnectOutcome) : ConnectResult :=
  match out with
  | .ok r tkt => .connected r tkt
  | .connectNil => .failedNil none
  | .alpnMismatch => .failedNil none
  | .splitNil tkt => .failedNil tkt
  | .throwBadCa => match wm with | .safe => .failedNil none | .unguarded => .unwoundThrow
  | .throwBadClientCert => match wm with | .safe => .failedNil none | .unguarded => .unwoundThrow
  | .throwWrongPin => match wm with | .safe => .failedNil none | .unguarded => .unwoundThrow

/-- `tls-connect-safe` NEVER unwinds: every failure outcome yields `failedNil`. -/
theorem tlsConnectSafe_never_unwinds (out : ConnectOutcome) :
    evalTlsConnect .safe out ≠ .unwoundThrow := by
  unfold evalTlsConnect; split <;> simp_all

/-- `tls-connect-safe` maps every failure outcome (`out.isFail = true`) cleanly to `failedNil tkt`
    (with `tkt = none` for every non-`splitNil` failure). -/
theorem tlsConnectSafe_fail_is_nil (out : ConnectOutcome) (hf : out.isFail = true) :
    ∃ tkt, evalTlsConnect .safe out = .failedNil tkt := by
  cases out with
  | ok _ _ => simp [ConnectOutcome.isFail] at hf
  | splitNil tkt => exact ⟨tkt, rfl⟩
  | alpnMismatch => exact ⟨none, rfl⟩
  | connectNil => exact ⟨none, rfl⟩
  | throwBadCa => exact ⟨none, rfl⟩
  | throwBadClientCert => exact ⟨none, rfl⟩
  | throwWrongPin => exact ⟨none, rfl⟩

/-- Per-origin coordinator state (`OriginSt`, `lib/acr_http_pool.aln:273`).
    `h2Slots` counts active in-flight H2 streams (matching `LeaseH2Stream` leases). -/
structure OriginPoolSt where
  idle : Nat
  active : Nat
  h2Connecting : Nat
  h2Slots : Nat
  ticket : Option String
  deriving DecidableEq, Repr

/-- Empty per-origin state (`empty-origin`, `:301`). -/
def OriginPoolSt.empty : OriginPoolSt := ⟨0, 0, 0, 0, none⟩

/-- Coordinator holder lease (`PoolLease`, `:242`). -/
inductive PoolLease where
  | leaseH1 (origin : Bytes)
  | leaseH2Conn (origin : Bytes)
  | leaseH2Stream (origin : Bytes)
  deriving DecidableEq, Repr

/-- Multi-origin coordinator state (`PoolSt`, `:283`). -/
structure PoolCoordSt where
  origins : Bytes → OriginPoolSt
  leases : List PoolLease
  closing : Bool

/-- Initial empty pool coordinator state. -/
def PoolCoordSt.init : PoolCoordSt :=
  { origins := fun _ => OriginPoolSt.empty
    leases := []
    closing := false }

/-- Post-close-draining abstraction of `origins-drained-p` (`lib/acr_http_pool.aln:464-471`):
    zero active H1 requests, zero in-progress H2 connects, and zero active H2 streams across every
    origin key.
    Note: in the live source, `origins-drained-p` checks `(null (originst-h2-slots o))`, which
    requires idle H2 slots to be evicted first by `begin-close-origins` /
    `drain-h2-slots-on-close` (`:438-462`); `h2Slots` here abstracts the remaining in-flight H2
    streams once idle H2 slots have been cleared on close. -/
def originsDrainedP (st : PoolCoordSt) : Prop :=
  ∀ k : Bytes, (st.origins k).active = 0 ∧ (st.origins k).h2Connecting = 0 ∧ (st.origins k).h2Slots = 0

/-- Count `leaseH1` entries for origin `k`. -/
def countLeaseH1 (ls : List PoolLease) (k : Bytes) : Nat :=
  ls.count (.leaseH1 k)

/-- Count `leaseH2Conn` entries for origin `k`. -/
def countLeaseH2Conn (ls : List PoolLease) (k : Bytes) : Nat :=
  ls.count (.leaseH2Conn k)

/-- Count `leaseH2Stream` entries for origin `k`. -/
def countLeaseH2Stream (ls : List PoolLease) (k : Bytes) : Nat :=
  ls.count (.leaseH2Stream k)

/-- Helper: erasing an element present in `l` decreases its count by 1. -/
private theorem count_erase_self_of_mem {α : Type} [DecidableEq α] {l : List α} {a : α}
    (h : a ∈ l) : (l.erase a).count a = l.count a - 1 := by
  induction l with
  | nil => cases h
  | cons x xs ih => simp

/-- Helper: erasing `a` leaves the count of any distinct element `b ≠ a` unchanged. -/
private theorem count_erase_other {α : Type} [DecidableEq α] (l : List α) {a b : α}
    (hne : b ≠ a) : (l.erase a).count b = l.count b := by
  simp_all

/-- Coordinator lease conservation invariant: every origin's `active`, `h2Connecting`, and
    `h2Slots` counters match the exact multiset of tracked holder leases. -/
def LeaseConservationInv (st : PoolCoordSt) : Prop :=
  ∀ k : Bytes,
    (st.origins k).active = countLeaseH1 st.leases k ∧
    (st.origins k).h2Connecting = countLeaseH2Conn st.leases k ∧
    (st.origins k).h2Slots = countLeaseH2Stream st.leases k

/-- `PoolCoordSt.init` satisfies `LeaseConservationInv`. -/
theorem init_leaseConservationInv : LeaseConservationInv PoolCoordSt.init := by
  intro k; simp [PoolCoordSt.init, OriginPoolSt.empty, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]

/-- `PoolCoordSt.init` satisfies `originsDrainedP`. -/
theorem init_originsDrainedP : originsDrainedP PoolCoordSt.init := by
  intro k; simp [PoolCoordSt.init, OriginPoolSt.empty]

/-- Effective streaming response body cap computed by `http-pool-request-pinned`
    (`lib/acr_http_pool.aln:1381`): `cap0` when `0 < cap0 < 16 MiB`, else `16 MiB`. -/
def effectiveBodyCap (cap0 : Int) : Nat :=
  if 0 < cap0 && cap0 < 16777216 then cap0.toNat else 16777216

/-- `effectiveBodyCap` is always strictly positive and bounded above by `16 MiB`. -/
theorem effectiveBodyCap_bounds (cap0 : Int) :
    1 ≤ effectiveBodyCap cap0 ∧ effectiveBodyCap cap0 ≤ 16777216 := by
  grind [effectiveBodyCap]

/-- `max-response-bytes = 0` keeps the default 16 MiB reader bound (`HttpPoolDial` contract). -/
theorem effectiveBodyCap_zero_default : effectiveBodyCap 0 = 16777216 := by decide +kernel

/-- Coordinator `coord-checkout-h1` (`lib/acr_http_pool.aln:536-565`): denies checkouts when
    `closing = true`, reuses an idle connection (`idle - 1`, `active + 1`) when `idle > 0`, or
    allocates a fresh active slot (`active + 1`), tracking `.leaseH1 k` in both granted paths. -/
def coordCheckoutH1 (st : PoolCoordSt) (k : Bytes) : PoolCoordSt :=
  if st.closing then st
  else
    let o := st.origins k
    let idle1 := if o.idle > 0 then o.idle - 1 else 0
    { st with
      origins := upd st.origins k { o with idle := idle1, active := o.active + 1 }
      leases := .leaseH1 k :: st.leases }

/-- Fresh-connect branch of `coord-checkout-h1` (`:559-565`, used when `run-fresh-https` dials a
    new TLS connection; denies when `closing = true`). -/
def coordCheckoutH1Fresh (st : PoolCoordSt) (k : Bytes) : PoolCoordSt :=
  if st.closing then st
  else
    let o := st.origins k
    { st with
      origins := upd st.origins k { o with active := o.active + 1 }
      leases := .leaseH1 k :: st.leases }

/-- `coordCheckoutH1` preserves `LeaseConservationInv` across closing denial, idle reuse, and
    fresh checkout. -/
theorem coordCheckoutH1_preserves_inv (st : PoolCoordSt) (k : Bytes)
    (hinv : LeaseConservationInv st) : LeaseConservationInv (coordCheckoutH1 st k) := by
  unfold coordCheckoutH1; split
  · exact hinv
  . intro k'; by_cases h : k' = k
    . subst h; simp [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, hinv k']
    · simp [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, Ne.symm h, hinv k']

/-- `coordCheckoutH1` denies new H1 checkouts when `st.closing = true`. -/
theorem coordCheckoutH1_closing_denied (st : PoolCoordSt) (k : Bytes) (hc : st.closing = true) :
    coordCheckoutH1 st k = st := by simp_all [coordCheckoutH1]

/-- Cache a new session ticket only when non-empty (matching `(fx> (len ticket) 0)` at
    `lib/acr_http_pool.aln:683, 711`). -/
def cacheNonEmptyTicket (cur : Option String) (newTicket : Option String) : Option String :=
  match newTicket with
  | some t => if t.length > 0 then some t else cur
  | none => cur

/-- An empty ticket (`some ""`) never overwrites a cached origin session ticket. -/
theorem cacheNonEmptyTicket_empty_noop (cur : Option String) :
    cacheNonEmptyTicket cur (some "") = cur := rfl

/-- Coordinator `coord-release-h1` (`lib/acr_http_pool.aln:674-691`) with faithful `had-lease`
    guard (`:678-682`) and non-empty ticket check (`:683`): does nothing if `.leaseH1 k` is not
    tracked; otherwise untracks `.leaseH1 k`, decrements `active`, caches `newTicket` iff
    non-empty, and returns a keep-alive conn to `idle` when `!st.closing`.
    Note: live `untrack-lease` (`:486-494`) keys on `(holder, tok)` regardless of kind or origin,
    so live conservation assumes callers release with the matching kind and origin checked out. -/
def coordReleaseH1 (st : PoolCoordSt) (k : Bytes) (keepAlive : Bool) (newTicket : Option String) :
    PoolCoordSt :=
  if !st.leases.contains (.leaseH1 k) then st
  else
    let o := st.origins k
    let tkt1 := cacheNonEmptyTicket o.ticket newTicket
    let idle1 := if keepAlive && !st.closing then o.idle + 1 else o.idle
    { st with
      origins := upd st.origins k { o with active := o.active - 1, idle := idle1, ticket := tkt1 }
      leases := st.leases.erase (.leaseH1 k) }

/-- Spurious/duplicate `coordReleaseH1` with `had-lease = false` is an exact no-op. -/
theorem coordReleaseH1_no_lease_noop (st : PoolCoordSt) (k : Bytes) (ka : Bool)
    (tkt : Option String) (hno : st.leases.contains (.leaseH1 k) = false) :
    coordReleaseH1 st k ka tkt = st := by simp_all [coordReleaseH1]

/-- Full H1 fresh HTTPS request cycle (`coordCheckoutH1Fresh` -> `run-fresh-https` ->
    `coordReleaseH1`). Denies immediately when `st.closing = true`. If
    `evalTlsConnect wm out = .unwoundThrow` (pre-`HIGH-1`), the caller unwinds BEFORE sending
    `PoolReleaseH1`, leaving `leaseH1` leaked while the caller actor stays alive! -/
def runPinnedH1Cycle (wm : TlsWrapMode) (st : PoolCoordSt) (k : Bytes)
    (out : ConnectOutcome) (keepAlive : Bool) : PoolCoordSt :=
  if st.closing then st
  else
    let st1 := coordCheckoutH1Fresh st k
    match evalTlsConnect wm out with
    | .unwoundThrow => st1
    | .failedNil _ => coordReleaseH1 st1 k false none
    | .connected _ tkt => coordReleaseH1 st1 k keepAlive tkt

/-- Coordinator `coord-checkout-h2` (`lib/acr_http_pool.aln:573-608`) fresh-connect path:
    denies when `closing = true`; otherwise increments `h2Connecting` and tracks `.leaseH2Conn k`. -/
def coordCheckoutH2Connect (st : PoolCoordSt) (k : Bytes) : PoolCoordSt :=
  if st.closing then st
  else
    let o := st.origins k
    { st with
      origins := upd st.origins k { o with h2Connecting := o.h2Connecting + 1 }
      leases := .leaseH2Conn k :: st.leases }

/-- Coordinator `coord-checkout-h2` (`:585-595`) multiplexed-stream reuse path:
    denies when `closing = true`; otherwise increments `h2Slots` and tracks `.leaseH2Stream k`. -/
def coordCheckoutH2Mux (st : PoolCoordSt) (k : Bytes) : PoolCoordSt :=
  if st.closing then st
  else
    let o := st.origins k
    { st with
      origins := upd st.origins k { o with h2Slots := o.h2Slots + 1 }
      leases := .leaseH2Stream k :: st.leases }

/-- `coordCheckoutH2Connect` preserves `LeaseConservationInv` while the H2 connect is in-flight. -/
theorem coordCheckoutH2Connect_preserves_inv (st : PoolCoordSt) (k : Bytes)
    (hinv : LeaseConservationInv st) : LeaseConservationInv (coordCheckoutH2Connect st k) := by
  unfold coordCheckoutH2Connect; split
  · exact hinv
  . intro k'; by_cases h : k' = k
    . subst h; simp [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, hinv k']
    · simp [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, Ne.symm h, hinv k']

/-- `coordCheckoutH2Connect` denies new H2 checkouts when `st.closing = true`. -/
theorem coordCheckoutH2Connect_closing_denied (st : PoolCoordSt) (k : Bytes)
    (hc : st.closing = true) :
    coordCheckoutH2Connect st k = st := by simp_all [coordCheckoutH2Connect]

/-- Coordinator `coord-h2-register` failure path (`lib/acr_http_pool.aln:694-716`, `client = nil`)
    with faithful `had-lease` (`:700-704`), `closing` (`:700-708`), and non-empty ticket (`:711`)
    guards: does nothing if `.leaseH2Conn k` is untracked; if `closing`, only decrements
    `h2Connecting`; otherwise decrements `h2Connecting` and caches any non-empty ticket returned
    before `gt/tls-split == nil`. -/
def coordH2RegisterFail (st : PoolCoordSt) (k : Bytes) (newTicket : Option String) : PoolCoordSt :=
  if !st.leases.contains (.leaseH2Conn k) then st
  else
    let o := st.origins k
    let tkt1 := if st.closing then o.ticket else cacheNonEmptyTicket o.ticket newTicket
    { st with
      origins := upd st.origins k { o with h2Connecting := o.h2Connecting - 1, ticket := tkt1 }
      leases := st.leases.erase (.leaseH2Conn k) }

/-- Coordinator `coord-h2-register` success path (`lib/acr_http_pool.aln:700-734`) with faithful
    `had-lease`, `closing`, and non-empty ticket (`:711`) guards: does nothing if `.leaseH2Conn k`
    is untracked; if `closing`, closes the new client without opening a stream (`h2Connecting - 1`);
    otherwise swaps `.leaseH2Conn k` for `.leaseH2Stream k`, decrements `h2Connecting`, increments
    `h2Slots`, and caches `newTicket` iff non-empty. -/
def coordH2RegisterOpen (st : PoolCoordSt) (k : Bytes) (newTicket : Option String) : PoolCoordSt :=
  if !st.leases.contains (.leaseH2Conn k) then st
  else
    let o := st.origins k
    if st.closing then
      { st with
        origins := upd st.origins k { o with h2Connecting := o.h2Connecting - 1 }
        leases := st.leases.erase (.leaseH2Conn k) }
    else
      let tkt1 := cacheNonEmptyTicket o.ticket newTicket
      { st with
        origins := upd st.origins k
          { o with h2Connecting := o.h2Connecting - 1, h2Slots := o.h2Slots + 1, ticket := tkt1 }
        leases := .leaseH2Stream k :: st.leases.erase (.leaseH2Conn k) }

/-- Coordinator `coord-h2-done` (`lib/acr_http_pool.aln:767-775`) with faithful `had-lease` guard
    (`:770-772`): does nothing if `.leaseH2Stream k` is untracked; otherwise untracks it and
    decrements `h2Slots`. -/
def coordH2Done (st : PoolCoordSt) (k : Bytes) : PoolCoordSt :=
  if !st.leases.contains (.leaseH2Stream k) then st
  else
    let o := st.origins k
    { st with
      origins := upd st.origins k { o with h2Slots := o.h2Slots - 1 }
      leases := st.leases.erase (.leaseH2Stream k) }

/-- Spurious/duplicate `coordH2Done` with `had-lease = false` is an exact no-op. -/
theorem coordH2Done_no_lease_noop (st : PoolCoordSt) (k : Bytes)
    (hno : st.leases.contains (.leaseH2Stream k) = false) :
    coordH2Done st k = st := by simp_all [coordH2Done]

/-- Coordinator graceful close initiation (`begin-close-origins`, `lib/acr_http_pool.aln:449-462`):
    sets `closing = true` and evicts idle connections while leaving in-flight leases untouched. -/
def coordBeginClose (st : PoolCoordSt) : PoolCoordSt :=
  { st with
    origins := fun k => { st.origins k with idle := 0 }
    closing := true }

/-- Arbitrary interleaved coordinator action (`lib/acr_http_pool.aln:449-775`). -/
inductive CoordAct where
  | checkoutH1 (k : Bytes)
  | releaseH1 (k : Bytes) (keepAlive : Bool) (newTicket : Option String)
  | checkoutH2Connect (k : Bytes)
  | checkoutH2Mux (k : Bytes)
  | h2RegisterFail (k : Bytes) (newTicket : Option String)
  | h2RegisterOpen (k : Bytes) (newTicket : Option String)
  | h2Done (k : Bytes)
  | beginClose
  deriving DecidableEq, Repr

/-- Single interleaved coordinator step. -/
def stepCoord (st : PoolCoordSt) : CoordAct → PoolCoordSt
  | .checkoutH1 k => coordCheckoutH1 st k
  | .releaseH1 k ka tkt => coordReleaseH1 st k ka tkt
  | .checkoutH2Connect k => coordCheckoutH2Connect st k
  | .checkoutH2Mux k => coordCheckoutH2Mux st k
  | .h2RegisterFail k tkt => coordH2RegisterFail st k tkt
  | .h2RegisterOpen k tkt => coordH2RegisterOpen st k tkt
  | .h2Done k => coordH2Done st k
  | .beginClose => coordBeginClose st

/-- Execute an arbitrary interleaved sequence of coordinator steps. -/
def runCoord (st : PoolCoordSt) (acts : List CoordAct) : PoolCoordSt :=
  acts.foldl stepCoord st

/-- Reachability predicate for the interleaved coordinator state machine. -/
inductive CoordReachable : PoolCoordSt → Prop where
  | init : CoordReachable PoolCoordSt.init
  | step {st : PoolCoordSt} (a : CoordAct) : CoordReachable st → CoordReachable (stepCoord st a)

/-- Helper: `coordReleaseH1` preserves `LeaseConservationInv` from ANY state (thanks to `had-lease`). -/
private theorem coordReleaseH1_preserves_inv (st : PoolCoordSt) (k : Bytes) (ka : Bool)
    (tkt : Option String) (hinv : LeaseConservationInv st) :
    LeaseConservationInv (coordReleaseH1 st k ka tkt) := by
  unfold coordReleaseH1; by_cases hhas : st.leases.contains (.leaseH1 k) = true
  · have hmem : PoolLease.leaseH1 k ∈ st.leases := by simpa [List.contains_eq_mem] using hhas
    simp only [hhas, Bool.not_true, Bool.false_eq_true, reduceIte]; intro k'; by_cases h : k' = k
    . subst h; simp only [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hinv k').1, countLeaseH1, count_erase_self_of_mem hmem]
      · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
    · simp only [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
      have hne1 : PoolLease.leaseH1 k' ≠ PoolLease.leaseH1 k := by
        intro heq; exact h (PoolLease.leaseH1.inj heq)
      refine ⟨?_, ?_, ?_⟩
      · rw [(hinv k').1, countLeaseH1, count_erase_other _ hne1]
      · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
  . simp_all

/-- Helper: `coordH2RegisterFail` preserves `LeaseConservationInv` from ANY state. -/
private theorem coordH2RegisterFail_preserves_inv (st : PoolCoordSt) (k : Bytes)
    (tkt : Option String) (hinv : LeaseConservationInv st) :
    LeaseConservationInv (coordH2RegisterFail st k tkt) := by
  unfold coordH2RegisterFail; by_cases hhas : st.leases.contains (.leaseH2Conn k) = true
  · have hmem : PoolLease.leaseH2Conn k ∈ st.leases := by simpa [List.contains_eq_mem] using hhas
    simp only [hhas, Bool.not_true, Bool.false_eq_true, reduceIte]; intro k'; by_cases h : k' = k
    . subst h; simp only [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_self_of_mem hmem]
      · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
    · simp only [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
      have hne2 : PoolLease.leaseH2Conn k' ≠ PoolLease.leaseH2Conn k := by
        intro heq; exact h (PoolLease.leaseH2Conn.inj heq)
      refine ⟨?_, ?_, ?_⟩
      · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ hne2]
      · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
  . simp_all

/-- Standalone `coordH2RegisterOpen` preserves `LeaseConservationInv` from ANY state (across
    `had-lease = false`, `closing = true`, and normal open). -/
theorem coordH2RegisterOpen_preserves_inv (st : PoolCoordSt) (k : Bytes)
    (newTicket : Option String) (hinv : LeaseConservationInv st) :
    LeaseConservationInv (coordH2RegisterOpen st k newTicket) := by
  unfold coordH2RegisterOpen; by_cases hhas : st.leases.contains (.leaseH2Conn k) = true
  · have hmem : PoolLease.leaseH2Conn k ∈ st.leases := by simpa [List.contains_eq_mem] using hhas
    simp only [hhas, Bool.not_true, Bool.false_eq_true, reduceIte]; split
    . intro k'; by_cases h : k' = k
      . subst h; simp only [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
        refine ⟨?_, ?_, ?_⟩
        · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
        · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_self_of_mem hmem]
        · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
      · simp only [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
        have hne2 : PoolLease.leaseH2Conn k' ≠ PoolLease.leaseH2Conn k := by
          intro heq; exact h (PoolLease.leaseH2Conn.inj heq)
        refine ⟨?_, ?_, ?_⟩
        · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
        · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ hne2]
        · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
    . intro k'; by_cases h : k' = k
      · subst h
        simp only [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, List.count_cons]
        have h1 : (PoolLease.leaseH2Stream k' == PoolLease.leaseH1 k') = false :=
          beq_false_of_ne (by intro heq; cases heq)
        have h2 : (PoolLease.leaseH2Stream k' == PoolLease.leaseH2Conn k') = false :=
          beq_false_of_ne (by intro heq; cases heq)
        have h3 : (PoolLease.leaseH2Stream k' == PoolLease.leaseH2Stream k') = true :=
          beq_self_eq_true _
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
        · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_self_of_mem hmem]
        · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
      · simp only [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, List.count_cons]
        have h1 : (PoolLease.leaseH2Stream k == PoolLease.leaseH1 k') = false :=
          beq_false_of_ne (by intro heq; cases heq)
        have h2 : (PoolLease.leaseH2Stream k == PoolLease.leaseH2Conn k') = false :=
          beq_false_of_ne (by intro heq; cases heq)
        have h3 : (PoolLease.leaseH2Stream k == PoolLease.leaseH2Stream k') = false :=
          beq_false_of_ne (fun heq => h (PoolLease.leaseH2Stream.inj heq).symm)
        have hne2 : PoolLease.leaseH2Conn k' ≠ PoolLease.leaseH2Conn k := by
          intro heq; exact h (PoolLease.leaseH2Conn.inj heq)
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
        · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ hne2]
        · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ (by intro heq; cases heq)]
  . simp_all

/-- Helper: `coordH2Done` preserves `LeaseConservationInv` from ANY state. -/
private theorem coordH2Done_preserves_inv (st : PoolCoordSt) (k : Bytes)
    (hinv : LeaseConservationInv st) : LeaseConservationInv (coordH2Done st k) := by
  unfold coordH2Done; by_cases hhas : st.leases.contains (.leaseH2Stream k) = true
  · have hmem : PoolLease.leaseH2Stream k ∈ st.leases := by simpa [List.contains_eq_mem] using hhas
    simp only [hhas, Bool.not_true, Bool.false_eq_true, reduceIte]; intro k'; by_cases h : k' = k
    . subst h; simp only [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_self_of_mem hmem]
    · simp only [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream]
      have hne3 : PoolLease.leaseH2Stream k' ≠ PoolLease.leaseH2Stream k := by
        intro heq; exact h (PoolLease.leaseH2Stream.inj heq)
      refine ⟨?_, ?_, ?_⟩
      · rw [(hinv k').1, countLeaseH1, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.1, countLeaseH2Conn, count_erase_other _ (by intro heq; cases heq)]
      · rw [(hinv k').2.2, countLeaseH2Stream, count_erase_other _ hne3]
  . simp_all

/-- Inductive step theorem: EVERY interleaved coordinator action (`CoordAct`) preserves
    `LeaseConservationInv`, including `closing` denial, idle H1 reuse, H2 multiplexing,
    spurious/duplicate release (`had-lease = false`), and `beginClose`. -/
theorem stepCoord_preserves_leaseConservation (st : PoolCoordSt) (a : CoordAct)
    (hinv : LeaseConservationInv st) : LeaseConservationInv (stepCoord st a) := by
  cases a with
  | checkoutH1 k => exact coordCheckoutH1_preserves_inv st k hinv
  | releaseH1 k ka tkt => exact coordReleaseH1_preserves_inv st k ka tkt hinv
  | checkoutH2Connect k => exact coordCheckoutH2Connect_preserves_inv st k hinv
  | checkoutH2Mux k =>
    simp only [stepCoord]; unfold coordCheckoutH2Mux; split
    · exact hinv
    . intro k'; by_cases h : k' = k
      . subst h; simp [upd_same, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, hinv k']
      · simp [upd_other _ _ h, countLeaseH1, countLeaseH2Conn, countLeaseH2Stream, Ne.symm h, hinv k']
  | h2RegisterFail k tkt => exact coordH2RegisterFail_preserves_inv st k tkt hinv
  | h2RegisterOpen k tkt => exact coordH2RegisterOpen_preserves_inv st k tkt hinv
  | h2Done k => exact coordH2Done_preserves_inv st k hinv
  | beginClose => exact hinv

/-- Full inductive invariance over arbitrary interleaved coordinator executions: EVERY state
    reachable via `CoordReachable` satisfies `LeaseConservationInv`. -/
theorem coordReachable_leaseConservationInv {st : PoolCoordSt} (hr : CoordReachable st) :
    LeaseConservationInv st := by
  induction hr with
  | init => exact init_leaseConservationInv
  | step a _ ih => exact stepCoord_preserves_leaseConservation _ a ih

/-- Multi-step sequence corollary: any interleaved `List CoordAct` preserves `LeaseConservationInv`. -/
theorem runCoord_preserves_leaseConservation (st : PoolCoordSt) (acts : List CoordAct)
    (hinv : LeaseConservationInv st) : LeaseConservationInv (runCoord st acts) := by
  induction acts generalizing st with
  | nil => exact hinv
  | cons a rest ih => exact ih (stepCoord st a) (stepCoord_preserves_leaseConservation st a hinv)

/-- Coordinator `coord-h2-register` success followed by `coord-h2-done` stream completion. -/
def coordH2RegisterAndFinish (st : PoolCoordSt) (k : Bytes) (newTicket : Option String) :
    PoolCoordSt :=
  coordH2Done (coordH2RegisterOpen st k newTicket) k

/-- Full H2 connect cycle (`coordCheckoutH2Connect` -> `connect-h2-one` -> `coord-h2-register`).
    Denies immediately when `st.closing = true`. Threads `tkt` faithfully through `splitNil`
    (`lib/acr_http_pool.aln:1159-1160, 711-713`). Under `.unguarded`, a throw unwinds BEFORE
    `PoolH2Register`, permanently leaking `h2Connecting`! -/
def runPinnedH2Cycle (wm : TlsWrapMode) (st : PoolCoordSt) (k : Bytes)
    (out : ConnectOutcome) : PoolCoordSt :=
  if st.closing then st
  else
    let st1 := coordCheckoutH2Connect st k
    match evalTlsConnect wm out with
    | .unwoundThrow => st1
    | .failedNil tkt => coordH2RegisterFail st1 k tkt
    | .connected _ tkt => coordH2RegisterAndFinish st1 k tkt

/-- Exact stream-failure health classification in `run-h2-on-slot` (`lib/acr_http_pool.aln:1268-1285`):
    `"request timeout"` and `"response body exceeds max-body"` keep the shared H2 connection `'ok`
    and never retry; `"stream failed to start"` drains; other fatal errors mark `'dead`. -/
def h2StreamFailurePolicy (detail : String) : String × Bool :=
  if detail = "request timeout" || detail = "response body exceeds max-body" then
    ("ok", false)
  else if detail = "stream failed to start" then
    ("drain", true)
  else
    ("dead", true)

/-- Streaming response-cap exceedance resets only the offending H2 stream (`'ok`, no retry),
    preserving the shared multiplexed H2 connection for sibling streams. -/
theorem h2_max_body_keeps_conn_healthy :
    h2StreamFailurePolicy "response body exceeds max-body" = ("ok", false) := by decide +kernel

/-- Zero lease leak on ANY failed H1 pinned HTTPS connect under `tls-connect-safe`:
    `active`, `h2Connecting`, `h2Slots`, `idle`, `ticket`, and `leases` are ALL restored to
    their exact pre-call values! -/
theorem h1_safe_fail_zero_leak (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (keepAlive : Bool) (hf : out.isFail = true) :
    runPinnedH1Cycle .safe st k out keepAlive = st := by
  obtain ⟨tkt, hnil⟩ := tlsConnectSafe_fail_is_nil out hf
  unfold runPinnedH1Cycle; cases hcl : st.closing
  · simp only [Bool.false_eq_true, ↓reduceIte, hnil]
    cases st with
    | mk origins leases closing =>
      subst hcl
      simp only [coordCheckoutH1Fresh, coordReleaseH1, Bool.false_eq_true, ↓reduceIte,
        List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        upd_same, upd_upd, Nat.add_sub_cancel, Bool.false_and, List.erase_cons_head]
      congr 1; exact upd_self origins k
  · simp

/-- Zero lease leak on ANY failed H2 pinned connect (including `throwBadCa`, `throwBadClientCert`,
    `throwWrongPin`, `alpnMismatch`, `splitNil tkt`, `connectNil`) under `tls-connect-safe`:
    `leases`, `closing`, every other origin `k' ≠ k`, and every counter (`active`, `idle`,
    `h2Connecting`, `h2Slots`) on `k` are restored identically! (On `.splitNil (some t)`,
    `origins[k].ticket` faithfully caches the same-origin ticket `some t`, matching
    `lib/acr_http_pool.aln:711-713, 1159-1160`.) -/
theorem h2_safe_fail_zero_leak (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (hf : out.isFail = true) :
    let st' := runPinnedH2Cycle .safe st k out
    st'.leases = st.leases ∧
    st'.closing = st.closing ∧
    (∀ k', k' ≠ k → st'.origins k' = st.origins k') ∧
    (st'.origins k).idle = (st.origins k).idle ∧
    (st'.origins k).active = (st.origins k).active ∧
    (st'.origins k).h2Connecting = (st.origins k).h2Connecting ∧
    (st'.origins k).h2Slots = (st.origins k).h2Slots := by
  obtain ⟨tkt, hnil⟩ := tlsConnectSafe_fail_is_nil out hf
  unfold runPinnedH2Cycle; cases hcl : st.closing
  · simp only [Bool.false_eq_true, ↓reduceIte, hnil]
    cases st with
    | mk origins leases closing =>
      subst hcl
      simp [coordCheckoutH2Connect, coordH2RegisterFail, upd_same, upd_upd,
        List.erase_cons_head]
      intro k' hne; rw [upd_other _ _ hne]
  · simp [hcl]

/-- Exact state restoration when an H2 failure yields no ticket (`evalTlsConnect .safe out = .failedNil none`,
    covering `throwBadCa`, `throwBadClientCert`, `throwWrongPin`, `alpnMismatch`, `connectNil`, and
    `splitNil none`). -/
theorem h2_safe_fail_no_ticket_exact (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (hnil : evalTlsConnect .safe out = .failedNil none) :
    runPinnedH2Cycle .safe st k out = st := by
  unfold runPinnedH2Cycle; cases hcl : st.closing
  · simp only [Bool.false_eq_true, ↓reduceIte, hnil]
    cases st with
    | mk origins leases closing =>
      subst hcl
      simp only [coordCheckoutH2Connect, coordH2RegisterFail, Bool.false_eq_true, ↓reduceIte,
        List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        upd_same, upd_upd, Nat.add_sub_cancel, List.erase_cons_head]
      congr 1; exact upd_self origins k
  · simp

/-- Faithful `splitNil (some t)` behavior (`lib/acr_http_pool.aln:711-713, 1159-1160`): when
    `!st.closing` and `t.length > 0`, `gt/tls-split == nil` caches `some t` on the same origin `k`
    while leaking zero leases and never modifying any other origin `k' ≠ k`. -/
theorem h2_safe_splitNil_caches_own_ticket_zero_leak (st : PoolCoordSt) (k : Bytes) (t : String)
    (hopen : st.closing = false) (ht : t.length > 0) :
    let st' := runPinnedH2Cycle .safe st k (.splitNil (some t))
    (st'.origins k).ticket = some t ∧
    st'.leases = st.leases ∧
    (st'.origins k).h2Connecting = (st.origins k).h2Connecting ∧
    (∀ k', k' ≠ k → st'.origins k' = st.origins k') := by
  simp_all [cacheNonEmptyTicket, coordCheckoutH2Connect, coordH2RegisterFail, evalTlsConnect, runPinnedH2Cycle,
      upd_other, upd_same, upd_upd]

/-- Under `tls-connect-safe`, ANY H1 pinned cycle (success or failure) preserves `LeaseConservationInv`. -/
theorem h1_safe_preserves_leaseConservation (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (keepAlive : Bool) (hinv : LeaseConservationInv st) :
    LeaseConservationInv (runPinnedH1Cycle .safe st k out keepAlive) := by
  cases out with
  | ok r tkt =>
    unfold runPinnedH1Cycle; cases hcl : st.closing
    . simp only [Bool.false_eq_true, reduceIte, evalTlsConnect]; apply coordReleaseH1_preserves_inv
      intro k'; by_cases h : k' = k
      · subst h
        simp [coordCheckoutH1Fresh, hcl, upd_same, countLeaseH1, countLeaseH2Conn,
          countLeaseH2Stream, hinv k']
      · simp [coordCheckoutH1Fresh, hcl, upd_other _ _ h, countLeaseH1, countLeaseH2Conn,
          countLeaseH2Stream, Ne.symm h, hinv k']
    · simp [hinv]
  | alpnMismatch => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hinv
  | splitNil _ => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hinv
  | connectNil => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hinv
  | throwBadCa => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hinv
  | throwBadClientCert => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hinv
  | throwWrongPin => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hinv

/-- Under `tls-connect-safe`, ANY H2 pinned cycle (success or failure, including `splitNil tkt`)
    preserves `LeaseConservationInv`. -/
theorem h2_safe_preserves_leaseConservation (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (hinv : LeaseConservationInv st) :
    LeaseConservationInv (runPinnedH2Cycle .safe st k out) := by
  unfold runPinnedH2Cycle; cases hcl : st.closing
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := coordCheckoutH2Connect_preserves_inv st k hinv
    cases hres : evalTlsConnect .safe out with
    | unwoundThrow => exact absurd hres (tlsConnectSafe_never_unwinds out)
    | failedNil tkt => exact coordH2RegisterFail_preserves_inv _ k tkt h1
    | connected _ tkt =>
      exact coordH2Done_preserves_inv _ k (coordH2RegisterOpen_preserves_inv _ k tkt h1)
  · simp [hinv]

/-- Under `tls-connect-safe`, ANY H1 cycle (success or failure) preserves `originsDrainedP`
    (post-close draining abstraction). -/
theorem h1_safe_preserves_originsDrainedP (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (keepAlive : Bool) (hdr : originsDrainedP st) :
    originsDrainedP (runPinnedH1Cycle .safe st k out keepAlive) := by
  cases out with
  | ok r tkt =>
    unfold runPinnedH1Cycle; cases hcl : st.closing
    · intro k'
      simp only [Bool.false_eq_true, ↓reduceIte, evalTlsConnect, coordCheckoutH1Fresh, hcl,
        coordReleaseH1, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        upd_same, upd_upd, Nat.add_sub_cancel]
      by_cases heq : k' = k
      · subst heq; simp [upd_same]; exact hdr k'
      · simp [upd_other _ _ heq]; exact hdr k'
    · simp [hdr]
  | alpnMismatch => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hdr
  | splitNil _ => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hdr
  | connectNil => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hdr
  | throwBadCa => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hdr
  | throwBadClientCert => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hdr
  | throwWrongPin => rw [h1_safe_fail_zero_leak st k _ keepAlive rfl]; exact hdr

/-- Under `tls-connect-safe`, ANY H2 cycle (success or failure, including `splitNil tkt`)
    preserves `originsDrainedP` (post-close draining abstraction). -/
theorem h2_safe_preserves_originsDrainedP (st : PoolCoordSt) (k : Bytes) (out : ConnectOutcome)
    (hdr : originsDrainedP st) :
    originsDrainedP (runPinnedH2Cycle .safe st k out) := by
  cases out with
  | ok r tkt =>
    unfold runPinnedH2Cycle; cases hcl : st.closing
    · intro k'
      simp only [Bool.false_eq_true, ↓reduceIte, evalTlsConnect, coordCheckoutH2Connect, hcl,
        coordH2RegisterAndFinish, coordH2RegisterOpen, coordH2Done, List.contains_cons,
        beq_self_eq_true, Bool.true_or, Bool.not_true, upd_same, upd_upd, Nat.add_sub_cancel]
      by_cases heq : k' = k
      · subst heq; simp [upd_same]; exact hdr k'
      · simp [upd_other _ _ heq]; exact hdr k'
    · simp [hdr]
  | alpnMismatch =>
    have h := h2_safe_fail_zero_leak st k .alpnMismatch rfl; intro k'; by_cases heq : k' = k
    · subst heq; exact ⟨h.2.2.2.2.1 ▸ (hdr k').1, h.2.2.2.2.2.1 ▸ (hdr k').2.1, h.2.2.2.2.2.2 ▸ (hdr k').2.2⟩
    · rw [h.2.2.1 k' heq]; exact hdr k'
  | splitNil tkt =>
    have h := h2_safe_fail_zero_leak st k (.splitNil tkt) rfl; intro k'; by_cases heq : k' = k
    · subst heq; exact ⟨h.2.2.2.2.1 ▸ (hdr k').1, h.2.2.2.2.2.1 ▸ (hdr k').2.1, h.2.2.2.2.2.2 ▸ (hdr k').2.2⟩
    · rw [h.2.2.1 k' heq]; exact hdr k'
  | connectNil =>
    have h := h2_safe_fail_zero_leak st k .connectNil rfl; intro k'; by_cases heq : k' = k
    · subst heq; exact ⟨h.2.2.2.2.1 ▸ (hdr k').1, h.2.2.2.2.2.1 ▸ (hdr k').2.1, h.2.2.2.2.2.2 ▸ (hdr k').2.2⟩
    · rw [h.2.2.1 k' heq]; exact hdr k'
  | throwBadCa =>
    have h := h2_safe_fail_zero_leak st k .throwBadCa rfl; intro k'; by_cases heq : k' = k
    · subst heq; exact ⟨h.2.2.2.2.1 ▸ (hdr k').1, h.2.2.2.2.2.1 ▸ (hdr k').2.1, h.2.2.2.2.2.2 ▸ (hdr k').2.2⟩
    · rw [h.2.2.1 k' heq]; exact hdr k'
  | throwBadClientCert =>
    have h := h2_safe_fail_zero_leak st k .throwBadClientCert rfl; intro k'; by_cases heq : k' = k
    · subst heq; exact ⟨h.2.2.2.2.1 ▸ (hdr k').1, h.2.2.2.2.2.1 ▸ (hdr k').2.1, h.2.2.2.2.2.2 ▸ (hdr k').2.2⟩
    · rw [h.2.2.1 k' heq]; exact hdr k'
  | throwWrongPin =>
    have h := h2_safe_fail_zero_leak st k .throwWrongPin rfl; intro k'; by_cases heq : k' = k
    · subst heq; exact ⟨h.2.2.2.2.1 ▸ (hdr k').1, h.2.2.2.2.2.1 ▸ (hdr k').2.1, h.2.2.2.2.2.2 ▸ (hdr k').2.2⟩
    · rw [h.2.2.1 k' heq]; exact hdr k'

/-- Origin slot isolation (H1): executing a pinned H1 cycle on `keyA` NEVER modifies `origins keyB`
    (neither `ticket`, `idle`, `active`, `h2Connecting`, nor `h2Slots`) for any `keyB ≠ keyA`. -/
theorem h1_safe_updates_only_own_origin (st : PoolCoordSt) {keyA keyB : Bytes}
    (hne : keyB ≠ keyA) (out : ConnectOutcome) (keepAlive : Bool) :
    (runPinnedH1Cycle .safe st keyA out keepAlive).origins keyB = st.origins keyB := by
  cases out with
  | ok r tkt =>
    unfold runPinnedH1Cycle; cases hcl : st.closing
    · simp only [Bool.false_eq_true, ↓reduceIte, evalTlsConnect, coordCheckoutH1Fresh, hcl,
        coordReleaseH1, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        upd_upd, upd_other _ _ hne]
    · simp
  | alpnMismatch => rw [h1_safe_fail_zero_leak st keyA _ keepAlive rfl]
  | splitNil _ => rw [h1_safe_fail_zero_leak st keyA _ keepAlive rfl]
  | connectNil => rw [h1_safe_fail_zero_leak st keyA _ keepAlive rfl]
  | throwBadCa => rw [h1_safe_fail_zero_leak st keyA _ keepAlive rfl]
  | throwBadClientCert => rw [h1_safe_fail_zero_leak st keyA _ keepAlive rfl]
  | throwWrongPin => rw [h1_safe_fail_zero_leak st keyA _ keepAlive rfl]

/-- Origin slot isolation (H2): executing a pinned H2 cycle on `keyA` (including `splitNil tkt`)
    NEVER modifies `origins keyB` for any `keyB ≠ keyA`. -/
theorem h2_safe_updates_only_own_origin (st : PoolCoordSt) {keyA keyB : Bytes}
    (hne : keyB ≠ keyA) (out : ConnectOutcome) :
    (runPinnedH2Cycle .safe st keyA out).origins keyB = st.origins keyB := by
  cases out with
  | ok r tkt =>
    unfold runPinnedH2Cycle; cases hcl : st.closing
    · simp only [Bool.false_eq_true, ↓reduceIte, evalTlsConnect, coordCheckoutH2Connect, hcl,
        coordH2RegisterAndFinish, coordH2RegisterOpen, coordH2Done, List.contains_cons,
        beq_self_eq_true, Bool.true_or, Bool.not_true, upd_upd, upd_other _ _ hne]
    · simp
  | alpnMismatch => exact (h2_safe_fail_zero_leak st keyA .alpnMismatch rfl).2.2.1 keyB hne
  | splitNil tkt => exact (h2_safe_fail_zero_leak st keyA (.splitNil tkt) rfl).2.2.1 keyB hne
  | connectNil => exact (h2_safe_fail_zero_leak st keyA .connectNil rfl).2.2.1 keyB hne
  | throwBadCa => exact (h2_safe_fail_zero_leak st keyA .throwBadCa rfl).2.2.1 keyB hne
  | throwBadClientCert => exact (h2_safe_fail_zero_leak st keyA .throwBadClientCert rfl).2.2.1 keyB hne
  | throwWrongPin => exact (h2_safe_fail_zero_leak st keyA .throwWrongPin rfl).2.2.1 keyB hne

/-- End-to-end cross-site PSK non-sharing theorem (non-vacuous localized collision-extraction form):
    unless `H.digest` collides on the concrete finite preimages in `dialHashInputs` for Site A vs
    Site B, if Site A (`partA`) completes a pinned HTTPS handshake and caches non-empty `tktA` on
    `keyA`, a subsequent pinned request from Site B (`partB ≠ partA`) to the exact same
    `(scheme, ip, port, auth, topts, cap)` observes `ticket = none` and offers
    `session-ticket = none` (even if `poolBase` carries a default `'session-ticket`), while Site A
    retains `some tktA`. Instantiated non-vacuously on `concreteHash32` in
    `wit_cross_site_psk_nonvacuous_instantiation`. -/
theorem cross_site_psk_never_shared (H : FixedHash)
    (scheme ip auth authHost alpn : String) (port cap : Nat)
    (poolBase dialOpts topts : OptMap) {partA partB : String} (tktA : String)
    (hcr : ¬ CollisionIn H.digest
      (dialHashInputs H scheme ip port auth partA topts cap)
      (dialHashInputs H scheme ip port auth partB topts cap))
    (hne : partA ≠ partB) (htkt : tktA.length > 0) :
    let keyA := dialOriginKey H scheme ip port auth partA topts cap
    let keyB := dialOriginKey H scheme ip port auth partB topts cap
    let st1 := runPinnedH1Cycle .safe PoolCoordSt.init keyA (.ok false (some tktA)) true
    keyA ≠ keyB ∧
    (st1.origins keyA).ticket = some tktA ∧
    (st1.origins keyB).ticket = none ∧
    lookupOpt (pinnedEffectiveTlsOpts true poolBase dialOpts authHost
      (st1.origins keyB).ticket alpn) "session-ticket" = none := by
  intro keyA keyB st1
  have hk : keyA ≠ keyB :=
    dial_diff_partition_disjoint H scheme scheme ip ip auth auth port port cap cap topts topts hcr hne
  have hB : (st1.origins keyB).ticket = none := by
    have h := h1_safe_updates_only_own_origin PoolCoordSt.init (Ne.symm hk) (.ok false (some tktA)) true
    rw [h]; rfl
  have hA : (st1.origins keyA).ticket = some tktA := by
    simp [st1, runPinnedH1Cycle, evalTlsConnect, coordCheckoutH1Fresh, coordReleaseH1,
      cacheNonEmptyTicket, htkt, PoolCoordSt.init, upd_same]
  refine ⟨hk, hA, hB, ?_⟩
  rw [hB]; exact pinned_strips_pool_and_dial_ticket poolBase dialOpts authHost alpn

/-! ### 2.7 Pillar 2 Mutation Counterexamples (Matching Review Live PoCs) -/

/-- Mutation 1 (pre-`HIGH-1`): unguarded `acr-tls-connect-opts` throws on bad `'ca-pem`,
    permanently leaking `active = 1` and `leaseH1` and blocking `originsDrainedP`, whereas
    faithful `tls-connect-safe` restores `active = 0` and `originsDrainedP`. -/
theorem mut1_unguarded_tls_leaks_h1_lease (k : Bytes) :
    let stBad := runPinnedH1Cycle .unguarded PoolCoordSt.init k .throwBadCa false
    let stGood := runPinnedH1Cycle .safe PoolCoordSt.init k .throwBadCa false
    (stBad.origins k).active = 1 ∧ ¬ originsDrainedP stBad ∧
    (stGood.origins k).active = 0 ∧ originsDrainedP stGood := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [runPinnedH1Cycle, evalTlsConnect, coordCheckoutH1Fresh, upd_same, PoolCoordSt.init,
      OriginPoolSt.empty]
  . intro hdr; have h0 := (hdr k).1
    simp [runPinnedH1Cycle, evalTlsConnect, coordCheckoutH1Fresh, upd_same, PoolCoordSt.init,
      OriginPoolSt.empty] at h0
  . rw [h1_safe_fail_zero_leak PoolCoordSt.init k .throwBadCa false rfl]; rfl
  · exact h1_safe_preserves_originsDrainedP PoolCoordSt.init k .throwBadCa false init_originsDrainedP

/-- Mutation 1 for H2 (pre-`HIGH-1`): unguarded `acr-tls-connect-opts` throws on bad `'ca-pem` in
    `connect-h2-one`, permanently leaking `h2Connecting = 1` and blocking `originsDrainedP`, whereas
    faithful `tls-connect-safe` restores `h2Connecting = 0` and `originsDrainedP`. -/
theorem mut1_unguarded_tls_leaks_h2_lease (k : Bytes) :
    let stBad := runPinnedH2Cycle .unguarded PoolCoordSt.init k .throwBadCa
    let stGood := runPinnedH2Cycle .safe PoolCoordSt.init k .throwBadCa
    (stBad.origins k).h2Connecting = 1 ∧ ¬ originsDrainedP stBad ∧
    (stGood.origins k).h2Connecting = 0 ∧ originsDrainedP stGood := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [runPinnedH2Cycle, evalTlsConnect, coordCheckoutH2Connect, upd_same, PoolCoordSt.init,
      OriginPoolSt.empty]
  . intro hdr; have h0 := (hdr k).2.1
    simp [runPinnedH2Cycle, evalTlsConnect, coordCheckoutH2Connect, upd_same, PoolCoordSt.init,
      OriginPoolSt.empty] at h0
  . rw [h2_safe_fail_no_ticket_exact PoolCoordSt.init k .throwBadCa rfl]; rfl
  · exact h2_safe_preserves_originsDrainedP PoolCoordSt.init k .throwBadCa init_originsDrainedP

/-- Mutation 2 (pre-`MEDIUM-1`): omitting `(fx> (len sni) 0)` in `https-fetch-dial-impl` ACCEPTS
    `sni = ""` because `httpAuthoritySplit "" = ("", 0)`, whereas the faithful guard REJECTS it! -/
theorem mut2_omit_nonempty_sni_accepts_empty :
    httpsFetchDialValid false "127.0.0.1" 8443 "" "GET" "/" [("ca-pem", "CERT-DATA")] = true ∧
    httpsFetchDialValid true "127.0.0.1" 8443 "" "GET" "/" [("ca-pem", "CERT-DATA")] = false := by
  decide +kernel

/-- Mutation 3 (pre-`LOW-1`): omitting `(del to 'session-ticket)` in `http-pool-request-pinned`
    offers a pool-default `'session-ticket` ("TKT-SITE-A") across distinct `partition-key`s even
    when the target partition has no cached ticket (`none`), whereas faithful stripping offers
    `none`. -/
theorem mut3_omit_del_ticket_leaks_cross_site :
    let poolBase : OptMap := [("session-ticket", "TKT-SITE-A"), ("ca-pem", "CERT-DATA")]
    lookupOpt (pinnedEffectiveTlsOpts false poolBase [] "cdn.example" none "http/1.1")
      "session-ticket" = some "TKT-SITE-A" ∧
    lookupOpt (pinnedEffectiveTlsOpts true poolBase [] "cdn.example" none "http/1.1")
      "session-ticket" = none := by decide +kernel

end HttpPoolIsolationSafety

/-! ============================================================================
    Section 3: Kernel-Reduced End-to-End Witnesses (`TreeShakePoolWitnesses`)
    ============================================================================ -/

namespace TreeShakePoolWitnesses

open TreeShakeSafety
open HttpPoolIsolationSafety

-- Concrete call-graph symbol IDs for Wave 13B specialization witnesses
private def symMain : SymId := 0
private def symSpawn : SymId := 1
private def symSend : SymId := 2
private def symMonitor : SymId := 3
private def symTcpConnect : SymId := 10
private def symReactorEnsure : SymId := 11
private def symNodeConnect : SymId := 20
private def symRmonAdd : SymId := 21
private def symReactorHelper : SymId := 12

private def testIsReactor (s : SymId) : Bool :=
  s == symTcpConnect || s == symReactorEnsure || s == symReactorHelper

private def testIsNode (s : SymId) : Bool :=
  s == symNodeConnect || s == symRmonAdd

/-- Witness 1: Actor-only closed ELF graph (`main -> spawn, send, monitor`) converges to
    `FeatureState.bot = ⟨false, false⟩`, adding both `"acr-no-node"` and `"acr-no-reactor"` ahead
    of `["x86-64", "portable"]`. -/
theorem wit_actor_only_specialization :
    let G : CallGraph :=
      [(symMain, .always, symSpawn),
       (symMain, .always, symSend),
       (symMain, .always, symMonitor),
       (symMonitor, .needsNode, symReactorEnsure),
       (symMonitor, .needsNode, symRmonAdd),
       (symSend, .needsNode, symNodeConnect)]
    let tk := TargetKind.closedElf ["x86-64", "portable"]
    let fp := featureReach testIsReactor testIsNode (concreteReach G [symMain] 4)
      (initialFeature tk false)
    fp = FeatureState.bot ∧
    featureTarget tk fp = ["acr-no-node", "acr-no-reactor", "x86-64", "portable"] := by decide +kernel

/-- Witness 2: TCP closed ELF graph (`main -> tcp_connect`) converges to
    `FeatureState.reactorOnly = ⟨true, false⟩`, keeping `"acr-no-node"` while enabling reactor. -/
theorem wit_tcp_reactor_specialization :
    let G : CallGraph :=
      [(symMain, .always, symSpawn),
       (symMain, .always, symTcpConnect),
       (symTcpConnect, .always, symReactorEnsure),
       (symSend, .needsNode, symNodeConnect)]
    let tk := TargetKind.closedElf ["x86-64", "portable"]
    let fp := featureReach testIsReactor testIsNode (concreteReach G [symMain] 4)
      (initialFeature tk false)
    fp = FeatureState.reactorOnly ∧
    featureTarget tk fp = ["acr-no-node", "x86-64", "portable"] := by
  decide +kernel

/-- Witness 3: Distributed node closed ELF graph (`main -> node_connect`) converges to
    `FeatureState.top = ⟨true, true⟩` (automatically enabling `hasReactor = true`), leaving
    the ISA/PAL impl-chain untouched. -/
theorem wit_node_full_specialization :
    let G : CallGraph :=
      [(symMain, .always, symNodeConnect),
       (symNodeConnect, .needsNode, symReactorEnsure)]
    let tk := TargetKind.closedElf ["aarch64", "portable"]
    let fp := featureReach testIsReactor testIsNode (concreteReach G [symMain] 4)
      (initialFeature tk false)
    fp = FeatureState.top ∧
    featureTarget tk fp = ["aarch64", "portable"] := by decide +kernel

/-- Witness 4: Two-rescan worst-case chain (`⟨false, false⟩ -> ⟨true, false⟩ -> ⟨true, true⟩`):
    probe 0 reaches a reactor trigger, probe 1 exposes a reactor-gated edge to a node trigger,
    and probe 2 reaches the fixed point `top`. -/
theorem wit_two_rescan_convergence :
    let G : CallGraph :=
      [(symMain, .always, symReactorHelper),
       (symReactorHelper, .needsReactor, symRmonAdd)]
    let r := concreteReach G [symMain] 4
    let f1 := reachStep testIsReactor testIsNode r FeatureState.bot
    let f2 := reachStep testIsReactor testIsNode r f1
    let f3 := reachStep testIsReactor testIsNode r f2
    f1 = FeatureState.reactorOnly ∧
    f2 = FeatureState.top ∧
    f3 = f2 ∧
    featureReach testIsReactor testIsNode r FeatureState.bot = FeatureState.top := by decide +kernel

/-- Witness 5: Open-world descriptor targets (`--acr --lib`, Apple Mach-O, Android) NEVER
    specialize away reactor or node hooks, even on a pure actor-only call graph. -/
theorem wit_open_world_descriptor_never_prunes :
    let G : CallGraph := [(symMain, .always, symSpawn)]
    let tk := TargetKind.descriptor ["acr-lib", "apple", "aarch64", "portable"]
    let fp := featureReach testIsReactor testIsNode (concreteReach G [symMain] 4)
      (initialFeature tk false)
    fp = FeatureState.top ∧
    featureTarget tk fp = ["acr-lib", "apple", "aarch64", "portable"] := by decide +kernel

/-- Witness 6: Concrete ASM leaf pruning drops unvisited `rt_acr_sys_eventfd2` and
    `rt_acr_sys_epoll_pwait` (plus local `rt_acr_signal_return_failed` inside unvisited
    `rt_acr_sys_rt_sigreturn`), while keeping core `rt_acr_ctx_switch`. -/
theorem wit_asm_leaf_pruning_actor_only :
    let leaves := ["rt_acr_sys_eventfd2", "rt_acr_sys_epoll_pwait", "rt_acr_sys_rt_sigreturn"]
    let visited := ["rt_acr_ctx_switch"]
    let ir : List AsmItem :=
      [.lbl "rt_acr_ctx_switch", .inst "ret",
       .lbl "rt_acr_sys_eventfd2", .inst "syscall",
       .lbl "rt_acr_sys_rt_sigreturn", .inst "syscall",
       .lbl "rt_acr_signal_return_failed", .inst "ud2",
       .lbl "rt_acr_sys_epoll_pwait", .inst "syscall",
       .lbl "rt_acr_worker_tramp", .inst "jmp"]
    pruneAsmLeaves leaves visited true ir =
      [.lbl "rt_acr_ctx_switch", .inst "ret",
       .lbl "rt_acr_worker_tramp", .inst "jmp"] := by rfl

/-- Witness 7: End-to-end actor-only runtime trace exercising all passive polls, `oa_i`/`pdl_i`
    slot alloc (`:1120`), `pdl_i` fold into `min_dl` (`:862`), futex sleep/wake, idle reclaim,
    force-exit, remote `send`, remote `monitor`, `demonitor`, and actor reap: exact observation-log
    equality and `obsEq` final-state equivalence between `.specialized` and `.portable`. -/
theorem wit_actor_only_runtime_trace_bisim :
    let tr : List RtAct :=
      [.workerAllocSlots, .workerPreStealPoll false, .workerTickPoll false,
       .workerChooseSleep false, .workerDekkerRecheck false, .workerIdleStealPoll false,
       .workerFoldPeerDl 500, .workerSpinCheck false, .claimWake,
       .signalWorker 1, .signalWorker 2, .reclaimIdleEpfd, .reclaimYield,
       .forceExitCancel, .remoteSend, .remoteMonitor, .demonitor true, .demonitor false,
       .reapActorCleanup]
    runRtObs .specialized FeatureState.bot RtState.init tr =
      runRtObs .portable FeatureState.bot RtState.init tr ∧
    (runRt .specialized FeatureState.bot RtState.init tr).map (fun p => { p.1 with slotsAlloc := false }) =
      (runRt .portable FeatureState.bot RtState.init tr).map (fun p => { p.1 with slotsAlloc := false }) := by
  decide +kernel

/-- Witness 8: End-to-end reactor-only runtime trace with active epoll shard waiters (`smode = 2`,
    reactor kick `kind = 2`) plus remote `monitor`/`demonitor`: exact `.specialized == .portable`. -/
theorem wit_reactor_only_runtime_trace_bisim :
    let tr : List RtAct :=
      [.reactorEnsure, .reactorAddWaiter 2, .workerChooseSleep false,
       .claimWake, .signalWorker 2, .reclaimIdleEpfd, .reclaimYield,
       .remoteSend, .remoteMonitor, .demonitor true, .reapActorCleanup]
    runRt .specialized FeatureState.reactorOnly RtState.init tr =
      runRt .portable FeatureState.reactorOnly RtState.init tr := by rfl

/-- Witness 9: Canonical IPv4 literal validation (`http-ipv4-literal-p`) accepts canonical quads
    and rejects leading zeros, >255 octets, 3-octet, 5-octet, DNS names, and IPv6 literals. -/
theorem wit_ipv4_literal_validation :
    httpIpv4LiteralP "127.0.0.1" = true ∧
    httpIpv4LiteralP "0.0.0.0" = true ∧
    httpIpv4LiteralP "255.255.255.255" = true ∧
    httpIpv4LiteralP "127.0.0.01" = false ∧
    httpIpv4LiteralP "256.0.0.1" = false ∧
    httpIpv4LiteralP "127.0.1" = false ∧
    httpIpv4LiteralP "1.2.3.4.5" = false ∧
    httpIpv4LiteralP "example.com" = false ∧
    httpIpv4LiteralP "[::1]" = false := by decide +kernel

/-- Witness 10: Authority splitting (`http-authority-split`) handles host, host:port, bracketed
    IPv6, empty input, port 0, port 65536, leading-zero port, and CTL/space injection. -/
theorem wit_authority_split_cases :
    httpAuthoritySplit "cdn.example" = ("cdn.example", 0) ∧
    httpAuthoritySplit "cdn.example:8443" = ("cdn.example", 8443) ∧
    httpAuthoritySplit "[::1]:8443" = ("::1", 8443) ∧
    httpAuthoritySplit "" = ("", 0) ∧
    httpAuthoritySplit "cdn.example:0" = ("", 0) ∧
    httpAuthoritySplit "cdn.example:65536" = ("", 0) ∧
    httpAuthoritySplit "cdn.example:080" = ("", 0) ∧
    httpAuthoritySplit "bad host:443" = ("", 0) := by
  decide +kernel

/-- Witness 11: `httpPoolDialError` returns all 9 `ERR_POOL_*` codes fail-closed and `""` on
    valid HTTP, H2C, HTTPS (pin and CA), and H2 pinned dials. -/
theorem wit_dial_error_matrix :
    let pin32 := "0123456789abcdef0123456789abcdef"
    let dOk : HttpPoolDial := ⟨"127.0.0.1", "cdn.example:8443", "https://site-a.test", [("pin", pin32)], 4096⟩
    httpPoolDialError [] "ftp" dOk 8443 = "ERR_POOL_SCHEME" ∧
    httpPoolDialError [] "https" dOk 0 = "ERR_POOL_PORT" ∧
    httpPoolDialError [] "https" { dOk with dialIp := "cdn.example" } 8443 = "ERR_POOL_DIAL_IP" ∧
    httpPoolDialError [] "https" { dOk with authority := "cdn.example:443" } 8443 = "ERR_POOL_AUTHORITY" ∧
    httpPoolDialError [] "https" { dOk with partitionKey := "bad site" } 8443 = "ERR_POOL_PARTITION" ∧
    httpPoolDialError [] "https" { dOk with maxResponseBytes := -1 } 8443 = "ERR_POOL_LIMIT" ∧
    httpPoolDialError [] "https" { dOk with authority := "[::1]:8443" } 8443 = "ERR_POOL_SNI" ∧
    httpPoolDialError [] "https" { dOk with tlsOpts := [("pin", pin32), ("sni", "evil.test")] } 8443 = "ERR_POOL_SNI" ∧
    httpPoolDialError [] "https" { dOk with tlsOpts := [("pin", pin32), ("insecure-skip-verify", "true")] } 8443 = "ERR_POOL_TLS_INSECURE" ∧
    httpPoolDialError [] "https" { dOk with tlsOpts := [] } 8443 = "ERR_POOL_TLS_TRUST" ∧
    httpPoolDialError [] "https" { dOk with tlsOpts := [("pin", "short"), ("ca-pem", "CERT")] } 8443 = "ERR_POOL_TLS_TRUST" ∧
    httpPoolDialError [] "http" { dOk with tlsOpts := [] } 8443 = "" ∧
    httpPoolDialError [] "h2c" { dOk with tlsOpts := [] } 8443 = "" ∧
    httpPoolDialError [] "https" dOk 8443 = "" ∧
    httpPoolDialError [] "h2" { dOk with tlsOpts := [("ca-pem", "CERT")] } 8443 = "" := by
  decide +kernel

/-- Witness 12: `stripHostHeaders` and `pinnedH1Headers` drop caller-supplied `"Host"`, `"host"`,
    and `" HOST "` headers and install only the pinned authority. -/
theorem wit_strip_host_headers :
    let hdrs : OptMap :=
      [("Host", "evil.test"), ("X-Trace", "1"), (" host ", "spoof.test"), ("HOST", "dup.test")]
    stripHostHeaders hdrs = [("X-Trace", "1")] ∧
    pinnedH1Headers hdrs "cdn.example:8443" = [("Host", "cdn.example:8443"), ("X-Trace", "1")] := by decide +kernel

private theorem natDec_8443 : natDec 8443 = ['8', '4', '4', '3'] := by
  unfold natDec
  rw [natDecRev.eq_def 8443]; simp only [show ¬(8443 < 10) by decide, ↓reduceDIte]
  rw [natDecRev.eq_def 844]; simp only [show ¬(844 < 10) by decide, ↓reduceDIte]
  rw [natDecRev.eq_def 84]; simp only [show ¬(84 < 10) by decide, ↓reduceDIte]
  rw [natDecRev.eq_def 8]; simp only [show (8 < 10) by decide, reduceDIte] <;> rfl

private theorem natDec_4096 : natDec 4096 = ['4', '0', '9', '6'] := by
  unfold natDec
  rw [natDecRev.eq_def 4096]; simp only [show ¬(4096 < 10) by decide, ↓reduceDIte]
  rw [natDecRev.eq_def 409]; simp only [show ¬(409 < 10) by decide, ↓reduceDIte]
  rw [natDecRev.eq_def 40]; simp only [show ¬(40 < 10) by decide, ↓reduceDIte]
  rw [natDecRev.eq_def 4]; simp only [show (4 < 10) by decide, reduceDIte] <;> rfl

/-- Witness 13: Concrete browser Site-A vs Site-B PSK non-sharing trace computed with ACTUAL
    `dialOriginKey concreteHash32` outputs (real `FixedHash` instance, zero hand-written mock
    keys): `keyA ≠ keyB`, Site A caches `"ACT1-SITE-A"`, Site B gets `none` and offers
    `session-ticket = none` even when the pool default carries a ticket, and Site A retains
    `"ACT1-SITE-A"`. -/
theorem wit_site_a_vs_site_b_psk_isolation :
    let topts : OptMap := [("ca-pem", "CERT")]
    let keyA : Bytes :=
      dialOriginKey concreteHash32 "https" "127.0.0.1" 8443 "cdn.example:8443"
        "https://site-a.test" topts 4096
    let keyB : Bytes :=
      dialOriginKey concreteHash32 "https" "127.0.0.1" 8443 "cdn.example:8443"
        "https://site-b.test" topts 4096
    let poolBase : OptMap := [("session-ticket", "TKT-POOL-DEFAULT"), ("ca-pem", "CERT")]
    let st1 := runPinnedH1Cycle .safe PoolCoordSt.init keyA (.ok false (some "ACT1-SITE-A")) true
    let tktForB := (st1.origins keyB).ticket
    let offeredToB := lookupOpt (pinnedEffectiveTlsOpts true poolBase [] "cdn.example" tktForB "http/1.1")
      "session-ticket"
    let offeredToA := lookupOpt (pinnedEffectiveTlsOpts true poolBase [] "cdn.example" (st1.origins keyA).ticket "http/1.1")
      "session-ticket"
    keyA ≠ keyB ∧
    tktForB = none ∧
    offeredToB = none ∧
    offeredToA = some "ACT1-SITE-A" ∧
    (st1.origins keyA).active = 0 ∧
    (st1.origins keyB).active = 0 := by decide +kernel

/-- Witness 13b (machine-checked non-vacuity of `¬ CollisionIn`): proves directly by kernel
    reduction that `concreteHash32.digest` has ZERO collision across the concrete finite
    preimage lists `dialHashInputs` for Site A vs Site B on Witness 13's inputs. -/
theorem wit_site_a_vs_site_b_no_local_collision :
    let topts : OptMap := [("ca-pem", "CERT")]
    ¬ CollisionIn concreteHash32.digest
      (dialHashInputs concreteHash32 "https" "127.0.0.1" 8443 "cdn.example:8443"
        "https://site-a.test" topts 4096)
      (dialHashInputs concreteHash32 "https" "127.0.0.1" 8443 "cdn.example:8443"
        "https://site-b.test" topts 4096) := by
  dsimp only [CollisionIn, dialHashInputs, dialOriginKeyBody, dialTlsHashInputs, dialTlsDigest,
    tlsScopeHashInputs, tlsScopeDigest, tlsScopeDigestBody]
  decide +kernel

/-- Witness 13c (direct non-vacuous application of `cross_site_psk_never_shared`): applies the
    restated headline theorem directly to `wit_site_a_vs_site_b_no_local_collision` on
    `concreteHash32` and Witness 13's exact inputs, proving the theorem hypothesis is genuinely
    satisfiable and yields Site-A / Site-B PSK non-sharing. -/
theorem wit_cross_site_psk_nonvacuous_instantiation :
    let topts : OptMap := [("ca-pem", "CERT")]
    let poolBase : OptMap := [("session-ticket", "TKT-POOL-DEFAULT"), ("ca-pem", "CERT")]
    let keyA := dialOriginKey concreteHash32 "https" "127.0.0.1" 8443 "cdn.example:8443"
      "https://site-a.test" topts 4096
    let keyB := dialOriginKey concreteHash32 "https" "127.0.0.1" 8443 "cdn.example:8443"
      "https://site-b.test" topts 4096
    let st1 := runPinnedH1Cycle .safe PoolCoordSt.init keyA (.ok false (some "ACT1-SITE-A")) true
    keyA ≠ keyB ∧
    (st1.origins keyA).ticket = some "ACT1-SITE-A" ∧
    (st1.origins keyB).ticket = none ∧
    lookupOpt (pinnedEffectiveTlsOpts true poolBase [] "cdn.example"
      (st1.origins keyB).ticket "http/1.1") "session-ticket" = none :=
  cross_site_psk_never_shared concreteHash32 "https" "127.0.0.1" "cdn.example:8443"
    "cdn.example" "http/1.1" 8443 4096
    [("session-ticket", "TKT-POOL-DEFAULT"), ("ca-pem", "CERT")] [] [("ca-pem", "CERT")]
    "ACT1-SITE-A"
    wit_site_a_vs_site_b_no_local_collision
    (by decide)
    (by decide)

/-- Witness 14: Bad-CA fail-closed lease recovery trace for both H1 and H2 under
    `tls-connect-safe`, contrasted against the pre-`HIGH-1` unguarded leak. -/
theorem wit_bad_ca_fail_closed_recovery :
    let k : Bytes := "dial:https://127.0.0.1:8443#BAD-CA".toList
    let sH1Safe := runPinnedH1Cycle .safe PoolCoordSt.init k .throwBadCa false
    let sH1Bad  := runPinnedH1Cycle .unguarded PoolCoordSt.init k .throwBadCa false
    let sH2Safe := runPinnedH2Cycle .safe PoolCoordSt.init k .throwBadCa
    let sH2Bad  := runPinnedH2Cycle .unguarded PoolCoordSt.init k .throwBadCa
    (sH1Safe.origins k).active = 0 ∧ sH1Safe.leases = [] ∧
    (sH1Bad.origins k).active = 1 ∧ sH1Bad.leases = [.leaseH1 k] ∧
    (sH2Safe.origins k).h2Connecting = 0 ∧ sH2Safe.leases = [] ∧
    (sH2Bad.origins k).h2Connecting = 1 ∧ sH2Bad.leases = [.leaseH2Conn k] := by
  decide +kernel

/-- Witness 15: Sequential H2 failure storm (`throwBadCa`, `throwBadClientCert`, `throwWrongPin`,
    `alpnMismatch`, `splitNil (some "TKT-SPLIT")`, `connectNil`) under `tls-connect-safe` leaves
    zero leaked leases (`h2Connecting = 0`, `h2Slots = 0`, `leases = []`) while faithfully
    caching the same-origin `"TKT-SPLIT"` ticket obtained before `gt/tls-split` returned `nil`. -/
theorem wit_h2_failure_storm_zero_leak :
    let k : Bytes := "dial:h2://127.0.0.1:8443#STORM".toList
    let fails : List ConnectOutcome :=
      [.throwBadCa, .throwBadClientCert, .throwWrongPin, .alpnMismatch,
       .splitNil (some "TKT-SPLIT"), .connectNil]
    let stFinal := fails.foldl (fun st o => runPinnedH2Cycle .safe st k o) PoolCoordSt.init
    (stFinal.origins k).h2Connecting = 0 ∧
    (stFinal.origins k).h2Slots = 0 ∧
    (stFinal.origins k).ticket = some "TKT-SPLIT" ∧
    stFinal.leases = [] := by decide +kernel

/-- Witness 16: Interleaved coordinator trace exercising H1 checkout + keep-alive release + idle
    reuse, spurious duplicate release (`had-lease = false`), H2 connect + open + mux + done,
    `beginClose`, and post-close checkout denial, ending cleanly drained with zero leaked leases. -/
theorem wit_interleaved_coord_lease_conservation :
    let k : Bytes := "dial:h2://127.0.0.1:8443#INTERLEAVED".toList
    let acts : List CoordAct :=
      [.checkoutH1 k, .releaseH1 k true (some "TKT-1"), .releaseH1 k false none,
       .checkoutH1 k, .checkoutH2Connect k, .h2RegisterOpen k (some "TKT-2"),
       .checkoutH2Mux k, .h2Done k, .h2Done k, .h2Done k,
       .beginClose, .checkoutH1 k, .checkoutH2Connect k, .releaseH1 k true none]
    let stFinal := runCoord PoolCoordSt.init acts
    (stFinal.origins k).active = 0 ∧
    (stFinal.origins k).idle = 0 ∧
    (stFinal.origins k).h2Connecting = 0 ∧
    (stFinal.origins k).h2Slots = 0 ∧
    (stFinal.origins k).ticket = some "TKT-2" ∧
    stFinal.closing = true ∧
    stFinal.leases = [] := by decide +kernel

end TreeShakePoolWitnesses

