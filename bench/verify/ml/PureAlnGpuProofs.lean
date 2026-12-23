/- Formal soundness proofs for Pure-Alien GPU Phase 2 Wave P2-W1:
   GIR v2 ISA matrix, sm_80 async-copy sequence drain & O(I+V) liveness,
   PAG-1a/PAG-2 occupancy & setmaxnreg bounds, 32-bank SMEM conflict &
   XOR swizzle bijection, authoritative route gate & suffix-aware ptxas
   matrix (with sm_120 PTX ISA 8.7 floor, cache authenticity, and complete
   P2P graph), and T6 same-command non-aliasing, 4-phase pins, concrete
   structured vector-clock matrix coordinate recycling, and provenance-gated
   physical alias equality.

   Pure Lean 4 Init only (zero imports, zero sorry, zero axiom, zero admit,
   zero native_decide, zero macro, pure ASCII).
-/

namespace AlienML.PureAlnGpu

/-! ## Bucket T1: GIR v2 ISA Matrix & Minimum .version Soundness (SOL-R9-06) -/

/-- Exact GIR v2 MMA form validity matrix.
    shape: 0=m16n8k16, 1=m16n8k8, 2=m16n8k32.
    types: 0=f16, 1=bf16, 2=tf32, 3=s8, 4=u8, 5=e4m3, 6=e5m2, 7=f32, 8=s32.
    target: 0=sm_80, 1=sm_86, 2=sm_89, 3=sm_90, 4=sm_90a, 5=sm_100,
            6=sm_100a, 7=sm_103, 8=sm_103a, 9=sm_120, 10=sm_100f.
    Note: PTX ISA 8.4 defines dense m16n8k32 FP8 MMA on sm_89+ only;
    sparse FP8 mma.sp.sync.aligned.m16n8k32 is not defined and is rejected. -/
def mmaFormValid (shape aTy bTy cTy dTy : Nat) (sparse : Bool) (target : Nat) : Bool :=
  if decide (target <= 10) then
    let isFp16Out := (cTy == 7 && dTy == 7) || (cTy == 0 && dTy == 0)
    let isInt8 := (aTy == 3 || aTy == 4) && (bTy == 3 || bTy == 4) && cTy == 8 && dTy == 8
    let isFp8 := (aTy == 5 || aTy == 6) && (bTy == 5 || bTy == 6) && cTy == 7 && dTy == 7
    if !sparse then
      if shape == 0 then
        (aTy == 0 && bTy == 0 && isFp16Out) ||
        (aTy == 1 && bTy == 1 && cTy == 7 && dTy == 7)
      else if shape == 1 then
        aTy == 2 && bTy == 2 && cTy == 7 && dTy == 7
      else if shape == 2 then
        isInt8 || (isFp8 && decide (2 <= target))
      else
        false
    else
      if shape == 2 then
        (aTy == 0 && bTy == 0 && isFp16Out) ||
        (aTy == 1 && bTy == 1 && cTy == 7 && dTy == 7) ||
        isInt8
      else
        false
  else
    false

/-- Exact sm_80+ cp.async validity: cacheOp 0=ca allows 4/8/16B; 1=cg allows 16B only. -/
def cpAsyncV2Valid (cacheOp byteWidth : Nat) : Bool :=
  if cacheOp == 0 then
    byteWidth == 4 || byteWidth == 8 || byteWidth == 16
  else if cacheOp == 1 then
    byteWidth == 16
  else
    false

/-- Exact redux.sync form validity:
    op: 0=add, 1=min, 2=max, 3=and, 4=or, 5=xor.
    ty: 0=s32, 1=u32, 2=b32. -/
def reduxFormValid (op ty : Nat) : Bool :=
  (decide (op <= 2) && (ty == 0 || ty == 1)) ||
  (decide (3 <= op) && decide (op <= 5) && ty == 2)

/-- Minimum PTX ISA version (x10) required for sm_89 modules (SOL-R9-06):
    78 baseline, 81 for FP8 conversion-only, 84 for FP8 MMA. -/
def sm89MinPtxIsa (hasFp8Cvt hasFp8Mma : Bool) : Nat :=
  if hasFp8Mma then 84 else if hasFp8Cvt then 81 else 78

/-- Admission check for an sm_89 module given device/driver max PTX ISA (x10). -/
def sm89Fp8VersionAdmits (hasFp8Cvt hasFp8Mma : Bool) (maxPtxIsa : Nat) : Bool :=
  decide (sm89MinPtxIsa hasFp8Cvt hasFp8Mma <= maxPtxIsa)

/-- Allowed .extern .shared alignment values in GIR v2. -/
def externSmemAlignValid (align : Nat) : Bool :=
  align == 16 || align == 128 || align == 1024

theorem cpAsyncV2_cg_requires_16B (bw : Nat)
    (h : cpAsyncV2Valid 1 bw = true) : bw = 16 := by simpa [cpAsyncV2Valid] using h

theorem cpAsyncV2_cg_rejects_4B_8B (bw : Nat)
    (h : bw = 4 \/ bw = 8) : cpAsyncV2Valid 1 bw = false := by rcases h with rfl | rfl <;> rfl

theorem cpAsyncV2_valid_width_bounds (op bw : Nat)
    (h : cpAsyncV2Valid op bw = true) :
    bw % 4 = 0 /\ 4 <= bw /\ bw <= 16 := by rcases op with _ | _ | op <;> simp [cpAsyncV2Valid] at h <;> omega

theorem mmaFormValid_bf16_requires_fp32_out
    (shape bTy cTy dTy : Nat) (sp : Bool) (tgt : Nat)
    (h : mmaFormValid shape 1 bTy cTy dTy sp tgt = true) :
    cTy = 7 /\ dTy = 7 := by cases sp <;> simp [mmaFormValid] at h <;> omega

theorem mmaFormValid_bf16_rejects_bf16_out
    (shape bTy cTy : Nat) (sp : Bool) (tgt : Nat) :
    mmaFormValid shape 1 bTy cTy 1 sp tgt = false := by
  exact Bool.eq_false_iff.mpr fun h => nomatch (mmaFormValid_bf16_requires_fp32_out _ _ _ _ _ _ h).2

theorem mmaFormValid_fp8_requires_sm89_plus
    (shape aTy bTy cTy dTy : Nat) (sp : Bool) (tgt : Nat)
    (hfp8 : aTy = 5 \/ aTy = 6 \/ bTy = 5 \/ bTy = 6)
    (h : mmaFormValid shape aTy bTy cTy dTy sp tgt = true) :
    2 <= tgt /\ shape = 2 /\ cTy = 7 /\ dTy = 7 /\ sp = false := by
  cases sp <;> simp [mmaFormValid] at h |- <;> (repeat' split at h) <;> omega

theorem mmaFormValid_fp8_rejects_sm80_sm86
    (shape aTy bTy cTy dTy : Nat) (sp : Bool) (tgt : Nat)
    (hfp8 : aTy = 5 \/ aTy = 6) (ht : tgt < 2) :
    mmaFormValid shape aTy bTy cTy dTy sp tgt = false := by
  exact Bool.eq_false_iff.mpr fun h => absurd
    (mmaFormValid_fp8_requires_sm89_plus _ _ _ _ _ _ _ (hfp8.imp_right Or.inl) h).1 (by omega)

theorem mmaFormValid_sparse_fp8_rejected
    (shape aTy bTy cTy dTy tgt : Nat)
    (hfp8 : aTy = 5 \/ aTy = 6 \/ bTy = 5 \/ bTy = 6) :
    mmaFormValid shape aTy bTy cTy dTy true tgt = false := by
  exact Bool.eq_false_iff.mpr fun h => nomatch (mmaFormValid_fp8_requires_sm89_plus _ _ _ _ _ _ _ hfp8 h).2.2.2.2

theorem reduxFormValid_arith_bitwise_partition (op ty : Nat)
    (h : reduxFormValid op ty = true) :
    (op <= 2 /\ (ty = 0 \/ ty = 1)) \/ (3 <= op /\ op <= 5 /\ ty = 2) := by simp [reduxFormValid] at h; omega

theorem reduxFormValid_rejects_cross_partition :
    (forall op, op <= 2 -> reduxFormValid op 2 = false) /\
    (forall op ty, 3 <= op -> ty <= 1 -> reduxFormValid op ty = false) := by
  constructor <;> intros <;> simp [reduxFormValid] <;> omega

theorem sm89MinPtxIsa_exact_tiers :
    sm89MinPtxIsa true false = 81 /\
    (forall c, sm89MinPtxIsa c true = 84) /\
    sm89MinPtxIsa false false = 78 := by exact .intro rfl (.intro (fun _ => rfl) rfl)

theorem sm89Fp8VersionAdmits_mono (hasCvt hasMma : Bool) (v1 v2 : Nat)
    (hle : v1 <= v2)
    (h : sm89Fp8VersionAdmits hasCvt hasMma v1 = true) :
    sm89Fp8VersionAdmits hasCvt hasMma v2 = true := by simp [sm89Fp8VersionAdmits] at *; omega

theorem sm89Fp8VersionAdmits_cvt_vs_mma_boundary :
    sm89Fp8VersionAdmits true false 81 = true /\
    (forall c, sm89Fp8VersionAdmits c true 81 = false) /\
    (forall c, sm89Fp8VersionAdmits c true 84 = true) := by exact .intro rfl (.intro (fun _ => rfl) (fun _ => rfl))

theorem externSmemAlignValid_div16 (align : Nat)
    (h : externSmemAlignValid align = true) :
    align % 16 = 0 /\ 16 <= align := by simp [externSmemAlignValid] at h; omega

/-! ## Bucket T2_sm80: sm_80 Async Copy Sequence Drain, Uniform Barrier, & O(I+V) Liveness -/

/-- Sequence-ID drain predicate for cp.async groups. -/
def cpAsyncSeqDrained (seq committed waitN uncommitted : Nat) : Bool :=
  (uncommitted == 0) && decide (seq + waitN <= committed)

/-- Uniform barrier legality predicate (divergence depth must be 0). -/
def barUniformOk (divDepth : Nat) : Bool :=
  divDepth == 0

/-- Virtual-register recycling eligibility: pinned registers (WGMMA acc/RS,
    reg-array groups) and still-live registers are never recycled. -/
def canRecycleReg (isPinned : Bool) (liveEnd curPos : Nat) : Bool :=
  (!isPinned) && decide (liveEnd < curPos)

/-- Safe 0-indexed lookup in a DSU parent table with explicit default value. -/
def dsuGetOr : List Nat -> Nat -> Nat -> Nat
  | [], _, d => d
  | v :: _, 0, _ => v
  | _ :: xs, x + 1, d => dsuGetOr xs x d

/-- Parent of node x in DSU table p (out-of-bounds nodes are self-rooted). -/
def dsuParentAt (p : List Nat) (x : Nat) : Nat :=
  dsuGetOr p x x

/-- Functional update of parent[x] := v in a DSU parent table (preserves length). -/
def dsuSetParent : List Nat -> Nat -> Nat -> List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | y :: xs, x + 1, v => y :: dsuSetParent xs x v

/-- True iff node x is a root in DSU parent table p (parent[x] == x). -/
def dsuIsRoot (p : List Nat) (x : Nat) : Bool :=
  dsuParentAt p x == x

/-- True iff node x's parent is already a root in DSU parent table p. -/
def dsuParentIsRoot (p : List Nat) (x : Nat) : Bool :=
  dsuIsRoot p (dsuParentAt p x)

/-- Count of indices i < m whose parent is not yet a root (bounded compression potential). -/
def dsuFindPotentialFrom (p : List Nat) : Nat -> Nat
  | 0 => 0
  | i + 1 => (if dsuParentIsRoot p i then 0 else 1) + dsuFindPotentialFrom p i

/-- Bounded path-compression potential: number of nodes x < p.length whose parent
    is not yet a root (always <= p.length). -/
def dsuFindPotential (p : List Nat) : Nat :=
  dsuFindPotentialFrom p p.length

/-- Count of indices i < m that are currently roots (bounded union potential). -/
def dsuRootCountFrom (p : List Nat) : Nat -> Nat
  | 0 => 0
  | i + 1 => (if dsuIsRoot p i then 1 else 0) + dsuRootCountFrom p i

/-- Number of root nodes x < p.length in DSU parent table p (always <= p.length). -/
def dsuRootCount (p : List Nat) : Nat :=
  dsuRootCountFrom p p.length

/-- One concrete path-compression rewrite: re-points non-root node x directly to root r. -/
def dsuCompressNode (p : List Nat) (x r : Nat) : List Nat :=
  dsuSetParent p x r

/-- Separated-phase model: executes an arbitrary sequence of root-targeting
    path-compression steps (x, r) on a fixed root set, returning
    (finalParent, compressStepsExecuted). Only strictly compressing steps
    (x < p.length, parent[x] is not yet a root, and r is a root) mutate p
    via parent[x] := r and count.
    Note: this models separated-phase root-targeting compression (not
    arbitrary interleaved path-halving; see dsuInterleavedStep below for the
    interleaved union + 2-pass root-targeting compression trace model). -/
def dsuRunCompress : List Nat -> List (Prod Nat Nat) -> Prod (List Nat) Nat
  | p, [] => (p, 0)
  | p, (x, r) :: rest =>
    if decide (x < p.length) && !(dsuParentIsRoot p x) && dsuIsRoot p r then
      let res := dsuRunCompress (dsuCompressNode p x r) rest
      (res.1, res.2 + 1)
    else
      dsuRunCompress p rest

/-- Separated-phase model: executes an arbitrary sequence of laminar loop-exit
    root unions (r, target), returning (finalParent, unionStepsExecuted). Only
    valid root-to-distinct-target unions (r < p.length, r is currently a root,
    target != r) mutate p and count. -/
def dsuRunUnions : List Nat -> List (Prod Nat Nat) -> Prod (List Nat) Nat
  | p, [] => (p, 0)
  | p, (r, target) :: rest =>
    if decide (r < p.length) && dsuIsRoot p r && (r != target) then
      let res := dsuRunUnions (dsuSetParent p r target) rest
      (res.1, res.2 + 1)
    else
      dsuRunUnions p rest

/-- Separated-phase root-targeting compression step count of the descending-PC
    laminar-loop DSU sparse liveness sweep over nI instructions, nV virtual
    registers, k root queries, concrete union trace uops on pMerge, and concrete
    root-targeting path-compression trace cops on pQuery:
      (nI + nV) [AST walk]
    + (2 * nI + nV) [birth/death bucketing & delta sweep]
    + (dsuRunUnions pMerge uops).2 [separated-phase laminar loop-exit DSU unions]
    + k [1 base root-check per query]
    + (dsuRunCompress pQuery cops).2 [separated-phase root-targeting rewrites].
    Scope note: this separated-phase conservation model isolates union work and
    root-targeting compression work (parent[x] := root); it is NOT an
    unconditional O(1)-per-find claim on arbitrary interleaved path-halving
    (where e.g. 0 -> 1 -> 2 -> 3 halving 0 -> 2 costs a visit without lowering
    dsuFindPotential). See dsuInterleavedStep / dsuInterleavedWork below for the
    exact interleaved union + 2-pass root-targeting compression trace model. -/
def livenessSteps (nI nV k : Nat) (pMerge pQuery : List Nat)
    (uops cops : List (Prod Nat Nat)) : Nat :=
  (nI + nV) + (2 * nI + nV) + (dsuRunUnions pMerge uops).2 + k +
  (dsuRunCompress pQuery cops).2

/-- Operations in an interleaved descending-PC laminar-loop DSU trace matching
    lib/ml/ptx_opt.aln's interleaved loop-merge and query sweep:
    - unionRoot u r: link root u to target r;
    - findVisit x root: 2-pass root-targeting find from x (walk up to maxDepth
      edges to the root, then compress visited non-root nodes directly to root). -/
inductive DsuInterleavedOp where
  | unionRoot (u r : Nat)
  | findVisit (x root : Nat)

/-- Tree-depth reachability predicate: holds iff starting at node x in DSU
    parent table p reaches root r (dsuIsRoot p r = true) in at most d edges. -/
def dsuReachesRootIn (p : List Nat) : Nat -> Nat -> Nat -> Prop
  | x, r, 0 => x = r /\ dsuIsRoot p r = true
  | x, r, d + 1 =>
    (x = r /\ dsuIsRoot p r = true) \/
    (dsuIsRoot p x = false /\ dsuReachesRootIn p (dsuParentAt p x) r d)

/-- Pass 1 of a 2-pass root-targeting DSU find on parent table p: walks up to
    fuel parent edges from x, stopping at the first root and returning
    (reachedNode, visits) with 1 <= visits <= fuel + 1. -/
def dsuFindRootFuel (p : List Nat) : Nat -> Nat -> Prod Nat Nat
  | x, 0 => (x, 1)
  | x, fuel + 1 =>
    if dsuIsRoot p x then
      (x, 1)
    else
      let res := dsuFindRootFuel p (dsuParentAt p x) fuel
      (res.1, res.2 + 1)

/-- Pass 2 of a 2-pass root-targeting DSU find on parent table p, matching
    lib/ml/ptx_opt.aln's dsu-compress-path: walks up to fuel parent edges from x,
    stopping immediately when x == r, x is a root, or parent[x] == r. Each
    visited non-root node with parent[x] != r performs 1 rewrite (parent[x] := r)
    and advances to the old parent[x]. Returns (compressedTable, rewrites) with
    rewrites <= fuel. -/
def dsuCompressPathWorkFuel : List Nat -> Nat -> Nat -> Nat -> Prod (List Nat) Nat
  | p, _, _, 0 => (p, 0)
  | p, x, r, fuel + 1 =>
    if (x == r) || dsuIsRoot p x then
      (p, 0)
    else
      let par := dsuParentAt p x
      if par == r then
        (p, 0)
      else
        let p1 := dsuSetParent p x r
        let rem := dsuCompressPathWorkFuel p1 par r fuel
        (rem.1, rem.2 + 1)

/-- Table projection of dsuCompressPathWorkFuel. -/
def dsuCompressPathFuel (p : List Nat) (x r fuel : Nat) : List Nat :=
  (dsuCompressPathWorkFuel p x r fuel).1

/-- Executes one interleaved unionRoot or 2-pass findVisit operation with depth
    bound maxDepth, returning (nextParentTable, stepWork). For findVisit, stepWork
    charges BOTH Pass-1 root-walk visits (<= maxDepth + 1) AND Pass-2 compression
    rewrites (<= maxDepth - 1), matching lib/ml/ptx_opt.aln's dsu-find work counter. -/
def dsuInterleavedStep (maxDepth : Nat) (p : List Nat) :
    DsuInterleavedOp -> Prod (List Nat) Nat
  | DsuInterleavedOp.unionRoot u r =>
    if decide (u < p.length) && dsuIsRoot p u && (u != r) then
      (dsuSetParent p u r, 1)
    else
      (p, 0)
  | DsuInterleavedOp.findVisit x root =>
    let res := dsuFindRootFuel p x maxDepth
    let tgt := if dsuIsRoot p root && (res.1 == root) then root else res.1
    if dsuIsRoot p tgt then
      let comp := dsuCompressPathWorkFuel p x tgt (maxDepth - 1)
      (comp.1, res.2 + comp.2)
    else
      (p, res.2)

/-- Runs an arbitrary interleaved sequence of unionRoot and findVisit operations
    on parent table p with depth bound maxDepth, returning (finalParent, work). -/
def dsuInterleavedRun (maxDepth : Nat) :
    List Nat -> List DsuInterleavedOp -> Prod (List Nat) Nat
  | p, [] => (p, 0)
  | p, op :: rest =>
    let st := dsuInterleavedStep maxDepth p op
    let rem := dsuInterleavedRun maxDepth st.1 rest
    (rem.1, st.2 + rem.2)

/-- Counts unionRoot operations in an interleaved trace. -/
def dsuCountUnions : List DsuInterleavedOp -> Nat
  | [] => 0
  | DsuInterleavedOp.unionRoot _ _ :: rest => dsuCountUnions rest + 1
  | DsuInterleavedOp.findVisit _ _ :: rest => dsuCountUnions rest

/-- Counts findVisit operations in an interleaved trace. -/
def dsuCountFinds : List DsuInterleavedOp -> Nat
  | [] => 0
  | DsuInterleavedOp.unionRoot _ _ :: rest => dsuCountFinds rest
  | DsuInterleavedOp.findVisit _ _ :: rest => dsuCountFinds rest + 1

/-- Total work of the interleaved descending-PC laminar-loop DSU liveness sweep
    over nI instructions, nV virtual registers, depth cap maxDepth, initial table p,
    and arbitrary interleaved operation trace ops:
      (2 * nI + nV) [descending-PC sweep + birth/death bucketing]
    + (dsuInterleavedRun maxDepth p ops).2 [interleaved unionRoot & findVisit work]. -/
def dsuInterleavedWork (nI nV maxDepth : Nat) (p : List Nat)
    (ops : List DsuInterleavedOp) : Nat :=
  (2 * nI + nV) + (dsuInterleavedRun maxDepth p ops).2

theorem cpAsyncSeqDrained_wait0_drains_all (seq committed : Nat)
    (h : seq <= committed) :
    cpAsyncSeqDrained seq committed 0 0 = true := by simpa [cpAsyncSeqDrained] using h

theorem cpAsyncSeqDrained_nonzero_uncommitted_false
    (seq committed waitN uncomm : Nat) (h : 0 < uncomm) :
    cpAsyncSeqDrained seq committed waitN uncomm = false := by simp [cpAsyncSeqDrained]; omega

theorem cpAsyncSeqDrained_mono_committed
    (seq c1 c2 waitN uncomm : Nat) (hle : c1 <= c2)
    (h : cpAsyncSeqDrained seq c1 waitN uncomm = true) :
    cpAsyncSeqDrained seq c2 waitN uncomm = true := by simp [cpAsyncSeqDrained] at *; omega

theorem cpAsyncSeqDrained_antimono_waitN
    (seq committed w1 w2 uncomm : Nat) (hle : w1 <= w2)
    (h : cpAsyncSeqDrained seq committed w2 uncomm = true) :
    cpAsyncSeqDrained seq committed w1 uncomm = true := by simp [cpAsyncSeqDrained] at *; omega

theorem cpAsyncSeqDrained_commit_then_wait0
    (seq committed uncomm : Nat) (h : seq <= committed + uncomm) :
    cpAsyncSeqDrained seq (committed + uncomm) 0 0 = true := by simpa [cpAsyncSeqDrained] using h

theorem barUniformOk_rejects_divergent (d : Nat) (h : 0 < d) :
    barUniformOk d = false := by simp [barUniformOk]; omega

theorem canRecycleReg_preserves_pinned_and_live :
    (forall liveEnd curPos, canRecycleReg true liveEnd curPos = false) /\
    (forall isPinned liveEnd curPos, curPos <= liveEnd ->
      canRecycleReg isPinned liveEnd curPos = false) := by
  refine .intro (fun _ _ => rfl) (fun isPinned liveEnd curPos hle => ?_)
  unfold canRecycleReg; rw [decide_eq_false (Nat.not_lt.mpr hle)]; cases isPinned <;> rfl

theorem dsuCompressNode_decreases_potential (p : List Nat) (x r : Nat)
    (hx : x < p.length)
    (hnotRootPar : dsuParentIsRoot p x = false)
    (hrRoot : dsuIsRoot p r = true) :
    dsuFindPotential (dsuCompressNode p x r) + 1 = dsuFindPotential p := by
  have hlen : forall (l : List Nat) (idx val : Nat), (dsuSetParent l idx val).length = l.length := by
    intro l; induction l <;> intro idx val <;> cases idx <;> simp_all [dsuSetParent]
  have hgetEq : forall (l : List Nat) (idx val d : Nat),
      idx < l.length -> dsuGetOr (dsuSetParent l idx val) idx d = val := by
    intro l; induction l <;> intro idx val d h <;> cases idx <;> simp_all [dsuSetParent, dsuGetOr]
  have hgetNe : forall (l : List Nat) (idx j val d : Nat),
      Not (j = idx) -> dsuGetOr (dsuSetParent l idx val) j d = dsuGetOr l j d := by
    intro l; induction l <;> intro idx j val d hne <;> cases idx <;> cases j <;> simp_all [dsuSetParent, dsuGetOr]
  have hxNotRoot : dsuIsRoot p x = false := by
    cases hxr : dsuIsRoot p x; rfl
    unfold dsuParentIsRoot at hnotRootPar; rw [eq_of_beq hxr, hxr] at hnotRootPar; exact hnotRootPar
  have hrx : Not (r = x) := fun e =>
    Bool.noConfusion (hrRoot.symm.trans ((congrArg (dsuIsRoot p) e).trans hxNotRoot))
  have hisRootPres : forall j, dsuIsRoot (dsuSetParent p x r) j = dsuIsRoot p j := by
    intro j; unfold dsuIsRoot dsuParentAt; by_cases hj : j = x
    . subst hj; rw [hgetEq p j r j hx]; exact (beq_false_of_ne hrx).trans hxNotRoot.symm
    . rw [hgetNe p x j r j hj]
  have hparPres : forall j, Not (j = x) ->
      dsuParentIsRoot (dsuSetParent p x r) j = dsuParentIsRoot p j := by
    intro j hne; unfold dsuParentIsRoot dsuParentAt; rw [hgetNe p x j r j hne, hisRootPres]
  have hparX : dsuParentIsRoot (dsuSetParent p x r) x = true := by
    unfold dsuParentIsRoot dsuParentAt; rw [hgetEq p x r x hx, hisRootPres, hrRoot]
  have hfrom : forall m,
      (m <= x -> dsuFindPotentialFrom (dsuSetParent p x r) m = dsuFindPotentialFrom p m) /\
      (x < m -> dsuFindPotentialFrom (dsuSetParent p x r) m + 1 = dsuFindPotentialFrom p m) := by
    intro m; induction m with
    | zero => exact .intro (fun _ => rfl) (fun h => absurd h (Nat.not_lt_zero _))
    | succ k ih =>
      unfold dsuFindPotentialFrom; refine .intro (fun hle => ?_) (fun hlt => ?_)
      . rw [hparPres k (by omega), ih.1 (by omega)]
      . by_cases hkx : k = x
        . subst hkx; rw [hparX, hnotRootPar, ih.1 (Nat.le_refl k)]; simp; omega
        . rw [hparPres k hkx]; have := ih.2 (by omega); omega
  unfold dsuFindPotential dsuCompressNode; rw [hlen p x r]; exact (hfrom p.length).2 hx

theorem dsuRunCompress_work_le_len (p : List Nat) (ops : List (Prod Nat Nat)) :
    (dsuRunCompress p ops).2 <= p.length := by
  have hpotLe : forall (q : List Nat) (m : Nat), dsuFindPotentialFrom q m <= m := by
    intro q m; induction m <;> unfold dsuFindPotentialFrom <;> (try split) <;> omega
  have hcons : forall (os : List (Prod Nat Nat)) (q : List Nat),
      (dsuRunCompress q os).2 + dsuFindPotential (dsuRunCompress q os).1 = dsuFindPotential q := by
    intro os; induction os with
    | nil => intro q; exact Nat.zero_add _
    | cons op rest ih =>
      intro q; cases op; rename_i x r; unfold dsuRunCompress; split
      . rename_i hc; simp at hc; have := ih (dsuCompressNode q x r)
        have := dsuCompressNode_decreases_potential q x r hc.1.1 hc.1.2 hc.2; dsimp only; omega
      . exact ih q
  have := hcons ops p; have : dsuFindPotential p <= p.length := hpotLe p p.length; omega

theorem dsuRunUnions_work_le_len (p : List Nat) (uops : List (Prod Nat Nat)) :
    (dsuRunUnions p uops).2 <= p.length := by
  have hlen : forall (l : List Nat) (idx val : Nat), (dsuSetParent l idx val).length = l.length := by
    intro l; induction l <;> intro idx val <;> cases idx <;> simp_all [dsuSetParent]
  have hgetEq : forall (l : List Nat) (idx val d : Nat),
      idx < l.length -> dsuGetOr (dsuSetParent l idx val) idx d = val := by
    intro l; induction l <;> intro idx val d h <;> cases idx <;> simp_all [dsuSetParent, dsuGetOr]
  have hgetNe : forall (l : List Nat) (idx j val d : Nat),
      Not (j = idx) -> dsuGetOr (dsuSetParent l idx val) j d = dsuGetOr l j d := by
    intro l; induction l <;> intro idx j val d hne <;> cases idx <;> cases j <;> simp_all [dsuSetParent, dsuGetOr]
  have hrcLe : forall (q : List Nat) (m : Nat), dsuRootCountFrom q m <= m := by
    intro q m; induction m <;> unfold dsuRootCountFrom <;> (try split) <;> omega
  have hstep : forall (q : List Nat) (r t : Nat),
      r < q.length -> dsuIsRoot q r = true -> Not (r = t) ->
      dsuRootCount (dsuSetParent q r t) + 1 = dsuRootCount q := by
    intro q r t hr hrRoot hne
    have hsame : forall k, Not (k = r) -> dsuIsRoot (dsuSetParent q r t) k = dsuIsRoot q k := by
      intro k hk; unfold dsuIsRoot dsuParentAt; rw [hgetNe q r k t k hk]
    have hrNew : dsuIsRoot (dsuSetParent q r t) r = false := by
      unfold dsuIsRoot dsuParentAt; rw [hgetEq q r t r hr]; exact beq_false_of_ne (Ne.symm hne)
    have hfrom : forall m,
        (m <= r -> dsuRootCountFrom (dsuSetParent q r t) m = dsuRootCountFrom q m) /\
        (r < m -> dsuRootCountFrom (dsuSetParent q r t) m + 1 = dsuRootCountFrom q m) := by
      intro m; induction m with
      | zero => exact .intro (fun _ => rfl) (fun h => absurd h (Nat.not_lt_zero _))
      | succ k ih =>
        unfold dsuRootCountFrom; refine .intro (fun hle => ?_) (fun hlt => ?_)
        . rw [hsame k (by omega), ih.1 (by omega)]
        . by_cases hkr : k = r
          . subst hkr; rw [hrNew, hrRoot, ih.1 (Nat.le_refl k)]; simp; omega
          . rw [hsame k hkr]; have := ih.2 (by omega); omega
    unfold dsuRootCount; rw [hlen q r t]; exact (hfrom q.length).2 hr
  have hcons : forall (us : List (Prod Nat Nat)) (q : List Nat),
      (dsuRunUnions q us).2 + dsuRootCount (dsuRunUnions q us).1 = dsuRootCount q := by
    intro us; induction us with
    | nil => intro q; exact Nat.zero_add _
    | cons op rest ih =>
      intro q; cases op; rename_i r t; unfold dsuRunUnions; split
      . rename_i hc; simp at hc; have := ih (dsuSetParent q r t); have := hstep q r t hc.1.1 hc.1.2 hc.2
        dsimp only; omega
      . exact ih q
  have := hcons uops p; have : dsuRootCount p <= p.length := hrcLe p p.length; omega

/-- Unconditional linear conservation bound for the separated-phase root-targeting
    compression model (where union work is bounded by dsuRunUnions_work_le_len and
    root-targeting compression work is bounded by dsuRunCompress_work_le_len).
    This does NOT claim unconditional O(1)-per-find worst-case work for arbitrary
    interleaved path-halving; see dsuInterleavedWork_bounded below for the exact
    interleaved union + 2-pass root-targeting compression trace bound. -/
theorem livenessSteps_linear_bound
    (nI nV k : Nat) (pMerge pQuery : List Nat)
    (uops cops : List (Prod Nat Nat))
    (hpM : pMerge.length = nI)
    (hpQ : pQuery.length = nI)
    (hk : k <= nI + nV) :
    livenessSteps nI nV k pMerge pQuery uops cops <= 6 * nI + 3 * nV /\
    livenessSteps nI nV k pMerge pQuery uops cops <= 8 * (nI + nV) := by
  have := dsuRunUnions_work_le_len pMerge uops; have := dsuRunCompress_work_le_len pQuery cops
  unfold livenessSteps; omega

/-- Pass 1 of 2-pass root-targeting find reaches the exact root r in at most
    d + 1 <= maxDepth + 1 visits whenever x has tree-depth d <= maxDepth. -/
theorem dsuFindRootFuel_exact_when_depth_le (p : List Nat) (x r d maxDepth : Nat)
    (hreach : dsuReachesRootIn p x r d) (hle : d <= maxDepth) :
    (dsuFindRootFuel p x maxDepth).1 = r /\
    (dsuFindRootFuel p x maxDepth).2 <= d + 1 /\
    (dsuFindRootFuel p x maxDepth).2 <= maxDepth + 1 := by
  induction d generalizing x maxDepth with
  | zero => unfold dsuReachesRootIn at hreach; cases hreach.1; cases maxDepth <;> simp [dsuFindRootFuel, hreach.2]
  | succ d' ih =>
    cases maxDepth with
    | zero => omega
    | succ m =>
      cases hreach with
      | inl hb => cases hb.1; simp [dsuFindRootFuel, hb.2]
      | inr hs =>
        have hrec := ih (dsuParentAt p x) m hs.2 (by omega)
        simp [dsuFindRootFuel, hs.1]; exact .intro hrec.1 (.intro (by omega) (by omega))

/-- Single-node root-targeting compression on a non-root child x < p.length to
    root r strictly reduces x's distance to root r to 1, so any subsequent
    dsuFindRootFuel with fuel >= 1 reaches r in exactly 2 visits. -/
theorem dsuCompressNode_reduces_dist_to_one (p : List Nat) (x r : Nat)
    (hx : x < p.length)
    (hxNotRoot : dsuIsRoot p x = false)
    (hrRoot : dsuIsRoot p r = true) :
    dsuParentAt (dsuCompressNode p x r) x = r /\
    dsuIsRoot (dsuCompressNode p x r) r = true /\
    dsuReachesRootIn (dsuCompressNode p x r) x r 1 /\
    (forall D, dsuFindRootFuel (dsuCompressNode p x r) x (D + 1) = (r, 2)) := by
  have hgetEq : forall (l : List Nat) (idx val d : Nat),
      idx < l.length -> dsuGetOr (dsuSetParent l idx val) idx d = val := by
    intro l; induction l <;> intro idx val d h <;> cases idx <;> simp_all [dsuSetParent, dsuGetOr]
  have hgetNe : forall (l : List Nat) (idx j val d : Nat),
      Not (j = idx) -> dsuGetOr (dsuSetParent l idx val) j d = dsuGetOr l j d := by
    intro l; induction l <;> intro idx j val d hne <;> cases idx <;> cases j <;> simp_all [dsuSetParent, dsuGetOr]
  have hrx : Not (r = x) := fun e =>
    Bool.noConfusion (hrRoot.symm.trans ((congrArg (dsuIsRoot p) e).trans hxNotRoot))
  have hparX : dsuParentAt (dsuCompressNode p x r) x = r := hgetEq p x r x hx
  have hrRoot' : dsuIsRoot (dsuCompressNode p x r) r = true :=
    (congrArg (fun v => v == r) (hgetNe p x r r r hrx)).trans hrRoot
  have hxNotRoot' : dsuIsRoot (dsuCompressNode p x r) x = false := by
    unfold dsuIsRoot; rw [hparX]; exact beq_false_of_ne hrx
  refine .intro hparX (.intro hrRoot' (.intro ?_ fun D => ?_))
  . exact Or.inr (And.intro hxNotRoot' (by rw [hparX]; exact And.intro rfl hrRoot'))
  . cases D <;> simp [dsuFindRootFuel, hxNotRoot', hparX, hrRoot']

/-- Full Pass 2 root-targeting compression (dsuCompressPathFuel) on any strictly
    increasing descending-PC DSU table reduces the starting non-root node x's
    distance to root r to 1. Also witnesses the exact chain 0 -> 1 -> 2 -> 3
    contrast: single path-halving 0 -> 2 preserves dsuFindPotential = 2, whereas
    2-pass root-targeting compression drops dsuFindPotential from 2 to 0. -/
theorem dsuCompressPathFuel_reduces_start_dist_to_one
    (p : List Nat) (x r fuel : Nat)
    (hx : x < p.length)
    (hxNotRoot : dsuIsRoot p x = false)
    (hrRoot : dsuIsRoot p r = true)
    (hmono : forall y, dsuIsRoot p y = false -> y < dsuParentAt p y) :
    dsuParentAt (dsuCompressPathFuel p x r (fuel + 1)) x = r /\
    dsuIsRoot (dsuCompressPathFuel p x r (fuel + 1)) r = true /\
    dsuReachesRootIn (dsuCompressPathFuel p x r (fuel + 1)) x r 1 /\
    dsuFindPotential [1, 2, 3, 3] = 2 /\
    dsuFindPotential (dsuSetParent [1, 2, 3, 3] 0 2) = 2 /\
    dsuFindPotential (dsuCompressPathFuel [1, 2, 3, 3] 0 3 3) = 0 := by
  have hgetNe : forall (l : List Nat) (idx j val d : Nat),
      Not (j = idx) -> dsuGetOr (dsuSetParent l idx val) j d = dsuGetOr l j d := by
    intro l; induction l <;> intro idx j val d hne <;> cases idx <;> cases j <;> simp_all [dsuSetParent, dsuGetOr]
  have hrx : Not (r = x) := fun e =>
    Bool.noConfusion (hrRoot.symm.trans ((congrArg (dsuIsRoot p) e).trans hxNotRoot))
  have hd := dsuCompressNode_reduces_dist_to_one p x r hx hxNotRoot hrRoot
  have hmStep : forall (q : List Nat) (c : Nat),
      (forall y, c <= y -> dsuIsRoot q y = false -> y < dsuParentAt q y) -> c < dsuParentAt q c ->
      forall y, dsuParentAt q c <= y -> dsuIsRoot (dsuSetParent q c r) y = false ->
        y < dsuParentAt (dsuSetParent q c r) y := by
    intro q c hm hc y hy hny
    have hpy : dsuParentAt (dsuSetParent q c r) y = dsuParentAt q y := hgetNe q c y r y (by omega)
    unfold dsuIsRoot at hny; rw [hpy] at hny |-; exact hm y (by omega) hny
  have htail : forall (f cur : Nat) (q : List Nat),
      x < cur -> dsuParentAt q x = r -> dsuIsRoot q r = true ->
      (forall y, cur <= y -> dsuIsRoot q y = false -> y < dsuParentAt q y) ->
      dsuParentAt (dsuCompressPathWorkFuel q cur r f).1 x = r /\
      dsuIsRoot (dsuCompressPathWorkFuel q cur r f).1 r = true := by
    intro f; induction f with
    | zero => intro _ _ _ hpx hrr _; exact .intro hpx hrr
    | succ f' ih =>
      intro cur q hxc hpx hrr hm
      unfold dsuCompressPathWorkFuel; split; exact .intro hpx hrr
      rename_i hstop; dsimp only; split; exact .intro hpx hrr
      have hcr : dsuIsRoot q cur = false := Bool.eq_false_iff.mpr fun h => hstop (by rw [h, Bool.or_true])
      have hrc : Not (r = cur) := fun e =>
        Bool.noConfusion (hrr.symm.trans ((congrArg (dsuIsRoot q) e).trans hcr))
      have hc := hm cur (Nat.le_refl cur) hcr
      exact ih _ _ (by omega) ((hgetNe q cur x r x (by omega)).trans hpx)
        ((congrArg (fun v => v == r) (hgetNe q cur r r r hrc)).trans hrr) (hmStep q cur hm hc)
  have hxLt : x < dsuParentAt p x := hmono x hxNotRoot
  have hfin : dsuParentAt (dsuCompressPathFuel p x r (fuel + 1)) x = r /\
      dsuIsRoot (dsuCompressPathFuel p x r (fuel + 1)) r = true := by
    unfold dsuCompressPathFuel dsuCompressPathWorkFuel
    simp only [beq_false_of_ne (Ne.symm hrx), hxNotRoot, Bool.or_false, Bool.false_eq_true, ite_false]
    split
    . rename_i h; exact .intro (eq_of_beq h) hrRoot
    . exact htail fuel _ _ hxLt hd.1 hd.2.1 (hmStep p x (fun y _ => hmono y) hxLt)
  have hxNotRoot' : dsuIsRoot (dsuCompressPathFuel p x r (fuel + 1)) x = false := by
    unfold dsuIsRoot; rw [hfin.1]; exact beq_false_of_ne hrx
  exact .intro hfin.1 (.intro hfin.2 (.intro (Or.inr (And.intro hxNotRoot'
    (by rw [hfin.1]; exact And.intro rfl hfin.2))) (.intro rfl (.intro rfl rfl))))

/-- Exact concrete witness on chain [1, 2, 2] (depth D = 2) starting at 0:
    Pass 1 visits 0 -> 1 -> 2 (3 visits), Pass 2 rewrites 0 -> 2 and stops at 1
    since parent[1] == 2 (1 rewrite), so dsuInterleavedStep charges exact 4 = 3 + 1
    and a follow-up find on compressed [2, 2, 2] charges exact 2 = 2 + 0. -/
theorem dsuInterleavedStep_chain2_exact_work :
    dsuFindRootFuel [1, 2, 2] 0 2 = (2, 3) /\
    dsuCompressPathWorkFuel [1, 2, 2] 0 2 1 = ([2, 2, 2], 1) /\
    dsuInterleavedStep 2 [1, 2, 2] (DsuInterleavedOp.findVisit 0 2) = ([2, 2, 2], 4) /\
    dsuInterleavedStep 2 [2, 2, 2] (DsuInterleavedOp.findVisit 0 2) = ([2, 2, 2], 2) := by
  exact .intro rfl (.intro rfl (.intro rfl rfl))

/-- Unconditional worst-case work bound on the exact interleaved unionRoot +
    2-pass root-targeting findVisit trace charging BOTH Pass-1 visits (<= D + 1)
    AND Pass-2 compression rewrites (<= D - 1): any interleaved sequence of
    u <= nI unions and q <= nI + nV finds with depth bound D executes total work
    <= 2 * nI + nV + u + q * (D + 1 + (D - 1))
    <= 3 * nI + nV + (nI + nV) * (D + 1 + (D - 1)). -/
theorem dsuInterleavedWork_bounded
    (nI nV D u q : Nat) (p : List Nat) (ops : List DsuInterleavedOp)
    (huCnt : dsuCountUnions ops <= u) (hqCnt : dsuCountFinds ops <= q)
    (hu : u <= nI) (hq : q <= nI + nV) :
    dsuInterleavedWork nI nV D p ops <= 2 * nI + nV + u + q * (D + 1 + (D - 1)) /\
    dsuInterleavedWork nI nV D p ops <= 3 * nI + nV + (nI + nV) * (D + 1 + (D - 1)) := by
  have hfindLe : forall (f x : Nat) (t : List Nat), (dsuFindRootFuel t x f).2 <= f + 1 := by
    intro f; induction f with
    | zero => intro _ _; exact Nat.le_refl 1
    | succ m ih => intro x t; have := ih (dsuParentAt t x) t; unfold dsuFindRootFuel; split <;> dsimp only <;> omega
  have hcompLe : forall (f x r : Nat) (t : List Nat), (dsuCompressPathWorkFuel t x r f).2 <= f := by
    intro f; induction f with
    | zero => intro _ _ _; exact Nat.le_refl 0
    | succ m ih =>
      intro x r t; have := ih (dsuParentAt t x) r (dsuSetParent t x r)
      unfold dsuCompressPathWorkFuel; split; exact Nat.zero_le _; dsimp only; split; exact Nat.zero_le _
      dsimp only; omega
  have hrun : forall (os : List DsuInterleavedOp) (t : List Nat),
      (dsuInterleavedRun D t os).2 <=
        dsuCountUnions os + dsuCountFinds os * (D + 1 + (D - 1)) := by
    intro os; induction os with
    | nil => intro _; exact Nat.zero_le _
    | cons op rest ih =>
      intro t; have := ih (dsuInterleavedStep D t op).1; unfold dsuInterleavedRun; dsimp only; cases op with
      | unionRoot u0 r0 =>
        have : (dsuInterleavedStep D t (.unionRoot u0 r0)).2 <= 1 := by
          simp only [dsuInterleavedStep]; split; exact Nat.le_refl 1; exact Nat.zero_le 1
        unfold dsuCountUnions dsuCountFinds; omega
      | findVisit x0 r0 =>
        have : (dsuInterleavedStep D t (.findVisit x0 r0)).2 <= D + 1 + (D - 1) := by
          have hf := hfindLe D x0 t
          simp only [dsuInterleavedStep]; split <;> split <;> dsimp only
          all_goals first | exact Nat.add_le_add hf (hcompLe _ _ _ _) | omega
        have := Nat.add_mul (dsuCountFinds rest) 1 (D + 1 + (D - 1))
        unfold dsuCountUnions dsuCountFinds; omega
  have := hrun ops p; have := Nat.mul_le_mul_right (D + 1 + (D - 1)) hqCnt
  have := Nat.mul_le_mul_right (D + 1 + (D - 1)) hq; unfold dsuInterleavedWork; omega

/-! ## Bucket T3_core: PAG-1a Zero .local, Unroll Cap, SMEM Opt-In, 4-Subpartition Occupancy, & Directed-Interval Binary32 Rounding -/

/-- Hopper/Ampere register allocation granularity: 256 regs per warp, minimum 256. -/
def regsPerWarp (rActual : Nat) : Nat :=
  let r := ((rActual * 32 + 255) / 256) * 256
  if r < 256 then 256 else r

/-- Number of warps per CTA (ceil(nThreads / 32)). -/
def warpsPerBlock (nThreads : Nat) : Nat :=
  (nThreads + 31) / 32

/-- Exact 4-subpartition CTA residency per SM (16384 registers per subpartition),
    capped by hardware SM limits of 32 CTAs/SM and 64 warps/SM. -/
def ctasPerSm (rActual nThreads : Nat) : Nat :=
  if rActual == 0 || nThreads == 0 then 0
  else
    let w := warpsPerBlock nThreads
    let regCtas := ((16384 / regsPerWarp rActual) * 4) / w
    let warpCtas := 64 / w
    Nat.min regCtas (Nat.min 32 warpCtas)

/-- All four load-time occupancy and setmaxnreg bounds (PAG-2). -/
def subpartitionOccupancyValid
    (rActual nThreads minCtas rMinReq maxInitDec minInitInc : Nat) : Bool :=
  decide (rActual >= rMinReq) &&
  decide (ctasPerSm rActual nThreads >= (if minCtas < 1 then 1 else minCtas)) &&
  decide (maxInitDec <= rActual) &&
  decide (rActual <= minInitInc)

/-- Opt-in shared-memory limit check against device attribute 97. -/
def smemOptinOk (smemBytes maxOptin : Nat) : Bool :=
  decide (smemBytes <= maxOptin)

/-- Static bounds check for unrolled reg-array scalarization (cap 8192 insns). -/
def regArrayStaticBounded (idx count expandedInsns maxExpanded : Nat) : Bool :=
  decide (idx < count) && decide (expandedInsns <= maxExpanded)

/-- PAG-1a static predicate: zero .local declarations and zero dynamic reg-arrays. -/
def noLocalDeclsOk (localDeclCount dynRegArrayCount : Nat) : Bool :=
  (localDeclCount == 0) && (dynRegArrayCount == 0)

/-- Directed-interval binary32 convergence predicate (lo == hi => unique rounding). -/
def directedIntervalConverged (loBits hiBits : Nat) : Bool :=
  loBits == hiBits

theorem regsPerWarp_mod256 (r : Nat) : regsPerWarp r % 256 = 0 := by
  unfold regsPerWarp; dsimp only; split; rfl; exact Nat.mul_mod_left _ 256

theorem regsPerWarp_ge_256 (r : Nat) : 256 <= regsPerWarp r := by unfold regsPerWarp; dsimp only; split <;> omega

theorem regsPerWarp_ge_mul32 (r : Nat) : r * 32 <= regsPerWarp r := by
  have := Nat.div_add_mod (r * 32 + 255) 256; have := Nat.mod_lt (r * 32 + 255) (show 0 < 256 by omega)
  unfold regsPerWarp; dsimp only; split <;> omega

theorem subpartitionOccupancyValid_rejects_bad_configs :
    (forall rMin maxDec minInc,
      subpartitionOccupancyValid 129 416 1 rMin maxDec minInc = false) /\
    (forall rMin maxDec minInc,
      subpartitionOccupancyValid 176 320 1 rMin maxDec minInc = false) /\
    (forall rMin maxDec minInc,
      subpartitionOccupancyValid 112 192 3 rMin maxDec minInc = false) /\
    (forall rMin maxDec minInc,
      subpartitionOccupancyValid 8 32 33 rMin maxDec minInc = false) := by
  refine .intro (fun _ _ _ => ?_) (.intro (fun _ _ _ => ?_) (.intro (fun _ _ _ => ?_) (fun _ _ _ => ?_))) <;>
    simp [subpartitionOccupancyValid, show ctasPerSm 129 416 = 0 by decide, show ctasPerSm 176 320 = 0 by decide,
      show ctasPerSm 112 192 = 2 by decide, show ctasPerSm 8 32 = 32 by decide]

theorem subpartitionOccupancyValid_accepts_64_256_2
    (rMin maxDec minInc : Nat)
    (h1 : rMin <= 64) (h2 : maxDec <= 64) (h3 : 64 <= minInc) :
    subpartitionOccupancyValid 64 256 2 rMin maxDec minInc = true := by
  simp [subpartitionOccupancyValid, show ctasPerSm 64 256 = 4 by decide]; omega

theorem subpartitionOccupancyValid_implies_bounds
    (rActual nThreads minCtas rMinReq maxInitDec minInitInc : Nat)
    (h : subpartitionOccupancyValid rActual nThreads minCtas rMinReq maxInitDec minInitInc = true) :
    maxInitDec <= minInitInc /\ 1 <= ctasPerSm rActual nThreads /\ rMinReq <= rActual := by
  simp [subpartitionOccupancyValid] at h
  exact .intro (by omega) (.intro (Nat.le_trans (by split <;> omega) h.1.1.2) h.1.1.1)

theorem ctasPerSm_zero_guard (r n : Nat) (h : r = 0 \/ n = 0) :
    ctasPerSm r n = 0 := by rcases h with rfl | rfl <;> simp [ctasPerSm]

/-- Hardware SM CTA ceiling: no register count or block size can exceed 32 CTAs/SM. -/
theorem ctasPerSm_le_32 (rActual nThreads : Nat) :
    ctasPerSm rActual nThreads <= 32 := by
  unfold ctasPerSm; split; exact Nat.zero_le _; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem smemOptinOk_mono (s1 s2 m1 m2 : Nat)
    (hs : s1 <= s2) (hm : m1 <= m2)
    (h : smemOptinOk s2 m1 = true) :
    smemOptinOk s1 m2 = true := by simp [smemOptinOk] at *; omega

theorem regArrayStaticBounded_prevents_oob_and_cap (idx count expanded : Nat)
    (h : regArrayStaticBounded idx count expanded 8192 = true) :
    idx < count /\ expanded <= 8192 := by simpa [regArrayStaticBounded] using h

theorem noLocalDeclsOk_zero_local (l d : Nat)
    (h : noLocalDeclsOk l d = true) : l = 0 /\ d = 0 := by simpa [noLocalDeclsOk] using h

theorem directedIntervalConverged_unique_target (lo hi x : Nat)
    (hc : directedIntervalConverged lo hi = true)
    (hlo : lo <= x) (hhi : x <= hi) :
    x = lo /\ x = hi := by simp [directedIntervalConverged] at hc; omega

/-! ## Bucket T4: 32-Bank Shared-Memory Conflict, Stride, & Tile Bijection -/

/-- 32-bank shared-memory bank index for a 32-bit word address. -/
def bankIndex (wordIdx : Nat) : Nat :=
  wordIdx % 32

/-- Exact warp-wide bank-conflict degree for constant word stride across 32 banks.
    Stride 0 is a warp-wide broadcast to a single 32-bit word (1-way, zero bank
    conflict); positive strides incur gcd(stride, 32)-way bank conflicts. -/
def strideConflictDegree (stride : Nat) : Nat :=
  if stride == 0 then 1 else Nat.gcd stride 32

/-- XOR-swizzled tile word address. -/
def swizzleAddr (r c strideWords mask : Nat) : Nat :=
  r * strideWords + (c ^^^ (r &&& mask))

/-- Sound upper bound on bank-conflict degree for affine vs data-dependent SMEM accesses. -/
def smemConflictBound (isAffine : Bool) (stride : Nat) : Nat :=
  if isAffine then strideConflictDegree stride else 32

theorem bankIndex_lt_32 (w : Nat) : bankIndex w < 32 := by exact Nat.mod_lt w (by omega)

theorem strideConflictDegree_zero_broadcast :
    strideConflictDegree 0 = 1 := rfl

theorem strideConflictDegree_bounds (s : Nat) :
    1 <= strideConflictDegree s /\ strideConflictDegree s <= 32 := by
  unfold strideConflictDegree; split; exact .intro (Nat.le_refl 1) (by decide)
  exact .intro (Nat.gcd_pos_of_pos_right s (by decide)) (Nat.gcd_le_right s (by decide))

theorem strideConflictDegree_odd_conflict_free (s : Nat) (hodd : s % 2 = 1) :
    strideConflictDegree s = 1 := by
  have hk : forall k, k < 32 -> k % 2 = 1 -> Nat.gcd k 32 = 1 := by decide
  simp only [strideConflictDegree, beq_false_of_ne (show Not (s = 0) by omega), Bool.false_eq_true, ite_false]
  rw [Nat.gcd_comm, Nat.gcd_rec]; exact hk _ (Nat.mod_lt s (by decide)) (by omega)

theorem strideConflictDegree_mul32_max (k : Nat) (hk : k > 0) :
    strideConflictDegree (32 * k) = 32 := by
  simp [strideConflictDegree, beq_false_of_ne (show Not (32 * k = 0) by omega)]

theorem xor_swizzle_involution (c k : Nat) : (c ^^^ k) ^^^ k = c := by
  exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_xor]

theorem xor_swizzle_bijection_lt32 (c1 c2 k : Nat)
    (hc1 : c1 < 32) (hk : k < 32) :
    (c1 ^^^ k) < 32 /\ ((c1 ^^^ k) = (c2 ^^^ k) -> c1 = c2) := by
  refine .intro (Nat.xor_lt_two_pow (n := 5) hc1 hk) (fun heq => ?_)
  rw [<- xor_swizzle_involution c1 k, heq, xor_swizzle_involution]

theorem swizzleAddr_lane_injective (r c1 c2 strideWords mask : Nat)
    (heq : swizzleAddr r c1 strideWords mask = swizzleAddr r c2 strideWords mask) :
    c1 = c2 := by
  have hx : (c1 ^^^ (r &&& mask)) = (c2 ^^^ (r &&& mask)) := Nat.add_left_cancel heq
  rw [<- xor_swizzle_involution c1 (r &&& mask), hx, xor_swizzle_involution]

theorem smemConflictBound_sound (isAffine : Bool) (s : Nat) :
    strideConflictDegree s <= smemConflictBound isAffine s /\
    smemConflictBound isAffine s <= 32 := by
  have hb := (strideConflictDegree_bounds s).2
  cases isAffine; exact .intro hb (Nat.le_refl 32); exact .intro (Nat.le_refl _) hb

/-! ## Bucket T5: Authoritative Route Gate, Offline ptxas Matrix, Physical JIT vs CUBIN, Cache Authenticity, & P2P Complete Graph -/

/-- Minimum PTX ISA version (x10) required for each bundle target code 0..10:
    0=sm_80 (70), 1=sm_86 (71), 2=sm_89 (78), 3=sm_90 (78), 4=sm_90a (80),
    5=sm_100 (86), 6=sm_100a (86), 7=sm_103 (88), 8=sm_103a (88),
    9=sm_120 (87 = PTX ISA 8.7), 10=sm_100f (90 = PTX ISA 9.0). -/
def targetMinPtxIsa (bundleCode : Nat) : Nat :=
  if bundleCode == 0 then 70
  else if bundleCode == 1 then 71
  else if bundleCode == 2 then 78
  else if bundleCode == 3 then 78
  else if bundleCode == 4 then 80
  else if bundleCode == 5 then 86
  else if bundleCode == 6 then 86
  else if bundleCode == 7 then 88
  else if bundleCode == 8 then 88
  else if bundleCode == 9 then 87
  else if bundleCode == 10 then 90
  else 0

/-- Suffix-aware offline ptxas -arch admission matrix over CERTIFIED_PTXAS_TARGETS (0..9).
    archCode: 0=sm_80, 1=sm_86, 2=sm_89, 3=sm_90, 4=sm_90a, 5=sm_100,
              6=sm_100a, 7=sm_103, 8=sm_103a, 9=sm_120.
    bundleCode: 0..9 above plus 10=sm_100f. -/
def ptxasTargetAdmits (archCode bundleCode : Nat) : Bool :=
  if decide (archCode <= 9) then
    if bundleCode == 0 then true
    else if bundleCode == 1 then decide (1 <= archCode)
    else if bundleCode == 2 then decide (2 <= archCode)
    else if bundleCode == 3 then decide (3 <= archCode)
    else if bundleCode == 4 then archCode == 4
    else if bundleCode == 5 then decide (5 <= archCode)
    else if bundleCode == 6 then archCode == 6
    else if bundleCode == 7 then decide (7 <= archCode)
    else if bundleCode == 8 then archCode == 8
    else if bundleCode == 9 then archCode == 9
    else if bundleCode == 10 then (archCode == 6) || (archCode == 8)
    else false
  else
    false

/-- Combined offline ptxas target admission and per-target PTX ISA floor check. -/
def ptxasTargetIsaAdmits (archCode bundleCode maxPtxIsa : Nat) : Bool :=
  ptxasTargetAdmits archCode bundleCode && decide (targetMinPtxIsa bundleCode <= maxPtxIsa)

/-- Authoritative Step 1 request route gate executed before L1/L2 cache lookup
    and before both ptx_may_load and cubin_may_load.
    routeKind: 0=GENERIC, 1=ROUTE_FLASH_B128, 2=ROUTE_SM90A_WGMMA, 3=ROUTE_FA4_SM100. -/
def routeGateAdmits (backendCuda : Bool) (ccMaj ccMin maxSmemOptin reqSmem : Nat)
    (hasTma hasLaunchEx needsLaunchEx : Bool) (routeKind : Nat)
    (hasFlashB128 envDisSm90a envDisFa4 : Bool) : Bool :=
  let baseOk := backendCuda && decide (reqSmem <= maxSmemOptin) &&
    ((!needsLaunchEx) || hasLaunchEx)
  if !baseOk then false
  else if routeKind == 0 then true
  else if routeKind == 1 then hasFlashB128
  else if routeKind == 2 then
    (ccMaj == 9) && (ccMin == 0) && hasTma && (!envDisSm90a)
  else if routeKind == 3 then
    (ccMaj == 10) && hasTma && decide (199680 <= maxSmemOptin) && (!envDisFa4)
  else false

/-- Physical-device PTX JIT admission gate (Step 2a), enforcing exact 1:1 parity
    with lib/ml/ptx_emit_sm80.aln drv-ptx-may-load-p: record minIsa must be at
    least the target-specific PTX ISA floor (including sm_120 >= 87) and at most
    the driver maxIsa ceiling (targetMinPtxIsa bundleCode <= minIsa <= maxIsa). -/
def drvPtxMayLoad (routeOk : Bool) (isPtx : Bool)
    (minIsa maxIsa ccMaj ccMin bundleCode : Nat) : Bool :=
  if !(routeOk && isPtx &&
       decide (targetMinPtxIsa bundleCode <= minIsa) &&
       decide (minIsa <= maxIsa)) then false
  else if bundleCode == 0 then decide (8 <= ccMaj)
  else if bundleCode == 1 then decide (8 < ccMaj \/ (ccMaj = 8 /\ 6 <= ccMin))
  else if bundleCode == 2 then decide (8 < ccMaj \/ (ccMaj = 8 /\ 9 <= ccMin))
  else if bundleCode == 3 then decide (9 <= ccMaj)
  else if bundleCode == 4 then (ccMaj == 9) && (ccMin == 0)
  else if bundleCode == 5 then decide (10 <= ccMaj)
  else if bundleCode == 6 then (ccMaj == 10) && (ccMin == 0)
  else if bundleCode == 7 then decide (10 < ccMaj \/ (ccMaj = 10 /\ 3 <= ccMin))
  else if bundleCode == 8 then (ccMaj == 10) && (ccMin == 3)
  else if bundleCode == 9 then decide (12 <= ccMaj)
  else if bundleCode == 10 then ccMaj == 10
  else false

/-- Physical-device CUBIN exact-SM admission gate (Step 2b). -/
def drvCubinMayLoad (routeOk : Bool) (recRouteEq : Bool)
    (cubinMaj cubinMin ccMaj ccMin : Nat) : Bool :=
  routeOk && recRouteEq && (cubinMaj == ccMaj) && (cubinMin == ccMin)

/-- L2 persistent content-addressed cache record authenticity & framing check. -/
def cacheRecordValid
    (reqKeyEq kindEq routeMetaEq hashOk eofExact noNulPtx : Bool) : Bool :=
  reqKeyEq && kindEq && routeMetaEq && hashOk && eofExact && noNulPtx

/-- Concrete L2 cache record key/route/kind authenticity check against request identity. -/
def cacheRecordAuthValid
    (recKey reqKey recRoute reqRoute recKind reqKind : Nat)
    (payloadNonEmpty : Bool) : Bool :=
  (recKey == reqKey) && (recRoute == reqRoute) && (recKind == reqKind) && payloadNonEmpty

/-- Complete directed P2P graph admission over numDevices GPUs:
    requires at least 2 devices and all numDevices * (numDevices - 1) unique ordered pairs. -/
def p2pCompleteGraphValid (numDevices validUniqueOrderedPairs : Nat) : Bool :=
  decide (2 <= numDevices) && (validUniqueOrderedPairs == numDevices * (numDevices - 1))

theorem ptxasTargetAdmits_sm90a_exact (arch : Nat) :
    ptxasTargetAdmits arch 4 = true <-> arch = 4 := by
  exact .intro (fun h => by simp [ptxasTargetAdmits] at h; omega) (fun h => by subst h; rfl)

theorem ptxasTargetAdmits_sm100f_exact (arch : Nat) :
    ptxasTargetAdmits arch 10 = true <-> (arch = 6 \/ arch = 8) := by
  exact .intro (fun h => by simp [ptxasTargetAdmits] at h; omega) (fun h => by rcases h with rfl | rfl <;> rfl)

theorem ptxasTargetAdmits_sm100a_exact (arch : Nat) :
    ptxasTargetAdmits arch 6 = true <-> arch = 6 := by
  exact .intro (fun h => by simp [ptxasTargetAdmits] at h; omega) (fun h => by subst h; rfl)

/-- Canonical per-target minimum PTX ISA floor pins across all 11 bundle codes
    (0=sm_80..10=sm_100f) plus out-of-range fallback (0), bridging Oracle 1
    against Alien gv2/target-ptx-floor (sm_80=70, sm_86=71, sm_89=78, sm_90=78,
    sm_90a=80, sm_100=86, sm_100a=86, sm_103=88, sm_103a=88, sm_120=87,
    sm_100f=90). -/
theorem targetMinPtxIsa_canonical_floors :
    targetMinPtxIsa 0 = 70 /\
    targetMinPtxIsa 1 = 71 /\
    targetMinPtxIsa 2 = 78 /\
    targetMinPtxIsa 3 = 78 /\
    targetMinPtxIsa 4 = 80 /\
    targetMinPtxIsa 5 = 86 /\
    targetMinPtxIsa 6 = 86 /\
    targetMinPtxIsa 7 = 88 /\
    targetMinPtxIsa 8 = 88 /\
    targetMinPtxIsa 9 = 87 /\
    targetMinPtxIsa 10 = 90 /\
    (forall c, 11 <= c -> targetMinPtxIsa c = 0) := by
  repeat refine .intro rfl ?_
  intro c hc; rw [<- Nat.sub_add_cancel hc]; rfl

theorem targetMinPtxIsa_sm120_requires_87 :
    targetMinPtxIsa 9 = 87 /\
    ptxasTargetIsaAdmits 9 9 86 = false /\
    ptxasTargetIsaAdmits 9 9 87 = true /\
    (forall routeOk isPtx minIsa, drvPtxMayLoad routeOk isPtx minIsa 86 12 0 9 = false) := by
  refine .intro rfl (.intro rfl (.intro rfl fun routeOk isPtx minIsa => ?_))
  simp [drvPtxMayLoad, targetMinPtxIsa]; omega

theorem routeGateAdmits_necessary_for_both_loads :
    (forall isPtx minIsa maxIsa maj min b,
      drvPtxMayLoad false isPtx minIsa maxIsa maj min b = false) /\
    (forall recEq cMaj cMin maj min,
      drvCubinMayLoad false recEq cMaj cMin maj min = false) := by
  exact .intro (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

theorem routeGateAdmits_smem_and_launch_ex_required
    (backendCuda : Bool) (ccMaj ccMin maxSmemOptin reqSmem : Nat)
    (hasTma hasLaunchEx needsLaunchEx : Bool) (routeKind : Nat)
    (hasFlashB128 envDisSm90a envDisFa4 : Bool)
    (h : routeGateAdmits backendCuda ccMaj ccMin maxSmemOptin reqSmem
      hasTma hasLaunchEx needsLaunchEx routeKind hasFlashB128 envDisSm90a envDisFa4 = true) :
    backendCuda = true /\ reqSmem <= maxSmemOptin /\
    (needsLaunchEx = true -> hasLaunchEx = true) := by
  cases hb : backendCuda && decide (reqSmem <= maxSmemOptin) && (!needsLaunchEx || hasLaunchEx)
  . unfold routeGateAdmits at h; rw [hb] at h; nomatch h
  . simp at hb; exact .intro hb.1.1 (.intro hb.1.2 fun hn => by simpa [hn] using hb.2)

theorem routeGateAdmits_kill_switches_and_tma_required
    (backendCuda : Bool) (ccMaj ccMin maxSmemOptin reqSmem : Nat)
    (hasTma hasLaunchEx needsLaunchEx hasFlashB128 envDisSm90a envDisFa4 : Bool) :
    (envDisSm90a = true \/ hasTma = false ->
      routeGateAdmits backendCuda ccMaj ccMin maxSmemOptin reqSmem
        hasTma hasLaunchEx needsLaunchEx 2 hasFlashB128 envDisSm90a envDisFa4 = false) /\
    (envDisFa4 = true \/ hasTma = false ->
      routeGateAdmits backendCuda ccMaj ccMin maxSmemOptin reqSmem
        hasTma hasLaunchEx needsLaunchEx 3 hasFlashB128 envDisSm90a envDisFa4 = false) := by
  constructor <;> intro hbad <;> rcases hbad with rfl | rfl <;> simp [routeGateAdmits]

theorem drvPtxMayLoad_isa_and_sm90a_exact
    (routeOk isPtx : Bool) (minIsa maxIsa maj min : Nat)
    (h : drvPtxMayLoad routeOk isPtx minIsa maxIsa maj min 4 = true) :
    routeOk = true /\ isPtx = true /\ 80 <= minIsa /\ minIsa <= maxIsa /\ 80 <= maxIsa /\
    maj = 9 /\ min = 0 := by cases routeOk <;> cases isPtx <;> simp [drvPtxMayLoad, targetMinPtxIsa] at h |- <;> omega

theorem drvPtxMayLoad_rejects_recordIsa_below_target_floor
    (routeOk isPtx : Bool) (recordIsa driverCeiling devMaj devMin target : Nat) :
    (recordIsa < targetMinPtxIsa target ->
      drvPtxMayLoad routeOk isPtx recordIsa driverCeiling devMaj devMin target = false) /\
    drvPtxMayLoad true true 70 90 12 0 9 = false /\
    drvPtxMayLoad true true 87 90 12 0 9 = true := by
  refine .intro (fun hlt => ?_) (.intro rfl rfl)
  simp [drvPtxMayLoad, decide_eq_false (Nat.not_le.mpr hlt)]

theorem drvCubinMayLoad_exact_sm_and_route
    (routeOk recEq : Bool) (cMaj cMin maj min : Nat)
    (h : drvCubinMayLoad routeOk recEq cMaj cMin maj min = true) :
    routeOk = true /\ recEq = true /\ cMaj = maj /\ cMin = min := by
  simp [drvCubinMayLoad] at h; exact .intro h.1.1.1 (.intro h.1.1.2 (.intro h.1.2 h.2))

theorem cacheRecordAuthValid_rejects_transplant_and_route_mismatch
    (recKey reqKey recRoute reqRoute recKind reqKind : Nat) (nonEmpty : Bool)
    (hbad : Not (recKey = reqKey) \/ Not (recRoute = reqRoute) \/
            Not (recKind = reqKind) \/ nonEmpty = false) :
    cacheRecordAuthValid recKey reqKey recRoute reqRoute recKind reqKind nonEmpty = false := by
  rcases hbad with h | h | h | h <;> simp [cacheRecordAuthValid, h]

theorem p2pCompleteGraphValid_rejects_incomplete_3gpu_and_single :
    (forall pairs, pairs < 6 -> p2pCompleteGraphValid 3 pairs = false) /\
    (forall n pairs, n < 2 -> p2pCompleteGraphValid n pairs = false) /\
    p2pCompleteGraphValid 3 6 = true := by
  refine .intro (fun pairs hlt => ?_) (.intro (fun n pairs hlt => ?_) rfl) <;>
    simp [p2pCompleteGraphValid] <;> omega

/-! ## Bucket T6: Non-Aliasing, 4-Phase Pins, Structured Vector-Clock Matrix Coordinate Recycle, & Provenance-Gated Physical Aliasing -/

/-- Pointwise <= over equal-length vector clocks. -/
def vcLe : List Nat -> List Nat -> Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x <= y) && vcLe xs ys
  | _, _ => false

/-- True iff equal-length vector clocks have at least one coordinate with x < y. -/
def vcHasStrict : List Nat -> List Nat -> Bool
  | [], [] => false
  | x :: xs, y :: ys => decide (x < y) || vcHasStrict xs ys
  | _, _ => false

/-- Strict happens-before order on vector clocks: pointwise <= and strictly < at some index. -/
def vcStrictLt (a b : List Nat) : Bool :=
  vcLe a b && vcHasStrict a b

/-- Continuous 4-phase pin + strict happens-before arena slab reuse predicate. -/
def arenaReuseSafe (lastUse firstWrite : List Nat)
    (capPin graphPin execPin inflightPin : Nat) : Bool :=
  vcStrictLt lastUse firstWrite &&
  (capPin == 0) && (graphPin == 0) && (execPin == 0) && (inflightPin == 0)

/-- O(1) generation-tagged lazy projection for a single vector-clock entry. -/
def lazyProjEntry (entryGen curGen stamp : Nat) : Nat :=
  if entryGen == curGen then stamp else 0

/-- Stream-ID-keyed full column+row per-coordinate recycling admissibility summary predicate. -/
def coordRecycleValid (waitState draining activeSyncs drainSeq resetSeq : Nat)
    (colKCleared rowKAllZero streamIdMatch : Bool) : Bool :=
  (waitState == 3) && (draining == 1) && (activeSyncs == 0) &&
  (drainSeq == resetSeq) && colKCleared && rowKAllZero && streamIdMatch

/-- Safe 0-indexed list lookup returning Option (Init-only, pure ASCII). -/
def listGetOpt {alpha : Type} : List alpha -> Nat -> Option alpha
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

/-- True iff every entry in a single vector-clock row is 0. -/
def rowAllZero : List Nat -> Bool
  | [] => true
  | x :: xs => (x == 0) && rowAllZero xs

/-- Helper checking that every row at index idx != k in mat has entry k equal to 0. -/
def vcColClearedFrom (k : Nat) : Nat -> List (List Nat) -> Bool
  | _, [] => true
  | idx, row :: rest =>
    let rowOk :=
      if idx == k then true
      else
        match listGetOpt row k with
        | some v => v == 0
        | none => false
    rowOk && vcColClearedFrom k (idx + 1) rest

/-- True iff every row i != k in matrix mat has entry k equal to 0. -/
def vcColCleared (k : Nat) (mat : List (List Nat)) : Bool :=
  vcColClearedFrom k 0 mat

/-- True iff row k exists in matrix mat and every entry in row k is 0. -/
def vcRowAllZero (k : Nat) (mat : List (List Nat)) : Bool :=
  match listGetOpt mat k with
  | some row => rowAllZero row
  | none => false

/-- True iff no handle (c, g) in handles matches coordinate k and generation gen. -/
def noLiveHandleAt (k gen : Nat) : List (Prod Nat Nat) -> Bool
  | [] => true
  | (c, g) :: rest => !((c == k) && (g == gen)) && noLiveHandleAt k gen rest

/-- True iff sids[k] exists and equals expSid. -/
def sidMatchesAt (k expSid : Nat) (sids : List Nat) : Bool :=
  match listGetOpt sids k with
  | some sid => sid == expSid
  | none => false

/-- True iff every row in matrix mat has length n (rejects ragged matrices). -/
def vcMatAllLen (n : Nat) : List (List Nat) -> Bool
  | [] => true
  | row :: rest => (row.length == n) && vcMatAllLen n rest

/-- Structured vector-clock matrix per-coordinate recycling predicate (T6).
    Computes square n x n matrix shape (rejecting ragged matrices), column-k
    clearance, row-k zeroing, stream-ID match, handle liveness, CE_COMPLETED
    (waitState == 3), retired status, activeSyncs == 0, drainSeq == resetSeq
    (no intervening sync), and generation increment directly from the concrete
    matrix, stream-ID table, and handle list. -/
def coordRecycleMatrixValid (k n : Nat) (mat : List (List Nat)) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat))
    (activeSyncs drainSeq resetSeq : Nat) : Bool :=
  decide (0 < n) &&
  decide (k < n) &&
  (mat.length == n) &&
  vcMatAllLen n mat &&
  (sids.length == n) &&
  vcColCleared k mat &&
  vcRowAllZero k mat &&
  sidMatchesAt k expSid sids &&
  noLiveHandleAt k genBefore handles &&
  (waitState == 3) &&
  retired &&
  (genAfter == genBefore + 1) &&
  (activeSyncs == 0) &&
  (drainSeq == resetSeq)

/-- Canonical domain-tagged physical byte-interval disjointness predicate.
    dom: 0=DOMAIN_NON_VMM, 1=DOMAIN_VMM_PHYS_HANDLE, >=2=UNKNOWN.
    Matches lib/ml/gpu_verify_v2.aln: requires known domains (< 2), positive byte
    lengths (> 0), and i64-bounded byte extents (<= 9223372036854775807). -/
def physIntervalsDisjoint
    (dom1 id1 off1 len1 dom2 id2 off2 len2 : Nat) : Bool :=
  decide (dom1 < 2) && decide (dom2 < 2) &&
  decide (0 < len1) && decide (0 < len2) &&
  decide (off1 + len1 <= 9223372036854775807) &&
  decide (off2 + len2 <= 9223372036854775807) &&
  ((dom1 != dom2) || (id1 != id2) ||
   decide (off1 + len1 <= off2) || decide (off2 + len2 <= off1))

/-- Provenance-gated canonical physical-address aliasing predicate (PAG-6).
    Matches lib/ml/gpu_verify_v2.aln: validates known domains (< 2), positive
    lengths (> 0), positive strides (> 0), positive element byte widths (> 0),
    and i64-bounded strided byte spans ((len - 1) * stride + 1) * eb for both
    views BEFORE honoring staged proofs, physical byte-span disjointness, or
    exact canonical in-place alias equality. -/
def physAliasValid
    (dom1 id1 off1 len1 stride1 eb1 dom2 id2 off2 len2 stride2 eb2 : Nat)
    (inPlaceSafe staged : Bool) : Bool :=
  let span1 := ((len1 - 1) * stride1 + 1) * eb1
  let span2 := ((len2 - 1) * stride2 + 1) * eb2
  let viewsOk :=
    decide (dom1 < 2) && decide (dom2 < 2) &&
    decide (0 < len1) && decide (0 < len2) &&
    decide (0 < stride1) && decide (0 < stride2) &&
    decide (0 < eb1) && decide (0 < eb2) &&
    decide (off1 + span1 <= 9223372036854775807) &&
    decide (off2 + span2 <= 9223372036854775807)
  if !viewsOk then false
  else if staged then true
  else
    physIntervalsDisjoint dom1 id1 off1 span1 dom2 id2 off2 span2 ||
    (inPlaceSafe && (dom1 == dom2) && (id1 == id2) && (off1 == off2) &&
     (len1 == len2) && (stride1 == stride2) && (eb1 == eb2))

theorem vcHasStrict_irrefl (v : List Nat) : vcHasStrict v v = false := by
  induction v with
  | nil => rfl
  | cons x xs ih => unfold vcHasStrict; rw [ih, decide_eq_false (Nat.lt_irrefl x)]; rfl

theorem vcStrictLt_irrefl (v : List Nat) : vcStrictLt v v = false := by
  unfold vcStrictLt; rw [vcHasStrict_irrefl, Bool.and_false]

theorem arenaReuseSafe_same_cmd_false (v : List Nat)
    (cp gp ep ip : Nat) :
    arenaReuseSafe v v cp gp ep ip = false := by simp [arenaReuseSafe, vcStrictLt_irrefl]

theorem arenaReuseSafe_requires_all_four_pins_zero
    (lu fw : List Nat) (cp gp ep ip : Nat)
    (h : arenaReuseSafe lu fw cp gp ep ip = true) :
    cp = 0 /\ gp = 0 /\ ep = 0 /\ ip = 0 := by
  simp [arenaReuseSafe] at h; exact .intro h.1.1.1.2 (.intro h.1.1.2 (.intro h.1.2 h.2))

theorem lazyProj_bump_eq_eager_zero (entryGen curGen stamp : Nat)
    (hle : entryGen <= curGen) :
    lazyProjEntry entryGen (curGen + 1) stamp = 0 := by
  simp [lazyProjEntry, show Not (entryGen = curGen + 1) by omega]

theorem coordRecycleMatrixValid_clean_pos :
    coordRecycleMatrixValid 1 3
      [[1, 0, 2], [0, 0, 0], [3, 0, 4]]
      [10, 20, 30] 20 3 true 5 6
      [(0, 1), (1, 4), (2, 2)] 0 7 7 = true := by rfl

theorem coordRecycleMatrixValid_rejects_nonzero_col
    (k n i v : Nat) (mat : List (List Nat)) (row : List Nat) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hne : Not (i = k))
    (hrow : listGetOpt mat i = some row)
    (hcell : listGetOpt row k = some v)
    (hpos : 0 < v) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false := by
  have hcolFrom : forall (m : List (List Nat)) (idx j : Nat),
      listGetOpt m j = some row -> Not (idx + j = k) -> vcColClearedFrom k idx m = false := by
    intro m; induction m with
    | nil => intro _ _ hget _; nomatch hget
    | cons r rs ih =>
      intro idx j hget hneq; cases j with
      | zero => cases Option.some.inj hget; unfold vcColClearedFrom; simp [hcell]; omega
      | succ j' => simp [vcColClearedFrom, ih (idx + 1) j' hget (by omega)]
  simp [coordRecycleMatrixValid, show vcColCleared k mat = false from hcolFrom mat 0 i hrow (by omega)]

theorem coordRecycleMatrixValid_rejects_nonzero_row
    (k n j v : Nat) (mat : List (List Nat)) (row : List Nat) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hrow : listGetOpt mat k = some row)
    (hcell : listGetOpt row j = some v)
    (hpos : 0 < v) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false := by
  have hrz : forall (xs : List Nat) (idx : Nat), listGetOpt xs idx = some v -> rowAllZero xs = false := by
    intro xs; induction xs with
    | nil => intro _ hget; nomatch hget
    | cons x rest ih =>
      intro idx hget; cases idx with
      | zero => unfold rowAllZero; simp [Option.some.inj hget]; omega
      | succ idx' => simp [rowAllZero, ih idx' hget]
  have hrzK : vcRowAllZero k mat = false := by unfold vcRowAllZero; rw [hrow]; exact hrz row j hcell
  simp [coordRecycleMatrixValid, hrzK]

theorem coordRecycleMatrixValid_rejects_sid_mismatch
    (k n sid : Nat) (mat : List (List Nat)) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hsid : listGetOpt sids k = some sid)
    (hne : Not (sid = expSid)) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false := by
  have hsm : sidMatchesAt k expSid sids = false := by unfold sidMatchesAt; rw [hsid]; exact beq_false_of_ne hne
  simp [coordRecycleMatrixValid, hsm]

theorem coordRecycleMatrixValid_rejects_live_handle
    (k n idx : Nat) (mat : List (List Nat)) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hmem : listGetOpt handles idx = some (k, genBefore)) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false := by
  have hlive : forall (hs : List (Prod Nat Nat)) (j : Nat),
      listGetOpt hs j = some (k, genBefore) -> noLiveHandleAt k genBefore hs = false := by
    intro hs; induction hs with
    | nil => intro _ hget; nomatch hget
    | cons hd tl ih =>
      intro j hget; cases j with
      | zero => cases Option.some.inj hget; unfold noLiveHandleAt; simp
      | succ j' => have := ih j' hget; cases hd; simp [noLiveHandleAt, this]
  simp [coordRecycleMatrixValid, hlive handles idx hmem]

theorem coordRecycleMatrixValid_rejects_bad_state
    (k n : Nat) (mat : List (List Nat)) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hbad : Not (waitState = 3) \/ retired = false \/ Not (genAfter = genBefore + 1)) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false := by
  rcases hbad with h | h | h <;>
    first | simp [coordRecycleMatrixValid, beq_false_of_ne h] | simp [coordRecycleMatrixValid, h]

theorem coordRecycleMatrixValid_rejects_ragged_matrix
    (k n i : Nat) (mat : List (List Nat)) (row : List Nat) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hrow : listGetOpt mat i = some row)
    (hne : Not (row.length = n)) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false /\
    coordRecycleMatrixValid 0 2 [[0, 0], [0]] [10, 20] 10 3 true 5 6 [(1, 1)] 0 7 7 = false := by
  refine .intro ?_ rfl
  have hrag : forall (m : List (List Nat)) (j : Nat), listGetOpt m j = some row -> vcMatAllLen n m = false := by
    intro m; induction m with
    | nil => intro _ hget; nomatch hget
    | cons r rs ih =>
      intro j hget; cases j with
      | zero => cases Option.some.inj hget; unfold vcMatAllLen; simp [hne]
      | succ j' => simp [vcMatAllLen, ih j' hget]
  simp [coordRecycleMatrixValid, hrag mat i hrow]

theorem coordRecycleMatrixValid_rejects_intervening_sync
    (k n : Nat) (mat : List (List Nat)) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (hbad : 0 < activeSyncs \/ Not (drainSeq = resetSeq)) :
    coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = false := by
  rcases hbad with h | h
  . simp [coordRecycleMatrixValid, beq_false_of_ne (Nat.pos_iff_ne_zero.mp h)]
  . simp [coordRecycleMatrixValid, beq_false_of_ne h]

theorem coordRecycleMatrixValid_post_recycle_rejects_stale_handle
    (k n : Nat) (mat : List (List Nat)) (sids : List Nat)
    (expSid waitState : Nat) (retired : Bool) (genBefore genAfter : Nat)
    (handles : List (Prod Nat Nat)) (activeSyncs drainSeq resetSeq : Nat)
    (h : coordRecycleMatrixValid k n mat sids expSid waitState retired genBefore genAfter handles
      activeSyncs drainSeq resetSeq = true) :
    Not (genAfter = genBefore) /\
    (forall stamp, lazyProjEntry genBefore genAfter stamp = 0) := by
  simp [coordRecycleMatrixValid] at h; cases h.1.1.2
  exact .intro (by omega) fun s => lazyProj_bump_eq_eager_zero genBefore genBefore s (Nat.le_refl _)

theorem physAliasValid_exact_alias_pos
    (dom id off len stride eb : Nat)
    (hdom : dom < 2) (hlen : 0 < len) (hstride : 0 < stride) (heb : 0 < eb)
    (hov : off + ((len - 1) * stride + 1) * eb <= 9223372036854775807) :
    physAliasValid dom id off len stride eb dom id off len stride eb true false = true := by
  simp [physAliasValid, hdom, hlen, hstride, heb, hov]

theorem physAliasValid_shifted_partial_overlap_neg
    (dom id off1 off2 len1 stride1 eb1 len2 stride2 eb2 : Nat)
    (inPlaceSafe : Bool)
    (hlt : off1 < off2)
    (hov : off2 < off1 + ((len1 - 1) * stride1 + 1) * eb1) :
    physAliasValid dom id off1 len1 stride1 eb1 dom id off2 len2 stride2 eb2
      inPlaceSafe false = false /\
    physAliasValid 0 42 0 4 1 4 0 42 8 4 1 4 inPlaceSafe false = false := by
  refine .intro ?_ (by cases inPlaceSafe <;> rfl)
  unfold physAliasValid physIntervalsDisjoint; dsimp only; split; rfl
  simp [beq_false_of_ne (show Not (off1 = off2) by omega)]; omega

theorem physAliasValid_strided_overlap_neg (inPlaceSafe : Bool) :
    physAliasValid 0 42 0 4 8 4 0 42 20 4 1 4 inPlaceSafe false = false := by cases inPlaceSafe <;> rfl

theorem physAliasValid_staged_still_validates_dom_eb_len
    (dom1 id1 off1 len1 s1 e1 dom2 id2 off2 len2 s2 e2 : Nat)
    (inPlaceSafe : Bool)
    (hbad : 2 <= dom1 \/ 2 <= dom2 \/ len1 = 0 \/ len2 = 0 \/
            s1 = 0 \/ s2 = 0 \/ e1 = 0 \/ e2 = 0) :
    physAliasValid dom1 id1 off1 len1 s1 e1 dom2 id2 off2 len2 s2 e2
      inPlaceSafe true = false := by
  rcases hbad with h | h | h | h | h | h | h | h <;>
    first | (subst h; simp [physAliasValid]) | simp [physAliasValid, Nat.not_lt.mpr h]

theorem physAliasValid_disjoint_bytes_ok (inPlaceSafe staged : Bool) :
    physAliasValid 0 42 0 4 1 4 0 42 16 4 1 4 inPlaceSafe staged = true := by
  cases inPlaceSafe <;> cases staged <;> rfl

theorem physAliasValid_unknown_prov_unstaged_neg
    (dom1 id1 off1 len1 s1 e1 dom2 id2 off2 len2 s2 e2 : Nat)
    (inPlaceSafe : Bool) (hunk : 2 <= dom1 \/ 2 <= dom2) :
    physAliasValid dom1 id1 off1 len1 s1 e1 dom2 id2 off2 len2 s2 e2
      inPlaceSafe false = false := by rcases hunk with h | h <;> simp [physAliasValid, Nat.not_lt.mpr h]

theorem physIntervalsDisjoint_distinct_domains
    (dom1 id1 off1 len1 dom2 id2 off2 len2 : Nat)
    (hd1 : dom1 < 2) (hd2 : dom2 < 2) (hl1 : 0 < len1) (hl2 : 0 < len2)
    (ho1 : off1 + len1 <= 9223372036854775807)
    (ho2 : off2 + len2 <= 9223372036854775807)
    (hne : Not (dom1 = dom2)) :
    physIntervalsDisjoint dom1 id1 off1 len1 dom2 id2 off2 len2 = true := by
  simp [physIntervalsDisjoint, hd1, hd2, hl1, hl2, ho1, ho2, hne]

theorem physIntervalsDisjoint_rejects_zero_len_or_unknown_dom
    (dom1 id1 off1 len1 dom2 id2 off2 len2 : Nat)
    (hbad : len1 = 0 \/ len2 = 0 \/ 2 <= dom1 \/ 2 <= dom2) :
    physIntervalsDisjoint dom1 id1 off1 len1 dom2 id2 off2 len2 = false := by
  rcases hbad with h | h | h | h <;>
    first | (subst h; simp [physIntervalsDisjoint]) | simp [physIntervalsDisjoint, Nat.not_lt.mpr h]

theorem physAliasValid_rejects_zero_eb_or_zero_len
    (dom1 id1 off1 len1 s1 e1 dom2 id2 off2 len2 s2 e2 : Nat)
    (inPlaceSafe : Bool)
    (hbad : e1 = 0 \/ e2 = 0 \/ len1 = 0 \/ len2 = 0) :
    physAliasValid dom1 id1 off1 len1 s1 e1 dom2 id2 off2 len2 s2 e2
      inPlaceSafe false = false := by rcases hbad with h | h | h | h <;> subst h <;> simp [physAliasValid]

end AlienML.PureAlnGpu
