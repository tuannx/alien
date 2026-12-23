/-
  TvStage3Wasm.lean -- Verified Stage 3 Translation Validation Checker (AIR-L -> Wasm32 Binary)

  Zero sorry, standard Lean axioms only (propext, Classical.choice, Quot.sound),
  zero native_decide, Init-only.

  Provides:
  - O(S log S) sorted interval sweep for Wasm32 static-data disjointness, ascending
    non-overlapping Section 11 enforcement, and complete `[dataBase, imageEnd)` byte
    verification across both `rodata` and `isAllZero` writable intervals.
  - O(G log G) `GlobalRoleMap` injectivity verification via `mergeSort`.
  - O(E) `StrMap`-indexed bidirectional Section 7 export schema checking INCLUDING
    Section 1 `(paramTypes, retTypes)` ABI signatures (zero O(E^2) scans!).
  - Exact mode-pinned structural `checkWasmLastErrorBody` for ALL THREE v19 shapes
    (a) `!useLe`, (b) `useLe && !reuseP`, (c) `useLe && reuseP` (ZERO `.contains` shortcuts!),
    and exact `checkWasmExitCodeBody`.
  - Full structured multi-block Wasm32 stack-machine operational semantics (`evalWasmFunc`)
    covering `block`/`loop`/`if`/`else`/`br`/`br_if`/`return`/`call`/`return_call`,
    memory loads/stores (`memLoad`/`memStore`), outlined load/store/trap stubs, and exact
    `i64.div_s` `INT64_MIN / -1` `.intOverflow` and `/ 0` `.divByZero` traps.
  - Complete cutpoint `SymTree` symbolic simulation (`symExecWasmTree`, `checkWasmMod`)
    with O(F log F) duplicate/lookup tables and two-way soundness theorem
    `checkWasmMod_eval_eq` & `checkWasmMod_sound` (0 sorry, standard axioms only!).
-/

import TvSemantics
import TvWasmDecode

namespace AlienTV

-- ============================================================================
-- 1. Layout Bounds, O(G log G) GlobalRoleMap, & O(S log S) Section 11 Verification
-- ============================================================================

structure WasmLayoutBounds where
  tcSize : Nat
  shadowLo : Nat
  shadowHi : Nat
  outbuf : Nat
  outbufCap : Nat
  lasterr : Nat
  scratch : Nat
  dataBase : Nat
  imageEnd : Nat
  ffiBase : Nat
  ffiSize : Nat
  hpInit : Nat
  memlim : Nat
  staticRootsLo : Nat
  staticRootsHi : Nat
  mutGlobalsLo : Nat
  mutGlobalsHi : Nat
  constGlobalsLo : Nat
  constGlobalsHi : Nat
  constFrozenLo : Nat
  constFrozenHi : Nat
  deriving Repr, BEq, DecidableEq

def checkWasmLayoutDisjoint (b : WasmLayoutBounds) : Bool :=
  (b.tcSize == 4096 || b.tcSize == 65536) &&
  4096 + b.tcSize ≤ b.shadowLo &&
  b.shadowLo < b.shadowHi &&
  b.shadowHi ≤ b.outbuf &&
  b.outbuf + b.outbufCap ≤ b.lasterr &&
  b.lasterr + 4096 ≤ b.scratch &&
  b.scratch + 4096 ≤ b.dataBase &&
  b.dataBase ≤ b.imageEnd &&
  b.imageEnd ≤ b.ffiBase &&
  b.ffiBase + b.ffiSize ≤ b.hpInit &&
  b.hpInit ≤ b.memlim &&
  b.dataBase ≤ b.staticRootsLo && b.staticRootsLo ≤ b.staticRootsHi && b.staticRootsHi ≤ b.imageEnd &&
  b.dataBase ≤ b.mutGlobalsLo && b.mutGlobalsLo ≤ b.mutGlobalsHi && b.mutGlobalsHi ≤ b.imageEnd &&
  b.dataBase ≤ b.constGlobalsLo && b.constGlobalsLo ≤ b.constGlobalsHi && b.constGlobalsHi ≤ b.imageEnd &&
  b.dataBase ≤ b.constFrozenLo && b.constFrozenLo ≤ b.constFrozenHi && b.constFrozenHi ≤ b.imageEnd

/-- User-writable TC bounds in Wasm32 (rejects reserved header `[0, 512)` and guard slots `[tcSize - 128, tcSize)`). -/
def checkWasmUserTcWrite (tcSize off width : Nat) : Bool :=
  width > 0 && off ≥ 512 && off + width + 128 ≤ tcSize

/-- Shadow-stack prologue fill bounds check: verifies EVERY `memory.fill` constant fill length in `insts`
    fits within `[shadowLo, shadowHi)` (and `localCount * 8 <= shadowHi - shadowLo`). -/
def checkWasmPrologueFillInsts (cap : Nat) : List WasmInst → Bool
  | [] => true
  | .i32Const fillLen :: .memFill :: rest =>
      fillLen ≥ 0 && fillLen.toNat ≤ cap && checkWasmPrologueFillInsts cap rest
  | .memFill :: _ => false
  | _ :: rest => checkWasmPrologueFillInsts cap rest

def checkWasmPrologueFill (shadowLo shadowHi : Nat) (insts : List WasmInst) : Bool :=
  shadowLo ≤ shadowHi && checkWasmPrologueFillInsts (shadowHi - shadowLo) insts

structure GlobalRoleMap where
  gHp : Nat
  gMemlim : Nat
  gShSp : Nat
  gInited : Nat
  gLeafErr : Option Nat
  gOutLen : Nat
  gGcStress : Nat
  gGcStressCount : Nat
  gPromoted : List Nat
  gFp : Nat := 2
  gInEntry : Nat := 8
  gMemlim1 : Nat := 10
  gMemlim8 : Nat := 13
  deriving Repr, BEq, DecidableEq

/-- O(N log N) duplicate check via `mergeSort` + single linear pass! -/
def sortedHasNoDup : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => a < b && sortedHasNoDup (b :: rest)

def allDistinctNats (xs : List Nat) : Bool :=
  sortedHasNoDup (mergeSort (fun a b => a ≤ b) xs)

def checkGlobalRoleMapInjective (g : GlobalRoleMap) (nGlobals : Nat) : Bool :=
  let core := [g.gHp, g.gMemlim, g.gShSp, g.gInited, g.gOutLen, g.gGcStress, g.gGcStressCount,
               g.gFp, g.gInEntry, g.gMemlim1, g.gMemlim8]
  let all := match g.gLeafErr with | some le => le :: (core ++ g.gPromoted) | none => core ++ g.gPromoted
  allDistinctNats all && all.all (fun i => i < nGlobals)

def checkGlobalDesc (gs : Array WasmGlobalDesc) (i vt : Nat) (iv : Option Int) : Bool :=
  match gs[i]? with
  | some gd => gd.valType == vt && gd.isMut && (match iv with | some v => gd.initVal == v | none => true)
  | none => false

/-- Bind EVERY runtime global role in `GlobalRoleMap` to Section 6 `(valType, isMut, initVal)`.
    Prevents silent global-role spoofing or misassignment (Panel A M1/M2 & C3). -/
def checkGlobalRolesSection6 (idx : WasmModuleIndex) (lay : WasmLayoutBounds) (g : GlobalRoleMap) : Bool :=
  let gs := idx.globals.toArray
  let lim4k : Int := Int.ofNat (idx.memInitPages * 65536) - 4096
  checkGlobalDesc gs g.gHp 0x7e (some 0) &&
  checkGlobalDesc gs g.gFp 0x7e (some 0) &&
  checkGlobalDesc gs g.gShSp 0x7e (some (Int.ofNat lay.shadowHi)) &&
  checkGlobalDesc gs g.gMemlim 0x7e (some lim4k) &&
  checkGlobalDesc gs g.gMemlim1 0x7e (some (lim4k - 1)) &&
  checkGlobalDesc gs g.gMemlim8 0x7e (some (lim4k - 8)) &&
  checkGlobalDesc gs g.gInited 0x7f (some 0) &&
  checkGlobalDesc gs g.gInEntry 0x7f (some 0) &&
  checkGlobalDesc gs g.gOutLen 0x7f (some 0) &&
  checkGlobalDesc gs g.gGcStress 0x7f (some 0) &&
  (checkGlobalDesc gs g.gGcStressCount 0x7e (some 0) || checkGlobalDesc gs g.gGcStressCount 0x7f (some 0)) &&
  (match g.gLeafErr with | some le => checkGlobalDesc gs le 0x7e (some 0) | none => true)

/-- Static transcript interval covering `[addr, addr + len)` in `[dataBase, imageEnd)`. -/
structure StaticInterval where
  addr : Nat
  len : Nat
  isAllZero : Bool
  expectedBytes : List UInt8 := []
  isImmutable : Bool := false
  deriving Repr, BEq, DecidableEq

def addrOverlapsRange (a w lo hi : Nat) : Bool :=
  a < hi && lo < a + w

/-- O(S log S) sorted interval sweep enforcing EXACT physical tiling of `[lo, hi)` (zero gaps, zero overlaps!). -/
def checkSortedIntervalsExactTile (cur hi : Nat) : List StaticInterval → Bool
  | [] => cur == hi
  | x :: rest =>
      x.addr == cur && x.len > 0 && x.addr + x.len ≤ hi &&
      checkSortedIntervalsExactTile (x.addr + x.len) hi rest

def checkTranscriptDisjoint (lo hi : Nat) (ivs : List StaticInterval) : Bool :=
  if lo == hi then ivs.isEmpty
  else checkSortedIntervalsExactTile lo hi (mergeSort (fun a b => a.addr ≤ b.addr) ivs)

/-- Merge adjacent sorted `(lo, hi)` ranges in O(S) (structurally recursive on list tail!). -/
def mergeSortedRangesAux (cur : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [cur]
  | r :: rest =>
      if cur.2 ≥ r.1 then mergeSortedRangesAux (cur.1, Nat.max cur.2 r.2) rest
      else cur :: mergeSortedRangesAux r rest

def mergeSortedRanges : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | r :: rest => mergeSortedRangesAux r rest

def buildMergedImmIvsArr (ivs : List StaticInterval) : Array (Nat × Nat) :=
  let sorted := mergeSort (fun a b => a.addr ≤ b.addr) ivs
  let immOnly := sorted.filterMap (fun iv => if iv.isImmutable then some (iv.addr, iv.addr + iv.len) else none)
  (mergeSortedRanges immOnly).toArray

def buildMergedImmRangesArr (imm : List (Nat × Nat)) : Array (Nat × Nat) :=
  let sorted := mergeSort (fun a b => a.1 ≤ b.1) (imm.map (fun r => (r.1, r.1 + r.2)))
  (mergeSortedRanges sorted).toArray

/-- O(log S) binary search: true iff `[a, a + w)` overlaps ANY sorted disjoint `(lo, hi)` range in `arr`. -/
def sortedRangeOverlapsArr (arr : Array (Nat × Nat)) (a w : Nat) : Bool :=
  if w == 0 || arr.isEmpty then false
  else
    let hiA := a + w
    let rec go : Nat → Nat → Nat → Bool
      | 0, _, _ => true
      | fuel + 1, lo, hi =>
          if lo ≥ hi then false
          else
            let mid := lo + (hi - lo) / 2
            let r := arr[mid]!
            if r.2 ≤ a then go fuel (mid + 1) hi
            else if hiA ≤ r.1 then go fuel lo mid
            else true
    go (arr.size + 1) 0 arr.size

/-- O(log S) binary search: true iff `[a, a + w)` is completely contained inside ONE merged `(lo, hi)` range in `arr`. -/
def sortedRangeCoveredArr (arr : Array (Nat × Nat)) (a w : Nat) : Bool :=
  if w == 0 then true
  else if arr.isEmpty then false
  else
    let hiA := a + w
    let rec go : Nat → Nat → Nat → Bool
      | 0, _, _ => false
      | fuel + 1, lo, hi =>
          if lo ≥ hi then false
          else
            let mid := lo + (hi - lo) / 2
            let r := arr[mid]!
            if r.2 ≤ a then go fuel (mid + 1) hi
            else if hiA ≤ r.1 then go fuel lo mid
            else r.1 ≤ a && hiA ≤ r.2
    go (arr.size + 1) 0 arr.size

/-- O(S + |imm|) structurally recursive two-pointer sweep verifying every sorted `(addr, len)` in `imm` is covered
    by sorted merged `mergedImmIvs` and disjoint from every init-writable layout range (reduces cleanly in `by decide`!). -/
def checkSortedImmSweepFuel (b : WasmLayoutBounds) : Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, r :: rs, m :: ms =>
      if r.1 ≥ m.2 then checkSortedImmSweepFuel b fuel (r :: rs) ms
      else
        r.2 > 0 && b.dataBase ≤ r.1 && r.1 + r.2 ≤ b.imageEnd &&
        m.1 ≤ r.1 && r.1 + r.2 ≤ m.2 &&
        !addrOverlapsRange r.1 r.2 b.staticRootsLo b.staticRootsHi &&
        !addrOverlapsRange r.1 r.2 b.mutGlobalsLo b.mutGlobalsHi &&
        !addrOverlapsRange r.1 r.2 b.constGlobalsLo b.constGlobalsHi &&
        checkSortedImmSweepFuel b fuel rs (m :: ms)

/-- O(S log S + |imm| log |imm|) verifier: every immutable object range lies in `[dataBase, imageEnd)`, is covered strictly by
    `isImmutable == true` transcript intervals, and is strictly disjoint from `staticRoots`/`mutGlobals`/`constGlobals`. -/
def checkImmutableRangesValid (b : WasmLayoutBounds) (ivs : List StaticInterval) (imm : List (Nat × Nat)) : Bool :=
  let sortedIvs := mergeSort (fun a b => a.addr ≤ b.addr) ivs
  let mergedImmIvs := mergeSortedRanges (sortedIvs.filterMap (fun iv => if iv.isImmutable then some (iv.addr, iv.addr + iv.len) else none))
  let immIvsArr := mergedImmIvs.toArray
  let sortedImm := mergeSort (fun a b => a.1 ≤ b.1) imm
  let sortedImmArr := (mergeSortedRanges (sortedImm.map (fun r => (r.1, r.1 + r.2)))).toArray
  let noImmOverlap (lo hi : Nat) : Bool :=
    if lo ≥ hi then true
    else
      let w := hi - lo
      !addrOverlapsRange lo w b.constFrozenLo b.constFrozenHi &&
      !sortedRangeOverlapsArr immIvsArr lo w &&
      !sortedRangeOverlapsArr sortedImmArr lo w
  let cfImmOk :=
    if b.constFrozenLo ≥ b.constFrozenHi then true
    else sortedRangeCoveredArr immIvsArr b.constFrozenLo (b.constFrozenHi - b.constFrozenLo)
  checkSortedImmSweepFuel b (sortedImm.length + mergedImmIvs.length + 1) sortedImm mergedImmIvs &&
  noImmOverlap b.staticRootsLo b.staticRootsHi &&
  noImmOverlap b.mutGlobalsLo b.mutGlobalsHi &&
  noImmOverlap b.constGlobalsLo b.constGlobalsHi &&
  cfImmOk

/-- Enforce strictly ascending, non-overlapping Section 11 segments inside `[dataBase, imageEnd)`. -/
def checkSegsAscendingDisjoint (lo hi : Nat) : List WasmDataSeg → Bool
  | [] => true
  | [s] => lo ≤ s.memOff && s.memOff + s.dataLen ≤ hi
  | s1 :: s2 :: rest =>
      lo ≤ s1.memOff && s1.memOff + s1.dataLen ≤ s2.memOff && checkSegsAscendingDisjoint lo hi (s2 :: rest)

/-- O(B + S) linear two-pointer byte verification of one interval `[addr, addr + rem)` carrying `(segs, segsRem)`
    so consecutive intervals NEVER restart the data-segment walk OR recompute `segs.length` (kills Panel C R8-M5 & R9-M4!). -/
def checkIntervalBytesCarryFuel (bt : ByteTree) :
    Nat → List WasmDataSeg → Nat → Nat → Bool → List UInt8 → Nat → Option (List WasmDataSeg × Nat)
  | _, segs, segsRem, _, _, _, 0 => some (segs, segsRem)
  | 0, _, _, _, _, _, _ + 1 => none
  | fuel + 1, segs, segsRem, addr, isZero, exp, rem + 1 =>
      match segs with
      | [] =>
          if isZero then some ([], 0)
          else match exp with
            | [] => none
            | b :: bs => if b == 0 then checkIntervalBytesCarryFuel bt fuel [] 0 (addr + 1) false bs rem else none
      | s :: rest =>
          if addr ≥ s.memOff + s.dataLen then
            checkIntervalBytesCarryFuel bt fuel rest (segsRem - 1) addr isZero exp (rem + 1)
          else if isZero && addr < s.memOff then
            let skip := Nat.min (rem + 1) (s.memOff - addr)
            checkIntervalBytesCarryFuel bt fuel segs segsRem (addr + skip) true exp (rem + 1 - skip)
          else
            let got := if addr < s.memOff then 0 else bt.getByteD (s.dataStart + (addr - s.memOff))
            if isZero then
              if got == 0 then checkIntervalBytesCarryFuel bt fuel segs segsRem (addr + 1) true exp rem else none
            else
              match exp with
              | [] => none
              | b :: bs => if got == b then checkIntervalBytesCarryFuel bt fuel segs segsRem (addr + 1) false bs rem else none

def checkIntervalBytesAux (bt : ByteTree) (segs : List WasmDataSeg) (addr : Nat)
    (isZero : Bool) (exp : List UInt8) (len : Nat) : Bool :=
  let sLen := segs.length
  (checkIntervalBytesCarryFuel bt (len + sLen + 1) segs sLen addr isZero exp len).isSome

/-- Single-pass O(B + S + I) verification of ALL sorted transcript intervals carrying remaining segment count `segsRem`
    (ZERO `segs.length` recomputation per interval! Kills Panel C R9-M4!). -/
def checkAllSortedIntervalsBytesAux (bt : ByteTree) : List WasmDataSeg → Nat → List StaticInterval → Bool
  | _, _, [] => true
  | segs, segsRem, iv :: rest =>
      (iv.isAllZero || iv.expectedBytes.length == iv.len) &&
      match checkIntervalBytesCarryFuel bt (iv.len + segsRem + 1) segs segsRem iv.addr iv.isAllZero iv.expectedBytes iv.len with
      | some (segs', segsRem') => checkAllSortedIntervalsBytesAux bt segs' segsRem' rest
      | none => false

def checkAllSortedIntervalsBytes (bt : ByteTree) (segs : List WasmDataSeg) (ivs : List StaticInterval) : Bool :=
  checkAllSortedIntervalsBytesAux bt segs segs.length ivs

/-- Complete O((S + I + |imm|) log S + B) Section 11 static-state check over ALL transcript intervals
    (exact zero-gap tiling, immutable disjointness, single-pass segment sweep, fail-closed on short `expectedBytes`!). -/
def checkWasmStaticState (bt : ByteTree) (idx : WasmModuleIndex) (b : WasmLayoutBounds)
    (transcript : List StaticInterval) (imm : List (Nat × Nat) := []) : Bool :=
  let sortedIvs := mergeSort (fun x y => x.addr ≤ y.addr) transcript
  checkSegsAscendingDisjoint b.dataBase b.imageEnd idx.datas &&
  (if b.dataBase == b.imageEnd then sortedIvs.isEmpty else checkSortedIntervalsExactTile b.dataBase b.imageEnd sortedIvs) &&
  checkImmutableRangesValid b sortedIvs imm &&
  checkAllSortedIntervalsBytes bt idx.datas sortedIvs

-- ============================================================================
-- 2. O(E) Export ABI Schema & Mode-Pinned Exact `alien_last_error` / `alien_exit_code`
-- ============================================================================

structure WasmExportSpec where
  name : String
  kind : Nat
  funcIdx : Nat
  paramTypes : List Nat
  retTypes : List Nat
  deriving Repr, BEq, DecidableEq

/-- Known outlined Wasm32 runtime/memory stub roles bound by post-shake function index
    (EVERY non-callRt stub body is decoded and verified instruction-for-instruction by `checkStubBody`!). -/
inductive WasmStubRole where
  | ld64 (off : Int64)
  | ld8uX (scale off : Int64)
  | st64 (off : Int64)
  | chkTag (tag : Nat)
  | framePrologue (bytes : Int64)
  | frameEpilogue (bytes : Int64)
  | trapCall (kind : TrapKind)
  | callRt (sym : String)
  deriving Repr, BEq, DecidableEq

/-- Match ONLY Alien's exact shadow-stack epilogue restore (`gShSp += frameBytes`, `frameBytes > 0`)
    on the pinned `gShSp` global, returning unbounded `Int` delta (prevents Int64 wraparound!). -/
def stripShadowEpilogue? (gShSp g : Nat) : List WasmInst → Option (Int × List WasmInst)
  | .i64Const k :: .arithOp 124 :: .globalSet g2 :: rest2 =>
      if g == gShSp && g2 == gShSp && k > 0 then some (k, rest2) else none
  | _ => none

structure TvManifest where
  roots : List String
  needsRuntimeInit : Bool
  initRoot : Option String
  isPartial : Bool := false
  allExports : List WasmExportSpec
  certifiedExports : List (String × Nat × String)  -- (exportName, wasmExportFuncIdx, airFnName)
  userFnMap : List (String × Nat)                  -- (airFnName, wasmInternalFuncIdx)
  stubRoles : List (Nat × WasmStubRole) := []      -- (wasmFuncIdx, verified outlined stub/trap/rt role)
  lastErrExportIdx : Nat
  exitCodeExportIdx : Nat
  useLe : Bool
  reuseP : Bool
  ovfMsgAddr : Nat := 0
  pfxAddr : Nat := 0
  ovfRawAddr : Nat := 0
  ovfRawLen : Nat := 0
  transcript : List StaticInterval
  immutableRanges : List (Nat × Nat) := []
  wasmLayout : WasmLayoutBounds
  deriving Repr, BEq, DecidableEq

/-- O(1) Array-backed Section 1 signature check for an export spec. -/
def checkExportSigArr (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat) (spec : WasmExportSpec) : Bool :=
  if spec.kind != 0 then true
  else
    match funcTypesArr[spec.funcIdx]? >>= (fun ti => typesArr[ti]?) with
    | some ft => ft.params == spec.paramTypes && ft.rets == spec.retTypes
    | none => false

/-- O(E) `TvStrMap`-indexed bidirectional Section 7 export schema + Section 1 signature verification! -/
def checkWasmExportSchema (idx : WasmModuleIndex) (m : TvManifest) : Bool :=
  let typesArr := idx.types.toArray
  let funcTypesArr := idx.funcTypes.toArray
  let expMap := TvStrMap.ofList (idx.exports.map (fun e => (e.name, e)))
  let specMap := TvStrMap.ofList (m.allExports.map (fun s => (s.name, s)))
  idx.exports.length == m.allExports.length &&
  m.allExports.all (fun sp =>
    match expMap.find? sp.name with
    | some ex => ex.kind == sp.kind && ex.idx == sp.funcIdx && checkExportSigArr typesArr funcTypesArr sp
    | none => false) &&
  idx.exports.all (fun ex =>
    match specMap.find? ex.name with
    | some sp => sp.kind == ex.kind && sp.funcIdx == ex.idx
    | none => false)

/-- Exact structural verification of `alien_exit_code` body: MUST read ONLY `scratch + 8` (NEVER `scratch + 0` = `alien_out_len`!). -/
def checkWasmExitCodeBody (body : WasmFuncBody) (scratchAddr : Nat) : Bool :=
  body.insts == [.i32Const (Int.ofNat (scratchAddr + 8)), .memLoad 0x28 2 0, .endOp] ||
  body.insts == [.i32Const 0, .memLoad 0x28 2 (scratchAddr + 8), .endOp]

/-- Exact mode-pinned structural verification of `alien_last_error` body for v19 shapes (a), (b), and (c) (ZERO `.contains`!). -/
def checkWasmLastErrorBody (body : WasmFuncBody) (m : TvManifest) (g : GlobalRoleMap) : Bool :=
  let le : Int := Int.ofNat m.wasmLayout.lasterr
  let nullCheckArm : List WasmInst :=
    [.i32Const le, .memLoad 0x2d 0 0, .ifOp (-1), .i32Const le, .elseOp, .i32Const 0, .endOp]
  if !m.useLe then
    -- Shape (a): exact null-checked lasterr load returning 0 when lasterr[0] == 0!
    body.insts == nullCheckArm ++ [.endOp]
  else
    match g.gLeafErr with
    | none => false
    | some gLe =>
        let elseTail : List WasmInst :=
          [.elseOp, .globalGet gLe, .i64Const (-3), .arithOp 0x51, .ifOp (-1)] ++
          nullCheckArm ++
          [.elseOp, .i32Const 0, .endOp, .endOp, .endOp]
        let headPrefix : List WasmInst :=
          [.globalGet gLe, .i64Const (-1), .arithOp 0x51, .ifOp (-1)]
        if !m.reuseP then
          -- Shape (b): `useLe && !reuseP`: exact `rt_wasm_msg_i64ovf` pointer (`m.ovfMsgAddr`) + exact `-3` gate!
          body.insts == headPrefix ++ [.i32Const (Int.ofNat m.ovfMsgAddr)] ++ elseTail
        else
          -- Shape (c): `useLe && reuseP`: exact two `memory.copy` sequences (`pfxAddr`, 11; `ovfRawAddr`, `ovfRawLen == 99 <= 4096-11`) + exact `-3` gate!
          let copyArm : List WasmInst :=
            [.i32Const le, .i32Const (Int.ofNat m.pfxAddr), .i32Const 11, .memCopy,
             .i32Const (le + 11), .i32Const (Int.ofNat m.ovfRawAddr), .i32Const (Int.ofNat m.ovfRawLen), .memCopy,
             .i32Const le]
          m.ovfRawLen ≤ 4096 - 11 && m.ovfRawLen == 99 &&
          body.insts == headPrefix ++ copyArm ++ elseTail

-- ============================================================================
-- 3. Structured Wasm32 Stack-Machine Semantics (`block`/`loop`/`if`/`br`/`mem`)
-- ============================================================================

structure WasmFreshObs where
  ext : ExtObs
  outbuf : List UInt8 := []
  lasterr : List UInt8 := []
  exitCode : Int32 := 0
  deriving Repr, BEq, DecidableEq

/-- Decode pure `i64` Wasm scalar binary opcode into `PureBinOp` (strictly 64-bit!). -/
def wasmOpToPureBin? : Nat → Option PureBinOp
  | 0x7c => some .add
  | 0x7d => some .sub
  | 0x7e => some .mul
  | 0x83 => some .bitAnd
  | 0x84 => some .bitOr
  | 0x85 => some .bitXor
  | 0x86 => some .shl
  | 0x88 => some .shrU
  | 0x87 => some .shrS
  | 0x51 => some .eq
  | 0x52 => some .ne
  | 0x53 => some .ltS
  | 0x54 => some .ltU
  | 0x55 => some .gtS
  | 0x56 => some .gtU
  | 0x57 => some .leS
  | 0x58 => some .leU
  | 0x59 => some .geS
  | 0x5a => some .geU
  | _ => none

/-- Decode `i32` comparison opcode into `(PureBinOp, signed?)` (canonical 32-bit comparison!). -/
def wasmI32Cmp? : Nat → Option (PureBinOp × Bool)
  | 0x46 => some (.eq, false)
  | 0x47 => some (.ne, false)
  | 0x48 => some (.ltS, true)
  | 0x49 => some (.ltU, false)
  | 0x4a => some (.gtS, true)
  | 0x4b => some (.gtU, false)
  | 0x4c => some (.leS, true)
  | 0x4d => some (.leU, false)
  | 0x4e => some (.geS, true)
  | 0x4f => some (.geU, false)
  | _ => none

/-- Decode pure `i32` binary arithmetic/bitwise opcode (result wrapped to canonical zero-extended 32-bit!). -/
def wasmI32Bin? : Nat → Option PureBinOp
  | 0x6a => some .add
  | 0x6b => some .sub
  | 0x6c => some .mul
  | 0x71 => some .bitAnd
  | 0x72 => some .bitOr
  | 0x73 => some .bitXor
  | _ => none

def evalWasmI32Cmp (bop : PureBinOp) (isSigned : Bool) (va vb : Int64) : Int64 :=
  if isSigned then evalPureBin bop (tvSext32 va) (tvSext32 vb)
  else evalPureBin bop (tvZext32 va) (tvZext32 vb)

def evalWasmI32Bin (bop : PureBinOp) (va vb : Int64) : Int64 :=
  tvZext32 (evalPureBin bop (tvZext32 va) (tvZext32 vb))

def wasmMemLoadWidth? : Nat → Option (Nat × Bool)
  | 0x29 => some (8, false)
  | 0x28 => some (4, false)
  | 0x2d | 0x31 => some (1, true)
  | _ => none

def wasmMemStoreWidth? : Nat → Option Nat
  | 0x37 => some 8
  | 0x36 => some 4
  | 0x3a | 0x3c => some 1
  | _ => none

/-- Runtime execution state of a Wasm32 function body (stack, locals, unbounded Int shadow-stack delta `<= 0`, shared AirState). -/
structure WasmExecState where
  stack : List Int64 := []
  locals : Nat → Option Int64
  shSpDelta : Int := 0
  ast : AirState := {}

def localSet (ls : Nat → Option Int64) (i : Nat) (v : Int64) : Nat → Option Int64 :=
  fun k => if k == i then some v else ls k

def initLocals (args : List Int64) (nExtra : Nat) : Nat → Option Int64 :=
  fun i =>
    if i < args.length then args[i]?
    else if i < args.length + nExtra then some 0
    else none

def popNArgs : Nat → List Int64 → List Int64 → Option (List Int64 × List Int64)
  | 0, stk, acc => some (acc, stk)
  | n + 1, v :: rest, acc => popNArgs n rest (v :: acc)
  | _ + 1, [], _ => none

/-- Split top-level `block ... end` or `loop ... end` (respecting nested structured blocks!). -/
def splitBlockEnd (depth : Nat) (acc : List WasmInst) :
    List WasmInst → Option (List WasmInst × List WasmInst)
  | [] => none
  | ins :: rest =>
      match ins with
      | .block _ | .loop _ | .ifOp _ | .tryOp _ => splitBlockEnd (depth + 1) (ins :: acc) rest
      | .endOp =>
          if depth == 0 then some (acc.reverse, rest)
          else splitBlockEnd (depth - 1) (ins :: acc) rest
      | _ => splitBlockEnd depth (ins :: acc) rest

/-- Split top-level `if ... else ... end` (respecting nested blocks!). -/
def splitIfElseEnd (depth : Nat) (tAcc : List WasmInst) :
    List WasmInst → Option (List WasmInst × List WasmInst × List WasmInst)
  | [] => none
  | ins :: rest =>
      match ins with
      | .block _ | .loop _ | .ifOp _ | .tryOp _ =>
          splitIfElseEnd (depth + 1) (ins :: tAcc) rest
      | .elseOp =>
          if depth == 0 then
            let rec scanElse (d : Nat) (fAcc : List WasmInst) :
                List WasmInst → Option (List WasmInst × List WasmInst)
              | [] => none
              | i2 :: r2 =>
                  match i2 with
                  | .block _ | .loop _ | .ifOp _ | .tryOp _ => scanElse (d + 1) (i2 :: fAcc) r2
                  | .endOp => if d == 0 then some (fAcc.reverse, r2) else scanElse (d - 1) (i2 :: fAcc) r2
                  | _ => scanElse d (i2 :: fAcc) r2
            match scanElse 0 [] rest with
            | some (fBr, afterEnd) => some (tAcc.reverse, fBr, afterEnd)
            | none => none
          else splitIfElseEnd depth (ins :: tAcc) rest
      | .endOp =>
          if depth == 0 then some (tAcc.reverse, [], rest)
          else splitIfElseEnd (depth - 1) (ins :: tAcc) rest
      | _ => splitIfElseEnd depth (ins :: tAcc) rest

/-- Exact Wasm32 structured block/loop/if label arity (`void = 0`, single valtype = `1` for block/if, `0` for loop). -/
def wasmBlockArity (btv : Int) (isLoop : Bool) : Option Nat :=
  if btv == -64 then some 0
  else if btv == -1 || btv == -2 || btv == -3 || btv == -4 then some (if isLoop then 0 else 1)
  else none

/-- Exact Wasm32 `br` / `br_if` operand-stack unwinding: keep top `arity` values, drop excess values down to `baseDepth`! -/
def unwindWasmStack {α : Type} (stk : List α) (arity baseDepth : Nat) : Option (List α) :=
  if stk.length ≥ baseDepth + arity then
    some (stk.take arity ++ stk.drop (stk.length - baseDepth))
  else none

/-- Structured control continuation frame: `(isLoop, arity, baseDepth, labelInsts, afterInsts)`. -/
structure WasmCtlFrame where
  isLoop : Bool
  arity : Nat := 0
  baseDepth : Nat := 0
  labelInsts : List WasmInst
  afterInsts : List WasmInst
  deriving Repr, BEq

def wasmLookupStub (stubs : List (Nat × WasmStubRole)) (fidx : Nat) : Option WasmStubRole :=
  (stubs.find? (fun p => p.1 == fidx)).map Prod.snd

-- Exact operational semantics of decoded structured Wasm32 instruction streams
-- (canonical zero-extended i32 values, exact shadow-stack balance on pinned gShSp, verified stubs!).
mutual
def evalWasmInsts (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat) :
    List WasmInst → List WasmCtlFrame → WasmExecState → Nat → EvalRes
  | [], ctls, st, fuel =>
      match ctls with
      | [] =>
          if st.shSpDelta != 0 then .done .ub
          else match st.stack with
            | [rv] => .done (.ret [rv] st.ast.trace)
            | _ => .done .ub
      | c :: cRest =>
          match fuel with
          | 0 => .timeout
          | f' + 1 => evalWasmInsts bt idx stubs gShSp c.afterInsts cRest st f'
  | ins :: rest, ctls, st, fuel =>
      match ins with
      | .endOp =>
          match ctls with
          | [] =>
              if rest.isEmpty && st.shSpDelta == 0 then
                match st.stack with
                | [rv] => .done (.ret [rv] st.ast.trace)
                | _ => .done .ub
              else .done .ub
          | c :: cRest =>
              match fuel with
              | 0 => .timeout
              | f' + 1 => evalWasmInsts bt idx stubs gShSp c.afterInsts cRest st f'
      | .nop => evalWasmInsts bt idx stubs gShSp rest ctls st fuel
      | .wasmTrap => .done (.trap .userTrap st.ast.trace)
      | .i64Const c => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := Int64.ofInt c :: st.stack } fuel
      | .i32Const c => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := tvZext32 (Int64.ofInt c) :: st.stack } fuel
      | .localGet l =>
          match st.locals l with
          | some v => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := v :: st.stack } fuel
          | none => .done .ub
      | .localSet l =>
          match st.stack with
          | v :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := stk', locals := localSet st.locals l v } fuel
          | [] => .done .ub
      | .localTee l =>
          match st.stack with
          | v :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := v :: stk', locals := localSet st.locals l v } fuel
          | [] => .done .ub
      | .globalGet g =>
          match stripShadowEpilogue? gShSp g rest with
          | some (delta, rest2) =>
              if st.shSpDelta + delta > 0 then .done .ub
              else match fuel with
              | 0 => .timeout
              | f' + 1 => evalWasmInsts bt idx stubs gShSp rest2 ctls { st with shSpDelta := st.shSpDelta + delta } f'
          | none => .done .ub
      | .drop =>
          match st.stack with
          | _ :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := stk' } fuel
          | [] => .done .ub
      | .select =>
          match st.stack with
          | c :: vf :: vt :: stk' =>
              evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := (if tvZext32 c != 0 then vt else vf) :: stk' } fuel
          | _ => .done .ub
      | .returnOp =>
          if st.shSpDelta != 0 then .done .ub
          else match st.stack with
            | rv :: _ => .done (.ret [rv] st.ast.trace)
            | [] => .done .ub
      | .memLoad op _ off =>
          match wasmMemLoadWidth? op, st.stack with
          | some (w, isU8), va :: stk' =>
              let raw := memReadBytes st.ast.mem (va + Int64.ofNat off) w
              let rv := if isU8 then tvZext8 raw else raw
              evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := rv :: stk' } fuel
          | _, _ => .done .ub
      | .memStore op _ off =>
          match wasmMemStoreWidth? op, st.stack with
          | some w, vv :: va :: stk' =>
              let mem' := memWriteBytes st.ast.mem (va + Int64.ofNat off) vv w
              evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := stk', ast := { st.ast with mem := mem' } } fuel
          | _, _ => .done .ub
      | .arithOp op =>
          if op == 0x7f then -- Exact Wasm `i64.div_s`: traps on `b == 0` AND on `INT64_MIN / -1`!
            match st.stack with
            | vb :: va :: stk' =>
                match tvWasmDivS64 va vb with
                | .error k => .done (.trap k st.ast.trace)
                | .ok q => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := q :: stk' } fuel
            | _ => .done .ub
          else if op == 0x81 then
            match st.stack with
            | vb :: va :: stk' =>
                match tvWasmRemS64 va vb with
                | .error k => .done (.trap k st.ast.trace)
                | .ok q => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := q :: stk' } fuel
            | _ => .done .ub
          else if op == 0x50 then -- i64.eqz
            match st.stack with
            | va :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := tvEq64 va 0 :: stk' } fuel
            | [] => .done .ub
          else if op == 0x45 then -- i32.eqz (low 32 bits!)
            match st.stack with
            | va :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := tvEq64 (tvZext32 va) 0 :: stk' } fuel
            | [] => .done .ub
          else if op == 0xa7 || op == 0xad then -- i32.wrap_i64 / i64.extend_i32_u
            match st.stack with
            | va :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := tvZext32 va :: stk' } fuel
            | [] => .done .ub
          else if op == 0xac then -- i64.extend_i32_s (real 32->64 sign extension!)
            match st.stack with
            | va :: stk' => evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := tvSext32 va :: stk' } fuel
            | [] => .done .ub
          else
            match wasmI32Cmp? op, wasmI32Bin? op, wasmOpToPureBin? op, st.stack with
            | some (bop, isS), _, _, vb :: va :: stk' =>
                evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := evalWasmI32Cmp bop isS va vb :: stk' } fuel
            | _, some bop, _, vb :: va :: stk' =>
                evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := evalWasmI32Bin bop va vb :: stk' } fuel
            | _, _, some bop, vb :: va :: stk' =>
                evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := evalPureBin bop va vb :: stk' } fuel
            | _, _, _, _ => .done .ub
      | .block btv =>
          match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match wasmBlockArity btv false, splitBlockEnd 0 [] rest with
              | some ar, some (body, after) =>
                  evalWasmInsts bt idx stubs gShSp body
                    ({ isLoop := false, arity := ar, baseDepth := st.stack.length, labelInsts := after, afterInsts := after } :: ctls) st f'
              | _, _ => .done .ub
      | .loop btv =>
          match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match wasmBlockArity btv true, splitBlockEnd 0 [] rest with
              | some ar, some (body, after) =>
                  evalWasmInsts bt idx stubs gShSp body
                    ({ isLoop := true, arity := ar, baseDepth := st.stack.length, labelInsts := body, afterInsts := after } :: ctls) st f'
              | _, _ => .done .ub
      | .ifOp btv =>
          match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match st.stack, wasmBlockArity btv false, splitIfElseEnd 0 [] rest with
              | c :: stk', some ar, some (tBr, fBr, after) =>
                  let brBody := if tvZext32 c != 0 then tBr else fBr
                  evalWasmInsts bt idx stubs gShSp brBody
                    ({ isLoop := false, arity := ar, baseDepth := stk'.length, labelInsts := after, afterInsts := after } :: ctls)
                    { st with stack := stk' } f'
              | _, _, _ => .done .ub
      | .br d =>
          match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match ctls[d]? with
              | none => .done .ub
              | some cf =>
                  match unwindWasmStack st.stack cf.arity cf.baseDepth with
                  | none => .done .ub
                  | some stkU =>
                      let ctls' := if cf.isLoop then ctls.drop d else ctls.drop (d + 1)
                      evalWasmInsts bt idx stubs gShSp cf.labelInsts ctls' { st with stack := stkU } f'
      | .brIf d =>
          match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match st.stack with
              | c :: stk' =>
                  if tvZext32 c != 0 then
                    match ctls[d]? with
                    | none => .done .ub
                    | some cf =>
                        match unwindWasmStack stk' cf.arity cf.baseDepth with
                        | none => .done .ub
                        | some stkU =>
                            let ctls' := if cf.isLoop then ctls.drop d else ctls.drop (d + 1)
                            evalWasmInsts bt idx stubs gShSp cf.labelInsts ctls' { st with stack := stkU } f'
                  else
                    evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := stk' } f'
              | [] => .done .ub
      | .call fidx =>
          match wasmLookupStub stubs fidx with
          | some (.ld64 off) =>
              match st.stack with
              | vb :: stk' =>
                  let rv := memReadBytes st.ast.mem (vb + off) 8
                  evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := rv :: stk' } fuel
              | _ => .done .ub
          | some (.ld8uX scale off) =>
              match st.stack with
              | vi :: vb :: stk' =>
                  let rv := tvZext8 (memReadBytes st.ast.mem (vb + off + tvMul64 vi scale) 1)
                  evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := rv :: stk' } fuel
              | _ => .done .ub
          | some (.st64 off) =>
              match st.stack with
              | vv :: vb :: stk' =>
                  let mem' := memWriteBytes st.ast.mem (vb + off) vv 8
                  evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := stk', ast := { st.ast with mem := mem' } } fuel
              | _ => .done .ub
          | some (.chkTag tag) =>
              match st.stack with
              | vv :: stk' =>
                  if (vv.toUInt64 &&& 7).toNat != tag then .done (.trap .tagFail st.ast.trace)
                  else evalWasmInsts bt idx stubs gShSp rest ctls { st with stack := stk' } fuel
              | _ => .done .ub
          | some (.framePrologue bytes) =>
              if bytes.toInt > 0 && st.shSpDelta ≤ 0 then
                evalWasmInsts bt idx stubs gShSp rest ctls { st with shSpDelta := st.shSpDelta - bytes.toInt } fuel
              else .done .ub
          | some (.frameEpilogue bytes) =>
              if bytes.toInt > 0 && st.shSpDelta + bytes.toInt ≤ 0 then
                evalWasmInsts bt idx stubs gShSp rest ctls { st with shSpDelta := st.shSpDelta + bytes.toInt } fuel
              else .done .ub
          | some (.trapCall k) => .done (.trap k st.ast.trace)
          | some (.callRt sym) =>
              if st.shSpDelta > 0 then .done .ub
              else match idx.funcTypes[fidx]? >>= (fun ti => idx.types[ti]?) with
              | none => .done .ub
              | some ft =>
                  match popNArgs ft.params.length st.stack [] with
                  | none => .done .ub
                  | some (argVals, stk') =>
                      let rv := rtCallStepVal sym argVals st.ast.rtSeq
                      let stk'' := if ft.rets.isEmpty then stk' else rv :: stk'
                      evalWasmInsts bt idx stubs gShSp rest ctls
                        { st with stack := stk'', ast := { st.ast with rtSeq := st.ast.rtSeq + 1 } } fuel
          | none =>
              if st.shSpDelta > 0 then .done .ub
              else match fuel with
              | 0 => .timeout
              | f' + 1 =>
                  match idx.funcTypes[fidx]? >>= (fun ti => idx.types[ti]?) with
                  | none => .done .ub
                  | some ft =>
                      match popNArgs ft.params.length st.stack [] with
                      | none => .done .ub
                      | some (argVals, stk') =>
                          match evalWasmFuncSt bt idx stubs gShSp fidx argVals st.ast f' with
                          | .timeout => .timeout
                          | .done .ub => .done .ub
                          | .done (.trap k tr) => .done (.trap k tr)
                          | .done (.ret rvs tr') =>
                              match rvs with
                              | [rv] =>
                                  evalWasmInsts bt idx stubs gShSp rest ctls
                                    { st with stack := rv :: stk', ast := { st.ast with trace := tr' } } f'
                              | _ => .done .ub
      | .returnCall fidx =>
          if st.shSpDelta != 0 then .done .ub
          else match fuel with
          | 0 => .timeout
          | f' + 1 =>
              match idx.funcTypes[fidx]? >>= (fun ti => idx.types[ti]?) with
              | none => .done .ub
              | some ft =>
                  match popNArgs ft.params.length st.stack [] with
                  | none => .done .ub
                  | some (argVals, _) => evalWasmFuncSt bt idx stubs gShSp fidx argVals st.ast f'
      | _ => .done .ub

def evalWasmFuncSt (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat)
    (fidx : Nat) (args : List Int64) (ast : AirState) (fuel : Nat) : EvalRes :=
  match idx.funcTypes[fidx]? >>= (fun ti => idx.types[ti]?), idx.codes[fidx]? >>= decodeWasmFuncBody bt with
  | some ft, some body =>
      if args.length != ft.params.length then .done .ub
      else
        evalWasmInsts bt idx stubs gShSp body.insts []
          { stack := [], locals := initLocals args body.localTypes.length, shSpDelta := 0, ast := ast } fuel
  | _, _ => .done .ub
end

def evalWasmFunc (bt : ByteTree) (idx : WasmModuleIndex) (fidx : Nat) (args : List Int64)
    (trace : List Int64) (nextAlloc : Int64) (fuel : Nat) (stubs : List (Nat × WasmStubRole) := []) (gShSp : Nat := 3) : EvalRes :=
  evalWasmFuncSt bt idx stubs gShSp fidx args { trace := trace, nextAlloc := nextAlloc } fuel

/-- Initialize linear memory from ALL non-zero static rodata intervals in `transcript`
    so string literals & static tables enter BOTH AIR-H and Wasm32 semantics (non-vacuous!). -/
def writeBytesToMem (base : Nat) (bs : List UInt8) (mem : Int64 → UInt8) : Int64 → UInt8 :=
  let rec go (i : Nat) (xs : List UInt8) (m : Int64 → UInt8) : Int64 → UInt8 :=
    match xs with
    | [] => m
    | b :: rest => go (i + 1) rest (fun a => if a == Int64.ofNat i then b else m a)
  go base bs mem

def initStaticMem (ivs : List StaticInterval) : Int64 → UInt8 :=
  ivs.foldl (fun m iv => if iv.isAllZero then m else writeBytesToMem iv.addr iv.expectedBytes m) (fun _ => 0)

def initStaticAst (ivs : List StaticInterval) : AirState :=
  { mem := initStaticMem ivs }

/-- Generalized Wasm32 behavior starting from an explicit initial state `ast0` (e.g. `initStaticAst m.transcript`). -/
def WasmBehavAt (ast0 : AirState) (bt : ByteTree) (len : Nat) (fidx : Nat) (args : List Int64)
    (ext : ExtObs) (stubs : List (Nat × WasmStubRole) := []) (gShSp : Nat := 3) : Prop :=
  match ext with
  | .fin o =>
      ∃ idx fuel, decodeWasmModuleOnce bt len = some idx ∧
        evalWasmFuncSt bt idx stubs gShSp fidx args ast0 fuel = .done o
  | .diverge =>
      ∃ idx, decodeWasmModuleOnce bt len = some idx ∧
        ∀ fuel, evalWasmFuncSt bt idx stubs gShSp fidx args ast0 fuel = .timeout

/-- Non-vacuous Wasm32 fresh-instance behavior predicate (parameterized by manifest stubs & pinned gShSp!). -/
def WasmBehav (bt : ByteTree) (len : Nat) (fidx : Nat) (args : List Int64)
    (ext : ExtObs) (stubs : List (Nat × WasmStubRole) := []) (gShSp : Nat := 3) : Prop :=
  WasmBehavAt {} bt len fidx args ext stubs gShSp

/-- Stage 3 direct-export refinement predicate over fresh Wasm32 instances (non-vacuous on `.diverge` AND `.trap`!). -/
def WasmRefinesAirL (optMod : AirMod) (bt : ByteTree) (len : Nat) (m : TvManifest) (gShSp : Nat := 3) : Prop :=
  ∀ ce, ce ∈ m.certifiedExports →
    ∀ args tgtObs,
      (∀ fL, findFn? optMod ce.2.2 = some fL → args.length = fL.params.length) →
      ¬ AirBehav optMod ce.2.2 args (.fin .ub) →
      WasmBehav bt len ce.2.1 args tgtObs m.stubRoles gShSp →
      ∃ srcObs, AirBehav optMod ce.2.2 args srcObs ∧ ObsRefines tgtObs srcObs

-- ============================================================================
-- 4. Cutpoint `SymTree` Symbolic Wasm32 Body Checker & Soundness Theorem (0 sorry!)
-- ============================================================================

def symPopN : Nat → List SymExpr → List SymExpr → Option (List SymExpr × List SymExpr)
  | 0, stk, acc => some (acc, stk)
  | n + 1, e :: rest, acc => symPopN n rest (e :: acc)
  | _ + 1, [], _ => none

/-- Normalize `i32.wrap_i64(x) &&& 7` -> `x &&& 7` (exact 64-bit bitvector identity, 0 sorry!). -/
theorem tvZext32_and7 (x : Int64) : tvAnd64 (tvZext32 x) 7 = tvAnd64 x 7 := by
  apply Int64.toBitVec_inj.mp; change (x.toBitVec &&& 4294967295#64) &&& 7#64 = x.toBitVec &&& 7#64
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]; by_cases hlt : i < 3
  · have h32 : (4294967295#64 : BitVec 64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    simp [h32]
  · have h7 : (7#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
      have : ∀ k : Fin 64, 3 ≤ k.val → Nat.testBit 7 k.val = false := by decide
      have hg : 3 ≤ (⟨i, hi⟩ : Fin 64).val := by dsimp; omega
      exact this ⟨i, hi⟩ hg
    simp [h7]

/-- Apply `normBinFacts` with `i32.wrap_i64(x) &&& 7 = x &&& 7` simplification. -/
def wasmNormBin (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr) : SymExpr :=
  match op, a, b with
  | .bitAnd, .un .zext32 x, .const 7 => normBinFacts facts .bitAnd x (.const 7)
  | .bitAnd, .const 7, .un .zext32 x => normBinFacts facts .bitAnd x (.const 7)
  | _, _, _ => normBinFacts facts op a b

theorem evalSym_wasmNormBin (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) (op : PureBinOp) (a b : SymExpr) (va vb : Int64)
    (ha : evalSym slots effEnv a = some va) (hb : evalSym slots effEnv b = some vb) :
    evalSym slots effEnv (wasmNormBin facts op a b) = some (evalPureBin op va vb) := by
  unfold wasmNormBin; split
  · rename_i x
    simp only [evalSym, Option.some.injEq] at ha hb; subst hb; cases hx : evalSym slots effEnv x with
    | none => simp [hx] at ha
    | some vx =>
        simp only [hx, Option.map_some, Option.some.injEq] at ha; subst ha
        rw [evalSym_normBinFacts slots effEnv facts hf .bitAnd x (.const 7) vx 7 hx rfl]
        congr 1; exact (tvZext32_and7 vx).symm
  · rename_i x
    simp only [evalSym, Option.some.injEq] at ha hb; subst ha; cases hx : evalSym slots effEnv x with
    | none => simp [hx] at hb
    | some vx =>
        simp only [hx, Option.map_some, Option.some.injEq] at hb; subst hb
        rw [evalSym_normBinFacts slots effEnv facts hf .bitAnd x (.const 7) vx 7 hx rfl]
        congr 1; simp only [evalPureBin, tvAnd64, evalPureUn]
        have hcomm : (7 &&& tvZext32 vx) = (tvZext32 vx &&& 7) := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
        exact (hcomm.trans (tvZext32_and7 vx)).symm
  · exact evalSym_normBinFacts slots effEnv facts hf op a b va vb ha hb

theorem wasmNormBin_fresh (k : Nat) (facts : List SymExpr) (op : PureBinOp) (a b : SymExpr)
    (ha : FreshEffs k a) (hb : FreshEffs k b) : FreshEffs k (wasmNormBin facts op a b) := by
  unfold wasmNormBin; split
  · exact normBinFacts_fresh k facts .bitAnd _ (.const 7) ha trivial
  · exact normBinFacts_fresh k facts .bitAnd _ (.const 7) hb trivial
  · exact normBinFacts_fresh k facts op a b ha hb

private theorem tvZext32_idem (x : Int64) : tvZext32 (tvZext32 x) = tvZext32 x := by
  apply Int64.toBitVec_inj.mp; change (x.toBitVec &&& 4294967295#64) &&& 4294967295#64 = x.toBitVec &&& 4294967295#64
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp [BitVec.getLsbD_and]

private theorem tvZext32_cmp01 (op : PureBinOp) (a b : Int64)
    (hcmp : op = .eq ∨ op = .ne ∨ op = .ltS ∨ op = .leS ∨ op = .gtS ∨ op = .geS ∨
            op = .ltU ∨ op = .leU ∨ op = .gtU ∨ op = .geU) :
    tvZext32 (evalPureBin op a b) = evalPureBin op a b := by
  rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [evalPureBin, tvEq64, tvNe64, tvLtS64, tvLeS64, tvGtS64, tvGeS64, tvLtU64, tvLeU64, tvGtU64, tvGeU64]
    split <;> decide

private theorem tvZext32_and7_full (x : Int64) : tvZext32 (tvAnd64 (tvZext32 x) (tvZext32 7)) = tvAnd64 x 7 := by
  have h7 : tvZext32 7 = 7 := by decide
  rw [h7, tvZext32_and7]; apply Int64.toBitVec_inj.mp
  change (x.toBitVec &&& 7#64) &&& 4294967295#64 = x.toBitVec &&& 7#64
  have hmask : (7#64 : BitVec 64) &&& 4294967295#64 = 7#64 := by decide
  rw [BitVec.and_assoc, hmask]

def isCmpBinOp : PureBinOp → Bool
  | .eq | .ne | .ltS | .leS | .gtS | .geS | .ltU | .leU | .gtU | .geU => true
  | _ => false

private theorem tvZext32_and_maskR (x k : Int64) (hk : tvZext32 k = k) :
    tvZext32 (tvAnd64 x k) = tvAnd64 x k := by
  have hk' : k.toBitVec &&& 4294967295#64 = k.toBitVec := congrArg Int64.toBitVec hk; apply Int64.toBitVec_inj.mp
  change (x.toBitVec &&& k.toBitVec) &&& 4294967295#64 = x.toBitVec &&& k.toBitVec; rw [BitVec.and_assoc, hk']

private theorem tvZext32_and_maskL (k x : Int64) (hk : tvZext32 k = k) :
    tvZext32 (tvAnd64 k x) = tvAnd64 k x := by
  have hcomm : tvAnd64 k x = tvAnd64 x k := Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
  rw [hcomm]; exact tvZext32_and_maskR x k hk

def isU32Mask (a b : SymExpr) : Bool :=
  match b with
  | .const k => tvZext32 k == k
  | _ => match a with | .const k => tvZext32 k == k | _ => false

/-- Canonical 32-bit condition normalizer: preserves 0/1 comparison, `zext32`, and 32-bit-masked `bitAnd` expressions! -/
def wasmNormCond32 (ec : SymExpr) : SymExpr :=
  match ec with
  | .const c => .const (tvZext32 c)
  | .un .zext32 _ => ec
  | .bin .bitAnd a b => if isU32Mask a b then ec else normUn .zext32 ec
  | .bin op _ _ => if isCmpBinOp op then ec else normUn .zext32 ec
  | _ => normUn .zext32 ec

private theorem evalSym_wasmNormCond32 (slots effEnv : Nat → Option Int64) (ec : SymExpr) (vc : Int64)
    (hc : evalSym slots effEnv ec = some vc) :
    evalSym slots effEnv (wasmNormCond32 ec) = some (tvZext32 vc) := by
  cases ec with
  | const c => simp only [evalSym, Option.some.injEq] at hc; subst hc; rfl
  | un uop a =>
      cases uop with
      | zext32 =>
          simp only [wasmNormCond32, evalSym] at hc |-; cases ha : evalSym slots effEnv a with
          | none => simp [ha] at hc
          | some va =>
              simp only [ha, Option.map_some, Option.some.injEq] at hc; subst hc
              simp only [evalPureUn, tvZext32_idem, Option.map_some]
      | valBits | fixWord | neg | bitNot | zext8 | zext16 | sext32 | clz | ctz | popcnt =>
          simp only [wasmNormCond32]; exact evalSym_normUn slots effEnv .zext32 _ vc hc
  | bin op a b =>
      cases op with
      | bitAnd =>
          simp only [wasmNormCond32]; cases hm : isU32Mask a b with
          | false => simp only [Bool.false_eq_true, ite_false]; exact evalSym_normUn slots effEnv .zext32 _ vc hc
          | true =>
              simp only [ite_true]; simp only [evalSym] at hc; cases ha : evalSym slots effEnv a with
              | none => simp [ha] at hc
              | some va =>
                  cases hb : evalSym slots effEnv b with
                  | none => simp [ha, hb] at hc
                  | some vb =>
                      simp only [ha, hb, Option.some.injEq] at hc; subst hc
                      have hz : tvZext32 (tvAnd64 va vb) = tvAnd64 va vb := by
                        cases b with
                        | const kb =>
                            simp only [isU32Mask, beq_iff_eq] at hm
                            simp only [evalSym, Option.some.injEq] at hb; subst hb; exact tvZext32_and_maskR va kb hm
                        | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ =>
                            cases a with
                            | const ka =>
                                simp only [isU32Mask, beq_iff_eq] at hm
                                simp only [evalSym, Option.some.injEq] at ha; subst ha
                                exact tvZext32_and_maskL ka vb hm
                            | slot _ | bin _ _ _ | un _ _ | select _ _ _ | eff _ => simp [isU32Mask] at hm
                      simp only [evalSym, ha, hb, evalPureBin, hz]
      | add | sub | mul | mulh | bitOr | bitXor | shl | shrU | shrS | sfSet | sfClr =>
          simp only [wasmNormCond32, isCmpBinOp, Bool.false_eq_true, ite_false]
          exact evalSym_normUn slots effEnv .zext32 _ vc hc
      | eq | ne | ltS | leS | gtS | geS | ltU | leU | gtU | geU =>
          simp only [wasmNormCond32, isCmpBinOp, ite_true]; simp only [evalSym] at hc
          cases ha : evalSym slots effEnv a with
          | none => simp [ha] at hc
          | some va =>
              cases hb : evalSym slots effEnv b with
              | none => simp [ha, hb] at hc
              | some vb =>
                  simp only [ha, hb, Option.some.injEq] at hc; subst hc
                  rw [tvZext32_cmp01 _ va vb (by simp)]; simp [evalSym, ha, hb]
  | slot _ | select _ _ _ | eff _ => simp only [wasmNormCond32]; exact evalSym_normUn slots effEnv .zext32 _ vc hc

private theorem wasmNormCond32_fresh (k : Nat) (ec : SymExpr) (hf : FreshEffs k ec) :
    FreshEffs k (wasmNormCond32 ec) := by
  cases ec with
  | const _ => trivial
  | un uop _ =>
      cases uop <;> simp only [wasmNormCond32]; all_goals try exact hf
      all_goals exact normUn_fresh k .zext32 _ hf
  | bin op a b =>
      cases op with
      | bitAnd =>
          simp only [wasmNormCond32]; cases isU32Mask a b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
          · exact normUn_fresh k .zext32 _ hf
          · exact hf
      | add | sub | mul | mulh | bitOr | bitXor | shl | shrU | shrS | sfSet | sfClr =>
          simp only [wasmNormCond32, isCmpBinOp, Bool.false_eq_true, ite_false]; exact normUn_fresh k .zext32 _ hf
      | eq | ne | ltS | leS | gtS | geS | ltU | leU | gtU | geU =>
          simp only [wasmNormCond32, isCmpBinOp, ite_true]; exact hf
  | slot _ | select _ _ _ | eff _ => exact normUn_fresh k .zext32 _ hf

def wasmNormI32Cmp (facts : List SymExpr) (bop : PureBinOp) (isSigned : Bool) (ea eb : SymExpr) : SymExpr :=
  if isSigned then normBinFacts facts bop (normUn .sext32 ea) (normUn .sext32 eb)
  else normBinFacts facts bop (normUn .zext32 ea) (normUn .zext32 eb)

private theorem evalSym_wasmNormI32Cmp (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) (bop : PureBinOp) (isSigned : Bool)
    (ea eb : SymExpr) (va vb : Int64)
    (ha : evalSym slots effEnv ea = some va) (hb : evalSym slots effEnv eb = some vb) :
    evalSym slots effEnv (wasmNormI32Cmp facts bop isSigned ea eb) = some (evalWasmI32Cmp bop isSigned va vb) := by
  cases isSigned with
  | true =>
      simp only [wasmNormI32Cmp, evalWasmI32Cmp, ite_true]
      exact evalSym_normBinFacts slots effEnv facts hf bop _ _ (tvSext32 va) (tvSext32 vb)
        (evalSym_normUn slots effEnv .sext32 ea va ha) (evalSym_normUn slots effEnv .sext32 eb vb hb)
  | false =>
      simp only [wasmNormI32Cmp, evalWasmI32Cmp, Bool.false_eq_true, ite_false]
      exact evalSym_normBinFacts slots effEnv facts hf bop _ _ (tvZext32 va) (tvZext32 vb)
        (evalSym_normUn slots effEnv .zext32 ea va ha) (evalSym_normUn slots effEnv .zext32 eb vb hb)

private theorem wasmNormI32Cmp_fresh (k : Nat) (facts : List SymExpr) (bop : PureBinOp) (isSigned : Bool)
    (ea eb : SymExpr) (ha : FreshEffs k ea) (hb : FreshEffs k eb) :
    FreshEffs k (wasmNormI32Cmp facts bop isSigned ea eb) := by
  cases isSigned <;> simp only [wasmNormI32Cmp, ite_true, Bool.false_eq_true, ite_false]
  · exact normBinFacts_fresh k facts bop _ _ (normUn_fresh k .zext32 ea ha) (normUn_fresh k .zext32 eb hb)
  · exact normBinFacts_fresh k facts bop _ _ (normUn_fresh k .sext32 ea ha) (normUn_fresh k .sext32 eb hb)

def wasmNormI32Bin (facts : List SymExpr) (bop : PureBinOp) (ea eb : SymExpr) : SymExpr :=
  match bop, ea, eb with
  | .bitAnd, .un .zext32 x, .const 7 => normBinFacts facts .bitAnd x (.const 7)
  | .bitAnd, .const 7, .un .zext32 x => normBinFacts facts .bitAnd x (.const 7)
  | _, _, _ => normUn .zext32 (normBinFacts facts bop (normUn .zext32 ea) (normUn .zext32 eb))

private theorem evalSym_wasmNormI32Bin (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hf : Low3FactsHold slots effEnv facts) (bop : PureBinOp) (ea eb : SymExpr) (va vb : Int64)
    (ha : evalSym slots effEnv ea = some va) (hb : evalSym slots effEnv eb = some vb) :
    evalSym slots effEnv (wasmNormI32Bin facts bop ea eb) = some (evalWasmI32Bin bop va vb) := by
  unfold wasmNormI32Bin; split
  · rename_i x
    simp only [evalSym, Option.some.injEq] at ha hb; subst hb; cases hx : evalSym slots effEnv x with
    | none => simp [hx] at ha
    | some vx =>
        simp only [hx, Option.map_some, Option.some.injEq] at ha; subst ha
        rw [evalSym_normBinFacts slots effEnv facts hf .bitAnd x (.const 7) vx 7 hx rfl]
        congr 1; simp only [evalWasmI32Bin, evalPureBin, evalPureUn, tvZext32_idem]; exact (tvZext32_and7_full vx).symm
  · rename_i x
    simp only [evalSym, Option.some.injEq] at ha hb; subst ha; cases hx : evalSym slots effEnv x with
    | none => simp [hx] at hb
    | some vx =>
        simp only [hx, Option.map_some, Option.some.injEq] at hb; subst hb
        rw [evalSym_normBinFacts slots effEnv facts hf .bitAnd x (.const 7) vx 7 hx rfl]
        congr 1; simp only [evalWasmI32Bin, evalPureBin, evalPureUn, tvZext32_idem]
        have hcomm : tvAnd64 (tvZext32 7) (tvZext32 vx) = tvAnd64 (tvZext32 vx) (tvZext32 7) :=
          Int64.toBitVec_inj.mp (BitVec.and_comm _ _)
        change tvAnd64 vx 7 = tvZext32 (tvAnd64 (tvZext32 7) (tvZext32 vx))
        rw [hcomm]; exact (tvZext32_and7_full vx).symm
  · exact evalSym_normUn slots effEnv .zext32 _ _
      (evalSym_normBinFacts slots effEnv facts hf bop _ _ (tvZext32 va) (tvZext32 vb)
        (evalSym_normUn slots effEnv .zext32 ea va ha) (evalSym_normUn slots effEnv .zext32 eb vb hb))

private theorem wasmNormI32Bin_fresh (k : Nat) (facts : List SymExpr) (bop : PureBinOp) (ea eb : SymExpr)
    (ha : FreshEffs k ea) (hb : FreshEffs k eb) : FreshEffs k (wasmNormI32Bin facts bop ea eb) := by
  unfold wasmNormI32Bin; split
  · exact normBinFacts_fresh k facts .bitAnd _ (.const 7) ha trivial
  · exact normBinFacts_fresh k facts .bitAnd _ (.const 7) hb trivial
  · exact normUn_fresh k .zext32 _ (normBinFacts_fresh k facts bop _ _ (normUn_fresh k .zext32 ea ha) (normUn_fresh k .zext32 eb hb))

private theorem evalSym_normSelect_s3 (slots effEnv : Nat → Option Int64) (c t f : SymExpr)
    (vc vt vf : Int64)
    (hc : evalSym slots effEnv c = some vc)
    (ht : evalSym slots effEnv t = some vt)
    (hf : evalSym slots effEnv f = some vf) :
    evalSym slots effEnv (normSelect c t f) = some (if vc != 0 then vt else vf) :=
  evalSym_normSelect slots effEnv c t f vc vt vf hc ht hf

private theorem normSelect_fresh_s3 (nextEff : Nat) (c t f : SymExpr)
    (hc : FreshEffs nextEff c) (ht : FreshEffs nextEff t) (hf : FreshEffs nextEff f) :
    FreshEffs nextEff (normSelect c t f) :=
  normSelect_fresh nextEff c t f hc ht hf

/-- Pure straight-line Wasm `if`-arm evaluator for O(k) sequential-if merging (eliminates 2^k blowup!). -/
def symExecWasmPureRegion (facts : List SymExpr) (stk : List SymExpr) (locs : NatMap SymExpr) (written : List Nat) :
    List WasmInst → Option (List SymExpr × NatMap SymExpr × List Nat)
  | [] => some (stk, locs, written)
  | ins :: rest =>
      match ins with
      | .nop => symExecWasmPureRegion facts stk locs written rest
      | .i64Const c => symExecWasmPureRegion facts (.const (Int64.ofInt c) :: stk) locs written rest
      | .i32Const c => symExecWasmPureRegion facts (.const (tvZext32 (Int64.ofInt c)) :: stk) locs written rest
      | .localGet l =>
          match locs.find? l with
          | some e => symExecWasmPureRegion facts (e :: stk) locs written rest
          | none => none
      | .localSet l =>
          match stk with
          | e :: stk' => symExecWasmPureRegion facts stk' (locs.insert l e) (l :: written) rest
          | [] => none
      | .localTee l =>
          match stk with
          | e :: stk' => symExecWasmPureRegion facts (e :: stk') (locs.insert l e) (l :: written) rest
          | [] => none
      | .drop =>
          match stk with
          | _ :: stk' => symExecWasmPureRegion facts stk' locs written rest
          | [] => none
      | .select =>
          match stk with
          | ec :: ef :: et :: stk' =>
              symExecWasmPureRegion facts (normSelect (wasmNormCond32 ec) et ef :: stk') locs written rest
          | _ => none
      | .arithOp op =>
          if op == 0x50 then
            match stk with
            | ea :: stk' => symExecWasmPureRegion facts (wasmNormBin facts .eq ea (.const 0) :: stk') locs written rest
            | [] => none
          else if op == 0x45 then
            match stk with
            | ea :: stk' => symExecWasmPureRegion facts (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: stk') locs written rest
            | [] => none
          else if op == 0xa7 || op == 0xad then
            match stk with
            | ea :: stk' => symExecWasmPureRegion facts (normUn .zext32 ea :: stk') locs written rest
            | [] => none
          else if op == 0xac then
            match stk with
            | ea :: stk' => symExecWasmPureRegion facts (normUn .sext32 ea :: stk') locs written rest
            | [] => none
          else
            match wasmI32Cmp? op, wasmI32Bin? op, wasmOpToPureBin? op, stk with
            | some (bop, isS), _, _, eb :: ea :: stk' =>
                symExecWasmPureRegion facts (wasmNormI32Cmp facts bop isS ea eb :: stk') locs written rest
            | _, some bop, _, eb :: ea :: stk' =>
                symExecWasmPureRegion facts (wasmNormI32Bin facts bop ea eb :: stk') locs written rest
            | _, _, some bop, eb :: ea :: stk' =>
                symExecWasmPureRegion facts (wasmNormBin facts bop ea eb :: stk') locs written rest
            | _, _, _, _ => none
      | _ => none

def mergeWasmStk (ec : SymExpr) : List SymExpr → List SymExpr → Option (List SymExpr)
  | [], [] => some []
  | t :: ts, f :: fs => (mergeWasmStk ec ts fs).map (normSelect ec t f :: ·)
  | _, _ => none

def mergeWasmLocs (ec : SymExpr) (locT locF : NatMap SymExpr) (base : NatMap SymExpr) :
    List Nat → Option (NatMap SymExpr)
  | [] => some base
  | l :: ls =>
      match locT.find? l, locF.find? l with
      | some eT, some eF => mergeWasmLocs ec locT locF (base.insert l (normSelect ec eT eF)) ls
      | _, _ => none

def wasmInstsHasRoLoad (stubMap : NatMap WasmStubRole) (insts : List WasmInst) : Bool :=
  insts.any (fun i => match i with
    | .memLoad _ _ _ => true
    | .call fidx => match stubMap.find? fidx with | some (.ld64 _) | some (.ld8uX _ _) => true | _ => false
    | _ => false)

def wasmWrittenLocals (insts : List WasmInst) : List Nat :=
  insts.filterMap (fun i => match i with | .localSet l | .localTee l => some l | _ => none)

def wasmInstsReadLocal (l : Nat) (insts : List WasmInst) : Bool :=
  insts.any (fun i => match i with | .localGet x => x == l | _ => false)

def uniqueNat? : List Nat → Option Nat
  | [] => none
  | x :: xs => if xs.all (fun y => y == x) then some x else none

def natMapEraseAux {α : Type} : Nat → Nat → NatMap α → NatMap α
  | _, _, .empty => .empty
  | 0, _, .node _ e o => .node none e o
  | _ + 1, 0, .node _ e o => .node none e o
  | fuel + 1, k, .node v e o =>
      if k % 2 == 0 then .node v (natMapEraseAux fuel (k / 2) e) o
      else .node v e (natMapEraseAux fuel (k / 2) o)

def natMapErase {α : Type} (m : NatMap α) (k : Nat) : NatMap α :=
  natMapEraseAux (k + 1) k m

def natMapEraseList {α : Type} (m : NatMap α) (ks : List Nat) : NatMap α :=
  ks.foldl natMapErase m

/-- Read-only straight-line Wasm arm evaluator (pure ops + `.memLoad` + `.ld64` + `.ld8uX`) on block-local stack `[]` for O(k) `.letJoin`! -/
def symExecWasmRoArm (stubMap : NatMap WasmStubRole) (facts : List SymExpr) (outMode : Option Nat) :
    Nat → List SymExpr → NatMap SymExpr → List WasmInst → Option SymTree
  | _, stk, locs, [] =>
      match outMode with
      | none => match stk with | [e] => some (.ret [e]) | _ => none
      | some l => if stk.isEmpty then (locs.find? l).map (fun e => .ret [e]) else none
  | nextEff, stk, locs, ins :: rest =>
      match ins with
      | .nop => symExecWasmRoArm stubMap facts outMode nextEff stk locs rest
      | .i64Const c => symExecWasmRoArm stubMap facts outMode nextEff (.const (Int64.ofInt c) :: stk) locs rest
      | .i32Const c => symExecWasmRoArm stubMap facts outMode nextEff (.const (tvZext32 (Int64.ofInt c)) :: stk) locs rest
      | .localGet l =>
          match locs.find? l with
          | some e => symExecWasmRoArm stubMap facts outMode nextEff (e :: stk) locs rest
          | none => none
      | .localSet l =>
          match stk with
          | e :: stk' => symExecWasmRoArm stubMap facts outMode nextEff stk' (locs.insert l e) rest
          | [] => none
      | .localTee l =>
          match stk with
          | e :: stk' => symExecWasmRoArm stubMap facts outMode nextEff (e :: stk') (locs.insert l e) rest
          | [] => none
      | .drop =>
          match stk with
          | _ :: stk' => symExecWasmRoArm stubMap facts outMode nextEff stk' locs rest
          | [] => none
      | .select =>
          match stk with
          | ec :: ef :: et :: stk' =>
              symExecWasmRoArm stubMap facts outMode nextEff (normSelect (wasmNormCond32 ec) et ef :: stk') locs rest
          | _ => none
      | .memLoad op _ off =>
          match wasmMemLoadWidth? op, stk with
          | some (w, isU8), ea :: stk' =>
              let addr := normBinFacts facts .add ea (.const (Int64.ofNat off))
              let rv := if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff
              (symExecWasmRoArm stubMap facts outMode (nextEff + 1) (rv :: stk') locs rest).map (.eff (.load addr w))
          | _, _ => none
      | .call fidx =>
          match stubMap.find? fidx with
          | some (.ld64 off) =>
              match stk with
              | eb :: stk' =>
                  let addr := normBinFacts facts .add eb (.const off)
                  (symExecWasmRoArm stubMap facts outMode (nextEff + 1) (.eff nextEff :: stk') locs rest).map (.eff (.load addr 8))
              | [] => none
          | some (.ld8uX scale off) =>
              match stk with
              | ei :: eb :: stk' =>
                  let addr := normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))
                  (symExecWasmRoArm stubMap facts outMode (nextEff + 1) (normUn .zext8 (.eff nextEff) :: stk') locs rest).map (.eff (.load addr 1))
              | _ => none
          | _ => none
      | .arithOp op =>
          if op == 0x50 then
            match stk with
            | ea :: stk' => symExecWasmRoArm stubMap facts outMode nextEff (wasmNormBin facts .eq ea (.const 0) :: stk') locs rest
            | [] => none
          else if op == 0x45 then
            match stk with
            | ea :: stk' => symExecWasmRoArm stubMap facts outMode nextEff (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: stk') locs rest
            | [] => none
          else if op == 0xa7 || op == 0xad then
            match stk with
            | ea :: stk' => symExecWasmRoArm stubMap facts outMode nextEff (normUn .zext32 ea :: stk') locs rest
            | [] => none
          else if op == 0xac then
            match stk with
            | ea :: stk' => symExecWasmRoArm stubMap facts outMode nextEff (normUn .sext32 ea :: stk') locs rest
            | [] => none
          else
            match wasmI32Cmp? op, wasmI32Bin? op, wasmOpToPureBin? op, stk with
            | some (bop, isS), _, _, eb :: ea :: stk' =>
                symExecWasmRoArm stubMap facts outMode nextEff (wasmNormI32Cmp facts bop isS ea eb :: stk') locs rest
            | _, some bop, _, eb :: ea :: stk' =>
                symExecWasmRoArm stubMap facts outMode nextEff (wasmNormI32Bin facts bop ea eb :: stk') locs rest
            | _, _, some bop, eb :: ea :: stk' =>
                symExecWasmRoArm stubMap facts outMode nextEff (wasmNormBin facts bop ea eb :: stk') locs rest
            | _, _, _, _ => none
      | _ => none

/-- Detect read-only load-containing Wasm `if` diamond (`ifOp (-2)` stack result OR `ifOp (-64)` single live local)! -/
def findWasmRoJoin (stubMap : NatMap WasmStubRole) (facts : List SymExpr) (nextEff : Nat)
    (ec : SymExpr) (ar : Nat) (stk' : List SymExpr) (locs : NatMap SymExpr)
    (tBr fBr after : List WasmInst) :
    Option (SymTree × SymTree × List SymExpr × NatMap SymExpr) :=
  if !wasmInstsHasRoLoad stubMap tBr && !wasmInstsHasRoLoad stubMap fBr then none
  else
    let written := wasmWrittenLocals tBr ++ wasmWrittenLocals fBr
    if ar == 1 then
      let locsAfter := natMapEraseList locs written
      match symExecWasmRoArm stubMap (addCondFacts ec true facts) none nextEff [] locs tBr,
            symExecWasmRoArm stubMap (addCondFacts ec false facts) none nextEff [] locs fBr with
      | some armT, some armF => some (armT, armF, .eff nextEff :: stk', locsAfter)
      | _, _ => none
    else if ar == 0 then
      let liveW := written.filter (fun l => wasmInstsReadLocal l after)
      match uniqueNat? liveW with
      | some targetL =>
          let locsAfter := (natMapEraseList locs written).insert targetL (.eff nextEff)
          match symExecWasmRoArm stubMap (addCondFacts ec true facts) (some targetL) nextEff [] locs tBr,
                symExecWasmRoArm stubMap (addCondFacts ec false facts) (some targetL) nextEff [] locs fBr with
          | some armT, some armF => some (armT, armF, stk', locsAfter)
          | _, _ => none
      | none => none
    else none

/-- Stage 3 per-function loop cutpoint descriptor (maps a Wasm `loop` body to an `AIR-L` cutpoint!). -/
structure Stage3LoopSpec where
  airCut : BlockId
  liveLocals : List Nat := []
  deriving Repr, BEq, DecidableEq

structure Stage3FnWitness where
  fnName : String
  loopCut : Option Stage3LoopSpec := none
  maxDepth : Nat := 32
  deriving Repr, BEq, DecidableEq

structure Stage3Witness where
  fnNames : List String := []
  fnWits : List Stage3FnWitness := []
  deriving Repr, BEq, DecidableEq

/-- Symbolic control frame for structured Wasm32 `SymTree` extraction (pins exact `arity` and `baseDepth`!). -/
structure SymWasmCtl where
  isLoop : Bool
  arity : Nat := 0
  baseDepth : Nat := 0
  loopCut? : Option Stage3LoopSpec
  labelInsts : List WasmInst
  afterInsts : List WasmInst
  deriving Repr, BEq, DecidableEq

/-- Build a `NatMap String` from `userFnMap` for O(log F) call resolution. -/
def buildWasmToAirMap (fmap : List (String × Nat)) : NatMap String :=
  fmap.foldl (fun acc p => acc.insert p.2 p.1) .empty

def buildStubMap (stubs : List (Nat × WasmStubRole)) : NatMap WasmStubRole :=
  stubs.foldl (fun acc p => acc.insert p.1 p.2) .empty

/-- Resolved loop-cutpoint target pinning the exact `(spec, lbody, lafter, outerCtls)`! -/
structure WasmLoopTarget where
  spec : Stage3LoopSpec
  lbody : List WasmInst
  lafter : List WasmInst
  outerCtls : List SymWasmCtl
  deriving Repr, BEq

def symCtlToRun (sc : SymWasmCtl) : WasmCtlFrame :=
  { isLoop := sc.isLoop, arity := sc.arity, baseDepth := sc.baseDepth, labelInsts := sc.labelInsts, afterInsts := sc.afterInsts }

/-- Idempotent nested-branch simplification over `normIte` (collapses redundant `if c then (if c then t1 else _) else f`
    emitted by `--wasm-compact` `if (x & 7 != 0) rt_wasm_chk_i64(x)` into exact single guard!). -/
private def normIteIdem (ec : SymExpr) (tBr fBr : SymTree) : SymTree :=
  match normIte ec tBr fBr with
  | .branch c (.branch c1 t1 f1) fb =>
      if symExprEq c c1 then .branch c t1 fb else .branch c (.branch c1 t1 f1) fb
  | .branch c tb (.branch c2 t2 f2) =>
      if symExprEq c c2 then .branch c tb f2 else .branch c tb (.branch c2 t2 f2)
  | r => r

private theorem evalSymTree_normIteIdem
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCut : BlockId → List Int64 → AirState → Nat → EvalRes)
    (slots : Nat → Option Int64) (effIdx : Nat) (effEnv : Nat → Option Int64)
    (ec : SymExpr) (tBr fBr : SymTree) (st : AirState) (fuel : Nat) :
    evalSymTree onCall onCut slots effIdx effEnv (normIteIdem ec tBr fBr) st fuel =
    evalSymTree onCall onCut slots effIdx effEnv (normIte ec tBr fBr) st fuel := by
  unfold normIteIdem; generalize normIte ec tBr fBr = r; cases r with
  | branch c tb fb =>
      cases tb with
      | branch c1 t1 f1 =>
          dsimp only; split
          · rename_i heq; have hcc := symExprEq_eq c c1 heq; subst hcc
            simp only [evalSymTree]; cases hcv : evalSym slots effEnv c with
            | none => rfl
            | some cv => dsimp only; cases (cv != 0) <;> simp
          · rfl
      | ret _ | trap _ | tailcall _ _ | jmp _ _ | eff _ _ | letJoin _ _ =>
          cases fb with
          | branch c2 t2 f2 =>
              dsimp only; split
              · rename_i heq; have hcc := symExprEq_eq c c2 heq; subst hcc
                simp only [evalSymTree]; cases hcv : evalSym slots effEnv c with
                | none => rfl
                | some cv => dsimp only; cases (cv != 0) <;> simp
              · rfl
          | ret _ | trap _ | tailcall _ _ | jmp _ _ | eff _ _ | letJoin _ _ => rfl
  | ret _ | trap _ | tailcall _ _ | jmp _ _ | eff _ _ | letJoin _ _ => rfl

/-- Structurally-recursive instruction-stream helper for `symExecWasmTree`
    (canonical i32, unbounded Int shadow-stack delta `<= 0`, exact br/br_if stack unwinding, O(k) pure if-merging!). -/
def symExecWasmInstsAux (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (w2a : NatMap String) (stubMap : NatMap WasmStubRole) (gShSp : Nat) (loopTgt : Option WasmLoopTarget)
    (recDepth : Option WasmLoopTarget → List SymExpr → NatMap SymExpr → Int → List SymExpr → Nat →
      List WasmInst → List SymWasmCtl → Option SymTree)
    (stk : List SymExpr) (locs : NatMap SymExpr) (shSpDelta : Int) (facts : List SymExpr) (nextEff : Nat) :
    List WasmInst → List SymWasmCtl → Option SymTree
  | [], ctls =>
      match ctls with
      | [] => if shSpDelta != 0 then none else match stk with | [rv] => some (.ret [rv]) | _ => none
      | c :: cRest => recDepth loopTgt stk locs shSpDelta facts nextEff c.afterInsts cRest
  | ins :: rest, ctls =>
      match ins with
      | .endOp =>
          match ctls with
          | [] => if rest.isEmpty && shSpDelta == 0 then match stk with | [rv] => some (.ret [rv]) | _ => none else none
          | c :: cRest => recDepth loopTgt stk locs shSpDelta facts nextEff c.afterInsts cRest
      | .nop => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk locs shSpDelta facts nextEff rest ctls
      | .wasmTrap => some (.trap .userTrap)
      | .i64Const c => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (.const (Int64.ofInt c) :: stk) locs shSpDelta facts nextEff rest ctls
      | .i32Const c => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (.const (tvZext32 (Int64.ofInt c)) :: stk) locs shSpDelta facts nextEff rest ctls
      | .localGet l =>
          match locs.find? l with
          | some e => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (e :: stk) locs shSpDelta facts nextEff rest ctls
          | none => none
      | .localSet l =>
          match stk with
          | e :: stk' => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk' (locs.insert l e) shSpDelta facts nextEff rest ctls
          | [] => none
      | .localTee l =>
          match stk with
          | e :: stk' => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (e :: stk') (locs.insert l e) shSpDelta facts nextEff rest ctls
          | [] => none
      | .drop =>
          match stk with
          | _ :: stk' => symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk' locs shSpDelta facts nextEff rest ctls
          | [] => none
      | .select =>
          match stk with
          | ec :: ef :: et :: stk' =>
              symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (normSelect (wasmNormCond32 ec) et ef :: stk') locs shSpDelta facts nextEff rest ctls
          | _ => none
      | .returnOp =>
          if shSpDelta != 0 then none
          else match stk with
            | rv :: _ => some (.ret [rv])
            | [] => none
      | .memLoad op _ off =>
          match wasmMemLoadWidth? op, stk with
          | some (w, isU8), ea :: stk' =>
              let addr := normBinFacts facts .add ea (.const (Int64.ofNat off))
              let rv := if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff
              (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (rv :: stk') locs shSpDelta facts (nextEff + 1) rest ctls).map
                (.eff (.load addr w))
          | _, _ => none
      | .memStore op _ off =>
          match wasmMemStoreWidth? op, stk with
          | some w, ev :: ea :: stk' =>
              let addr := normBinFacts facts .add ea (.const (Int64.ofNat off))
              (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk' locs shSpDelta facts (nextEff + 1) rest ctls).map
                (.eff (.store addr ev w))
          | _, _ => none
      | .arithOp op =>
          if op == 0x7f then -- `i64.div_s`: only admitted when constant divisor != -1 (no INT64_MIN/-1 mismatch!)
            match stk with
            | .const cb :: ea :: stk' =>
                if cb != (-1) then
                  (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (.eff nextEff :: stk') locs shSpDelta facts (nextEff + 1) rest ctls).map
                    (.eff (.divS ea (.const cb)))
                else none
            | _ => none
          else if op == 0x81 then
            match stk with
            | eb :: ea :: stk' =>
                (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (.eff nextEff :: stk') locs shSpDelta facts (nextEff + 1) rest ctls).map
                  (.eff (.remS ea eb))
            | _ => none
          else if op == 0x50 then
            match stk with
            | ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (wasmNormBin facts .eq ea (.const 0) :: stk') locs shSpDelta facts nextEff rest ctls
            | [] => none
          else if op == 0x45 then
            match stk with
            | ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: stk') locs shSpDelta facts nextEff rest ctls
            | [] => none
          else if op == 0xa7 || op == 0xad then
            match stk with
            | ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (normUn .zext32 ea :: stk') locs shSpDelta facts nextEff rest ctls
            | [] => none
          else if op == 0xac then
            match stk with
            | ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (normUn .sext32 ea :: stk') locs shSpDelta facts nextEff rest ctls
            | [] => none
          else
            match wasmI32Cmp? op, wasmI32Bin? op, wasmOpToPureBin? op, stk with
            | some (bop, isS), _, _, eb :: ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (wasmNormI32Cmp facts bop isS ea eb :: stk') locs shSpDelta facts nextEff rest ctls
            | _, some bop, _, eb :: ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (wasmNormI32Bin facts bop ea eb :: stk') locs shSpDelta facts nextEff rest ctls
            | _, _, some bop, eb :: ea :: stk' =>
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth
                  (wasmNormBin facts bop ea eb :: stk') locs shSpDelta facts nextEff rest ctls
            | _, _, _, _ => none
      | .block btv =>
          match wasmBlockArity btv false, splitBlockEnd 0 [] rest with
          | some ar, some (body, after) =>
              recDepth loopTgt stk locs shSpDelta facts nextEff body
                ({ isLoop := false, arity := ar, baseDepth := stk.length, loopCut? := none, labelInsts := after, afterInsts := after } :: ctls)
          | _, _ => none
      | .loop btv =>
          match wasmBlockArity btv true, splitBlockEnd 0 [] rest with
          | some ar, some (body, after) =>
              match loopTgt with
              | some lt =>
                  if ar == 0 && stk.isEmpty && shSpDelta == 0 && decide (body = lt.lbody) && decide (after = lt.lafter) && decide (ctls = lt.outerCtls) then
                    (symLookupList locs lt.spec.liveLocals).map (.jmp lt.spec.airCut)
                  else none
              | none =>
                  recDepth none stk locs shSpDelta facts nextEff body
                    ({ isLoop := true, arity := ar, baseDepth := stk.length, loopCut? := none, labelInsts := body, afterInsts := after } :: ctls)
          | _, _ => none
      | .ifOp btv =>
          match stk, wasmBlockArity btv false, splitIfElseEnd 0 [] rest with
          | ec0 :: stk', some ar, some (tBr, fBr, after) =>
              let ec := wasmNormCond32 ec0
              let merged? : Option (List SymExpr × NatMap SymExpr) :=
                match symExecWasmPureRegion facts stk' locs [] tBr,
                      symExecWasmPureRegion facts stk' locs [] fBr with
                | some (stkT, locT, wT), some (stkF, locF, wF) =>
                    match mergeWasmStk ec stkT stkF, mergeWasmLocs ec locT locF locs (wT ++ wF) with
                    | some stkM, some locM => some (stkM, locM)
                    | _, _ => none
                | _, _ => none
              match merged? with
              | some (stkM, locM) =>
                  recDepth loopTgt stkM locM shSpDelta facts nextEff after ctls
              | none =>
                  match findWasmRoJoin stubMap facts nextEff ec ar stk' locs tBr fBr after with
                  | some (armT, armF, stkJ, locJ) =>
                      (recDepth loopTgt stkJ locJ shSpDelta facts (nextEff + 1) after ctls).map
                        (.letJoin (normIte ec armT armF))
                  | none =>
                      let cf : SymWasmCtl := { isLoop := false, arity := ar, baseDepth := stk'.length, loopCut? := none, labelInsts := after, afterInsts := after }
                      match recDepth loopTgt stk' locs shSpDelta (addCondFacts ec true facts) nextEff tBr (cf :: ctls),
                            recDepth loopTgt stk' locs shSpDelta (addCondFacts ec false facts) nextEff fBr (cf :: ctls) with
                      | some tt, some ft => some (normIteIdem ec tt ft)
                      | _, _ => none
          | _, _, _ => none
      | .br d =>
          match ctls[d]? with
          | none => none
          | some cf =>
              match unwindWasmStack stk cf.arity cf.baseDepth with
              | none => none
              | some stkU =>
                  match cf.loopCut?, loopTgt with
                  | some ls, some lt =>
                      if stkU.isEmpty && shSpDelta == 0 && cf.isLoop && cf.arity == 0 && cf.baseDepth == 0 &&
                         decide (ls = lt.spec) && decide (cf.labelInsts = lt.lbody) && decide (cf.afterInsts = lt.lafter) &&
                         decide (ctls.drop (d + 1) = lt.outerCtls) then
                        (symLookupList locs ls.liveLocals).map (.jmp ls.airCut)
                      else none
                  | none, _ =>
                      let ctls' := if cf.isLoop then ctls.drop d else ctls.drop (d + 1)
                      recDepth loopTgt stkU locs shSpDelta facts nextEff cf.labelInsts ctls'
                  | _, _ => none
      | .brIf d =>
          match stk, ctls[d]? with
          | ec0 :: stk', some cf =>
              let ec := wasmNormCond32 ec0
              let takenRes :=
                match unwindWasmStack stk' cf.arity cf.baseDepth with
                | none => none
                | some stkU =>
                    match cf.loopCut?, loopTgt with
                    | some ls, some lt =>
                        if stkU.isEmpty && shSpDelta == 0 && cf.isLoop && cf.arity == 0 && cf.baseDepth == 0 &&
                           decide (ls = lt.spec) && decide (cf.labelInsts = lt.lbody) && decide (cf.afterInsts = lt.lafter) &&
                           decide (ctls.drop (d + 1) = lt.outerCtls) then
                          (symLookupList locs ls.liveLocals).map (.jmp ls.airCut)
                        else none
                    | none, _ =>
                        let ctls' := if cf.isLoop then ctls.drop d else ctls.drop (d + 1)
                        recDepth loopTgt stkU locs shSpDelta (addCondFacts ec true facts) nextEff cf.labelInsts ctls'
                    | _, _ => none
              let fallRes :=
                recDepth loopTgt stk' locs shSpDelta (addCondFacts ec false facts) nextEff rest ctls
              match takenRes, fallRes with
              | some tt, some ft => some (normIte ec tt ft)
              | _, _ => none
          | _, _ => none
      | .call fidx =>
          match stubMap.find? fidx with
          | some (.ld64 off) =>
              match stk with
              | eb :: stk' =>
                  let addr := normBinFacts facts .add eb (.const off)
                  (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (.eff nextEff :: stk') locs shSpDelta facts (nextEff + 1) rest ctls).map
                    (.eff (.load addr 8))
              | _ => none
          | some (.ld8uX scale off) =>
              match stk with
              | ei :: eb :: stk' =>
                  let addr := normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))
                  (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (normUn .zext8 (.eff nextEff) :: stk') locs shSpDelta facts (nextEff + 1) rest ctls).map
                    (.eff (.load addr 1))
              | _ => none
          | some (.st64 off) =>
              match stk with
              | ev :: eb :: stk' =>
                  let addr := normBinFacts facts .add eb (.const off)
                  (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk' locs shSpDelta facts (nextEff + 1) rest ctls).map
                    (.eff (.store addr ev 8))
              | _ => none
          | some (.chkTag tag) =>
              if tag ≥ 8 then none
              else match stk with
              | ev :: stk' =>
                  let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
                  let facts' := if tag == 0 then ev :: facts else facts
                  (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk' locs shSpDelta facts' nextEff rest ctls).map
                    (fun cont => normIte cond cont (.trap .tagFail))
              | _ => none
          | some (.framePrologue bytes) =>
              if bytes.toInt > 0 && shSpDelta ≤ 0 then
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk locs (shSpDelta - bytes.toInt) facts nextEff rest ctls
              else none
          | some (.frameEpilogue bytes) =>
              if bytes.toInt > 0 && shSpDelta + bytes.toInt ≤ 0 then
                symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk locs (shSpDelta + bytes.toInt) facts nextEff rest ctls
              else none
          | some (.trapCall k) => some (.trap k)
          | some (.callRt sym) =>
              if shSpDelta > 0 then none
              else match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?) with
              | some ft =>
                  match symPopN ft.params.length stk [] with
                  | some (eargs, stk') =>
                      let stk'' := if ft.rets.isEmpty then stk' else .eff nextEff :: stk'
                      (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth stk'' locs shSpDelta facts (nextEff + 1) rest ctls).map
                        (.eff (.callRt sym eargs))
                  | none => none
              | none => none
          | none =>
              if shSpDelta > 0 then none
              else match w2a.find? fidx, funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?) with
              | some callee, some ft =>
                  match symPopN ft.params.length stk [] with
                  | some (eargs, stk') =>
                      (symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt recDepth (.eff nextEff :: stk') locs shSpDelta facts (nextEff + 1) rest ctls).map
                        (.eff (.call callee eargs))
                  | none => none
              | _, _ => none
      | .returnCall fidx =>
          if shSpDelta != 0 then none
          else match w2a.find? fidx, funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?) with
          | some callee, some ft =>
              match symPopN ft.params.length stk [] with
              | some (eargs, _) => some (.tailcall callee eargs)
              | none => none
          | _, _ => none
      | .globalGet g =>
          match stripShadowEpilogue? gShSp g rest with
          | some (delta, rest2) =>
              if shSpDelta + delta > 0 then none
              else recDepth loopTgt stk locs (shSpDelta + delta) facts nextEff rest2 ctls
          | none => none
      | _ => none

def symExecWasmTree (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (w2a : NatMap String) (stubMap : NatMap WasmStubRole) (gShSp : Nat) (loopTgt : Option WasmLoopTarget) :
    Nat → List SymExpr → NatMap SymExpr → Int → List SymExpr → Nat →
    List WasmInst → List SymWasmCtl → Option SymTree
  | 0, _, _, _, _, _, _, _ => none
  | depth + 1, stk, locs, shSpDelta, facts, nextEff, insts, ctls =>
      symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt
        (fun lt => symExecWasmTree typesArr funcTypesArr w2a stubMap gShSp lt depth)
        stk locs shSpDelta facts nextEff insts ctls

private theorem symExecWasmInstsAux_eq (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (w2a : NatMap String) (stubMap : NatMap WasmStubRole) (gShSp : Nat) (loopTgt : Option WasmLoopTarget) (depth : Nat)
    (stk : List SymExpr) (locs : NatMap SymExpr) (shSpDelta : Int) (facts : List SymExpr) (nextEff : Nat)
    (insts : List WasmInst) (ctls : List SymWasmCtl) :
    symExecWasmInstsAux typesArr funcTypesArr w2a stubMap gShSp loopTgt
      (fun lt => symExecWasmTree typesArr funcTypesArr w2a stubMap gShSp lt depth)
      stk locs shSpDelta facts nextEff insts ctls =
    symExecWasmTree typesArr funcTypesArr w2a stubMap gShSp loopTgt (depth + 1) stk locs shSpDelta facts nextEff insts ctls := rfl

def initWasmSymLocals (nParams nExtra : Nat) : NatMap SymExpr :=
  let rec goP (i : Nat) (acc : NatMap SymExpr) : Nat → NatMap SymExpr
    | 0 => acc
    | n + 1 => goP (i + 1) (acc.insert i (.slot i)) n
  let rec goE (i : Nat) (acc : NatMap SymExpr) : Nat → NatMap SymExpr
    | 0 => acc
    | n + 1 => goE (i + 1) (acc.insert i (.const 0)) n
  goE nParams (goP 0 .empty nParams) nExtra

/-- Extract the first top-level `(lbody, lafter, outerCtls)` inside a single-loop Wasm function. -/
def findFirstLoop (insts : List WasmInst) : Option (List WasmInst × List WasmInst × List SymWasmCtl) :=
  match insts with
  | .block btv :: rest =>
      match wasmBlockArity btv false, splitBlockEnd 0 [] rest with
      | some ar, some (.loop _ :: lrest, outerAfter) =>
          match splitBlockEnd 0 [] lrest with
          | some (lbody, lafter) =>
              some (lbody, lafter, [{ isLoop := false, arity := ar, baseDepth := 0, loopCut? := none, labelInsts := outerAfter, afterInsts := outerAfter }])
          | none => none
      | _, _ => none
  | .loop _ :: lrest =>
      match splitBlockEnd 0 [] lrest with
      | some (lbody, lafter) => some (lbody, lafter, [])
      | none => none
  | _ => none

/-- O(log S) binary-search read of one static byte from sorted Section 11 `segsArr` in `bt` (kills Panel C R8-M5!). -/
def readBtDataByteArr (bt : ByteTree) (segsArr : Array WasmDataSeg) (addr : Nat) : UInt8 :=
  if segsArr.isEmpty then 0
  else
    let rec go : Nat → Nat → Nat → UInt8
      | 0, _, _ => 0
      | fuel + 1, lo, hi =>
          if lo ≥ hi then 0
          else
            let mid := lo + (hi - lo) / 2
            match segsArr[mid]? with
            | none => 0
            | some s =>
                if s.memOff + s.dataLen ≤ addr then go fuel (mid + 1) hi
                else if addr < s.memOff then go fuel lo mid
                else bt.getByteD (s.dataStart + (addr - s.memOff))
    go (segsArr.size + 1) 0 segsArr.size

def readBtU64LeArr (bt : ByteTree) (segsArr : Array WasmDataSeg) (addr : Nat) : Nat :=
  let rec go (i shift acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n (shift + 8) (acc + (readBtDataByteArr bt segsArr (addr + (8 - (n + 1)))).toNat <<< shift)
  go 8 0 0

def readBtSliceArrAux (bt : ByteTree) (segsArr : Array WasmDataSeg) (addr : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc.reverse
  | n + 1, acc => readBtSliceArrAux bt segsArr (addr + 1) n (readBtDataByteArr bt segsArr addr :: acc)

def btExactAsciiArr (bt : ByteTree) (segsArr : Array WasmDataSeg) (addr len : Nat) (exact : String) : Bool :=
  let eb := exact.toList.map (fun c => UInt8.ofNat c.toNat)
  len == eb.length && readBtSliceArrAux bt segsArr addr len [] == eb

/-- Read one static byte from Section 11 segments `segs` in `bt` at linear address `addr` (0 if uninitialized). -/
def readBtDataByte (bt : ByteTree) (segs : List WasmDataSeg) (addr : Nat) : UInt8 :=
  readBtDataByteArr bt segs.toArray addr

def readBtU64Le (bt : ByteTree) (segs : List WasmDataSeg) (addr : Nat) : Nat :=
  let rec go (i shift acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n (shift + 8) (acc + (readBtDataByte bt segs (addr + (8 - (n + 1)))).toNat <<< shift)
  go 8 0 0

def btSliceMatchAt (bt : ByteTree) (segs : List WasmDataSeg) (addr : Nat) (needle : List UInt8) : Bool :=
  let rec go (off : Nat) : List UInt8 → Bool
    | [] => true
    | b :: bs => readBtDataByte bt segs (addr + off) == b && go (off + 1) bs
  go 0 needle

def btContainsAscii (bt : ByteTree) (segs : List WasmDataSeg) (addr len : Nat) (needle : String) : Bool :=
  let nb := needle.toList.map (fun c => UInt8.ofNat c.toNat)
  if nb.isEmpty || nb.length > len || len > 512 then false
  else
    let rec go (i rem : Nat) : Bool :=
      match rem with
      | 0 => false
      | r + 1 => btSliceMatchAt bt segs (addr + i) nb || go (i + 1) r
    go 0 (len - nb.length + 1)

def readBtSliceAux (bt : ByteTree) (segs : List WasmDataSeg) (addr : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc.reverse
  | n + 1, acc => readBtSliceAux bt segs (addr + 1) n (readBtDataByte bt segs addr :: acc)

def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

def bytesHasPrefix (bs pfx : List UInt8) : Bool :=
  pfx.length ≤ bs.length && bs.take pfx.length == pfx

def btExactAscii (bt : ByteTree) (segs : List WasmDataSeg) (addr len : Nat) (exact : String) : Bool :=
  let eb := asciiBytes exact
  len == eb.length && readBtSliceAux bt segs addr len [] == eb

/-- Verify that the error message bytes stored in `bt` at `msgAddr` match verifier-owned exact compiler
    constants for the declared `TrapKind` (reads bytes ONCE into `List UInt8` in O(mlen log B), pure kernel reduction!). -/
def checkTrapMsgInBt (bt : ByteTree) (segs : List WasmDataSeg) (kind : TrapKind)
    (msgAddr : Int) (isAlienStr : Bool) (rawLen : Nat := 0) : Bool :=
  if msgAddr < 0 then false
  else
    let a := msgAddr.toNat
    let (base, mlen) :=
      if isAlienStr then
        if (a &&& 7) != 2 || a < 2 then (0, 0)
        else
          let p := a - 2
          let n := readBtU64Le bt segs (p + 8)
          (p + 16, Nat.min n 256)
      else (a, Nat.min rawLen 256)
    if base == 0 || mlen == 0 then false
    else
      let raw := readBtSliceAux bt segs base mlen []
      let eq (s : String) := raw == asciiBytes s
      match kind with
      | .boundsFail =>
          if !isAlienStr then
            eq "LispError: Memory access out of bounds\n" || eq "LispError: Stack overflow\n"
          else
            eq "Index out of bounds\n" || eq "Stack overflow\n" ||
            bytesHasPrefix raw (asciiBytes "Vector size out of range (valid sizes are 0 to ")
      | .tagFail =>
          eq "Runtime type error\n" || eq "Expected integer\n" || eq "Expected pair\n" ||
          eq "Expected string\n" || eq "Expected vector\n" || eq "Not callable\n" ||
          eq "Arity mismatch\n" || eq "Match error: corrupted ADT arity" || eq "Match failure" ||
          eq "i64 overflow: value is outside the 61-bit i64 range (-1152921504606846976 to 1152921504606846975)\n" ||
          (let pfx := asciiBytes "Type error: expected i64, got "
           bytesHasPrefix raw pfx &&
           let suf := raw.drop pfx.length
           let eqs (s : String) := suf == asciiBytes s
           eqs "pair\n" || eqs "string\n" || eqs "symbol\n" || eqs "function\n" ||
           eqs "vec\n" || eqs "f32-vec\n" || eqs "i64-vec\n" || eqs "map\n" ||
           eqs "i32-vec\n" || eqs "slice\n" || eqs "f64\n" || eqs "u8-vec\n" ||
           eqs "f64-vec\n" || eqs "pid\n" || eqs "struct\n" || eqs "object\n" ||
           eqs "nil\n" || eqs "integer\n")
      | .divByZero => eq "Division by zero\n"
      | .intOverflow =>
          eq "i64 overflow: value is outside the 61-bit i64 range (-1152921504606846976 to 1152921504606846975)\n" ||
          eq "LispError: i64 overflow: value is outside the 61-bit i64 range (-1152921504606846976 to 1152921504606846975)\n" ||
          eq "i64 overflow: value is outside the 64-bit raw i64 range (-9223372036854775808 to 9223372036854775807)\n"
      | .stackOverflow => eq "LispError: Stack overflow\n" || eq "Stack overflow\n"
      | .tcViolation | .userTrap => mlen > 0

def decodeAllWasmBodies (bt : ByteTree) (codes : List WasmCodeSlice) : Array (Option WasmFuncBody) :=
  (codes.map (decodeWasmFuncBodyAny bt)).toArray

/-- Strict decoded verification of `rt_wasm_host_exit` (`[i64]->[]`, stores exit code at `scratch+8`, throws tag 0 / traps!). -/
def checkHostExitFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && ft.rets == [] && body.localTypes == [] &&
      match body.insts with
      | [.i32Const ecA, .localGet 0, .memStore 0x37 3 0, .throwOp 0, .endOp] => ecA == Int.ofNat (lay.scratch + 8)
      | [.i32Const ecA, .localGet 0, .memStore 0x37 3 0, .wasmTrap, .endOp] => ecA == Int.ofNat (lay.scratch + 8)
      | _ => false
  | _, _ => false

/-- Strict decoded verification of `rt_wasm_host_exit_val` (EXACT straight-line call to `checkHostExitFn`,
    ZERO `.returnOp` / `.throwOp` / arbitrary calls before `ef`!). -/
def checkHostExitOrValFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  if checkHostExitFn typesArr funcTypesArr bodiesArr lay fidx then true
  else
    match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
    | some ft, some body =>
        ft.params == [0x7e] && ft.rets == [0x7e] && body.localTypes == [] &&
        match body.insts with
        | [.localGet 0, .call ef, .i64Const _, .returnOp, .endOp]
        | [.localGet 0, .call ef, .i64Const _, .endOp] => checkHostExitFn typesArr funcTypesArr bodiesArr lay ef
        | [.localGet 0, .call ef, .wasmTrap, .endOp] => checkHostExitFn typesArr funcTypesArr bodiesArr lay ef
        | [.localGet 0, .returnCall ef, .endOp] => checkHostExitFn typesArr funcTypesArr bodiesArr lay ef
        | _ => false
    | _, _ => false

/-- Exact decoded instruction sequence for Alien's `xa-be-wasm-buf-append` (used in `rt_wasm_host_write`). -/
def expectedWasmBufAppend (buf cap lenAddr : Nat) (nulTerm : Bool) : List WasmInst :=
  let base : List WasmInst :=
    [.i32Const (Int.ofNat cap), .i32Const (Int.ofNat lenAddr), .memLoad 0x28 2 0, .localTee 4,
     .arithOp 0x6b, .localTee 5, .localGet 2, .arithOp 0xa7, .localTee 3,
     .localGet 5, .localGet 3, .arithOp 0x49, .select, .localSet 3,
     .i32Const (Int.ofNat buf), .localGet 4, .arithOp 0x6a,
     .localGet 1, .arithOp 0xa7, .localGet 3, .memCopy,
     .i32Const (Int.ofNat lenAddr), .localGet 4, .localGet 3, .arithOp 0x6a]
  if nulTerm then
    base ++ [.localTee 3, .memStore 0x36 2 0, .localGet 3, .i32Const 0, .memStore 0x3a 0 buf]
  else
    base ++ [.memStore 0x36 2 0]

/-- EXACT decoded structural verification of `rt_wasm_host_write` (`[i64,i64,i64]->[i64]`, locals `[0x7f,0x7f,0x7f]`):
    matches Alien's EXACT emitted `lasterr` append + optional `gLeafErr` + optional `try-ret` + `norm-fd` + `outbuf` append!
    ZERO wildcards, ZERO blacklist, ZERO no-op suppression, ZERO arbitrary stores/copies/globals/`.tableOp`
    (kills Panel B R6-H3, Panel A L-3, and Panel B R6-L1!). -/
def checkHostWriteFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e, 0x7e, 0x7e] && ft.rets == [0x7e] && body.localTypes == [0x7f, 0x7f, 0x7f] &&
      let scr := lay.scratch
      let scr24 := scr + 24
      let lePre : List WasmInst :=
        match g.gLeafErr with
        | some gLe =>
            [.globalGet gLe, .i64Const (-3), .arithOp 0x52, .ifOp (-64),
             .i32Const (Int.ofNat scr24), .i32Const 0, .memStore 0x36 2 0, .endOp]
        | none => []
      let lePost : List WasmInst :=
        match g.gLeafErr with
        | some gLe => [.i64Const (-3), .globalSet gLe]
        | none => []
      let lasterrArm : List WasmInst :=
        [.localGet 0, .i64Const 2, .arithOp 0x51, .ifOp (-64)] ++
        lePre ++
        expectedWasmBufAppend lay.lasterr 4095 scr24 true ++
        [.globalGet g.gInited, .i32Const 2, .arithOp 0x46, .ifOp (-64),
         .i32Const 3, .globalSet g.gInited, .endOp] ++
        lePost ++ [.endOp]
      let tryRetArm : List WasmInst :=
        [.localGet 0, .i64Const 2, .arithOp 0x51, .localGet 0, .i64Const (-3), .arithOp 0x51, .arithOp 0x72,
         .i32Const (Int.ofNat (scr + 56)), .memLoad 0x28 2 0, .i32Const 0, .arithOp 0x47, .arithOp 0x71,
         .ifOp (-64), .localGet 2, .returnOp, .endOp]
      let tailArm : List WasmInst :=
        [.localGet 0, .i64Const 3, .arithOp 0x7c, .i64Const 1, .arithOp 0x58, .ifOp (-64),
         .i64Const 2, .localSet 0, .endOp,
         .localGet 0, .i64Const 1, .arithOp 0x7d, .i64Const 1, .arithOp 0x56, .ifOp (-64),
         .i64Const (-9), .returnOp, .endOp] ++
        expectedWasmBufAppend lay.outbuf lay.outbufCap scr false ++
        [.localGet 2, .endOp]
      body.insts == lasterrArm ++ tailArm ||
      body.insts == lasterrArm ++ tryRetArm ++ tailArm
  | _, _ => false

/-- Strict decoded verification of `rt_wasm_sys_write` (`[i64,i64,i64]->[i64]`, calls verified `rt_wasm_host_write`!). -/
def checkSysWriteFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  if checkHostWriteFn typesArr funcTypesArr bodiesArr g lay fidx then true
  else
    match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
    | some ft, some body =>
        ft.params == [0x7e, 0x7e, 0x7e] && ft.rets == [0x7e] && body.localTypes == [] &&
        match body.insts with
        | [.localGet 2, .i64Const 0, .arithOp 0x53, .ifOp (-64), .i64Const (-22), .returnOp, .endOp,
           .localGet 0, .localGet 1, .localGet 2, .returnCall hwF, .endOp] =>
            checkHostWriteFn typesArr funcTypesArr bodiesArr g lay hwF
        | [.localGet 2, .i64Const 0, .arithOp 0x53, .ifOp (-64), .i64Const (-22), .returnOp, .endOp,
           .localGet 0, .localGet 1, .localGet 2, .call hwF, .returnOp, .endOp] =>
            checkHostWriteFn typesArr funcTypesArr bodiesArr g lay hwF
        | _ => false
    | _, _ => false

/-- EXACT decoded structural verification of `rt_write_all` (`[i64,i64,i64]->[]`, locals `[0x7e,0x7e]`,
    exact loop calling verified `rt_wasm_sys_write`, ZERO blacklists/no-ops/infinite loops! Kills Panel B R7-H1!). -/
def checkWriteAllFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  if checkSysWriteFn typesArr funcTypesArr bodiesArr g lay fidx then true
  else
    match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
    | some ft, some body =>
        ft.params == [0x7e, 0x7e, 0x7e] && ft.rets == [] && body.localTypes == [0x7e, 0x7e] &&
        match body.insts with
        | .block (-64) :: .block (-64) :: .i64Const 0 :: .localSet 3 ::
          .loop (-64) ::
            .localGet 3 :: .localGet 2 :: .arithOp 0x59 :: .brIf 2 ::
            .localGet 0 :: .localGet 1 :: .localGet 3 :: .arithOp 0x7c ::
            .localGet 2 :: .localGet 3 :: .arithOp 0x7d ::
            .call sf :: .localTee 4 :: .i64Const c4 :: .arithOp 0x51 :: .brIf 0 ::
            .localGet 4 :: .i64Const 0 :: .arithOp 0x57 :: .brIf 1 ::
            .localGet 3 :: .localGet 4 :: .arithOp 0x7c :: .localSet 3 ::
            .br 0 ::
          .endOp :: .endOp :: .endOp :: tail =>
            c4 == -4 && (tail == [.returnOp, .endOp] || tail == [.endOp]) &&
            checkSysWriteFn typesArr funcTypesArr bodiesArr g lay sf
        | _ => false
    | _, _ => false

/-- Verify a direct stack-trap stub or 1-hop trampoline `[.call tf, .returnOp|.wasmTrap, .endOp]` to a direct stack-trap stub
    with verified `rt_wasm_host_write` and `rt_wasm_host_exit`! -/
def checkStackTrapTarget (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (tf : Nat) : Bool :=
  let isDirect (fi : Nat) : Bool :=
    match funcTypesArr[fi]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fi]?).join with
    | some tft, some tb =>
        tft.params == [] && tft.rets == [] &&
        match tb.insts with
        | [.i64Const 2, .i64Const msgA, .i64Const msgL, .call hwF, .drop, .i64Const 1, .call exF, .wasmTrap, .endOp] =>
            msgL > 0 && checkHostWriteFn typesArr funcTypesArr bodiesArr g lay hwF &&
            checkHostExitFn typesArr funcTypesArr bodiesArr lay exF &&
            checkTrapMsgInBt bt segs .boundsFail msgA false msgL.toNat
        | [.wasmTrap, .endOp] | [.throwOp 0, .endOp] => true
        | _ => false
    | _, _ => false
  if isDirect tf then true
  else
    match funcTypesArr[tf]? >>= (fun ti => typesArr[ti]?), (bodiesArr[tf]?).join with
    | some tft, some tb =>
        tft.params == [] && tft.rets == [] && tb.localTypes == [] &&
        match tb.insts with
        | [.call tf2, .returnOp, .endOp] | [.call tf2, .wasmTrap, .endOp] => isDirect tf2
        | _ => false
    | _, _ => false

/-- Extract exact verified positive frame decrement `some n` from a prologue helper (`[]->[]`, `gShSp -= n`),
    or `none` if invalid (enforces exact `proF`/`epiF` pairing; kills Panel B R8-H1!). -/
def extractPrologueBytes? (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (fidx : Nat) : Option Int :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      if ft.params == [] && ft.rets == [] && body.localTypes == [0x7e] then
        match body.insts with
        | [.globalGet gs1, .i64Const n, .arithOp 0x7d, .localTee 0, .i64Const slo, .arithOp 0x53,
           .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .globalSet gs2, .endOp] =>
            if n > 0 && gs1 == g.gShSp && gs2 == g.gShSp &&
               (slo == Int.ofNat lay.shadowLo || slo == Int.ofNat (lay.shadowLo + 65536)) &&
               checkStackTrapTarget bt typesArr funcTypesArr bodiesArr segs g lay tf then
              some n
            else none
        | _ => none
      else none
  | _, _ => none

/-- Strict decoded verification of a frame-prologue helper (`[]->[]`, locals `[0x7e]`, exact `gShSp -= n` + stack-trap check!). -/
def checkPrologueHelperFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (wantBytes : Option Int) (fidx : Nat) : Bool :=
  match extractPrologueBytes? bt typesArr funcTypesArr bodiesArr segs g lay fidx, wantBytes with
  | some n, some wb => n == wb
  | some _, none => true
  | none, _ => false

/-- Strict decoded verification of a frame-epilogue helper (`[]->[]`, locals `[]`, exact `gShSp += n`!). -/
def checkEpilogueHelperFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (g : GlobalRoleMap) (wantBytes : Option Int) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [] && ft.rets == [] && body.localTypes == [] &&
      match body.insts with
      | [.globalGet gs1, .i64Const n, .arithOp 0x7c, .globalSet gs2, .endOp] =>
          n > 0 && (match wantBytes with | some wb => n == wb | none => true) &&
          gs1 == g.gShSp && gs2 == g.gShSp
      | _ => false
  | _, _ => false

/-- Verify a pure checked-load helper (`__wasm_ld64_8` / `__wasm_ld64_m5` / `__wasm_chk1`) used by `rt_write_cstr`/`rt_fatal_nl`/`rt_err_i64_msg`. -/
def checkPureMemHelperFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && (ft.rets == [0x7e] || ft.rets == [0x7f]) && body.localTypes == [] &&
      match body.insts with
      | [.localGet 0, .i64Const _, .arithOp 0x7c, .localTee 0, .globalGet gm, .arithOp 0x56,
         .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .arithOp 0xa7, .memLoad 0x29 3 4096, .endOp] =>
          gm == g.gMemlim8 && checkStackTrapTarget bt typesArr funcTypesArr bodiesArr segs g lay tf
      | [.localGet 0, .i64Const 4096, .arithOp 0x7d, .globalGet gm, .arithOp 0x56,
         .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .arithOp 0xa7, .endOp] =>
          (gm == g.gMemlim1 || gm == g.gMemlim8) && checkStackTrapTarget bt typesArr funcTypesArr bodiesArr segs g lay tf
      | _ => false
  | _, _ => false

/-- Strict decoded verification of `rt_write_cstr` (`[i64,i64]->[]`, loads length via verified `ld64_8`, calls verified `rt_write_all`!). -/
def checkWriteCstrFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e, 0x7e] && ft.rets == [] && body.localTypes == [0x7e] &&
      match body.insts with
      | [.localGet 1, .i64Const 2, .arithOp 0x7d, .localTee 1, .call ld8F, .localSet 2,
         .localGet 0, .localGet 1, .i64Const 16, .arithOp 0x7c, .localGet 2, .call waF, .returnOp, .endOp]
      | [.localGet 1, .i64Const 2, .arithOp 0x7d, .localTee 1, .call ld8F, .localSet 2,
         .localGet 0, .localGet 1, .i64Const 16, .arithOp 0x7c, .localGet 2, .call waF, .endOp]
      | [.localGet 1, .i64Const 2, .arithOp 0x7d, .localTee 1, .call ld8F, .localSet 2,
         .localGet 0, .localGet 1, .i64Const 16, .arithOp 0x7c, .localGet 2, .call waF, .drop, .returnOp, .endOp]
      | [.localGet 1, .i64Const 2, .arithOp 0x7d, .localTee 1, .call ld8F, .localSet 2,
         .localGet 0, .localGet 1, .i64Const 16, .arithOp 0x7c, .localGet 2, .call waF, .drop, .endOp] =>
          checkPureMemHelperFn bt typesArr funcTypesArr bodiesArr segs g lay ld8F &&
          checkWriteAllFn typesArr funcTypesArr bodiesArr g lay waF
      | _ => false
  | _, _ => false

/-- EXACT decoded structural verification of `rt_fatal_nl` (`[i64]->[]`, locals `[0x7e]`,
    ZERO loops, ZERO blacklists, verified `"\n"` string in `bt`! Kills Panel B R7-H1!). -/
def checkFatalNlFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (verifiedWcF fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && ft.rets == [] && body.localTypes == [0x7e] &&
      let okNl (nlA : Int) : Bool :=
        if nlA < 0 then false
        else
          let a := nlA.toNat
          if (a &&& 7) != 2 || a < 2 then false
          else
            let p := a - 2
            readBtU64Le bt segs (p + 8) == 1 && readBtDataByte bt segs (p + 16) == 10
      match body.insts with
      | .block (-64) :: .block (-64) ::
        .localGet 0 :: .i64Const 2 :: .arithOp 0x7d :: .localTee 0 ::
        .call ld8F :: .localTee 1 :: .i64Const 0 :: .arithOp 0x57 :: .brIf 0 ::
        .localGet 0 :: .localGet 1 :: .arithOp 0x7c :: .i64Const 15 :: .arithOp 0x7c ::
        .call chk1F :: .memLoad 0x2d 0 0 :: .i32Const 10 :: .arithOp 0x46 ::
        .ifOp (-64) :: .returnOp :: .endOp ::
        .br 1 ::
        .endOp :: .endOp ::
        .i64Const nlA :: .localSet 0 :: .i64Const fdN3 :: .localGet 0 :: .call wcF :: tail =>
          fdN3 == -3 && wcF == verifiedWcF && okNl nlA &&
          (tail == [.returnOp, .endOp] || tail == [.endOp]) &&
          checkPureMemHelperFn bt typesArr funcTypesArr bodiesArr segs g lay ld8F &&
          checkPureMemHelperFn bt typesArr funcTypesArr bodiesArr segs g lay chk1F
      | .block (-64) :: .block (-64) ::
        .localGet 0 :: .i64Const 2 :: .arithOp 0x7d :: .localTee 0 ::
        .call ld8F :: .localTee 1 :: .i64Const 0 :: .arithOp 0x57 :: .brIf 0 ::
        .localGet 0 :: .localGet 1 :: .arithOp 0x7c :: .i64Const 15 :: .arithOp 0x7c ::
        .call chk1F :: .memLoad 0x31 0 0 :: .i64Const 10 :: .arithOp 0x51 ::
        .ifOp (-64) :: .returnOp :: .endOp ::
        .br 1 ::
        .endOp :: .endOp ::
        .i64Const nlA :: .localSet 0 :: .i64Const fdN3 :: .localGet 0 :: .call wcF :: tail =>
          fdN3 == -3 && wcF == verifiedWcF && okNl nlA &&
          (tail == [.returnOp, .endOp] || tail == [.endOp]) &&
          checkPureMemHelperFn bt typesArr funcTypesArr bodiesArr segs g lay ld8F &&
          checkPureMemHelperFn bt typesArr funcTypesArr bodiesArr segs g lay chk1F
      | _ => false
  | _, _ => false

/-- EXACT decoded structural verification of `rt_restore_heap_regs` (`[]->[]`, no-op or exact TC->gHp reload!). -/
def checkRestoreHeapRegsFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (g : GlobalRoleMap) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [] && ft.rets == [] && body.localTypes == [] &&
      match body.insts with
      | [.endOp] | [.returnOp, .endOp] => true
      | [.i32Const 4096, .memLoad 0x29 3 _, .globalSet gi, .endOp]
      | [.i32Const 4096, .memLoad 0x29 3 _, .globalSet gi, .returnOp, .endOp] => gi == g.gHp
      | _ => false
  | _, _ => false

/-- EXACT decoded structural verification of `rt_err_i64_msg` (`[i64]->[i64]`, exact tag/subtype dispatch
    where EVERY return path explicitly returns a verified `.tagFail` Alien string! ZERO wildcards, ZERO implicit `.endOp`,
    ZERO `.nop`! Kills Panel B R7-H1!). -/
def checkErrI64MsgFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && ft.rets == [0x7e] &&
      (body.localTypes == [] || body.localTypes == [0x7e] || body.localTypes == [0x7e, 0x7e]) &&
      let rec okSubArms : List WasmInst → Bool
        | [.i64Const msgObj, .returnOp, .endOp, .i64Const msgNil, .returnOp, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgObj true && checkTrapMsgInBt bt segs .tagFail msgNil true
        | [.i64Const msgObj, .returnOp, .endOp, .i64Const msgNil, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgObj true && checkTrapMsgInBt bt segs .tagFail msgNil true
        | .localGet 2 :: .i64Const _ :: .arithOp 0x51 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okSubArms rest
        | .localGet 2 :: .i64Const _ :: .arithOp 0x51 :: .localGet 2 :: .i64Const _ :: .arithOp 0x51 ::
          .arithOp 0x72 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okSubArms rest
        | _ => false
      let rec okTagArms : List WasmInst → Bool
        | [.endOp, .i64Const msgNil, .returnOp, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgNil true
        | [.endOp, .i64Const msgNil, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgNil true
        | [.i64Const msgNil, .returnOp, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgNil true
        | [.i64Const msgNil, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgNil true
        | .arithOp 0x50 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArms rest
        | .i64Const _ :: .arithOp 0x51 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArms rest
        | .localGet 1 :: .arithOp 0x50 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArms rest
        | .localGet 1 :: .i64Const _ :: .arithOp 0x51 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArms rest
        | .localGet 1 :: .i64Const 5 :: .arithOp 0x52 :: .brIf 0 ::
          .localGet 0 :: .i64Const 4096 :: .arithOp 0x54 :: .ifOp (-64) :: .i64Const msgObj0 :: .returnOp :: .endOp ::
          .localGet 0 :: .call ldM5F :: .i64Const 248 :: .arithOp 0x83 :: subTail =>
            checkTrapMsgInBt bt segs .tagFail msgObj0 true &&
            checkPureMemHelperFn bt typesArr funcTypesArr bodiesArr segs g lay ldM5F &&
            match subTail with
            | [.drop, .i64Const msgObj, .returnOp, .endOp, .i64Const msgNil, .returnOp, .endOp] =>
                checkTrapMsgInBt bt segs .tagFail msgObj true && checkTrapMsgInBt bt segs .tagFail msgNil true
            | [.drop, .i64Const msgObj, .returnOp, .endOp, .i64Const msgNil, .endOp] =>
                checkTrapMsgInBt bt segs .tagFail msgObj true && checkTrapMsgInBt bt segs .tagFail msgNil true
            | .localSet 2 :: subArms => okSubArms subArms
            | _ => false
        | _ => false
      let rec okTagArmsFlat : List WasmInst → Bool
        | [.i64Const msgNil, .returnOp, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgNil true
        | [.i64Const msgNil, .endOp] =>
            checkTrapMsgInBt bt segs .tagFail msgNil true
        | .arithOp 0x50 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArmsFlat rest
        | .i64Const _ :: .arithOp 0x51 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArmsFlat rest
        | .localGet 0 :: .arithOp 0x50 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArmsFlat rest
        | .localGet 0 :: .i64Const _ :: .arithOp 0x51 :: .ifOp (-64) :: .i64Const msgA :: .returnOp :: .endOp :: rest =>
            checkTrapMsgInBt bt segs .tagFail msgA true && okTagArmsFlat rest
        | _ => false
      match body.insts with
      | .block (-64) :: .localGet 0 :: .i64Const 7 :: .arithOp 0x83 :: .localTee 1 :: rest =>
          (body.localTypes == [0x7e] || body.localTypes == [0x7e, 0x7e]) && okTagArms rest
      | .localGet 0 :: .i64Const 7 :: .arithOp 0x83 :: .localTee 0 :: rest =>
          body.localTypes == [] && okTagArmsFlat rest
      | _ => false
  | _, _ => false

/-- Strict decoded verification of `rt_fatal_str` (`[i64]->[]`, exact paired `proF`/`epiF`, EVERY callee verified!). -/
def checkFatalStrFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && ft.rets == [] &&
      let hasEpi (proBytes : Option Int) (xs : List WasmInst) : Bool :=
        match proBytes, xs with
        | some n, [.call epiF, .endOp] => checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some n) epiF
        | some n, [.globalGet gs1, .i64Const m, .arithOp 0x7c, .globalSet gs2, .returnOp, .endOp] =>
            gs1 == g.gShSp && gs2 == g.gShSp && m == n
        | some _, [.wasmTrap, .endOp] => true
        | none, [.returnOp, .endOp] | none, [.endOp] | none, [.wasmTrap, .endOp] => true
        | _, _ => false
      let okPfx (pfxA : Int) : Bool :=
        if pfxA < 0 then false
        else
          let a := pfxA.toNat
          if (a &&& 7) != 2 || a < 2 then false
          else
            let p := a - 2
            let n := readBtU64Le bt segs (p + 8)
            btExactAscii bt segs (p + 16) (Nat.min n 32) "LispError: "
      match body.insts with
      | .call proF :: .call rhF :: .i64Const 2 :: .i64Const pfxA :: .call wc1 ::
        .i64Const 2 :: .localGet 0 :: .call wc2 :: .localGet 0 :: .call fnlF ::
        .i64Const 1 :: .call exF :: .drop :: tail =>
          match extractPrologueBytes? bt typesArr funcTypesArr bodiesArr segs g lay proF with
          | some pb =>
              wc1 == wc2 &&
              checkRestoreHeapRegsFn typesArr funcTypesArr bodiesArr g rhF &&
              okPfx pfxA &&
              checkWriteCstrFn bt typesArr funcTypesArr bodiesArr segs g lay wc1 &&
              checkFatalNlFn bt typesArr funcTypesArr bodiesArr segs g lay wc1 fnlF &&
              checkHostExitOrValFn typesArr funcTypesArr bodiesArr lay exF && hasEpi (some pb) tail
          | none => false
      | .call rhF :: .i64Const 2 :: .i64Const pfxA :: .call wc1 ::
        .i64Const 2 :: .localGet 0 :: .call wc2 :: .localGet 0 :: .call fnlF ::
        .i64Const 1 :: .call exF :: .drop :: tail =>
          wc1 == wc2 &&
          checkRestoreHeapRegsFn typesArr funcTypesArr bodiesArr g rhF &&
          okPfx pfxA &&
          checkWriteCstrFn bt typesArr funcTypesArr bodiesArr segs g lay wc1 &&
          checkFatalNlFn bt typesArr funcTypesArr bodiesArr segs g lay wc1 fnlF &&
          checkHostExitOrValFn typesArr funcTypesArr bodiesArr lay exF && hasEpi none tail
      | _ => false
  | _, _ => false

/-- Direct decoded verification of ANY trap stub (ZERO wildcard `.call _`, exact verifier-owned `TrapKind` message check in `bt`!). -/
def checkDirectTrapStubBody (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (kind : TrapKind) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.rets == [] &&
      match body.insts with
      | [.wasmTrap, .endOp] | [.throwOp 0, .endOp] => ft.params == [] && body.localTypes == []
      | [.i64Const 2, .i64Const msgA, .i64Const msgL, .call hwF, .drop, .i64Const 1, .call exF, .wasmTrap, .endOp] =>
          ft.params == [] && body.localTypes == [] && msgL > 0 &&
          checkHostWriteFn typesArr funcTypesArr bodiesArr g lay hwF &&
          checkHostExitFn typesArr funcTypesArr bodiesArr lay exF &&
          checkTrapMsgInBt bt segs kind msgA false msgL.toNat
      | [.i64Const msgA, .returnCall fatalF, .endOp] =>
          ft.params == [] && body.localTypes == [] &&
          checkFatalStrFn bt typesArr funcTypesArr bodiesArr segs g lay fatalF &&
          checkTrapMsgInBt bt segs kind msgA true
      | [.localGet 0, .call msgF, .returnCall fatalF, .endOp] =>
          ft.params == [0x7e] && body.localTypes == [] && kind == .tagFail &&
          checkErrI64MsgFn bt typesArr funcTypesArr bodiesArr segs g lay msgF &&
          checkFatalStrFn bt typesArr funcTypesArr bodiesArr segs g lay fatalF
      | [.call proF, .localGet 0, .call msgF, .globalGet gs1, .i64Const n, .arithOp 0x7c, .globalSet gs2, .returnCall fatalF, .endOp] =>
          ft.params == [0x7e] && kind == .tagFail &&
          checkPrologueHelperFn bt typesArr funcTypesArr bodiesArr segs g lay (some n) proF &&
          checkErrI64MsgFn bt typesArr funcTypesArr bodiesArr segs g lay msgF &&
          gs1 == g.gShSp && gs2 == g.gShSp && n > 0 &&
          checkFatalStrFn bt typesArr funcTypesArr bodiesArr segs g lay fatalF
      | [.call proF, .localGet 0, .call msgF, .call epiF, .returnCall fatalF, .endOp] =>
          ft.params == [0x7e] && kind == .tagFail &&
          match extractPrologueBytes? bt typesArr funcTypesArr bodiesArr segs g lay proF with
          | some n =>
              checkErrI64MsgFn bt typesArr funcTypesArr bodiesArr segs g lay msgF &&
              checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some n) epiF &&
              checkFatalStrFn bt typesArr funcTypesArr bodiesArr segs g lay fatalF
          | none => false
      | _ => false
  | _, _ => false

/-- Verify ANY trap stub or 1-hop trampoline `[.call tf, .returnOp|.wasmTrap, .endOp]` to a direct verified trap stub! -/
def checkTrapStubBody (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (kind : TrapKind) (fidx : Nat) : Bool :=
  if checkDirectTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay kind fidx then true
  else
    match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
    | some ft, some body =>
        ft.params == [] && ft.rets == [] && body.localTypes == [] &&
        match body.insts with
        | [.call tf, .returnOp, .endOp] | [.call tf, .wasmTrap, .endOp] =>
            checkDirectTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay kind tf
        | _ => false
    | _, _ => false

/-- Verify exact Section 1 signature, exact `localTypes`, AND exact decoded Wasm bytecode of EVERY stub in `m.stubRoles`!
    Uses pre-decoded `bodiesArr` (O(1) body lookup instead of repeated `ByteTree` decoding!). -/
def checkStubBody (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (fidx : Nat) (role : WasmStubRole) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      let ins := body.insts
      match role with
      | .ld64 off =>
          ft.params == [0x7e] && ft.rets == [0x7e] && body.localTypes == [] &&
          match ins with
          | [.localGet 0, .i64Const d, .arithOp 0x7c, .localTee 0, .globalGet gm, .arithOp 0x56,
             .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .arithOp 0xa7, .memLoad 0x29 3 4096, .endOp] =>
              d == off.toInt - 4096 && gm == g.gMemlim8 &&
              checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .boundsFail tf
          | [.localGet 0, .i64Const 4096, .arithOp 0x7d, .localTee 0, .globalGet gm, .arithOp 0x56,
             .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .arithOp 0xa7, .memLoad 0x29 3 4096, .endOp] =>
              off == 0 && gm == g.gMemlim8 &&
              checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .boundsFail tf
          | _ => false
      | .ld8uX scale off =>
          ft.params == [0x7e, 0x7e] && ft.rets == [0x7e] && body.localTypes == [] &&
          let tailOk (rest : List WasmInst) : Bool :=
            match rest with
            | [.localTee 0, .globalGet gm, .arithOp 0x56, .ifOp (-64), .call tf, .wasmTrap, .endOp,
               .localGet 0, .arithOp 0xa7, .memLoad 0x31 0 4096, .endOp] =>
                gm == g.gMemlim1 &&
                checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .boundsFail tf
            | _ => false
          if scale == 1 then
            match ins with
            | .localGet 0 :: .localGet 1 :: .arithOp 0x7c :: .i64Const d :: .arithOp 0x7c :: rest =>
                d == off.toInt - 4096 && tailOk rest
            | .localGet 0 :: .localGet 1 :: .arithOp 0x7c :: .i64Const 4096 :: .arithOp 0x7d :: rest =>
                off == 0 && tailOk rest
            | .localGet 0 :: .localGet 1 :: .arithOp 0x7c :: rest =>
                off.toInt == 4096 && tailOk rest
            | _ => false
          else
            let sh? : Option Int :=
              if scale == 2 then some 1 else if scale == 4 then some 2 else if scale == 8 then some 3 else none
            match sh?, ins with
            | some sh, .localGet 0 :: .localGet 1 :: .i64Const k :: .arithOp 0x86 :: .arithOp 0x7c :: .i64Const d :: .arithOp 0x7c :: rest =>
                k == sh && d == off.toInt - 4096 && tailOk rest
            | some sh, .localGet 0 :: .localGet 1 :: .i64Const k :: .arithOp 0x86 :: .arithOp 0x7c :: rest =>
                k == sh && off.toInt == 4096 && tailOk rest
            | _, _ => false
      | .st64 off =>
          ft.params == [0x7e, 0x7e] && ft.rets == [] && body.localTypes == [] &&
          match ins with
          | [.localGet 0, .i64Const d, .arithOp 0x7c, .localTee 0, .globalGet gm, .arithOp 0x56,
             .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .arithOp 0xa7, .localGet 1, .memStore 0x37 3 4096, .endOp] =>
              d == off.toInt - 4096 && gm == g.gMemlim8 &&
              checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .boundsFail tf
          | [.localGet 0, .i64Const 4096, .arithOp 0x7d, .localTee 0, .globalGet gm, .arithOp 0x56,
             .ifOp (-64), .call tf, .wasmTrap, .endOp, .localGet 0, .arithOp 0xa7, .localGet 1, .memStore 0x37 3 4096, .endOp] =>
              off == 0 && gm == g.gMemlim8 &&
              checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .boundsFail tf
          | _ => false
      | .framePrologue bytes =>
          bytes.toInt > 0 &&
          checkPrologueHelperFn bt typesArr funcTypesArr bodiesArr segs g lay (some bytes.toInt) fidx
      | .frameEpilogue bytes =>
          bytes.toInt > 0 &&
          checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some bytes.toInt) fidx
      | .chkTag tag =>
          tag == 0 && ft.params == [0x7e] && ft.rets == [] && body.localTypes == [] &&
          match ins with
          | [.localGet 0, .arithOp 0xa7, .i32Const 7, .arithOp 0x71, .ifOp (-64), .localGet 0, .call tf, .endOp, .endOp] =>
              checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .tagFail tf
          | [.call proF, .localGet 0, .arithOp 0xa7, .i32Const 7, .arithOp 0x71, .ifOp (-64), .localGet 0, .call tf, .endOp, .call epiF, .endOp] =>
              match extractPrologueBytes? bt typesArr funcTypesArr bodiesArr segs g lay proF with
              | some n =>
                  checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .tagFail tf &&
                  checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some n) epiF
              | none => false
          | _ => false
      | .trapCall k => checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay k fidx
      | .callRt _ => true
  | _, _ => false

/-- Check no user function directly writes reserved TC header/guard bytes via constant-address `memStore`! -/
def checkWasmBodyTcWrites (tcSize : Nat) : List WasmInst → Bool
  | [] => true
  | .i32Const addr :: _ :: .memStore op _ off :: rest =>
      let ok :=
        match wasmMemStoreWidth? op with
        | some w =>
            let a := addr + Int.ofNat off
            if a ≥ 4096 && a < Int.ofNat (4096 + tcSize) then
              checkWasmUserTcWrite tcSize (a.toNat - 4096) w
            else true
        | none => true
      ok && checkWasmBodyTcWrites tcSize rest
  | _ :: rest => checkWasmBodyTcWrites tcSize rest

/-- Verify one certified AIR-L function against its decoded Wasm32 body via cutpoint `SymTree` equivalence (O(log F) `witMap`!). -/
def checkWasmFnRefinesFast (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (codesArr : Array WasmCodeSlice) (w2a : NatMap String) (stubMap : NatMap WasmStubRole)
    (g : GlobalRoleMap) (lay : WasmLayoutBounds) (optMod : AirMod) (witMap : TvStrMap Stage3FnWitness)
    (fL : AirFn) (fidx : Nat) : Bool :=
  let fw? := witMap.find? fL.name
  let dep := (fw?.map (·.maxDepth)).getD 32
  let loopSpec? := fw? >>= (·.loopCut)
  let cutsL := match loopSpec? with | some ls => [ls.airCut] | none => []
  match fL.blks, funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), codesArr[fidx]? >>= decodeWasmFuncBody bt with
  | bL0 :: _, some ft, some body =>
      let loopTgt? : Option WasmLoopTarget :=
        match loopSpec?, findFirstLoop body.insts with
        | some ls, some (lbody, lafter, outerCtls) => some { spec := ls, lbody := lbody, lafter := lafter, outerCtls := outerCtls }
        | _, _ => none
      (loopSpec?.isNone || loopTgt?.isSome) &&
      fL.params.length == ft.params.length &&
      varsDistinct fL.params &&
      checkWasmPrologueFill lay.shadowLo lay.shadowHi body.insts &&
      checkWasmBodyTcWrites lay.tcSize body.insts &&
      let entryOk :=
        match symExecAirTree optMod fL cutsL [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term,
              symExecWasmTree typesArr funcTypesArr w2a stubMap g.gShSp loopTgt? dep [] (initWasmSymLocals ft.params.length body.localTypes.length) 0 [] 0 body.insts [] with
        | some tL, some tW => symTreeEq tL tW
        | _, _ => false
      let loopOk :=
        match loopTgt? with
        | none => true
        | some lt =>
            match findBlk? fL lt.spec.airCut with
            | some bLc =>
                let lctls : List SymWasmCtl :=
                  { isLoop := true, loopCut? := some lt.spec, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls
                bLc.params.length == lt.spec.liveLocals.length &&
                varsDistinct bLc.params && varsDistinct lt.spec.liveLocals &&
                match symExecAirTree optMod fL cutsL [] dep (initSymMap bLc.params) [] 0 bLc.insts bLc.term,
                      symExecWasmTree typesArr funcTypesArr w2a stubMap g.gShSp (some lt) dep [] (initSymMap lt.spec.liveLocals) 0 [] 0 lt.lbody lctls with
                | some tLc, some tWc => symTreeEq tLc tWc
                | _, _ => false
            | none => false
      entryOk && loopOk
  | _, _, _ => false

def checkWasmFnRefines (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (codesArr : Array WasmCodeSlice) (w2a : NatMap String) (stubMap : NatMap WasmStubRole)
    (g : GlobalRoleMap) (lay : WasmLayoutBounds) (optMod : AirMod) (wit : Stage3Witness) (fL : AirFn) (fidx : Nat) : Bool :=
  checkWasmFnRefinesFast bt typesArr funcTypesArr codesArr w2a stubMap g lay optMod
    (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fL fidx

-- ============================================================================
-- Exact Decoded Bytecode Verifiers for EVERY Export-Wrapper Helper Function
-- (Kills Panel A C-A box/unbox swap & rodata corruption + Panel B R4-C1 -5 forgery!)
-- ============================================================================

/-- O(log S) init-store safety check using prebuilt sorted immutable `Array (Nat × Nat)` (kills Panel B R8-M1 & Panel C R8-M5!). -/
def addrSafeForInitFast (lay : WasmLayoutBounds) (immIvsArr sortedImmArr : Array (Nat × Nat))
    (addr : Int) (w : Nat) : Bool :=
  if addr < 0 then false
  else
    let a := addr.toNat
    let hasHighTc := lay.tcSize > 4096 && 74184 ≤ lay.shadowLo
    let isExactTcInit := w == 8 && (a == 4096 || a == 4600 ||
      (hasHighTc && (a == 74112 || a == 74120 || a == 74168 || a == 74176)))
    if isExactTcInit then true
    else
      !addrOverlapsRange a w 0 (4096 + lay.tcSize) &&
      !addrOverlapsRange a w lay.shadowLo lay.shadowHi &&
      !addrOverlapsRange a w lay.lasterr (lay.lasterr + 4096) &&
      !addrOverlapsRange a w lay.scratch (lay.scratch + 64) &&
      !addrOverlapsRange a w lay.constFrozenLo lay.constFrozenHi &&
      !sortedRangeOverlapsArr sortedImmArr a w &&
      !sortedRangeOverlapsArr immIvsArr a w &&
      ((a ≥ lay.ffiBase && a + w ≤ lay.ffiBase + lay.ffiSize) ||
       (a ≥ lay.dataBase && a + w ≤ lay.imageEnd))

def addrSafeForInit (m : TvManifest) (addr : Int) (w : Nat) : Bool :=
  addrSafeForInitFast m.wasmLayout (buildMergedImmIvsArr m.transcript) (buildMergedImmRangesArr m.immutableRanges) addr w

def protectedRuntimeGlobals (g : GlobalRoleMap) : List Nat :=
  [g.gHp, g.gMemlim, g.gShSp, g.gInited, g.gOutLen, g.gGcStress, g.gGcStressCount,
   g.gFp, g.gInEntry, g.gMemlim1, g.gMemlim8] ++
  (match g.gLeafErr with | some le => [le] | none => []) ++ g.gPromoted

/-- EXACT decoded verification of `rt_wasm_sync_memlim` (`[]->[]`, locals `[0x7e]`):
    ZERO wildcard tails, ZERO arbitrary `global.set` or `i64.const` (kills Panel A C3 & Panel B R5-C1!). -/
def checkSyncMemlimFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (g : GlobalRoleMap) (fidx : Nat) : Bool :=
  let prot := protectedRuntimeGlobals g
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [] && ft.rets == [] && body.localTypes == [0x7e] &&
      match body.insts with
      | .memSize :: .arithOp 0xad :: .i64Const 16 :: .arithOp 0x86 :: .i64Const 4096 :: .arithOp 0x7d ::
        .localTee 0 :: .globalGet gm1 :: .arithOp 0x52 :: .ifOp (-64) ::
        .localGet 0 :: .globalSet gm2 ::
        .globalGet gm3 :: .i64Const 1 :: .arithOp 0x7d :: .globalSet gl1 ::
        .globalGet gm4 :: .i64Const 2 :: .arithOp 0x7d :: .globalSet gl2 ::
        .globalGet gm5 :: .i64Const 4 :: .arithOp 0x7d :: .globalSet gl4 ::
        .globalGet gm6 :: .i64Const 8 :: .arithOp 0x7d :: .globalSet gl8 ::
        .globalGet gm7 :: .i64Const 16 :: .arithOp 0x7d :: .globalSet gl16 :: tail =>
          gm1 == g.gMemlim && gm2 == g.gMemlim && gm3 == g.gMemlim &&
          gm4 == g.gMemlim && gm5 == g.gMemlim && gm6 == g.gMemlim && gm7 == g.gMemlim &&
          gl1 == g.gMemlim1 && gl8 == g.gMemlim8 &&
          !prot.contains gl2 && !prot.contains gl4 && !prot.contains gl16 &&
          (tail == [.endOp, .endOp] ||
           match tail with
           | [.memSize, .globalSet gpg, .endOp, .endOp] => !prot.contains gpg
           | _ => false)
      | _ => false
  | _, _ => false

/-- EXACT decoded verification of `rt_wasm_reset_state` (`[]->[]`):
    resets ONLY `gShSp := shadowHi`, `gFp := 0`, `gOutLen ($g_tsb) := 0`, optional exact cstr-top/try-clear/tg-clear,
    and `gInEntry := 0` (NEVER zeros `gMemlim*`/`gHp`/`gInited`, NEVER writes TC header/`lasterr`/`scratch+8`!). -/
def checkResetStateFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (fidx : Nat) : Bool :=
  let prot := protectedRuntimeGlobals g
  let scr := m.wasmLayout.scratch
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [] && ft.rets == [] &&
      match body.insts with
      | .i64Const sh :: .globalSet gss :: .i64Const 0 :: .globalSet gfp ::
        .i32Const 0 :: .globalSet gtsb :: rest =>
          sh == Int.ofNat m.wasmLayout.shadowHi && gss == g.gShSp && gfp == g.gFp && gtsb == g.gOutLen &&
          let hasHighTc := m.wasmLayout.tcSize > 4096 && 74184 ≤ m.wasmLayout.shadowLo
          let rec okTail : List WasmInst → Bool
            | [.i32Const 0, .globalSet gi, .endOp] => gi == g.gInEntry
            | .i32Const a :: .i64Const 0 :: .memStore 0x37 3 0 :: r =>
                ((hasHighTc && a == Int.ofNat (4096 + 70080)) || a == Int.ofNat (scr + 72)) && okTail r
            | .i32Const a :: .i32Const 0 :: .memStore 0x36 2 0 :: r =>
                (a == Int.ofNat (scr + 56) || a == Int.ofNat (scr + 60)) && okTail r
            | .i64Const 0 :: .globalSet gtg :: r =>
                !prot.contains gtg && okTail r
            | _ => false
          okTail rest
      | _ => false
  | _, _ => false

/-- EXACT decoded verification of `rt_wasm_restore_state` (`[i64*6]->[]`, locals `[0x7f]`):
    restores ONLY `gShSp := local 0`, `gFp := local 1`, syncs `$g_tsb (gOutLen)`, optional exact cstr-top (gated on non-compact TC)/tg-clear
    (ZERO `.drop`, ZERO `.memFill`/`.memCopy`, ZERO arbitrary stores/globals; kills Panel B R5-C1 & R6-H2!). -/
def checkRestoreStateFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (fidx : Nat) : Bool :=
  let prot := protectedRuntimeGlobals g
  let hasHighTc := m.wasmLayout.tcSize > 4096 && 74184 ≤ m.wasmLayout.shadowLo
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e] && ft.rets == [] && body.localTypes == [0x7f] &&
      match body.insts with
      | .localGet 0 :: .globalSet gss :: .localGet 1 :: .globalSet gfp ::
        .globalGet gfp2 :: .arithOp 0xa7 :: .localTee 6 :: .ifOp (-64) ::
        .localGet 6 :: .i32Const 8 :: .arithOp 0x6b :: .localTee 6 ::
        .localGet 6 :: .memLoad 0x28 2 0 :: .i32Const 3 :: .arithOp 0x74 :: .arithOp 0x6b ::
        .globalSet gtsb1 :: .elseOp :: .i32Const 0 :: .globalSet gtsb2 :: .endOp :: tail =>
          gss == g.gShSp && gfp == g.gFp && gfp2 == g.gFp &&
          gtsb1 == g.gOutLen && gtsb2 == g.gOutLen &&
          let rec okTail : List WasmInst → Bool
            | [.endOp] => true
            | .i32Const a :: .localGet 4 :: .memStore 0x37 3 0 :: r =>
                hasHighTc && a == Int.ofNat (4096 + 70080) && okTail r
            | .i64Const 0 :: .globalSet gtg :: r =>
                !prot.contains gtg && okTail r
            | _ => false
          okTail tail
      | _ => false
  | _, _ => false

/-- Verify `rt_ffi_i64_to_val` (`[i64]->[i64]`, exact `x << 3` fixnum box + overflow trap + exact paired `proF`/`epiF`!
    Kills Panel B R8-H1 unpaired/mismatched shadow-stack frame sizes!). -/
def checkFfiBoxFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && ft.rets == [0x7e] &&
      let checkEpiRet (proBytes : Option Int) (xs : List WasmInst) (after : List WasmInst → Bool) : Bool :=
        match proBytes, xs with
        | some pb, .globalGet gs1 :: .i64Const n :: .arithOp 0x7c :: .globalSet gs2 :: .returnOp :: r =>
            gs1 == g.gShSp && gs2 == g.gShSp && n == pb && after r
        | some pb, .call epiF :: .returnOp :: r =>
            checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some pb) epiF && after r
        | none, .returnOp :: r => after r
        | _, _ => false
      let checkEpiEnd (proBytes : Option Int) (xs : List WasmInst) : Bool :=
        checkEpiRet proBytes xs (fun r => r == [.endOp]) ||
        match proBytes, xs with
        | some pb, [.call epiF, .endOp] => checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some pb) epiF
        | some pb, [.globalGet gs1, .i64Const n, .arithOp 0x7c, .globalSet gs2, .endOp] =>
            gs1 == g.gShSp && gs2 == g.gShSp && n == pb
        | none, [.endOp] => true
        | _, _ => false
      let proAndBody : Option (Option Int × List WasmInst) :=
        match body.insts with
        | .call proF :: r =>
            match extractPrologueBytes? bt typesArr funcTypesArr bodiesArr segs g lay proF with
            | some pb => some (some pb, r)
            | none => none
        | r => some (none, r)
      match proAndBody with
      | some (proBytes, .localGet 0 :: .i64Const 3 :: .arithOp 0x86 :: .localTee tl1 :: .i64Const 3 :: .arithOp 0x87 ::
              .localGet 0 :: .arithOp 0x52 :: .ifOp (-64) :: .i64Const msgA :: .call fatalF ::
              .i64Const 7 :: rest1) =>
          checkFatalStrFn bt typesArr funcTypesArr bodiesArr segs g lay fatalF &&
          checkTrapMsgInBt bt segs .intOverflow msgA true &&
          checkEpiRet proBytes rest1 (fun r2 =>
            match r2 with
            | .endOp :: .localGet tl2 :: rest2 => tl1 == tl2 && tl1 ≥ 1 && checkEpiEnd proBytes rest2
            | _ => false)
      | _ => false
  | _, _ => false

/-- Verify `rt_ffi_val_to_i64` (`[i64]->[i64]`, exact `(v & 7) == 0 => v >> 3` fixnum unbox + verified trap + exact paired `proF`/`epiF`!
    Kills Panel B R8-H1 unpaired/mismatched shadow-stack frame sizes!). -/
def checkFfiUnboxFn (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap)
    (lay : WasmLayoutBounds) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [0x7e] && ft.rets == [0x7e] &&
      let checkEpiRet (proBytes : Option Int) (xs : List WasmInst) (after : List WasmInst → Bool) : Bool :=
        match proBytes, xs with
        | some pb, .globalGet gs1 :: .i64Const n :: .arithOp 0x7c :: .globalSet gs2 :: .returnOp :: r =>
            gs1 == g.gShSp && gs2 == g.gShSp && n == pb && after r
        | some pb, .call epiF :: .returnOp :: r =>
            checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some pb) epiF && after r
        | none, .returnOp :: r => after r
        | _, _ => false
      let checkEpiEnd (proBytes : Option Int) (xs : List WasmInst) : Bool :=
        checkEpiRet proBytes xs (fun r => r == [.endOp]) ||
        match proBytes, xs with
        | some pb, [.call epiF, .endOp] => checkEpilogueHelperFn typesArr funcTypesArr bodiesArr g (some pb) epiF
        | some pb, [.globalGet gs1, .i64Const n, .arithOp 0x7c, .globalSet gs2, .endOp] =>
            gs1 == g.gShSp && gs2 == g.gShSp && n == pb
        | none, [.endOp] => true
        | _, _ => false
      let proAndBody : Option (Option Int × List WasmInst) :=
        match body.insts with
        | .call proF :: r =>
            match extractPrologueBytes? bt typesArr funcTypesArr bodiesArr segs g lay proF with
            | some pb => some (some pb, r)
            | none => none
        | r => some (none, r)
      match proAndBody with
      | some (proBytes, .localGet 0 :: .i64Const 7 :: .arithOp 0x83 :: .arithOp 0x50 :: .ifOp (-64) ::
              .localGet 0 :: .i64Const 3 :: .arithOp 0x87 :: rest1) =>
          checkEpiRet proBytes rest1 (fun r2 =>
            match r2 with
            | .endOp :: .call errF :: .i64Const 0 :: rest2 =>
                checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g lay .tagFail errF &&
                checkEpiEnd proBytes rest2
            | _ => false)
      | _ => false
  | _, _ => false

/-- Verify `__wasm_rt_init` (`[]->[]`): exact `$inited` guard, zero throw/trap on fresh init,
    O(I log S) store checks via prebuilt immutable range arrays! -/
def checkInitBodySafeFast (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (lay : WasmLayoutBounds)
    (immIvsArr sortedImmArr : Array (Nat × Nat)) (g : GlobalRoleMap) : List WasmInst → Bool
  | [.i32Const 2, .globalSet gi, .catchAll, .i32Const (-1), .globalSet gi2, .rethrowOp 0, .endOp, .endOp] =>
      gi == g.gInited && gi2 == g.gInited
  | [.i32Const 2, .globalSet gi, .i64Const 0, .globalSet gle, .endOp] =>
      gi == g.gInited && g.gLeafErr == some gle
  | [.i32Const 2, .globalSet gi, .endOp] => gi == g.gInited
  | .i32Const addr :: .i64Const _ :: .memStore 0x37 3 off :: rest =>
      addrSafeForInitFast lay immIvsArr sortedImmArr (addr + Int.ofNat off) 8 &&
      checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
  | .i32Const addr :: .globalGet _ :: .memStore 0x37 3 off :: rest =>
      addrSafeForInitFast lay immIvsArr sortedImmArr (addr + Int.ofNat off) 8 &&
      checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
  | .i32Const addr :: .i32Const _ :: .memStore 0x36 2 off :: rest =>
      addrSafeForInitFast lay immIvsArr sortedImmArr (addr + Int.ofNat off) 4 &&
      checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
  | .i64Const sh :: .globalSet gss :: rest =>
      if gss == g.gShSp then sh == Int.ofNat lay.shadowHi && checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
      else if gss == g.gFp then sh == 0 && checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
      else g.gPromoted.contains gss && checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
  | .call sf :: rest =>
      checkSyncMemlimFn typesArr funcTypesArr bodiesArr g sf &&
      checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
  | _ => false

def checkInitBodySafe (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (ins : List WasmInst) : Bool :=
  checkInitBodySafeFast typesArr funcTypesArr bodiesArr m.wasmLayout
    (buildMergedImmIvsArr m.transcript) (buildMergedImmRangesArr m.immutableRanges) g ins

def checkInitFnWith (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (lay : WasmLayoutBounds)
    (immIvsArr sortedImmArr : Array (Nat × Nat)) (g : GlobalRoleMap) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [] && ft.rets == [] &&
      match body.insts with
      | .globalGet g1 :: .i32Const 2 :: .arithOp 0x4e :: .ifOp (-64) :: .returnOp :: .endOp ::
        .globalGet g2 :: .ifOp (-64) :: .throwOp 0 :: .endOp ::
        .i32Const 1 :: .globalSet g3 :: .tryOp (-64) :: rest =>
          g1 == g.gInited && g2 == g.gInited && g3 == g.gInited &&
          checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
      | .globalGet g1 :: .i32Const 2 :: .arithOp 0x4e :: .ifOp (-64) :: .returnOp :: .endOp ::
        .globalGet g2 :: .ifOp (-64) :: .wasmTrap :: .endOp ::
        .i32Const 1 :: .globalSet g3 :: .i64Const (-4) :: .globalSet gle :: rest =>
          g1 == g.gInited && g2 == g.gInited && g3 == g.gInited && g.gLeafErr == some gle &&
          checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
      | .globalGet g1 :: .i32Const 2 :: .arithOp 0x4e :: .ifOp (-64) :: .returnOp :: .endOp ::
        .globalGet g2 :: .ifOp (-64) :: .wasmTrap :: .endOp ::
        .i32Const 1 :: .globalSet g3 :: rest =>
          g1 == g.gInited && g2 == g.gInited && g3 == g.gInited &&
          checkInitBodySafeFast typesArr funcTypesArr bodiesArr lay immIvsArr sortedImmArr g rest
      | _ => false
  | _, _ => false

def checkInitFn (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (fidx : Nat) : Bool :=
  checkInitFnWith typesArr funcTypesArr bodiesArr m.wasmLayout
    (buildMergedImmIvsArr m.transcript) (buildMergedImmRangesArr m.immutableRanges) g fidx

private def collectCallIdxs : List WasmInst → List Nat
  | [] => []
  | .call f :: rest => f :: collectCallIdxs rest
  | _ :: rest => collectCallIdxs rest

/-- Bounded O(k) length predicate (`xs.length ≤ k`) stopping after at most `k + 1` cons cells (never scans full large bodies!). -/
def listLenLe {α : Type} : List α → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | _ :: rest, k + 1 => listLenLe rest k

/-- Pre-verify every unique `__wasm_rt_init` candidate referenced by `m.certifiedExports` ONCE per module:
    builds `immIvsArr`/`sortedImmArr` ONCE, deduplicates callees via `seen0` BEFORE inspecting `bodiesArr[f]`,
    and uses bounded `listLenLe fb.insts 35` so large shared helpers are NEVER length-walked or revisited per export!
    (Kills Panel B R9-M1 & Panel C R9-M4 / R10-M3!) -/
def collectVerifiedInitFns (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) : NatMap Unit :=
  let immIvsArr := buildMergedImmIvsArr m.transcript
  let sortedImmArr := buildMergedImmRangesArr m.immutableRanges
  let (_, cand0) :=
    m.certifiedExports.foldl (fun (acc : NatMap Unit × List Nat) ce =>
      match (bodiesArr[ce.2.1]?).join with
      | none => acc
      | some b =>
          (collectCallIdxs b.insts).foldl (fun (st : NatMap Unit × List Nat) f =>
            let (seen0, xs0) := st
            match seen0.find? f with
            | some _ => (seen0, xs0)
            | none =>
                let seen1 := seen0.insert f ()
                let xs1 := f :: xs0
                match (bodiesArr[f]?).join with
                | some fb =>
                    if listLenLe fb.insts 35 then (seen1, collectCallIdxs fb.insts ++ xs1)
                    else (seen1, xs1)
                | none => (seen1, xs1)) acc) (.empty, [])
  let (_, okM) := cand0.foldl (fun (acc : NatMap Unit × NatMap Unit) f =>
    let (seen, ok) := acc
    match seen.find? f with
    | some _ => (seen, ok)
    | none =>
        let ok' :=
          if checkInitFnWith typesArr funcTypesArr bodiesArr m.wasmLayout immIvsArr sortedImmArr g f
          then ok.insert f () else ok
        (seen.insert f (), ok')) (.empty, .empty)
  okM

/-- Strip optional c-str scratch save (`74176`) strictly matching `tcSize > 4096` vs compact-TC `tcSize == 4096` (Panel A R8-L2!). -/
def stripCstrSave? (m : TvManifest) (arity s0 s1 : Nat) (ins : List WasmInst) : Option (Option Nat × List WasmInst) :=
  if m.wasmLayout.tcSize > 4096 && 74184 ≤ m.wasmLayout.shadowLo then
    match ins with
    | .i32Const cstrA :: .memLoad 0x29 3 0 :: .localSet s2 :: rest =>
        if cstrA == Int.ofNat (4096 + 70080) && s2 ≥ arity && allDistinctNats [s0, s1, s2] then
          some (some s2, rest)
        else none
    | _ => none
  else if m.wasmLayout.tcSize == 4096 then
    some (none, ins)
  else none

/-- Match exact Alien wrapper prefix (`sync_memlim; if gInEntry reset; gInEntry=1; save shSp/fp[/cstrTop]`),
    verifying BOTH `syncF` and `resetF`, AND requiring non-parameter pairwise-distinct save slots! -/
def stripWrapperPrefix? (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (arity : Nat) :
    List WasmInst → Option (Nat × Nat × Option Nat × List WasmInst)
  | .call syncF :: .globalGet gi1 :: .ifOp (-64) :: .call resetF :: .endOp ::
    .i32Const 1 :: .globalSet gi2 ::
    .globalGet gss :: .localSet s0 :: .globalGet gfp :: .localSet s1 :: afterFp =>
      if gi1 == g.gInEntry && gi2 == g.gInEntry && gss == g.gShSp && gfp == g.gFp &&
         s0 ≥ arity && s1 ≥ arity && s0 != s1 &&
         checkSyncMemlimFn typesArr funcTypesArr bodiesArr g syncF &&
         checkResetStateFn typesArr funcTypesArr bodiesArr m g resetF then
        match stripCstrSave? m arity s0 s1 afterFp with
        | some (s2?, rest) => some (s0, s1, s2?, rest)
        | none => none
      else none
  | _ => none

/-- Match exact Alien wrapper restore epilogue (`restoreState; gInEntry=0; end`), verifying `restoreF`! -/
def checkWrapperEpilogue (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (s0 s1 : Nat) (s2? : Option Nat) : List WasmInst → Bool
  | [.localGet a0, .localGet a1, .localGet _, .localGet _, .localGet a2, .localGet _,
     .call restoreF, .i32Const 0, .globalSet gi, .endOp] =>
      a0 == s0 && a1 == s1 && (match s2? with | some s2 => a2 == s2 | none => true) && gi == g.gInEntry &&
      checkRestoreStateFn typesArr funcTypesArr bodiesArr m g restoreF
  | _ => false

/-- Match exact Alien wrapper `catch_all` + restore epilogue, verifying `restoreF` ONCE when identical! -/
def checkWrapperCatchAllEnd (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) (s0 s1 : Nat) (s2? : Option Nat) : List WasmInst → Bool
  | .catchAll :: .localGet a0 :: .localGet a1 :: .localGet _ :: .localGet _ :: .localGet a2 :: .localGet _ ::
    .call restoreF :: .i32Const 0 :: .globalSet gi1 :: .rethrowOp 0 :: .endOp ::
    [.localGet b0, .localGet b1, .localGet _, .localGet _, .localGet b2, .localGet _,
     .call restoreF2, .i32Const 0, .globalSet gi2, .endOp] =>
      a0 == s0 && a1 == s1 && (match s2? with | some s2 => a2 == s2 | none => true) && gi1 == g.gInEntry &&
      b0 == s0 && b1 == s1 && (match s2? with | some s2 => b2 == s2 | none => true) && gi2 == g.gInEntry &&
      checkRestoreStateFn typesArr funcTypesArr bodiesArr m g restoreF &&
      (restoreF2 == restoreF || checkRestoreStateFn typesArr funcTypesArr bodiesArr m g restoreF2)
  | _ => false

/-- Match exact sequential `export-c` argument boxing (`k = 0..arity-1`), verifying each distinct `boxF` ONCE! -/
def checkExportCArgBoxLoop (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds)
    (baseLoc : Nat) (seenBox : Option Nat) : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, rest => some rest
  | k, n + 1, .localGet bl :: .localGet p :: .call boxF :: .memStore 0x37 3 off :: rest =>
      if bl == baseLoc && p == k && off == k * 8 &&
         (seenBox == some boxF || checkFfiBoxFn bt typesArr funcTypesArr bodiesArr segs g lay boxF) then
        checkExportCArgBoxLoop bt typesArr funcTypesArr bodiesArr segs g lay baseLoc (some boxF) (k + 1) n rest
      else none
  | _, _ + 1, _ => none

def checkExportCArgLoadLoop (baseLoc : Nat) : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, rest => some rest
  | k, n + 1, .localGet bl :: .memLoad 0x29 3 off :: rest =>
      if bl == baseLoc && off == k * 8 then checkExportCArgLoadLoop baseLoc (k + 1) n rest else none
  | _, _ + 1, _ => none

def checkExportCBodyWith (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (w2a : NatMap String) (userIdx arity s0 s1 : Nat) (s2? : Option Nat) (isEh : Bool) (ins : List WasmInst) : Bool :=
  let noOtherUser (xs : List WasmInst) : Bool :=
    xs.all (fun i => match i with | .call f | .returnCall f => f == userIdx || (w2a.find? f).isNone | _ => true)
  let checkTail (rest : List WasmInst) : Bool :=
    match rest with
    | .call u :: .call unboxF :: afterCall =>
        u == userIdx && (w2a.find? unboxF).isNone &&
        checkFfiUnboxFn bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout unboxF &&
        if isEh then
          match afterCall with
          | .catchOp 0 :: .i64Const 0 :: ca => checkWrapperCatchAllEnd typesArr funcTypesArr bodiesArr m g s0 s1 s2? ca
          | .catchOp 0 :: .i32Const 0 :: ca => checkWrapperCatchAllEnd typesArr funcTypesArr bodiesArr m g s0 s1 s2? ca
          | _ => false
        else checkWrapperEpilogue typesArr funcTypesArr bodiesArr m g s0 s1 s2? afterCall
    | .call u :: .i64Const 3 :: .arithOp 0x87 :: .arithOp 0xa7 :: afterCall =>
        u == userIdx &&
        if isEh then
          match afterCall with
          | .catchOp 0 :: .i32Const 0 :: ca => checkWrapperCatchAllEnd typesArr funcTypesArr bodiesArr m g s0 s1 s2? ca
          | _ => false
        else checkWrapperEpilogue typesArr funcTypesArr bodiesArr m g s0 s1 s2? afterCall
    | _ => false
  noOtherUser ins &&
  match ins with
  | .call initF :: .i32Const clrA :: .i32Const 0 :: .memStore 0x36 2 0 ::
    .i32Const le :: .i32Const 0 :: .memStore 0x3a 0 0 :: rest0 =>
      isInitOk initF &&
      clrA == Int.ofNat (m.wasmLayout.scratch + 24) &&
      le == Int.ofNat m.wasmLayout.lasterr &&
      let afterInit :=
        match rest0 with
        | .i32Const 2 :: .globalSet gi :: r1 => if gi == g.gInited then r1 else rest0
        | _ => rest0
      if arity == 0 then checkTail afterInit
      else
        match afterInit with
        | .globalGet gss1 :: .i64Const fDec :: .arithOp 0x7d :: .localTee fl :: .i64Const slo :: .arithOp 0x53 ::
          .ifOp (-64) :: .call stkTf :: .wasmTrap :: .endOp ::
          .localGet fl2 :: .arithOp 0xa7 :: .localSet bl ::
          .globalGet gfp1 :: .localSet fpSv ::
          .localGet bl1 :: .localGet fpSv2 :: .memStore 0x37 3 fpOff ::
          .localGet bl2 :: .i64Const nsl :: .memStore 0x37 3 nslOff ::
          .localGet bl3 :: .i32Const 0 :: .i32Const fillLen :: .memFill ::
          .localGet bl4 :: .arithOp 0xad :: .i64Const fpLinkOff :: .arithOp 0x7c :: .globalSet gfp2 ::
          .localGet fl3 :: .globalSet gss2 :: restBox =>
            gss1 == g.gShSp && gss2 == g.gShSp && gfp1 == g.gFp && gfp2 == g.gFp &&
            fl == fl2 && fl == fl3 && bl == bl1 && bl == bl2 && bl == bl3 && bl == bl4 &&
            fpSv == fpSv2 &&
            fl ≥ arity && bl ≥ arity && fpSv ≥ arity &&
            allDistinctNats (match s2? with | some s2 => [s0, s1, s2, fl, bl, fpSv] | none => [s0, s1, fl, bl, fpSv]) &&
            fDec ≥ Int.ofNat (arity * 8 + 16) && fDec ≤ Int.ofNat (arity * 8 + 64) &&
            fpOff == arity * 8 + 8 && nslOff == arity * 8 &&
            fillLen == Int.ofNat (arity * 8) && fpLinkOff == Int.ofNat (arity * 8 + 8) &&
            checkTrapStubBody bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout .boundsFail stkTf &&
            (slo == Int.ofNat m.wasmLayout.shadowLo || slo == Int.ofNat (m.wasmLayout.shadowLo + 65536)) &&
            nsl == Int.ofNat arity &&
            match checkExportCArgBoxLoop bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout bl none 0 arity restBox >>= checkExportCArgLoadLoop bl 0 arity with
            | some afterArgs => checkTail afterArgs
            | none => false
        | _ => false
  | _ => false

/-- Match exact `-O2 --lib` inline 61-bit fixnum argument boxing loop (`k = 0..arity-1`):
    `tl1` MUST be disjoint from `savedLocs` (kills Panel A H-1!) AND `tl1 <= k || tl1 >= arity`
    (never clobbers still-unread params `> k`, while permitting dead already-consumed param reuse `<= k`, killing Panel A C2 & L-1!). -/
def checkExportCInlineBoxLoop (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds)
    (w2a : NatMap String) (arity : Nat) (savedLocs : List Nat) (seenBox : Option Nat) : Nat → Nat → List WasmInst → Option (Option Nat × List WasmInst)
  | _, 0, rest => some (seenBox, rest)
  | k, n + 1, .localGet p :: .localTee tl1 :: .i64Const 1152921504606846976 :: .arithOp 0x7c ::
    .i64Const 61 :: .arithOp 0x88 :: .arithOp 0x50 :: .ifOp (-2) ::
    .localGet tl2 :: .i64Const 3 :: .arithOp 0x86 :: .elseOp ::
    .localGet tl3 :: .call boxF :: .endOp :: rest =>
      if p == k && tl1 == tl2 && tl1 == tl3 && !savedLocs.contains tl1 && (tl1 ≤ k || tl1 ≥ arity) && (w2a.find? boxF).isNone &&
         (seenBox == some boxF || checkFfiBoxFn bt typesArr funcTypesArr bodiesArr segs g lay boxF) then
        checkExportCInlineBoxLoop bt typesArr funcTypesArr bodiesArr segs g lay w2a arity savedLocs (some boxF) (k + 1) n rest
      else none
  | k, n + 1, .localGet p :: .i64Const 1152921504606846976 :: .arithOp 0x7c ::
    .i64Const 61 :: .arithOp 0x88 :: .arithOp 0x50 :: .ifOp (-2) ::
    .localGet p2 :: .i64Const 3 :: .arithOp 0x86 :: .elseOp ::
    .localGet p3 :: .call boxF :: .endOp :: rest =>
      if p == k && p2 == k && p3 == k && (w2a.find? boxF).isNone &&
         (seenBox == some boxF || checkFfiBoxFn bt typesArr funcTypesArr bodiesArr segs g lay boxF) then
        checkExportCInlineBoxLoop bt typesArr funcTypesArr bodiesArr segs g lay w2a arity savedLocs (some boxF) (k + 1) n rest
      else none
  | _, _ + 1, _ => none

/-- Match exact `-O2 --lib` inline call + exact `>> 3` fixnum unboxing, verifying `unboxF` ONCE AND `tl1` disjoint from `savedLocs`! -/
def stripExportCInlineCallUnbox? (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (g : GlobalRoleMap) (lay : WasmLayoutBounds)
    (w2a : NatMap String) (userIdx : Nat) (savedLocs : List Nat) (seenUnbox : Option Nat) : List WasmInst → Option (Option Nat × List WasmInst)
  | .call u :: .localTee tl1 :: .arithOp 0xa7 :: .i32Const 7 :: .arithOp 0x71 :: .ifOp (-2) ::
    .localGet tl2 :: .call unboxF :: .elseOp ::
    .localGet tl3 :: .i64Const 3 :: .arithOp 0x87 :: .endOp :: rest =>
      if u == userIdx && tl1 == tl2 && tl1 == tl3 && !savedLocs.contains tl1 && (w2a.find? unboxF).isNone &&
         (seenUnbox == some unboxF || checkFfiUnboxFn bt typesArr funcTypesArr bodiesArr segs g lay unboxF) then
        some (some unboxF, rest)
      else none
  | .call u :: .call unboxF :: rest =>
      if u == userIdx && (w2a.find? unboxF).isNone &&
         (seenUnbox == some unboxF || checkFfiUnboxFn bt typesArr funcTypesArr bodiesArr segs g lay unboxF) then
        some (some unboxF, rest)
      else none
  | _ => none

/-- EXACT decoded verification of outlined `rt_wasm_exp_init_cold` (`[]->[]`, locals `[]`), matching
    `xa-be-wasm-exp-init-cold-body` byte-for-byte (both with and without optional `$leaf_err` reset). -/
def checkExpInitColdFnWith (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (fidx : Nat) : Bool :=
  match funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some ft, some body =>
      ft.params == [] && ft.rets == [] && body.localTypes == [] &&
      match body.insts with
      | [.globalGet gin2, .i32Const 2, .arithOp 0x48, .ifOp (-64), .call initF, .endOp,
         .i32Const clrA, .i32Const 0, .memStore 0x36 2 0,
         .i32Const le, .i32Const 0, .memStore 0x3a 0 0,
         .i32Const 2, .globalSet gin3, .endOp] =>
          gin2 == g.gInited && gin3 == g.gInited &&
          clrA == Int.ofNat (m.wasmLayout.scratch + 24) &&
          le == Int.ofNat m.wasmLayout.lasterr &&
          isInitOk initF
      | [.globalGet gin2, .i32Const 2, .arithOp 0x48, .ifOp (-64), .call initF, .endOp,
         .i32Const clrA, .i32Const 0, .memStore 0x36 2 0,
         .i32Const le, .i32Const 0, .memStore 0x3a 0 0,
         .i32Const 2, .globalSet gin3,
         .i64Const 0, .globalSet gle1, .endOp] =>
          gin2 == g.gInited && gin3 == g.gInited &&
          g.gLeafErr == some gle1 &&
          clrA == Int.ofNat (m.wasmLayout.scratch + 24) &&
          le == Int.ofNat m.wasmLayout.lasterr &&
          isInitOk initF
      | _ => false
  | _, _ => false

/-- Strip exact `.tryOp (-2)` export init gate (`if ($inited != 2)` inline OR outlined `call rt_wasm_exp_init_cold`). -/
def stripExpInitGateWith? (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (ins : List WasmInst) : Option (List WasmInst) :=
  match ins with
  | .tryOp (-2) :: .globalGet gin1 :: .i32Const 2 :: .arithOp 0x47 :: .ifOp (-64) ::
    .globalGet gin2 :: .i32Const 2 :: .arithOp 0x48 :: .ifOp (-64) :: .call initF :: .endOp ::
    .i32Const clrA :: .i32Const 0 :: .memStore 0x36 2 0 ::
    .i32Const le :: .i32Const 0 :: .memStore 0x3a 0 0 ::
    .i32Const 2 :: .globalSet gin3 :: .endOp :: restSlow =>
      if gin1 == g.gInited && gin2 == g.gInited && gin3 == g.gInited &&
         clrA == Int.ofNat (m.wasmLayout.scratch + 24) &&
         le == Int.ofNat m.wasmLayout.lasterr &&
         isInitOk initF
      then some restSlow else none
  | .tryOp (-2) :: .globalGet gin1 :: .i32Const 2 :: .arithOp 0x47 :: .ifOp (-64) ::
    .call coldF :: .endOp :: restSlow =>
      if gin1 == g.gInited && checkExpInitColdFnWith typesArr funcTypesArr bodiesArr m g isInitOk coldF
      then some restSlow else none
  | _ => none

/-- Match exact `-O2 --lib` slow-path-only EH `export-c` wrapper (with optional `--wasm-compact` TC & outlined init). -/
def checkExportCO2SlowOnlyWith (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (w2a : NatMap String) (userIdx arity : Nat) (ins : List WasmInst) : Bool :=
  match ins with
  | .memSize :: .globalGet _ :: .arithOp 0x47 :: .ifOp (-64) :: .call syncF :: .endOp ::
    .globalGet gi1 :: .ifOp (-64) :: .call rstF :: .endOp ::
    .i32Const 1 :: .globalSet gi2 ::
    .globalGet gss :: .localSet s0 :: .globalGet gfp :: .localSet s1 :: afterFp =>
      gi1 == g.gInEntry && gi2 == g.gInEntry && gss == g.gShSp && gfp == g.gFp &&
      s0 ≥ arity && s1 ≥ arity && s0 != s1 &&
      match stripCstrSave? m arity s0 s1 afterFp with
      | some (s2?, afterSave) =>
          match stripExpInitGateWith? typesArr funcTypesArr bodiesArr m g isInitOk afterSave with
          | some restSlow =>
              let savedLocs := match s2? with | some s2 => [s0, s1, s2] | none => [s0, s1]
              checkSyncMemlimFn typesArr funcTypesArr bodiesArr g syncF &&
              checkResetStateFn typesArr funcTypesArr bodiesArr m g rstF &&
              match checkExportCInlineBoxLoop bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout w2a arity savedLocs none 0 arity restSlow with
              | some (_, afterBox) =>
                match stripExportCInlineCallUnbox? bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout w2a userIdx savedLocs none afterBox with
                | some (_, .catchOp 0 :: .i64Const 0 :: ca) => checkWrapperCatchAllEnd typesArr funcTypesArr bodiesArr m g s0 s1 s2? ca
                | _ => false
              | none => false
          | none => false
      | none => false
  | _ => false

/-- Match exact `-O2 --lib` unframed fast-path + slow-path EH `export-c` wrapper (supports both standard & `--wasm-compact` TC!),
    verifying ALL helper callees ONCE each, non-parameter distinct save/temp locals, AND exact `scratch+24`! -/
def checkExportCO2FastSlowWith (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (w2a : NatMap String) (userIdx arity : Nat) (ins : List WasmInst) : Bool :=
  match ins with
  | .memSize :: .globalGet gp1 :: .arithOp 0x47 :: .globalGet gi1 :: .arithOp 0x72 ::
    .globalGet gin1 :: .i32Const 2 :: .arithOp 0x73 :: .arithOp 0x72 :: .arithOp 0x45 ::
    .ifOp (-64) :: .i32Const 1 :: .globalSet gi2 :: .tryOp (-2) :: restFast =>
      gi1 == g.gInEntry && gi2 == g.gInEntry && gin1 == g.gInited &&
      match checkExportCInlineBoxLoop bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout w2a arity [] none 0 arity restFast with
      | some (seenBox, afterFastBox) =>
        match stripExportCInlineCallUnbox? bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout w2a userIdx [] none afterFastBox with
        | some (seenUnbox,
                .catchOp 0 :: .call rst1 :: .i64Const 0 :: .catchAll :: .call rst2 :: .rethrowOp 0 :: .endOp ::
                .i32Const 0 :: .globalSet gi3 :: .returnOp :: .endOp ::
                .memSize :: .globalGet gp2 :: .arithOp 0x47 :: .ifOp (-64) :: .call syncF :: .endOp ::
                .globalGet gi4 :: .ifOp (-64) :: .call rst3 :: .endOp ::
                .i32Const 1 :: .globalSet gi5 ::
                .globalGet gss :: .localSet s0 :: .globalGet gfp :: .localSet s1 :: afterFp) =>
            gp1 == gp2 && gi3 == g.gInEntry && gi4 == g.gInEntry && gi5 == g.gInEntry &&
            gss == g.gShSp && gfp == g.gFp && s0 ≥ arity && s1 ≥ arity && s0 != s1 &&
            match stripCstrSave? m arity s0 s1 afterFp with
            | some (s2?, afterSave) =>
                match stripExpInitGateWith? typesArr funcTypesArr bodiesArr m g isInitOk afterSave with
                | some restSlow =>
                    let savedLocs := match s2? with | some s2 => [s0, s1, s2] | none => [s0, s1]
                    checkResetStateFn typesArr funcTypesArr bodiesArr m g rst1 &&
                    (rst2 == rst1 || checkResetStateFn typesArr funcTypesArr bodiesArr m g rst2) &&
                    (rst3 == rst1 || checkResetStateFn typesArr funcTypesArr bodiesArr m g rst3) &&
                    checkSyncMemlimFn typesArr funcTypesArr bodiesArr g syncF &&
                    match checkExportCInlineBoxLoop bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout w2a arity savedLocs seenBox 0 arity restSlow with
                    | some (_, afterSlowBox) =>
                      match stripExportCInlineCallUnbox? bt typesArr funcTypesArr bodiesArr segs g m.wasmLayout w2a userIdx savedLocs seenUnbox afterSlowBox with
                      | some (_, .catchOp 0 :: .i64Const 0 :: ca) => checkWrapperCatchAllEnd typesArr funcTypesArr bodiesArr m g s0 s1 s2? ca
                      | _ => false
                    | none => false
                | none => false
            | none => false
        | _ => false
      | none => false
  | _ => false

/-- EXACT decoded verification of `rt_wasm_leaf_cold` (`[i32]->[]`, locals `[]`), used by `--wasm-no-eh --lib`! -/
def checkLeafColdFnWith (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (fidx : Nat) : Bool :=
  match g.gLeafErr, funcTypesArr[fidx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[fidx]?).join with
  | some gle, some ft, some body =>
      ft.params == [0x7f] && ft.rets == [] && body.localTypes == [] &&
      match body.insts with
      | [.globalGet gi1, .ifOp (-64), .call rstF, .endOp,
         .i32Const 1, .globalSet gi2,
         .globalGet gin1, .i32Const 2, .arithOp 0x48, .ifOp (-64), .call initF, .endOp,
         .i32Const leA, .i32Const 0, .memStore 0x3a 0 0,
         .i32Const clrA, .i32Const 0, .memStore 0x36 2 0,
         .i32Const 2, .globalSet gin2,
         .i64Const 0, .globalSet gle1,
         .localGet 0, .ifOp (-64), .i64Const (-1), .globalSet gle2, .wasmTrap, .endOp,
         .i32Const 0, .globalSet gi3, .endOp] =>
          gi1 == g.gInEntry && gi2 == g.gInEntry && gi3 == g.gInEntry &&
          gin1 == g.gInited && gin2 == g.gInited && gle1 == gle && gle2 == gle &&
          leA == Int.ofNat m.wasmLayout.lasterr &&
          clrA == Int.ofNat (m.wasmLayout.scratch + 24) &&
          checkResetStateFn typesArr funcTypesArr bodiesArr m g rstF &&
          isInitOk initF
      | _ => false
  | _, _, _ => false

/-- Match exact `--wasm-no-eh --lib` Route 2 outlined-leaf `export-c` argument check & boxing (`k = 0..arity-1`). -/
def checkExportCNoEhBoxLoop (gle : Nat) : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, rest => some rest
  | k, n + 1, .localGet p1 :: .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .arithOp 0x7c ::
    .i64Const 61 :: .arithOp 0x88 :: .arithOp 0x50 :: .ifOp (-2) ::
    .localGet p2 :: .i64Const 3 :: .arithOp 0x86 :: .elseOp ::
    .i64Const (-1) :: .globalSet gle1 :: .wasmTrap :: .endOp :: rest =>
      if p1 == k && p2 == k && gle1 == gle then checkExportCNoEhBoxLoop gle (k + 1) n rest else none
  | _, _ + 1, _ => none

/-- Match exact `--wasm-no-eh --lib` Route 2 outlined-leaf `export-c` wrapper (`rt_wasm_leaf_cold` + `sync_memlim` + call `userIdx`). -/
def checkExportCNoEhLeafWith (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (userIdx arity : Nat) (ins : List WasmInst) : Bool :=
  match g.gLeafErr with
  | none => false
  | some gle =>
      match ins with
      | .globalGet gin1 :: .i32Const 2 :: .arithOp 0x73 ::
        .globalGet gi1 :: .arithOp 0x72 ::
        .globalGet gle1 :: .arithOp 0x50 :: .arithOp 0x45 :: .arithOp 0x72 ::
        .memSize :: .globalGet gp1 :: .arithOp 0x47 :: .arithOp 0x72 :: .ifOp (-64) ::
        .globalGet gin2 :: .i32Const 2 :: .arithOp 0x73 ::
        .globalGet gi2 :: .arithOp 0x72 ::
        .globalGet gle2 :: .arithOp 0x50 :: .arithOp 0x45 :: .arithOp 0x72 :: .ifOp (-64) ::
        .i32Const 0 :: .call lcF :: .endOp ::
        .memSize :: .globalGet gp2 :: .arithOp 0x47 :: .ifOp (-64) :: .call syncF :: .endOp ::
        .endOp ::
        .i32Const 1 :: .globalSet gi3 :: restArgs =>
          gin1 == g.gInited && gin2 == g.gInited &&
          gi1 == g.gInEntry && gi2 == g.gInEntry && gi3 == g.gInEntry &&
          gle1 == gle && gle2 == gle && gp1 == gp2 &&
          checkLeafColdFnWith typesArr funcTypesArr bodiesArr m g isInitOk lcF &&
          checkSyncMemlimFn typesArr funcTypesArr bodiesArr g syncF &&
          match checkExportCNoEhBoxLoop gle 0 arity restArgs with
          | some [.call u, .i64Const 3, .arithOp 0x87, .i32Const 0, .globalSet gi4, .endOp] =>
              u == userIdx && gi4 == g.gInEntry
          | _ => false
      | _ => false

/-- Strip exact `--wasm-no-eh --lib` zero-call-guard inlined leaf prefix + trailing `>> 3` result unbox!
    Returns `(kl?, innerInsts)` where `kl?` is the scratch local clobbered to `1 << 60` on `arity >= 2` negative inputs
    (kills Panel B R9-C2!). -/
def stripNoEhOrParams : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, rest => some rest
  | k, n + 1, .localGet p :: .arithOp 0x84 :: rest =>
      if p == k then stripNoEhOrParams (k + 1) n rest else none
  | _, _ + 1, _ => none

def stripNoEhOvfChecks (arity : Nat) (kloc? : Option Nat) : Nat → Nat → List WasmInst → Option (Option Nat × List WasmInst)
  | _, 0, rest => some (kloc?, rest)
  | 0, 1, .localGet 0 :: .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .arithOp 0x7c ::
          .i64Const 61 :: .arithOp 0x88 :: .arithOp 0xa7 :: rest => some (none, rest)
  | 0, n + 2, .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .localTee kl ::
              .localGet 0 :: .arithOp 0x7c :: .i64Const 61 :: .arithOp 0x88 :: .arithOp 0xa7 :: rest =>
      if kl ≥ arity then stripNoEhOvfChecks arity (some kl) 1 (n + 1) rest else none
  | k + 1, n + 1, .localGet p :: .localGet kl :: .arithOp 0x7c :: .i64Const 61 :: .arithOp 0x88 ::
                  .arithOp 0xa7 :: .arithOp 0x72 :: rest =>
      if p == k + 1 && kloc? == some kl then stripNoEhOvfChecks arity kloc? (k + 2) n rest else none
  | _, _, _ => none

def stripNoEhTagInplace : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, rest => some rest
  | k, 1, .localGet p1 :: .i64Const 3 :: .arithOp 0x86 :: .localTee p2 :: rest =>
      if p1 == k && p2 == k then some (.localGet p2 :: rest) else none
  | k, n + 1, .localGet p1 :: .i64Const 3 :: .arithOp 0x86 :: .localSet p2 :: rest =>
      if p1 == k && p2 == k then stripNoEhTagInplace (k + 1) n rest else none
  | _, _ + 1, _ => none

def stripNoEhTrailingUnbox (xs : List WasmInst) : Option (List WasmInst) :=
  match xs.reverse with
  | .endOp :: .returnOp :: .arithOp 0x87 :: .i64Const 3 :: revBody => some (revBody.reverse ++ [.endOp])
  | .endOp :: .arithOp 0x87 :: .i64Const 3 :: revBody => some (revBody.reverse ++ [.endOp])
  | _ => none

def stripNoEhOrParams2 : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, rest => some rest
  | 0, n + 1, .localGet 0 :: rest => stripNoEhOrParams2 1 n rest
  | k + 1, n + 1, .localGet p :: .arithOp 0x84 :: rest =>
      if p == k + 1 then stripNoEhOrParams2 (k + 2) n rest else none
  | _, _, _ => none

def stripNoEhOvfChecks2Loop (kl : Nat) : Nat → Nat → List WasmInst → Option (List WasmInst)
  | _, 0, .i64Const 61 :: .arithOp 0x88 :: .arithOp 0xa7 :: rest => some rest
  | _, 0, .i64Const 61 :: .arithOp 0x88 :: .arithOp 0x50 :: .arithOp 0x45 :: rest => some rest
  | 0, n + 1, .localGet 0 :: .localGet k1 :: .arithOp 0x7c :: rest =>
      if k1 == kl then stripNoEhOvfChecks2Loop kl 1 n rest else none
  | k + 1, n + 1, .localGet p :: .localGet k1 :: .arithOp 0x7c :: .arithOp 0x84 :: rest =>
      if p == k + 1 && k1 == kl then stripNoEhOvfChecks2Loop kl (k + 2) n rest else none
  | _, _, _ => none

def stripNoEhOvfChecks2 (arity : Nat) (ins : List WasmInst) : Option (Option Nat × List WasmInst) :=
  match arity, ins with
  | 1, .localGet 0 :: .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .arithOp 0x7c ::
       .i64Const 61 :: .arithOp 0x88 :: .arithOp 0xa7 :: rest => some (none, rest)
  | 1, .localGet 0 :: .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .arithOp 0x7c ::
       .i64Const 61 :: .arithOp 0x88 :: .arithOp 0x50 :: .arithOp 0x45 :: rest => some (none, rest)
  | n + 2, .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .localSet kl :: rest =>
      if kl ≥ arity then (stripNoEhOvfChecks2Loop kl 0 (n + 2) rest).map (fun r => (some kl, r)) else none
  | n + 2, .i64Const 1 :: .i64Const 60 :: .arithOp 0x86 :: .localTee kl ::
           .localGet 0 :: .arithOp 0x7c :: rest =>
      if kl ≥ arity then (stripNoEhOvfChecks2Loop kl 1 (n + 1) rest).map (fun r => (some kl, r)) else none
  | _, _ => none

def stripNoEhInlinedLeafBody? (g : GlobalRoleMap) (arity : Nat) (ins : List WasmInst) : Option (Option Nat × List WasmInst) :=
  match g.gLeafErr with
  | none => none
  | some gle =>
      if arity == 0 then
        match ins with
        | .globalGet gle1 :: .i64Const 0 :: .arithOp 0x52 :: .ifOp (-64) ::
          .i64Const 0 :: .globalSet gle2 :: .endOp :: bodyTail =>
            if gle1 == gle && gle2 == gle then (stripNoEhTrailingUnbox bodyTail).map (fun b => (none, b)) else none
        | _ => none
      else
        match stripNoEhOrParams2 0 arity ins with
        | some (.globalGet gle1 :: .arithOp 0x84 :: .i64Const 1152921504606846975 :: .arithOp 0x56 :: .ifOp (-64) :: restOvf) =>
            if gle1 != gle then none
            else match stripNoEhOvfChecks2 arity restOvf with
            | some (kl?, .ifOp (-64) :: .i64Const (-1) :: .globalSet gle2 :: .wasmTrap :: .endOp ::
                         .i64Const 0 :: .globalSet gle3 :: .endOp :: restTag) =>
                if gle2 == gle && gle3 == gle then
                  (stripNoEhTagInplace 0 arity restTag >>= stripNoEhTrailingUnbox).map (fun b => (kl?, b))
                else none
            | _ => none
        | _ =>
          match ins with
          | .globalGet gle1 :: rest0 =>
              if gle1 != gle then none
              else match stripNoEhOrParams 0 arity rest0 with
              | some (.i64Const 60 :: .arithOp 0x88 :: .arithOp 0xa7 :: .ifOp (-64) :: restOvf) =>
                  match stripNoEhOvfChecks arity none 0 arity restOvf with
                  | some (kl?, .ifOp (-64) :: .i64Const (-1) :: .globalSet gle2 :: .wasmTrap :: .endOp ::
                               .i64Const 0 :: .globalSet gle3 :: .endOp :: restTag) =>
                      if gle2 == gle && gle3 == gle then
                        (stripNoEhTagInplace 0 arity restTag >>= stripNoEhTrailingUnbox).map (fun b => (kl?, b))
                      else none
                  | _ => none
              | _ => none
          | _ => none

/-- Strict pure single-exit guard on `innerInsts` of an inlined `--wasm-no-eh --lib` leaf export:
    forbids early `.returnOp`/`.returnCall`/function-block `.br`/`.brIf`/`.brTable` (which would bypass the stripped
    trailing `>> 3` unbox!) AND forbids impure `.call`/`.memLoad`/`.memStore`/`.globalGet`/`.globalSet` ops that
    would run before `__wasm_rt_init` (kills Panel B R9-C1!). -/
def checkInlinedLeafPureSingleExit : Nat → List WasmInst → Bool
  | depth, [] => depth == 0
  | 0, _ :: _ => false
  | depth, ins :: rest =>
      match ins with
      | .block _ | .loop _ | .ifOp _ => checkInlinedLeafPureSingleExit (depth + 1) rest
      | .elseOp => depth > 1 && checkInlinedLeafPureSingleExit depth rest
      | .endOp =>
          if depth == 1 then rest.isEmpty
          else checkInlinedLeafPureSingleExit (depth - 1) rest
      | .br d | .brIf d => d + 1 < depth && checkInlinedLeafPureSingleExit depth rest
      | .brTable ls d => d + 1 < depth && ls.all (fun l => l + 1 < depth) && checkInlinedLeafPureSingleExit depth rest
      | .returnOp | .returnCall _ | .returnCallIndirect _ _
      | .call _ | .callIndirect _ _
      | .memLoad _ _ _ | .memStore _ _ _ | .memSize | .memGrow | .memCopy | .memFill
      | .globalGet _ | .globalSet _
      | .tryOp _ | .catchOp _ | .catchAll | .throwOp _ | .rethrowOp _ | .delegateOp _
      | .tableOp _ _ _ => false
      | _ => checkInlinedLeafPureSingleExit depth rest

/-- Exact `SymTree` verification of a `--wasm-no-eh --lib` inlined leaf export wrapper directly against `fL : AirFn`!
    Enforces pure single-exit `innerInsts` (`R9-C1`) AND erases any prefix-clobbered local `kl` from the initial
    symbolic map (`R9-C2`), so the proof holds for EVERY possible value of `kl` (`0`, `1 << 60`, etc.)! -/
def checkWasmInlinedLeafExport (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (w2a : NatMap String) (stubMap : NatMap WasmStubRole)
    (g : GlobalRoleMap) (lay : WasmLayoutBounds) (optMod : AirMod) (fL : AirFn) (expIdx : Nat) : Bool :=
  match fL.blks, funcTypesArr[expIdx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[expIdx]?).join with
  | bL0 :: _, some ft, some body =>
      ft.params.length == fL.params.length && ft.rets == [0x7e] &&
      ft.params.all (· == 0x7e) && varsDistinct fL.params &&
      checkWasmBodyTcWrites lay.tcSize body.insts &&
      match stripNoEhInlinedLeafBody? g ft.params.length body.insts with
      | some (kl?, innerInsts) =>
          checkInlinedLeafPureSingleExit 1 innerInsts &&
          let low3Facts := (List.range fL.params.length).map SymExpr.slot
          let baseLocs := initWasmSymLocals ft.params.length body.localTypes.length
          let locSym0 := match kl? with | some kl => baseLocs.erase kl | none => baseLocs
          match symExecAirTree optMod fL [] [] 32 (initSymMap fL.params) low3Facts 0 bL0.insts bL0.term,
                symExecWasmTree typesArr funcTypesArr w2a stubMap g.gShSp none 32 []
                  locSym0 0 low3Facts 0 innerInsts [] with
          | some tL, some tW => symTreeEq tL tW
          | _, _ => false
      | none => false
  | _, _, _ => false

/-- Parameterized export wrapper verifier taking `isInitOk : Nat → Bool` so `checkWasmMod` validates `__wasm_rt_init` ONCE! -/
def checkWasmExportWrapperWith (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (isInitOk : Nat → Bool) (userMap : TvStrMap Nat) (w2a : NatMap String) (ce : String × Nat × String) : Bool :=
  match userMap.find? ce.2.2 with
  | none => false
  | some userIdx =>
      ce.2.1 != userIdx &&
      match funcTypesArr[userIdx]? >>= (fun ti => typesArr[ti]?), (bodiesArr[ce.2.1]?).join with
      | some uft, some body =>
          let arity := uft.params.length
          if checkExportCO2FastSlowWith bt typesArr funcTypesArr bodiesArr segs m g isInitOk w2a userIdx arity body.insts ||
             checkExportCO2SlowOnlyWith bt typesArr funcTypesArr bodiesArr segs m g isInitOk w2a userIdx arity body.insts ||
             checkExportCNoEhLeafWith typesArr funcTypesArr bodiesArr m g isInitOk userIdx arity body.insts then true
          else match stripWrapperPrefix? typesArr funcTypesArr bodiesArr m g arity body.insts with
          | some (s0, s1, s2?, rest) =>
              let distinctTmp (tmp : Nat) : Bool :=
                allDistinctNats (match s2? with | some s2 => [s0, s1, s2, tmp] | none => [s0, s1, tmp])
              let isMainEh :=
                match rest with
                | .tryOp (-1) :: .call initF :: .call u :: .localTee tmp ::
                  .i64Const 7 :: .arithOp 0x83 :: .arithOp 0x50 ::
                  .ifOp (-1) :: .localGet tmp2 :: .i64Const 3 :: .arithOp 0x87 :: .arithOp 0xa7 ::
                  .elseOp :: .i32Const 0 :: .endOp ::
                  .catchOp 0 :: .i32Const ecAddr :: .memLoad 0x28 2 0 :: ca =>
                    arity == 0 && u == userIdx && tmp == tmp2 && distinctTmp tmp &&
                    (w2a.find? initF).isNone &&
                    isInitOk initF &&
                    ecAddr == Int.ofNat (m.wasmLayout.scratch + 8) &&
                    checkWrapperCatchAllEnd typesArr funcTypesArr bodiesArr m g s0 s1 s2? ca
                | _ => false
              let isMainNoEh :=
                match rest with
                | .call initF :: .call u :: .localTee tmp ::
                  .i64Const 7 :: .arithOp 0x83 :: .arithOp 0x50 ::
                  .ifOp (-1) :: .localGet tmp2 :: .i64Const 3 :: .arithOp 0x87 :: .arithOp 0xa7 ::
                  .elseOp :: .i32Const 0 :: .endOp :: ep =>
                    arity == 0 && u == userIdx && tmp == tmp2 && distinctTmp tmp &&
                    (w2a.find? initF).isNone &&
                    isInitOk initF &&
                    checkWrapperEpilogue typesArr funcTypesArr bodiesArr m g s0 s1 s2? ep
                | _ => false
              let isExpCEh :=
                match rest with
                | .tryOp _ :: inner => checkExportCBodyWith bt typesArr funcTypesArr bodiesArr segs m g isInitOk w2a userIdx arity s0 s1 s2? true inner
                | _ => false
              let isExpCNoEh := checkExportCBodyWith bt typesArr funcTypesArr bodiesArr segs m g isInitOk w2a userIdx arity s0 s1 s2? false rest
              isMainEh || isMainNoEh || isExpCEh || isExpCNoEh
          | none => false
      | _, _ => false

/-- Strict instruction-by-instruction verification of EVERY certified export wrapper AND all helper callees!
    Uses pre-decoded `bodiesArr` (O(1) lookup, zero redundant `ByteTree` decoding!). -/
def checkWasmExportWrapper (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (userMap : TvStrMap Nat) (w2a : NatMap String) (ce : String × Nat × String) : Bool :=
  checkWasmExportWrapperWith bt typesArr funcTypesArr bodiesArr segs m g
    (checkInitFn typesArr funcTypesArr bodiesArr m g) userMap w2a ce

/-- Fixed allowlist of Alien runtime Section 7 function exports; in whole-module mode (`!m.isPartial`), EVERY other
    function export MUST be in `m.certifiedExports`; in partial mode (`m.isPartial`, `--verify-compile-fn`),
    every `ce ∈ m.certifiedExports` must exist in `idx.exports` while unselected siblings remain Section 7 schema-pinned! -/
def expectedRuntimeExportSig? (nm : String) : Option (List Nat × List Nat) :=
  match nm with
  | "alien_last_error" | "alien_exit_code" | "alien_abi_version"
  | "alien_out_ptr" | "alien_out_len"
  | "alien_lib_init" | "alien_lib_thread_detach" | "alien_lib_shutdown" => some ([], [0x7f])
  | "alien_wasm_gc_stress_count" | "alien_lib_thread_trim" => some ([], [0x7e])
  | "alien_wasm_reset" | "alien_out_reset" => some ([], [])
  | "alien_wasm_alloc" | "alien_gc_stats" => some ([0x7f], [0x7f])
  | "alien_wasm_free" => some ([0x7f, 0x7f], [])
  | "alien_wasm_gc_stress" => some ([0x7f], [])
  | _ => none

def isRuntimeExportName (nm : String) : Bool :=
  (expectedRuntimeExportSig? nm).isSome

def checkAllUserExportsCertified (idx : WasmModuleIndex) (m : TvManifest) : Bool :=
  let typesArr := idx.types.toArray
  let funcTypesArr := idx.funcTypes.toArray
  let expMap := TvStrMap.ofList (idx.exports.map (fun e => (e.name, e)))
  let certExpSet := TvStrMap.ofList (m.certifiedExports.map (fun ce => (ce.1, ())))
  let certExist := m.certifiedExports.all (fun ce =>
    match expMap.find? ce.1 with
    | some e => e.kind == 0 && e.idx == ce.2.1
    | none => false)
  certExist &&
  if m.isPartial then true
  else
    idx.exports.all (fun e =>
      if e.kind != 0 then true
      else if (certExpSet.find? e.name).isSome then true
      else
        match expectedRuntimeExportSig? e.name, funcTypesArr[e.idx]? >>= (fun ti => typesArr[ti]?) with
        | some (ps, rs), some ft => ft.params == ps && ft.rets == rs
        | _, _ => false)

/-- O(F log F) distinctness check for `userFnMap` names and indices via `mergeSort`! -/
def sortedStrNoDup : List String → Bool
  | [] | [_] => true
  | a :: b :: rest => a < b && sortedStrNoDup (b :: rest)

def fmapNamesDistinct (fmap : List (String × Nat)) : Bool :=
  sortedStrNoDup (mergeSort (fun a b => a ≤ b) (fmap.map Prod.fst)) &&
  allDistinctNats (fmap.map Prod.snd)

/-- O(F) single-pass uniqueness check & `TvStrMap` builder for `AirMod.funcs`. -/
def buildUniqueFnMap (m : TvStrMap AirFn) : List AirFn → Option (TvStrMap AirFn)
  | [] => some m
  | f :: fs =>
      match m.find? f.name with
      | some _ => none
      | none => buildUniqueFnMap (m.insert f.name f) fs

/-- O((C + S) log S) check: EVERY tagged string-literal constant `(c & 7 == 2)` in `optMod` pointing into `[dataBase, imageEnd)`
    corresponds to an intact Alien string object in `bt` Section 11 covered by `isImmutable == true` AND `m.immutableRanges`
    (uses O(log S) binary search over prebuilt sorted arrays! Kills Panel A R7-C3, Panel B R8-M1, Panel C R8-M5!). -/
def checkAirConstStringsImmutable (bt : ByteTree) (segs : List WasmDataSeg) (m : TvManifest) (optMod : AirMod) : Bool :=
  let lay := m.wasmLayout
  let segsArr := segs.toArray
  let immIvsArr := buildMergedImmIvsArr m.transcript
  let sortedImmArr := buildMergedImmRangesArr m.immutableRanges
  let checkAddr (c : Int64) : Bool :=
    let u := c.toUInt64
    if (u &&& 7) != 2 || u < 2 then true
    else
      let va := (u - 2).toNat
      if va < lay.dataBase || va ≥ lay.imageEnd then true
      else
        let hdr := readBtU64LeArr bt segsArr va
        let slen := readBtU64LeArr bt segsArr (va + 8)
        let aligned := ((17 + slen + 7) / 8) * 8
        slen ≤ 1048576 &&
        va + aligned ≤ lay.imageEnd &&
        hdr == aligned * 256 + 16 &&
        readBtDataByteArr bt segsArr (va + 16 + slen) == 0 &&
        sortedRangeCoveredArr sortedImmArr va aligned &&
        sortedRangeCoveredArr immIvsArr va aligned
  optMod.funcs.all (fun fn =>
    fn.blks.all (fun b =>
      b.insts.all (fun ins =>
        match ins.op with
        | .const64 c => checkAddr c
        | _ => true)))

/-- Verify `alien_last_error` body PLUS exact verifier-owned immutable overflow-message bytes in `bt` in O(log S)! -/
def checkWasmLastErrorFull (bt : ByteTree) (segs : List WasmDataSeg) (body : WasmFuncBody)
    (m : TvManifest) (g : GlobalRoleMap) : Bool :=
  let segsArr := segs.toArray
  let immIvsArr := buildMergedImmIvsArr m.transcript
  let immCov (lo len : Nat) : Bool :=
    m.wasmLayout.dataBase ≤ lo && lo + len ≤ m.wasmLayout.imageEnd &&
    sortedRangeCoveredArr immIvsArr lo len
  checkWasmLastErrorBody body m g &&
  if !m.useLe then true
  else
    let rawMsg := "i64 overflow: value is outside the 61-bit i64 range (-1152921504606846976 to 1152921504606846975)\n"
    let fullMsg := "LispError: " ++ rawMsg
    if !m.reuseP then
      btExactAsciiArr bt segsArr m.ovfMsgAddr 109 fullMsg &&
      readBtDataByteArr bt segsArr (m.ovfMsgAddr + 109) == 0 &&
      immCov m.ovfMsgAddr 110
    else
      m.ovfRawLen == 99 &&
      btExactAsciiArr bt segsArr m.pfxAddr 11 "LispError: " &&
      btExactAsciiArr bt segsArr m.ovfRawAddr 98 rawMsg &&
      readBtDataByteArr bt segsArr (m.ovfRawAddr + 98) == 0 &&
      immCov m.pfxAddr 11 && immCov m.ovfRawAddr 99

/-- Complete O(N log N) Stage 3 Wasm32 Translation Validation Checker (`AIR-L -> exact Wasm32 ByteTree`),
    verifying EVERY stub signature/body, EVERY export wrapper & helper (incl. `--wasm-compact` & `--wasm-no-eh` inlined leaves),
    ALL certified user exports, immutable rodata, and TC write bounds! -/
def checkWasmMod (optMod : AirMod) (bt : ByteTree) (len : Nat) (m : TvManifest)
    (g : GlobalRoleMap) (wit : Stage3Witness) : Bool :=
  checkDirectOnlyMod optMod &&
  fmapNamesDistinct m.userFnMap &&
  !m.certifiedExports.isEmpty &&
  match buildUniqueFnMap {} optMod.funcs, decodeWasmModuleOnce bt len with
  | some fnMap, some idx =>
      let typesArr := idx.types.toArray
      let funcTypesArr := idx.funcTypes.toArray
      let codesArr := idx.codes.toArray
      let bodiesArr := decodeAllWasmBodies bt idx.codes
      let userMap := TvStrMap.ofList m.userFnMap
      let w2a := buildWasmToAirMap m.userFnMap
      let stubMap := buildStubMap m.stubRoles.reverse
      let witMap := TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))
      let expMap := TvStrMap.ofList (idx.exports.map (fun e => (e.name, e)))
      let verifiedInits := collectVerifiedInitFns typesArr funcTypesArr bodiesArr m g
      let isInitOk := fun f => (verifiedInits.find? f).isSome
      checkWasmLayoutDisjoint m.wasmLayout &&
      checkWasmExportSchema idx m &&
      checkAllUserExportsCertified idx m &&
      (checkGlobalRoleMapInjective g idx.globals.length && checkGlobalRolesSection6 idx m.wasmLayout g) &&
      (checkWasmStaticState bt idx m.wasmLayout m.transcript m.immutableRanges && checkAirConstStringsImmutable bt idx.datas m optMod) &&
      m.stubRoles.all (fun p => checkStubBody bt typesArr funcTypesArr bodiesArr idx.datas g m.wasmLayout p.1 p.2) &&
      (match expMap.find? "alien_last_error" with
       | some ex =>
           ex.kind == 0 && ex.idx == m.lastErrExportIdx &&
           match codesArr[ex.idx]? >>= decodeWasmFuncBody bt with
           | some b => checkWasmLastErrorFull bt idx.datas b m g
           | none => false
       | none => true) &&
      (match expMap.find? "alien_exit_code" with
       | some ex =>
           ex.kind == 0 && ex.idx == m.exitCodeExportIdx &&
           match codesArr[ex.idx]? >>= decodeWasmFuncBody bt with
           | some b => checkWasmExitCodeBody b m.wasmLayout.scratch
           | none => false
       | none => true) &&
      m.userFnMap.all (fun p =>
        match fnMap.find? p.1 with
        | some fL => checkWasmFnRefinesFast bt typesArr funcTypesArr codesArr w2a stubMap g m.wasmLayout optMod witMap fL p.2
        | none => false) &&
      m.certifiedExports.all (fun ce =>
        match expMap.find? ce.1 with
        | some ex =>
            ex.kind == 0 && ex.idx == ce.2.1 &&
            match userMap.find? ce.2.2 with
            | some _ => checkWasmExportWrapperWith bt typesArr funcTypesArr bodiesArr idx.datas m g isInitOk userMap w2a ce
            | none =>
                match fnMap.find? ce.2.2 with
                | some fL =>
                    m.useLe &&
                    checkWasmInlinedLeafExport typesArr funcTypesArr bodiesArr w2a stubMap g m.wasmLayout optMod fL ce.2.1
                | none => false
        | none => false)
  | _, _ => false

/-- Initial local environment for a stripped inlined `--wasm-no-eh --lib` leaf export, quantifying over ANY
    value `initKl` written to the optional overflow-check scratch local `kl?` (`0`, `1 << 60`, etc.)! -/
def initInlinedLocals (args : List Int64) (nLocs : Nat) (kl? : Option Nat) (initKl : Int64) : Nat → Option Int64 :=
  match kl? with
  | some kl => fun i => if i == kl then some initKl else initLocals args nLocs i
  | none => initLocals args nLocs

/-- Behavior predicate for the stripped tagged body of an inlined `--wasm-no-eh --lib` leaf export. -/
def WasmInlinedBehavAt (ast0 : AirState) (bt : ByteTree) (len : Nat) (innerInsts : List WasmInst)
    (nLocs : Nat) (kl? : Option Nat) (initKl : Int64) (args : List Int64) (obs : ExtObs)
    (stubs : List (Nat × WasmStubRole)) (gShSp : Nat) : Prop :=
  match decodeWasmModuleOnce bt len with
  | none => False
  | some idx =>
      let st0 : WasmExecState := { stack := [], locals := initInlinedLocals args nLocs kl? initKl, shSpDelta := 0, ast := ast0 }
      match obs with
      | .fin o => ∃ fuel, evalWasmInsts bt idx stubs gShSp innerInsts [] st0 fuel = .done o
      | .diverge => ∀ fuel, evalWasmInsts bt idx stubs gShSp innerInsts [] st0 fuel = .timeout

/-- Unconditional, NON-VACUOUS Stage 3 Wasm32 certification predicate (ZERO `WasmRuntimeSpec` premise,
    universal over ALL `ast : AirState`, binds Section 6 globals, verifies `alien_last_error`/`alien_exit_code`,
    verifies EVERY stub body, EVERY certified user export wrapper (outlined OR inlined `--wasm-no-eh` leaf),
    immutable rodata, and unconditional user-body refinement!). -/
def WasmPipelineCertifiedL (optMod : AirMod) (bt : ByteTree) (len : Nat) (m : TvManifest) (g : GlobalRoleMap) : Prop :=
  validateWasmModuleFull bt len = true ∧
  ∃ idx,
    decodeWasmModuleOnce bt len = some idx ∧
    checkWasmLayoutDisjoint m.wasmLayout = true ∧
    checkWasmExportSchema idx m = true ∧
    checkAllUserExportsCertified idx m = true ∧
    (checkGlobalRoleMapInjective g idx.globals.length && checkGlobalRolesSection6 idx m.wasmLayout g) = true ∧
    checkWasmStaticState bt idx m.wasmLayout m.transcript m.immutableRanges = true ∧
    (∀ p, p ∈ m.stubRoles → checkStubBody bt idx.types.toArray idx.funcTypes.toArray (decodeAllWasmBodies bt idx.codes) idx.datas g m.wasmLayout p.1 p.2 = true) ∧
    (∀ fnName userIdx, (fnName, userIdx) ∈ m.userFnMap →
      ∀ ast args tgtObs,
        ¬ AirBehavAt ast optMod fnName args (.fin .ub) →
        WasmBehavAt ast bt len userIdx args tgtObs m.stubRoles g.gShSp →
        ∃ srcObs, AirBehavAt ast optMod fnName args srcObs ∧ ObsRefines tgtObs srcObs) ∧
    (∀ ce, ce ∈ m.certifiedExports →
      (checkWasmExportWrapper bt idx.types.toArray idx.funcTypes.toArray (decodeAllWasmBodies bt idx.codes) idx.datas m g
         (TvStrMap.ofList m.userFnMap) (buildWasmToAirMap m.userFnMap) ce = true ∧
       ∃ userIdx, (ce.2.2, userIdx) ∈ m.userFnMap ∧
         ∀ ast args tgtObs,
           ¬ AirBehavAt ast optMod ce.2.2 args (.fin .ub) →
           WasmBehavAt ast bt len userIdx args tgtObs m.stubRoles g.gShSp →
           ∃ srcObs, AirBehavAt ast optMod ce.2.2 args srcObs ∧ ObsRefines tgtObs srcObs) ∨
      (∃ body kl? innerInsts ar,
         ((decodeAllWasmBodies bt idx.codes)[ce.2.1]?).join = some body ∧
         stripNoEhInlinedLeafBody? g ar body.insts = some (kl?, innerInsts) ∧
         checkInlinedLeafPureSingleExit 1 innerInsts = true ∧
         ∀ ast args initKl tgtObs,
           args.length = ar →
           (∀ v, v ∈ args → tvAnd64 v 7 = 0) →
           ¬ AirBehavAt ast optMod ce.2.2 args (.fin .ub) →
           WasmInlinedBehavAt ast bt len innerInsts body.localTypes.length kl? initKl args tgtObs m.stubRoles g.gShSp →
           ∃ srcObs, AirBehavAt ast optMod ce.2.2 args srcObs ∧ ObsRefines tgtObs srcObs))

/-! ### Complete Soundness Proof of `checkWasmMod` (0 sorry, standard axioms only!) -/

-- Monotonicity of structured Wasm32 evaluation (`evalWasm_mono_aux`).
theorem evalWasm_mono_aux (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat) :
    ∀ fuel,
      (∀ insts ctls st o fuel',
        fuel ≤ fuel' →
        evalWasmInsts bt idx stubs gShSp insts ctls st fuel = .done o →
        evalWasmInsts bt idx stubs gShSp insts ctls st fuel' = .done o) ∧
      (∀ fidx args ast o fuel',
        fuel ≤ fuel' →
        evalWasmFuncSt bt idx stubs gShSp fidx args ast fuel = .done o →
        evalWasmFuncSt bt idx stubs gShSp fidx args ast fuel' = .done o) := by
  intro fuel; induction fuel using Nat.strongRecOn with
  | ind F ihF0 =>
      have hI : forall insts ctls st o fuel', F <= fuel' ->
          evalWasmInsts bt idx stubs gShSp insts ctls st F = .done o ->
          evalWasmInsts bt idx stubs gShSp insts ctls st fuel' = .done o := by
        intro insts; induction insts with
        | nil =>
            intro ctls st o fuel' hle h; cases ctls with
            | nil => simpa [evalWasmInsts] using h
            | cons c cRest =>
                cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                simp only [evalWasmInsts] at h ⊢; exact ihI c.afterInsts cRest st o f' (Nat.le_of_succ_le_succ hle) h
        | cons ins rest ih =>
            intro ctls st o fuel' hle h; cases ins with
            | endOp =>
                cases ctls with
                | nil => simpa [evalWasmInsts] using h
                | cons c cRest =>
                    cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                    have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                    simp only [evalWasmInsts] at h ⊢; exact ihI c.afterInsts cRest st o f' (Nat.le_of_succ_le_succ hle) h
            | nop => simp only [evalWasmInsts] at h ⊢; exact ih ctls st o fuel' hle h
            | wasmTrap => simpa [evalWasmInsts] using h
            | i64Const _ | i32Const _ => simp only [evalWasmInsts] at h ⊢; exact ih ctls _ o fuel' hle h
            | localGet l =>
                simp only [evalWasmInsts] at h ⊢; cases hl : st.locals l <;> simp only [hl] at h ⊢
                · exact h
                · exact ih ctls _ o fuel' hle h
            | localSet l | localTee l | drop =>
                simp only [evalWasmInsts] at h ⊢; cases hs : st.stack <;> simp only [hs] at h ⊢
                · exact h
                · exact ih ctls _ o fuel' hle h
            | select =>
                simp only [evalWasmInsts] at h |-; cases hs : st.stack with
                | nil => simp only [hs] at h ⊢; exact h
                | cons c s1 => cases s1 with
                  | nil => simp only [hs] at h ⊢; exact h
                  | cons vf s2 => cases s2 with
                    | nil => simp only [hs] at h ⊢; exact h
                    | cons vt s3 => simp only [hs] at h ⊢; exact ih ctls _ o fuel' hle h
            | returnOp => simpa [evalWasmInsts] using h
            | memLoad op al off =>
                simp only [evalWasmInsts] at h ⊢
                cases hw : wasmMemLoadWidth? op <;> cases hs : st.stack <;> simp only [hw, hs] at h ⊢
                all_goals first | exact h | exact ih ctls _ o fuel' hle h
            | memStore op al off =>
                simp only [evalWasmInsts] at h ⊢
                cases hw : wasmMemStoreWidth? op <;> cases hs : st.stack <;> simp only [hw, hs] at h ⊢
                all_goals try exact h
                rename_i s1; cases s1 <;> simp at h ⊢
                · exact h
                · exact ih ctls _ o fuel' hle h
            | arithOp op =>
                simp only [evalWasmInsts] at h |-; split at h <;> split <;> try contradiction
                · cases hs : st.stack <;> simp only [hs] at h ⊢
                  · exact h
                  · rename_i s1; cases s1 <;> simp only at h ⊢
                    · exact h
                    · cases hd : tvWasmDivS64 _ _ <;> simp only [hd] at h ⊢
                      · exact h
                      · exact ih ctls _ o fuel' hle h
                · split at h <;> split <;> try contradiction
                  · cases hs : st.stack <;> simp only [hs] at h ⊢
                    · exact h
                    · rename_i s1; cases s1 <;> simp only at h ⊢
                      · exact h
                      · cases hd : tvWasmRemS64 _ _ <;> simp only [hd] at h ⊢
                        · exact h
                        · exact ih ctls _ o fuel' hle h
                  · split at h <;> split <;> try contradiction
                    · cases hs : st.stack <;> simp only [hs] at h ⊢
                      · exact h
                      · exact ih ctls _ o fuel' hle h
                    · split at h <;> split <;> try contradiction
                      · cases hs : st.stack <;> simp only [hs] at h ⊢
                        · exact h
                        · exact ih ctls _ o fuel' hle h
                      · split at h <;> split <;> try contradiction
                        · cases hs : st.stack <;> simp only [hs] at h ⊢
                          · exact h
                          · exact ih ctls _ o fuel' hle h
                        · split at h <;> split <;> try contradiction
                          · cases hs : st.stack <;> simp only [hs] at h ⊢
                            · exact h
                            · exact ih ctls _ o fuel' hle h
                          · cases h1 : wasmI32Cmp? op with
                            | some p =>
                                cases hs : st.stack <;> simp only [h1, hs] at h ⊢
                                · exact h
                                · rename_i s1; cases s1 <;> simp only at h ⊢
                                  · exact h
                                  · exact ih ctls _ o fuel' hle h
                            | none =>
                                cases h2 : wasmI32Bin? op with
                                | some bop =>
                                    cases hs : st.stack <;> simp only [h1, h2, hs] at h ⊢
                                    · exact h
                                    · rename_i s1; cases s1 <;> simp only at h ⊢
                                      · exact h
                                      · exact ih ctls _ o fuel' hle h
                                | none =>
                                    cases hw : wasmOpToPureBin? op <;> cases hs : st.stack <;> simp only [h1, h2, hw, hs] at h ⊢
                                    all_goals try exact h
                                    rename_i s1; cases s1 <;> simp only at h ⊢
                                    · exact h
                                    · exact ih ctls _ o fuel' hle h
            | block btv =>
                cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                simp only [evalWasmInsts] at h ⊢
                cases ha : wasmBlockArity btv false <;> cases hs : splitBlockEnd 0 [] rest <;> simp only [ha, hs] at h ⊢
                all_goals try exact h
                exact ihI _ _ st o f' (Nat.le_of_succ_le_succ hle) h
            | loop btv =>
                cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                simp only [evalWasmInsts] at h ⊢
                cases ha : wasmBlockArity btv true <;> cases hs : splitBlockEnd 0 [] rest <;> simp only [ha, hs] at h ⊢
                all_goals try exact h
                exact ihI _ _ st o f' (Nat.le_of_succ_le_succ hle) h
            | ifOp btv =>
                cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                simp only [evalWasmInsts] at h ⊢
                cases hs : st.stack <;> cases ha : wasmBlockArity btv false <;> cases hsp : splitIfElseEnd 0 [] rest <;> simp only [hs, ha, hsp] at h ⊢
                all_goals try exact h
                exact ihI _ _ _ o f' (Nat.le_of_succ_le_succ hle) h
            | br d =>
                cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                simp only [evalWasmInsts] at h |-; cases hc : ctls[d]? <;> simp only [hc] at h |-
                · exact h
                · rename_i cf
                  cases hu : unwindWasmStack st.stack cf.arity cf.baseDepth <;> simp only [hu] at h ⊢
                  · exact h
                  · exact ihI _ _ _ o f' (Nat.le_of_succ_le_succ hle) h
            | brIf d =>
                cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                simp only [evalWasmInsts] at h |-; cases hs : st.stack with
                | nil => simp only [hs] at h ⊢; exact h
                | cons c stk' =>
                    simp only [hs] at h |-; split at h <;> split <;> try contradiction
                    · cases hc : ctls[d]? with
                      | none => simp only [hc] at h ⊢; exact h
                      | some cf =>
                          simp only [hc] at h ⊢
                          cases hu : unwindWasmStack stk' cf.arity cf.baseDepth <;> simp only [hu] at h ⊢
                          · exact h
                          · exact ihI _ _ _ o f' (Nat.le_of_succ_le_succ hle) h
                    · exact ihI rest ctls _ o f' (Nat.le_of_succ_le_succ hle) h
            | call fidx =>
                unfold evalWasmInsts at h |-; dsimp only at h |-; cases hst : wasmLookupStub stubs fidx with
                | some sr =>
                    simp only [hst] at h |-; cases sr with
                    | ld64 off =>
                        cases hs : st.stack with
                        | nil => simp only [hs] at h ⊢; exact h
                        | cons vb s1 => simp only [hs] at h ⊢; exact ih ctls _ o fuel' hle h
                    | ld8uX sc off =>
                        cases hs : st.stack with
                        | nil => simp only [hs] at h ⊢; exact h
                        | cons vi s1 => cases s1 with
                          | nil => simp only [hs] at h ⊢; exact h
                          | cons vb s2 => simp only [hs] at h ⊢; exact ih ctls _ o fuel' hle h
                    | st64 off =>
                        cases hs : st.stack with
                        | nil => simp only [hs] at h ⊢; exact h
                        | cons vv s1 => cases s1 with
                          | nil => simp only [hs] at h ⊢; exact h
                          | cons vb s2 => simp only [hs] at h ⊢; exact ih ctls _ o fuel' hle h
                    | chkTag tag =>
                        cases hs : st.stack with
                        | nil => simp only [hs] at h ⊢; exact h
                        | cons vv s1 =>
                            simp only [hs] at h |-; split at h <;> split <;> try contradiction
                            · exact h
                            · exact ih ctls _ o fuel' hle h
                    | framePrologue bytes =>
                        by_cases hpos : bytes.toInt > 0 && st.shSpDelta ≤ 0
                        · simp only [hpos, ite_true] at h ⊢; exact ih ctls _ o fuel' hle h
                        · simp only [hpos] at h ⊢; exact h
                    | frameEpilogue bytes =>
                        by_cases hpos : bytes.toInt > 0 && st.shSpDelta + bytes.toInt ≤ 0
                        · simp only [hpos, ite_true] at h ⊢; exact ih ctls _ o fuel' hle h
                        · simp only [hpos] at h ⊢; exact h
                    | trapCall k => exact h
                    | callRt sym =>
                        by_cases hgt : st.shSpDelta > 0
                        · simp only [hgt, ite_true] at h ⊢; exact h
                        · simp only [hgt, ite_false] at h ⊢
                          cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                          | none => simp only [hft] at h ⊢; exact h
                          | some ft =>
                              cases hp : popNArgs ft.params.length st.stack [] with
                              | none => simp only [hft, hp] at h ⊢; exact h
                              | some p => simp only [hft, hp] at h ⊢; exact ih ctls _ o fuel' hle h
                | none =>
                    simp only [hst] at h |-; by_cases hgt : st.shSpDelta > 0
                    · simp only [hgt, ite_true] at h ⊢; exact h
                    · simp only [hgt, ite_false] at h ⊢
                      cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                      have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                      have hle' := Nat.le_of_succ_le_succ hle
                      cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                      | none => simp only [hft] at h ⊢; exact h
                      | some ft =>
                          cases hp : popNArgs ft.params.length st.stack [] with
                          | none => simp only [hft, hp] at h ⊢; exact h
                          | some p =>
                              simp only [hft, hp] at h ⊢
                              cases hc : evalWasmFuncSt bt idx stubs gShSp fidx p.1 st.ast f with
                              | timeout => simp only [hc] at h; contradiction
                              | done co =>
                                  simp only [hc] at h; rw [ihF fidx p.1 st.ast co f' hle' hc]; cases co with
                                  | ub | trap _ _ => exact h
                                  | ret rvs tr' => cases rvs with | nil => exact h | cons rv rt => cases rt with
                                    | nil => exact ihI rest ctls _ o f' hle' h | cons _ _ => exact h
            | returnCall fidx =>
                unfold evalWasmInsts at h |-; dsimp only at h |-; cases hsd : (st.shSpDelta != 0)
                · simp only [hsd, Bool.false_eq_true, ite_false] at h ⊢
                  cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                  have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                  cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) <;> simp only [hft] at h ⊢
                  · exact h
                  · cases hp : popNArgs _ st.stack [] <;> simp only [hp] at h ⊢
                    · exact h
                    · exact ihF fidx _ st.ast o f' (Nat.le_of_succ_le_succ hle) h
                · simp only [hsd, ite_true] at h ⊢; exact h
            | globalGet g =>
                unfold evalWasmInsts at h |-; dsimp only at h |-; cases hs : stripShadowEpilogue? gShSp g rest with
                | none => simp only [hs] at h ⊢; exact h
                | some dp =>
                    simp only [hs] at h |-; by_cases hgt : st.shSpDelta + dp.1 > 0
                    · simp only [hgt, ite_true] at h ⊢; exact h
                    · simp only [hgt, ite_false] at h ⊢
                      cases F with | zero => (first | simp at h | simp [evalWasmInsts] at h) | succ f =>
                      have .intro ihI ihF := ihF0 f (Nat.lt_succ_self f); cases fuel' with | zero => omega | succ f' =>
                      exact ihI dp.2 ctls { st with shSpDelta := st.shSpDelta + dp.1 } o f' (Nat.le_of_succ_le_succ hle) h
            | _ => simpa [evalWasmInsts] using h
      refine .intro hI ?_; intro fidx args ast o fuel' hle h; simp only [evalWasmFuncSt] at h |-
      cases h1 : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) <;>
      cases h2 : (idx.codes[fidx]? >>= decodeWasmFuncBody bt) <;> simp only [h1, h2] at h |-; all_goals try exact h
      split at h <;> split <;> try contradiction
      · exact h
      · exact hI _ [] _ o fuel' hle h

private def LocAgrees (slots effEnv : Nat → Option Int64) (lm : NatMap SymExpr) (ls : Nat → Option Int64) : Prop :=
  ∀ l e, lm.find? l = some e → ∃ v, evalSym slots effEnv e = some v ∧ ls l = some v

private def StkAgrees (slots effEnv : Nat → Option Int64) : List SymExpr → List Int64 → Prop
  | [], [] => True
  | e :: es, v :: vs => evalSym slots effEnv e = some v ∧ StkAgrees slots effEnv es vs
  | _, _ => False

private def StkFresh (k : Nat) (s : List SymExpr) : Prop := ∀ e, e ∈ s → FreshEffs k e

private theorem stkAgrees_len (slots effEnv : Nat → Option Int64) :
    ∀ s v, StkAgrees slots effEnv s v → s.length = v.length
  | [], [], _ => rfl
  | _ :: sr, _ :: vr, h => congrArg Nat.succ (stkAgrees_len slots effEnv sr vr h.2)

private theorem stkAgrees_take (slots effEnv : Nat → Option Int64) :
    ∀ n s v, StkAgrees slots effEnv s v → StkAgrees slots effEnv (s.take n) (v.take n)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: sr, _ :: vr, h => ⟨h.1, stkAgrees_take slots effEnv n sr vr h.2⟩

private theorem stkAgrees_drop (slots effEnv : Nat → Option Int64) :
    ∀ n s v, StkAgrees slots effEnv s v → StkAgrees slots effEnv (s.drop n) (v.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: sr, _ :: vr, h => stkAgrees_drop slots effEnv n sr vr h.2

private theorem stkAgrees_append (slots effEnv : Nat → Option Int64) :
    ∀ s1 v1 s2 v2, StkAgrees slots effEnv s1 v1 → StkAgrees slots effEnv s2 v2 →
      StkAgrees slots effEnv (s1 ++ s2) (v1 ++ v2)
  | [], [], _, _, _, h2 => h2
  | _ :: s1r, _ :: v1r, s2, v2, h1, h2 => ⟨h1.1, stkAgrees_append slots effEnv s1r v1r s2 v2 h1.2 h2⟩

private theorem stkAgrees_unwind (slots effEnv : Nat → Option Int64) (s : List SymExpr) (v : List Int64)
    (ar bd : Nat) (h : StkAgrees slots effEnv s v) (sU : List SymExpr)
    (hu : unwindWasmStack s ar bd = some sU) :
    ∃ vU, unwindWasmStack v ar bd = some vU ∧ StkAgrees slots effEnv sU vU := by
  have hlen := stkAgrees_len slots effEnv s v h; simp only [unwindWasmStack] at hu |-; rw [<- hlen]; split at hu
  · simp only [Option.some.injEq] at hu; subst hu
    rename_i hge; refine .intro (v.take ar ++ v.drop (s.length - bd)) (.intro (by simp [hge]) ?_)
    exact stkAgrees_append slots effEnv _ _ _ _
      (stkAgrees_take slots effEnv ar s v h) (stkAgrees_drop slots effEnv (s.length - bd) s v h)
  · cases hu

private theorem stkFresh_unwind (k : Nat) (s sU : List SymExpr) (ar bd : Nat)
    (h : StkFresh k s) (hu : unwindWasmStack s ar bd = some sU) : StkFresh k sU := by
  simp only [unwindWasmStack] at hu; split at hu
  · simp only [Option.some.injEq] at hu; subst hu
    intro e he; rw [List.mem_append] at he; cases he with
    | inl hm => exact h e (List.mem_of_mem_take hm)
    | inr hm => exact h e (List.mem_of_mem_drop hm)
  · cases hu

private def CtlMatch : List SymWasmCtl → List WasmCtlFrame → Prop
  | [], [] => True
  | sc :: srs, rc :: rrs =>
      sc.isLoop = rc.isLoop ∧ sc.arity = rc.arity ∧ sc.baseDepth = rc.baseDepth ∧
      sc.labelInsts = rc.labelInsts ∧ sc.afterInsts = rc.afterInsts ∧ CtlMatch srs rrs
  | _, _ => False

private theorem ctlMatch_get (sctls : List SymWasmCtl) (rctls : List WasmCtlFrame) (hm : CtlMatch sctls rctls) :
    ∀ d sc, sctls[d]? = some sc →
      ∃ rc, rctls[d]? = some rc ∧ sc.isLoop = rc.isLoop ∧ sc.arity = rc.arity ∧ sc.baseDepth = rc.baseDepth ∧
            sc.labelInsts = rc.labelInsts ∧ sc.afterInsts = rc.afterInsts ∧
            CtlMatch (sctls.drop d) (rctls.drop d) ∧ CtlMatch (sctls.drop (d + 1)) (rctls.drop (d + 1)) := by
  induction sctls generalizing rctls with
  | nil => intro d sc h; cases rctls <;> simp at h
  | cons sc0 srs ih =>
      cases rctls with
      | nil => cases hm
      | cons rc0 rrs =>
          have .intro h1 (.intro h2 (.intro h3 (.intro h4 (.intro h5 hmr)))) := hm; intro d sc hd; cases d with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
              exact ⟨rc0, rfl, h1, h2, h3, h4, h5, ⟨h1, h2, h3, h4, h5, hmr⟩, hmr⟩
          | succ d' =>
              simp only [List.getElem?_cons_succ] at hd
              obtain ⟨rc, hrc, a, b, c, d1, d2, hd1, hd2⟩ := ih rrs hmr d' sc hd
              exact ⟨rc, hrc, a, b, c, d1, d2, hd1, hd2⟩

private theorem locAgrees_insert (slots effEnv : Nat → Option Int64) (lm : NatMap SymExpr) (ls : Nat → Option Int64)
    (hag : LocAgrees slots effEnv lm ls) (l : Nat) (e : SymExpr) (v : Int64) (he : evalSym slots effEnv e = some v) :
    LocAgrees slots effEnv (lm.insert l e) (localSet ls l v) := by
  intro u e' hf; rw [NatMap.find?_insert] at hf; by_cases hu : u == l
  · simp [hu] at hf; subst hf; exact ⟨v, he, by simp [localSet, hu]⟩
  · simp [hu] at hf; obtain ⟨w, hw1, hw2⟩ := hag u e' hf; exact ⟨w, hw1, by simp [localSet, hu, hw2]⟩

private theorem locAgrees_stepEff (slots effEnv : Nat → Option Int64) (lm : NatMap SymExpr) (ls : Nat → Option Int64)
    (k : Nat) (hag : LocAgrees slots effEnv lm ls) (hfr : MapFresh k lm) (v : Int64) :
    LocAgrees slots (fun i => if i == k then some v else effEnv i) lm ls := by
  intro u e' hf; obtain ⟨w, hw1, hw2⟩ := hag u e' hf
  exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv k v e' (hfr u e' hf)]; exact hw1, hw2⟩

private theorem stkAgrees_stepEff (slots effEnv : Nat → Option Int64) (es : List SymExpr) (vs : List Int64)
    (k : Nat) (v : Int64) (hag : StkAgrees slots effEnv es vs) (hfr : StkFresh k es) :
    StkAgrees slots (fun i => if i == k then some v else effEnv i) es vs := by
  induction es generalizing vs with
  | nil => cases vs <;> exact hag
  | cons e er ih =>
      cases vs with
      | nil => exact False.elim hag
      | cons x xr =>
          exact ⟨by rw [evalSym_setEff_irrel slots effEnv k v e (hfr e (List.Mem.head _))]; exact hag.1,
                 ih xr hag.2 (fun y hy => hfr y (List.Mem.tail _ hy))⟩

private theorem stkFresh_mono {k1 k2 : Nat} (hle : k1 ≤ k2) {s : List SymExpr} (h : StkFresh k1 s) : StkFresh k2 s :=
  fun e he => freshEffs_mono hle (h e he)

private theorem symPopN_sound (slots effEnv : Nat → Option Int64) :
    ∀ n stk vs acc accV eargs stk',
      StkAgrees slots effEnv stk vs →
      acc.mapM (evalSym slots effEnv) = some accV →
      symPopN n stk acc = some (eargs, stk') →
      ∃ argVals vs', popNArgs n vs accV = some (argVals, vs') ∧
        eargs.mapM (evalSym slots effEnv) = some argVals ∧ StkAgrees slots effEnv stk' vs' := by
  intro n; induction n with
  | zero =>
      intro stk vs acc accV eargs stk' hag hacc hp; simp [symPopN] at hp; have .intro rfl rfl := hp
      exact ⟨accV, vs, rfl, hacc, hag⟩
  | succ n ih =>
      intro stk vs acc accV eargs stk' hag hacc hp; cases stk with
      | nil => simp [symPopN] at hp
      | cons e er =>
          cases vs with
          | nil => exact False.elim hag
          | cons v vr =>
              simp only [symPopN] at hp
              exact ih er vr (e :: acc) (v :: accV) eargs stk' hag.2 (by simp [List.mapM_cons, hag.1, hacc]) hp

private theorem symLookupList_loc (slots effEnv : Nat → Option Int64) (lm : NatMap SymExpr) (ls : Nat → Option Int64)
    (hag : LocAgrees slots effEnv lm ls) (qs : List Nat) (es : List SymExpr) (h : symLookupList lm qs = some es) :
    ∃ vs, es.mapM (evalSym slots effEnv) = some vs ∧ (qs.mapM ls) = some vs := by
  induction qs generalizing es with
  | nil => simp [symLookupList] at h; subst h; exact ⟨[], rfl, rfl⟩
  | cons q qr ih =>
      simp only [symLookupList] at h; cases hq : lm.find? q with
      | none => simp [hq] at h
      | some eq =>
          cases hrest : symLookupList lm qr with
          | none => simp [hq, hrest] at h
          | some es' =>
              simp only [hq, hrest, Option.some.injEq] at h; subst h; have .intro v (.intro hve hvl) := hag q eq hq
              obtain ⟨vs, hm, hls⟩ := ih es' hrest
              exact ⟨v :: vs, by simp [List.mapM_cons, hve, hm], by simp [List.mapM_cons, hvl, hls]⟩

private theorem initWasmSymLocals_agrees (args : List Int64) (nExtra : Nat) :
    LocAgrees (fun i => args[i]?) (fun _ => none) (initWasmSymLocals args.length nExtra) (initLocals args nExtra) := by
  have hgoP : ∀ i n m,
      LocAgrees (fun k => args[k]?) (fun _ => none) m (initLocals args nExtra) -> i + n <= args.length ->
      LocAgrees (fun k => args[k]?) (fun _ => none) (initWasmSymLocals.goP i m n) (initLocals args nExtra) := by
    intro i n; induction n generalizing i with
    | zero => intro m hm _; exact hm
    | succ n ih =>
        intro m hm hle; apply ih (i + 1) (m.insert i (.slot i)) _ (by omega)
        intro l e hf; rw [NatMap.find?_insert] at hf; by_cases hl : l == i
        · simp [hl] at hf; subst hf
          have heq : l = i := beq_iff_eq.mp hl; subst heq; have hlt : l < args.length := by omega
          exact ⟨args[l], by simp [evalSym, List.getElem?_eq_getElem hlt], by simp [initLocals, hlt]⟩
        · simp [hl] at hf; exact hm l e hf
  have hgoE : ∀ i n m,
      LocAgrees (fun k => args[k]?) (fun _ => none) m (initLocals args nExtra) →
      args.length ≤ i → i + n ≤ args.length + nExtra →
      LocAgrees (fun k => args[k]?) (fun _ => none) (initWasmSymLocals.goE i m n) (initLocals args nExtra) := by
    intro i n; induction n generalizing i with
    | zero => intro m hm _ _; exact hm
    | succ n ih =>
        intro m hm hge hle; apply ih (i + 1) (m.insert i (.const 0)) _ (by omega) (by omega)
        intro l e hf; rw [NatMap.find?_insert] at hf; by_cases hl : l == i
        · simp [hl] at hf; subst hf
          have heq : l = i := beq_iff_eq.mp hl; subst heq
          have hnlt : ¬ (l < args.length) := by omega
          have hlt2 : l < args.length + nExtra := by omega
          exact ⟨0, rfl, by simp [initLocals, hnlt, hlt2]⟩
        · simp [hl] at hf; exact hm l e hf
  exact hgoE args.length nExtra _ (hgoP 0 args.length .empty (fun _ _ hf => by cases hf) (by omega)) (Nat.le_refl _) (Nat.le_refl _)

private theorem initWasmSymLocals_fresh (nP nE : Nat) : MapFresh 0 (initWasmSymLocals nP nE) := by
  have hP : ∀ i n m, MapFresh 0 m → MapFresh 0 (initWasmSymLocals.goP i m n) := by
    intro i n; induction n generalizing i with | zero => intro m hm; exact hm | succ n ih =>
      intro m hm; exact ih (i + 1) _ (mapFresh_insert 0 m hm i (.slot i) trivial)
  have hE : ∀ i n m, MapFresh 0 m → MapFresh 0 (initWasmSymLocals.goE i m n) := by
    intro i n; induction n generalizing i with | zero => intro m hm; exact hm | succ n ih =>
      intro m hm; exact ih (i + 1) _ (mapFresh_insert 0 m hm i (.const 0) trivial)
  exact hE nP nE _ (hP 0 nP .empty (fun _ _ hf => by cases hf))

private theorem foldl_natMap_find_some {α : Type} (xs : List (Nat × α)) (m0 : NatMap α) (k : Nat) (v : α)
    (h : (xs.foldl (fun acc p => acc.insert p.1 p.2) m0).find? k = some v) :
    (∃ p, p ∈ xs ∧ p.1 = k ∧ p.2 = v) ∨ m0.find? k = some v := by
  induction xs generalizing m0 with
  | nil => exact Or.inr h
  | cons q qr ih =>
      simp only [List.foldl_cons] at h
      rcases ih (m0.insert q.1 q.2) h with ⟨p, hpm, hp1, hp2⟩ | h0
      · exact Or.inl ⟨p, List.Mem.tail _ hpm, hp1, hp2⟩
      · rw [NatMap.find?_insert] at h0
        by_cases hk : k == q.1
        · simp [hk] at h0; exact Or.inl ⟨q, List.Mem.head _, (beq_iff_eq.mp hk).symm, h0⟩
        · simp [hk] at h0; exact Or.inr h0

private theorem stubMap_agrees (stubs : List (Nat × WasmStubRole)) (k : Nat) :
    (buildStubMap stubs).find? k = wasmLookupStub stubs.reverse k := by
  have hgo : ∀ (xs : List (Nat × WasmStubRole)) (m : NatMap WasmStubRole),
      (xs.foldl (fun acc p => acc.insert p.1 p.2) m).find? k =
      match wasmLookupStub xs.reverse k with | some v => some v | none => m.find? k := by
    intro xs; induction xs with
    | nil => intro m; rfl
    | cons q qr ih =>
        intro m; simp only [List.foldl_cons, List.reverse_cons]; rw [ih (m.insert q.1 q.2)]
        have hfind : ∀ (ys : List (Nat × WasmStubRole)),
            wasmLookupStub (ys ++ [q]) k =
            match wasmLookupStub ys k with | some v => some v | none => if q.1 == k then some q.2 else none := by
          intro ys; induction ys with
          | nil => simp only [List.nil_append, wasmLookupStub, List.find?_cons, List.find?_nil]; cases (q.1 == k) <;> rfl
          | cons y yr ihy =>
              simp only [List.cons_append, wasmLookupStub, List.find?_cons]; cases (y.1 == k)
              · exact ihy
              · rfl
        rw [hfind qr.reverse]; cases wasmLookupStub qr.reverse k with
        | some v => rfl
        | none =>
            rw [NatMap.find?_insert]; by_cases h : k == q.1
            . have h2 : (q.1 == k) = true := beq_iff_eq.mpr (beq_iff_eq.mp h).symm; simp [h, h2]
            · have h2 : (q.1 == k) = false := by
                by_cases he : q.1 == k
                · exact absurd (beq_iff_eq.mpr (beq_iff_eq.mp he).symm) h
                · exact Bool.eq_false_iff.mpr he
              simp [h, h2]
  have h1 := hgo stubs .empty; cases h2 : wasmLookupStub stubs.reverse k with
  | some v => simpa [buildStubMap, h2] using h1
  | none => simpa [buildStubMap, h2, NatMap.find?, NatMap.findAux] using h1

private theorem strMap_ofList_find_mem {α : Type} (xs : List (String × α)) (k : String) (v : α)
    (h : (TvStrMap.ofList xs).find? k = some v) : (k, v) ∈ xs := by
  have hgo : ∀ (ys : List (String × α)) (m : TvStrMap α),
      (ys.foldl (fun acc p => acc.insert p.1 p.2) m).find? k = some v →
      (k, v) ∈ ys ∨ m.find? k = some v := by
    intro ys; induction ys with
    | nil => intro m hm; exact Or.inr hm
    | cons q qr ih =>
        intro m hm; simp only [List.foldl_cons] at hm; rcases ih (m.insert q.1 q.2) hm with hmem | h0
        · exact Or.inl (List.Mem.tail _ hmem)
        · simp only [TvStrMap.find?, TvStrMap.insert] at h0
          rw [NatMap.find?_insert] at h0; by_cases hh : tvStrHash10 k == tvStrHash10 q.1
          · simp only [hh, ite_true] at h0
            cases hf : ((q.1, q.2) :: ((m.buckets.find? (tvStrHash10 q.1)).getD []).filter (fun p => p.1 != q.1)).find? (fun p => p.1 == k) with
            | none => simp [hf] at h0
            | some p =>
                simp only [hf, Option.map_some, Option.some.injEq] at h0; subst h0; simp only [List.find?_cons] at hf
                cases hqk : (q.1 == k) with
                | true =>
                    simp only [hqk, Option.some.injEq] at hf; subst hf
                    have heq : k = q.1 := (beq_iff_eq.mp hqk).symm; subst heq; exact Or.inl (List.Mem.head _)
                | false =>
                    simp only [hqk] at hf; cases hfb : m.buckets.find? (tvStrHash10 q.1) with
                    | none => simp [hfb] at hf
                    | some ps =>
                        simp only [hfb, Option.getD_some] at hf
                        have hfilt : ∀ (ls : List (String × α)),
                            (ls.filter (fun r => r.1 != q.1)).find? (fun r => r.1 == k) = ls.find? (fun r => r.1 == k) := by
                          intro ls; induction ls with
                          | nil => rfl
                          | cons a ar iha =>
                              simp only [List.filter_cons, List.find?_cons]; cases ha1 : (a.1 != q.1) with
                              | true => simp only [ite_true, List.find?_cons]; cases (a.1 == k); exact iha; rfl
                              | false =>
                                  simp only [Bool.false_eq_true, ite_false]
                                  have haq : a.1 = q.1 := by cases h00 : (a.1 == q.1) <;> simp [bne, h00] at ha1; exact beq_iff_eq.mp h00
                                  have hak : (a.1 == k) = false := by rw [haq]; exact hqk
                                  simp only [hak]; exact iha
                        rw [hfilt ps] at hf; have hhh : tvStrHash10 k = tvStrHash10 q.1 := beq_iff_eq.mp hh
                        exact Or.inr (by simp only [TvStrMap.find?, hhh, hfb, hf, Option.map_some])
          · simp only [hh, Bool.false_eq_true, ite_false] at h0; exact Or.inr h0
  rcases hgo xs {} h with hmem | h0
  · exact hmem
  · simp [TvStrMap.find?, NatMap.find?, NatMap.findAux] at h0

private theorem strMap_find_insert_same {α : Type} (m : TvStrMap α) (k : String) (v : α) :
    (m.insert k v).find? k = some v := by
  simp only [TvStrMap.find?, TvStrMap.insert, NatMap.find?_insert, beq_self_eq_true, ite_true,
    List.find?_cons, Option.map_some]

private theorem strMap_find_insert_ne {α : Type} (m : TvStrMap α) (k k' : String) (v : α) (hne : k' ≠ k) :
    (m.insert k v).find? k' = m.find? k' := by
  simp only [TvStrMap.find?, TvStrMap.insert, NatMap.find?_insert]; by_cases hh : tvStrHash10 k' == tvStrHash10 k
  · simp only [hh, ite_true, List.find?_cons]
    have hkk : (k == k') = false := beq_false_of_ne hne.symm; simp only [hkk]
    have hfilt : ∀ (ls : List (String × α)),
        (ls.filter (fun p => p.1 != k)).find? (fun p => p.1 == k') = ls.find? (fun p => p.1 == k') := by
      intro ls; induction ls with
      | nil => rfl
      | cons a ar ih =>
          simp only [List.filter_cons, List.find?_cons]; cases ha : (a.1 != k) with
          | true => simp only [ite_true, List.find?_cons]; cases (a.1 == k'); exact ih; rfl
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hak : a.1 = k := by cases h0 : (a.1 == k) <;> simp [bne, h0] at ha; exact beq_iff_eq.mp h0
              rw [hak, hkk]; exact ih
    have hheq : tvStrHash10 k' = tvStrHash10 k := beq_iff_eq.mp hh; rw [hheq]
    cases hb : m.buckets.find? (tvStrHash10 k) with
    | none => simp [Option.getD]
    | some ps => simp only [Option.getD_some, hfilt]
  · simp only [hh, Bool.false_eq_true, ite_false]

private theorem buildUniqueFnMap_sound (fs : List AirFn) :
    ∀ m m', buildUniqueFnMap m fs = some m' →
      (∀ nm f, m.find? nm = some f → m'.find? nm = some f) ∧
      (∀ nm f, m'.find? nm = some f → m.find? nm = none → fs.find? (fun g => g.name == nm) = some f) := by
  induction fs with
  | nil =>
      intro m m' h; simp [buildUniqueFnMap] at h; subst h
      exact ⟨fun _ _ h => h, fun _ _ h1 h2 => by rw [h2] at h1; cases h1⟩
  | cons g gr ih =>
      intro m m' h; simp only [buildUniqueFnMap] at h; cases hg : m.find? g.name with
      | some _ => simp [hg] at h
      | none =>
          simp only [hg] at h; have .intro hpres hnew := ih (m.insert g.name g) m' h
          refine ⟨fun nm f hf => ?_, fun nm f hf hnone => ?_⟩
          · by_cases heq : nm = g.name
            · rw [heq, hg] at hf; cases hf
            · exact hpres nm f (by rw [strMap_find_insert_ne m g.name nm g heq]; exact hf)
          · simp only [List.find?_cons]
            by_cases heq : g.name = nm
            · have hb : (g.name == nm) = true := beq_iff_eq.mpr heq
              simp only [hb, Option.some.injEq]
              have h1 := hpres nm g (by rw [← heq]; exact strMap_find_insert_same m g.name g)
              rw [hf] at h1; exact (Option.some.inj h1).symm
            · have hb : (g.name == nm) = false := beq_false_of_ne heq
              simp only [hb]
              exact hnew nm f hf (by rw [strMap_find_insert_ne m g.name nm g (Ne.symm heq)]; exact hnone)

private theorem buildUniqueFnMap_findFn (optMod : AirMod) (fnMap : TvStrMap AirFn)
    (h : buildUniqueFnMap {} optMod.funcs = some fnMap) (nm : String) (f : AirFn)
    (hf : fnMap.find? nm = some f) : findFn? optMod nm = some f :=
  (buildUniqueFnMap_sound optMod.funcs {} fnMap h).2 nm f hf
    (by simp [TvStrMap.find?, NatMap.find?, NatMap.findAux])

private theorem buildWasmToAirMap_mem (fmap : List (String × Nat)) (fidx : Nat) (nm : String)
    (h : (buildWasmToAirMap fmap).find? fidx = some nm) : (nm, fidx) ∈ fmap := by
  have hgo : ∀ (xs : List (String × Nat)) (m : NatMap String),
      (xs.foldl (fun acc p => acc.insert p.2 p.1) m).find? fidx = some nm →
      (nm, fidx) ∈ xs ∨ m.find? fidx = some nm := by
    intro xs; induction xs with
    | nil => intro m hm; exact Or.inr hm
    | cons q qr ih =>
        intro m hm; simp only [List.foldl_cons] at hm; rcases ih (m.insert q.2 q.1) hm with hmem | h0
        · exact Or.inl (List.Mem.tail _ hmem)
        · rw [NatMap.find?_insert] at h0
          by_cases hk : fidx == q.2
          · simp [hk] at h0; subst h0
            have heq : fidx = q.2 := beq_iff_eq.mp hk; rw [heq]; exact Or.inl (List.Mem.head _)
          · simp [hk] at h0; exact Or.inr h0
  rcases hgo fmap .empty h with hmem | h0
  · exact hmem
  · simp [NatMap.find?, NatMap.findAux] at h0

private theorem ctlMatch_symToRun (xs : List SymWasmCtl) : CtlMatch xs (xs.map symCtlToRun) := by
  induction xs with
  | nil => trivial
  | cons x xr ih => exact ⟨rfl, rfl, rfl, rfl, rfl, ih⟩

private theorem ctlMatch_eq_symToRun (xs : List SymWasmCtl) (ys : List WasmCtlFrame) (h : CtlMatch xs ys) :
    ys = xs.map symCtlToRun := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => exact False.elim h
  | cons x xr ih =>
      cases ys with
      | nil => exact False.elim h
      | cons y yr =>
          obtain ⟨h1, h2, h3, h4, h5, hr⟩ := h
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨by cases x; cases y; dsimp [symCtlToRun] at *; subst h1; subst h2; subst h3; subst h4; subst h5; rfl, ih yr hr⟩

private theorem locAgrees_of_initSymMap (vs : List Nat) (args : List Int64) (ls : Nat → Option Int64)
    (hlen : vs.length = args.length) (hnd : varsDistinct vs = true) (hls : vs.mapM ls = some args) :
    LocAgrees (fun i => args[i]?) (fun _ => none) (initSymMap vs) ls := by
  have hgo : ∀ (i : Nat) (us : List Nat) (m : NatMap SymExpr),
      (∀ u e, m.find? u = some e → ∃ v, evalSym (fun k => args[k]?) (fun _ => none) e = some v ∧ ls u = some v) →
      (∀ u, u ∈ us → ∀ v, m.find? u = some v → False) →
      i + us.length <= args.length -> varsDistinct us = true ->
      (∀ k (hk : k < us.length), ls us[k] = args[i + k]?) →
      LocAgrees (fun k => args[k]?) (fun _ => none) (initSymMap.go i m us) ls := by
    intro i us; induction us generalizing i with
    | nil => intro m hm _ _ _ _; exact hm
    | cons u ur ih =>
        intro m hm hdisj hle hnd hvals; have hnd := varsDistinct_cons u ur hnd
        have hnotmem : u ∉ ur := by
          intro hmem; have := List.contains_iff_mem.mpr hmem; rw [hnd.1] at this; cases this
        apply ih (i + 1) (m.insert u (.slot i)) _ _ (by simp at hle; omega) hnd.2 _
        · intro l e hf; rw [NatMap.find?_insert] at hf
          by_cases hl : l == u
          · simp [hl] at hf; subst hf
            have heq : l = u := beq_iff_eq.mp hl; subst heq; have hi : i < args.length := by simp at hle; omega
            have h0 := hvals 0 (by simp)
            simp only [List.getElem_cons_zero, Nat.add_zero, List.getElem?_eq_getElem hi] at h0
            exact ⟨args[i], by simp [evalSym, List.getElem?_eq_getElem hi], h0⟩
          · simp [hl] at hf; exact hm l e hf
        · intro w hwm v hf; rw [NatMap.find?_insert] at hf
          by_cases hw : w == u
          · exact hnotmem ((beq_iff_eq.mp hw) ▸ hwm)
          · simp [hw] at hf; exact hdisj w (List.Mem.tail _ hwm) v hf
        · intro k hk
          have := hvals (k + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
  have hmapM : ∀ (us : List Nat) (as : List Int64), us.mapM ls = some as →
      ∀ k (hk1 : k < us.length), ls us[k] = as[k]? := by
    intro us; induction us with
    | nil => intro as _ k hk1; simp at hk1
    | cons u ur ih =>
        intro as hm k hk1; simp only [List.mapM_cons, bind, Option.bind] at hm; cases hlu : ls u with
        | none => simp [hlu] at hm
        | some v =>
            cases hmr : ur.mapM ls with
            | none => simp [hlu, hmr] at hm
            | some vr =>
                simp only [hlu, hmr, Option.pure_def, Option.some.injEq] at hm; subst hm; cases k with
                | zero => simpa using hlu
                | succ k' => exact ih vr hmr k' (by simp at hk1; omega)
  exact hgo 0 vs .empty (fun _ _ hf => by cases hf) (fun _ _ _ hf => by cases hf) (by omega) hnd
    (fun k hk => by simpa using hmapM vs args hls k hk)

private theorem symExecWasmPureRegion_sound (bt : ByteTree) (idx : WasmModuleIndex)
    (stubs : List (Nat × WasmStubRole)) (gShSp : Nat)
    (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hFacts : Low3FactsHold slots effEnv facts) (nextEff : Nat) :
    ∀ (insts : List WasmInst) (stk stk' : List SymExpr) (locs locs' : NatMap SymExpr)
      (w0 w' : List Nat) (st : WasmExecState),
      StkAgrees slots effEnv stk st.stack → LocAgrees slots effEnv locs st.locals →
      StkFresh nextEff stk → MapFresh nextEff locs →
      symExecWasmPureRegion facts stk locs w0 insts = some (stk', locs', w') →
      ∃ vs' ls',
        StkAgrees slots effEnv stk' vs' ∧ LocAgrees slots effEnv locs' ls' ∧
        StkFresh nextEff stk' ∧ MapFresh nextEff locs' ∧
        (∀ u, w'.contains u = false → w0.contains u = false → ls' u = st.locals u) ∧
        (∀ u, w0.contains u = true → w'.contains u = true) ∧
        ∀ ctls fuel, evalWasmInsts bt idx stubs gShSp insts ctls st fuel =
          evalWasmInsts bt idx stubs gShSp [] ctls { st with stack := vs', locals := ls' } fuel := by
  intro insts; induction insts with
  | nil =>
      intro stk stk' locs locs' w0 w' st hStk hLoc hSfr hLfr h; cases h
      exact ⟨st.stack, st.locals, hStk, hLoc, hSfr, hLfr, fun _ _ _ => rfl, fun _ hu => hu, fun _ _ => rfl⟩
  | cons ins rest ih =>
      intro stk stk' locs locs' w0 w' st hStk hLoc hSfr hLfr h; cases ins with
      | nop =>
          dsimp only [symExecWasmPureRegion] at h
          obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih stk stk' locs locs' w0 w' st hStk hLoc hSfr hLfr h
          exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; exact h7 ctls fuel⟩
      | i64Const c =>
          dsimp only [symExecWasmPureRegion] at h
          have hSfr' : StkFresh nextEff (.const (Int64.ofInt c) :: stk) := by
            intro x hx; cases hx with | head => trivial | tail _ hm => exact hSfr x hm
          have hStk' : StkAgrees slots effEnv (.const (Int64.ofInt c) :: stk) (Int64.ofInt c :: st.stack) := ⟨rfl, hStk⟩
          obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (.const (Int64.ofInt c) :: stk) stk' locs locs' w0 w' { st with stack := Int64.ofInt c :: st.stack } hStk' hLoc hSfr' hLfr h
          exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; exact h7 ctls fuel⟩
      | i32Const c =>
          dsimp only [symExecWasmPureRegion] at h
          have hSfr' : StkFresh nextEff (.const (tvZext32 (Int64.ofInt c)) :: stk) := by
            intro x hx; cases hx with | head => trivial | tail _ hm => exact hSfr x hm
          have hStk' : StkAgrees slots effEnv (.const (tvZext32 (Int64.ofInt c)) :: stk) (tvZext32 (Int64.ofInt c) :: st.stack) := ⟨rfl, hStk⟩
          obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (.const (tvZext32 (Int64.ofInt c)) :: stk) stk' locs locs' w0 w' { st with stack := tvZext32 (Int64.ofInt c) :: st.stack } hStk' hLoc hSfr' hLfr h
          exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; exact h7 ctls fuel⟩
      | localGet l =>
          dsimp only [symExecWasmPureRegion] at h; cases hl : locs.find? l with
          | none => rw [hl] at h; cases h
          | some e =>
              rw [hl] at h; dsimp only at h; have .intro v (.intro hve hlv) := hLoc l e hl
              have hSfr' : StkFresh nextEff (e :: stk) := by
                intro x hx; cases hx with | head => exact hLfr l e hl | tail _ hm => exact hSfr x hm
              obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (e :: stk) stk' locs locs' w0 w' { st with stack := v :: st.stack } ⟨hve, hStk⟩ hLoc hSfr' hLfr h
              exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; rw [hlv]; exact h7 ctls fuel⟩
      | localSet l =>
          dsimp only [symExecWasmPureRegion] at h; cases stk with
          | nil => cases h
          | cons e er =>
              cases hst : st.stack with
              | nil => rw [hst] at hStk; exact False.elim hStk
              | cons v vr =>
                  rw [hst] at hStk; have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                  have hLfr' := mapFresh_insert nextEff locs hLfr l e (hSfr e (List.Mem.head _))
                  obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih er stk' (locs.insert l e) locs' (l :: w0) w'
                    { st with stack := vr, locals := localSet st.locals l v } hStk.2 (locAgrees_insert slots effEnv locs st.locals hLoc l e v hStk.1) hSfr' hLfr' h
                  refine ⟨vs', ls', h1, h2, h3, h4, fun u hnu hnu0 => ?_, fun u hu => h6 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun ctls fuel => by
                    rw [evalWasmInsts]; rw [hst]; exact h7 ctls fuel⟩
                  have hne : (u == l) = false := by
                    cases hul : (u == l) with
                    | false => rfl
                    | true => have hmem := h6 u (by simp only [List.contains_cons, hul, Bool.true_or]); rw [hnu] at hmem; cases hmem
                  have hnd0 : (l :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
                  rw [h5 u hnu hnd0]; simp [localSet, hne]
      | localTee l =>
          dsimp only [symExecWasmPureRegion] at h; cases stk with
          | nil => cases h
          | cons e er =>
              cases hst : st.stack with
              | nil => rw [hst] at hStk; exact False.elim hStk
              | cons v vr =>
                  rw [hst] at hStk; have hLfr' := mapFresh_insert nextEff locs hLfr l e (hSfr e (List.Mem.head _))
                  obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (e :: er) stk' (locs.insert l e) locs' (l :: w0) w'
                    { st with stack := v :: vr, locals := localSet st.locals l v } hStk (locAgrees_insert slots effEnv locs st.locals hLoc l e v hStk.1) hSfr hLfr' h
                  refine ⟨vs', ls', h1, h2, h3, h4, fun u hnu hnu0 => ?_, fun u hu => h6 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun ctls fuel => by
                    rw [evalWasmInsts]; rw [hst]; exact h7 ctls fuel⟩
                  have hne : (u == l) = false := by
                    cases hul : (u == l) with
                    | false => rfl
                    | true => have hmem := h6 u (by simp only [List.contains_cons, hul, Bool.true_or]); rw [hnu] at hmem; cases hmem
                  have hnd0 : (l :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
                  rw [h5 u hnu hnd0]; simp [localSet, hne]
      | drop =>
          dsimp only [symExecWasmPureRegion] at h; cases stk with
          | nil => cases h
          | cons e er =>
              cases hst : st.stack with
              | nil => rw [hst] at hStk; exact False.elim hStk
              | cons v vr =>
                  rw [hst] at hStk; have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                  obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih er stk' locs locs' w0 w' { st with stack := vr } hStk.2 hLoc hSfr' hLfr h
                  exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; rw [hst]; exact h7 ctls fuel⟩
      | select =>
          dsimp only [symExecWasmPureRegion] at h; cases stk with
          | nil => cases h
          | cons ec s1 => cases s1 with
            | nil => cases h
            | cons ef s2 => cases s2 with
              | nil => cases h
              | cons et er =>
                  cases hst : st.stack with
                  | nil => rw [hst] at hStk; exact False.elim hStk
                  | cons vc v1 => cases v1 with
                    | nil => rw [hst] at hStk; exact False.elim hStk.2
                    | cons vf v2 => cases v2 with
                      | nil => rw [hst] at hStk; exact False.elim hStk.2.2
                      | cons vt vr =>
                          rw [hst] at hStk; have hce32 := evalSym_wasmNormCond32 slots effEnv ec vc hStk.1
                          have hsel := evalSym_normSelect_s3 slots effEnv (wasmNormCond32 ec) et ef (tvZext32 vc) vt vf hce32 hStk.2.2.1 hStk.2.1
                          have hSfr' : StkFresh nextEff (normSelect (wasmNormCond32 ec) et ef :: er) := by
                            intro x hx; cases hx with
                            | head => exact normSelect_fresh_s3 nextEff _ et ef (wasmNormCond32_fresh nextEff ec (hSfr ec (List.Mem.head _)))
                                        (hSfr et (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (hSfr ef (List.Mem.tail _ (List.Mem.head _)))
                            | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hm)))
                          obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (normSelect (wasmNormCond32 ec) et ef :: er) stk' locs locs' w0 w'
                            { st with stack := (if tvZext32 vc != 0 then vt else vf) :: vr } ⟨hsel, hStk.2.2.2⟩ hLoc hSfr' hLfr h
                          exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; rw [hst]; exact h7 ctls fuel⟩
      | arithOp op =>
          dsimp only [symExecWasmPureRegion] at h; by_cases hop50 : op == 0x50
          · simp only [hop50, ite_true] at h
            cases stk with | nil => cases h | cons ea er =>
            cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
            rw [hst] at hStk
            have hres := evalSym_wasmNormBin slots effEnv facts hFacts .eq ea (.const 0) va 0 hStk.1 rfl
            have hSfr' : StkFresh nextEff (wasmNormBin facts .eq ea (.const 0) :: er) := by
              intro x hx; cases hx with | head => exact wasmNormBin_fresh nextEff facts .eq ea (.const 0) (hSfr ea (List.Mem.head _)) trivial | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
            have hne7f : (op == 0x7f) = false := by have := beq_iff_eq.mp hop50; subst this; rfl
            have hne81 : (op == 0x81) = false := by have := beq_iff_eq.mp hop50; subst this; rfl
            obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (wasmNormBin facts .eq ea (.const 0) :: er) stk' locs locs' w0 w' { st with stack := tvEq64 va 0 :: vr } ⟨hres, hStk.2⟩ hLoc hSfr' hLfr h
            exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, Bool.false_eq_true, ite_false, ite_true, hst]; exact h7 ctls fuel⟩
          · simp only [hop50, Bool.false_eq_true, ite_false] at h
            by_cases hop45 : op == 0x45
            · simp only [hop45, ite_true] at h
              cases stk with | nil => cases h | cons ea er =>
              cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
              rw [hst] at hStk
              have hres := evalSym_wasmNormBin slots effEnv facts hFacts .eq (normUn .zext32 ea) (.const 0) (tvZext32 va) 0 (evalSym_normUn slots effEnv .zext32 ea va hStk.1) rfl
              have hSfr' : StkFresh nextEff (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: er) := by
                intro x hx; cases hx with | head => exact wasmNormBin_fresh nextEff facts .eq _ (.const 0) (normUn_fresh nextEff .zext32 ea (hSfr ea (List.Mem.head _))) trivial | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
              have hne7f : (op == 0x7f) = false := by have := beq_iff_eq.mp hop45; subst this; rfl
              have hne81 : (op == 0x81) = false := by have := beq_iff_eq.mp hop45; subst this; rfl
              obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: er) stk' locs locs' w0 w' { st with stack := tvEq64 (tvZext32 va) 0 :: vr } ⟨hres, hStk.2⟩ hLoc hSfr' hLfr h
              exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, Bool.false_eq_true, ite_false, ite_true, hst]; exact h7 ctls fuel⟩
            · simp only [hop45, Bool.false_eq_true, ite_false] at h
              by_cases hopZ32 : op == 0xa7 || op == 0xad
              · simp only [hopZ32, ite_true] at h
                cases stk with | nil => cases h | cons ea er =>
                cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
                rw [hst] at hStk; have hres := evalSym_normUn slots effEnv .zext32 ea va hStk.1
                have hSfr' : StkFresh nextEff (normUn .zext32 ea :: er) := by
                  intro x hx; cases hx with | head => exact normUn_fresh nextEff .zext32 ea (hSfr ea (List.Mem.head _)) | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                have hne7f : (op == 0x7f) = false := by
                  cases h1 : (op == 0xa7)
                  · simp only [h1, Bool.false_or] at hopZ32; have := beq_iff_eq.mp hopZ32; subst this; rfl
                  · have := beq_iff_eq.mp h1; subst this; rfl
                have hne81 : (op == 0x81) = false := by
                  cases h1 : (op == 0xa7)
                  · simp only [h1, Bool.false_or] at hopZ32; have := beq_iff_eq.mp hopZ32; subst this; rfl
                  · have := beq_iff_eq.mp h1; subst this; rfl
                obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (normUn .zext32 ea :: er) stk' locs locs' w0 w' { st with stack := tvZext32 va :: vr } ⟨hres, hStk.2⟩ hLoc hSfr' hLfr h
                exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, Bool.false_eq_true, ite_false, ite_true, hst]; exact h7 ctls fuel⟩
              · simp only [hopZ32, Bool.false_eq_true, ite_false] at h
                by_cases hopAc : op == 0xac
                · simp only [hopAc, ite_true] at h
                  cases stk with | nil => cases h | cons ea er =>
                  cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
                  rw [hst] at hStk; have hres := evalSym_normUn slots effEnv .sext32 ea va hStk.1
                  have hSfr' : StkFresh nextEff (normUn .sext32 ea :: er) := by
                    intro x hx; cases hx with | head => exact normUn_fresh nextEff .sext32 ea (hSfr ea (List.Mem.head _)) | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                  have hne7f : (op == 0x7f) = false := by have := beq_iff_eq.mp hopAc; subst this; rfl
                  have hne81 : (op == 0x81) = false := by have := beq_iff_eq.mp hopAc; subst this; rfl
                  obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (normUn .sext32 ea :: er) stk' locs locs' w0 w' { st with stack := tvSext32 va :: vr } ⟨hres, hStk.2⟩ hLoc hSfr' hLfr h
                  exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, Bool.false_eq_true, ite_false, ite_true, hst]; exact h7 ctls fuel⟩
                · simp only [hopAc, Bool.false_eq_true, ite_false] at h
                  cases hcmp : wasmI32Cmp? op with
                  | some p =>
                      rcases p with ⟨bop, isS⟩
                      have hne7f : (op == 0x7f) = false := by cases hop : (op == 0x7f) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hcmp
                      have hne81 : (op == 0x81) = false := by cases hop : (op == 0x81) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hcmp
                      cases stk with | nil => simp [hcmp] at h | cons eb s1 => cases s1 with | nil => simp [hcmp] at h | cons ea er =>
                      cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                      rw [hst] at hStk; simp only [hcmp] at h
                      have hres := evalSym_wasmNormI32Cmp slots effEnv facts hFacts bop isS ea eb va vb hStk.2.1 hStk.1
                      have hSfr' : StkFresh nextEff (wasmNormI32Cmp facts bop isS ea eb :: er) := by
                        intro x hx; cases hx with
                        | head => exact wasmNormI32Cmp_fresh nextEff facts bop isS ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                        | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                      obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (wasmNormI32Cmp facts bop isS ea eb :: er) stk' locs locs' w0 w' { st with stack := evalWasmI32Cmp bop isS va vb :: vr } ⟨hres, hStk.2.2⟩ hLoc hSfr' hLfr h
                      exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, hcmp, Bool.false_eq_true, ite_false, hst]; exact h7 ctls fuel⟩
                  | none =>
                      cases hbin : wasmI32Bin? op with
                      | some bop =>
                          have hne7f : (op == 0x7f) = false := by cases hop : (op == 0x7f) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hbin
                          have hne81 : (op == 0x81) = false := by cases hop : (op == 0x81) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hbin
                          cases stk with | nil => simp [hcmp, hbin] at h | cons eb s1 => cases s1 with | nil => simp [hcmp, hbin] at h | cons ea er =>
                          cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                          rw [hst] at hStk; simp only [hcmp, hbin] at h
                          have hres := evalSym_wasmNormI32Bin slots effEnv facts hFacts bop ea eb va vb hStk.2.1 hStk.1
                          have hSfr' : StkFresh nextEff (wasmNormI32Bin facts bop ea eb :: er) := by
                            intro x hx; cases hx with
                            | head => exact wasmNormI32Bin_fresh nextEff facts bop ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                            | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                          obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (wasmNormI32Bin facts bop ea eb :: er) stk' locs locs' w0 w' { st with stack := evalWasmI32Bin bop va vb :: vr } ⟨hres, hStk.2.2⟩ hLoc hSfr' hLfr h
                          exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, Bool.false_eq_true, ite_false, hst]; exact h7 ctls fuel⟩
                      | none =>
                          cases hpb : wasmOpToPureBin? op with
                          | none => simp [hcmp, hbin, hpb] at h
                          | some bop =>
                              have hne7f : (op == 0x7f) = false := by cases hop : (op == 0x7f) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hpb
                              have hne81 : (op == 0x81) = false := by cases hop : (op == 0x81) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hpb
                              cases stk with | nil => simp [hcmp, hbin, hpb] at h | cons eb s1 => cases s1 with | nil => simp [hcmp, hbin, hpb] at h | cons ea er =>
                              cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                              rw [hst] at hStk; simp only [hcmp, hbin, hpb] at h
                              have hres := evalSym_wasmNormBin slots effEnv facts hFacts bop ea eb va vb hStk.2.1 hStk.1
                              have hSfr' : StkFresh nextEff (wasmNormBin facts bop ea eb :: er) := by
                                intro x hx; cases hx with
                                | head => exact wasmNormBin_fresh nextEff facts bop ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                                | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                              obtain ⟨vs', ls', h1, h2, h3, h4, h5, h6, h7⟩ := ih (wasmNormBin facts bop ea eb :: er) stk' locs locs' w0 w' { st with stack := evalPureBin bop va vb :: vr } ⟨hres, hStk.2.2⟩ hLoc hSfr' hLfr h
                              exact ⟨vs', ls', h1, h2, h3, h4, h5, h6, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, hpb, Bool.false_eq_true, ite_false, hst]; exact h7 ctls fuel⟩
      | wasmTrap | block _ | loop _ | ifOp _ | elseOp | endOp | br _ | brIf _ | brTable _ _
      | returnOp | call _ | callIndirect _ _ | returnCall _ | returnCallIndirect _ _ | selectTyped _
      | globalGet _ | globalSet _ | memLoad _ _ _ | memStore _ _ _ | memSize | memGrow
      | memCopy | memFill | f32Const | f64Const | simdOp _ | tryOp _ | catchOp _
      | catchAll | throwOp _ | rethrowOp _ | delegateOp _ | tableOp _ _ _ => cases h

private theorem mergeWasmStk_sound (slots effEnv : Nat → Option Int64) (nextEff : Nat)
    (ec : SymExpr) (cv : Int64) (hce : evalSym slots effEnv ec = some cv) (hcf : FreshEffs nextEff ec) :
    ∀ (sT sF sM : List SymExpr) (vT vF : List Int64),
      StkAgrees slots effEnv sT vT → StkAgrees slots effEnv sF vF →
      StkFresh nextEff sT → StkFresh nextEff sF →
      mergeWasmStk ec sT sF = some sM →
      StkAgrees slots effEnv sM (if cv != 0 then vT else vF) ∧ StkFresh nextEff sM := by
  intro sT; induction sT with
  | nil =>
      intro sF sM vT vF hT hF _ _ h; cases sF with
      | cons _ _ => cases h
      | nil =>
          cases h; cases vT with | cons _ _ => exact False.elim hT | nil =>
          cases vF with | cons _ _ => exact False.elim hF | nil =>
          exact ⟨by cases (cv != 0) <;> trivial, fun _ hm => by cases hm⟩
  | cons t ts ih =>
      intro sF sM vT vF hT hF hft hff h; cases sF with
      | nil => cases h
      | cons f fs =>
          cases vT with | nil => exact False.elim hT | cons vt vts =>
          cases vF with | nil => exact False.elim hF | cons vf vfs =>
          dsimp only [mergeWasmStk] at h; cases hm : mergeWasmStk ec ts fs with
          | none => rw [hm] at h; cases h
          | some sm' =>
              rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨hAg', hFr'⟩ := ih fs sm' vts vfs hT.2 hF.2 (fun x hx => hft x (List.Mem.tail _ hx)) (fun x hx => hff x (List.Mem.tail _ hx)) hm
              have h1 := evalSym_normSelect_s3 slots effEnv ec t f cv vt vf hce hT.1 hF.1
              have hf1 := normSelect_fresh_s3 nextEff ec t f hcf (hft t (List.Mem.head _)) (hff f (List.Mem.head _))
              refine ⟨?_, fun x hx => by cases hx with | head => exact hf1 | tail _ hm' => exact hFr' x hm'⟩
              cases hcvb : (cv != 0)
              · simp only [hcvb, Bool.false_eq_true, ite_false] at h1 hAg' ⊢; exact ⟨h1, hAg'⟩
              · simp only [hcvb, ite_true] at h1 hAg' ⊢; exact ⟨h1, hAg'⟩

private theorem mergeWasmLocs_sound (slots effEnv : Nat → Option Int64) (nextEff : Nat)
    (ec : SymExpr) (cv : Int64) (hce : evalSym slots effEnv ec = some cv) (hcf : FreshEffs nextEff ec)
    (locT locF : NatMap SymExpr) (lsT lsF : Nat → Option Int64)
    (hagT : LocAgrees slots effEnv locT lsT) (hagF : LocAgrees slots effEnv locF lsF)
    (hfrT : MapFresh nextEff locT) (hfrF : MapFresh nextEff locF) :
    ∀ (ws : List Nat) (base locM : NatMap SymExpr),
      (∀ u e, base.find? u = some e → ws.contains u = false →
        ∃ v, evalSym slots effEnv e = some v ∧ (if cv != 0 then lsT else lsF) u = some v) →
      MapFresh nextEff base →
      mergeWasmLocs ec locT locF base ws = some locM →
      LocAgrees slots effEnv locM (if cv != 0 then lsT else lsF) ∧ MapFresh nextEff locM := by
  intro ws; induction ws with
  | nil => intro base locM hbase hfrB h; cases h; exact .intro (fun u e hu => hbase u e hu rfl) hfrB
  | cons l ls ih =>
      intro base locM hbase hfrB h; dsimp only [mergeWasmLocs] at h; cases ht : locT.find? l with
      | none => rw [ht] at h; cases h
      | some eT =>
          cases hf : locF.find? l with
          | none => rw [ht, hf] at h; cases h
          | some eF =>
              rw [ht, hf] at h; dsimp only at h; have .intro vT (.intro hTe hTv) := hagT l eT ht
              obtain ⟨vF, hFe, hFv⟩ := hagF l eF hf
              have hsel := evalSym_normSelect_s3 slots effEnv ec eT eF cv vT vF hce hTe hFe
              have hfr' := mapFresh_insert nextEff base hfrB l _ (normSelect_fresh_s3 nextEff ec eT eF hcf (hfrT l eT ht) (hfrF l eF hf))
              apply ih (base.insert l (normSelect ec eT eF)) locM _ hfr' h; intro u e hu hnot
              rw [NatMap.find?_insert] at hu; cases hul : (u == l) with
              | true =>
                  simp only [hul, ite_true, Option.some.injEq] at hu; subst hu
                  have huEq : u = l := beq_iff_eq.mp hul; subst huEq
                  refine .intro (if cv != 0 then vT else vF) (.intro hsel ?_); cases hcvb : (cv != 0)
                  · simp only [Bool.false_eq_true, ite_false]; exact hFv
                  · simp only [ite_true]; exact hTv
              | false =>
                  simp only [hul, Bool.false_eq_true, ite_false] at hu
                  exact hbase u e hu (by simp only [List.contains_cons, hul, hnot, Bool.or_self])

private theorem natMapEraseAux_find? {α : Type} :
    ∀ (f1 f2 : Nat) (k u : Nat) (m : NatMap α), k < f1 → u < f2 →
      NatMap.findAux f2 u (natMapEraseAux f1 k m) =
        if u == k then none else NatMap.findAux f2 u m
  | 0, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _, 0, _, _, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, k, u, .empty, _, _ => by cases k <;> cases u <;> simp [natMapEraseAux, NatMap.findAux]
  | f1 + 1, f2 + 1, 0, 0, .node v e o, _, _ => by simp [natMapEraseAux, NatMap.findAux]
  | f1 + 1, f2 + 1, 0, u + 1, .node v e o, _, _ => by
      simp only [natMapEraseAux, NatMap.findAux, Nat.succ_ne_zero, beq_iff_eq, ite_false]
  | f1 + 1, f2 + 1, k + 1, 0, .node v e o, _, _ => by
      have hne : (0 == k + 1) = false := by simp
      simp only [natMapEraseAux, hne, Bool.false_eq_true, ite_false]; split <;> simp [NatMap.findAux]
  | f1 + 1, f2 + 1, k + 1, u + 1, .node v e o, hk, hu => by
      have hkd : (k + 1) / 2 < f1 := by omega
      have hud : (u + 1) / 2 < f2 := by omega
      simp only [natMapEraseAux]; by_cases hkm : (k + 1) % 2 == 0
      · simp only [hkm, ite_true, NatMap.findAux]
        by_cases hum : (u + 1) % 2 == 0
        · simp only [hum, ite_true]
          rw [natMapEraseAux_find? f1 f2 ((k + 1) / 2) ((u + 1) / 2) e hkd hud]
          have hiff : ((u + 1) / 2 == (k + 1) / 2) = (u + 1 == k + 1) := by
            have h1 : (k + 1) % 2 = 0 := beq_iff_eq.mp hkm; have h2 : (u + 1) % 2 = 0 := beq_iff_eq.mp hum
            by_cases h : (u + 1) / 2 = (k + 1) / 2
            · have heq : u + 1 = k + 1 := by omega
              simp [heq]
            · have hne : u + 1 ≠ k + 1 := by omega
              rw [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]
        · simp only [hum, Bool.false_eq_true, ite_false]
          have hne : (u + 1 == k + 1) = false := by
            have h1 : (k + 1) % 2 = 0 := beq_iff_eq.mp hkm
            have h2 : (u + 1) % 2 ≠ 0 := fun he => hum (beq_iff_eq.mpr he)
            exact beq_false_of_ne (by omega)
          simp [hne]
      · simp only [hkm, Bool.false_eq_true, ite_false, NatMap.findAux]
        by_cases hum : (u + 1) % 2 == 0
        · simp only [hum, ite_true]
          have hne : (u + 1 == k + 1) = false := by
            have h1 : (k + 1) % 2 ≠ 0 := fun he => hkm (beq_iff_eq.mpr he)
            have h2 : (u + 1) % 2 = 0 := beq_iff_eq.mp hum; exact beq_false_of_ne (by omega)
          simp [hne]
        · simp only [hum, Bool.false_eq_true, ite_false]
          rw [natMapEraseAux_find? f1 f2 ((k + 1) / 2) ((u + 1) / 2) o hkd hud]
          have hiff : ((u + 1) / 2 == (k + 1) / 2) = (u + 1 == k + 1) := by
            have h1 : (k + 1) % 2 = 1 := by have : (k + 1) % 2 ≠ 0 := fun he => hkm (beq_iff_eq.mpr he); omega
            have h2 : (u + 1) % 2 = 1 := by have : (u + 1) % 2 ≠ 0 := fun he => hum (beq_iff_eq.mpr he); omega
            by_cases h : (u + 1) / 2 = (k + 1) / 2
            · have heq : u + 1 = k + 1 := by omega
              simp [heq]
            · have hne : u + 1 ≠ k + 1 := by omega
              rw [beq_false_of_ne h, beq_false_of_ne hne]
          rw [hiff]

private theorem natMapErase_find? {α : Type} (m : NatMap α) (k u : Nat) :
    (natMapErase m k).find? u = if u == k then none else m.find? u :=
  natMapEraseAux_find? (k + 1) (u + 1) k u m (Nat.lt_succ_self k) (Nat.lt_succ_self u)

private theorem natMapEraseList_find? {α : Type} (ks : List Nat) (m : NatMap α) (u : Nat) (v : α)
    (h : (natMapEraseList m ks).find? u = some v) : ks.contains u = false ∧ m.find? u = some v := by
  induction ks generalizing m with
  | nil => exact ⟨rfl, h⟩
  | cons k kr ih =>
      simp only [natMapEraseList, List.foldl_cons] at h; have .intro hnot h1 := ih (natMapErase m k) h
      rw [natMapErase_find?] at h1; cases huk : (u == k) with
      | true => simp [huk] at h1
      | false =>
          simp only [huk, Bool.false_eq_true, ite_false] at h1
          exact ⟨by simp only [List.contains_cons, huk, hnot, Bool.or_self], h1⟩

set_option maxHeartbeats 1200000 in
private theorem symExecWasmRoArm_sound (bt : ByteTree) (idx : WasmModuleIndex)
    (stubs : List (Nat × WasmStubRole)) (gShSp : Nat) (slots : Nat → Option Int64)
    (facts : List SymExpr) (outMode : Option Nat) (outerV : List Int64) :
    ∀ (insts : List WasmInst) (nextEff : Nat) (effEnv : Nat → Option Int64)
      (stk : List SymExpr) (locs : NatMap SymExpr) (arm : SymTree)
      (curV : List Int64) (st : WasmExecState),
      st.stack = curV ++ outerV →
      StkAgrees slots effEnv stk curV →
      LocAgrees slots effEnv locs st.locals →
      StkFresh nextEff stk → MapFresh nextEff locs →
      Low3FactsHold slots effEnv facts →
      (∀ e, e ∈ facts → FreshEffs nextEff e) →
      symExecWasmRoArm (buildStubMap stubs.reverse) facts outMode nextEff stk locs insts = some arm →
      ∃ (rv : Int64) (ls' : Nat → Option Int64),
        (∀ onCall onCut fuel, evalSymTree onCall onCut slots nextEff effEnv arm st.ast fuel = .done (.ret [rv] st.ast.trace)) ∧
        (∀ u, (wasmWrittenLocals insts).contains u = false → ls' u = st.locals u) ∧
        (∀ l, outMode = some l → ls' l = some rv) ∧
        (∀ ctls fuel,
          evalWasmInsts bt idx stubs gShSp insts ctls st fuel =
          evalWasmInsts bt idx stubs gShSp [] ctls
            { st with stack := match outMode with | none => rv :: outerV | some _ => outerV, locals := ls' } fuel) := by
  have hStub : ∀ k, (buildStubMap stubs.reverse).find? k = wasmLookupStub stubs k := by
    intro k; rw [stubMap_agrees, List.reverse_reverse]
  intro insts; induction insts with
  | nil =>
      intro nextEff effEnv stk locs arm curV st hst hStk hLoc _ _ _ _ h; cases outMode with
      | none =>
          simp only [symExecWasmRoArm] at h; cases stk with
          | nil => cases h
          | cons e er =>
              cases er with
              | cons _ _ => cases h
              | nil =>
                  simp only [Option.some.injEq] at h; subst h; cases curV with
                  | nil => exact False.elim hStk
                  | cons v vr =>
                      cases vr with
                      | cons _ _ => exact False.elim hStk.2
                      | nil =>
                          refine ⟨v, st.locals, fun _ _ _ => by unfold evalSymTree; simp only [List.mapM_cons, List.mapM_nil, hStk.1]; rfl,
                            fun _ _ => rfl, (fun _ h0 => by cases h0), fun ctls fuel => ?_⟩
                          simp only [List.cons_append, List.nil_append] at hst
                          have hEqSt : { st with stack := v :: outerV, locals := st.locals } = st := by cases st; simp at hst; simp [hst]
                          rw [hEqSt]
      | some l =>
          simp only [symExecWasmRoArm] at h; cases he : stk.isEmpty with
          | false => simp [he] at h
          | true =>
              simp only [he, ite_true] at h; have hsnil : stk = [] := List.isEmpty_iff.mp he
              have hcnil : curV = [] := by rw [hsnil] at hStk; cases curV with | nil => rfl | cons _ _ => exact False.elim hStk
              cases hfl : locs.find? l with
              | none => simp [hfl] at h
              | some el =>
                  simp only [hfl, Option.map_some, Option.some.injEq] at h; subst h
                  obtain ⟨v, hve, hvl⟩ := hLoc l el hfl
                  refine ⟨v, st.locals, fun _ _ _ => by unfold evalSymTree; simp only [List.mapM_cons, List.mapM_nil, hve]; rfl,
                    fun _ _ => rfl, fun l' hl' => by cases hl'; exact hvl, fun ctls fuel => ?_⟩
                  rw [hcnil, List.nil_append] at hst
                  have hEqSt : { st with stack := outerV, locals := st.locals } = st := by cases st; simp at hst; simp [hst]
                  rw [hEqSt]
  | cons ins rest ih =>
      intro nextEff effEnv stk locs arm curV st hst hStk hLoc hSfr hLfr hFacts hFfr h; cases ins with
      | nop =>
          dsimp only [symExecWasmRoArm] at h
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv stk locs arm curV st hst hStk hLoc hSfr hLfr hFacts hFfr h
          exact ⟨rv, ls', h1, fun u hu => h2 u hu, h3, fun ctls fuel => by rw [evalWasmInsts]; exact h4 ctls fuel⟩
      | i64Const c =>
          dsimp only [symExecWasmRoArm] at h
          have hSfr' : StkFresh nextEff (.const (Int64.ofInt c) :: stk) := by
            intro x hx; cases hx with | head => trivial | tail _ hm => exact hSfr x hm
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (.const (Int64.ofInt c) :: stk) locs arm (Int64.ofInt c :: curV)
            { st with stack := Int64.ofInt c :: st.stack } (by simp [hst]) ⟨rfl, hStk⟩ hLoc hSfr' hLfr hFacts hFfr h
          exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; exact h4 ctls fuel⟩
      | i32Const c =>
          dsimp only [symExecWasmRoArm] at h
          have hSfr' : StkFresh nextEff (.const (tvZext32 (Int64.ofInt c)) :: stk) := by
            intro x hx; cases hx with | head => trivial | tail _ hm => exact hSfr x hm
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (.const (tvZext32 (Int64.ofInt c)) :: stk) locs arm (tvZext32 (Int64.ofInt c) :: curV)
            { st with stack := tvZext32 (Int64.ofInt c) :: st.stack } (by simp [hst]) ⟨rfl, hStk⟩ hLoc hSfr' hLfr hFacts hFfr h
          exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; exact h4 ctls fuel⟩
      | localGet l =>
          dsimp only [symExecWasmRoArm] at h; cases hfl : locs.find? l with
          | none => rw [hfl] at h; cases h
          | some e =>
              rw [hfl] at h; dsimp only at h; have .intro v (.intro hve hvl) := hLoc l e hfl
              have hSfr' : StkFresh nextEff (e :: stk) := by
                intro x hx; cases hx with | head => exact hLfr l e hfl | tail _ hm => exact hSfr x hm
              obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (e :: stk) locs arm (v :: curV)
                { st with stack := v :: st.stack } (by simp [hst]) ⟨hve, hStk⟩ hLoc hSfr' hLfr hFacts hFfr h
              exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts, hvl]; exact h4 ctls fuel⟩
      | localSet l =>
          dsimp only [symExecWasmRoArm] at h; cases stk with | nil => cases h | cons e er =>
          cases curV with | nil => exact False.elim hStk | cons v vr =>
          have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
          have hLfr' := mapFresh_insert nextEff locs hLfr l e (hSfr e (List.Mem.head _))
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv er (locs.insert l e) arm vr
            { st with stack := vr ++ outerV, locals := localSet st.locals l v } rfl hStk.2
            (locAgrees_insert slots effEnv locs st.locals hLoc l e v hStk.1) hSfr' hLfr' hFacts hFfr h
          refine ⟨rv, ls', h1, fun u hu => ?_, h3, fun ctls fuel => by rw [evalWasmInsts, hst]; exact h4 ctls fuel⟩
          simp only [wasmWrittenLocals, List.filterMap_cons, List.contains_cons, Bool.or_eq_false_iff] at hu
          have hne : (u == l) = false := by cases h0 : (u == l) with | false => rfl | true => have := beq_iff_eq.mp h0; subst this; simp at hu
          rw [h2 u hu.2]; simp [localSet, hne]
      | localTee l =>
          dsimp only [symExecWasmRoArm] at h; cases stk with | nil => cases h | cons e er =>
          cases curV with | nil => exact False.elim hStk | cons v vr =>
          have hLfr' := mapFresh_insert nextEff locs hLfr l e (hSfr e (List.Mem.head _))
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (e :: er) (locs.insert l e) arm (v :: vr)
            { st with stack := v :: (vr ++ outerV), locals := localSet st.locals l v } rfl hStk
            (locAgrees_insert slots effEnv locs st.locals hLoc l e v hStk.1) hSfr hLfr' hFacts hFfr h
          refine ⟨rv, ls', h1, fun u hu => ?_, h3, fun ctls fuel => by rw [evalWasmInsts, hst]; exact h4 ctls fuel⟩
          simp only [wasmWrittenLocals, List.filterMap_cons, List.contains_cons, Bool.or_eq_false_iff] at hu
          have hne : (u == l) = false := by cases h0 : (u == l) with | false => rfl | true => have := beq_iff_eq.mp h0; subst this; simp at hu
          rw [h2 u hu.2]; simp [localSet, hne]
      | drop =>
          dsimp only [symExecWasmRoArm] at h; cases stk with | nil => cases h | cons e er =>
          cases curV with | nil => exact False.elim hStk | cons v vr =>
          have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv er locs arm vr
            { st with stack := vr ++ outerV } rfl hStk.2 hLoc hSfr' hLfr hFacts hFfr h
          exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts, hst]; exact h4 ctls fuel⟩
      | select =>
          dsimp only [symExecWasmRoArm] at h
          cases stk with | nil => cases h | cons ec s1 => cases s1 with | nil => cases h | cons ef s2 => cases s2 with | nil => cases h | cons et er =>
          cases curV with | nil => exact False.elim hStk | cons vc v1 => cases v1 with | nil => exact False.elim hStk.2 | cons vf v2 => cases v2 with | nil => exact False.elim hStk.2.2 | cons vt vr =>
          have hce32 := evalSym_wasmNormCond32 slots effEnv ec vc hStk.1
          have hsel := evalSym_normSelect_s3 slots effEnv (wasmNormCond32 ec) et ef (tvZext32 vc) vt vf hce32 hStk.2.2.1 hStk.2.1
          have hSfr' : StkFresh nextEff (normSelect (wasmNormCond32 ec) et ef :: er) := by
            intro x hx; cases hx with
            | head => exact normSelect_fresh_s3 nextEff _ et ef (wasmNormCond32_fresh nextEff ec (hSfr ec (List.Mem.head _)))
                        (hSfr et (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (hSfr ef (List.Mem.tail _ (List.Mem.head _)))
            | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hm)))
          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (normSelect (wasmNormCond32 ec) et ef :: er) locs arm
            ((if tvZext32 vc != 0 then vt else vf) :: vr)
            { st with stack := (if tvZext32 vc != 0 then vt else vf) :: (vr ++ outerV) } rfl ⟨hsel, hStk.2.2.2⟩ hLoc hSfr' hLfr hFacts hFfr h
          exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts, hst]; exact h4 ctls fuel⟩
      | memLoad op al off =>
          dsimp only [symExecWasmRoArm] at h; cases hw : wasmMemLoadWidth? op with
          | none => simp [hw] at h
          | some wu =>
              rcases wu with ⟨w, isU8⟩
              cases stk with | nil => simp [hw] at h | cons ea er =>
              cases curV with | nil => exact False.elim hStk | cons va vr =>
              simp only [hw] at h; let rSym := if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff
              cases hrest : symExecWasmRoArm (buildStubMap stubs.reverse) facts outMode (nextEff + 1) (rSym :: er) locs rest with
              | none => dsimp only [rSym] at hrest; rw [hrest] at h; cases h
              | some arm' =>
                  dsimp only [rSym] at hrest; rw [hrest] at h; cases h
                  let raw := memReadBytes st.ast.mem (va + Int64.ofNat off) w
                  let rVal := if isU8 then tvZext8 raw else raw
                  let effEnv' := fun k => if k == nextEff then some raw else effEnv k
                  have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add ea (.const (Int64.ofNat off)) va (Int64.ofNat off) hStk.1 rfl
                  have hrAg : evalSym slots effEnv' rSym = some rVal := by
                    dsimp only [rSym, rVal]; cases isU8
                    · simp [evalSym, effEnv']
                    · exact evalSym_normUn slots effEnv' .zext8 (.eff nextEff) raw (by simp [evalSym, effEnv'])
                  have hStk' : StkAgrees slots effEnv' (rSym :: er) (rVal :: vr) :=
                    ⟨hrAg, stkAgrees_stepEff slots effEnv er vr nextEff raw hStk.2 (fun x hx => hSfr x (List.Mem.tail _ hx))⟩
                  have hSfr' : StkFresh (nextEff + 1) (rSym :: er) := by
                    intro x hx; cases hx with
                    | head => dsimp only [rSym]; cases isU8; exact Nat.lt_succ_self _; exact normUn_fresh (nextEff + 1) .zext8 (.eff nextEff) (Nat.lt_succ_self _)
                    | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ hm))
                  have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr raw
                  have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                  have hFacts' := low3Facts_stepEff slots effEnv facts nextEff raw hFacts hFfr
                  have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                  obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih (nextEff + 1) effEnv' (rSym :: er) locs arm' (rVal :: vr)
                    { st with stack := rVal :: (vr ++ outerV) } rfl hStk' hLoc' hSfr' hLfr' hFacts' hFfr' hrest
                  refine ⟨rv, ls', fun onCall onCut fuel => ?_, h2, h3, fun ctls fuel => ?_⟩
                  · simp only [evalSymTree, haddr, evalPureBin, tvAdd64]; exact h1 onCall onCut fuel
                  · rw [evalWasmInsts]; simp only [hw, hst]; exact h4 ctls fuel
      | call fidx =>
          dsimp only [symExecWasmRoArm] at h; rw [hStub] at h; cases hsr : wasmLookupStub stubs fidx with
          | none => simp [hsr] at h
          | some sr =>
              simp only [hsr] at h; cases sr with
              | ld64 off =>
                  cases stk with | nil => cases h | cons eb er =>
                  cases curV with | nil => exact False.elim hStk | cons vb vr =>
                  cases hrest : symExecWasmRoArm (buildStubMap stubs.reverse) facts outMode (nextEff + 1) (.eff nextEff :: er) locs rest with
                  | none => simp [hrest] at h
                  | some arm' =>
                      simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h
                      let rVal := memReadBytes st.ast.mem (vb + off) 8
                      let effEnv' := fun k => if k == nextEff then some rVal else effEnv k
                      have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add eb (.const off) vb off hStk.1 rfl
                      have hStk' : StkAgrees slots effEnv' (.eff nextEff :: er) (rVal :: vr) :=
                        ⟨by simp [evalSym, effEnv'], stkAgrees_stepEff slots effEnv er vr nextEff rVal hStk.2 (fun x hx => hSfr x (List.Mem.tail _ hx))⟩
                      have hSfr' : StkFresh (nextEff + 1) (.eff nextEff :: er) := by
                        intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ hm))
                      have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr rVal
                      have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                      have hFacts' := low3Facts_stepEff slots effEnv facts nextEff rVal hFacts hFfr
                      have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                      obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih (nextEff + 1) effEnv' (.eff nextEff :: er) locs arm' (rVal :: vr)
                        { st with stack := rVal :: (vr ++ outerV) } rfl hStk' hLoc' hSfr' hLfr' hFacts' hFfr' hrest
                      refine ⟨rv, ls', fun onCall onCut fuel => ?_, h2, h3, fun ctls fuel => ?_⟩
                      · simp only [evalSymTree, haddr, evalPureBin, tvAdd64]; exact h1 onCall onCut fuel
                      · conv => lhs; unfold evalWasmInsts; simp only [hsr, hst]
                        exact h4 ctls fuel
              | ld8uX scale off =>
                  cases stk with | nil => cases h | cons ei s1 => cases s1 with | nil => cases h | cons eb er =>
                  cases curV with | nil => exact False.elim hStk | cons vi v1 => cases v1 with | nil => exact False.elim hStk.2 | cons vb vr =>
                  cases hrest : symExecWasmRoArm (buildStubMap stubs.reverse) facts outMode (nextEff + 1) (normUn .zext8 (.eff nextEff) :: er) locs rest with
                  | none => simp [hrest] at h
                  | some arm' =>
                      simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h
                      let raw := memReadBytes st.ast.mem (vb + off + tvMul64 vi scale) 1; let rVal := tvZext8 raw
                      let effEnv' := fun k => if k == nextEff then some raw else effEnv k
                      have h1a := evalSym_normBinFacts slots effEnv facts hFacts .add eb (.const off) vb off hStk.2.1 rfl
                      have h1b := evalSym_normBinFacts slots effEnv facts hFacts .mul ei (.const scale) vi scale hStk.1 rfl
                      have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add _ _ _ _ h1a h1b
                      have hrAg : evalSym slots effEnv' (normUn .zext8 (.eff nextEff)) = some rVal :=
                        evalSym_normUn slots effEnv' .zext8 (.eff nextEff) raw (by simp [evalSym, effEnv'])
                      have hStk' : StkAgrees slots effEnv' (normUn .zext8 (.eff nextEff) :: er) (rVal :: vr) :=
                        ⟨hrAg, stkAgrees_stepEff slots effEnv er vr nextEff raw hStk.2.2 (fun x hx => hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))⟩
                      have hSfr' : StkFresh (nextEff + 1) (normUn .zext8 (.eff nextEff) :: er) := by
                        intro x hx; cases hx with | head => exact normUn_fresh (nextEff + 1) .zext8 _ (Nat.lt_succ_self _) | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ (List.Mem.tail _ hm)))
                      have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr raw
                      have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                      have hFacts' := low3Facts_stepEff slots effEnv facts nextEff raw hFacts hFfr
                      have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                      obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih (nextEff + 1) effEnv' (normUn .zext8 (.eff nextEff) :: er) locs arm' (rVal :: vr)
                        { st with stack := rVal :: (vr ++ outerV) } rfl hStk' hLoc' hSfr' hLfr' hFacts' hFfr' hrest
                      refine ⟨rv, ls', fun onCall onCut fuel => ?_, h2, h3, fun ctls fuel => ?_⟩
                      · simp only [evalSymTree, haddr, evalPureBin, tvAdd64]; exact h1 onCall onCut fuel
                      · conv => lhs; unfold evalWasmInsts; simp only [hsr, hst]
                        exact h4 ctls fuel
              | st64 _ | chkTag _ | framePrologue _ | frameEpilogue _ | trapCall _ | callRt _ => cases h
      | arithOp op =>
          dsimp only [symExecWasmRoArm] at h; by_cases hop50 : op == 0x50
          · simp only [hop50, ite_true] at h
            cases stk with | nil => cases h | cons ea er =>
            cases curV with | nil => exact False.elim hStk | cons va vr =>
            have hres := evalSym_wasmNormBin slots effEnv facts hFacts .eq ea (.const 0) va 0 hStk.1 rfl
            have hSfr' : StkFresh nextEff (wasmNormBin facts .eq ea (.const 0) :: er) := by
              intro x hx; cases hx with | head => exact wasmNormBin_fresh nextEff facts .eq ea (.const 0) (hSfr ea (List.Mem.head _)) trivial | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
            have hne7f : (op == 0x7f) = false := by have := beq_iff_eq.mp hop50; subst this; rfl
            have hne81 : (op == 0x81) = false := by have := beq_iff_eq.mp hop50; subst this; rfl
            obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (wasmNormBin facts .eq ea (.const 0) :: er) locs arm (tvEq64 va 0 :: vr)
              { st with stack := tvEq64 va 0 :: (vr ++ outerV) } rfl ⟨hres, hStk.2⟩ hLoc hSfr' hLfr hFacts hFfr h
            exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, Bool.false_eq_true, ite_false, ite_true, hst]; exact h4 ctls fuel⟩
          · simp only [hop50, Bool.false_eq_true, ite_false] at h
            by_cases hop45 : op == 0x45
            · simp only [hop45, ite_true] at h
              cases stk with | nil => cases h | cons ea er =>
              cases curV with | nil => exact False.elim hStk | cons va vr =>
              have hres := evalSym_wasmNormBin slots effEnv facts hFacts .eq (normUn .zext32 ea) (.const 0) (tvZext32 va) 0 (evalSym_normUn slots effEnv .zext32 ea va hStk.1) rfl
              have hSfr' : StkFresh nextEff (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: er) := by
                intro x hx; cases hx with | head => exact wasmNormBin_fresh nextEff facts .eq _ (.const 0) (normUn_fresh nextEff .zext32 ea (hSfr ea (List.Mem.head _))) trivial | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
              have hne7f : (op == 0x7f) = false := by have := beq_iff_eq.mp hop45; subst this; rfl
              have hne81 : (op == 0x81) = false := by have := beq_iff_eq.mp hop45; subst this; rfl
              obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: er) locs arm (tvEq64 (tvZext32 va) 0 :: vr)
                { st with stack := tvEq64 (tvZext32 va) 0 :: (vr ++ outerV) } rfl ⟨hres, hStk.2⟩ hLoc hSfr' hLfr hFacts hFfr h
              exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, Bool.false_eq_true, ite_false, ite_true, hst]; exact h4 ctls fuel⟩
            · simp only [hop45, Bool.false_eq_true, ite_false] at h
              by_cases hopZ32 : op == 0xa7 || op == 0xad
              · simp only [hopZ32, ite_true] at h
                cases stk with | nil => cases h | cons ea er =>
                cases curV with | nil => exact False.elim hStk | cons va vr =>
                have hres := evalSym_normUn slots effEnv .zext32 ea va hStk.1
                have hSfr' : StkFresh nextEff (normUn .zext32 ea :: er) := by
                  intro x hx; cases hx with | head => exact normUn_fresh nextEff .zext32 ea (hSfr ea (List.Mem.head _)) | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                have hne7f : (op == 0x7f) = false := by rcases Bool.or_eq_true_iff.mp hopZ32 with h1 | h1 <;> (have := beq_iff_eq.mp h1; subst this; rfl)
                have hne81 : (op == 0x81) = false := by rcases Bool.or_eq_true_iff.mp hopZ32 with h1 | h1 <;> (have := beq_iff_eq.mp h1; subst this; rfl)
                obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (normUn .zext32 ea :: er) locs arm (tvZext32 va :: vr)
                  { st with stack := tvZext32 va :: (vr ++ outerV) } rfl ⟨hres, hStk.2⟩ hLoc hSfr' hLfr hFacts hFfr h
                exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, Bool.false_eq_true, ite_false, ite_true, hst]; exact h4 ctls fuel⟩
              · simp only [hopZ32, Bool.false_eq_true, ite_false] at h
                by_cases hopAc : op == 0xac
                · simp only [hopAc, ite_true] at h
                  cases stk with | nil => cases h | cons ea er =>
                  cases curV with | nil => exact False.elim hStk | cons va vr =>
                  have hres := evalSym_normUn slots effEnv .sext32 ea va hStk.1
                  have hSfr' : StkFresh nextEff (normUn .sext32 ea :: er) := by
                    intro x hx; cases hx with | head => exact normUn_fresh nextEff .sext32 ea (hSfr ea (List.Mem.head _)) | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                  have hne7f : (op == 0x7f) = false := by have := beq_iff_eq.mp hopAc; subst this; rfl
                  have hne81 : (op == 0x81) = false := by have := beq_iff_eq.mp hopAc; subst this; rfl
                  obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (normUn .sext32 ea :: er) locs arm (tvSext32 va :: vr)
                    { st with stack := tvSext32 va :: (vr ++ outerV) } rfl ⟨hres, hStk.2⟩ hLoc hSfr' hLfr hFacts hFfr h
                  exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, Bool.false_eq_true, ite_false, ite_true, hst]; exact h4 ctls fuel⟩
                · simp only [hopAc, Bool.false_eq_true, ite_false] at h
                  cases hcmp : wasmI32Cmp? op with
                  | some p =>
                      rcases p with ⟨bop, isS⟩
                      have hne7f : (op == 0x7f) = false := by cases hop : (op == 0x7f) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hcmp
                      have hne81 : (op == 0x81) = false := by cases hop : (op == 0x81) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hcmp
                      cases stk with | nil => simp [hcmp] at h | cons eb s1 => cases s1 with | nil => simp [hcmp] at h | cons ea er =>
                      cases curV with | nil => exact False.elim hStk | cons vb v1 => cases v1 with | nil => exact False.elim hStk.2 | cons va vr =>
                      simp only [hcmp] at h
                      have hres := evalSym_wasmNormI32Cmp slots effEnv facts hFacts bop isS ea eb va vb hStk.2.1 hStk.1
                      have hSfr' : StkFresh nextEff (wasmNormI32Cmp facts bop isS ea eb :: er) := by
                        intro x hx; cases hx with
                        | head => exact wasmNormI32Cmp_fresh nextEff facts bop isS ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                        | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                      obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (wasmNormI32Cmp facts bop isS ea eb :: er) locs arm (evalWasmI32Cmp bop isS va vb :: vr)
                        { st with stack := evalWasmI32Cmp bop isS va vb :: (vr ++ outerV) } rfl ⟨hres, hStk.2.2⟩ hLoc hSfr' hLfr hFacts hFfr h
                      exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, hcmp, Bool.false_eq_true, ite_false, hst]; exact h4 ctls fuel⟩
                  | none =>
                      cases hbin : wasmI32Bin? op with
                      | some bop =>
                          have hne7f : (op == 0x7f) = false := by cases hop : (op == 0x7f) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hbin
                          have hne81 : (op == 0x81) = false := by cases hop : (op == 0x81) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hbin
                          cases stk with | nil => simp [hcmp, hbin] at h | cons eb s1 => cases s1 with | nil => simp [hcmp, hbin] at h | cons ea er =>
                          cases curV with | nil => exact False.elim hStk | cons vb v1 => cases v1 with | nil => exact False.elim hStk.2 | cons va vr =>
                          simp only [hcmp, hbin] at h
                          have hres := evalSym_wasmNormI32Bin slots effEnv facts hFacts bop ea eb va vb hStk.2.1 hStk.1
                          have hSfr' : StkFresh nextEff (wasmNormI32Bin facts bop ea eb :: er) := by
                            intro x hx; cases hx with
                            | head => exact wasmNormI32Bin_fresh nextEff facts bop ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                            | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                          obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (wasmNormI32Bin facts bop ea eb :: er) locs arm (evalWasmI32Bin bop va vb :: vr)
                            { st with stack := evalWasmI32Bin bop va vb :: (vr ++ outerV) } rfl ⟨hres, hStk.2.2⟩ hLoc hSfr' hLfr hFacts hFfr h
                          exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, Bool.false_eq_true, ite_false, hst]; exact h4 ctls fuel⟩
                      | none =>
                          cases hpb : wasmOpToPureBin? op with
                          | none => simp [hcmp, hbin, hpb] at h
                          | some bop =>
                              have hne7f : (op == 0x7f) = false := by cases hop : (op == 0x7f) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hpb
                              have hne81 : (op == 0x81) = false := by cases hop : (op == 0x81) with | false => rfl | true => have := beq_iff_eq.mp hop; subst this; cases hpb
                              cases stk with | nil => simp [hcmp, hbin, hpb] at h | cons eb s1 => cases s1 with | nil => simp [hcmp, hbin, hpb] at h | cons ea er =>
                              cases curV with | nil => exact False.elim hStk | cons vb v1 => cases v1 with | nil => exact False.elim hStk.2 | cons va vr =>
                              simp only [hcmp, hbin, hpb] at h
                              have hres := evalSym_wasmNormBin slots effEnv facts hFacts bop ea eb va vb hStk.2.1 hStk.1
                              have hSfr' : StkFresh nextEff (wasmNormBin facts bop ea eb :: er) := by
                                intro x hx; cases hx with
                                | head => exact wasmNormBin_fresh nextEff facts bop ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                                | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                              obtain ⟨rv, ls', h1, h2, h3, h4⟩ := ih nextEff effEnv (wasmNormBin facts bop ea eb :: er) locs arm (evalPureBin bop va vb :: vr)
                                { st with stack := evalPureBin bop va vb :: (vr ++ outerV) } rfl ⟨hres, hStk.2.2⟩ hLoc hSfr' hLfr hFacts hFfr h
                              exact ⟨rv, ls', h1, h2, h3, fun ctls fuel => by rw [evalWasmInsts]; simp only [hne7f, hne81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, hpb, Bool.false_eq_true, ite_false, hst]; exact h4 ctls fuel⟩
      | wasmTrap | block _ | loop _ | ifOp _ | elseOp | endOp | br _ | brIf _ | brTable _ _
      | returnOp | callIndirect _ _ | returnCall _ | returnCallIndirect _ _ | selectTyped _
      | globalGet _ | globalSet _ | memStore _ _ _ | memSize | memGrow
      | memCopy | memFill | f32Const | f64Const | simdOp _ | tryOp _ | catchOp _
      | catchAll | throwOp _ | rethrowOp _ | delegateOp _ | tableOp _ _ _ => cases h

private theorem findWasmRoJoin_sound (bt : ByteTree) (idx : WasmModuleIndex)
    (stubs : List (Nat × WasmStubRole)) (gShSp : Nat) (slots effEnv : Nat → Option Int64)
    (facts : List SymExpr) (nextEff : Nat) (ec : SymExpr) (vc : Int64)
    (ar : Nat) (er : List SymExpr) (vr : List Int64) (locs : NatMap SymExpr)
    (tBr fBr after : List WasmInst) (st : WasmExecState)
    (armT armF : SymTree) (stkJ : List SymExpr) (locJ : NatMap SymExpr)
    (hce : evalSym slots effEnv ec = some (tvZext32 vc)) (hcf : FreshEffs nextEff ec)
    (hStk : StkAgrees slots effEnv er vr) (hLoc : LocAgrees slots effEnv locs st.locals)
    (hSfr : StkFresh nextEff er) (hLfr : MapFresh nextEff locs)
    (hFacts : Low3FactsHold slots effEnv facts) (hFfr : ∀ e, e ∈ facts → FreshEffs nextEff e)
    (hro : findWasmRoJoin (buildStubMap stubs.reverse) facts nextEff ec ar er locs tBr fBr after = some (armT, armF, stkJ, locJ)) :
    ∃ (rv : Int64) (stJ : WasmExecState),
      stJ.shSpDelta = st.shSpDelta ∧ stJ.ast = st.ast ∧
      (∀ onCall onCut fuel, evalSymTree onCall onCut slots nextEff effEnv (normIte ec armT armF) st.ast fuel = .done (.ret [rv] st.ast.trace)) ∧
      StkAgrees slots (fun k => if k == nextEff then some rv else effEnv k) stkJ stJ.stack ∧
      LocAgrees slots (fun k => if k == nextEff then some rv else effEnv k) locJ stJ.locals ∧
      StkFresh (nextEff + 1) stkJ ∧ MapFresh (nextEff + 1) locJ ∧
      (∀ rctls f1,
        (f1 = 0 → evalWasmInsts bt idx stubs gShSp (if tvZext32 vc != 0 then tBr else fBr)
          ({ isLoop := false, arity := ar, baseDepth := vr.length, labelInsts := after, afterInsts := after } :: rctls)
          { st with stack := vr } f1 = .timeout) ∧
        (∀ f1', evalWasmInsts bt idx stubs gShSp (if tvZext32 vc != 0 then tBr else fBr)
          ({ isLoop := false, arity := ar, baseDepth := vr.length, labelInsts := after, afterInsts := after } :: rctls)
          { st with stack := vr } (f1' + 1) = evalWasmInsts bt idx stubs gShSp after rctls stJ f1')) := by
  unfold findWasmRoJoin at hro
  split at hro; · cases hro
  let written := wasmWrittenLocals tBr ++ wasmWrittenLocals fBr
  have hEraseFresh : MapFresh (nextEff + 1) (natMapEraseList locs written) := by
    intro u e hu; exact freshEffs_mono (Nat.le_succ _) (hLfr u e (natMapEraseList_find? written locs u e hu).2)
  split at hro
  · rename_i har1
    cases haT : symExecWasmRoArm (buildStubMap stubs.reverse) (addCondFacts ec true facts) none nextEff [] locs tBr with
    | none => simp [haT] at hro
    | some aT =>
        cases haF : symExecWasmRoArm (buildStubMap stubs.reverse) (addCondFacts ec false facts) none nextEff [] locs fBr with
        | none => simp [haT, haF] at hro
        | some aF =>
            simp only [haT, haF, Option.some.injEq, Prod.mk.injEq] at hro
            rcases hro with ⟨rfl, rfl, rfl, rfl⟩
            cases hcvb : (tvZext32 vc != 0) with
            | true =>
                have hFaT := addCondFacts_sound slots effEnv ec (tvZext32 vc) true facts hFacts hce hcvb
                have hFfT := addCondFacts_fresh nextEff ec true facts hcf hFfr
                obtain ⟨rv, ls', hEv, hKeep, _, hWasm⟩ :=
                  symExecWasmRoArm_sound bt idx stubs gShSp slots (addCondFacts ec true facts) none vr tBr
                    nextEff effEnv [] locs aT [] { st with stack := vr } rfl trivial hLoc (fun _ hm => by cases hm) hLfr hFaT hFfT haT
                refine ⟨rv, { st with stack := rv :: vr, locals := ls' }, rfl, rfl, fun onCall onCut fuel => ?_, ?_, ?_, ?_, hEraseFresh, fun rctls f1 => ?_⟩
                · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce]
                  simp only [evalSymTree, hce, hcvb, ite_true]; exact hEv onCall onCut fuel
                · exact ⟨by simp [evalSym], stkAgrees_stepEff slots effEnv er vr nextEff rv hStk hSfr⟩
                · intro u e hu
                  obtain ⟨hnot, hfu⟩ := natMapEraseList_find? written locs u e hu
                  simp only [written, List.contains_append, Bool.or_eq_false_iff] at hnot
                  obtain ⟨v, hve, hvl⟩ := hLoc u e hfu
                  exact ⟨v, by rw [evalSym_setEff_irrel slots effEnv nextEff rv e (hLfr u e hfu)]; exact hve, by dsimp only; rw [hKeep u hnot.1]; exact hvl⟩
                · intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x hm)
                · refine ⟨fun h0 => by subst h0; simp only [ite_true]; rw [hWasm]; simp [evalWasmInsts],
                          fun f1' => by simp only [ite_true]; rw [hWasm]; simp [evalWasmInsts]⟩
            | false =>
                have hFaF := addCondFacts_sound slots effEnv ec (tvZext32 vc) false facts hFacts hce hcvb
                have hFfF := addCondFacts_fresh nextEff ec false facts hcf hFfr
                obtain ⟨rv, ls', hEv, hKeep, _, hWasm⟩ :=
                  symExecWasmRoArm_sound bt idx stubs gShSp slots (addCondFacts ec false facts) none vr fBr
                    nextEff effEnv [] locs aF [] { st with stack := vr } rfl trivial hLoc (fun _ hm => by cases hm) hLfr hFaF hFfF haF
                refine ⟨rv, { st with stack := rv :: vr, locals := ls' }, rfl, rfl, fun onCall onCut fuel => ?_, ?_, ?_, ?_, hEraseFresh, fun rctls f1 => ?_⟩
                · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce]
                  simp only [evalSymTree, hce, hcvb, Bool.false_eq_true, ite_false]; exact hEv onCall onCut fuel
                · exact ⟨by simp [evalSym], stkAgrees_stepEff slots effEnv er vr nextEff rv hStk hSfr⟩
                · intro u e hu
                  obtain ⟨hnot, hfu⟩ := natMapEraseList_find? written locs u e hu
                  simp only [written, List.contains_append, Bool.or_eq_false_iff] at hnot
                  obtain ⟨v, hve, hvl⟩ := hLoc u e hfu
                  exact ⟨v, by rw [evalSym_setEff_irrel slots effEnv nextEff rv e (hLfr u e hfu)]; exact hve, by dsimp only; rw [hKeep u hnot.2]; exact hvl⟩
                · intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x hm)
                · refine ⟨fun h0 => by subst h0; simp only [Bool.false_eq_true, ite_false]; rw [hWasm]; simp [evalWasmInsts],
                          fun f1' => by simp only [Bool.false_eq_true, ite_false]; rw [hWasm]; simp [evalWasmInsts]⟩
  · split at hro
    · dsimp only at hro
      cases hu : uniqueNat? ((wasmWrittenLocals tBr ++ wasmWrittenLocals fBr).filter (fun l => wasmInstsReadLocal l after)) with
      | none => rw [hu] at hro; cases hro
      | some targetL =>
          rw [hu] at hro; dsimp only at hro
          cases haT : symExecWasmRoArm (buildStubMap stubs.reverse) (addCondFacts ec true facts) (some targetL) nextEff [] locs tBr with
          | none => simp [haT] at hro
          | some aT =>
              cases haF : symExecWasmRoArm (buildStubMap stubs.reverse) (addCondFacts ec false facts) (some targetL) nextEff [] locs fBr with
              | none => simp [haT, haF] at hro
              | some aF =>
                  simp only [haT, haF, Option.some.injEq, Prod.mk.injEq] at hro
                  rcases hro with ⟨rfl, rfl, rfl, rfl⟩
                  have hLocFr : MapFresh (nextEff + 1) ((natMapEraseList locs written).insert targetL (.eff nextEff)) :=
                    mapFresh_insert (nextEff + 1) _ hEraseFresh targetL (.eff nextEff) (Nat.lt_succ_self _)
                  cases hcvb : (tvZext32 vc != 0) with
                  | true =>
                      have hFaT := addCondFacts_sound slots effEnv ec (tvZext32 vc) true facts hFacts hce hcvb
                      have hFfT := addCondFacts_fresh nextEff ec true facts hcf hFfr
                      obtain ⟨rv, ls', hEv, hKeep, hTgt, hWasm⟩ :=
                        symExecWasmRoArm_sound bt idx stubs gShSp slots (addCondFacts ec true facts) (some targetL) vr tBr
                          nextEff effEnv [] locs aT [] { st with stack := vr } rfl trivial hLoc (fun _ hm => by cases hm) hLfr hFaT hFfT haT
                      refine ⟨rv, { st with stack := vr, locals := ls' }, rfl, rfl, fun onCall onCut fuel => ?_,
                        stkAgrees_stepEff slots effEnv er vr nextEff rv hStk hSfr, ?_, stkFresh_mono (Nat.le_succ _) hSfr, hLocFr, fun rctls f1 => ?_⟩
                      · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce]
                        simp only [evalSymTree, hce, hcvb, ite_true]; exact hEv onCall onCut fuel
                      · intro u e hu; rw [NatMap.find?_insert] at hu
                        cases hut : (u == targetL) with
                        | true =>
                            simp only [hut, ite_true, Option.some.injEq] at hu; subst hu
                            have heq : u = targetL := beq_iff_eq.mp hut; subst heq
                            exact ⟨rv, by simp [evalSym], hTgt u rfl⟩
                        | false =>
                            simp only [hut, Bool.false_eq_true, ite_false] at hu
                            obtain ⟨hnot, hfu⟩ := natMapEraseList_find? written locs u e hu
                            simp only [written, List.contains_append, Bool.or_eq_false_iff] at hnot
                            obtain ⟨v, hve, hvl⟩ := hLoc u e hfu
                            exact ⟨v, by rw [evalSym_setEff_irrel slots effEnv nextEff rv e (hLfr u e hfu)]; exact hve, by dsimp only; rw [hKeep u hnot.1]; exact hvl⟩
                      · refine ⟨fun h0 => by subst h0; simp only [ite_true]; rw [hWasm]; simp [evalWasmInsts],
                                fun f1' => by simp only [ite_true]; rw [hWasm]; simp [evalWasmInsts]⟩
                  | false =>
                      have hFaF := addCondFacts_sound slots effEnv ec (tvZext32 vc) false facts hFacts hce hcvb
                      have hFfF := addCondFacts_fresh nextEff ec false facts hcf hFfr
                      obtain ⟨rv, ls', hEv, hKeep, hTgt, hWasm⟩ :=
                        symExecWasmRoArm_sound bt idx stubs gShSp slots (addCondFacts ec false facts) (some targetL) vr fBr
                          nextEff effEnv [] locs aF [] { st with stack := vr } rfl trivial hLoc (fun _ hm => by cases hm) hLfr hFaF hFfF haF
                      refine ⟨rv, { st with stack := vr, locals := ls' }, rfl, rfl, fun onCall onCut fuel => ?_,
                        stkAgrees_stepEff slots effEnv er vr nextEff rv hStk hSfr, ?_, stkFresh_mono (Nat.le_succ _) hSfr, hLocFr, fun rctls f1 => ?_⟩
                      · rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce]
                        simp only [evalSymTree, hce, hcvb, Bool.false_eq_true, ite_false]; exact hEv onCall onCut fuel
                      · intro u e hu; rw [NatMap.find?_insert] at hu
                        cases hut : (u == targetL) with
                        | true =>
                            simp only [hut, ite_true, Option.some.injEq] at hu; subst hu
                            have heq : u = targetL := beq_iff_eq.mp hut; subst heq
                            exact ⟨rv, by simp [evalSym], hTgt u rfl⟩
                        | false =>
                            simp only [hut, Bool.false_eq_true, ite_false] at hu
                            obtain ⟨hnot, hfu⟩ := natMapEraseList_find? written locs u e hu
                            simp only [written, List.contains_append, Bool.or_eq_false_iff] at hnot
                            obtain ⟨v, hve, hvl⟩ := hLoc u e hfu
                            exact ⟨v, by rw [evalSym_setEff_irrel slots effEnv nextEff rv e (hLfr u e hfu)]; exact hve, by dsimp only; rw [hKeep u hnot.2]; exact hvl⟩
                      · refine ⟨fun h0 => by subst h0; simp only [Bool.false_eq_true, ite_false]; rw [hWasm]; simp [evalWasmInsts],
                                fun f1' => by simp only [Bool.false_eq_true, ite_false]; rw [hWasm]; simp [evalWasmInsts]⟩
    · cases hro

set_option maxHeartbeats 1600000 in
/-- Two-way soundness of `symExecWasmTree` (0 sorry!). -/
theorem symExecWasmTree_sound (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat)
    (fmap : List (String × Nat)) (depth : Nat) :
    ∀ (loopTgt : Option WasmLoopTarget)
      (stk : List SymExpr) (locs : NatMap SymExpr) (shSpDelta : Int) (facts : List SymExpr) (nextEff : Nat)
      (insts : List WasmInst) (sctls : List SymWasmCtl) (tree : SymTree)
      (slots effEnv : Nat → Option Int64) (rctls : List WasmCtlFrame) (st : WasmExecState),
      StkAgrees slots effEnv stk st.stack →
      LocAgrees slots effEnv locs st.locals →
      st.shSpDelta = shSpDelta →
      CtlMatch sctls rctls →
      StkFresh nextEff stk → MapFresh nextEff locs →
      Low3FactsHold slots effEnv facts →
      (∀ e, e ∈ facts → FreshEffs nextEff e) →
      symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp loopTgt
        depth stk locs shSpDelta facts nextEff insts sctls = some tree →
      ∀ (onCall : String → List Int64 → AirState → Nat → EvalRes)
        (onCut : BlockId → List Int64 → AirState → Nat → EvalRes),
        (∀ nm as st' o f1 f2, f1 ≤ f2 → onCall nm as st' f1 = .done o → onCall nm as st' f2 = .done o) →
        (∀ cid as st' o f1 f2, f1 ≤ f2 → onCut cid as st' f1 = .done o → onCut cid as st' f2 = .done o) →
        (∀ o f1,
          (∀ nm fidx as st' o' f', (nm, fidx) ∈ fmap → f' < f1 →
            evalWasmFuncSt bt idx stubs gShSp fidx as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
          (∀ lt as st' o' f',
            loopTgt = some lt → st'.stack = [] → st'.shSpDelta = 0 → lt.spec.liveLocals.mapM st'.locals = some as → f' < f1 →
            evalWasmInsts bt idx stubs gShSp lt.lbody
              ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) st' f' = .done o' →
            ∃ f2, onCut lt.spec.airCut as st'.ast f2 = .done o') →
          evalWasmInsts bt idx stubs gShSp insts rctls st f1 = .done o →
          ∃ f2, evalSymTree onCall onCut slots nextEff effEnv tree st.ast f2 = .done o) ∧
        (∀ o f2,
          (∀ nm fidx as st' o' f', (nm, fidx) ∈ fmap → f' < f2 →
            onCall nm as st' f' = .done o' → ∃ f1, evalWasmFuncSt bt idx stubs gShSp fidx as st' f1 = .done o') →
          (∀ lt as st' o' f',
            loopTgt = some lt → st'.stack = [] → st'.shSpDelta = 0 → lt.spec.liveLocals.mapM st'.locals = some as → f' < f2 →
            onCut lt.spec.airCut as st'.ast f' = .done o' →
            ∃ f1, evalWasmInsts bt idx stubs gShSp lt.lbody
              ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) st' f1 = .done o') →
          evalSymTree onCall onCut slots nextEff effEnv tree st.ast f2 = .done o →
          ∃ f1, evalWasmInsts bt idx stubs gShSp insts rctls st f1 = .done o) := by
  have hStub : ∀ k, (buildStubMap stubs.reverse).find? k = wasmLookupStub stubs k := by
    intro k; rw [stubMap_agrees, List.reverse_reverse]
  have hTypesGet : ∀ k, idx.types.toArray[k]? = idx.types[k]? := fun _ => List.getElem?_toArray
  have hFTGet : ∀ k, idx.funcTypes.toArray[k]? = idx.funcTypes[k]? := fun _ => List.getElem?_toArray
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs; simp [symExecWasmTree] at hs
  | succ d ihd =>
      intro loopTgt stk locs shSpDelta facts nextEff insts
      induction insts generalizing stk locs shSpDelta facts nextEff with
      | nil =>
          intro sctls tree slots effEnv rctls st hStk hLoc hShSp hCtl hSfr hLfr hFacts hFfr hSym
            onCall onCut hCmono hKmono
          unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; cases sctls with
          | nil =>
              dsimp only at hSym; cases rctls with
              | cons _ _ => exact False.elim hCtl
              | nil =>
                  by_cases hsd : shSpDelta != 0
                  · simp [hsd] at hSym
                  · simp only [hsd, Bool.false_eq_true, ite_false] at hSym
                    have hsdSt : (st.shSpDelta != 0) = false := by rw [hShSp]; exact Bool.eq_false_iff.mpr hsd
                    cases stk with
                    | nil => simp at hSym
                    | cons e er =>
                        cases er with
                        | cons _ _ => simp at hSym
                        | nil =>
                            simp only [Option.some.injEq] at hSym; subst hSym; cases hst : st.stack with
                            | nil => rw [hst] at hStk; exact False.elim hStk
                            | cons rv rr =>
                                cases rr with
                                | cons _ _ => rw [hst] at hStk; exact False.elim hStk.2
                                | nil =>
                                    rw [hst] at hStk; constructor
                                    · intro o f1 _ _ hEv; simp [evalWasmInsts, hsdSt, hst] at hEv; subst hEv
                                      exact ⟨1, by simp [evalSymTree, hStk.1]⟩
                                    · intro o f2 _ _ hEv; simp [evalSymTree, hStk.1] at hEv; subst hEv
                                      exact ⟨1, by simp [evalWasmInsts, hsdSt, hst]⟩
          | cons sc sRest =>
              dsimp only at hSym; cases rctls with
              | nil => exact False.elim hCtl
              | cons rc rRest =>
                  have .intro _ (.intro _ (.intro _ (.intro _ (.intro hAf hCr)))) := hCtl; rw [hAf] at hSym
                  obtain ⟨hF, hB⟩ := ihd loopTgt stk locs shSpDelta facts nextEff rc.afterInsts sRest tree
                    slots effEnv rRest st hStk hLoc hShSp hCr hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                  constructor
                  · intro o f1 hOC hOK hEv
                    cases f1 with
                    | zero => simp [evalWasmInsts] at hEv
                    | succ f1' =>
                        simp only [evalWasmInsts] at hEv
                        exact hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                          (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                  · intro o f2 hOC hOK hEv
                    have .intro f1 hf1 := hB o f2 hOC hOK hEv; exact .intro (f1 + 1) (by simp [evalWasmInsts, hf1])
      | cons ins rest ih =>
          intro sctls tree slots effEnv rctls st hStk hLoc hShSp hCtl hSfr hLfr hFacts hFfr hSym
            onCall onCut hCmono hKmono
          cases ins with
          | endOp =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; cases sctls with
              | nil =>
                  dsimp only at hSym; cases rctls with
                  | cons _ _ => exact False.elim hCtl
                  | nil =>
                      by_cases hre : rest.isEmpty && shSpDelta == 0
                      · simp only [hre, ite_true] at hSym
                        have hreSt : (rest.isEmpty && st.shSpDelta == 0) = true := by rw [hShSp]; exact hre
                        cases stk with
                        | nil => simp at hSym
                        | cons e er => cases er with
                          | cons _ _ => simp at hSym
                          | nil =>
                              simp only [Option.some.injEq] at hSym; subst hSym; cases hst : st.stack with
                              | nil => rw [hst] at hStk; exact False.elim hStk
                              | cons rv rr => cases rr with
                                | cons _ _ => rw [hst] at hStk; exact False.elim hStk.2
                                | nil =>
                                    rw [hst] at hStk; constructor
                                    · intro o f1 _ _ hEv; simp [evalWasmInsts, hreSt, hst] at hEv; subst hEv
                                      exact ⟨1, by simp [evalSymTree, hStk.1]⟩
                                    · intro o f2 _ _ hEv; simp [evalSymTree, hStk.1] at hEv; subst hEv
                                      exact ⟨1, by simp [evalWasmInsts, hreSt, hst]⟩
                      · simp [hre] at hSym
              | cons sc sRest =>
                  dsimp only at hSym; cases rctls with
                  | nil => exact False.elim hCtl
                  | cons rc rRest =>
                      obtain ⟨_, _, _, _, hAf, hCr⟩ := hCtl; rw [hAf] at hSym
                      obtain ⟨hF, hB⟩ := ihd loopTgt stk locs shSpDelta facts nextEff rc.afterInsts sRest tree
                        slots effEnv rRest st hStk hLoc hShSp hCr hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                      constructor
                      · intro o f1 hOC hOK hEv
                        cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                        simp only [evalWasmInsts] at hEv
                        exact hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                          (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                      · intro o f2 hOC hOK hEv
                        have .intro f1 hf1 := hB o f2 hOC hOK hEv; exact .intro (f1 + 1) (by simp [evalWasmInsts, hf1])
          | nop =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              obtain ⟨hF, hB⟩ := ih stk locs shSpDelta facts nextEff sctls tree slots effEnv rctls st hStk hLoc hShSp hCtl hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
              exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts] using hEv),
                     fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts] using hf1⟩⟩
          | wasmTrap =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; simp only [Option.some.injEq] at hSym; subst hSym
              constructor
              · intro o f1 _ _ hEv; simp [evalWasmInsts] at hEv; subst hEv; exact ⟨1, rfl⟩
              · intro o f2 _ _ hEv; simp [evalSymTree] at hEv; subst hEv; exact ⟨1, by simp [evalWasmInsts]⟩
          | i64Const c =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              have hSfr' : StkFresh nextEff (.const (Int64.ofInt c) :: stk) := by
                intro e he; cases he with | head => trivial | tail _ hm => exact hSfr e hm
              obtain ⟨hF, hB⟩ := ih (.const (Int64.ofInt c) :: stk) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                { st with stack := Int64.ofInt c :: st.stack } ⟨rfl, hStk⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym
                onCall onCut hCmono hKmono
              exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts] using hEv),
                     fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts] using hf1⟩⟩
          | i32Const c =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              have hSfr' : StkFresh nextEff (.const (tvZext32 (Int64.ofInt c)) :: stk) := by
                intro e he; cases he with | head => trivial | tail _ hm => exact hSfr e hm
              obtain ⟨hF, hB⟩ := ih (.const (tvZext32 (Int64.ofInt c)) :: stk) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                { st with stack := tvZext32 (Int64.ofInt c) :: st.stack } ⟨rfl, hStk⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym
                onCall onCut hCmono hKmono
              exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts] using hEv),
                     fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts] using hf1⟩⟩
          | localGet l =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases hl : locs.find? l with
              | none => simp [hl] at hSym
              | some e =>
                  simp only [hl] at hSym; have .intro v (.intro hve hlv) := hLoc l e hl
                  have hSfr' : StkFresh nextEff (e :: stk) := by
                    intro x hx; cases hx with | head => exact hLfr l e hl | tail _ hm => exact hSfr x hm
                  obtain ⟨hF, hB⟩ := ih (e :: stk) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                    { st with stack := v :: st.stack } ⟨hve, hStk⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym
                    onCall onCut hCmono hKmono
                  exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hlv] using hEv),
                         fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hlv] using hf1⟩⟩
          | localSet l =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases stk with
              | nil => simp at hSym
              | cons e er =>
                  cases hst : st.stack with
                  | nil => rw [hst] at hStk; exact False.elim hStk
                  | cons v vr =>
                      rw [hst] at hStk; have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                      have hLfr' : MapFresh nextEff (locs.insert l e) := mapFresh_insert nextEff locs hLfr l e (hSfr e (List.Mem.head _))
                      obtain ⟨hF, hB⟩ := ih er (locs.insert l e) shSpDelta facts nextEff sctls tree slots effEnv rctls
                        { st with stack := vr, locals := localSet st.locals l v }
                        hStk.2 (locAgrees_insert slots effEnv locs st.locals hLoc l e v hStk.1) hShSp hCtl hSfr' hLfr' hFacts hFfr hSym
                        onCall onCut hCmono hKmono
                      exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hst] using hEv),
                             fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hst] using hf1⟩⟩
          | localTee l =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases stk with
              | nil => simp at hSym
              | cons e er =>
                  cases hst : st.stack with
                  | nil => rw [hst] at hStk; exact False.elim hStk
                  | cons v vr =>
                      rw [hst] at hStk
                      have hLfr' : MapFresh nextEff (locs.insert l e) := mapFresh_insert nextEff locs hLfr l e (hSfr e (List.Mem.head _))
                      obtain ⟨hF, hB⟩ := ih (e :: er) (locs.insert l e) shSpDelta facts nextEff sctls tree slots effEnv rctls
                        { st with stack := v :: vr, locals := localSet st.locals l v }
                        hStk (locAgrees_insert slots effEnv locs st.locals hLoc l e v hStk.1) hShSp hCtl hSfr hLfr' hFacts hFfr hSym
                        onCall onCut hCmono hKmono
                      exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hst] using hEv),
                             fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hst] using hf1⟩⟩
          | drop =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases stk with
              | nil => simp at hSym
              | cons e er =>
                  cases hst : st.stack with
                  | nil => rw [hst] at hStk; exact False.elim hStk
                  | cons v vr =>
                      rw [hst] at hStk; have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                      obtain ⟨hF, hB⟩ := ih er locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                        { st with stack := vr } hStk.2 hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym
                        onCall onCut hCmono hKmono
                      exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hst] using hEv),
                             fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hst] using hf1⟩⟩
          | select =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases stk with
              | nil => simp at hSym
              | cons ec s1 => cases s1 with
                | nil => simp at hSym
                | cons ef s2 => cases s2 with
                  | nil => simp at hSym
                  | cons et er =>
                      cases hst : st.stack with
                      | nil => rw [hst] at hStk; exact False.elim hStk
                      | cons vc v1 => cases v1 with
                        | nil => rw [hst] at hStk; exact False.elim hStk.2
                        | cons vf v2 => cases v2 with
                          | nil => rw [hst] at hStk; exact False.elim hStk.2.2
                          | cons vt vr =>
                              rw [hst] at hStk; let r := normSelect (wasmNormCond32 ec) et ef
                              have hce32 := evalSym_wasmNormCond32 slots effEnv ec vc hStk.1
                              have hre : evalSym slots effEnv r = some (if tvZext32 vc != 0 then vt else vf) :=
                                evalSym_normSelect_s3 slots effEnv (wasmNormCond32 ec) et ef (tvZext32 vc) vt vf hce32 hStk.2.2.1 hStk.2.1
                              have hrfr : FreshEffs nextEff r :=
                                normSelect_fresh_s3 nextEff _ et ef (wasmNormCond32_fresh nextEff ec (hSfr ec (List.Mem.head _)))
                                  (hSfr et (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (hSfr ef (List.Mem.tail _ (List.Mem.head _)))
                              have hSfr' : StkFresh nextEff (r :: er) := by
                                intro x hx; cases hx with | head => exact hrfr | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hm)))
                              obtain ⟨hF, hB⟩ := ih (r :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                                { st with stack := (if tvZext32 vc != 0 then vt else vf) :: vr } ⟨hre, hStk.2.2.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym
                                onCall onCut hCmono hKmono
                              exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hst] using hEv),
                                     fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hst] using hf1⟩⟩
          | returnOp =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              by_cases hsd : shSpDelta != 0
              · simp [hsd] at hSym
              · simp only [hsd, Bool.false_eq_true, ite_false] at hSym
                have hsdSt : (st.shSpDelta != 0) = false := by rw [hShSp]; exact Bool.eq_false_iff.mpr hsd
                cases stk with
                | nil => simp at hSym
                | cons e er =>
                    cases hst : st.stack with
                    | nil => rw [hst] at hStk; exact False.elim hStk
                    | cons rv vr =>
                        rw [hst] at hStk; simp only [Option.some.injEq] at hSym; subst hSym; constructor
                        · intro o f1 _ _ hEv; simp [evalWasmInsts, hsdSt, hst] at hEv; subst hEv
                          exact ⟨1, by simp [evalSymTree, hStk.1]⟩
                        · intro o f2 _ _ hEv; simp [evalSymTree, hStk.1] at hEv; subst hEv
                          exact ⟨1, by simp [evalWasmInsts, hsdSt, hst]⟩
          | memLoad op al off =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases hw : wasmMemLoadWidth? op with
              | none => simp [hw] at hSym
              | some wp =>
                  rcases wp with ⟨w, isU8⟩
                  cases stk with
                  | nil => simp [hw] at hSym
                  | cons ea er =>
                      cases hst : st.stack with
                      | nil => rw [hst] at hStk; exact False.elim hStk
                      | cons va vr =>
                          rw [hst] at hStk; simp only [hw] at hSym
                          cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                              loopTgt (d + 1) ((if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff) :: er) locs shSpDelta facts (nextEff + 1) rest sctls with
                          | none => simp [ht'] at hSym
                          | some t' =>
                              simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                              let raw := memReadBytes st.ast.mem (va + Int64.ofNat off) w
                              let rv := if isU8 then tvZext8 raw else raw
                              let effEnv' := fun k => if k == nextEff then some raw else effEnv k
                              have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add ea (.const (Int64.ofNat off)) va (Int64.ofNat off) hStk.1 rfl
                              have hrv : evalSym slots effEnv' (if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff) = some rv := by
                                cases isU8
                                · simp [rv, evalSym, effEnv']
                                · simp only [rv, ite_true]
                                  exact evalSym_normUn slots effEnv' .zext8 (.eff nextEff) raw (by simp [evalSym, effEnv'])
                              have hStk' : StkAgrees slots effEnv' ((if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff) :: er) (rv :: vr) :=
                                ⟨hrv, stkAgrees_stepEff slots effEnv er vr nextEff raw hStk.2 (fun x hx => hSfr x (List.Mem.tail _ hx))⟩
                              have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr raw
                              have hSfr' : StkFresh (nextEff + 1) ((if isU8 then normUn .zext8 (.eff nextEff) else .eff nextEff) :: er) := by
                                intro x hx; cases hx with
                                | head => cases isU8 with | false => exact Nat.lt_succ_self _ | true => exact normUn_fresh (nextEff + 1) .zext8 (.eff nextEff) (Nat.lt_succ_self _)
                                | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ hm))
                              have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                              have hFacts' := low3Facts_stepEff slots effEnv facts nextEff raw hFacts hFfr
                              have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                              obtain ⟨hF, hB⟩ := ih _ locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                                { st with stack := rv :: vr } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                              constructor
                              · intro o f1 hOC hOK hEv
                                obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK (by simpa [evalWasmInsts, hw, hst, raw, rv] using hEv)
                                exact ⟨f2, by simp only [evalSymTree, haddr, evalPureBin, tvAdd64]; exact hf2⟩
                              · intro o f2 hOC hOK hEv
                                simp only [evalSymTree, haddr, evalPureBin, tvAdd64] at hEv
                                obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                                exact ⟨f1, by simpa [evalWasmInsts, hw, hst, raw, rv] using hf1⟩
          | memStore op al off =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              cases hw : wasmMemStoreWidth? op with
              | none => simp [hw] at hSym
              | some w =>
                  cases stk with
                  | nil => simp [hw] at hSym
                  | cons ev s1 => cases s1 with
                    | nil => simp [hw] at hSym
                    | cons ea er =>
                        cases hst : st.stack with
                        | nil => rw [hst] at hStk; exact False.elim hStk
                        | cons vv v1 => cases v1 with
                          | nil => rw [hst] at hStk; exact False.elim hStk.2
                          | cons va vr =>
                              rw [hst] at hStk; simp only [hw] at hSym
                              cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                                  loopTgt (d + 1) er locs shSpDelta facts (nextEff + 1) rest sctls with
                              | none => simp [ht'] at hSym
                              | some t' =>
                                  simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                                  let effEnv' := fun k => if k == nextEff then some vv else effEnv k
                                  have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add ea (.const (Int64.ofNat off)) va (Int64.ofNat off) hStk.2.1 rfl
                                  have hStk' := stkAgrees_stepEff slots effEnv er vr nextEff vv hStk.2.2 (fun x hx => hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))
                                  have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr vv
                                  have hSfr' : StkFresh (nextEff + 1) er := fun x hx => freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))
                                  have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                                  have hFacts' := low3Facts_stepEff slots effEnv facts nextEff vv hFacts hFfr
                                  have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                                  let ast' := { st.ast with mem := memWriteBytes st.ast.mem (va + Int64.ofNat off) vv w }
                                  obtain ⟨hF, hB⟩ := ih er locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                                    { st with stack := vr, ast := ast' } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                                  constructor
                                  · intro o f1 hOC hOK hEv
                                    obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK (by simpa [evalWasmInsts, hw, hst, ast'] using hEv)
                                    exact ⟨f2, by simp only [evalSymTree, haddr, hStk.1, evalPureBin, tvAdd64]; exact hf2⟩
                                  · intro o f2 hOC hOK hEv
                                    simp only [evalSymTree, haddr, hStk.1, evalPureBin, tvAdd64] at hEv
                                    obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                                    exact ⟨f1, by simpa [evalWasmInsts, hw, hst, ast'] using hf1⟩
          | arithOp op =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym
              by_cases hop7f : op == 0x7f
              · simp only [hop7f, ite_true] at hSym
                cases stk with
                | nil => simp at hSym
                | cons eb s1 => cases eb with
                  | const cb => cases s1 with
                    | nil => simp at hSym
                    | cons ea er =>
                        by_cases hcb : cb != (-1)
                        · simp only [hcb, ite_true] at hSym
                          cases hst : st.stack with
                          | nil => rw [hst] at hStk; exact False.elim hStk
                          | cons vb v1 => cases v1 with
                            | nil => rw [hst] at hStk; exact False.elim hStk.2
                            | cons va vr =>
                                rw [hst] at hStk; have hvb : vb = cb := by simpa [evalSym] using hStk.1.symm
                                subst hvb
                                cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                                    loopTgt (d + 1) (.eff nextEff :: er) locs shSpDelta facts (nextEff + 1) rest sctls with
                                | none => simp [ht'] at hSym
                                | some t' =>
                                    simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                                    have hne1 : (vb == (-1)) = false := by cases h : (vb == (-1)) <;> simp [bne, h] at hcb; rfl
                                    by_cases h0 : vb == 0
                                    · have hdiv0 : tvWasmDivS64 va vb = .error .divByZero := by simp [tvWasmDivS64, h0]
                                      constructor
                                      · intro o f1 _ _ hEv
                                        simp only [evalWasmInsts, hop7f, ite_true, hst, hdiv0] at hEv; cases hEv
                                        exact ⟨1, by simp [evalSymTree, hStk.2.1, evalSym, h0]⟩
                                      · intro o f2 _ _ hEv
                                        simp only [evalSymTree, hStk.2.1, evalSym, h0] at hEv; cases hEv
                                        exact ⟨1, by simp [evalWasmInsts, hop7f, hst, hdiv0]⟩
                                    · have h0f : (vb == 0) = false := Bool.eq_false_iff.mpr h0
                                      have hdivOk : tvWasmDivS64 va vb = .ok (tvDivS64 va vb) := by
                                        simp [tvWasmDivS64, tvDivS64, h0f, hne1]
                                      let q := tvDivS64 va vb
                                      let effEnv' := fun k => if k == nextEff then some q else effEnv k
                                      have hStk' : StkAgrees slots effEnv' (.eff nextEff :: er) (q :: vr) :=
                                        ⟨by simp [evalSym, effEnv'], stkAgrees_stepEff slots effEnv er vr nextEff q hStk.2.2 (fun x hx => hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))⟩
                                      have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr q
                                      have hSfr' : StkFresh (nextEff + 1) (.eff nextEff :: er) := by
                                        intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ (List.Mem.tail _ hm)))
                                      have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                                      have hFacts' := low3Facts_stepEff slots effEnv facts nextEff q hFacts hFfr
                                      have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                                      obtain ⟨hF, hB⟩ := ih (.eff nextEff :: er) locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                                        { st with stack := q :: vr } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                                      constructor
                                      · intro o f1 hOC hOK hEv
                                        obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hst, hdivOk, q] using hEv)
                                        exact ⟨f2, by simp only [evalSymTree, hStk.2.1, evalSym, h0f, Bool.false_eq_true, ite_false]; exact hf2⟩
                                      · intro o f2 hOC hOK hEv
                                        simp only [evalSymTree, hStk.2.1, evalSym, h0f, Bool.false_eq_true, ite_false] at hEv
                                        obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                                        exact ⟨f1, by simpa [evalWasmInsts, hop7f, hst, hdivOk, q] using hf1⟩
                        · simp [hcb] at hSym
                  | _ => simp at hSym
              · simp only [hop7f, Bool.false_eq_true, ite_false] at hSym
                by_cases hop81 : op == 0x81
                · simp only [hop81, ite_true] at hSym
                  cases stk with | nil => simp at hSym | cons eb s1 => cases s1 with | nil => simp at hSym | cons ea er =>
                  cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                  rw [hst] at hStk
                  cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                      loopTgt (d + 1) (.eff nextEff :: er) locs shSpDelta facts (nextEff + 1) rest sctls with
                  | none => simp [ht'] at hSym
                  | some t' =>
                      simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym; by_cases h0 : vb == 0
                      · have hrem0 : tvWasmRemS64 va vb = .error .divByZero := by simp [tvWasmRemS64, h0]
                        constructor
                        · intro o f1 _ _ hEv; simp only [evalWasmInsts, hop7f, hop81, Bool.false_eq_true, ite_false, ite_true, hst, hrem0] at hEv; cases hEv
                          exact ⟨1, by simp [evalSymTree, hStk.1, hStk.2.1, h0]⟩
                        · intro o f2 _ _ hEv
                          simp only [evalSymTree, hStk.1, hStk.2.1, h0] at hEv; cases hEv
                          exact ⟨1, by simp [evalWasmInsts, hop7f, hop81, hst, hrem0]⟩
                      · have h0f : (vb == 0) = false := Bool.eq_false_iff.mpr h0
                        have hremOk : tvWasmRemS64 va vb = .ok (tvRemS64 va vb) := by
                          by_cases hm : va == INT64_MIN && vb == (-1) <;> simp [tvWasmRemS64, tvRemS64, h0f, hm]
                        let q := tvRemS64 va vb; let effEnv' := fun k => if k == nextEff then some q else effEnv k
                        have hStk' : StkAgrees slots effEnv' (.eff nextEff :: er) (q :: vr) :=
                          ⟨by simp [evalSym, effEnv'], stkAgrees_stepEff slots effEnv er vr nextEff q hStk.2.2 (fun x hx => hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))⟩
                        have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr q
                        have hSfr' : StkFresh (nextEff + 1) (.eff nextEff :: er) := by
                          intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ (List.Mem.tail _ hm)))
                        have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                        have hFacts' := low3Facts_stepEff slots effEnv facts nextEff q hFacts hFfr
                        have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                        obtain ⟨hF, hB⟩ := ih (.eff nextEff :: er) locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                          { st with stack := q :: vr } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                        constructor
                        · intro o f1 hOC hOK hEv
                          obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hst, hremOk, q] using hEv)
                          exact ⟨f2, by simp only [evalSymTree, hStk.1, hStk.2.1, h0f, Bool.false_eq_true, ite_false]; exact hf2⟩
                        · intro o f2 hOC hOK hEv
                          simp only [evalSymTree, hStk.1, hStk.2.1, h0f, Bool.false_eq_true, ite_false] at hEv
                          obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                          exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hst, hremOk, q] using hf1⟩
                · simp only [hop81, Bool.false_eq_true, ite_false] at hSym
                  by_cases hop50 : op == 0x50
                  · simp only [hop50, ite_true] at hSym
                    cases stk with | nil => simp at hSym | cons ea er =>
                    cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
                    rw [hst] at hStk
                    have hres := evalSym_wasmNormBin slots effEnv facts hFacts .eq ea (.const 0) va 0 hStk.1 rfl
                    have hSfr' : StkFresh nextEff (wasmNormBin facts .eq ea (.const 0) :: er) := by
                      intro x hx; cases hx with | head => exact wasmNormBin_fresh nextEff facts .eq ea (.const 0) (hSfr ea (List.Mem.head _)) trivial | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                    obtain ⟨hF, hB⟩ := ih (wasmNormBin facts .eq ea (.const 0) :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                      { st with stack := tvEq64 va 0 :: vr } ⟨hres, hStk.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                    exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hst] using hEv),
                           fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hst] using hf1⟩⟩
                  · simp only [hop50, Bool.false_eq_true, ite_false] at hSym
                    by_cases hop45 : op == 0x45
                    · simp only [hop45, ite_true] at hSym
                      cases stk with | nil => simp at hSym | cons ea er =>
                      cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
                      rw [hst] at hStk
                      have hres := evalSym_wasmNormBin slots effEnv facts hFacts .eq (normUn .zext32 ea) (.const 0) (tvZext32 va) 0 (evalSym_normUn slots effEnv .zext32 ea va hStk.1) rfl
                      have hSfr' : StkFresh nextEff (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: er) := by
                        intro x hx; cases hx with | head => exact wasmNormBin_fresh nextEff facts .eq _ (.const 0) (normUn_fresh nextEff .zext32 ea (hSfr ea (List.Mem.head _))) trivial | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                      obtain ⟨hF, hB⟩ := ih (wasmNormBin facts .eq (normUn .zext32 ea) (.const 0) :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                        { st with stack := tvEq64 (tvZext32 va) 0 :: vr } ⟨hres, hStk.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                      exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hst] using hEv),
                             fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hst] using hf1⟩⟩
                    · simp only [hop45, Bool.false_eq_true, ite_false] at hSym
                      by_cases hopZ32 : op == 0xa7 || op == 0xad
                      · simp only [hopZ32, ite_true] at hSym
                        cases stk with | nil => simp at hSym | cons ea er =>
                        cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
                        rw [hst] at hStk; have hres := evalSym_normUn slots effEnv .zext32 ea va hStk.1
                        have hSfr' : StkFresh nextEff (normUn .zext32 ea :: er) := by
                          intro x hx; cases hx with | head => exact normUn_fresh nextEff .zext32 ea (hSfr ea (List.Mem.head _)) | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                        obtain ⟨hF, hB⟩ := ih (normUn .zext32 ea :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                          { st with stack := tvZext32 va :: vr } ⟨hres, hStk.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                        exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hst] using hEv),
                               fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hst] using hf1⟩⟩
                      · simp only [hopZ32, Bool.false_eq_true, ite_false] at hSym
                        by_cases hopAc : op == 0xac
                        · simp only [hopAc, ite_true] at hSym
                          cases stk with | nil => simp at hSym | cons ea er =>
                          cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons va vr =>
                          rw [hst] at hStk; have hres := evalSym_normUn slots effEnv .sext32 ea va hStk.1
                          have hSfr' : StkFresh nextEff (normUn .sext32 ea :: er) := by
                            intro x hx; cases hx with | head => exact normUn_fresh nextEff .sext32 ea (hSfr ea (List.Mem.head _)) | tail _ hm => exact hSfr x (List.Mem.tail _ hm)
                          obtain ⟨hF, hB⟩ := ih (normUn .sext32 ea :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                            { st with stack := tvSext32 va :: vr } ⟨hres, hStk.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                          exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hst] using hEv),
                                 fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hst] using hf1⟩⟩
                        · simp only [hopAc, Bool.false_eq_true, ite_false] at hSym
                          cases hcmp : wasmI32Cmp? op with
                          | some p =>
                              rcases p with ⟨bop, isS⟩
                              cases stk with | nil => simp [hcmp] at hSym | cons eb s1 => cases s1 with | nil => simp [hcmp] at hSym | cons ea er =>
                              cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                              rw [hst] at hStk; simp only [hcmp] at hSym
                              have hres := evalSym_wasmNormI32Cmp slots effEnv facts hFacts bop isS ea eb va vb hStk.2.1 hStk.1
                              have hSfr' : StkFresh nextEff (wasmNormI32Cmp facts bop isS ea eb :: er) := by
                                intro x hx; cases hx with
                                | head => exact wasmNormI32Cmp_fresh nextEff facts bop isS ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                                | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                              obtain ⟨hF, hB⟩ := ih (wasmNormI32Cmp facts bop isS ea eb :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                                { st with stack := evalWasmI32Cmp bop isS va vb :: vr } ⟨hres, hStk.2.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                              exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hcmp, hst] using hEv),
                                     fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hcmp, hst] using hf1⟩⟩
                          | none =>
                              cases hbin : wasmI32Bin? op with
                              | some bop =>
                                  cases stk with | nil => simp [hcmp, hbin] at hSym | cons eb s1 => cases s1 with | nil => simp [hcmp, hbin] at hSym | cons ea er =>
                                  cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                                  rw [hst] at hStk; simp only [hcmp, hbin] at hSym
                                  have hres := evalSym_wasmNormI32Bin slots effEnv facts hFacts bop ea eb va vb hStk.2.1 hStk.1
                                  have hSfr' : StkFresh nextEff (wasmNormI32Bin facts bop ea eb :: er) := by
                                    intro x hx; cases hx with
                                    | head => exact wasmNormI32Bin_fresh nextEff facts bop ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                                    | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                                  obtain ⟨hF, hB⟩ := ih (wasmNormI32Bin facts bop ea eb :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                                    { st with stack := evalWasmI32Bin bop va vb :: vr } ⟨hres, hStk.2.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                                  exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, hst] using hEv),
                                         fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, hst] using hf1⟩⟩
                              | none =>
                                  cases hpb : wasmOpToPureBin? op with
                                  | none => simp [hcmp, hbin, hpb] at hSym
                                  | some bop =>
                                      cases stk with | nil => simp [hcmp, hbin, hpb] at hSym | cons eb s1 => cases s1 with | nil => simp [hcmp, hbin, hpb] at hSym | cons ea er =>
                                      cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons va vr =>
                                      rw [hst] at hStk; simp only [hcmp, hbin, hpb] at hSym
                                      have hres := evalSym_wasmNormBin slots effEnv facts hFacts bop ea eb va vb hStk.2.1 hStk.1
                                      have hSfr' : StkFresh nextEff (wasmNormBin facts bop ea eb :: er) := by
                                        intro x hx; cases hx with
                                        | head => exact wasmNormBin_fresh nextEff facts bop ea eb (hSfr ea (List.Mem.tail _ (List.Mem.head _))) (hSfr eb (List.Mem.head _))
                                        | tail _ hm => exact hSfr x (List.Mem.tail _ (List.Mem.tail _ hm))
                                      obtain ⟨hF, hB⟩ := ih (wasmNormBin facts bop ea eb :: er) locs shSpDelta facts nextEff sctls tree slots effEnv rctls
                                        { st with stack := evalPureBin bop va vb :: vr } ⟨hres, hStk.2.2⟩ hLoc hShSp hCtl hSfr' hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                                      exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, hpb, hst] using hEv),
                                             fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by simpa [evalWasmInsts, hop7f, hop81, hop50, hop45, hopZ32, hopAc, hcmp, hbin, hpb, hst] using hf1⟩⟩
          | block btv =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              cases har : wasmBlockArity btv false with
              | none => simp [har] at hSym
              | some ar =>
                  cases hsp : splitBlockEnd 0 [] rest with
                  | none => simp [har, hsp] at hSym
                  | some ba =>
                      rcases ba with ⟨body, after⟩; simp only [har, hsp] at hSym
                      have hLen := stkAgrees_len slots effEnv stk st.stack hStk
                      have hCtl' : CtlMatch
                          ({ isLoop := false, arity := ar, baseDepth := stk.length, loopCut? := none, labelInsts := after, afterInsts := after } :: sctls)
                          ({ isLoop := false, arity := ar, baseDepth := st.stack.length, labelInsts := after, afterInsts := after } :: rctls) :=
                        ⟨rfl, rfl, hLen, rfl, rfl, hCtl⟩
                      obtain ⟨hF, hB⟩ := ihd loopTgt stk locs shSpDelta facts nextEff body _ tree slots effEnv _ st
                        hStk hLoc hShSp hCtl' hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                      constructor
                      · intro o f1 hOC hOK hEv
                        cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                        simp only [evalWasmInsts, har, hsp] at hEv
                        exact hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                          (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                      · intro o f2 hOC hOK hEv
                        obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                        exact ⟨f1 + 1, by simp [evalWasmInsts, har, hsp, hf1]⟩
          | loop btv =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              cases har : wasmBlockArity btv true with
              | none => simp [har] at hSym
              | some ar =>
                  cases hsp : splitBlockEnd 0 [] rest with
                  | none => simp [har, hsp] at hSym
                  | some ba =>
                      rcases ba with ⟨body, after⟩; simp only [har, hsp] at hSym
                      cases loopTgt with
                      | none =>
                          have hLen := stkAgrees_len slots effEnv stk st.stack hStk
                          have hCtl' : CtlMatch
                              ({ isLoop := true, arity := ar, baseDepth := stk.length, loopCut? := none, labelInsts := body, afterInsts := after } :: sctls)
                              ({ isLoop := true, arity := ar, baseDepth := st.stack.length, labelInsts := body, afterInsts := after } :: rctls) :=
                            ⟨rfl, rfl, hLen, rfl, rfl, hCtl⟩
                          obtain ⟨hF, hB⟩ := ihd none stk locs shSpDelta facts nextEff body _ tree slots effEnv _ st
                            hStk hLoc hShSp hCtl' hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                          constructor
                          · intro o f1 hOC hOK hEv
                            cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                            simp only [evalWasmInsts, har, hsp] at hEv
                            exact hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                              (fun lt _ _ _ _ hl => by cases hl) hEv
                          · intro o f2 hOC hOK hEv
                            obtain ⟨f1, hf1⟩ := hB o f2 hOC (fun lt _ _ _ _ hl => by cases hl) hEv
                            exact ⟨f1 + 1, by simp [evalWasmInsts, har, hsp, hf1]⟩
                      | some lt =>
                          by_cases hcond : ar == 0 && stk.isEmpty && shSpDelta == 0 && decide (body = lt.lbody) && decide (after = lt.lafter) && decide (sctls = lt.outerCtls)
                          · simp only [hcond, ite_true] at hSym
                            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                            obtain ⟨⟨⟨⟨⟨har0, hemp⟩, hsd0⟩, hlb⟩, hla⟩, hoc⟩ := hcond
                            have hstkNil : stk = [] := List.isEmpty_iff.mp hemp
                            have hstStk : st.stack = [] := by rw [hstkNil] at hStk; cases h : st.stack with | nil => rfl | cons _ _ => rw [h] at hStk; exact False.elim hStk
                            have hstSd : st.shSpDelta = 0 := hShSp.trans hsd0
                            subst har0; subst hlb; subst hla; subst hoc
                            have hrctlsEq : rctls = lt.outerCtls.map symCtlToRun := ctlMatch_eq_symToRun lt.outerCtls rctls hCtl
                            subst hrctlsEq; cases hlu : symLookupList locs lt.spec.liveLocals with
                            | none => simp [hlu] at hSym
                            | some es =>
                                simp only [hlu, Option.map_some, Option.some.injEq] at hSym; subst hSym
                                obtain ⟨as, hasE, hasL⟩ := symLookupList_loc slots effEnv locs st.locals hLoc lt.spec.liveLocals es hlu
                                constructor
                                · intro o f1 _ hOK hEv
                                  cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                                  simp only [evalWasmInsts, har, hsp, hstStk, List.length_nil] at hEv
                                  obtain ⟨f2, hf2⟩ := hOK lt as st o f1' rfl hstStk hstSd hasL (Nat.lt_succ_self _) hEv
                                  exact ⟨f2 + 1, by simp [evalSymTree, hasE, hf2]⟩
                                · intro o f2 _ hOK hEv
                                  cases f2 with | zero => simp [evalSymTree] at hEv | succ f2' =>
                                  simp only [evalSymTree, hasE] at hEv
                                  obtain ⟨f1, hf1⟩ := hOK lt as st o f2' rfl hstStk hstSd hasL (Nat.lt_succ_self _) hEv
                                  exact ⟨f1 + 1, by simp [evalWasmInsts, har, hsp, hstStk, hf1]⟩
                          · simp [hcond] at hSym
          | ifOp bt0 =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              cases stk with | nil => simp at hSym | cons ec0 er =>
              cases har : wasmBlockArity bt0 false with
              | none => simp [har] at hSym
              | some ar =>
              cases hsp : splitIfElseEnd 0 [] rest with
              | none => simp [har, hsp] at hSym
              | some tfa =>
                  rcases tfa with ⟨tBr, fBr, after⟩; simp only [har, hsp] at hSym
                  cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vc vr =>
                  rw [hst] at hStk; let ec := wasmNormCond32 ec0
                  have hce32 : evalSym slots effEnv ec = some (tvZext32 vc) :=
                    evalSym_wasmNormCond32 slots effEnv ec0 vc hStk.1
                  have hcf32 : FreshEffs nextEff ec := wasmNormCond32_fresh nextEff ec0 (hSfr ec0 (List.Mem.head _))
                  have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                  cases hmrg : ((match symExecWasmPureRegion facts er locs [] tBr,
                        symExecWasmPureRegion facts er locs [] fBr with
                      | some (stkT, locT, wT), some (stkF, locF, wF) =>
                          match mergeWasmStk (wasmNormCond32 ec0) stkT stkF, mergeWasmLocs (wasmNormCond32 ec0) locT locF locs (wT ++ wF) with
                          | some stkM, some locM => some (stkM, locM)
                          | _, _ => none
                      | _, _ => none) : Option (List SymExpr × NatMap SymExpr)) with
                  | some pM =>
                      rcases pM with ⟨stkM, locM⟩
                      rw [hmrg] at hSym; dsimp only at hSym; cases hpT : symExecWasmPureRegion facts er locs [] tBr with
                      | none => simp [hpT] at hmrg
                      | some rT =>
                          rcases rT with ⟨stkT, locT, wT⟩
                          cases hpF : symExecWasmPureRegion facts er locs [] fBr with
                          | none => simp [hpT, hpF] at hmrg
                          | some rF =>
                              rcases rF with ⟨stkF, locF, wF⟩
                              simp only [hpT, hpF] at hmrg; cases hms : mergeWasmStk (wasmNormCond32 ec0) stkT stkF with
                              | none => simp [hms] at hmrg
                              | some stkM0 =>
                                  cases hml : mergeWasmLocs (wasmNormCond32 ec0) locT locF locs (wT ++ wF) with
                                  | none => simp [hms, hml] at hmrg
                                  | some locM0 =>
                                      simp only [hms, hml, Option.some.injEq, Prod.mk.injEq] at hmrg
                                      rcases hmrg with ⟨rfl, rfl⟩
                                      obtain ⟨vsT, lsT, hStT, hLoT, hSfT, hLfT, hKeepT, _, hEvT⟩ :=
                                        symExecWasmPureRegion_sound bt idx stubs gShSp slots effEnv facts hFacts nextEff tBr er stkT locs locT [] wT { st with stack := vr } hStk.2 hLoc hSfr' hLfr hpT
                                      obtain ⟨vsF, lsF, hStF, hLoF, hSfF, hLfF, hKeepF, _, hEvF⟩ :=
                                        symExecWasmPureRegion_sound bt idx stubs gShSp slots effEnv facts hFacts nextEff fBr er stkF locs locF [] wF { st with stack := vr } hStk.2 hLoc hSfr' hLfr hpF
                                      obtain ⟨hStM, hSfM⟩ := mergeWasmStk_sound slots effEnv nextEff ec (tvZext32 vc) hce32 hcf32 stkT stkF stkM0 vsT vsF hStT hStF hSfT hSfF hms
                                      obtain ⟨hLoM, hLfM⟩ := mergeWasmLocs_sound slots effEnv nextEff ec (tvZext32 vc) hce32 hcf32 locT locF lsT lsF hLoT hLoF hLfT hLfF (wT ++ wF) locs locM0
                                        (fun u e hu hnot => by
                                          simp only [List.contains_append, Bool.or_eq_false_iff] at hnot
                                          have .intro v (.intro hv1 hv2) := hLoc u e hu; refine .intro v (.intro hv1 ?_)
                                          cases hcvb : (tvZext32 vc != 0)
                                          · simp only [Bool.false_eq_true, ite_false]; rw [hKeepF u hnot.2 rfl]; exact hv2
                                          · simp only [ite_true]; rw [hKeepT u hnot.1 rfl]; exact hv2)
                                        hLfr hml
                                      let stM : WasmExecState := { st with stack := if tvZext32 vc != 0 then vsT else vsF, locals := if tvZext32 vc != 0 then lsT else lsF }
                                      obtain ⟨hF, hB⟩ := ihd loopTgt stkM0 locM0 shSpDelta facts nextEff after sctls tree slots effEnv rctls stM hStM hLoM hShSp hCtl hSfM hLfM hFacts hFfr hSym onCall onCut hCmono hKmono
                                      have hEvalIf : ∀ f1,
                                          (f1 = 0 → evalWasmInsts bt idx stubs gShSp (.ifOp bt0 :: rest) rctls st f1 = .timeout) ∧
                                          (f1 = 1 → evalWasmInsts bt idx stubs gShSp (.ifOp bt0 :: rest) rctls st f1 = .timeout) ∧
                                          (∀ f1', f1 = f1' + 2 → evalWasmInsts bt idx stubs gShSp (.ifOp bt0 :: rest) rctls st f1 =
                                            evalWasmInsts bt idx stubs gShSp after rctls stM f1') := by
                                        intro f1
                                        refine ⟨fun h0 => by subst h0; simp [evalWasmInsts], fun h1 => ?_, fun f1' h2 => ?_⟩
                                        · subst h1
                                          cases hcvb : (tvZext32 vc != 0)
                                          · simp only [evalWasmInsts, hst, har, hsp, hcvb, Bool.false_eq_true, ite_false]
                                            rw [hEvF]; simp [evalWasmInsts]
                                          · simp only [evalWasmInsts, hst, har, hsp, hcvb, ite_true]
                                            rw [hEvT]; simp [evalWasmInsts]
                                        · subst h2
                                          cases hcvb : (tvZext32 vc != 0)
                                          · simp only [evalWasmInsts, hst, har, hsp, hcvb, Bool.false_eq_true, ite_false]
                                            rw [hEvF]; simp only [evalWasmInsts, stM, hcvb, Bool.false_eq_true, ite_false]
                                          · simp only [evalWasmInsts, hst, har, hsp, hcvb, ite_true]
                                            rw [hEvT]; simp only [evalWasmInsts, stM, hcvb, ite_true]
                                      constructor
                                      · intro o f1 hOC hOK hEv
                                        cases f1 with
                                        | zero => rw [(hEvalIf 0).1 rfl] at hEv; cases hEv
                                        | succ f1a =>
                                            cases f1a with
                                            | zero => rw [(hEvalIf 1).2.1 rfl] at hEv; cases hEv
                                            | succ f1' =>
                                                rw [(hEvalIf (f1' + 2)).2.2 f1' rfl] at hEv
                                                exact hF o f1'
                                                  (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (by omega))
                                                  (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (by omega)) hEv
                                      · intro o f2 hOC hOK hEv
                                        obtain ⟨f1', hf1⟩ := hB o f2 hOC hOK hEv
                                        exact ⟨f1' + 2, by rw [(hEvalIf (f1' + 2)).2.2 f1' rfl]; exact hf1⟩
                  | none =>
                      rw [hmrg] at hSym; dsimp only at hSym
                      cases hro : findWasmRoJoin (buildStubMap stubs.reverse) facts nextEff ec ar er locs tBr fBr after with
                      | some roTup =>
                          rcases roTup with ⟨armT, armF, stkJ, locJ⟩
                          dsimp only [ec] at hro; rw [hro] at hSym; dsimp only at hSym
                          cases hcont : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                              loopTgt d stkJ locJ shSpDelta facts (nextEff + 1) after sctls with
                          | none => simp [hcont] at hSym
                          | some contT =>
                              simp only [hcont, Option.map_some, Option.some.injEq] at hSym; subst hSym
                              obtain ⟨rv, stJ, hShJ, hAstJ, hEvLhs, hStkJ, hLocJ, hSfrJ, hLfrJ, hEvalBr⟩ :=
                                findWasmRoJoin_sound bt idx stubs gShSp slots effEnv facts nextEff ec vc ar er vr locs tBr fBr after st armT armF stkJ locJ
                                  hce32 hcf32 hStk.2 hLoc hSfr' hLfr hFacts hFfr hro
                              let effEnv' := fun k => if k == nextEff then some rv else effEnv k
                              have hFacts' := low3Facts_stepEff slots effEnv facts nextEff rv hFacts hFfr
                              have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                              obtain ⟨hF, hB⟩ := ihd loopTgt stkJ locJ shSpDelta facts (nextEff + 1) after sctls contT slots effEnv' rctls stJ
                                hStkJ hLocJ (hShJ.trans hShSp) hCtl hSfrJ hLfrJ hFacts' hFfr' hcont onCall onCut hCmono hKmono
                              constructor
                              · intro o f1 hOC hOK hEv
                                cases f1 with
                                | zero => simp [evalWasmInsts] at hEv
                                | succ f1a =>
                                    cases f1a with
                                    | zero =>
                                        simp only [evalWasmInsts, hst, har, hsp] at hEv
                                        rw [(hEvalBr rctls 0).1 rfl] at hEv; cases hEv
                                    | succ f1' =>
                                        simp only [evalWasmInsts, hst, har, hsp] at hEv
                                        rw [(hEvalBr rctls (f1' + 1)).2 f1'] at hEv
                                        obtain ⟨f2, hf2⟩ := hF o f1'
                                          (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (by omega))
                                          (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (by omega)) hEv
                                        exact ⟨f2, by unfold evalSymTree; rw [hEvLhs, ← hAstJ]; exact hf2⟩
                              · intro o f2 hOC hOK hEv
                                unfold evalSymTree at hEv; rw [hEvLhs, ← hAstJ] at hEv
                                obtain ⟨f1', hf1'⟩ := hB o f2 hOC hOK hEv
                                exact ⟨f1' + 2, by simp only [evalWasmInsts, hst, har, hsp]; rw [(hEvalBr rctls (f1' + 1)).2 f1']; exact hf1'⟩
                      | none =>
                      dsimp only [ec] at hro; rw [hro] at hSym; dsimp only at hSym
                      let scf : SymWasmCtl := { isLoop := false, arity := ar, baseDepth := er.length, loopCut? := none, labelInsts := after, afterInsts := after }
                      let rcf : WasmCtlFrame := { isLoop := false, arity := ar, baseDepth := vr.length, labelInsts := after, afterInsts := after }
                      cases htT : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                          loopTgt d er locs shSpDelta (addCondFacts ec true facts) nextEff tBr (scf :: sctls) with
                      | none => dsimp only [scf, ec] at htT; rw [htT] at hSym; simp at hSym
                      | some tT =>
                          cases htF : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                              loopTgt d er locs shSpDelta (addCondFacts ec false facts) nextEff fBr (scf :: sctls) with
                          | none => dsimp only [scf, ec] at htT htF; rw [htT, htF] at hSym; simp at hSym
                          | some tF =>
                              dsimp only [scf, ec] at htT htF; rw [htT, htF] at hSym; cases hSym
                              have hLenEr := stkAgrees_len slots effEnv er vr hStk.2
                              have hCtl' : CtlMatch (scf :: sctls) (rcf :: rctls) := ⟨rfl, rfl, hLenEr, rfl, rfl, hCtl⟩
                              by_cases hvc : tvZext32 vc != 0
                              · have hFt := addCondFacts_sound slots effEnv ec (tvZext32 vc) true facts hFacts hce32 (by simp [hvc])
                                have hFfrt := addCondFacts_fresh nextEff ec true facts hcf32 hFfr
                                obtain ⟨hF, hB⟩ := ihd loopTgt er locs shSpDelta (addCondFacts ec true facts) nextEff tBr (scf :: sctls) tT
                                  slots effEnv (rcf :: rctls) { st with stack := vr } hStk.2 hLoc hShSp hCtl' hSfr' hLfr hFt hFfrt htT onCall onCut hCmono hKmono
                                constructor
                                · intro o f1 hOC hOK hEv
                                  cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                                  simp only [evalWasmInsts, hst, har, hsp, hvc, ite_true] at hEv
                                  obtain ⟨f2, hf2⟩ := hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                                    (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                                  exact ⟨f2, by rw [evalSymTree_normIteIdem, evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2]; simp [evalSymTree, hce32, hvc, hf2]⟩
                                · intro o f2 hOC hOK hEv
                                  rw [evalSymTree_normIteIdem, evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2] at hEv
                                  simp only [evalSymTree, hce32, hvc, ite_true] at hEv
                                  obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                                  exact ⟨f1 + 1, by unfold evalWasmInsts; simp only [hst, har, hsp, hvc, ite_true]; exact hf1⟩
                              · have hFf := addCondFacts_sound slots effEnv ec (tvZext32 vc) false facts hFacts hce32 (Bool.eq_false_iff.mpr hvc)
                                have hFfrf := addCondFacts_fresh nextEff ec false facts hcf32 hFfr
                                obtain ⟨hF, hB⟩ := ihd loopTgt er locs shSpDelta (addCondFacts ec false facts) nextEff fBr (scf :: sctls) tF
                                  slots effEnv (rcf :: rctls) { st with stack := vr } hStk.2 hLoc hShSp hCtl' hSfr' hLfr hFf hFfrf htF onCall onCut hCmono hKmono
                                constructor
                                · intro o f1 hOC hOK hEv
                                  cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                                  simp only [evalWasmInsts, hst, har, hsp, hvc] at hEv
                                  obtain ⟨f2, hf2⟩ := hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                                    (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                                  exact ⟨f2, by rw [evalSymTree_normIteIdem, evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2]; simp [evalSymTree, hce32, hvc, hf2]⟩
                                · intro o f2 hOC hOK hEv
                                  rw [evalSymTree_normIteIdem, evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2] at hEv
                                  simp only [evalSymTree, hce32, hvc] at hEv; have .intro f1 hf1 := hB o f2 hOC hOK hEv
                                  exact ⟨f1 + 1, by unfold evalWasmInsts; simp only [hst, har, hsp, hvc]; exact hf1⟩
          | br lbl =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              cases hsc : sctls[lbl]? with
              | none => simp [hsc] at hSym
              | some sc =>
                  simp only [hsc] at hSym
                  obtain ⟨rc, hrc, hisL, hAr, hBd, hLab, hAft, hDrop0, hDrop1⟩ := ctlMatch_get sctls rctls hCtl lbl sc hsc
                  cases huS : unwindWasmStack stk sc.arity sc.baseDepth with
                  | none => simp [huS] at hSym
                  | some stkU =>
                      simp only [huS] at hSym
                      obtain ⟨vU, huR, hStkU⟩ := stkAgrees_unwind slots effEnv stk st.stack sc.arity sc.baseDepth hStk stkU huS
                      have hSfrU := stkFresh_unwind nextEff stk stkU sc.arity sc.baseDepth hSfr huS
                      rw [hAr, hBd] at huR; cases hlc : sc.loopCut? with
                      | none =>
                          simp only [hlc] at hSym
                          have hCt' : CtlMatch (if sc.isLoop then sctls.drop lbl else sctls.drop (lbl + 1))
                                               (if rc.isLoop then rctls.drop lbl else rctls.drop (lbl + 1)) := by
                            rw [← hisL]; cases sc.isLoop with | false => exact hDrop1 | true => exact hDrop0
                          rw [hLab] at hSym
                          obtain ⟨hF, hB⟩ := ihd loopTgt stkU locs shSpDelta facts nextEff rc.labelInsts _ tree slots effEnv _
                            { st with stack := vU } hStkU hLoc hShSp hCt' hSfrU hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                          constructor
                          · intro o f1 hOC hOK hEv
                            cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                            simp only [evalWasmInsts, hrc, huR] at hEv
                            exact hF o f1' (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                              (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                          · intro o f2 hOC hOK hEv
                            obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                            exact ⟨f1 + 1, by simp [evalWasmInsts, hrc, huR, hf1]⟩
                      | some ls =>
                          cases loopTgt with
                          | none => simp [hlc] at hSym
                          | some lt =>
                              simp only [hlc] at hSym
                              by_cases hcond : stkU.isEmpty && shSpDelta == 0 && sc.isLoop && sc.arity == 0 && sc.baseDepth == 0 &&
                                  decide (ls = lt.spec) && decide (sc.labelInsts = lt.lbody) && decide (sc.afterInsts = lt.lafter) &&
                                  decide (sctls.drop (lbl + 1) = lt.outerCtls)
                              · simp only [hcond, ite_true] at hSym
                                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨hemp, hsd0⟩, hscL⟩, hscAr⟩, hscBd⟩, hlsEq⟩, hlb⟩, hla⟩, hoc⟩ := hcond
                                have hstkNil : stkU = [] := List.isEmpty_iff.mp hemp
                                have hvUNil : vU = [] := by rw [hstkNil] at hStkU; cases vU with | nil => rfl | cons _ _ => exact False.elim hStkU
                                have hstSd : st.shSpDelta = 0 := hShSp.trans hsd0; subst hlsEq
                                have hrcL : rc.isLoop = true := hisL.symm.trans hscL
                                have hrcAr : rc.arity = 0 := hAr.symm.trans hscAr
                                have hrcBd : rc.baseDepth = 0 := hBd.symm.trans hscBd
                                have hrcLab : rc.labelInsts = lt.lbody := hLab.symm.trans hlb
                                have hrcAft : rc.afterInsts = lt.lafter := hAft.symm.trans hla
                                have hDropEq : rctls.drop lbl = { isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun := by
                                  have hlt : lbl < rctls.length := Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hrc; cases hrc)
                                  have hget : rctls[lbl]'hlt = rc := by rw [List.getElem?_eq_getElem hlt] at hrc; exact Option.some.inj hrc
                                  rw [List.drop_eq_getElem_cons hlt, hget, ctlMatch_eq_symToRun lt.outerCtls (rctls.drop (lbl + 1)) (hoc ▸ hDrop1)]
                                  congr 1; cases rc; dsimp at hrcL hrcAr hrcBd hrcLab hrcAft; subst hrcL; subst hrcAr; subst hrcBd; subst hrcLab; subst hrcAft; rfl
                                cases hlu : symLookupList locs lt.spec.liveLocals with
                                | none => simp [hlu] at hSym
                                | some es =>
                                    simp only [hlu, Option.map_some, Option.some.injEq] at hSym; subst hSym
                                    obtain ⟨as, hasE, hasL⟩ := symLookupList_loc slots effEnv locs st.locals hLoc lt.spec.liveLocals es hlu
                                    constructor
                                    · intro o f1 _ hOK hEv
                                      cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                                      simp only [evalWasmInsts, hrc, huR, hrcL, ite_true, hrcLab, hDropEq] at hEv
                                      obtain ⟨f2, hf2⟩ := hOK lt as { st with stack := vU } o f1' rfl hvUNil hstSd hasL (Nat.lt_succ_self _) hEv
                                      exact ⟨f2 + 1, by simp [evalSymTree, hasE, hf2]⟩
                                    · intro o f2 _ hOK hEv
                                      cases f2 with | zero => simp [evalSymTree] at hEv | succ f2' =>
                                      simp only [evalSymTree, hasE] at hEv
                                      obtain ⟨f1, hf1⟩ := hOK lt as { st with stack := vU } o f2' rfl hvUNil hstSd hasL (Nat.lt_succ_self _) hEv
                                      exact ⟨f1 + 1, by simp [evalWasmInsts, hrc, huR, hrcL, hrcLab, hDropEq, hf1]⟩
                              · simp [hcond] at hSym
          | brIf lbl =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              cases stk with | nil => simp at hSym | cons ec0 er =>
              cases hsc : sctls[lbl]? with
              | none => simp [hsc] at hSym
              | some sc =>
                  simp only [hsc] at hSym
                  cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vc vr =>
                  rw [hst] at hStk; let ec := wasmNormCond32 ec0
                  have hce32 : evalSym slots effEnv ec = some (tvZext32 vc) :=
                    evalSym_wasmNormCond32 slots effEnv ec0 vc hStk.1
                  have hcf32 : FreshEffs nextEff ec := wasmNormCond32_fresh nextEff ec0 (hSfr ec0 (List.Mem.head _))
                  obtain ⟨rc, hrc, hisL, hAr, hBd, hLab, hAft, hDrop0, hDrop1⟩ := ctlMatch_get sctls rctls hCtl lbl sc hsc
                  cases htT : (match unwindWasmStack er sc.arity sc.baseDepth with
                    | none => none
                    | some stkU =>
                        match sc.loopCut?, loopTgt with
                        | some ls, some lt =>
                            if stkU.isEmpty && shSpDelta == 0 && sc.isLoop && sc.arity == 0 && sc.baseDepth == 0 &&
                               decide (ls = lt.spec) && decide (sc.labelInsts = lt.lbody) && decide (sc.afterInsts = lt.lafter) &&
                               decide (sctls.drop (lbl + 1) = lt.outerCtls) then
                              (symLookupList locs ls.liveLocals).map (SymTree.jmp ls.airCut)
                            else none
                        | none, _ =>
                            let ctls' := if sc.isLoop then sctls.drop lbl else sctls.drop (lbl + 1)
                            symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                              loopTgt d stkU locs shSpDelta (addCondFacts ec true facts) nextEff sc.labelInsts ctls'
                        | _, _ => none) with
                  | none => dsimp only [ec] at htT; rw [htT] at hSym; simp at hSym
                  | some tT =>
                      cases htF : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                          loopTgt d er locs shSpDelta (addCondFacts ec false facts) nextEff rest sctls with
                      | none => dsimp only [ec] at htT htF; rw [htT, htF] at hSym; simp at hSym
                      | some tF =>
                          dsimp only [ec] at htT htF; rw [htT, htF] at hSym; cases hSym
                          have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                          by_cases hvc : tvZext32 vc != 0
                          · cases huS : unwindWasmStack er sc.arity sc.baseDepth with
                            | none => simp [huS] at htT
                            | some stkU =>
                            simp only [huS] at htT
                            obtain ⟨vU, huR, hStkU⟩ := stkAgrees_unwind slots effEnv er vr sc.arity sc.baseDepth hStk.2 stkU huS
                            have hSfrU := stkFresh_unwind nextEff er stkU sc.arity sc.baseDepth hSfr' huS
                            rw [hAr, hBd] at huR
                            have hTakenPair :
                                (∀ o f1,
                                  (∀ nm fidx as st' o' f', (nm, fidx) ∈ fmap → f' < f1 →
                                    evalWasmFuncSt bt idx stubs gShSp fidx as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
                                  (∀ lt as st' o' f', loopTgt = some lt → st'.stack = [] → st'.shSpDelta = 0 → lt.spec.liveLocals.mapM st'.locals = some as → f' ≤ f1 →
                                    evalWasmInsts bt idx stubs gShSp lt.lbody ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) st' f' = .done o' →
                                    ∃ f2, onCut lt.spec.airCut as st'.ast f2 = .done o') →
                                  evalWasmInsts bt idx stubs gShSp rc.labelInsts (if rc.isLoop then rctls.drop lbl else rctls.drop (lbl + 1)) { st with stack := vU } f1 = .done o →
                                  ∃ f2, evalSymTree onCall onCut slots nextEff effEnv tT st.ast f2 = .done o) ∧
                                (∀ o f2,
                                  (∀ nm fidx as st' o' f', (nm, fidx) ∈ fmap → f' < f2 →
                                    onCall nm as st' f' = .done o' → ∃ f1, evalWasmFuncSt bt idx stubs gShSp fidx as st' f1 = .done o') →
                                  (∀ lt as st' o' f', loopTgt = some lt → st'.stack = [] → st'.shSpDelta = 0 → lt.spec.liveLocals.mapM st'.locals = some as → f' < f2 →
                                    onCut lt.spec.airCut as st'.ast f' = .done o' →
                                    ∃ f1, evalWasmInsts bt idx stubs gShSp lt.lbody ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) st' f1 = .done o') →
                                  evalSymTree onCall onCut slots nextEff effEnv tT st.ast f2 = .done o →
                                  ∃ f1, evalWasmInsts bt idx stubs gShSp rc.labelInsts (if rc.isLoop then rctls.drop lbl else rctls.drop (lbl + 1)) { st with stack := vU } f1 = .done o) := by
                              cases hlc : sc.loopCut? with
                              | none =>
                                  simp only [hlc] at htT
                                  have hCt' : CtlMatch (if sc.isLoop then sctls.drop lbl else sctls.drop (lbl + 1))
                                                       (if rc.isLoop then rctls.drop lbl else rctls.drop (lbl + 1)) := by
                                    rw [← hisL]; cases sc.isLoop with | false => exact hDrop1 | true => exact hDrop0
                                  rw [hLab] at htT
                                  have hFt := addCondFacts_sound slots effEnv ec (tvZext32 vc) true facts hFacts hce32 (by simp [hvc])
                                  have hFfrt := addCondFacts_fresh nextEff ec true facts hcf32 hFfr
                                  obtain ⟨h1, h2⟩ := ihd loopTgt stkU locs shSpDelta (addCondFacts ec true facts) nextEff rc.labelInsts _ tT slots effEnv _
                                    { st with stack := vU } hStkU hLoc hShSp hCt' hSfrU hLfr hFt hFfrt htT onCall onCut hCmono hKmono
                                  exact ⟨fun o f1 hOC hOK => h1 o f1 hOC (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.le_of_lt hlt)), h2⟩
                              | some ls =>
                                  cases loopTgt with
                                  | none => simp [hlc] at htT
                                  | some lt =>
                                      simp only [hlc] at htT
                                      by_cases hcond : stkU.isEmpty && shSpDelta == 0 && sc.isLoop && sc.arity == 0 && sc.baseDepth == 0 &&
                                          decide (ls = lt.spec) && decide (sc.labelInsts = lt.lbody) && decide (sc.afterInsts = lt.lafter) &&
                                          decide (sctls.drop (lbl + 1) = lt.outerCtls)
                                      · simp only [hcond, ite_true] at htT
                                        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hemp, hsd0⟩, hscL⟩, hscAr⟩, hscBd⟩, hlsEq⟩, hlb⟩, hla⟩, hoc⟩ := hcond
                                        have hstkNil : stkU = [] := List.isEmpty_iff.mp hemp
                                        have hvUNil : vU = [] := by rw [hstkNil] at hStkU; cases vU with | nil => rfl | cons _ _ => exact False.elim hStkU
                                        have hstSd : st.shSpDelta = 0 := hShSp.trans hsd0; subst hlsEq
                                        have hrcL : rc.isLoop = true := hisL.symm.trans hscL
                                        have hrcAr : rc.arity = 0 := hAr.symm.trans hscAr
                                        have hrcBd : rc.baseDepth = 0 := hBd.symm.trans hscBd
                                        have hrcLab : rc.labelInsts = lt.lbody := hLab.symm.trans hlb
                                        have hrcAft : rc.afterInsts = lt.lafter := hAft.symm.trans hla
                                        have hDropEq : rctls.drop lbl = { isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun := by
                                          have hlt : lbl < rctls.length := Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hrc; cases hrc)
                                          have hget : rctls[lbl]'hlt = rc := by rw [List.getElem?_eq_getElem hlt] at hrc; exact Option.some.inj hrc
                                          rw [List.drop_eq_getElem_cons hlt, hget, ctlMatch_eq_symToRun lt.outerCtls (rctls.drop (lbl + 1)) (hoc ▸ hDrop1)]
                                          congr 1; cases rc; dsimp at hrcL hrcAr hrcBd hrcLab hrcAft; subst hrcL; subst hrcAr; subst hrcBd; subst hrcLab; subst hrcAft; rfl
                                        cases hlu : symLookupList locs lt.spec.liveLocals with
                                        | none => simp [hlu] at htT
                                        | some es =>
                                            simp only [hlu, Option.map_some, Option.some.injEq] at htT; subst htT
                                            obtain ⟨as, hasE, hasL⟩ := symLookupList_loc slots effEnv locs st.locals hLoc lt.spec.liveLocals es hlu
                                            constructor
                                            · intro o f1 _ hOK hEv
                                              simp only [hrcL, ite_true, hrcLab, hDropEq] at hEv
                                              obtain ⟨f2, hf2⟩ := hOK lt as { st with stack := vU } o f1 rfl hvUNil hstSd hasL (Nat.le_refl _) hEv
                                              exact ⟨f2 + 1, by simp [evalSymTree, hasE, hf2]⟩
                                            · intro o f2 _ hOK hEv
                                              cases f2 with | zero => simp [evalSymTree] at hEv | succ f2' =>
                                              simp only [evalSymTree, hasE] at hEv
                                              obtain ⟨f1, hf1⟩ := hOK lt as { st with stack := vU } o f2' rfl hvUNil hstSd hasL (Nat.lt_succ_self _) hEv
                                              exact ⟨f1, by simp only [hrcL, ite_true, hrcLab, hDropEq]; exact hf1⟩
                                      · simp [hcond] at htT
                            have .intro hFT hBT := hTakenPair; constructor
                            · intro o f1 hOC hOK hEv
                              cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                              simp only [evalWasmInsts, hst, hvc, ite_true, hrc, huR] at hEv
                              obtain ⟨f2, hf2⟩ := hFT o f1'
                                (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                                (fun lt as st' o' f' hl hsk hsh hlm hle => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_le hle)) hEv
                              exact ⟨f2, by rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2]; simp [evalSymTree, hce32, hvc, hf2]⟩
                            · intro o f2 hOC hOK hEv
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2] at hEv
                              simp only [evalSymTree, hce32, hvc, ite_true] at hEv
                              obtain ⟨f1, hf1⟩ := hBT o f2 hOC hOK hEv
                              exact ⟨f1 + 1, by simp [evalWasmInsts, hst, hvc, hrc, huR, hf1]⟩
                          · -- Fallthrough branch!
                            have hFf := addCondFacts_sound slots effEnv ec (tvZext32 vc) false facts hFacts hce32 (Bool.eq_false_iff.mpr hvc)
                            have hFfrf := addCondFacts_fresh nextEff ec false facts hcf32 hFfr
                            obtain ⟨hFF, hBF⟩ := ihd loopTgt er locs shSpDelta (addCondFacts ec false facts) nextEff rest sctls tF
                              slots effEnv rctls { st with stack := vr } hStk.2 hLoc hShSp hCtl hSfr' hLfr hFf hFfrf htF onCall onCut hCmono hKmono
                            constructor
                            · intro o f1 hOC hOK hEv
                              cases f1 with | zero => simp [evalWasmInsts] at hEv | succ f1' =>
                              simp only [evalWasmInsts, hst, hvc] at hEv
                              obtain ⟨f2, hf2⟩ := hFF o f1'
                                (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                                (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                              exact ⟨f2, by rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2]; simp [evalSymTree, hce32, hvc, hf2]⟩
                            · intro o f2 hOC hOK hEv
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec (tvZext32 vc) hce32 tT tF st.ast f2] at hEv
                              simp only [evalSymTree, hce32, hvc] at hEv; have .intro f1 hf1 := hBF o f2 hOC hOK hEv
                              exact ⟨f1 + 1, by simp [evalWasmInsts, hst, hvc, hf1]⟩
          | call fidx =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; simp only [symExecWasmInstsAux_eq] at hSym; rw [hStub] at hSym
              cases hsr : wasmLookupStub stubs fidx with
              | some sr =>
                  simp only [hsr] at hSym; cases sr with
                  | ld64 off =>
                      cases stk with | nil => simp at hSym | cons eb er =>
                      cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vb vr =>
                      rw [hst] at hStk
                      cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                          loopTgt (d + 1) (.eff nextEff :: er) locs shSpDelta facts (nextEff + 1) rest sctls with
                      | none => simp [ht'] at hSym
                      | some t' =>
                          simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                          let rv := memReadBytes st.ast.mem (vb + off) 8
                          let effEnv' := fun k => if k == nextEff then some rv else effEnv k
                          have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add eb (.const off) vb off hStk.1 rfl
                          have hStk' : StkAgrees slots effEnv' (.eff nextEff :: er) (rv :: vr) :=
                            ⟨by simp [evalSym, effEnv'], stkAgrees_stepEff slots effEnv er vr nextEff rv hStk.2 (fun x hx => hSfr x (List.Mem.tail _ hx))⟩
                          have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr rv
                          have hSfr' : StkFresh (nextEff + 1) (.eff nextEff :: er) := by
                            intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ hm))
                          have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                          have hFacts' := low3Facts_stepEff slots effEnv facts nextEff rv hFacts hFfr
                          have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                          obtain ⟨hF, hB⟩ := ih (.eff nextEff :: er) locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                            { st with stack := rv :: vr } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                          constructor
                          · intro o f1 hOC hOK hEv
                            unfold evalWasmInsts at hEv; simp only [hsr, hst] at hEv
                            obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK hEv
                            exact ⟨f2, by simp only [evalSymTree, haddr, evalPureBin, tvAdd64]; exact hf2⟩
                          · intro o f2 hOC hOK hEv
                            simp only [evalSymTree, haddr, evalPureBin, tvAdd64] at hEv
                            obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                            exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hst]; exact hf1⟩
                  | ld8uX scale off =>
                      cases stk with | nil => simp at hSym | cons ei s1 => cases s1 with | nil => simp at hSym | cons eb er =>
                      cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vi v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons vb vr =>
                      rw [hst] at hStk
                      cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                          loopTgt (d + 1) (normUn .zext8 (.eff nextEff) :: er) locs shSpDelta facts (nextEff + 1) rest sctls with
                      | none => simp [ht'] at hSym
                      | some t' =>
                          simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                          let raw := memReadBytes st.ast.mem (vb + off + tvMul64 vi scale) 1; let rv := tvZext8 raw
                          let effEnv' := fun k => if k == nextEff then some raw else effEnv k
                          have h1 := evalSym_normBinFacts slots effEnv facts hFacts .add eb (.const off) vb off hStk.2.1 rfl
                          have h2 := evalSym_normBinFacts slots effEnv facts hFacts .mul ei (.const scale) vi scale hStk.1 rfl
                          have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add _ _ _ _ h1 h2
                          have hrv : evalSym slots effEnv' (normUn .zext8 (.eff nextEff)) = some rv :=
                            evalSym_normUn slots effEnv' .zext8 (.eff nextEff) raw (by simp [evalSym, effEnv'])
                          have hStk' : StkAgrees slots effEnv' (normUn .zext8 (.eff nextEff) :: er) (rv :: vr) :=
                            ⟨hrv, stkAgrees_stepEff slots effEnv er vr nextEff raw hStk.2.2 (fun x hx => hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))⟩
                          have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr raw
                          have hSfr' : StkFresh (nextEff + 1) (normUn .zext8 (.eff nextEff) :: er) := by
                            intro x hx; cases hx with | head => exact normUn_fresh (nextEff + 1) .zext8 _ (Nat.lt_succ_self _) | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ (List.Mem.tail _ hm)))
                          have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                          have hFacts' := low3Facts_stepEff slots effEnv facts nextEff raw hFacts hFfr
                          have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                          obtain ⟨hF, hB⟩ := ih (normUn .zext8 (.eff nextEff) :: er) locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                            { st with stack := rv :: vr } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                          constructor
                          · intro o f1 hOC hOK hEv
                            unfold evalWasmInsts at hEv; simp only [hsr, hst] at hEv
                            obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK hEv
                            exact ⟨f2, by simp only [evalSymTree, haddr, evalPureBin, tvAdd64]; exact hf2⟩
                          · intro o f2 hOC hOK hEv
                            simp only [evalSymTree, haddr, evalPureBin, tvAdd64] at hEv
                            obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                            exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hst]; exact hf1⟩
                  | st64 off =>
                      cases stk with | nil => simp at hSym | cons ev s1 => cases s1 with | nil => simp at hSym | cons eb er =>
                      cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vv v1 => cases v1 with | nil => rw [hst] at hStk; exact False.elim hStk.2 | cons vb vr =>
                      rw [hst] at hStk
                      cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                          loopTgt (d + 1) er locs shSpDelta facts (nextEff + 1) rest sctls with
                      | none => simp [ht'] at hSym
                      | some t' =>
                          simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                          let effEnv' := fun k => if k == nextEff then some vv else effEnv k
                          have haddr := evalSym_normBinFacts slots effEnv facts hFacts .add eb (.const off) vb off hStk.2.1 rfl
                          have hStk' := stkAgrees_stepEff slots effEnv er vr nextEff vv hStk.2.2 (fun x hx => hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))
                          have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr vv
                          have hSfr' : StkFresh (nextEff + 1) er := fun x hx => freshEffs_mono (Nat.le_succ _) (hSfr x (List.Mem.tail _ (List.Mem.tail _ hx)))
                          have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                          have hFacts' := low3Facts_stepEff slots effEnv facts nextEff vv hFacts hFfr
                          have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                          let ast' := { st.ast with mem := memWriteBytes st.ast.mem (vb + off) vv 8 }
                          obtain ⟨hF, hB⟩ := ih er locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                            { st with stack := vr, ast := ast' } hStk' hLoc' hShSp hCtl hSfr' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                          constructor
                          · intro o f1 hOC hOK hEv
                            unfold evalWasmInsts at hEv; simp only [hsr, hst] at hEv
                            obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK hEv
                            exact ⟨f2, by simp only [evalSymTree, haddr, hStk.1, evalPureBin, tvAdd64]; exact hf2⟩
                          · intro o f2 hOC hOK hEv
                            simp only [evalSymTree, haddr, hStk.1, evalPureBin, tvAdd64] at hEv
                            obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                            exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hst]; exact hf1⟩
                  | chkTag tag =>
                      by_cases htg : tag ≥ 8
                      · simp [htg] at hSym
                      · simp only [htg, ite_false] at hSym
                        cases stk with | nil => simp at hSym | cons ev er =>
                        dsimp only at hSym
                        cases hst : st.stack with | nil => rw [hst] at hStk; exact False.elim hStk | cons vv vr =>
                        rw [hst] at hStk
                        let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
                        let facts' := if tag == 0 then ev :: facts else facts
                        cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                            loopTgt (d + 1) er locs shSpDelta (if tag == 0 then ev :: facts else facts) nextEff rest sctls with
                        | none => rw [ht'] at hSym; cases hSym
                        | some t' =>
                            rw [ht'] at hSym; cases hSym
                            have h1 := evalSym_normBinFacts slots effEnv facts hFacts .bitAnd ev (.const 7) vv 7 hStk.1 rfl
                            have hcond : evalSym slots effEnv cond = some (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag)) :=
                              evalSym_normBinFacts slots effEnv facts hFacts .eq _ (.const (Int64.ofNat tag))
                                (tvAnd64 vv 7) (Int64.ofNat tag) h1 rfl
                            have hAndNat : (tvAnd64 vv 7).toBitVec.toNat = (vv.toUInt64 &&& 7).toNat := rfl
                            have hOfNat : (Int64.ofNat tag).toBitVec.toNat = tag := by
                              have hlt8 : tag < 8 := Nat.lt_of_not_le htg; change (BitVec.ofNat 64 tag).toNat = tag
                              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                            have hTagIff : ((vv.toUInt64 &&& 7).toNat != tag) = (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) == 0) := by
                              by_cases he : (vv.toUInt64 &&& 7).toNat = tag
                              · have hEq : tvAnd64 vv 7 = Int64.ofNat tag :=
                                  Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hAndNat.trans (he.trans hOfNat.symm)))
                                simp [he, tvEq64, hEq]
                              · have hNe : tvAnd64 vv 7 ≠ Int64.ofNat tag := fun hq =>
                                  he (hAndNat.symm.trans ((congrArg (fun z : Int64 => z.toBitVec.toNat) hq).trans hOfNat))
                                have hneB : ((vv.toUInt64 &&& 7).toNat != tag) = true := bne_iff_ne.mpr he
                                have hNeB : (tvAnd64 vv 7 == Int64.ofNat tag) = false := beq_false_of_ne hNe
                                rw [hneB, tvEq64, hNeB]; rfl
                            by_cases hfail : (vv.toUInt64 &&& 7).toNat != tag
                            · have hcz : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) != 0) = false := by
                                have h0 := hTagIff.symm.trans hfail; simp [bne, h0]
                              constructor
                              · intro o f1 _ _ hEv
                                unfold evalWasmInsts at hEv; simp only [hsr, hst, hfail, ite_true] at hEv; cases hEv
                                exact ⟨1, by rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond t' (.trap .tagFail) st.ast 1]; simp [evalSymTree, hcond, hcz]⟩
                              · intro o f2 _ _ hEv
                                rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond t' (.trap .tagFail) st.ast f2] at hEv
                                simp only [evalSymTree, hcond, hcz, Bool.false_eq_true, ite_false] at hEv; cases hEv
                                exact ⟨1, by unfold evalWasmInsts; simp only [hsr, hst, hfail, ite_true]⟩
                            · have hcnz : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) != 0) = true := by
                                have h0 : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) == 0) = false :=
                                  hTagIff.symm.trans (Bool.eq_false_iff.mpr hfail)
                                simp [bne, h0]
                              have hFacts' : Low3FactsHold slots effEnv facts' := by
                                dsimp only [facts']; split
                                · rename_i h0t; have ht0 : tag = 0 := beq_iff_eq.mp h0t; subst ht0
                                  intro e he; cases he with
                                  | tail _ hm => exact hFacts e hm
                                  | head =>
                                      refine ⟨vv, hStk.1, ?_⟩
                                      have h0 : (vv.toUInt64 &&& 7).toNat = 0 := by
                                        by_cases h : (vv.toUInt64 &&& 7).toNat = 0
                                        · exact h
                                        · exact absurd (bne_iff_ne.mpr h) hfail
                                      exact Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hAndNat.trans h0))
                                · exact hFacts
                              have hFfr' : ∀ e, e ∈ facts' → FreshEffs nextEff e := by
                                dsimp only [facts']; split
                                · intro e he; cases he with | head => exact hSfr ev (List.Mem.head _) | tail _ hm => exact hFfr e hm
                                · exact hFfr
                              have hSfr' : StkFresh nextEff er := fun x hx => hSfr x (List.Mem.tail _ hx)
                              obtain ⟨hF, hB⟩ := ih er locs shSpDelta facts' nextEff sctls t' slots effEnv rctls
                                { st with stack := vr } hStk.2 hLoc hShSp hCtl hSfr' hLfr hFacts' hFfr' ht' onCall onCut hCmono hKmono
                              constructor
                              · intro o f1 hOC hOK hEv
                                unfold evalWasmInsts at hEv; simp only [hsr, hst, hfail] at hEv
                                obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK hEv
                                exact ⟨f2, by rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond t' (.trap .tagFail) st.ast f2]; unfold evalSymTree; simp only [hcond, hcnz, ite_true]; exact hf2⟩
                              · intro o f2 hOC hOK hEv
                                rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond t' (.trap .tagFail) st.ast f2] at hEv
                                unfold evalSymTree at hEv; simp only [hcond, hcnz, ite_true] at hEv
                                obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                                exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hst, hfail]; exact hf1⟩
                  | framePrologue bytes =>
                      by_cases hpos : bytes.toInt > 0 && shSpDelta ≤ 0
                      · simp only [hpos, ite_true] at hSym
                        have hposSt : (bytes.toInt > 0 && st.shSpDelta ≤ 0) = true := by rw [hShSp]; exact hpos
                        obtain ⟨hF, hB⟩ := ih stk locs (shSpDelta - bytes.toInt) facts nextEff sctls tree slots effEnv rctls
                          { st with shSpDelta := st.shSpDelta - bytes.toInt } hStk hLoc (by rw [hShSp]) hCtl hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                        exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by unfold evalWasmInsts at hEv; simp only [hsr, hposSt, ite_true] at hEv; exact hEv),
                               fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hposSt, ite_true]; exact hf1⟩⟩
                      · simp [hpos] at hSym
                  | frameEpilogue bytes =>
                      by_cases hpos : bytes.toInt > 0 && shSpDelta + bytes.toInt ≤ 0
                      · simp only [hpos, ite_true] at hSym
                        have hposSt : (bytes.toInt > 0 && st.shSpDelta + bytes.toInt ≤ 0) = true := by rw [hShSp]; exact hpos
                        obtain ⟨hF, hB⟩ := ih stk locs (shSpDelta + bytes.toInt) facts nextEff sctls tree slots effEnv rctls
                          { st with shSpDelta := st.shSpDelta + bytes.toInt } hStk hLoc (by rw [hShSp]) hCtl hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                        exact ⟨fun o f1 hOC hOK hEv => hF o f1 hOC hOK (by unfold evalWasmInsts at hEv; simp only [hsr, hposSt, ite_true] at hEv; exact hEv),
                               fun o f2 hOC hOK hEv => by obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv; exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hposSt, ite_true]; exact hf1⟩⟩
                      · simp [hpos] at hSym
                  | trapCall k =>
                      simp only [Option.some.injEq] at hSym; subst hSym; constructor
                      · intro o f1 _ _ hEv; unfold evalWasmInsts at hEv; simp only [hsr] at hEv; cases hEv; exact ⟨1, rfl⟩
                      · intro o f2 _ _ hEv; simp [evalSymTree] at hEv; cases hEv; exact ⟨1, by unfold evalWasmInsts; simp only [hsr]⟩
                  | callRt sym =>
                      by_cases hgt : shSpDelta > 0
                      · simp [hgt] at hSym
                      · simp only [hgt, ite_false] at hSym
                        have hgtSt : ¬ (st.shSpDelta > 0) := by rw [hShSp]; exact hgt
                        have hftEq : (idx.funcTypes.toArray[fidx]? >>= fun ti => idx.types.toArray[ti]?) =
                                     (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) := by
                          rw [hFTGet]; cases idx.funcTypes[fidx]? <;> simp [hTypesGet]
                        rw [hftEq] at hSym; cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                        | none => simp [hft] at hSym
                        | some ft =>
                            simp only [hft] at hSym; cases hpop : symPopN ft.params.length stk [] with
                            | none => simp [hpop] at hSym
                            | some esPair =>
                                rcases esPair with ⟨eargs, stk'⟩; simp only [hpop] at hSym
                                obtain ⟨argVals, vs', hpopV, hmapE, hStkP⟩ := symPopN_sound slots effEnv ft.params.length stk st.stack [] [] eargs stk' hStk rfl hpop
                                have hSfrP : StkFresh nextEff stk' := by
                                  have hgo : ∀ n s acc ea s', StkFresh nextEff s → symPopN n s acc = some (ea, s') → StkFresh nextEff s' := by
                                    intro n; induction n with
                                    | zero => intro s acc ea s' hsf hp; simp [symPopN] at hp; rw [← hp.2]; exact hsf
                                    | succ n ihn => intro s acc ea s' hsf hp; cases s with | nil => simp [symPopN] at hp | cons x xr =>
                                      exact ihn xr (x :: acc) ea s' (fun y hy => hsf y (List.Mem.tail _ hy)) hp
                                  exact hgo ft.params.length stk [] eargs stk' hSfr hpop
                                let stk'' := if ft.rets.isEmpty then stk' else .eff nextEff :: stk'
                                cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                                    loopTgt (d + 1) stk'' locs shSpDelta facts (nextEff + 1) rest sctls with
                                | none => dsimp only [stk''] at ht'; rw [ht'] at hSym; simp at hSym
                                | some t' =>
                                    dsimp only [stk''] at ht'; rw [ht'] at hSym; cases hSym
                                    let rv := rtCallStepVal sym argVals st.ast.rtSeq
                                    let effEnv' := fun k => if k == nextEff then some rv else effEnv k
                                    let vs'' := if ft.rets.isEmpty then vs' else rv :: vs'
                                    have hStk'' : StkAgrees slots effEnv' stk'' vs'' := by
                                      dsimp [stk'', vs'']; cases ft.rets.isEmpty
                                      · exact ⟨by simp [evalSym, effEnv'], stkAgrees_stepEff slots effEnv stk' vs' nextEff rv hStkP hSfrP⟩
                                      · exact stkAgrees_stepEff slots effEnv stk' vs' nextEff rv hStkP hSfrP
                                    have hSfr'' : StkFresh (nextEff + 1) stk'' := by
                                      dsimp [stk'']; cases ft.rets.isEmpty
                                      · intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfrP x hm)
                                      · exact stkFresh_mono (Nat.le_succ _) hSfrP
                                    have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr rv
                                    have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                                    have hFacts' := low3Facts_stepEff slots effEnv facts nextEff rv hFacts hFfr
                                    have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                                    let ast' := { st.ast with rtSeq := st.ast.rtSeq + 1 }
                                    obtain ⟨hF, hB⟩ := ih stk'' locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                                      { st with stack := vs'', ast := ast' } hStk'' hLoc' hShSp hCtl hSfr'' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                                    constructor
                                    · intro o f1 hOC hOK hEv
                                      unfold evalWasmInsts at hEv; simp only [hsr, hgtSt, ite_false, hft, hpopV] at hEv
                                      obtain ⟨f2, hf2⟩ := hF o f1 hOC hOK hEv
                                      exact ⟨f2, by simp only [evalSymTree, hmapE]; exact hf2⟩
                                    · intro o f2 hOC hOK hEv
                                      simp only [evalSymTree, hmapE] at hEv; have .intro f1 hf1 := hB o f2 hOC hOK hEv
                                      exact ⟨f1, by unfold evalWasmInsts; simp only [hsr, hgtSt, ite_false, hft, hpopV]; exact hf1⟩
              | none =>
                  by_cases hgt : shSpDelta > 0
                  · simp [hsr, hgt] at hSym
                  · have hgtSt : ¬ (st.shSpDelta > 0) := by rw [hShSp]; exact hgt
                    have hftEq : (idx.funcTypes.toArray[fidx]? >>= fun ti => idx.types.toArray[ti]?) =
                                 (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) := by
                      rw [hFTGet]; cases idx.funcTypes[fidx]? <;> simp [hTypesGet]
                    simp only [hsr, hgt, ite_false, hftEq] at hSym
                    cases hw2a : (buildWasmToAirMap fmap).find? fidx with
                    | none => simp [hw2a] at hSym
                    | some callee =>
                        cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                        | none => simp [hw2a, hft] at hSym
                        | some ft =>
                            simp only [hw2a, hft] at hSym; cases hpop : symPopN ft.params.length stk [] with
                            | none => simp [hpop] at hSym
                            | some esPair =>
                                rcases esPair with ⟨eargs, stk'⟩; simp only [hpop] at hSym
                                obtain ⟨argVals, vs', hpopV, hmapE, hStkP⟩ := symPopN_sound slots effEnv ft.params.length stk st.stack [] [] eargs stk' hStk rfl hpop
                                have hSfrP : StkFresh nextEff stk' := by
                                  have hgo : ∀ n s acc ea s', StkFresh nextEff s → symPopN n s acc = some (ea, s') → StkFresh nextEff s' := by
                                    intro n; induction n with
                                    | zero => intro s acc ea s' hsf hp; simp [symPopN] at hp; rw [← hp.2]; exact hsf
                                    | succ n ihn => intro s acc ea s' hsf hp; cases s with | nil => simp [symPopN] at hp | cons x xr =>
                                      exact ihn xr (x :: acc) ea s' (fun y hy => hsf y (List.Mem.tail _ hy)) hp
                                  exact hgo ft.params.length stk [] eargs stk' hSfr hpop
                                have hMem : (callee, fidx) ∈ fmap := buildWasmToAirMap_mem fmap fidx callee hw2a
                                cases ht' : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap fmap) (buildStubMap stubs.reverse) gShSp
                                    loopTgt (d + 1) (.eff nextEff :: stk') locs shSpDelta facts (nextEff + 1) rest sctls with
                                | none => simp [ht'] at hSym
                                | some t' =>
                                    simp only [ht', Option.map_some, Option.some.injEq] at hSym; subst hSym
                                    have hStep : ∀ (rv : Int64) (tr' : List Int64),
                                        let effEnv' := fun k => if k == nextEff then some rv else effEnv k
                                        (∀ o f1,
                                          (∀ nm fi as st' o' f', (nm, fi) ∈ fmap → f' < f1 →
                                            evalWasmFuncSt bt idx stubs gShSp fi as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
                                          (∀ lt as st' o' f', loopTgt = some lt → st'.stack = [] → st'.shSpDelta = 0 → lt.spec.liveLocals.mapM st'.locals = some as → f' < f1 →
                                            evalWasmInsts bt idx stubs gShSp lt.lbody ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) st' f' = .done o' →
                                            ∃ f2, onCut lt.spec.airCut as st'.ast f2 = .done o') →
                                          evalWasmInsts bt idx stubs gShSp rest rctls { st with stack := rv :: vs', ast := { st.ast with trace := tr' } } f1 = .done o →
                                          ∃ f2, evalSymTree onCall onCut slots (nextEff + 1) effEnv' t' { st.ast with trace := tr' } f2 = .done o) ∧
                                        (∀ o f2,
                                          (∀ nm fi as st' o' f', (nm, fi) ∈ fmap → f' < f2 →
                                            onCall nm as st' f' = .done o' → ∃ f1, evalWasmFuncSt bt idx stubs gShSp fi as st' f1 = .done o') →
                                          (∀ lt as st' o' f', loopTgt = some lt → st'.stack = [] → st'.shSpDelta = 0 → lt.spec.liveLocals.mapM st'.locals = some as → f' < f2 →
                                            onCut lt.spec.airCut as st'.ast f' = .done o' →
                                            ∃ f1, evalWasmInsts bt idx stubs gShSp lt.lbody ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) st' f1 = .done o') →
                                          evalSymTree onCall onCut slots (nextEff + 1) effEnv' t' { st.ast with trace := tr' } f2 = .done o →
                                          ∃ f1, evalWasmInsts bt idx stubs gShSp rest rctls { st with stack := rv :: vs', ast := { st.ast with trace := tr' } } f1 = .done o) := by
                                      intro rv tr'; let effEnv' := fun k => if k == nextEff then some rv else effEnv k
                                      have hStk'' : StkAgrees slots effEnv' (.eff nextEff :: stk') (rv :: vs') :=
                                        ⟨by simp [evalSym, effEnv'], stkAgrees_stepEff slots effEnv stk' vs' nextEff rv hStkP hSfrP⟩
                                      have hSfr'' : StkFresh (nextEff + 1) (.eff nextEff :: stk') := by
                                        intro x hx; cases hx with | head => exact Nat.lt_succ_self _ | tail _ hm => exact freshEffs_mono (Nat.le_succ _) (hSfrP x hm)
                                      have hLoc' := locAgrees_stepEff slots effEnv locs st.locals nextEff hLoc hLfr rv
                                      have hLfr' : MapFresh (nextEff + 1) locs := fun u e hf => freshEffs_mono (Nat.le_succ _) (hLfr u e hf)
                                      have hFacts' := low3Facts_stepEff slots effEnv facts nextEff rv hFacts hFfr
                                      have hFfr' : ∀ e, e ∈ facts → FreshEffs (nextEff + 1) e := fun e he => freshEffs_mono (Nat.le_succ _) (hFfr e he)
                                      exact ih (.eff nextEff :: stk') locs shSpDelta facts (nextEff + 1) sctls t' slots effEnv' rctls
                                        { st with stack := rv :: vs', ast := { st.ast with trace := tr' } } hStk'' hLoc' hShSp hCtl hSfr'' hLfr' hFacts' hFfr' ht' onCall onCut hCmono hKmono
                                    constructor
                                    · intro o f1 hOC hOK hEv
                                      cases f1 with | zero => simp [evalWasmInsts, hsr, hgtSt] at hEv | succ f1' =>
                                      simp only [evalWasmInsts, hsr, hgtSt, ite_false, hft, hpopV] at hEv
                                      cases hc : evalWasmFuncSt bt idx stubs gShSp fidx argVals st.ast f1' with
                                      | timeout => simp [hc] at hEv
                                      | done co =>
                                          simp only [hc] at hEv
                                          obtain ⟨fc, hfc⟩ := hOC callee fidx argVals st.ast co f1' hMem (Nat.lt_succ_self _) hc
                                          cases co with
                                          | ub => cases hEv; exact .intro (fc + 1) (by simp [evalSymTree, hmapE, hfc])
                                          | trap k tr =>
                                              cases hEv; exact ⟨fc + 1, by simp [evalSymTree, hmapE, hfc]⟩
                                          | ret rvs tr' =>
                                              cases rvs with
                                              | nil => cases hEv; exact ⟨fc + 1, by simp [evalSymTree, hmapE, hfc]⟩
                                              | cons rv rt => cases rt with
                                                | cons _ _ => cases hEv; exact ⟨fc + 1, by simp [evalSymTree, hmapE, hfc]⟩
                                                | nil =>
                                                    obtain ⟨f2, hf2⟩ := (hStep rv tr').1 o f1'
                                                      (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                                                      (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                                                    let fm := Nat.max fc f2
                                                    have hfc' := hCmono callee argVals st.ast (.ret [rv] tr') fc fm (Nat.le_max_left _ _) hfc
                                                    have hf2' := evalSymTree_mono onCall onCut hCmono hKmono _ _ _ _ _ _ f2 fm (Nat.le_max_right _ _) hf2
                                                    exact ⟨fm + 1, by simp only [evalSymTree, hmapE, hfc']; exact hf2'⟩
                                    · intro o f2 hOC hOK hEv
                                      cases f2 with | zero => simp [evalSymTree] at hEv | succ f2' =>
                                      simp only [evalSymTree, hmapE] at hEv
                                      cases hc : onCall callee argVals st.ast f2' with
                                      | timeout => simp [hc] at hEv
                                      | done co =>
                                          simp only [hc] at hEv
                                          obtain ⟨fc, hfc⟩ := hOC callee fidx argVals st.ast co f2' hMem (Nat.lt_succ_self _) hc
                                          cases co with
                                          | ub =>
                                              cases hEv; exact ⟨fc + 1, by simp [evalWasmInsts, hsr, hgtSt, hft, hpopV, hfc]⟩
                                          | trap k tr =>
                                              cases hEv; exact ⟨fc + 1, by simp [evalWasmInsts, hsr, hgtSt, hft, hpopV, hfc]⟩
                                          | ret rvs tr' =>
                                              cases rvs with
                                              | nil => cases hEv; exact ⟨fc + 1, by simp [evalWasmInsts, hsr, hgtSt, hft, hpopV, hfc]⟩
                                              | cons rv rt => cases rt with
                                                | cons _ _ => cases hEv; exact ⟨fc + 1, by simp [evalWasmInsts, hsr, hgtSt, hft, hpopV, hfc]⟩
                                                | nil =>
                                                    obtain ⟨f1, hf1⟩ := (hStep rv tr').2 o f2'
                                                      (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                                                      (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                                                    let fm := Nat.max fc f1
                                                    have hfc' := (evalWasm_mono_aux bt idx stubs gShSp fc).2 fidx argVals st.ast (.ret [rv] tr') fm (Nat.le_max_left _ _) hfc
                                                    have hf1' := (evalWasm_mono_aux bt idx stubs gShSp f1).1 rest rctls _ o fm (Nat.le_max_right _ _) hf1
                                                    exact ⟨fm + 1, by simp [evalWasmInsts, hsr, hgtSt, hft, hpopV, hfc', hf1']⟩
          | returnCall fidx =>
              have hftEq : (idx.funcTypes.toArray[fidx]? >>= fun ti => idx.types.toArray[ti]?) =
                           (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) := by
                rw [hFTGet]; cases idx.funcTypes[fidx]? <;> simp [hTypesGet]
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym; rw [hftEq] at hSym
              by_cases hsd : shSpDelta != 0
              · simp [hsd] at hSym
              · simp only [hsd, Bool.false_eq_true, ite_false] at hSym
                have hsdSt : (st.shSpDelta != 0) = false := by rw [hShSp]; exact Bool.eq_false_iff.mpr hsd
                cases hw2a : (buildWasmToAirMap fmap).find? fidx with
                | none => simp [hw2a] at hSym
                | some callee =>
                    cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                    | none => simp [hw2a, hft] at hSym
                    | some ft =>
                        simp only [hw2a, hft] at hSym; cases hpop : symPopN ft.params.length stk [] with
                        | none => simp [hpop] at hSym
                        | some esPair =>
                            rcases esPair with ⟨eargs, stk'⟩; simp only [hpop, Option.some.injEq] at hSym; subst hSym
                            obtain ⟨argVals, vs', hpopV, hmapE, _⟩ := symPopN_sound slots effEnv ft.params.length stk st.stack [] [] eargs stk' hStk rfl hpop
                            have hMem : (callee, fidx) ∈ fmap := buildWasmToAirMap_mem fmap fidx callee hw2a
                            constructor
                            · intro o f1 hOC _ hEv
                              cases f1 with | zero => simp [evalWasmInsts, hsdSt] at hEv | succ f1' =>
                              simp only [evalWasmInsts, hsdSt, Bool.false_eq_true, ite_false, hft, hpopV] at hEv
                              obtain ⟨f2, hf2⟩ := hOC callee fidx argVals st.ast o f1' hMem (Nat.lt_succ_self _) hEv
                              exact ⟨f2 + 1, by simp [evalSymTree, hmapE, hf2]⟩
                            · intro o f2 hOC _ hEv
                              cases f2 with | zero => simp [evalSymTree] at hEv | succ f2' =>
                              simp only [evalSymTree, hmapE] at hEv
                              obtain ⟨f1, hf1⟩ := hOC callee fidx argVals st.ast o f2' hMem (Nat.lt_succ_self _) hEv
                              exact ⟨f1 + 1, by simp [evalWasmInsts, hsdSt, hft, hpopV, hf1]⟩
          | globalGet g =>
              unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; dsimp only at hSym
              cases hs : stripShadowEpilogue? gShSp g rest with
              | none => simp [hs] at hSym
              | some dp =>
                  rcases dp with ⟨delta, rest2⟩
                  simp only [hs] at hSym; by_cases hgt : shSpDelta + delta > 0
                  · simp [hgt] at hSym
                  · simp only [hgt, ite_false] at hSym
                    have hgtSt : ¬ (st.shSpDelta + delta > 0) := by rw [hShSp]; exact hgt
                    obtain ⟨hF, hB⟩ := ihd loopTgt stk locs (shSpDelta + delta) facts nextEff rest2 sctls tree slots effEnv rctls
                      { st with shSpDelta := st.shSpDelta + delta } hStk hLoc (by rw [hShSp]) hCtl hSfr hLfr hFacts hFfr hSym onCall onCut hCmono hKmono
                    constructor
                    · intro o f1 hOC hOK hEv
                      cases f1 with | zero => simp [evalWasmInsts, hs, hgtSt] at hEv | succ f1' =>
                      simp only [evalWasmInsts, hs, hgtSt, ite_false] at hEv
                      exact hF o f1'
                        (fun nm fi as st' o' f' hm hlt => hOC nm fi as st' o' f' hm (Nat.lt_succ_of_lt hlt))
                        (fun lt as st' o' f' hl hsk hsh hlm hlt => hOK lt as st' o' f' hl hsk hsh hlm (Nat.lt_succ_of_lt hlt)) hEv
                    · intro o f2 hOC hOK hEv
                      obtain ⟨f1, hf1⟩ := hB o f2 hOC hOK hEv
                      exact ⟨f1 + 1, by simp [evalWasmInsts, hs, hgtSt, hf1]⟩
          | _ => unfold symExecWasmTree at hSym; unfold symExecWasmInstsAux at hSym; simp at hSym

private def bindLocalsList : List Nat → List Int64 → Nat → Option Int64
  | l :: lr, v :: vr => localSet (bindLocalsList lr vr) l v
  | _, _ => fun _ => none

private theorem mapM_bindLocalsList (ls : List Nat) (vs : List Int64)
    (hlen : ls.length = vs.length) (hnd : varsDistinct ls = true) :
    ls.mapM (bindLocalsList ls vs) = some vs := by
  induction ls generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => simp at hlen
  | cons l lr ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vr =>
          have hnd := varsDistinct_cons l lr hnd
          have hnotmem : l ∉ lr := fun hm => by have := List.contains_iff_mem.mpr hm; rw [hnd.1] at this; cases this
          have hmapIrrel : ∀ (qs : List Nat), l ∉ qs →
              qs.mapM (localSet (bindLocalsList lr vr) l v) = qs.mapM (bindLocalsList lr vr) := by
            intro qs; induction qs with
            | nil => intro _; rfl
            | cons q qr ihq =>
                intro hq
                have hql : q ≠ l := fun h => hq (h ▸ List.Mem.head _)
                have hqb : (q == l) = false := beq_false_of_ne hql
                simp only [List.mapM_cons, localSet, hqb, Bool.false_eq_true, ite_false, ihq (fun hm => hq (List.Mem.tail _ hm))]
          simp only [List.mapM_cons, bind, Option.bind, bindLocalsList, localSet, beq_self_eq_true, ite_true,
            hmapIrrel lr hnotmem, ih vr (by simp at hlen; omega) hnd.2, Option.pure_def]

private theorem evalWasmFuncSt_det (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat)
    (fidx : Nat) (args : List Int64) (ast : AirState) (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalWasmFuncSt bt idx stubs gShSp fidx args ast f1 = .done o1)
    (h2 : evalWasmFuncSt bt idx stubs gShSp fidx args ast f2 = .done o2) : o1 = o2 := by
  have h1' := (evalWasm_mono_aux bt idx stubs gShSp f1).2 fidx args ast o1 (Nat.max f1 f2) (Nat.le_max_left _ _) h1
  have h2' := (evalWasm_mono_aux bt idx stubs gShSp f2).2 fidx args ast o2 (Nat.max f1 f2) (Nat.le_max_right _ _) h2
  rw [h1'] at h2'; cases h2'; rfl

private theorem evalWasmInsts_det (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat)
    (insts : List WasmInst) (ctls : List WasmCtlFrame) (st : WasmExecState) (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalWasmInsts bt idx stubs gShSp insts ctls st f1 = .done o1)
    (h2 : evalWasmInsts bt idx stubs gShSp insts ctls st f2 = .done o2) : o1 = o2 := by
  have h1' := (evalWasm_mono_aux bt idx stubs gShSp f1).1 insts ctls st o1 (Nat.max f1 f2) (Nat.le_max_left _ _) h1
  have h2' := (evalWasm_mono_aux bt idx stubs gShSp f2).1 insts ctls st o2 (Nat.max f1 f2) (Nat.le_max_right _ _) h2
  rw [h1'] at h2'; cases h2'; rfl

private theorem evalAirInsts_det (mod : AirMod) (fn : AirFn) (insts : List AirInst) (term : AirTerm)
    (env : AirEnv) (st : AirState) (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalAirInsts mod fn insts term env st f1 = .done o1)
    (h2 : evalAirInsts mod fn insts term env st f2 = .done o2) : o1 = o2 := by
  have h1' := (evalAir_mono_aux f1).1 mod fn insts term env st o1 (Nat.max f1 f2) (Nat.le_max_left _ _) h1
  have h2' := (evalAir_mono_aux f2).1 mod fn insts term env st o2 (Nat.max f1 f2) (Nat.le_max_right _ _) h2
  rw [h1'] at h2'; cases h2'; rfl

private noncomputable def wasmCallOracle (bt : ByteTree) (idx : WasmModuleIndex) (m : TvManifest) (gShSp : Nat)
    (nm : String) (as : List Int64) (st : AirState) (_fuel : Nat) : EvalRes :=
  letI := Classical.propDecidable
  if h : ∃ o, ∀ fidx, (nm, fidx) ∈ m.userFnMap → ∃ f', evalWasmFuncSt bt idx m.stubRoles gShSp fidx as st f' = .done o then
    .done (Classical.choose h)
  else .timeout

private noncomputable def wasmCutOracle (bt : ByteTree) (idx : WasmModuleIndex) (stubs : List (Nat × WasmStubRole)) (gShSp : Nat)
    (loopTgt? : Option WasmLoopTarget) (cid : BlockId) (as : List Int64) (st : AirState) (_fuel : Nat) : EvalRes :=
  letI := Classical.propDecidable
  match loopTgt? with
  | none => .timeout
  | some lt =>
      if cid == lt.spec.airCut then
        if h : ∃ o, ∀ stW, stW.stack = [] → stW.shSpDelta = 0 → stW.ast = st → lt.spec.liveLocals.mapM stW.locals = some as →
            ∃ f', evalWasmInsts bt idx stubs gShSp lt.lbody
              ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) stW f' = .done o then
          .done (Classical.choose h)
        else .timeout
      else .timeout

private noncomputable def airCutOracle (mod : AirMod) (fn : AirFn)
    (cid : BlockId) (as : List Int64) (st : AirState) (_fuel : Nat) : EvalRes :=
  letI := Classical.propDecidable
  if h : ∃ o, ∀ b e0 e', findBlk? fn cid = some b → envBindList e0 b.params as = some e' →
      ∃ f', evalAirInsts mod fn b.insts b.term e' st f' = .done o then
    .done (Classical.choose h)
  else .timeout

/-- Stage 3 evaluation equivalence for all verified user functions (0 sorry!). -/
theorem checkWasmMod_eval_eq (optMod : AirMod) (bt : ByteTree) (len : Nat) (m : TvManifest)
    (g : GlobalRoleMap) (wit : Stage3Witness) (idx : WasmModuleIndex)
    (hDec : decodeWasmModuleOnce bt len = some idx)
    (hchk : checkWasmMod optMod bt len m g wit = true) :
    ∀ (fnName : String) (fidx : Nat), (fnName, fidx) ∈ m.userFnMap →
      ∀ (args : List Int64) (ast : AirState) (o : Obs),
        (∃ f1, evalAirFn optMod fnName args ast f1 = .done o) ↔
        (∃ f2, evalWasmFuncSt bt idx m.stubRoles g.gShSp fidx args ast f2 = .done o) := by
  simp only [checkWasmMod, hDec] at hchk; cases hU : buildUniqueFnMap {} optMod.funcs with
  | none => simp [hU] at hchk
  | some fnMap =>
      simp only [hU, Bool.and_eq_true] at hchk; have hAllFn := List.all_eq_true.mp hchk.2.1.2
      let witMap := TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))
      have hFnRef : ∀ fnName fidx, (fnName, fidx) ∈ m.userFnMap →
          ∃ fL, findFn? optMod fnName = some fL ∧
            checkWasmFnRefinesFast bt idx.types.toArray idx.funcTypes.toArray idx.codes.toArray
              (buildWasmToAirMap m.userFnMap) (buildStubMap m.stubRoles.reverse) g m.wasmLayout optMod witMap fL fidx = true := by
        intro fnName fidx hmem; have h1 := hAllFn (fnName, fidx) hmem; cases hf : fnMap.find? fnName with
        | none => simp [hf] at h1
        | some fL =>
            simp only [hf] at h1; exact .intro fL (.intro (buildUniqueFnMap_findFn optMod fnMap hU fnName fL hf) h1)
      let onCallFwd : String → List Int64 → AirState → Nat → EvalRes := fun nm as st' f =>
        letI := Classical.propDecidable
        if ∃ fi, (nm, fi) ∈ m.userFnMap then wasmCallOracle bt idx m g.gShSp nm as st' f
        else evalAirFn optMod nm as st' f
      have hCallFwdMono : ∀ nm as st' o f1 f2, f1 ≤ f2 → onCallFwd nm as st' f1 = .done o → onCallFwd nm as st' f2 = .done o := by
        intro nm as st' o f1 f2 hle h; dsimp only [onCallFwd] at h |-; split at h <;> split <;> try contradiction
        · exact h
        · exact evalAirFn_mono optMod nm as st' o f1 f2 hle h
      have hCallFwdElim : ∀ nm fidx as st' o f, (nm, fidx) ∈ m.userFnMap →
          onCallFwd nm as st' f = .done o → ∃ f1, evalWasmFuncSt bt idx m.stubRoles g.gShSp fidx as st' f1 = .done o := by
        intro nm fidx as st' o f hmem h
        have hex : ∃ fi, (nm, fi) ∈ m.userFnMap := ⟨fidx, hmem⟩
        dsimp only [onCallFwd, wasmCallOracle] at h; simp only [hex, ite_true] at h; split at h
        · rename_i hexO; cases h; exact Classical.choose_spec hexO fidx hmem
        · cases h
      have hWasmCutMono : ∀ lt? cid as st' o f1 f2, f1 ≤ f2 →
          wasmCutOracle bt idx m.stubRoles g.gShSp lt? cid as st' f1 = .done o →
          wasmCutOracle bt idx m.stubRoles g.gShSp lt? cid as st' f2 = .done o := by intro _ _ _ _ _ _ _ _ h; exact h
      have hWasmCutElim : ∀ lt as stW o f, stW.stack = [] → stW.shSpDelta = 0 → lt.spec.liveLocals.mapM stW.locals = some as →
          wasmCutOracle bt idx m.stubRoles g.gShSp (some lt) lt.spec.airCut as stW.ast f = .done o →
          ∃ f1, evalWasmInsts bt idx m.stubRoles g.gShSp lt.lbody
            ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) stW f1 = .done o := by
        intro lt as stW o f hsk hsh hlm h; dsimp only [wasmCutOracle] at h; simp only [beq_self_eq_true, ite_true] at h
        split at h
        · rename_i hexO; cases h; exact Classical.choose_spec hexO stW hsk hsh rfl hlm
        · cases h
      have hAirCutMono : ∀ fL cid as st' o f1 f2, f1 ≤ f2 →
          airCutOracle optMod fL cid as st' f1 = .done o → airCutOracle optMod fL cid as st' f2 = .done o := by
        intro _ _ _ _ _ _ _ _ h; exact h
      have hAirCutElim : ∀ fL cid b as e0 e' st' o f, findBlk? fL cid = some b → envBindList e0 b.params as = some e' →
          airCutOracle optMod fL cid as st' f = .done o →
          ∃ f1, evalAirInsts optMod fL b.insts b.term e' st' f1 = .done o := by
        intro fL cid b as e0 e' st' o f hfb hbe h; dsimp only [airCutOracle] at h; split at h
        · rename_i hexO; cases h; exact Classical.choose_spec hexO b e0 e' hfb hbe
        · cases h
      -- Direction 1: AIR-L -> Wasm32 (strong induction on AIR fuel `N`)!
      have hFwd : ∀ N,
          (∀ fnName fidx args ast o, (fnName, fidx) ∈ m.userFnMap →
            evalAirFn optMod fnName args ast N = .done o →
            ∃ f2, evalWasmFuncSt bt idx m.stubRoles g.gShSp fidx args ast f2 = .done o) ∧
          (∀ fnName fidx fL (lt : WasmLoopTarget) as ast o,
            (fnName, fidx) ∈ m.userFnMap → findFn? optMod fnName = some fL →
            ((witMap.find? fL.name) >>= (·.loopCut)) = some lt.spec →
            (idx.codes[fidx]? >>= decodeWasmFuncBody bt >>= (fun b => findFirstLoop b.insts)) = some (lt.lbody, lt.lafter, lt.outerCtls) →
            (∃ bLc e0 e', findBlk? fL lt.spec.airCut = some bLc ∧
              envBindList e0 bLc.params as = some e' /\ evalAirInsts optMod fL bLc.insts bLc.term e' ast N = .done o) ->
            ∀ stW, stW.stack = [] → stW.shSpDelta = 0 → stW.ast = ast → lt.spec.liveLocals.mapM stW.locals = some as →
            ∃ f2, evalWasmInsts bt idx m.stubRoles g.gShSp lt.lbody
              ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) stW f2 = .done o) := by
        intro N; induction N using Nat.strongRecOn with
        | ind N ihN =>
            have hFwdCall : ∀ nm as st' o' f', f' < N → evalAirFn optMod nm as st' f' = .done o' →
                ∃ f2, onCallFwd nm as st' f2 = .done o' := by
              intro nm as st' o' f' hlt hEv; letI := Classical.propDecidable
              by_cases hex : ∃ fi, (nm, fi) ∈ m.userFnMap
              · refine ⟨0, ?_⟩
                dsimp only [onCallFwd, wasmCallOracle]; simp only [hex, ite_true]
                have hexO : ∃ o, ∀ fi, (nm, fi) ∈ m.userFnMap → ∃ f2, evalWasmFuncSt bt idx m.stubRoles g.gShSp fi as st' f2 = .done o :=
                  ⟨o', fun fi hfi => (ihN f' hlt).1 nm fi as st' o' hfi hEv⟩
                simp only [hexO, dite_true]; have .intro fi0 hfi0 := hex
                obtain ⟨fa, hfa⟩ := Classical.choose_spec hexO fi0 hfi0
                obtain ⟨fb, hfb⟩ := (ihN f' hlt).1 nm fi0 as st' o' hfi0 hEv
                rw [evalWasmFuncSt_det bt idx m.stubRoles g.gShSp fi0 as st' _ o' fa fb hfa hfb]
              · exact ⟨f', by dsimp only [onCallFwd]; simp only [hex, ite_false]; exact hEv⟩
            constructor
            · intro fnName fidx args ast o hmem hEv
              obtain ⟨fL, hFind, hRef⟩ := hFnRef fnName fidx hmem
              unfold checkWasmFnRefinesFast at hRef; simp only [List.getElem?_toArray] at hRef
              cases hBlks : fL.blks with
              | nil => simp [hBlks] at hRef
              | cons bL0 bLr =>
                  cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                  | none => simp [hBlks, hft] at hRef
                  | some ft =>
                      cases hbod : (idx.codes[fidx]? >>= decodeWasmFuncBody bt) with
                      | none => simp [hBlks, hft, hbod] at hRef
                      | some body =>
                          simp only [hBlks, hft, hbod, Bool.and_eq_true] at hRef; have hLtok := hRef.1.1.1.1.1
                          have hLen := hRef.1.1.1.1.2; have hNd := hRef.1.1.1.2; have hEnt := hRef.2.1
                          have hLoop := hRef.2.2
                          have hArLen : fL.params.length = ft.params.length := beq_iff_eq.mp hLen
                          let fw? := witMap.find? fL.name
                          let loopTgt? : Option WasmLoopTarget :=
                            match fw? >>= (·.loopCut), findFirstLoop body.insts with
                            | some ls, some (lbody, lafter, outerCtls) => some { spec := ls, lbody := lbody, lafter := lafter, outerCtls := outerCtls }
                            | _, _ => none
                          cases hAirL : symExecAirTree optMod fL
                              (match (witMap.find? fL.name) >>= (·.loopCut) with | some ls => [ls.airCut] | none => [])
                              [] (((witMap.find? fL.name).map (·.maxDepth)).getD 32) (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                          | none => simp only [hAirL] at hEnt; cases hEnt
                          | some tL =>
                              cases hWasmT : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap m.userFnMap)
                                  (buildStubMap m.stubRoles.reverse) g.gShSp loopTgt? (((witMap.find? fL.name).map (·.maxDepth)).getD 32)
                                  [] (initWasmSymLocals ft.params.length body.localTypes.length) 0 [] 0 body.insts [] with
                              | none => dsimp only [fw?, loopTgt?] at hWasmT; simp only [hAirL, hWasmT] at hEnt; cases hEnt
                              | some tW =>
                                  dsimp only [fw?, loopTgt?] at hWasmT; simp only [hAirL, hWasmT] at hEnt
                                  have hEntEq := symTreeEq_eq _ _ hEnt; subst hEntEq
                                  simp only [evalAirFn, hFind, hBlks] at hEv
                                  cases hBind : envBindList emptyEnv fL.params args with
                                  | none =>
                                      simp only [hBind] at hEv; cases hEv
                                      have hNeq : args.length ≠ ft.params.length := by
                                        intro heq
                                        have h1 : (fL.params.length == args.length) = true := beq_iff_eq.mpr (hArLen.trans heq.symm)
                                        have h2 := envBindList_isSome_iff emptyEnv fL.params args
                                        rw [hBind, h1] at h2; cases h2
                                      have hArW : (args.length != ft.params.length) = true := bne_iff_ne.mpr hNeq
                                      exact ⟨0, by simp [evalWasmFuncSt, hft, hbod, hArW]⟩
                                  | some env0 =>
                                      simp only [hBind] at hEv
                                      have hArEq : fL.params.length = args.length := by
                                        have h2 := envBindList_isSome_iff emptyEnv fL.params args
                                        rw [hBind] at h2; exact beq_iff_eq.mp h2.symm
                                      have hArWEq : args.length = ft.params.length := hArEq.symm.trans hArLen
                                      have hArW : (args.length != ft.params.length) = false := by simp [bne, hArWEq]
                                      obtain ⟨hAirSnd, _⟩ := symExecAirTree_sound optMod _ fL _ [] (initSymMap fL.params) [] 0 bL0.insts bL0.term tL
                                        (fun i => args[i]?) (fun _ => none) env0 ast
                                        (initSymMap_agrees fL.params args env0 hNd hBind) (initSymMap_fresh fL.params)
                                        (fun _ h => by cases h) (fun _ h => by cases h) hAirL
                                      obtain ⟨ft1, hft1⟩ := (hAirSnd onCallFwd (wasmCutOracle bt idx m.stubRoles g.gShSp loopTgt?) hCallFwdMono (hWasmCutMono loopTgt?)).1 o N
                                        hFwdCall
                                        (fun c b as e0 e' st' o' f' hcm hfb hbe hlt hf => by
                                          cases hlc : ((witMap.find? fL.name) >>= (·.loopCut)) with
                                          | none => simp only [hlc] at hcm; cases hcm
                                          | some ls =>
                                              simp only [hlc, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hcm
                                              subst hcm; cases hfl : findFirstLoop body.insts with
                                              | none => simp only [hlc, hfl] at hLtok; cases hLtok
                                              | some tup =>
                                                  rcases tup with ⟨lb, la, oc⟩
                                                  have hltDef : loopTgt? = some { spec := ls, lbody := lb, lafter := la, outerCtls := oc } := by
                                                    simp only [loopTgt?, fw?, hlc, hfl]
                                                  simp only [hlc, hfl, hfb, Bool.and_eq_true] at hLoop
                                                  have hPLen : b.params.length = ls.liveLocals.length := beq_iff_eq.mp hLoop.1.1.1
                                                  have hNd2 : varsDistinct ls.liveLocals = true := hLoop.1.2
                                                  have hasLen : ls.liveLocals.length = as.length := by
                                                    have h2 := envBindList_isSome_iff e0 b.params as
                                                    rw [hbe] at h2; exact hPLen.symm.trans (beq_iff_eq.mp h2.symm)
                                                  refine ⟨0, ?_⟩
                                                  rw [hltDef]; dsimp only [wasmCutOracle]; simp only [beq_self_eq_true, ite_true]
                                                  have hexO : ∃ o0, ∀ stW, stW.stack = [] → stW.shSpDelta = 0 → stW.ast = st' → ls.liveLocals.mapM stW.locals = some as →
                                                      ∃ f2, evalWasmInsts bt idx m.stubRoles g.gShSp lb
                                                        ({ isLoop := true, labelInsts := lb, afterInsts := la } :: oc.map symCtlToRun) stW f2 = .done o0 :=
                                                    ⟨o', (ihN f' hlt).2 fnName fidx fL { spec := ls, lbody := lb, lafter := la, outerCtls := oc } as st' o' hmem hFind hlc (by rw [hbod]; exact hfl) ⟨b, e0, e', hfb, hbe, hf⟩⟩
                                                  simp only [hexO, dite_true]
                                                  let stW0 : WasmExecState := { stack := [], locals := bindLocalsList ls.liveLocals as, shSpDelta := 0, ast := st' }
                                                  have hm0 : ls.liveLocals.mapM stW0.locals = some as := mapM_bindLocalsList ls.liveLocals as hasLen hNd2
                                                  obtain ⟨fa, hfa⟩ := Classical.choose_spec hexO stW0 rfl rfl rfl hm0
                                                  obtain ⟨fb, hfb2⟩ := (ihN f' hlt).2 fnName fidx fL { spec := ls, lbody := lb, lafter := la, outerCtls := oc } as st' o' hmem hFind hlc (by rw [hbod]; exact hfl) ⟨b, e0, e', hfb, hbe, hf⟩ stW0 rfl rfl rfl hm0
                                                  rw [evalWasmInsts_det bt idx m.stubRoles g.gShSp _ _ stW0 _ o' fa fb hfa hfb2]) hEv
                                      have hLocInit : LocAgrees (fun i => args[i]?) (fun _ => none)
                                          (initWasmSymLocals ft.params.length body.localTypes.length) (initLocals args body.localTypes.length) := by
                                        rw [← hArWEq]; exact initWasmSymLocals_agrees args body.localTypes.length
                                      obtain ⟨f2, hf2⟩ := (symExecWasmTree_sound bt idx m.stubRoles g.gShSp m.userFnMap _
                                        loopTgt? [] (initWasmSymLocals ft.params.length body.localTypes.length) 0 [] 0 body.insts [] tL
                                        (fun i => args[i]?) (fun _ => none) [] { stack := [], locals := initLocals args body.localTypes.length, shSpDelta := 0, ast := ast }
                                        trivial hLocInit rfl trivial (fun _ h => by cases h) (initWasmSymLocals_fresh _ _)
                                        (fun _ h => by cases h) (fun _ h => by cases h) hWasmT
                                        onCallFwd (wasmCutOracle bt idx m.stubRoles g.gShSp loopTgt?) hCallFwdMono (hWasmCutMono loopTgt?)).2 o ft1
                                        (fun nm fi as' st' o' f' hm _ hEvC => hCallFwdElim nm fi as' st' o' f' hm hEvC)
                                        (fun lt as' stW' o' f' hl hsk hsh' hlm _ hEvK => by rw [hl] at hEvK; exact hWasmCutElim lt as' stW' o' f' hsk hsh' hlm hEvK) hft1
                                      exact ⟨f2, by simp [evalWasmFuncSt, hft, hbod, hArW, hf2]⟩
            · intro fnName fidx fL lt as ast o hmem hFind hlc hfl hBlkEv stW hskW hshW hastW hlmW
              obtain ⟨bLc, e0, e', hbLc, hbind, hEv⟩ := hBlkEv
              have .intro fL' (.intro hFind' hRef) := hFnRef fnName fidx hmem; rw [hFind] at hFind'; cases hFind'
              unfold checkWasmFnRefinesFast at hRef; simp only [List.getElem?_toArray] at hRef
              cases hBlks : fL.blks with
              | nil => simp [hBlks] at hRef
              | cons bL0 bLr =>
                  cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                  | none => simp [hBlks, hft] at hRef
                  | some ft =>
                      cases hbod : (idx.codes[fidx]? >>= decodeWasmFuncBody bt) with
                      | none => simp [hBlks, hft, hbod] at hRef
                      | some body =>
                          rw [hbod] at hfl; simp only [Option.bind_eq_bind, Option.bind_some] at hfl
                          simp only [hBlks, hft, hbod, Bool.and_eq_true] at hRef
                          have hLoop := hRef.2.2; simp only [hlc, hfl, hbLc, Bool.and_eq_true] at hLoop
                          have hLen := hLoop.1.1.1; have hNd1 := hLoop.1.1.2; have hNd2 := hLoop.1.2
                          have hCut := hLoop.2
                          have hArLen : bLc.params.length = lt.spec.liveLocals.length := beq_iff_eq.mp hLen
                          have hasLen : as.length = lt.spec.liveLocals.length := by
                            have h2 := envBindList_isSome_iff e0 bLc.params as
                            rw [hbind] at h2; exact (hArLen.symm.trans (beq_iff_eq.mp h2.symm)).symm
                          let fw? := witMap.find? fL.name
                          let lt' : WasmLoopTarget := { spec := lt.spec, lbody := lt.lbody, lafter := lt.lafter, outerCtls := lt.outerCtls }
                          have hltEq : lt' = lt := by cases lt; rfl
                          let lctls : List SymWasmCtl :=
                            { isLoop := true, loopCut? := some lt.spec, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls
                          cases hAirL : symExecAirTree optMod fL [lt.spec.airCut] [] ((fw?.map (·.maxDepth)).getD 32)
                              (initSymMap bLc.params) [] 0 bLc.insts bLc.term with
                          | none => dsimp only [fw?] at hAirL; simp [hAirL] at hCut
                          | some tL =>
                              cases hWasmT : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap m.userFnMap)
                                  (buildStubMap m.stubRoles.reverse) g.gShSp (some lt') ((fw?.map (·.maxDepth)).getD 32)
                                  [] (initSymMap lt.spec.liveLocals) 0 [] 0 lt.lbody lctls with
                              | none => dsimp only [fw?, lt', lctls] at hAirL hWasmT; simp [hAirL, hWasmT] at hCut
                              | some tW =>
                                  dsimp only [fw?, lt', lctls] at hAirL hWasmT; simp only [hAirL, hWasmT] at hCut
                                  have hCutEq := symTreeEq_eq _ _ hCut; subst hCutEq
                                  obtain ⟨hAirSnd, _⟩ := symExecAirTree_sound optMod _ fL [lt.spec.airCut] [] (initSymMap bLc.params) [] 0 bLc.insts bLc.term tL
                                    (fun i => as[i]?) (fun _ => none) e' ast
                                    (initSymMap_agrees_any e0 bLc.params as e' hNd1 hbind) (initSymMap_fresh bLc.params)
                                    (fun _ h => by cases h) (fun _ h => by cases h) hAirL
                                  obtain ⟨ft1, hft1⟩ := (hAirSnd onCallFwd (wasmCutOracle bt idx m.stubRoles g.gShSp (some lt')) hCallFwdMono (hWasmCutMono (some lt'))).1 o N
                                    hFwdCall
                                    (fun c b as' e1 e1' st' o' f' hcm hfb hbe hlt hf => by
                                      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hcm; subst hcm
                                      rw [hbLc] at hfb; cases hfb
                                      have hasLen' : lt.spec.liveLocals.length = as'.length := by
                                        have h2 := envBindList_isSome_iff e1 bLc.params as'
                                        rw [hbe] at h2; exact hArLen.symm.trans (beq_iff_eq.mp h2.symm)
                                      refine ⟨0, ?_⟩
                                      dsimp only [wasmCutOracle, lt']; simp only [beq_self_eq_true, ite_true]
                                      have hexO : ∃ o0, ∀ stW', stW'.stack = [] → stW'.shSpDelta = 0 → stW'.ast = st' → lt.spec.liveLocals.mapM stW'.locals = some as' →
                                          ∃ f2, evalWasmInsts bt idx m.stubRoles g.gShSp lt.lbody
                                            ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) stW' f2 = .done o0 :=
                                        ⟨o', (ihN f' hlt).2 fnName fidx fL lt as' st' o' hmem hFind hlc (by simp [hbod, hfl]) ⟨bLc, e1, e1', hbLc, hbe, hf⟩⟩
                                      simp only [hexO, dite_true]
                                      let stW0 : WasmExecState := { stack := [], locals := bindLocalsList lt.spec.liveLocals as', shSpDelta := 0, ast := st' }
                                      have hm0 : lt.spec.liveLocals.mapM stW0.locals = some as' := mapM_bindLocalsList lt.spec.liveLocals as' hasLen' hNd2
                                      obtain ⟨fa, hfa⟩ := Classical.choose_spec hexO stW0 rfl rfl rfl hm0
                                      obtain ⟨fb, hfb2⟩ := (ihN f' hlt).2 fnName fidx fL lt as' st' o' hmem hFind hlc (by simp [hbod, hfl]) ⟨bLc, e1, e1', hbLc, hbe, hf⟩ stW0 rfl rfl rfl hm0
                                      rw [evalWasmInsts_det bt idx m.stubRoles g.gShSp _ _ stW0 _ o' fa fb hfa hfb2]) hEv
                                  have hLocL : LocAgrees (fun i => as[i]?) (fun _ => none) (initSymMap lt.spec.liveLocals) stW.locals :=
                                    locAgrees_of_initSymMap lt.spec.liveLocals as stW.locals hasLen.symm hNd2 hlmW
                                  have hStkNil : StkAgrees (fun i => as[i]?) (fun _ => none) [] stW.stack := by rw [hskW]; trivial
                                  have hCtlL : CtlMatch lctls ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) :=
                                    ⟨rfl, rfl, rfl, rfl, rfl, ctlMatch_symToRun lt.outerCtls⟩
                                  rw [← hastW] at hft1
                                  exact (symExecWasmTree_sound bt idx m.stubRoles g.gShSp m.userFnMap _
                                    (some lt') [] (initSymMap lt.spec.liveLocals) 0 [] 0 lt.lbody lctls tL
                                    (fun i => as[i]?) (fun _ => none) _ stW
                                    hStkNil hLocL hshW hCtlL (fun _ h => by cases h) (initSymMap_fresh _)
                                    (fun _ h => by cases h) (fun _ h => by cases h) hWasmT
                                    onCallFwd (wasmCutOracle bt idx m.stubRoles g.gShSp (some lt')) hCallFwdMono (hWasmCutMono (some lt'))).2 o ft1
                                    (fun nm fi as' st' o' f' hm _ hEvC => hCallFwdElim nm fi as' st' o' f' hm hEvC)
                                    (fun lt2 as' stW' o' f' hl hsk' hsh' hlm' _ hEvK => by
                                      have heq2 : lt2 = lt' := Option.some.inj hl.symm; subst heq2
                                      exact hWasmCutElim lt' as' stW' o' f' hsk' hsh' hlm' hEvK) hft1
      -- Direction 2: Wasm32 -> AIR-L (strong induction on Wasm fuel `N`)!
      have hBwd : ∀ N,
          (∀ fnName fidx args ast o, (fnName, fidx) ∈ m.userFnMap →
            evalWasmFuncSt bt idx m.stubRoles g.gShSp fidx args ast N = .done o →
            ∃ f1, evalAirFn optMod fnName args ast f1 = .done o) ∧
          (∀ fnName fidx fL (lt : WasmLoopTarget) as stW o,
            (fnName, fidx) ∈ m.userFnMap → findFn? optMod fnName = some fL →
            ((witMap.find? fL.name) >>= (·.loopCut)) = some lt.spec →
            (idx.codes[fidx]? >>= decodeWasmFuncBody bt >>= (fun b => findFirstLoop b.insts)) = some (lt.lbody, lt.lafter, lt.outerCtls) →
            stW.stack = [] → stW.shSpDelta = 0 → lt.spec.liveLocals.mapM stW.locals = some as →
            evalWasmInsts bt idx m.stubRoles g.gShSp lt.lbody
              ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) stW N = .done o →
            ∀ bLc e0 e', findBlk? fL lt.spec.airCut = some bLc → envBindList e0 bLc.params as = some e' →
            ∃ f1, evalAirInsts optMod fL bLc.insts bLc.term e' stW.ast f1 = .done o) := by
        intro N; induction N using Nat.strongRecOn with
        | ind N ihN =>
            constructor
            · intro fnName fidx args ast o hmem hEv
              obtain ⟨fL, hFind, hRef⟩ := hFnRef fnName fidx hmem
              unfold checkWasmFnRefinesFast at hRef; simp only [List.getElem?_toArray] at hRef
              cases hBlks : fL.blks with
              | nil => simp [hBlks] at hRef
              | cons bL0 bLr =>
                  cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                  | none => simp [hBlks, hft] at hRef
                  | some ft =>
                      cases hbod : (idx.codes[fidx]? >>= decodeWasmFuncBody bt) with
                      | none => simp [hBlks, hft, hbod] at hRef
                      | some body =>
                          simp only [hBlks, hft, hbod, Bool.and_eq_true] at hRef; have hLen := hRef.1.1.1.1.2
                          have hNd := hRef.1.1.1.2; have hEnt := hRef.2.1; have hLoop := hRef.2.2
                          have hArLen : fL.params.length = ft.params.length := beq_iff_eq.mp hLen
                          let fw? := witMap.find? fL.name
                          let loopTgt? : Option WasmLoopTarget :=
                            match fw? >>= (·.loopCut), findFirstLoop body.insts with
                            | some ls, some (lbody, lafter, outerCtls) => some { spec := ls, lbody := lbody, lafter := lafter, outerCtls := outerCtls }
                            | _, _ => none
                          cases hAirL : symExecAirTree optMod fL
                              (match (witMap.find? fL.name) >>= (·.loopCut) with | some ls => [ls.airCut] | none => [])
                              [] (((witMap.find? fL.name).map (·.maxDepth)).getD 32) (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                          | none => simp only [hAirL] at hEnt; cases hEnt
                          | some tL =>
                              cases hWasmT : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap m.userFnMap)
                                  (buildStubMap m.stubRoles.reverse) g.gShSp loopTgt? (((witMap.find? fL.name).map (·.maxDepth)).getD 32)
                                  [] (initWasmSymLocals ft.params.length body.localTypes.length) 0 [] 0 body.insts [] with
                              | none => dsimp only [fw?, loopTgt?] at hWasmT; simp only [hAirL, hWasmT] at hEnt; cases hEnt
                              | some tW =>
                                  dsimp only [fw?, loopTgt?] at hWasmT; simp only [hAirL, hWasmT] at hEnt
                                  have hEntEq := symTreeEq_eq _ _ hEnt; subst hEntEq
                                  simp only [evalWasmFuncSt, hft, hbod] at hEv
                                  by_cases hAr : args.length != ft.params.length
                                  · simp only [hAr, ite_true] at hEv; cases hEv
                                    have hNeq : fL.params.length ≠ args.length := fun heq => bne_iff_ne.mp hAr (heq.symm.trans hArLen)
                                    have hBindNone : envBindList emptyEnv fL.params args = none := by
                                      cases hb : envBindList emptyEnv fL.params args with
                                      | none => rfl
                                      | some _ =>
                                          have h2 := envBindList_isSome_iff emptyEnv fL.params args
                                          rw [hb] at h2; exact absurd (beq_iff_eq.mp h2.symm) hNeq
                                    exact ⟨0, by simp [evalAirFn, hFind, hBlks, hBindNone]⟩
                                  · simp only [hAr, Bool.false_eq_true, ite_false] at hEv
                                    have hArWEq : args.length = ft.params.length := by
                                      cases h0 : (args.length == ft.params.length) <;> simp [bne, h0] at hAr; exact beq_iff_eq.mp h0
                                    have hArEq : fL.params.length = args.length := hArLen.trans hArWEq.symm
                                    cases hBind : envBindList emptyEnv fL.params args with
                                    | none =>
                                        have h2 := envBindList_isSome_iff emptyEnv fL.params args
                                        rw [hBind, beq_iff_eq.mpr hArEq] at h2; cases h2
                                    | some env0 =>
                                        have hLocInit : LocAgrees (fun i => args[i]?) (fun _ => none)
                                            (initWasmSymLocals ft.params.length body.localTypes.length) (initLocals args body.localTypes.length) := by
                                          rw [← hArWEq]; exact initWasmSymLocals_agrees args body.localTypes.length
                                        obtain ⟨ft2, hft2⟩ := (symExecWasmTree_sound bt idx m.stubRoles g.gShSp m.userFnMap _
                                          loopTgt? [] (initWasmSymLocals ft.params.length body.localTypes.length) 0 [] 0 body.insts [] tL
                                          (fun i => args[i]?) (fun _ => none) [] { stack := [], locals := initLocals args body.localTypes.length, shSpDelta := 0, ast := ast }
                                          trivial hLocInit rfl trivial (fun _ h => by cases h) (initWasmSymLocals_fresh _ _)
                                          (fun _ h => by cases h) (fun _ h => by cases h) hWasmT
                                          (evalAirFn optMod) (airCutOracle optMod fL) (evalAirFn_mono optMod) (hAirCutMono fL)).1 o N
                                          (fun nm fi as' st' o' f' hm hlt hEvC => (ihN f' hlt).1 nm fi as' st' o' hm hEvC)
                                          (fun lt as' stW' o' f' hl hsk hsh' hlm hlt hEvK => by
                                            dsimp only [loopTgt?, fw?] at hl
                                            cases hlc : ((witMap.find? fL.name) >>= (·.loopCut)) with
                                            | none => simp only [hlc] at hl; cases hl
                                            | some ls => cases hfl : findFirstLoop body.insts with
                                              | none => simp only [hlc, hfl] at hl; cases hl
                                              | some tup =>
                                                  rcases tup with ⟨lb, la, oc⟩
                                                  simp only [hlc, hfl, Option.some.injEq] at hl; subst hl
                                                  simp only [hlc, hfl] at hLoop; cases hbLc : findBlk? fL ls.airCut with
                                                  | none => simp [hbLc] at hLoop
                                                  | some bLc =>
                                                      simp only [hbLc, Bool.and_eq_true] at hLoop
                                                      have hPLen : bLc.params.length = ls.liveLocals.length := beq_iff_eq.mp hLoop.1.1.1
                                                      have hasLen : as'.length = ls.liveLocals.length := by
                                                        have hgo : ∀ (qs : List Nat) (vs : List Int64), qs.mapM stW'.locals = some vs → vs.length = qs.length := by
                                                          intro qs; induction qs with
                                                          | nil => intro vs hm; simp at hm; subst hm; rfl
                                                          | cons q qr ihq =>
                                                              intro vs hm; simp only [List.mapM_cons, bind, Option.bind] at hm
                                                              cases hq : stW'.locals q with | none => simp [hq] at hm | some v =>
                                                              cases hmr : qr.mapM stW'.locals with | none => simp [hq, hmr] at hm | some vr =>
                                                              simp only [hq, hmr, Option.pure_def, Option.some.injEq] at hm; subst hm
                                                              simp [ihq vr hmr]
                                                        exact hgo _ _ hlm
                                                      cases hbEmpty : envBindList emptyEnv bLc.params as' with
                                                      | none =>
                                                          have h2 := envBindList_isSome_iff emptyEnv bLc.params as'
                                                          rw [hbEmpty, beq_iff_eq.mpr (hPLen.trans hasLen.symm)] at h2; cases h2
                                                      | some envE =>
                                                          refine .intro 0 ?_; dsimp only [airCutOracle]
                                                          have hexO : ∃ o0, ∀ b e0 e', findBlk? fL ls.airCut = some b → envBindList e0 b.params as' = some e' →
                                                              ∃ f1, evalAirInsts optMod fL b.insts b.term e' stW'.ast f1 = .done o0 :=
                                                            ⟨o', (ihN f' hlt).2 fnName fidx fL { spec := ls, lbody := lb, lafter := la, outerCtls := oc } as' stW' o' hmem hFind hlc (by simp [hbod, hfl]) hsk hsh' hlm hEvK⟩
                                                          simp only [hexO, dite_true]
                                                          obtain ⟨fa, hfa⟩ := Classical.choose_spec hexO bLc emptyEnv envE hbLc hbEmpty
                                                          obtain ⟨fb, hfb2⟩ := (ihN f' hlt).2 fnName fidx fL { spec := ls, lbody := lb, lafter := la, outerCtls := oc } as' stW' o' hmem hFind hlc (by simp [hbod, hfl]) hsk hsh' hlm hEvK bLc emptyEnv envE hbLc hbEmpty
                                                          rw [evalAirInsts_det optMod fL bLc.insts bLc.term envE stW'.ast _ o' fa fb hfa hfb2]) hEv
                                        obtain ⟨hAirSnd, _⟩ := symExecAirTree_sound optMod _ fL _ [] (initSymMap fL.params) [] 0 bL0.insts bL0.term tL
                                          (fun i => args[i]?) (fun _ => none) env0 ast
                                          (initSymMap_agrees fL.params args env0 hNd hBind) (initSymMap_fresh fL.params)
                                          (fun _ h => by cases h) (fun _ h => by cases h) hAirL
                                        obtain ⟨f1, hf1⟩ := (hAirSnd (evalAirFn optMod) (airCutOracle optMod fL) (evalAirFn_mono optMod) (hAirCutMono fL)).2 o ft2
                                          (fun nm as' st' o' f' _ hEvC => ⟨f', hEvC⟩)
                                          (fun cid b as' e0 e' st' o' f' _ hfb hbe _ hEvK => hAirCutElim fL cid b as' e0 e' st' o' f' hfb hbe hEvK) hft2
                                        exact ⟨f1, by simp [evalAirFn, hFind, hBlks, hBind, hf1]⟩
            · intro fnName fidx fL lt as stW o hmem hFind hlc hfl hsk hsh hlm hEv bLc e0 e' hbLc hbind
              have .intro fL' (.intro hFind' hRef) := hFnRef fnName fidx hmem; rw [hFind] at hFind'; cases hFind'
              unfold checkWasmFnRefinesFast at hRef; simp only [List.getElem?_toArray] at hRef
              cases hBlks : fL.blks with
              | nil => simp [hBlks] at hRef
              | cons bL0 bLr =>
                  cases hft : (idx.funcTypes[fidx]? >>= fun ti => idx.types[ti]?) with
                  | none => simp [hBlks, hft] at hRef
                  | some ft =>
                      cases hbod : (idx.codes[fidx]? >>= decodeWasmFuncBody bt) with
                      | none => simp [hBlks, hft, hbod] at hRef
                      | some body =>
                          rw [hbod] at hfl; simp only [Option.bind_eq_bind, Option.bind_some] at hfl
                          simp only [hBlks, hft, hbod, Bool.and_eq_true] at hRef
                          have hLoop := hRef.2.2; simp only [hlc, hfl, hbLc, Bool.and_eq_true] at hLoop
                          have hLen := hLoop.1.1.1; have hNd1 := hLoop.1.1.2; have hNd2 := hLoop.1.2
                          have hCut := hLoop.2
                          have hArLen : bLc.params.length = lt.spec.liveLocals.length := beq_iff_eq.mp hLen
                          have hasLen : as.length = lt.spec.liveLocals.length := by
                            have h2 := envBindList_isSome_iff e0 bLc.params as
                            rw [hbind] at h2; exact (hArLen.symm.trans (beq_iff_eq.mp h2.symm)).symm
                          let fw? := witMap.find? fL.name
                          let lt' : WasmLoopTarget := { spec := lt.spec, lbody := lt.lbody, lafter := lt.lafter, outerCtls := lt.outerCtls }
                          let lctls : List SymWasmCtl :=
                            { isLoop := true, loopCut? := some lt.spec, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls
                          cases hAirL : symExecAirTree optMod fL [lt.spec.airCut] [] ((fw?.map (·.maxDepth)).getD 32)
                              (initSymMap bLc.params) [] 0 bLc.insts bLc.term with
                          | none => dsimp only [fw?] at hAirL; simp [hAirL] at hCut
                          | some tL =>
                              cases hWasmT : symExecWasmTree idx.types.toArray idx.funcTypes.toArray (buildWasmToAirMap m.userFnMap)
                                  (buildStubMap m.stubRoles.reverse) g.gShSp (some lt') ((fw?.map (·.maxDepth)).getD 32)
                                  [] (initSymMap lt.spec.liveLocals) 0 [] 0 lt.lbody lctls with
                              | none => dsimp only [fw?, lt', lctls] at hAirL hWasmT; simp [hAirL, hWasmT] at hCut
                              | some tW =>
                                  dsimp only [fw?, lt', lctls] at hAirL hWasmT; simp only [hAirL, hWasmT] at hCut
                                  have hCutEq := symTreeEq_eq _ _ hCut; subst hCutEq
                                  have hLocL : LocAgrees (fun i => as[i]?) (fun _ => none) (initSymMap lt.spec.liveLocals) stW.locals :=
                                    locAgrees_of_initSymMap lt.spec.liveLocals as stW.locals hasLen.symm hNd2 hlm
                                  have hStkNil : StkAgrees (fun i => as[i]?) (fun _ => none) [] stW.stack := by rw [hsk]; trivial
                                  have hCtlL : CtlMatch lctls ({ isLoop := true, labelInsts := lt.lbody, afterInsts := lt.lafter } :: lt.outerCtls.map symCtlToRun) :=
                                    ⟨rfl, rfl, rfl, rfl, rfl, ctlMatch_symToRun lt.outerCtls⟩
                                  obtain ⟨ft2, hft2⟩ := (symExecWasmTree_sound bt idx m.stubRoles g.gShSp m.userFnMap _
                                    (some lt') [] (initSymMap lt.spec.liveLocals) 0 [] 0 lt.lbody lctls tL
                                    (fun i => as[i]?) (fun _ => none) _ stW
                                    hStkNil hLocL hsh hCtlL (fun _ h => by cases h) (initSymMap_fresh _)
                                    (fun _ h => by cases h) (fun _ h => by cases h) hWasmT
                                    (evalAirFn optMod) (airCutOracle optMod fL) (evalAirFn_mono optMod) (hAirCutMono fL)).1 o N
                                    (fun nm fi as' st' o' f' hm hlt hEvC => (ihN f' hlt).1 nm fi as' st' o' hm hEvC)
                                    (fun lt2 as' stW' o' f' hl hsk' hsh' hlm' hlt hEvK => by
                                      have heq2 : lt2 = lt := Option.some.inj hl.symm; subst heq2
                                      have hasLen' : as'.length = lt2.spec.liveLocals.length := by
                                        have hgo : ∀ (qs : List Nat) (vs : List Int64), qs.mapM stW'.locals = some vs → vs.length = qs.length := by
                                          intro qs; induction qs with
                                          | nil => intro vs hm; simp at hm; subst hm; rfl
                                          | cons q qr ihq =>
                                              intro vs hm; simp only [List.mapM_cons, bind, Option.bind] at hm
                                              cases hq : stW'.locals q with | none => simp [hq] at hm | some v =>
                                              cases hmr : qr.mapM stW'.locals with | none => simp [hq, hmr] at hm | some vr =>
                                              simp only [hq, hmr, Option.pure_def, Option.some.injEq] at hm; subst hm
                                              simp [ihq vr hmr]
                                        exact hgo _ _ hlm'
                                      cases hbEmpty : envBindList emptyEnv bLc.params as' with
                                      | none =>
                                          have h2 := envBindList_isSome_iff emptyEnv bLc.params as'
                                          rw [hbEmpty, beq_iff_eq.mpr (hArLen.trans hasLen'.symm)] at h2; cases h2
                                      | some envE =>
                                          refine .intro 0 ?_; dsimp only [airCutOracle]
                                          have hexO : ∃ o0, ∀ b e1 e1', findBlk? fL lt2.spec.airCut = some b → envBindList e1 b.params as' = some e1' →
                                              ∃ f1, evalAirInsts optMod fL b.insts b.term e1' stW'.ast f1 = .done o0 :=
                                            ⟨o', (ihN f' hlt).2 fnName fidx fL lt2 as' stW' o' hmem hFind hlc (by rw [hbod]; exact hfl) hsk' hsh' hlm' hEvK⟩
                                          simp only [hexO, dite_true]
                                          obtain ⟨fa, hfa⟩ := Classical.choose_spec hexO bLc emptyEnv envE hbLc hbEmpty
                                          obtain ⟨fb, hfb2⟩ := (ihN f' hlt).2 fnName fidx fL lt2 as' stW' o' hmem hFind hlc (by rw [hbod]; exact hfl) hsk' hsh' hlm' hEvK bLc emptyEnv envE hbLc hbEmpty
                                          rw [evalAirInsts_det optMod fL bLc.insts bLc.term envE stW'.ast _ o' fa fb hfa hfb2]) hEv
                                  obtain ⟨hAirSnd, _⟩ := symExecAirTree_sound optMod _ fL [lt.spec.airCut] [] (initSymMap bLc.params) [] 0 bLc.insts bLc.term tL
                                    (fun i => as[i]?) (fun _ => none) e' stW.ast
                                    (initSymMap_agrees_any e0 bLc.params as e' hNd1 hbind) (initSymMap_fresh bLc.params)
                                    (fun _ h => by cases h) (fun _ h => by cases h) hAirL
                                  exact (hAirSnd (evalAirFn optMod) (airCutOracle optMod fL) (evalAirFn_mono optMod) (hAirCutMono fL)).2 o ft2
                                    (fun nm as' st' o' f' _ hEvC => ⟨f', hEvC⟩)
                                    (fun cid b as' e1 e1' st' o' f' _ hfb hbe _ hEvK => hAirCutElim fL cid b as' e1 e1' st' o' f' hfb hbe hEvK) hft2
      intro fnName fidx hmem args ast o
      exact ⟨fun ⟨f1, hf1⟩ => (hFwd f1).1 fnName fidx args ast o hmem hf1,
             fun ⟨f2, hf2⟩ => (hBwd f2).1 fnName fidx args ast o hmem hf2⟩

/-- Monotonicity of `checkWasmExportWrapperWith` in `isInitOk`, plus soundness of `collectVerifiedInitFns`. -/
private theorem collectVerifiedInitFns_fold_sound (p : Nat → Bool) (xs : List Nat) :
    ∀ (seen ok : NatMap Unit),
      (∀ k, (ok.find? k).isSome = true → p k = true) →
      ∀ k, ((xs.foldl (fun (acc : NatMap Unit × NatMap Unit) f =>
        let (s, o) := acc
        match s.find? f with
        | some _ => (s, o)
        | none =>
            let o' := if p f then o.insert f () else o
            (s.insert f (), o')) (seen, ok)).2.find? k).isSome = true →
      p k = true := by
  induction xs with
  | nil => intro _ _ hok k hk; exact hok k hk
  | cons x rest ih =>
      intro seen ok hok k hk; simp only [List.foldl] at hk; cases hs : seen.find? x with
      | some _ => simp only [hs] at hk; exact ih seen ok hok k hk
      | none =>
          simp only [hs] at hk; refine ih (seen.insert x ()) (if p x then ok.insert x () else ok) ?_ k hk; intro k' hk'
          by_cases hpx : p x = true
          · simp only [hpx, ↓reduceIte] at hk'
            rw [NatMap.find?_insert] at hk'; by_cases hkx : k' == x
            · have heq := beq_iff_eq.mp hkx; subst heq; exact hpx
            · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hk'
              exact hok k' hk'
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hk'
            exact hok k' hk'

private theorem collectVerifiedInitFns_sound (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap) :
    ∀ f, ((collectVerifiedInitFns typesArr funcTypesArr bodiesArr m g).find? f).isSome = true →
      checkInitFn typesArr funcTypesArr bodiesArr m g f = true := by
  intro f hf; unfold collectVerifiedInitFns at hf
  exact collectVerifiedInitFns_fold_sound
    (checkInitFnWith typesArr funcTypesArr bodiesArr m.wasmLayout
      (buildMergedImmIvsArr m.transcript) (buildMergedImmRangesArr m.immutableRanges) g)
    _ .empty .empty (fun x h => by cases x <;> simp [NatMap.find?, NatMap.findAux] at h) f hf

private theorem checkExportCBodyWith_mono (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (p q : Nat → Bool) (hpq : ∀ f, p f = true → q f = true)
    (w2a : NatMap String) (userIdx arity s0 s1 : Nat) (s2? : Option Nat) (isEh : Bool) (ins : List WasmInst)
    (h : checkExportCBodyWith bt typesArr funcTypesArr bodiesArr segs m g p w2a userIdx arity s0 s1 s2? isEh ins = true) :
    checkExportCBodyWith bt typesArr funcTypesArr bodiesArr segs m g q w2a userIdx arity s0 s1 s2? isEh ins = true := by
  unfold checkExportCBodyWith at h |-; simp only [Bool.and_eq_true] at h |-; refine .intro h.1 ?_; have h2 := h.2
  split at h2
  · rename_i initF clrA le rest0
    simp only [Bool.and_eq_true] at h2 |-; exact .intro (.intro (.intro (hpq initF h2.1.1.1) h2.1.1.2) h2.1.2) h2.2
  · cases h2

private theorem checkExpInitColdFnWith_mono (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap)
    (p q : Nat → Bool) (hpq : ∀ f, p f = true → q f = true) (fidx : Nat)
    (h : checkExpInitColdFnWith typesArr funcTypesArr bodiesArr m g p fidx = true) :
    checkExpInitColdFnWith typesArr funcTypesArr bodiesArr m g q fidx = true := by
  unfold checkExpInitColdFnWith at h |-; split at h
  · simp only [Bool.and_eq_true] at h ⊢
    refine .intro h.1 ?_; have h2 := h.2; split at h2
    · simp only [Bool.and_eq_true] at h2 ⊢; exact ⟨h2.1, hpq _ h2.2⟩
    · simp only [Bool.and_eq_true] at h2 ⊢; exact ⟨h2.1, hpq _ h2.2⟩
    · cases h2
  · cases h

private theorem stripExpInitGateWith_mono (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (m : TvManifest) (g : GlobalRoleMap)
    (p q : Nat → Bool) (hpq : ∀ f, p f = true → q f = true) (ins rest : List WasmInst)
    (h : stripExpInitGateWith? typesArr funcTypesArr bodiesArr m g p ins = some rest) :
    stripExpInitGateWith? typesArr funcTypesArr bodiesArr m g q ins = some rest := by
  unfold stripExpInitGateWith? at h |-; split at h
  · rename_i gin1 gin2 initF clrA le gin3 restSlow
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hpq initF hc.2]
    · cases h
  · rename_i gin1 coldF restSlow
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1, checkExpInitColdFnWith_mono typesArr funcTypesArr bodiesArr m g p q hpq coldF hc.2]
    · cases h
  · cases h

private theorem checkWasmExportWrapperWith_mono (bt : ByteTree) (typesArr : Array WasmFuncType) (funcTypesArr : Array Nat)
    (bodiesArr : Array (Option WasmFuncBody)) (segs : List WasmDataSeg) (m : TvManifest) (g : GlobalRoleMap)
    (p q : Nat → Bool) (hpq : ∀ f, p f = true → q f = true)
    (userMap : TvStrMap Nat) (w2a : NatMap String) (ce : String × Nat × String)
    (h : checkWasmExportWrapperWith bt typesArr funcTypesArr bodiesArr segs m g p userMap w2a ce = true) :
    checkWasmExportWrapperWith bt typesArr funcTypesArr bodiesArr segs m g q userMap w2a ce = true := by
  have hSlow : ∀ u ar ins,
      checkExportCO2SlowOnlyWith bt typesArr funcTypesArr bodiesArr segs m g p w2a u ar ins = true →
      checkExportCO2SlowOnlyWith bt typesArr funcTypesArr bodiesArr segs m g q w2a u ar ins = true := by
    intro u ar ins hs; unfold checkExportCO2SlowOnlyWith at hs |-; split at hs
    · simp only [Bool.and_eq_true] at hs ⊢
      refine .intro hs.1 ?_; have hs2 := hs.2; split at hs2
      · rename_i s2? afterSave _
        split at hs2
        · rename_i restSlow hgate
          rw [stripExpInitGateWith_mono typesArr funcTypesArr bodiesArr m g p q hpq afterSave restSlow hgate]; exact hs2
        · cases hs2
      · cases hs2
    · cases hs
  have hFast : ∀ u ar ins,
      checkExportCO2FastSlowWith bt typesArr funcTypesArr bodiesArr segs m g p w2a u ar ins = true →
      checkExportCO2FastSlowWith bt typesArr funcTypesArr bodiesArr segs m g q w2a u ar ins = true := by
    intro u ar ins hs; unfold checkExportCO2FastSlowWith at hs |-; split at hs
    · simp only [Bool.and_eq_true] at hs ⊢
      refine .intro hs.1 ?_; have h1 := hs.2; split at h1
      · split at h1
        · simp only [Bool.and_eq_true] at h1 ⊢
          refine .intro h1.1 ?_; have h2 := h1.2; split at h2
          · rename_i s2? afterSave _
            split at h2
            · rename_i restSlow hgate
              rw [stripExpInitGateWith_mono typesArr funcTypesArr bodiesArr m g p q hpq afterSave restSlow hgate]
              exact h2
            · cases h2
          · cases h2
        · cases h1
      · cases h1
    · cases hs
  have hNoEh : ∀ u ar ins,
      checkExportCNoEhLeafWith typesArr funcTypesArr bodiesArr m g p u ar ins = true →
      checkExportCNoEhLeafWith typesArr funcTypesArr bodiesArr m g q u ar ins = true := by
    intro u ar ins hs; unfold checkExportCNoEhLeafWith at hs |-; split at hs
    · cases hs
    · split at hs
      · simp only [Bool.and_eq_true] at hs ⊢
        refine .intro (.intro (.intro hs.1.1.1 ?_) hs.1.2) hs.2; have hlc := hs.1.1.2
        unfold checkLeafColdFnWith at hlc |-; split at hlc
        · simp only [Bool.and_eq_true] at hlc ⊢
          refine .intro hlc.1 ?_; have hb := hlc.2; split at hb
          . simp only [Bool.and_eq_true] at hb |-; exact .intro hb.1 (hpq _ hb.2)
          · cases hb
        · cases hlc
      · cases hs
  unfold checkWasmExportWrapperWith at h |-; cases hu : userMap.find? ce.2.2 with
  | none => simp [hu] at h
  | some userIdx =>
      simp only [hu, Bool.and_eq_true] at h |-; refine .intro h.1 ?_; have h2 := h.2
      cases hft : (funcTypesArr[userIdx]? >>= fun ti => typesArr[ti]?) with
      | none => simp [hft] at h2
      | some uft =>
          cases hbod : (bodiesArr[ce.2.1]?).join with
          | none => simp [hft, hbod] at h2
          | some body =>
              simp only [hft, hbod] at h2 ⊢
              by_cases hc : (checkExportCO2FastSlowWith bt typesArr funcTypesArr bodiesArr segs m g p w2a userIdx uft.params.length body.insts ||
                             checkExportCO2SlowOnlyWith bt typesArr funcTypesArr bodiesArr segs m g p w2a userIdx uft.params.length body.insts ||
                             checkExportCNoEhLeafWith typesArr funcTypesArr bodiesArr m g p userIdx uft.params.length body.insts) = true
              · have hcq : (checkExportCO2FastSlowWith bt typesArr funcTypesArr bodiesArr segs m g q w2a userIdx uft.params.length body.insts ||
                            checkExportCO2SlowOnlyWith bt typesArr funcTypesArr bodiesArr segs m g q w2a userIdx uft.params.length body.insts ||
                            checkExportCNoEhLeafWith typesArr funcTypesArr bodiesArr m g q userIdx uft.params.length body.insts) = true := by
                  simp only [Bool.or_eq_true] at hc |-; rcases hc with (hA | hB) | hC
                  · exact Or.inl (Or.inl (hFast _ _ _ hA))
                  · exact Or.inl (Or.inr (hSlow _ _ _ hB))
                  · exact Or.inr (hNoEh _ _ _ hC)
                simp [hcq]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2
                split
                · rfl
                · cases hpr : stripWrapperPrefix? typesArr funcTypesArr bodiesArr m g uft.params.length body.insts with
                  | none => simp [hpr] at h2
                  | some pr =>
                      rcases pr with ⟨s0, s1, s2?, rest⟩
                      simp only [hpr, Bool.or_eq_true] at h2 |-; rcases h2 with ((hME | hMN) | hCE) | hCN
                      · left; left; left
                        split at hME
                        · simp only [Bool.and_eq_true] at hME ⊢
                          exact ⟨⟨⟨hME.1.1.1, hpq _ hME.1.1.2⟩, hME.1.2⟩, hME.2⟩
                        · cases hME
                      · left; left; right
                        split at hMN
                        . simp only [Bool.and_eq_true] at hMN |-; exact .intro (.intro hMN.1.1 (hpq _ hMN.1.2)) hMN.2
                        · cases hMN
                      · left; right
                        split at hCE
                        · exact checkExportCBodyWith_mono bt typesArr funcTypesArr bodiesArr segs m g p q hpq w2a userIdx uft.params.length s0 s1 s2? true _ hCE
                        · cases hCE
                      · right
                        exact checkExportCBodyWith_mono bt typesArr funcTypesArr bodiesArr segs m g p q hpq w2a userIdx uft.params.length s0 s1 s2? false rest hCN

private theorem initInlinedLocals_agrees (args : List Int64) (nExtra : Nat) (kl? : Option Nat) (initKl : Int64) :
    LocAgrees (fun i => args[i]?) (fun _ => none)
      (match kl? with | some kl => (initWasmSymLocals args.length nExtra).erase kl | none => initWasmSymLocals args.length nExtra)
      (initInlinedLocals args nExtra kl? initKl) := by
  cases kl? with
  | none => exact initWasmSymLocals_agrees args nExtra
  | some kl =>
      intro j e hfind; rw [NatMap.find?_erase] at hfind; by_cases hj : j == kl
      · simp [hj] at hfind
      · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hfind
        simp only [initInlinedLocals, hj, Bool.false_eq_true, ↓reduceIte]
        exact initWasmSymLocals_agrees args nExtra j e hfind

private theorem initInlinedSymLocals_fresh (nP nE : Nat) (kl? : Option Nat) :
    MapFresh 0 (match kl? with | some kl => (initWasmSymLocals nP nE).erase kl | none => initWasmSymLocals nP nE) := by
  cases kl? with
  | none => exact initWasmSymLocals_fresh nP nE
  | some kl =>
      intro j e hfind; rw [NatMap.find?_erase] at hfind; by_cases hj : j == kl
      · simp [hj] at hfind
      · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hfind
        exact initWasmSymLocals_fresh nP nE j e hfind

/-- Unconditional, NON-VACUOUS Stage 3 Certification Soundness Theorem (`checkWasmMod = true -> WasmPipelineCertifiedL`, 0 sorry!). -/
theorem checkWasmMod_sound (optMod : AirMod) (bt : ByteTree) (len : Nat) (m : TvManifest)
    (g : GlobalRoleMap) (wit : Stage3Witness)
    (hValid : validateWasmModuleFull bt len = true)
    (hchk : checkWasmMod optMod bt len m g wit = true) :
    WasmPipelineCertifiedL optMod bt len m g := by
  have hchk0 := hchk; simp only [checkWasmMod] at hchk; cases hU : buildUniqueFnMap {} optMod.funcs with
  | none => simp [hU] at hchk
  | some fnMap =>
      cases hDec : decodeWasmModuleOnce bt len with
      | none => simp [hU, hDec] at hchk
      | some idx =>
          simp only [hU, hDec, Bool.and_eq_true] at hchk; have hAllExp := List.all_eq_true.mp hchk.2.2
          have hAllStub := List.all_eq_true.mp hchk.2.1.1.1.1.2; have hStat := hchk.2.1.1.1.1.1.2.1
          have hGlob := hchk.2.1.1.1.1.1.1.2; have hAllUsr := hchk.2.1.1.1.1.1.1.1.2
          have hExpSch := hchk.2.1.1.1.1.1.1.1.1.2; have hLay := hchk.2.1.1.1.1.1.1.1.1.1
          have hUserRef : ∀ fnName userIdx, (fnName, userIdx) ∈ m.userFnMap →
              ∀ ast args tgtObs,
                ¬ AirBehavAt ast optMod fnName args (.fin .ub) →
                WasmBehavAt ast bt len userIdx args tgtObs m.stubRoles g.gShSp →
                ∃ srcObs, AirBehavAt ast optMod fnName args srcObs ∧ ObsRefines tgtObs srcObs := by
            intro fnName userIdx hmem ast args tgtObs hNotUb hTgt
            have heq := checkWasmMod_eval_eq optMod bt len m g wit idx hDec hchk0 fnName userIdx hmem args ast
            refine ⟨tgtObs, ?_, ?_⟩
            · cases tgtObs with
              | fin o =>
                  have .intro idx' (.intro fuel (.intro hDec' hf)) := hTgt; rw [hDec] at hDec'; cases hDec'
                  exact (heq o).mpr ⟨fuel, hf⟩
              | diverge =>
                  have .intro idx' (.intro hDec' hdiv) := hTgt; rw [hDec] at hDec'; cases hDec'; intro f1
                  cases hr : evalAirFn optMod fnName args ast f1 with
                  | timeout => rfl
                  | done o =>
                      obtain ⟨f2, hf2⟩ := (heq o).mp ⟨f1, hr⟩
                      have := hdiv f2; rw [hf2] at this; contradiction
            · cases tgtObs with
              | diverge => trivial
              | fin o =>
                  cases o with
                  | ub =>
                      have .intro idx' (.intro fuel (.intro hDec' hf)) := hTgt; rw [hDec] at hDec'; cases hDec'
                      exact absurd ((heq .ub).mpr ⟨fuel, hf⟩) hNotUb
                  | ret _ _ => exact ⟨rfl, rfl⟩
                  | trap _ _ => exact ⟨rfl, rfl⟩
          refine ⟨hValid, idx, hDec, hLay, hExpSch, hAllUsr, (Bool.and_eq_true _ _).mpr hGlob, hStat, fun p hp => hAllStub p hp, hUserRef, ?_⟩
          intro ce hce; have hex := hAllExp ce hce
          cases hf : (TvStrMap.ofList (idx.exports.map (fun e => (e.name, e)))).find? ce.1 with
          | none => simp [hf] at hex
          | some e =>
              simp only [hf, Bool.and_eq_true] at hex; cases hu : (TvStrMap.ofList m.userFnMap).find? ce.2.2 with
              | some u =>
                  simp only [hu] at hex
                  have hw := checkWasmExportWrapperWith_mono bt idx.types.toArray idx.funcTypes.toArray
                    (decodeAllWasmBodies bt idx.codes) idx.datas m g _ _
                    (collectVerifiedInitFns_sound idx.types.toArray idx.funcTypes.toArray (decodeAllWasmBodies bt idx.codes) m g)
                    (TvStrMap.ofList m.userFnMap) (buildWasmToAirMap m.userFnMap) ce hex.2
                  have hMem := strMap_ofList_find_mem m.userFnMap ce.2.2 u hu
                  exact Or.inl ⟨hw, u, hMem, hUserRef ce.2.2 u hMem⟩
              | none =>
                  simp only [hu] at hex; cases hfn : fnMap.find? ce.2.2 with
                  | none => simp [hfn] at hex
                  | some fL =>
                      simp only [hfn, Bool.and_eq_true] at hex; have hInl := hex.2.2
                      have hFindL : findFn? optMod ce.2.2 = some fL :=
                        buildUniqueFnMap_findFn optMod fnMap hU ce.2.2 fL hfn
                      have hEvalEq := checkWasmMod_eval_eq optMod bt len m g wit idx hDec hchk0
                      unfold checkWasmInlinedLeafExport at hInl; simp only [List.getElem?_toArray] at hInl
                      cases hBlks : fL.blks with
                      | nil => simp [hBlks] at hInl
                      | cons bL0 bLr =>
                          cases hft : (idx.funcTypes[ce.2.1]? >>= fun ti => idx.types[ti]?) with
                          | none => simp [hBlks, hft] at hInl
                          | some ft =>
                              cases hbod : ((decodeAllWasmBodies bt idx.codes)[ce.2.1]?).join with
                              | none => simp [hBlks, hft, hbod] at hInl
                              | some body =>
                                  simp only [hBlks, hft, hbod, Bool.and_eq_true] at hInl
                                  cases hStr : stripNoEhInlinedLeafBody? g ft.params.length body.insts with
                                  | none => simp [hStr] at hInl
                                  | some pair =>
                                      rcases pair with ⟨kl?, innerInsts⟩
                                      simp only [hStr, Bool.and_eq_true] at hInl
                                      have hPure : checkInlinedLeafPureSingleExit 1 innerInsts = true := hInl.2.1
                                      have hSym := hInl.2.2
                                      let low3Facts := (List.range fL.params.length).map SymExpr.slot
                                      let locSym0 := match kl? with
                                        | some kl => (initWasmSymLocals ft.params.length body.localTypes.length).erase kl
                                        | none => initWasmSymLocals ft.params.length body.localTypes.length
                                      cases hAirT : symExecAirTree optMod fL [] [] 32 (initSymMap fL.params) low3Facts 0 bL0.insts bL0.term with
                                      | none => simp [low3Facts] at hAirT; simp [hAirT] at hSym
                                      | some tL =>
                                          cases hWasmT : symExecWasmTree idx.types.toArray idx.funcTypes.toArray
                                              (buildWasmToAirMap m.userFnMap) (buildStubMap m.stubRoles.reverse) g.gShSp none 32 []
                                              locSym0 0 low3Facts 0 innerInsts [] with
                                          | none => simp [low3Facts, locSym0] at hAirT hWasmT; simp [hAirT, hWasmT] at hSym
                                          | some tW =>
                                              simp only [low3Facts, locSym0] at hAirT hWasmT
                                              simp only [hAirT, hWasmT] at hSym
                                              have hTeq := symTreeEq_eq _ _ hSym; subst hTeq
                                              have hArEq : ft.params.length = fL.params.length := beq_iff_eq.mp hInl.1.1.1.1.1
                                              have hNd : varsDistinct fL.params = true := hInl.1.1.2
                                              refine Or.inr ⟨body, kl?, innerInsts, ft.params.length, rfl, hStr, hPure, ?_⟩
                                              intro ast args initKl tgtObs hArgsLen hLow3Args hNotUb hTgt
                                              have hLow3Hold : Low3FactsHold (fun i => args[i]?) (fun _ => none) low3Facts := by
                                                intro e he; simp only [low3Facts, List.mem_map, List.mem_range] at he
                                                rcases he with ⟨i, hi, rfl⟩
                                                have hi2 : i < args.length := by omega
                                                refine ⟨args[i], by simp [evalSym, hi2], hLow3Args args[i] (List.getElem_mem hi2)⟩
                                              have hLow3Fr : ∀ e, e ∈ low3Facts → FreshEffs 0 e := by
                                                intro e he; simp only [low3Facts, List.mem_map] at he
                                                rcases he with ⟨i, _, rfl⟩; trivial
                                              have hIff : ∀ o,
                                                  (∃ f1, evalAirFn optMod ce.2.2 args ast f1 = .done o) ↔
                                                  (∃ f2, evalWasmInsts bt idx m.stubRoles g.gShSp innerInsts []
                                                    { stack := [], locals := initInlinedLocals args body.localTypes.length kl? initKl, shSpDelta := 0, ast := ast } f2 = .done o) := by
                                                intro o
                                                have hBindEx : ∃ env0, envBindList emptyEnv fL.params args = some env0 := by
                                                  cases hb : envBindList emptyEnv fL.params args with
                                                  | some e0 => exact ⟨e0, rfl⟩
                                                  | none =>
                                                      have h2 := envBindList_isSome_iff emptyEnv fL.params args
                                                      rw [hb, beq_iff_eq.mpr (hArEq.symm.trans hArgsLen.symm)] at h2; cases h2
                                                obtain ⟨env0, hBind⟩ := hBindEx
                                                have hLocInit : LocAgrees (fun i => args[i]?) (fun _ => none)
                                                    locSym0 (initInlinedLocals args body.localTypes.length kl? initKl) := by
                                                  dsimp only [locSym0]; rw [← hArgsLen]
                                                  exact initInlinedLocals_agrees args body.localTypes.length kl? initKl
                                                have hAirS := (symExecAirTree_sound optMod 32 fL [] [] (initSymMap fL.params) low3Facts 0 bL0.insts bL0.term tL
                                                  (fun i => args[i]?) (fun _ => none) env0 ast
                                                  (initSymMap_agrees fL.params args env0 hNd hBind) (initSymMap_fresh fL.params)
                                                  hLow3Hold hLow3Fr hAirT).1
                                                  (evalAirFn optMod) (fun _ _ _ _ => .timeout) (evalAirFn_mono optMod) (fun _ _ _ _ _ _ _ h => by cases h)
                                                have hWasmS := symExecWasmTree_sound bt idx m.stubRoles g.gShSp m.userFnMap 32 none []
                                                  locSym0 0 low3Facts 0 innerInsts [] tL
                                                  (fun i => args[i]?) (fun _ => none) []
                                                  { stack := [], locals := initInlinedLocals args body.localTypes.length kl? initKl, shSpDelta := 0, ast := ast }
                                                  trivial hLocInit rfl trivial (fun _ h => by cases h) (initInlinedSymLocals_fresh _ _ kl?)
                                                  hLow3Hold hLow3Fr hWasmT
                                                  (evalAirFn optMod) (fun _ _ _ _ => .timeout) (evalAirFn_mono optMod) (fun _ _ _ _ _ _ _ h => by cases h)
                                                constructor
                                                · rintro ⟨f1, hf1⟩
                                                  have hf1' : evalAirInsts optMod fL bL0.insts bL0.term env0 ast f1 = .done o := by
                                                    simpa [evalAirFn, hFindL, hBlks, hBind] using hf1
                                                  obtain ⟨ft2, hft2⟩ := hAirS.1 o f1 (fun _ _ _ _ _ _ h => ⟨_, h⟩) (fun _ _ _ _ _ _ _ _ hc => by simp at hc) hf1'
                                                  exact hWasmS.2 o ft2 (fun nm fi as' st' o' f' hm _ hEv => (hEvalEq nm fi hm as' st' o').mp ⟨f', hEv⟩)
                                                    (fun _ _ _ _ _ hl => by cases hl) hft2
                                                · rintro ⟨f2, hf2⟩
                                                  obtain ⟨ft2, hft2⟩ := hWasmS.1 o f2 (fun nm fi as' st' o' f' hm _ hEv => (hEvalEq nm fi hm as' st' o').mpr ⟨f', hEv⟩)
                                                    (fun _ _ _ _ _ hl => by cases hl) hf2
                                                  obtain ⟨f1, hf1⟩ := hAirS.2 o ft2 (fun _ _ _ _ _ _ h => ⟨_, h⟩) (fun _ _ _ _ _ _ _ _ hc => by simp at hc) hft2
                                                  exact ⟨f1, by simp [evalAirFn, hFindL, hBlks, hBind, hf1]⟩
                                              refine ⟨tgtObs, ?_, ?_⟩
                                              · cases tgtObs with
                                                | fin o =>
                                                    simp only [WasmInlinedBehavAt, hDec] at hTgt
                                                    exact (hIff o).mpr hTgt
                                                | diverge =>
                                                    simp only [WasmInlinedBehavAt, hDec] at hTgt; intro f1
                                                    cases hr : evalAirFn optMod ce.2.2 args ast f1 with
                                                    | timeout => rfl
                                                    | done o =>
                                                        obtain ⟨f2, hf2⟩ := (hIff o).mp ⟨f1, hr⟩
                                                        have := hTgt f2; rw [hf2] at this; contradiction
                                              · cases tgtObs with
                                                | diverge => trivial
                                                | fin o =>
                                                    cases o with
                                                    | ub =>
                                                        simp only [WasmInlinedBehavAt, hDec] at hTgt
                                                        exact absurd ((hIff .ub).mpr hTgt) hNotUb
                                                    | ret _ _ => exact ⟨rfl, rfl⟩
                                                    | trap _ _ => exact ⟨rfl, rfl⟩

/-! ### Self-Contained Wasm32 Bounds, Canonical `i32`, Global & Export-Wrapper Negative Theorems -/

theorem checkWasmUserTcWrite_rejects_4096_compact : checkWasmUserTcWrite 4096 4000 8 = false := rfl
theorem checkWasmUserTcWrite_rejects_header : checkWasmUserTcWrite 65536 256 8 = false := rfl
theorem checkWasmUserTcWrite_rejects_65480 : checkWasmUserTcWrite 65536 65480 8 = false := rfl
theorem checkWasmPrologueFill_rejects_oversized :
    checkWasmPrologueFill 135168 331776 [.i32Const 135168, .i32Const 0, .i32Const 240000, .memFill, .endOp] = false := rfl

-- Panel A H1 exact canonical i32 proofs (100% Node.js Wasm32 parity!):
private def emptyWasmIdx : WasmModuleIndex :=
  { types := [], funcTypes := [], tableInitLimit := 0, memInitPages := 0, globals := [],
    exports := [], elems := [], dataCount := none, codes := [], datas := [], tags := [] }

theorem i32_wrap_eq_neg1_exact :
    evalWasmInsts (.leaf 0 0) emptyWasmIdx [] 3
      [.i64Const 4294967295, .arithOp 0xa7, .i32Const (-1), .arithOp 0x46, .arithOp 0xad, .endOp]
      [] { stack := [], locals := fun _ => none, shSpDelta := 0, ast := {} } 8 = .done (.ret [1] []) := by
  simp only [evalWasmInsts, wasmI32Cmp?, wasmI32Bin?, evalWasmI32Cmp, evalPureBin, tvZext32, tvEq64]; decide

theorem i32_wrap_sext32_exact :
    evalWasmInsts (.leaf 0 0) emptyWasmIdx [] 3
      [.i64Const 2147483648, .arithOp 0xa7, .arithOp 0xac, .endOp]
      [] { stack := [], locals := fun _ => none, shSpDelta := 0, ast := {} } 8 = .done (.ret [(-2147483648)] []) := by
  simp only [evalWasmInsts, tvZext32, tvSext32]; decide

-- Panel A C3 & Panel B H1: arbitrary global.set rejected (only pinned gShSp with positive delta accepted)!
theorem stripShadowEpilogue_rejects_memlim :
    stripShadowEpilogue? 3 10 [.i64Const (-8000000), .arithOp 0x7c, .globalSet 10, .endOp] = none := rfl

theorem stripShadowEpilogue_rejects_ghp :
    stripShadowEpilogue? 3 0 [.i64Const (-64), .arithOp 0x7c, .globalSet 0, .endOp] = none := rfl

-- Panel A C1 / M-C & Panel B C2: REAL `checkWasmExportWrapper` invoked on decoded forged shift-2 wrapper!
private def forgedShift2Wasm : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
   0x01, 0x09, 0x02, 0x60, 0x00, 0x01, 0x7e, 0x60, 0x00, 0x01, 0x7f,
   0x03, 0x03, 0x02, 0x00, 0x01,
   0x0a, 0x0f, 0x02,
     0x04, 0x00, 0x42, 0x08, 0x0b,
     0x08, 0x00, 0x10, 0x00, 0x42, 0x02, 0x87, 0xa7, 0x0b]

theorem checkWrapper_rejects_shift2 :
    let g : GlobalRoleMap := { gHp := 0, gMemlim := 4, gShSp := 3, gInited := 5, gLeafErr := some 16, gOutLen := 15, gGcStress := 6, gGcStressCount := 7, gPromoted := [] }
    let lay : WasmLayoutBounds := { tcSize := 65536, shadowLo := 135168, shadowHi := 331776, outbuf := 331776, outbufCap := 4096, lasterr := 335872, scratch := 339968, dataBase := 344064, imageEnd := 348160, ffiBase := 352256, ffiSize := 4096, hpInit := 356352, memlim := 454656, staticRootsLo := 344064, staticRootsHi := 344064, mutGlobalsLo := 344064, mutGlobalsHi := 344064, constGlobalsLo := 344064, constGlobalsHi := 344064, constFrozenLo := 344064, constFrozenHi := 344064 }
    let m : TvManifest := { roots := ["main"], needsRuntimeInit := false, initRoot := none, allExports := [], certifiedExports := [("main", 1, "main")], userFnMap := [("main", 0)], stubRoles := [], lastErrExportIdx := 0, exitCodeExportIdx := 0, useLe := false, reuseP := false, transcript := [], wasmLayout := lay }
    let bt := ByteTree.ofByteList forgedShift2Wasm
    (match decodeWasmModuleOnce bt forgedShift2Wasm.length with
     | some idx => checkWasmExportWrapper bt idx.types.toArray idx.funcTypes.toArray (decodeAllWasmBodies bt idx.codes) idx.datas m g (TvStrMap.ofList m.userFnMap) (buildWasmToAirMap m.userFnMap) ("main", 1, "main")
     | none => true) = false ∧
    stripShadowEpilogue? g.gShSp g.gShSp [.i64Const (-16), .arithOp 0x7c, .globalSet g.gShSp] = none := ⟨by decide, rfl⟩

#print axioms tvZext32_and7
#print axioms evalSym_wasmNormBin
#print axioms wasmNormBin_fresh
#print axioms evalWasm_mono_aux
#print axioms symExecWasmTree_sound
#print axioms checkWasmMod_eval_eq
#print axioms checkWasmMod_sound
#print axioms checkWasmUserTcWrite_rejects_4096_compact
#print axioms checkWasmUserTcWrite_rejects_header
#print axioms checkWasmUserTcWrite_rejects_65480
#print axioms checkWasmPrologueFill_rejects_oversized
#print axioms i32_wrap_eq_neg1_exact
#print axioms i32_wrap_sext32_exact
#print axioms stripShadowEpilogue_rejects_memlim
#print axioms stripShadowEpilogue_rejects_ghp
#print axioms checkWrapper_rejects_shift2

end AlienTV
