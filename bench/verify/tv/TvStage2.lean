/-
  TvStage2.lean -- Verified Stage 2 Translation Validation Checker (AIR-L -> Physical MIR)

  Zero sorry, standard Lean axioms only (propext, Classical.choice, Quot.sound),
  zero native_decide, Init-only.

  Provides REAL physical machine-state operational semantics (`MirState`) with:
  - Physical GPR register file (`regs : RegId -> Option Int64`), stack spill slots
    (`slots : Nat -> Option Int64`), hardware condition flags (`flags : Option (Int64 x Int64)`),
    byte memory (`mem : Int64 -> UInt8`), runtime call sequence (`rtSeq`), and trace/heap state.
  - Concrete machine instructions (`movReg`, `movImm`, sequential `parCopy`, flag-clobbering
    `aluBin`/`aluImm`/`aluUn`, `madd`/`msub`, `lea`, `divS`/`remS`, `cmpReg`/`cmpImm`,
    `testReg`/`testImm`, `loadMem`/`loadMemX`/`storeMem`, `spill`/`reload`, `tcStore`,
    `callDirect`, `callRt`, `gcSafepoint`, checks).
  - Concrete hardware-faithful CFG terminators (`ret`, `jmp`, `jcc` preserving live registers
    and stack spill slots across branches, `tailcall`, `trap`).
  - Full ABI checks: `argRegs`, `retReg`, `calleeSaved` preservation, 16-byte stack alignment,
    `checkNativeTcWrite` rejecting reserved header/guard slots (e.g. offset 65480),
    `checkParCopy` rejecting swap clobbers and live-register clobbers, and strict
    flag preservation across `cmp`/`test` -> `jcc`.
  - Complete cutpoint `SymTree` symbolic simulation (`symExecMirTree`, `checkStage2Mod`)
    with two-way soundness theorem `checkStage2Mod_eval_eq` & `checkStage2Mod_sound`
    (supporting multi-block CFGs, loop inversion, branch-polarity flips, and spills/reloads!).
-/

import TvSemantics

namespace AlienTV

/-- Concrete target ABI specification (x86-64 System V / AArch64 AAPCS64). -/
structure TargetAbi where
  name : String
  argRegs : List RegId
  retReg : RegId
  calleeSaved : List RegId
  tcSize : Nat := 65536
  retAddrBytes : Nat := 8
  deriving Repr, BEq, DecidableEq

def x64Abi : TargetAbi :=
  -- System V x86-64 callee-saved GPRs: rbx (3), rbp (5), r12 (12), r13 (13), r14 (14), r15 (15).
  { name := "x86-64", argRegs := [7, 6, 2, 1, 8, 9], retReg := 0,
    calleeSaved := [3, 5, 12, 13, 14, 15], tcSize := 65536, retAddrBytes := 8 }

def a64Abi : TargetAbi :=
  -- Alien internal AArch64 ABI: x26 = nursery bump pointer (hp), x27 = heap limit (hl), x28 = thread-context (tc);
  -- callee-saved user registers are x19..x25, x29 (fp), x30 (lr).
  { name := "aarch64", argRegs := [0, 1, 2, 3, 4, 5, 6, 7], retReg := 0,
    calleeSaved := [19, 20, 21, 22, 23, 24, 25, 29, 30], tcSize := 65536, retAddrBytes := 0 }

/-- User-writable thread-context bounds check (rejects reserved header `[0, 512)` and guard slots `[tcSize - 128, tcSize)` such as 65480). -/
def checkNativeTcWrite (tcSize off width : Nat) : Bool :=
  width > 0 && off ≥ 512 && off + width + 128 ≤ tcSize

/-- Parallel-copy safety check: verifies sequential execution neither overwrites a later source nor clobbers any preserved live register outside `dsts`. -/
def checkParCopyAux : List (RegId × RegId) → Bool
  | [] => true
  | (dst, _) :: rest =>
      (!rest.any (fun p => p.2 == dst)) && checkParCopyAux rest

def checkParCopy (moves : List (RegId × RegId)) (preservedRegs : List RegId := []) : Bool :=
  checkParCopyAux moves &&
  preservedRegs.all (fun r => !moves.any (fun p => p.1 == r))

/-- Concrete physical machine instructions (zero embedded AIR annotations!). -/
inductive MirInst where
  | movReg (dst src : RegId)
  | movImm (dst : RegId) (imm : Int64) (clobbersFlags : Bool := false)
  | parCopy (moves : List (RegId × RegId))
  | aluBin (op : PureBinOp) (dst a b : RegId) (clobbersFlags : Bool := true)
  | aluImm (op : PureBinOp) (dst a : RegId) (imm : Int64) (clobbersFlags : Bool := true)
  | aluUn (op : PureUnOp) (dst a : RegId) (clobbersFlags : Bool := true)
  | select (dst cond t f : RegId)
  | madd (dst a b c : RegId)
  | msub (dst a b c : RegId)
  | lea (dst base : RegId) (off : Int64)
  | divS (dst a b : RegId)
  | remS (dst a b : RegId)
  | cmpReg (a b : RegId)
  | cmpImm (a : RegId) (imm : Int64)
  | testReg (a b : RegId)
  | testImm (a : RegId) (imm : Int64)
  | loadMem (dst base : RegId) (off : Int64) (width : Nat)
  | loadMemX (dst base idx : RegId) (scale off : Int64) (width : Nat)
  | storeMem (base : RegId) (off : Int64) (src : RegId) (width : Nat)
  | spill (slot : Nat) (src : RegId)
  | reload (dst : RegId) (slot : Nat)
  | tcStore (off width : Nat) (src : RegId)
  | callDirect (callee : String) (argRegs : List RegId) (retReg : RegId)
  | callRt (sym : String) (argRegs : List RegId) (retReg : RegId)
  | gcSafepoint (liveSlots : List Nat) (reloaded : List (RegId × Nat))
  | printReg (src : RegId)
  | allocReg (dst sz : RegId)
  | reuseReg (dst buf sz : RegId)
  | checkBoundsReg (dst idx len : RegId)
  | checkTagReg (dst v : RegId) (tag : Nat)
  | clobberFlags
  | clobberReg (dst : RegId) (clobbersFlags : Bool := true)
  | nop
  deriving Repr, BEq, DecidableEq

/-- Concrete physical machine terminators. -/
inductive MirTerm where
  | ret (retReg : RegId)
  | jmp (tgt : BlockId) (argRegs : List RegId)
  | jcc (condOp : PureBinOp) (tBlk fBlk : BlockId)
  | tailcall (callee : String) (argRegs : List RegId)
  | trap (kind : TrapKind)
  deriving Repr, BEq, DecidableEq

structure MirBlk where
  blkId : BlockId
  paramRegs : List RegId
  insts : List MirInst
  term : MirTerm
  deriving Repr, BEq, DecidableEq

structure MirFn where
  name : String
  paramRegs : List RegId
  frameBytes : Nat := 0
  savedCalleeRegs : List RegId := []
  blks : List MirBlk
  deriving Repr, BEq, DecidableEq

structure MirMod where
  funcs : List MirFn
  deriving Repr, BEq, DecidableEq

def findMirFn? (m : MirMod) (name : String) : Option MirFn :=
  m.funcs.find? (fun f => f.name == name)

def findMirBlk? (f : MirFn) (bid : BlockId) : Option MirBlk :=
  f.blks.find? (fun b => b.blkId == bid)

/-- O(B log B) `NatMap` MIR block index preserving exact first-match semantics of `findMirBlk?`. -/
def buildMirBlkMap : List MirBlk → NatMap MirBlk
  | [] => .empty
  | b :: rest => (buildMirBlkMap rest).insert b.blkId b

theorem buildMirBlkMap_find? (blks : List MirBlk) (bid : BlockId) :
    (buildMirBlkMap blks).find? bid = blks.find? (fun b => b.blkId == bid) := by
  induction blks with | nil => rfl | cons b rest ih =>
      simp only [buildMirBlkMap, NatMap.find?_insert, List.find?_cons]; by_cases h : bid = b.blkId
      · subst h; simp
      · have h1 : (bid == b.blkId) = false := beq_false_of_ne h
        have h2 : (b.blkId == bid) = false := beq_false_of_ne (Ne.symm h); simp [h1, h2, ih]

/-- Registers preserved across a direct or runtime call (`bl` on AArch64 clobbers LR `x30`!). -/
def abiCallPreserved (abi : TargetAbi) : List RegId :=
  if abi.name == "aarch64" then abi.calleeSaved.filter (fun r => r != 30) else abi.calleeSaved

/-- Clobber all caller-saved (non-call-preserved) registers across direct/runtime calls. -/
def clobberCallerRegs (abi : TargetAbi) (regs : RegId → Option Int64) : RegId → Option Int64 :=
  fun r => if (abiCallPreserved abi).contains r then regs r else none

/-- Base slot offset for symbolic caller callee-saved registers (strictly disjoint from AIR-L params `< 1000000`). -/
def calleeSeedBase : Nat := 1000000

/-- Seed caller's arbitrary entry values of saved callee-saved registers not overlapping `paramRegs`. -/
def seedCalleeRegsWith (callerVals : RegId → Int64) (saved params : List RegId)
    (regs : RegId → Option Int64) : RegId → Option Int64 :=
  fun r => if saved.contains r && !params.contains r then some (callerVals r) else regs r

/-- Backward-compatible alias seeding `0` for concrete `evalMirFnSt` (symbolic checking uses `.slot (calleeSeedBase + r)`!). -/
def seedCalleeRegs (saved params : List RegId) (regs : RegId → Option Int64) : RegId → Option Int64 :=
  seedCalleeRegsWith (fun _ => 0) saved params regs

/-- Physical machine execution state (regs + spill slots + hardware flags with `isTest` tag + shared AirState heap/mem/trace). -/
structure MirState where
  regs : RegId → Option Int64
  slots : Nat → Option Int64
  flags : Option (Int64 × Int64 × Bool) := none
  ast : AirState := {}

/-- Hardware-exact condition evaluation from `(fa, fbv, isTest)`:
    on AArch64, `TST` (`ANDS XZR, Xn, ...`) clears Carry (`C = 0`), whereas `CMP` (`SUBS`) sets `C = 1` on `a >=u 0`.
    Thus on AArch64 after `TST`, `b.lo` (`C==0`) and `b.ls` (`C==0||Z==1`) are ALWAYS taken (`1`),
    and `b.hs` (`C==1`) and `b.hi` (`C==1&&Z==0`) are NEVER taken (`0`)! (Kills Panel A R6 C-2!) -/
def evalMirFlagCond (abi : TargetAbi) (condOp : PureBinOp) (fa fbv : Int64) (isTest : Bool) : Int64 :=
  if abi.name == "aarch64" && isTest then
    match condOp with
    | .ltU | .leU => 1
    | .geU | .gtU => 0
    | _ => evalPureBin condOp fa fbv
  else evalPureBin condOp fa fbv

def symMirFlagCond (abi : TargetAbi) (facts : List SymExpr) (condOp : PureBinOp)
    (fa fbv : SymExpr) (isTest : Bool) : SymExpr :=
  if abi.name == "aarch64" && isTest then
    match condOp with
    | .ltU | .leU => .const 1
    | .geU | .gtU => .const 0
    | _ => normBinFacts facts condOp fa fbv
  else normBinFacts facts condOp fa fbv

def emptyRegs : RegId → Option Int64 := fun _ => none
def emptySlots : Nat → Option Int64 := fun _ => none

def regSet (regs : RegId → Option Int64) (r : RegId) (v : Int64) : RegId → Option Int64 :=
  fun u => if u == r then some v else regs u

def regUnset (regs : RegId → Option Int64) (r : RegId) : RegId → Option Int64 :=
  fun u => if u == r then none else regs u

def slotSet (slots : Nat → Option Int64) (s : Nat) (v : Int64) : Nat → Option Int64 :=
  fun u => if u == s then some v else slots u

def regBindList (regs : RegId → Option Int64) : List RegId → List Int64 → Option (RegId → Option Int64)
  | [], [] => some regs
  | r :: rs, v :: vs => regBindList (regSet regs r v) rs vs
  | _, _ => none

def evalRegList (regs : RegId → Option Int64) : List RegId → Option (List Int64)
  | [] => some []
  | r :: rs =>
      match regs r, evalRegList regs rs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

/-- Sequential execution of emitted parallel-copy moves on the physical register file! -/
def execParCopy (regs : RegId → Option Int64) : List (RegId × RegId) → Option (RegId → Option Int64)
  | [] => some regs
  | (dst, src) :: rest =>
      match regs src with
      | some v => execParCopy (regSet regs dst v) rest
      | none => none

/-- Execute GC safepoint reloads from defined stack slots into registers. -/
def execSafepoint (regs : RegId → Option Int64) (slots : Nat → Option Int64)
    (liveSlots : List Nat) (reloaded : List (RegId × Nat)) : Option (RegId → Option Int64) :=
  if liveSlots.all (fun s => (slots s).isSome) then
    let rec go (r : RegId → Option Int64) : List (RegId × Nat) → Option (RegId → Option Int64)
      | [] => some r
      | (reg, sl) :: rest =>
          match slots sl with
          | some v => go (regSet r reg v) rest
          | none => none
    go regs reloaded
  else none

-- Operational step semantics of physical MIR over `MirState` (hardware-faithful register/slot persistence across branches!).
mutual
def evalMirInsts (abi : TargetAbi) (mod : MirMod) (fn : MirFn) :
    List MirInst → MirTerm → MirState → Nat → EvalRes
  | [], term, st, fuel =>
      match term with
      | .ret r =>
          match st.regs r with
          | some v => .done (.ret [v] st.ast.trace)
          | none => .done .ub
      | .jmp tgt argRegs =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match findMirBlk? fn tgt with
              | none => .done .ub
              | some b =>
                  if argRegs.isEmpty && b.paramRegs.isEmpty then
                    evalMirInsts abi mod fn b.insts b.term { st with flags := none } fuel'
                  else
                    match evalRegList st.regs argRegs >>= regBindList st.regs b.paramRegs with
                    | some regs' => evalMirInsts abi mod fn b.insts b.term { st with regs := regs', flags := none } fuel'
                    | none => .done .ub
      | .jcc condOp tb fb =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match st.flags with
              | none => .done .ub
              | some (fa, fbv, isTest) =>
                  let cv := evalMirFlagCond abi condOp fa fbv isTest
                  let tgt := if cv != 0 then tb else fb
                  match findMirBlk? fn tgt with
                  | some b => evalMirInsts abi mod fn b.insts b.term { st with flags := none } fuel'
                  | none => .done .ub
      | .tailcall callee argRegs =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match evalRegList st.regs argRegs with
              | some argVals => evalMirFnSt abi mod callee argVals st.ast fuel'
              | none => .done .ub
      | .trap k => .done (.trap k st.ast.trace)
  | ins :: rest, term, st, fuel =>
      match ins with
      | .movReg dst src =>
          match st.regs src with
          | some v => evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst v } fuel
          | none => .done .ub
      | .movImm dst imm clob =>
          let fl' := if clob then none else st.flags
          evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst imm, flags := fl' } fuel
      | .parCopy moves =>
          match execParCopy st.regs moves with
          | some regs' => evalMirInsts abi mod fn rest term { st with regs := regs' } fuel
          | none => .done .ub
      | .aluBin op dst a b clob =>
          match st.regs a, st.regs b with
          | some va, some vb =>
              let fl' := if clob then none else st.flags
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (evalPureBin op va vb), flags := fl' } fuel
          | _, _ => .done .ub
      | .aluImm op dst a imm clob =>
          match st.regs a with
          | some va =>
              let fl' := if clob then none else st.flags
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (evalPureBin op va imm), flags := fl' } fuel
          | none => .done .ub
      | .aluUn op dst a clob =>
          match st.regs a with
          | some va =>
              let fl' := if clob then none else st.flags
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (evalPureUn op va), flags := fl' } fuel
          | none => .done .ub
      | .select dst c t f =>
          match st.regs c, st.regs t, st.regs f with
          | some vc, some vt, some vf =>
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (if vc != 0 then vt else vf) } fuel
          | _, _, _ => .done .ub
      | .madd dst a b c =>
          match st.regs a, st.regs b, st.regs c with
          | some va, some vb, some vc =>
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (tvAdd64 vc (tvMul64 va vb)) } fuel
          | _, _, _ => .done .ub
      | .msub dst a b c =>
          match st.regs a, st.regs b, st.regs c with
          | some va, some vb, some vc =>
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (tvSub64 vc (tvMul64 va vb)) } fuel
          | _, _, _ => .done .ub
      | .lea dst base off =>
          match st.regs base with
          | some vb =>
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (tvAdd64 vb off) } fuel
          | none => .done .ub
      | .divS dst a b =>
          match st.regs a, st.regs b with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.ast.trace)
              else evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (tvDivS64 va vb), flags := none } fuel
          | _, _ => .done .ub
      | .remS dst a b =>
          match st.regs a, st.regs b with
          | some va, some vb =>
              if vb == 0 then .done (.trap .divByZero st.ast.trace)
              else evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst (tvRemS64 va vb), flags := none } fuel
          | _, _ => .done .ub
      | .cmpReg a b =>
          match st.regs a, st.regs b with
          | some va, some vb =>
              evalMirInsts abi mod fn rest term { st with flags := some (va, vb, false) } fuel
          | _, _ => .done .ub
      | .cmpImm a imm =>
          match st.regs a with
          | some va =>
              evalMirInsts abi mod fn rest term { st with flags := some (va, imm, false) } fuel
          | none => .done .ub
      | .testReg a b =>
          match st.regs a, st.regs b with
          | some va, some vb =>
              evalMirInsts abi mod fn rest term { st with flags := some (tvAnd64 va vb, 0, true) } fuel
          | _, _ => .done .ub
      | .testImm a imm =>
          match st.regs a with
          | some va =>
              evalMirInsts abi mod fn rest term { st with flags := some (tvAnd64 va imm, 0, true) } fuel
          | none => .done .ub
      | .loadMem dst base off width =>
          match st.regs base with
          | some vb =>
              let rv := memReadBytes st.ast.mem (vb + off) width
              evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst rv } fuel
          | none => .done .ub
      | .loadMemX dst base idx scale off width =>
          match st.regs base, st.regs idx with
          | some vb, some vi =>
              let rv := memReadBytes st.ast.mem (vb + off + tvMul64 vi scale) width
              evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst rv } fuel
          | _, _ => .done .ub
      | .storeMem base off src width =>
          match st.regs base, st.regs src with
          | some vb, some vs =>
              let mem' := memWriteBytes st.ast.mem (vb + off) vs width
              evalMirInsts abi mod fn rest term { st with ast := { st.ast with mem := mem' } } fuel
          | _, _ => .done .ub
      | .spill sl src =>
          match st.regs src with
          | some v => evalMirInsts abi mod fn rest term { st with slots := slotSet st.slots sl v } fuel
          | none => .done .ub
      | .reload dst sl =>
          match st.slots sl with
          | some v => evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst v } fuel
          | none => .done .ub
      | .tcStore off width src =>
          match st.regs src with
          | none => .done .ub
          | some _ =>
              if checkNativeTcWrite abi.tcSize off width then
                evalMirInsts abi mod fn rest term st fuel
              else .done (.trap .tcViolation st.ast.trace)
      | .callDirect callee argRegs retReg =>
          match fuel with
          | 0 => .timeout
          | fuel' + 1 =>
              match evalRegList st.regs argRegs with
              | none => .done .ub
              | some argVals =>
                  match evalMirFnSt abi mod callee argVals st.ast fuel' with
                  | .timeout => .timeout
                  | .done .ub => .done .ub
                  | .done (.trap k tr) => .done (.trap k tr)
                  | .done (.ret rvs tr') =>
                      match rvs with
                      | [rv] =>
                          evalMirInsts abi mod fn rest term
                            { st with regs := regSet (clobberCallerRegs abi st.regs) retReg rv, flags := none, ast := { st.ast with trace := tr' } } fuel'
                      | _ => .done .ub
      | .callRt sym argRegs retReg =>
          match evalRegList st.regs argRegs with
          | none => .done .ub
          | some argVals =>
              let rv := rtCallStepVal sym argVals st.ast.rtSeq
              evalMirInsts abi mod fn rest term
                { st with regs := regSet (clobberCallerRegs abi st.regs) retReg rv, flags := none, ast := { st.ast with rtSeq := st.ast.rtSeq + 1 } } fuel
      | .gcSafepoint liveSlots reloaded =>
          match execSafepoint st.regs st.slots liveSlots reloaded with
          | some regs' => evalMirInsts abi mod fn rest term { st with regs := regs', flags := none } fuel
          | none => .done .ub
      | .printReg src =>
          match st.regs src with
          | some vv =>
              evalMirInsts abi mod fn rest term
                { st with ast := { st.ast with trace := st.ast.trace ++ [vv] } } fuel
          | none => .done .ub
      | .allocReg dst sz =>
          match st.regs sz with
          | some vs =>
              let ptr := st.ast.nextAlloc
              let nxt := ptr + (if vs.toInt > 0 then vs else 8)
              evalMirInsts abi mod fn rest term
                { st with regs := regSet st.regs dst ptr, ast := { st.ast with nextAlloc := nxt } } fuel
          | none => .done .ub
      | .reuseReg dst buf sz =>
          match st.regs buf, st.regs sz with
          | some vb, some _ =>
              evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst vb } fuel
          | _, _ => .done .ub
      | .checkBoundsReg dst idx len =>
          match st.regs idx, st.regs len with
          | some vi, some vl =>
              if vi.toInt < 0 || vi.toInt ≥ vl.toInt then .done (.trap .boundsFail st.ast.trace)
              else evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst vi } fuel
          | _, _ => .done .ub
      | .checkTagReg dst v tag =>
          match st.regs v with
          | some vv =>
              if (vv.toUInt64 &&& 7).toNat != tag then .done (.trap .tagFail st.ast.trace)
              else evalMirInsts abi mod fn rest term { st with regs := regSet st.regs dst vv } fuel
          | none => .done .ub
      | .clobberFlags =>
          evalMirInsts abi mod fn rest term { st with flags := none } fuel
      | .clobberReg dst clob =>
          let fl' := if clob then none else st.flags
          evalMirInsts abi mod fn rest term { st with regs := regUnset st.regs dst, flags := fl' } fuel
      | .nop => evalMirInsts abi mod fn rest term st fuel

def evalMirFnSt (abi : TargetAbi) (mod : MirMod) (fnName : String) (args : List Int64)
    (ast : AirState) (fuel : Nat) : EvalRes :=
  match findMirFn? mod fnName with
  | none => .done .ub
  | some fn =>
      match fn.blks with
      | [] => .done .ub
      | entry :: _ =>
          match regBindList emptyRegs fn.paramRegs args with
          | none => .done .ub
          | some regs0 =>
              evalMirInsts abi mod fn entry.insts entry.term
                { regs := seedCalleeRegs fn.savedCalleeRegs fn.paramRegs regs0, slots := emptySlots, flags := none, ast := ast } fuel
end

def evalMirFn (abi : TargetAbi) (mod : MirMod) (fnName : String) (args : List Int64)
    (trace : List Int64) (nextAlloc : Int64) (fuel : Nat) : EvalRes :=
  evalMirFnSt abi mod fnName args { trace := trace, nextAlloc := nextAlloc } fuel

/-- Non-vacuous MIR behavior predicate at arbitrary initial `ast : AirState`, separating finite observations from all-fuel divergence. -/
def MirBehavAt (ast : AirState) (abi : TargetAbi) (mod : MirMod) (fnName : String) (args : List Int64) : ExtObs → Prop
  | .fin o => ∃ fuel, evalMirFnSt abi mod fnName args ast fuel = .done o
  | .diverge => ∀ fuel, evalMirFnSt abi mod fnName args ast fuel = .timeout

def MirBehav (abi : TargetAbi) (mod : MirMod) (fnName : String) (args : List Int64) : ExtObs → Prop :=
  MirBehavAt {} abi mod fnName args

/-- Stage 2 refinement relation (`AIR-L -> Physical MIR`), universal over ALL initial states `ast : AirState`! -/
def RefinesL2Mir (optMod : AirMod) (mirMod : MirMod) (abi : TargetAbi) : Prop :=
  ∀ ast fnName args tgtObs,
    (∃ f, findFn? optMod fnName = some f) →
    ¬ AirBehavAt ast optMod fnName args (.fin .ub) →
    MirBehavAt ast abi mirMod fnName args tgtObs →
    ∃ srcObs, AirBehavAt ast optMod fnName args srcObs ∧ ObsRefines tgtObs srcObs

/-- Collect all physical registers written by a MIR instruction (ABI-aware: AArch64 `bl` clobbers `x30`/`lr`! Kills Panel B R9-C3!). -/
def mirInstWrittenRegsAbi (abi : TargetAbi) : MirInst → List RegId
  | .callDirect _ _ d | .callRt _ _ d => if abi.name == "aarch64" then [d, 30] else [d]
  | .movReg d _ | .movImm d _ _ | .aluBin _ d _ _ _ | .aluImm _ d _ _ _ | .aluUn _ d _ _
  | .select d _ _ _ | .madd d _ _ _ | .msub d _ _ _ | .lea d _ _
  | .divS d _ _ | .remS d _ _ | .loadMem d _ _ _ | .loadMemX d _ _ _ _ _
  | .reload d _ | .allocReg d _
  | .reuseReg d _ _ | .checkBoundsReg d _ _ | .checkTagReg d _ _ | .clobberReg d _ => [d]
  | .parCopy ms => ms.map Prod.fst
  | .gcSafepoint _ rels => rels.map Prod.fst
  | .cmpReg _ _ | .cmpImm _ _ | .testReg _ _ | .testImm _ _ | .storeMem _ _ _ _
  | .spill _ _ | .tcStore _ _ _ | .printReg _ | .clobberFlags | .nop => []

/-- Collect explicit operand-written registers (ABI-neutral helper). -/
def mirInstWrittenRegs : MirInst → List RegId := mirInstWrittenRegsAbi x64Abi

/-- Constant-bounded flat association-list helpers for converter-produced physical MIR (`|rm| <= #tracked_regs`,
    i.e. `<= 18` on x86-64 (16 GPRs + pseudo-regs `97`/`98`) / `<= 31` on AArch64; `|sm| <= 4 * |saved| <= 44`):
    ZERO bit-trie depth on arbitrary spill slot IDs `off`, giving strict `O(1)` per instruction/edge
    independent of slot-ID magnitude! (Kills Panel C R9-M2 / R11-M1!) -/
private def caFind : List (Nat × RegId) → Nat → Option RegId
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else caFind rest q

private def caErase : List (Nat × RegId) → Nat → List (Nat × RegId)
  | [], _ => []
  | (k, v) :: rest, q => if k == q then caErase rest q else (k, v) :: caErase rest q

private def caInsert (xs : List (Nat × RegId)) (k : Nat) (v : RegId) : List (Nat × RegId) :=
  (k, v) :: caErase xs k

private def caCountVal : List (Nat × RegId) → RegId → Nat
  | [], _ => 0
  | (_, v) :: rest, q => (if v == q then 1 else 0) + caCountVal rest q

private def caInterEq (a b : List (Nat × RegId)) : List (Nat × RegId) × Bool :=
  a.foldr (fun (k, v) (acc, ch) =>
    if caFind b k == some v then ((k, v) :: acc, ch) else (acc, true)) ([], false)

/-- Abstract callee-saved origin tracker over flat bounded association lists (`|rm| <= #physical_regs`, `|sm| <= 4 * |saved| <= 44`). -/
private def calleeStepInst (abi : TargetAbi) (st : List (Nat × RegId) × List (Nat × RegId)) (ins : MirInst) :
    List (Nat × RegId) × List (Nat × RegId) :=
  let (rm, sm) := st
  match ins with
  | .spill sl src =>
      let sm1 := caErase sm sl
      match caFind rm src with
      | some o =>
          if caCountVal sm1 o < 4 then (rm, (sl, o) :: sm1)
          else (rm, sm1) -- conservative O(1) cap: drop redundant 5th+ copy of same callee-saved origin!
      | none => (rm, sm1)
  | .reload dst sl =>
      match caFind sm sl with
      | some o => (caInsert rm dst o, sm)
      | none => (caErase rm dst, sm)
  | .movReg dst src =>
      match caFind rm src with
      | some o => (caInsert rm dst o, sm)
      | none => (caErase rm dst, sm)
  | .parCopy ms =>
      let rm' := ms.foldl (fun r0 (d, s) =>
        match caFind r0 s with | some o => caInsert r0 d o | none => caErase r0 d) rm
      (rm', sm)
  | .callDirect _ _ retReg | .callRt _ _ retReg =>
      let rm' := (abiCallPreserved abi).foldl (fun acc r =>
        if r == retReg then acc else match caFind rm r with | some o => (r, o) :: acc | none => acc) []
      (caErase rm' retReg, sm)
  | _ => ((mirInstWrittenRegsAbi abi ins).foldl caErase rm, sm)

/-- Track simultaneous `argRegs -> tb.paramRegs` register transfer across `.jmp t argRegs` (matching `regBindList` in `evalMirInsts`! Kills Panel B R11-H2!). -/
private def calleeStepJmp (rm : List (Nat × RegId)) (argRegs paramRegs : List RegId) : List (Nat × RegId) :=
  if paramRegs.isEmpty then rm
  else if argRegs.length == paramRegs.length then
    let vals := argRegs.map (caFind rm)
    (paramRegs.zip vals).foldl (fun acc (p, ov) =>
      match ov with
      | some o => caInsert acc p o
      | none => caErase acc p) rm
  else
    paramRegs.foldl caErase rm

/-- O(B) duplicate-block-ID detector (dense `Array Bool` fast path, `NatMap Unit` sparse fallback). -/
def mirBlkIdsDistinct (blks : List MirBlk) : Bool :=
  let nBlks := blks.length
  let maxBid := blks.foldl (fun a b => if b.blkId > a then b.blkId else a) 0
  if maxBid < nBlks * 2 + 8 then
    let rec goArr (seen : Array Bool) : List MirBlk → Bool
      | [] => true
      | b :: rest =>
          if seen.getD b.blkId false then false
          else goArr (seen.setIfInBounds b.blkId true) rest
    goArr (Array.replicate (maxBid + 1) false) blks
  else
    let rec goMap (seen : NatMap Unit) : List MirBlk → Bool
      | [] => true
      | b :: rest =>
          match seen.find? b.blkId with
          | some _ => false
          | none => goMap (seen.insert b.blkId ()) rest
    goMap .empty blks

/-- Strict `O(B + I)` dense-Array worklist callee-saved restoration verifier for converter-produced physical MIR
    (with `NatMap` fallback for sparse non-dense block IDs) using flat `O(1)`-size spill/register origin lists
    (`|rm| <= #physical_regs`, `|sm| <= 4 * |saved| <= 44`, bounded jump arity, ZERO `log2(off)` trie depth,
    first-match `blkArr`, exact `.jmp` `paramRegs` transfer! Kills Panel C R9-M2 & Panel B R11-H1/H2!). -/
def checkMirCalleeSaveRestore (abi : TargetAbi) (f : MirFn) : Bool :=
  if f.savedCalleeRegs.isEmpty then true
  else
    let saved := f.savedCalleeRegs
    match f.blks with
    | [] => false
    | entry :: _ =>
        let initRm : List (Nat × RegId) := saved.map (fun r => (r, r))
        let initSt : List (Nat × RegId) × List (Nat × RegId) := (initRm, [])
        let nBlks := f.blks.length
        let maxBid := f.blks.foldl (fun a b => if b.blkId > a then b.blkId else a) 0
        let maxSteps := nBlks * (saved.length * 5 + 8) + f.blks.foldl (fun a b => a + b.insts.length) 0 * 2 + 16
        if maxBid < nBlks * 2 + 8 then
          -- Dense block-ID fast path: first-match `O(B)` Array construction + `O(1)` Array worklist transitions!
          let blkArr : Array (Option MirBlk) :=
            f.blks.foldl (fun arr b =>
              match (arr[b.blkId]?).join with
              | some _ => arr
              | none => arr.setIfInBounds b.blkId (some b)) (Array.replicate (maxBid + 1) none)
          let initIn : Array (Option (List (Nat × RegId) × List (Nat × RegId))) :=
            (Array.replicate (maxBid + 1) none).setIfInBounds entry.blkId (some initSt)
          let propEdge (tgt : BlockId) (outSt : List (Nat × RegId) × List (Nat × RegId))
              (st : Array (Option (List (Nat × RegId) × List (Nat × RegId))) × List BlockId) :
              Array (Option (List (Nat × RegId) × List (Nat × RegId))) × List BlockId :=
            let (inA, wl) := st
            if tgt ≤ maxBid then
              match inA[tgt]? with
              | some none => (inA.setIfInBounds tgt (some outSt), tgt :: wl)
              | some (some prev) =>
                  let (rm', rc) := caInterEq prev.1 outSt.1
                  let (sm', sc) := caInterEq prev.2 outSt.2
                  if rc || sc then (inA.setIfInBounds tgt (some (rm', sm')), tgt :: wl)
                  else (inA, wl)
              | none => (inA, wl)
            else (inA, wl)
          let rec workArr : Nat → List BlockId →
              Array (Option (List (Nat × RegId) × List (Nat × RegId))) →
              Option (Array (Option (List (Nat × RegId) × List (Nat × RegId))))
            | _, [], inA => some inA
            | 0, _ :: _, _ => none
            | fuel + 1, bid :: wlRest, inA =>
                match (blkArr[bid]?).join, (inA[bid]?).join with
                | some b, some st0 =>
                    let st1 := b.insts.foldl (calleeStepInst abi) st0
                    let (inA', wl') :=
                      match b.term with
                      | .jmp t argRegs =>
                          let stJmp := match (blkArr[t]?).join with
                            | some tb => (calleeStepJmp st1.1 argRegs tb.paramRegs, st1.2)
                            | none => st1
                          propEdge t stJmp (inA, wlRest)
                      | .jcc _ tb fb => propEdge fb st1 (propEdge tb st1 (inA, wlRest))
                      | _ => (inA, wlRest)
                    workArr fuel wl' inA'
                | _, _ => workArr fuel wlRest inA
          match workArr maxSteps [entry.blkId] initIn with
          | none => false
          | some finalIn =>
              f.blks.all (fun b =>
                match (finalIn[b.blkId]?).join with
                | none => true
                | some st0 =>
                    let st1 := b.insts.foldl (calleeStepInst abi) st0
                    match b.term with
                    | .ret _ | .tailcall _ _ => saved.all (fun r => caFind st1.1 r == some r)
                    | _ => true)
        else
          -- Sparse non-dense block-ID fallback: `O((B + I) log B)` via `NatMap`.
          let blkMap := buildMirBlkMap f.blks
          let initIn : NatMap (List (Nat × RegId) × List (Nat × RegId)) :=
            NatMap.empty.insert entry.blkId initSt
          let propEdge (tgt : BlockId) (outSt : List (Nat × RegId) × List (Nat × RegId))
              (st : NatMap (List (Nat × RegId) × List (Nat × RegId)) × List BlockId) :
              NatMap (List (Nat × RegId) × List (Nat × RegId)) × List BlockId :=
            let (inM, wl) := st
            match inM.find? tgt with
            | none => (inM.insert tgt outSt, tgt :: wl)
            | some prev =>
                let (rm', rc) := caInterEq prev.1 outSt.1
                let (sm', sc) := caInterEq prev.2 outSt.2
                if rc || sc then (inM.insert tgt (rm', sm'), tgt :: wl)
                else (inM, wl)
          let rec work : Nat → List BlockId → NatMap (List (Nat × RegId) × List (Nat × RegId)) →
              Option (NatMap (List (Nat × RegId) × List (Nat × RegId)))
            | _, [], inM => some inM
            | 0, _ :: _, _ => none
            | fuel + 1, bid :: wlRest, inM =>
                match blkMap.find? bid, inM.find? bid with
                | some b, some st0 =>
                    let st1 := b.insts.foldl (calleeStepInst abi) st0
                    let (inM', wl') :=
                      match b.term with
                      | .jmp t argRegs =>
                          let stJmp := match blkMap.find? t with
                            | some tb => (calleeStepJmp st1.1 argRegs tb.paramRegs, st1.2)
                            | none => st1
                          propEdge t stJmp (inM, wlRest)
                      | .jcc _ tb fb => propEdge fb st1 (propEdge tb st1 (inM, wlRest))
                      | _ => (inM, wlRest)
                    work fuel wl' inM'
                | _, _ => work fuel wlRest inM
          match work maxSteps [entry.blkId] initIn with
          | none => false
          | some finalIn =>
              f.blks.all (fun b =>
                match finalIn.find? b.blkId with
                | none => true
                | some st0 =>
                    let st1 := b.insts.foldl (calleeStepInst abi) st0
                    match b.term with
                    | .ret _ | .tailcall _ _ => saved.all (fun r => caFind st1.1 r == some r)
                    | _ => true)

/-- Verify ABI frame alignment, distinct block IDs, callee-saved register preservation (incl. block `paramRegs`!)
    & exact restoration for a MIR function. -/
def checkMirFnAbi (abi : TargetAbi) (f : MirFn) : Bool :=
  let paramOk := f.paramRegs == abi.argRegs.take f.paramRegs.length
  let aligned := (f.frameBytes + f.savedCalleeRegs.length * 8 + abi.retAddrBytes) % 16 == 0
  let written := (f.blks.map (fun b => b.paramRegs ++ (b.insts.map (mirInstWrittenRegsAbi abi)).flatten)).flatten
  let calleeOk := written.all (fun r => !abi.calleeSaved.contains r || f.savedCalleeRegs.contains r)
  let savedValid := varsDistinct f.savedCalleeRegs && f.savedCalleeRegs.all (fun r => abi.calleeSaved.contains r)
  let retOk := f.blks.all (fun b => match b.term with | .ret r => r == abi.retReg | _ => true)
  paramOk && aligned && mirBlkIdsDistinct f.blks && calleeOk && savedValid && retOk && checkMirCalleeSaveRestore abi f

/-! ### Cutpoint Symbolic Execution of Physical MIR (`symExecMirTree`) -/

def symExecParCopy (rm : NatMap SymExpr) : List (RegId × RegId) → Option (NatMap SymExpr)
  | [] => some rm
  | (dst, src) :: rest =>
      match rm.find? src with
      | some es => symExecParCopy (rm.insert dst es) rest
      | none => none

/-- Reject provably raw/untagged values stored into a GC-counted safepoint slot (M14). -/
def symExprGcSlotOk : SymExpr → Bool
  | .const v => (v.toUInt64 &&& 7 == 0) || v == 7 || v.toUInt64 ≥ 4096
  | .bin .shrS _ _ | .bin .shrU _ _ => false
  | _ => true

def symExecSafepoint (rm sm : NatMap SymExpr) (liveSlots : List Nat) (reloaded : List (RegId × Nat)) :
    Option (NatMap SymExpr) :=
  if liveSlots.all (fun s => match sm.find? s with | some e => symExprGcSlotOk e | none => false) then
    let rec go (r : NatMap SymExpr) : List (RegId × Nat) → Option (NatMap SymExpr)
      | [] => some r
      | (reg, sl) :: rest =>
          match sm.find? sl with
          | some es => go (r.insert reg es) rest
          | none => none
    go rm reloaded
  else none

/-- Cutpoint descriptor for Stage 2: `(airCutId, mirCutId, liveParamRegsAtMirCut)`. -/
structure Stage2CutSpec where
  airCut : BlockId
  mirCut : BlockId
  liveRegs : List RegId := []
  deriving Repr, BEq, DecidableEq

structure Stage2FnWitness where
  fnName : String
  cutpoints : List Stage2CutSpec := []
  maxDepth : Nat := 32
  deriving Repr, BEq, DecidableEq

structure Stage2Witness where
  fnNames : List String := []
  fnWits : List Stage2FnWitness := []
  deriving Repr, BEq, DecidableEq

def findMirCut? (cuts : List Stage2CutSpec) (mid : BlockId) : Option Stage2CutSpec :=
  cuts.find? (fun c => c.mirCut == mid)

/-- O(C log C) `NatMap` cutpoint index preserving exact first-match semantics of `findMirCut?`. -/
def buildMirCutMap : List Stage2CutSpec → NatMap Stage2CutSpec
  | [] => .empty
  | c :: rest => (buildMirCutMap rest).insert c.mirCut c

theorem buildMirCutMap_find? (cuts : List Stage2CutSpec) (mid : BlockId) :
    (buildMirCutMap cuts).find? mid = cuts.find? (fun c => c.mirCut == mid) := by
  induction cuts with | nil => rfl | cons c rest ih =>
      simp only [buildMirCutMap, NatMap.find?_insert, List.find?_cons]; by_cases h : mid = c.mirCut
      · subst h; simp
      · have h1 : (mid == c.mirCut) = false := beq_false_of_ne h
        have h2 : (c.mirCut == mid) = false := beq_false_of_ne (Ne.symm h); simp [h1, h2, ih]

/-- Symbolic caller-saved register clobber across calls (keeps ONLY `abiCallPreserved abi`, clobbering AArch64 `x30`!). -/
def symClobberCallerRegs (abi : TargetAbi) (rm : NatMap SymExpr) : NatMap SymExpr :=
  (abiCallPreserved abi).foldl (fun acc r => match rm.find? r with | some e => acc.insert r e | none => acc) .empty

/-- Entry symbolic register map seeding `paramRegs` plus opaque symbolic caller values `.slot (calleeSeedBase + r)`
    for saved callee-saved registers (NEVER `.const 0`, so reading caller's leftover callee-saved reg fails verification!). -/
def initMirEntrySymMap (saved params : List RegId) : NatMap SymExpr :=
  saved.foldl (fun acc r => if params.contains r then acc else acc.insert r (.slot (calleeSeedBase + r))) (initSymMap params)

/-- Pure straight-line MIR block evaluator for O(k) diamond merging (returns updated `rm` + written regs). -/
def symExecMirPureInsts (rm : NatMap SymExpr) (facts : List SymExpr) (written : List RegId) :
    List MirInst → Option (NatMap SymExpr × List RegId)
  | [] => some (rm, written)
  | ins :: rest =>
      match ins with
      | .movReg d s =>
          match rm.find? s with
          | some es => symExecMirPureInsts (rm.insert d es) facts (d :: written) rest
          | none => none
      | .movImm d imm _ =>
          symExecMirPureInsts (rm.insert d (.const imm)) facts (d :: written) rest
      | .parCopy moves =>
          if checkParCopy moves then
            match symExecParCopy rm moves with
            | some rm' => symExecMirPureInsts rm' facts (moves.map Prod.fst ++ written) rest
            | none => none
          else none
      | .aluBin op d a b _ =>
          match rm.find? a, rm.find? b with
          | some ea, some eb =>
              symExecMirPureInsts (rm.insert d (normBinFacts facts op ea eb)) facts (d :: written) rest
          | _, _ => none
      | .aluImm op d a imm _ =>
          match rm.find? a with
          | some ea =>
              symExecMirPureInsts (rm.insert d (normBinFacts facts op ea (.const imm))) facts (d :: written) rest
          | none => none
      | .aluUn op d a _ =>
          match rm.find? a with
          | some ea =>
              symExecMirPureInsts (rm.insert d (normUn op ea)) facts (d :: written) rest
          | none => none
      | .select d c t f =>
          match rm.find? c, rm.find? t, rm.find? f with
          | some ec, some et, some ef =>
              symExecMirPureInsts (rm.insert d (normSelect ec et ef)) facts (d :: written) rest
          | _, _, _ => none
      | .madd d a b c =>
          match rm.find? a, rm.find? b, rm.find? c with
          | some ea, some eb, some ec =>
              symExecMirPureInsts (rm.insert d (normBinFacts facts .add ec (normBinFacts facts .mul ea eb))) facts (d :: written) rest
          | _, _, _ => none
      | .msub d a b c =>
          match rm.find? a, rm.find? b, rm.find? c with
          | some ea, some eb, some ec =>
              symExecMirPureInsts (rm.insert d (normBinFacts facts .sub ec (normBinFacts facts .mul ea eb))) facts (d :: written) rest
          | _, _, _ => none
      | .lea d b off =>
          match rm.find? b with
          | some eb =>
              symExecMirPureInsts (rm.insert d (normBinFacts facts .add eb (.const off))) facts (d :: written) rest
          | none => none
      | .nop => symExecMirPureInsts rm facts written rest
      | _ => none

/-- Merge two pure MIR diamond arms on modified registers (returns `none` if any modified reg is only defined in one arm!). -/
def mergeMirRegs (ec : SymExpr) (rmT rmF : NatMap SymExpr) (base : NatMap SymExpr) :
    List RegId → Option (NatMap SymExpr)
  | [] => some base
  | r :: rs =>
      match rmT.find? r, rmF.find? r with
      | some eT, some eF => mergeMirRegs ec rmT rmF (base.insert r (normSelect ec eT eF)) rs
      | _, _ => none

/-- Structurally-recursive per-block helper for `symExecMirTree` (O(log B) indexed, O(k) pure diamond merging!). -/
def symExecMirInstsAux (abi : TargetAbi) (fn : MirFn) (blkMap : NatMap MirBlk) (cutMap : NatMap Stage2CutSpec)
    (recDepth : NatMap SymExpr → NatMap SymExpr → Option (SymExpr × SymExpr × Bool) → List SymExpr → Nat →
      List MirInst → MirTerm → Option SymTree)
    (rm : NatMap SymExpr) (sm : NatMap SymExpr) (fl : Option (SymExpr × SymExpr × Bool))
    (facts : List SymExpr) (nextEff : Nat) : List MirInst → MirTerm → Option SymTree
  | [], term =>
      match term with
      | .ret r => (rm.find? r).map (fun e => .ret [e])
      | .trap k => some (.trap k)
      | .tailcall callee argRegs => (symLookupList rm argRegs).map (.tailcall callee)
      | .jmp tgt argRegs =>
          match blkMap.find? tgt with
          | none => none
          | some b =>
              let rm'? :=
                if argRegs.isEmpty && b.paramRegs.isEmpty then some rm
                else symLookupList rm argRegs >>= symBindParams rm b.paramRegs
              match rm'? with
              | none => none
              | some rm' =>
                  match cutMap.find? tgt with
                  | some cs => (symLookupList rm' cs.liveRegs).map (.jmp tgt)
                  | none => recDepth rm' sm none facts nextEff b.insts b.term
      | .jcc condOp tb fb =>
          match fl, blkMap.find? tb, blkMap.find? fb with
          | some (fa, fbv, isTest), some bt, some bf =>
              let ec := symMirFlagCond abi facts condOp fa fbv isTest
              let mergeRes? : Option SymTree :=
                match symExecMirPureInsts rm facts [] bt.insts,
                      symExecMirPureInsts rm facts [] bf.insts,
                      bt.term, bf.term with
                | some (rmT, _), some (rmF, _), .ret rT, .ret rF =>
                    match rmT.find? rT, rmF.find? rF with
                    | some eT, some eF => some (.ret [normSelect ec eT eF])
                    | _, _ => none
                | some (rmT, wT), some (rmF, wF), .jmp j1 [], .jmp j2 [] =>
                    if j1 == j2 then
                      match blkMap.find? j1, mergeMirRegs ec rmT rmF rm (wT ++ wF) with
                      | some jBlk, some rmJ =>
                          if jBlk.paramRegs.isEmpty then
                            match cutMap.find? j1 with
                            | some cs => (symLookupList rmJ cs.liveRegs).map (.jmp j1)
                            | none => recDepth rmJ sm none facts nextEff jBlk.insts jBlk.term
                          else none
                      | _, _ => none
                    else none
                | _, _, _, _ => none
              match mergeRes? with
              | some mt => some mt
              | none =>
                  let tRes :=
                    match cutMap.find? tb with
                    | some cs => (symLookupList rm cs.liveRegs).map (.jmp tb)
                    | none => recDepth rm sm none (addCondFacts ec true facts) nextEff bt.insts bt.term
                  let fRes :=
                    match cutMap.find? fb with
                    | some cs => (symLookupList rm cs.liveRegs).map (.jmp fb)
                    | none => recDepth rm sm none (addCondFacts ec false facts) nextEff bf.insts bf.term
                  match tRes, fRes with
                  | some tt, some ft => some (normIte ec tt ft)
                  | _, _ => none
          | _, _, _ => none
  | ins :: rest, term =>
      match ins with
      | .movReg dst src =>
          match rm.find? src with
          | some es => symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst es) sm fl facts nextEff rest term
          | none => none
      | .movImm dst imm clob =>
          let fl' := if clob then none else fl
          symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.const imm)) sm fl' facts nextEff rest term
      | .parCopy moves =>
          if checkParCopy moves then
            match symExecParCopy rm moves with
            | some rm' => symExecMirInstsAux abi fn blkMap cutMap recDepth rm' sm fl facts nextEff rest term
            | none => none
          else none
      | .aluBin op dst a b clob =>
          match rm.find? a, rm.find? b with
          | some ea, some eb =>
              let fl' := if clob then none else fl
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (normBinFacts facts op ea eb)) sm fl' facts nextEff rest term
          | _, _ => none
      | .aluImm op dst a imm clob =>
          match rm.find? a with
          | some ea =>
              let fl' := if clob then none else fl
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (normBinFacts facts op ea (.const imm))) sm fl' facts nextEff rest term
          | none => none
      | .aluUn op dst a clob =>
          match rm.find? a with
          | some ea =>
              let fl' := if clob then none else fl
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (normUn op ea)) sm fl' facts nextEff rest term
          | none => none
      | .select dst c t f =>
          match rm.find? c, rm.find? t, rm.find? f with
          | some ec, some et, some ef =>
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (normSelect ec et ef)) sm fl facts nextEff rest term
          | _, _, _ => none
      | .madd dst a b c =>
          match rm.find? a, rm.find? b, rm.find? c with
          | some ea, some eb, some ec =>
              let v := normBinFacts facts .add ec (normBinFacts facts .mul ea eb)
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst v) sm fl facts nextEff rest term
          | _, _, _ => none
      | .msub dst a b c =>
          match rm.find? a, rm.find? b, rm.find? c with
          | some ea, some eb, some ec =>
              let v := normBinFacts facts .sub ec (normBinFacts facts .mul ea eb)
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst v) sm fl facts nextEff rest term
          | _, _, _ => none
      | .lea dst base off =>
          match rm.find? base with
          | some eb =>
              symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (normBinFacts facts .add eb (.const off))) sm fl facts nextEff rest term
          | none => none
      | .divS dst a b =>
          match rm.find? a, rm.find? b with
          | some ea, some eb =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm none facts (nextEff + 1) rest term).map
                (.eff (.divS ea eb))
          | _, _ => none
      | .remS dst a b =>
          match rm.find? a, rm.find? b with
          | some ea, some eb =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm none facts (nextEff + 1) rest term).map
                (.eff (.remS ea eb))
          | _, _ => none
      | .cmpReg a b =>
          match rm.find? a, rm.find? b with
          | some ea, some eb => symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm (some (ea, eb, false)) facts nextEff rest term
          | _, _ => none
      | .cmpImm a imm =>
          match rm.find? a with
          | some ea => symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm (some (ea, .const imm, false)) facts nextEff rest term
          | none => none
      | .testReg a b =>
          match rm.find? a, rm.find? b with
          | some ea, some eb =>
              symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm (some (normBinFacts facts .bitAnd ea eb, .const 0, true)) facts nextEff rest term
          | _, _ => none
      | .testImm a imm =>
          match rm.find? a with
          | some ea =>
              symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm (some (normBinFacts facts .bitAnd ea (.const imm), .const 0, true)) facts nextEff rest term
          | none => none
      | .loadMem dst base off width =>
          match rm.find? base with
          | some eb =>
              let addr := normBinFacts facts .add eb (.const off)
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term).map
                (.eff (.load addr width))
          | none => none
      | .loadMemX dst base idx scale off width =>
          match rm.find? base, rm.find? idx with
          | some eb, some ei =>
              let addr := normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term).map
                (.eff (.load addr width))
          | _, _ => none
      | .storeMem base off src width =>
          match rm.find? base, rm.find? src with
          | some eb, some es =>
              let addr := normBinFacts facts .add eb (.const off)
              (symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm fl facts (nextEff + 1) rest term).map
                (.eff (.store addr es width))
          | _, _ => none
      | .spill sl src =>
          match rm.find? src with
          | some es => symExecMirInstsAux abi fn blkMap cutMap recDepth rm (sm.insert sl es) fl facts nextEff rest term
          | none => none
      | .reload dst sl =>
          match sm.find? sl with
          | some es => symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst es) sm fl facts nextEff rest term
          | none => none
      | .tcStore off width src =>
          match rm.find? src with
          | some _ =>
              if checkNativeTcWrite abi.tcSize off width then
                symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm fl facts nextEff rest term
              else none
          | none => none
      | .callDirect callee argRegs retReg =>
          match symLookupList rm argRegs with
          | some eargs =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth ((symClobberCallerRegs abi rm).insert retReg (.eff nextEff)) sm none facts (nextEff + 1) rest term).map
                (.eff (.call callee eargs))
          | none => none
      | .callRt sym argRegs retReg =>
          match symLookupList rm argRegs with
          | some eargs =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth ((symClobberCallerRegs abi rm).insert retReg (.eff nextEff)) sm none facts (nextEff + 1) rest term).map
                (.eff (.callRt sym eargs))
          | none => none
      | .gcSafepoint liveSlots reloaded =>
          match symExecSafepoint rm sm liveSlots reloaded with
          | some rm' => symExecMirInstsAux abi fn blkMap cutMap recDepth rm' sm none facts nextEff rest term
          | none => none
      | .printReg src =>
          match rm.find? src with
          | some ev =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm fl facts (nextEff + 1) rest term).map
                (.eff (.printI64 ev))
          | none => none
      | .allocReg dst sz =>
          match rm.find? sz with
          | some es =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term).map
                (.eff (.allocFresh es))
          | none => none
      | .reuseReg dst buf sz =>
          match rm.find? buf, rm.find? sz with
          | some eb, some es =>
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term).map
                (.eff (.reuseInPlace eb es))
          | _, _ => none
      | .checkBoundsReg dst idx len =>
          match rm.find? idx, rm.find? len with
          | some ei, some el =>
              let eff := SymEff.checkBounds ei el
              if symEffAlwaysSafe eff then
                symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst ei) sm fl facts nextEff rest term
              else
                (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term).map
                  (.eff eff)
          | _, _ => none
      | .checkTagReg dst v tag =>
          if tag ≥ 8 then none
          else match rm.find? v with
          | some ev =>
              let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
              let facts' := if tag == 0 then ev :: facts else facts
              (symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.insert dst ev) sm fl facts' nextEff rest term).map
                (fun cont => normIte cond cont (.trap .tagFail))
          | none => none
      | .clobberFlags =>
          symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm none facts nextEff rest term
      | .clobberReg dst clob =>
          let fl' := if clob then none else fl
          symExecMirInstsAux abi fn blkMap cutMap recDepth (rm.erase dst) sm fl' facts nextEff rest term
      | .nop => symExecMirInstsAux abi fn blkMap cutMap recDepth rm sm fl facts nextEff rest term

def symExecMirTreeFast (abi : TargetAbi) (fn : MirFn) (blkMap : NatMap MirBlk) (cutMap : NatMap Stage2CutSpec) :
    Nat → NatMap SymExpr → NatMap SymExpr → Option (SymExpr × SymExpr × Bool) → List SymExpr → Nat →
    List MirInst → MirTerm → Option SymTree
  | 0, _, _, _, _, _, _, _ => none
  | depth + 1, rm, sm, fl, facts, nextEff, insts, term =>
      symExecMirInstsAux abi fn blkMap cutMap (symExecMirTreeFast abi fn blkMap cutMap depth) rm sm fl facts nextEff insts term

def symExecMirTree (abi : TargetAbi) (fn : MirFn) (cuts : List Stage2CutSpec)
    (depth : Nat) (rm sm : NatMap SymExpr) (fl : Option (SymExpr × SymExpr × Bool))
    (facts : List SymExpr) (nextEff : Nat) (insts : List MirInst) (term : MirTerm) : Option SymTree :=
  symExecMirTreeFast abi fn (buildMirBlkMap fn.blks) (buildMirCutMap cuts) depth rm sm fl facts nextEff insts term

private theorem symExecMirTreeFast_eq (abi : TargetAbi) (fn : MirFn) (cuts : List Stage2CutSpec) (depth : Nat)
    (rm sm : NatMap SymExpr) (fl : Option (SymExpr × SymExpr × Bool)) (facts : List SymExpr) (nextEff : Nat)
    (insts : List MirInst) (term : MirTerm) :
    symExecMirTreeFast abi fn (buildMirBlkMap fn.blks) (buildMirCutMap cuts) depth rm sm fl facts nextEff insts term =
    symExecMirTree abi fn cuts depth rm sm fl facts nextEff insts term := rfl

private theorem symExecMirInstsAux_eq (abi : TargetAbi) (fn : MirFn) (cuts : List Stage2CutSpec) (depth : Nat)
    (rm sm : NatMap SymExpr) (fl : Option (SymExpr × SymExpr × Bool)) (facts : List SymExpr) (nextEff : Nat)
    (insts : List MirInst) (term : MirTerm) :
    symExecMirInstsAux abi fn (buildMirBlkMap fn.blks) (buildMirCutMap cuts)
      (symExecMirTreeFast abi fn (buildMirBlkMap fn.blks) (buildMirCutMap cuts) depth) rm sm fl facts nextEff insts term =
    symExecMirTree abi fn cuts (depth + 1) rm sm fl facts nextEff insts term := rfl

private theorem symMirFlagCond_eval (abi : TargetAbi) (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hfa : Low3FactsHold slots effEnv facts) (condOp : PureBinOp) (ea eb : SymExpr) (va vb : Int64) (isTest : Bool)
    (ha : evalSym slots effEnv ea = some va) (hb : evalSym slots effEnv eb = some vb) :
    evalSym slots effEnv (symMirFlagCond abi facts condOp ea eb isTest) = some (evalMirFlagCond abi condOp va vb isTest) := by
  unfold symMirFlagCond evalMirFlagCond
  by_cases h : (abi.name == "aarch64" && isTest) = true
  . simp only [h, ite_true]; cases condOp <;> try rfl
    all_goals exact evalSym_normBinFacts slots effEnv facts hfa _ ea eb va vb ha hb
  · simp only [h, Bool.false_eq_true, ite_false]
    exact evalSym_normBinFacts slots effEnv facts hfa condOp ea eb va vb ha hb

private theorem symMirFlagCond_fresh (abi : TargetAbi) (k : Nat) (facts : List SymExpr) (condOp : PureBinOp)
    (ea eb : SymExpr) (isTest : Bool) (ha : FreshEffs k ea) (hb : FreshEffs k eb) :
    FreshEffs k (symMirFlagCond abi facts condOp ea eb isTest) := by
  unfold symMirFlagCond
  by_cases h : (abi.name == "aarch64" && isTest) = true
  . simp only [h, ite_true]; cases condOp <;> try trivial
    all_goals exact normBinFacts_fresh k facts _ ea eb ha hb
  . simp only [h, Bool.false_eq_true, ite_false]; exact normBinFacts_fresh k facts condOp ea eb ha hb

/-- O(C log C) `NatMap`-backed bijectivity check via `varsDistinct`. -/
def s2CutsBijective (cuts : List Stage2CutSpec) : Bool :=
  varsDistinct (cuts.map (·.airCut)) && varsDistinct (cuts.map (·.mirCut))

private theorem s2CutsBijective_cons (c : Stage2CutSpec) (rest : List Stage2CutSpec)
    (h : s2CutsBijective (c :: rest) = true) :
    rest.any (fun q => q.airCut == c.airCut || q.mirCut == c.mirCut) = false ∧ s2CutsBijective rest = true := by
  simp only [s2CutsBijective, List.map_cons, Bool.and_eq_true] at h ⊢
  obtain ⟨ha, hd1⟩ := varsDistinct_cons c.airCut (rest.map (·.airCut)) h.1
  obtain ⟨hm, hd2⟩ := varsDistinct_cons c.mirCut (rest.map (·.mirCut)) h.2
  refine ⟨?_, hd1, hd2⟩
  clear h hd1 hd2
  induction rest with | nil => rfl | cons q qs ih =>
      simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at ha hm
      simp only [List.any_cons, Bool.or_eq_false_iff]; have h1 : (q.airCut == c.airCut) = false := by
        cases hqa : (q.airCut == c.airCut) with
        | false => rfl | true => have heq := beq_iff_eq.mp hqa; rw [heq] at ha; simp at ha
      have h2 : (q.mirCut == c.mirCut) = false := by
        cases hqm : (q.mirCut == c.mirCut) with
        | false => rfl | true => have heq := beq_iff_eq.mp hqm; rw [heq] at hm; simp at hm
      exact ⟨⟨h1, h2⟩, ih ha.2 hm.2⟩

def resolveFnS2WitFast (witMap : TvStrMap Stage2FnWitness) (fL : AirFn) (fM : MirFn) : List Stage2CutSpec × Nat :=
  let mbMap := buildMirBlkMap fM.blks
  match witMap.find? fL.name with
  | some fw => (fw.cutpoints, fw.maxDepth)
  | none =>
      let cps :=
        (fL.blks.filterMap (fun b =>
          match mbMap.find? b.blkId with
          | some mb =>
              if b.blkId != (fL.blks.head?.map (·.blkId)).getD 0 && !mb.paramRegs.isEmpty then
                some { airCut := b.blkId, mirCut := mb.blkId, liveRegs := mb.paramRegs }
              else none
          | none => none))
      (cps, 32)

def resolveFnS2Wit (wit : Stage2Witness) (fL : AirFn) (fM : MirFn) : List Stage2CutSpec × Nat :=
  resolveFnS2WitFast (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fL fM

def checkMirCutPairFast (optMod : AirMod) (abi : TargetAbi) (fL : AirFn) (fM : MirFn)
    (fnMapL : TvStrMap AirFn) (bmL : NatMap AirBlk) (bmM : NatMap MirBlk) (cutMap : NatMap Stage2CutSpec)
    (cuts : List Stage2CutSpec) (revMap : List (BlockId × BlockId)) (dep : Nat) (cs : Stage2CutSpec) : Bool :=
  match bmL.find? cs.airCut, bmM.find? cs.mirCut with
  | some bL, some bM =>
      bL.params.length == cs.liveRegs.length &&
      varsDistinct bL.params && varsDistinct cs.liveRegs &&
      match symExecAirTreeFast optMod fL fnMapL bmL (cuts.map (·.airCut)) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term,
            symExecMirTreeFast abi fM bmM cutMap dep (initSymMap cs.liveRegs) .empty none [] 0 bM.insts bM.term with
      | some tL, some tM => symTreeEq tL (renameSymTreeCuts revMap tM)
      | _, _ => false
  | _, _ => false

def checkMirCutPair (optMod : AirMod) (abi : TargetAbi) (fL : AirFn) (fM : MirFn)
    (cuts : List Stage2CutSpec) (revMap : List (BlockId × BlockId)) (dep : Nat) (cs : Stage2CutSpec) : Bool :=
  match findBlk? fL cs.airCut, findMirBlk? fM cs.mirCut with
  | some bL, some bM =>
      bL.params.length == cs.liveRegs.length &&
      varsDistinct bL.params && varsDistinct cs.liveRegs &&
      match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term,
            symExecMirTree abi fM cuts dep (initSymMap cs.liveRegs) .empty none [] 0 bM.insts bM.term with
      | some tL, some tM => symTreeEq tL (renameSymTreeCuts revMap tM)
      | _, _ => false
  | _, _ => false

private theorem checkMirCutPairFast_eq (optMod : AirMod) (abi : TargetAbi) (fL : AirFn) (fM : MirFn)
    (cuts : List Stage2CutSpec) (revMap : List (BlockId × BlockId)) (dep : Nat) (cs : Stage2CutSpec) :
    checkMirCutPairFast optMod abi fL fM (buildAirFnMap optMod.funcs) (buildAirBlkMap fL.blks)
      (buildMirBlkMap fM.blks) (buildMirCutMap cuts) cuts revMap dep cs =
    checkMirCutPair optMod abi fL fM cuts revMap dep cs := by
  simp only [checkMirCutPairFast, checkMirCutPair, buildAirBlkMap_find?, buildMirBlkMap_find?,
             findBlk?, findMirBlk?, symExecAirTree, symExecMirTree]

def checkMirFnRefinesFast (optMod : AirMod) (abi : TargetAbi) (fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage2FnWitness) (fL : AirFn) (fM : MirFn) : Bool :=
  let (cuts, dep) := resolveFnS2WitFast witMap fL fM
  let airCuts := cuts.map (·.airCut)
  let revMap := cuts.map (fun c => (c.mirCut, c.airCut))
  let bmL := buildAirBlkMap fL.blks
  let bmM := buildMirBlkMap fM.blks
  let cutMap := buildMirCutMap cuts
  fL.name == fM.name &&
  fL.params.length == fM.paramRegs.length &&
  fL.params.length < calleeSeedBase &&
  varsDistinct fL.params && varsDistinct fM.paramRegs &&
  s2CutsBijective cuts &&
  checkMirFnAbi abi fM &&
  match fL.blks, fM.blks with
  | bL0 :: _, bM0 :: _ =>
      match symExecAirTreeFast optMod fL fnMapL bmL airCuts [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term,
            symExecMirTreeFast abi fM bmM cutMap dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 bM0.insts bM0.term with
      | some tL, some tM =>
          symTreeEq tL (renameSymTreeCuts revMap tM) &&
          cuts.all (fun cs => checkMirCutPairFast optMod abi fL fM fnMapL bmL bmM cutMap cuts revMap dep cs)
      | _, _ => false
  | _, _ => false

def checkMirFnRefines (optMod : AirMod) (abi : TargetAbi) (wit : Stage2Witness) (fL : AirFn) (fM : MirFn) : Bool :=
  checkMirFnRefinesFast optMod abi (buildAirFnMap optMod.funcs)
    (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fL fM

private theorem checkMirFnRefines_eq (optMod : AirMod) (abi : TargetAbi) (wit : Stage2Witness) (fL : AirFn) (fM : MirFn) :
    checkMirFnRefines optMod abi wit fL fM =
      let (cuts, dep) := resolveFnS2Wit wit fL fM
      let airCuts := cuts.map (·.airCut)
      let revMap := cuts.map (fun c => (c.mirCut, c.airCut))
      fL.name == fM.name &&
      fL.params.length == fM.paramRegs.length &&
      fL.params.length < calleeSeedBase &&
      varsDistinct fL.params && varsDistinct fM.paramRegs &&
      s2CutsBijective cuts &&
      checkMirFnAbi abi fM &&
      match fL.blks, fM.blks with
      | bL0 :: _, bM0 :: _ =>
          match symExecAirTree optMod fL airCuts [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term,
                symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 bM0.insts bM0.term with
          | some tL, some tM =>
              symTreeEq tL (renameSymTreeCuts revMap tM) &&
              cuts.all (checkMirCutPair optMod abi fL fM cuts revMap dep)
          | _, _ => false
      | _, _ => false := by
  unfold checkMirFnRefines checkMirFnRefinesFast resolveFnS2Wit; dsimp only
  simp only [checkMirCutPairFast_eq]; rfl

def checkModMirRefinesFast (optMod : AirMod) (abi : TargetAbi) (fnMapL : TvStrMap AirFn)
    (witMap : TvStrMap Stage2FnWitness) : List AirFn → List MirFn → Bool
  | [], [] => true
  | fL :: rL, fM :: rM =>
      checkMirFnRefinesFast optMod abi fnMapL witMap fL fM &&
      checkModMirRefinesFast optMod abi fnMapL witMap rL rM
  | _, _ => false

def checkModMirRefines (optMod : AirMod) (abi : TargetAbi) (wit : Stage2Witness) :
    List AirFn → List MirFn → Bool
  | [], [] => true
  | fL :: rL, fM :: rM => checkMirFnRefines optMod abi wit fL fM && checkModMirRefines optMod abi wit rL rM
  | _, _ => false

private theorem checkModMirRefinesFast_eq (optMod : AirMod) (abi : TargetAbi) (wit : Stage2Witness)
    (fsL : List AirFn) (fsM : List MirFn) :
    checkModMirRefinesFast optMod abi (buildAirFnMap optMod.funcs)
      (TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))) fsL fsM =
    checkModMirRefines optMod abi wit fsL fsM := by
  induction fsL generalizing fsM with | nil => cases fsM <;> rfl | cons fL rL ih =>
      cases fsM with
      | nil => rfl | cons fM rM => simp only [checkModMirRefinesFast, checkModMirRefines, checkMirFnRefines, ih]

/-- Top-level Stage 2 Translation Validation Checker (`AIR-L -> Physical MIR`), O(F log F) indexed! -/
def checkStage2Mod (optMod : AirMod) (mirMod : MirMod) (abi : TargetAbi) (wit : Stage2Witness) : Bool :=
  let fnMapL := buildAirFnMap optMod.funcs
  let witMap := TvStrMap.ofList (wit.fnWits.reverse.map (fun w => (w.fnName, w)))
  checkDirectOnlyMod optMod &&
  fnNamesDistinct (optMod.funcs.map (·.name)) &&
  fnNamesDistinct (mirMod.funcs.map (·.name)) &&
  checkModMirRefinesFast optMod abi fnMapL witMap optMod.funcs mirMod.funcs

/-! ### Complete Two-Way Soundness Proof of `checkStage2Mod` (0 sorry, standard axioms only!) -/

theorem evalMir_mono_aux (abi : TargetAbi) (mod : MirMod) :
    ∀ fuel,
      (∀ fn insts term st o fuel',
        fuel ≤ fuel' →
        evalMirInsts abi mod fn insts term st fuel = .done o →
        evalMirInsts abi mod fn insts term st fuel' = .done o) ∧
      (∀ fnName args ast o fuel',
        fuel ≤ fuel' →
        evalMirFnSt abi mod fnName args ast fuel = .done o →
        evalMirFnSt abi mod fnName args ast fuel' = .done o) := by
  intro fuel
  induction fuel using Nat.strongRecOn with | ind F ihFuel =>
      have hI : forall fn insts term st o fuel',
          F <= fuel' ->
          evalMirInsts abi mod fn insts term st F = .done o ->
          evalMirInsts abi mod fn insts term st fuel' = .done o := by
        intro fn insts
        induction insts with
        | nil =>
            intro term st o fuel' hle h; rcases F with _ | f
            . cases term <;> simp only [evalMirInsts] at h |- <;> first | exact h | cases h
            cases ihFuel f (Nat.lt_succ_self f); rename_i ihI ihF; cases fuel' with | zero => omega | succ f' =>
                have hle' := Nat.le_of_succ_le_succ hle; cases term with
                | ret _ | trap _ => simpa [evalMirInsts] using h | jmp tgt argRegs =>
                    simp only [evalMirInsts] at h |-; cases hb : findMirBlk? fn tgt <;> simp only [hb] at h |-
                    · exact h
                    · cases he : (argRegs.isEmpty && _) <;> simp only [he, ite_true, Bool.false_eq_true, ite_false] at h ⊢
                      · cases hr : (evalRegList st.regs argRegs >>= regBindList st.regs _) <;> simp only [hr] at h ⊢
                        · exact h
                        · exact ihI fn _ _ _ o f' hle' h
                      · exact ihI fn _ _ _ o f' hle' h
                | jcc condOp tb fb =>
                    simp only [evalMirInsts] at h |-; cases hfl : st.flags <;> simp only [hfl] at h |-
                    · exact h
                    · cases hb : findMirBlk? fn _ <;> simp only [hb] at h ⊢
                      · exact h
                      · exact ihI fn _ _ _ o f' hle' h
                | tailcall callee argRegs =>
                    simp only [evalMirInsts] at h |-; cases ha : evalRegList st.regs argRegs <;> simp only [ha] at h |-
                    · exact h
                    · exact ihF callee _ st.ast o f' hle' h
        | cons ins rest ih =>
            intro term st o fuel' hle h; cases ins with
            | movReg d s =>
                simp only [evalMirInsts] at h |-; cases hr : st.regs s <;> simp only [hr] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | movImm d imm cl => simp only [evalMirInsts] at h |-; exact ih term _ o fuel' hle h | parCopy ms =>
                simp only [evalMirInsts] at h |-; cases hp : execParCopy st.regs ms <;> simp only [hp] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | aluBin op d a b cl =>
                simp only [evalMirInsts] at h ⊢
                cases ha : st.regs a <;> cases hb : st.regs b <;> simp only [ha, hb] at h ⊢
                all_goals first | exact h | exact ih term _ o fuel' hle h
            | aluImm op d a imm cl =>
                simp only [evalMirInsts] at h |-; cases ha : st.regs a <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | aluUn op d a cl =>
                simp only [evalMirInsts] at h |-; cases ha : st.regs a <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | select d c t f0 | madd d c t f0 | msub d c t f0 =>
                simp only [evalMirInsts] at h ⊢
                cases ha : st.regs c <;> cases hb : st.regs t <;> cases hc : st.regs f0 <;> simp only [ha, hb, hc] at h ⊢
                all_goals first | exact h | exact ih term _ o fuel' hle h
            | lea d b off | loadMem d b off _ | cmpImm b off | testImm b off | spill _ b | printReg b | allocReg d b =>
                simp only [evalMirInsts] at h |-; cases hb : st.regs b <;> simp only [hb] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | cmpReg a b | testReg a b | loadMemX _ a b _ _ _ | storeMem a _ b _ | reuseReg _ a b =>
                simp only [evalMirInsts] at h ⊢
                cases ha : st.regs a <;> cases hb : st.regs b <;> simp only [ha, hb] at h ⊢
                all_goals first | exact h | exact ih term _ o fuel' hle h
            | divS d a b | remS d a b | checkBoundsReg d a b =>
                simp only [evalMirInsts] at h ⊢
                cases ha : st.regs a <;> cases hb : st.regs b <;> simp only [ha, hb] at h |-; all_goals try exact h
                split at h <;> split <;> try contradiction
                · exact h
                · exact ih term _ o fuel' hle h
            | reload d sl =>
                simp only [evalMirInsts] at h |-; cases hs : st.slots sl <;> simp only [hs] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | tcStore off w src =>
                simp only [evalMirInsts] at h |-; cases hs : st.regs src <;> simp only [hs] at h |-
                · exact h
                · split at h <;> split <;> try contradiction
                  · exact ih term _ o fuel' hle h
                  · exact h
            | callDirect callee argRegs retReg =>
                rcases F with _ | f
                . simp only [evalMirInsts] at h; contradiction
                cases ihFuel f (Nat.lt_succ_self f); rename_i ihI ihF; cases fuel' with | zero => omega | succ f' =>
                    have hle' := Nat.le_of_succ_le_succ hle; simp only [evalMirInsts] at h |-
                    cases ha : evalRegList st.regs argRegs with
                    | none => simp only [ha] at h |-; exact h | some argVals =>
                        simp only [ha] at h |-; cases hc : evalMirFnSt abi mod callee argVals st.ast f with
                        | timeout => simp only [hc] at h; contradiction | done co =>
                            simp only [hc] at h; rw [ihF callee argVals st.ast co f' hle' hc]; cases co with
                            | ub | trap _ _ => exact h | ret rvs tr' =>
                                cases rvs with | nil => exact h | cons rv rt =>
                                    cases rt with | nil => exact ihI fn rest term _ o f' hle' h | cons _ _ => exact h
            | callRt sym argRegs retReg =>
                simp only [evalMirInsts] at h |-; cases ha : evalRegList st.regs argRegs <;> simp only [ha] at h |-
                · exact h
                · exact ih term _ o fuel' hle h
            | gcSafepoint ls rels =>
                simp only [evalMirInsts] at h ⊢
                cases hs : execSafepoint st.regs st.slots ls rels <;> simp only [hs] at h ⊢
                · exact h
                · exact ih term _ o fuel' hle h
            | checkTagReg d v tag =>
                simp only [evalMirInsts] at h |-; cases hv : st.regs v <;> simp only [hv] at h |-
                · exact h
                · split at h <;> split <;> try contradiction
                  · exact h
                  · exact ih term _ o fuel' hle h
            | clobberFlags => simp only [evalMirInsts] at h ⊢; exact ih term _ o fuel' hle h
            | clobberReg _ _ => simp only [evalMirInsts] at h ⊢; exact ih term _ o fuel' hle h
            | nop => simp only [evalMirInsts] at h ⊢; exact ih term st o fuel' hle h
      refine (.intro hI ?_); intro fnName args ast o fuel' hle h
      simp only [evalMirFnSt] at h |-; cases hf : findMirFn? mod fnName with
      | none => simp only [hf] at h |-; exact h | some fn =>
          simp only [hf] at h |-; cases hb : fn.blks with | nil => simp only [hb] at h |-; exact h | cons entry _ =>
              simp only [hb] at h |-; cases hr : regBindList emptyRegs fn.paramRegs args with
              | none => simp only [hr] at h ⊢; exact h
              | some regs0 => simp only [hr] at h ⊢; exact hI fn entry.insts entry.term _ o fuel' hle h

private def RegAgrees (slots effEnv : Nat → Option Int64) (rm : NatMap SymExpr) (regs : RegId → Option Int64) : Prop :=
  ∀ r e, rm.find? r = some e → ∃ v, evalSym slots effEnv e = some v ∧ regs r = some v

private def SlotAgrees (slots effEnv : Nat → Option Int64) (sm : NatMap SymExpr) (sl : Nat → Option Int64) : Prop :=
  ∀ s e, sm.find? s = some e → ∃ v, evalSym slots effEnv e = some v ∧ sl s = some v

private def FlagAgrees (slots effEnv : Nat → Option Int64) (fl : Option (SymExpr × SymExpr × Bool))
    (mfl : Option (Int64 × Int64 × Bool)) : Prop :=
  match fl with
  | none => True
  | some (ea, eb, isTest) =>
      ∃ va vb, evalSym slots effEnv ea = some va ∧ evalSym slots effEnv eb = some vb ∧ mfl = some (va, vb, isTest)

private theorem regAgrees_insert (slots effEnv : Nat → Option Int64) (rm : NatMap SymExpr) (regs : RegId → Option Int64)
    (hag : RegAgrees slots effEnv rm regs) (r : RegId) (e : SymExpr) (v : Int64) (he : evalSym slots effEnv e = some v) :
    RegAgrees slots effEnv (rm.insert r e) (regSet regs r v) := by
  intro u e' hf; rw [NatMap.find?_insert] at hf
  by_cases hu : u == r
  · simp [hu] at hf; subst hf; exact ⟨v, he, by simp [regSet, hu]⟩
  · simp [hu] at hf; obtain ⟨w, hw1, hw2⟩ := hag u e' hf; exact ⟨w, hw1, by simp [regSet, hu, hw2]⟩

private theorem regAgrees_stepEff (slots effEnv : Nat → Option Int64) (rm : NatMap SymExpr) (regs : RegId → Option Int64)
    (k : Nat) (hag : RegAgrees slots effEnv rm regs) (hfr : MapFresh k rm) (r : RegId) (v : Int64) :
    RegAgrees slots (fun i => if i == k then some v else effEnv i) (rm.insert r (.eff k)) (regSet regs r v) := by
  intro u e' hf; rw [NatMap.find?_insert] at hf
  by_cases hu : u == r
  · simp [hu] at hf; subst hf; exact ⟨v, by simp [evalSym], by simp [regSet, hu]⟩
  · simp [hu] at hf; obtain ⟨w, hw1, hw2⟩ := hag u e' hf
    exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv k v e' (hfr u e' hf)]; exact hw1, by simp [regSet, hu, hw2]⟩

private theorem regAgrees_clobberCaller (abi : TargetAbi) (slots effEnv : Nat → Option Int64)
    (rm : NatMap SymExpr) (regs : RegId → Option Int64)
    (hag : RegAgrees slots effEnv rm regs) :
    RegAgrees slots effEnv (symClobberCallerRegs abi rm) (clobberCallerRegs abi regs) := by
  have hgo : ∀ (cs : List RegId) (acc : NatMap SymExpr),
      (∀ r e, acc.find? r = some e → (abiCallPreserved abi).contains r = true ∧ rm.find? r = some e) →
      (∀ r, r ∈ cs → (abiCallPreserved abi).contains r = true) →
      ∀ r e, (cs.foldl (fun a k => match rm.find? k with | some x => a.insert k x | none => a) acc).find? r = some e →
        (abiCallPreserved abi).contains r = true ∧ rm.find? r = some e := by
    intro cs
    induction cs with | nil => intro acc hacc _ r e hf; exact hacc r e hf | cons c rest ih =>
        intro acc hacc hsub r e hf; simp only [List.foldl_cons] at hf
        apply ih _ _ (fun x hx => hsub x (List.Mem.tail c hx)) r e hf; intro u eu hfu; cases hrmc : rm.find? c with
        | none => simp only [hrmc] at hfu; exact hacc u eu hfu | some ec =>
            simp only [hrmc, NatMap.find?_insert] at hfu; by_cases huc : u == c
            · simp only [huc, ite_true, Option.some.injEq] at hfu; subst hfu
              have huEq : u = c := beq_iff_eq.mp huc; subst huEq; exact (.intro (hsub u (List.Mem.head rest)) hrmc)
            · simp only [huc, Bool.false_eq_true, ite_false] at hfu; exact hacc u eu hfu
  intro r e hf
  obtain ⟨hcs, hrm⟩ := hgo (abiCallPreserved abi) .empty (fun _ _ h => by cases h) (fun x hx => List.contains_iff_mem.mpr hx) r e hf
  obtain ⟨v, hv1, hv2⟩ := hag r e hrm
  exact ⟨v, hv1, by simp only [clobberCallerRegs, hcs, ite_true]; exact hv2⟩

private theorem mapFresh_clobberCaller (abi : TargetAbi) (k : Nat) (rm : NatMap SymExpr) (hfr : MapFresh k rm) :
    MapFresh k (symClobberCallerRegs abi rm) := by
  have hgo : ∀ (cs : List RegId) (acc : NatMap SymExpr),
      MapFresh k acc →
      MapFresh k (cs.foldl (fun a r => match rm.find? r with | some x => a.insert r x | none => a) acc) := by
    intro cs
    induction cs with | nil => intro acc hacc; exact hacc | cons c rest ih =>
        intro acc hacc; simp only [List.foldl_cons]; apply ih; cases hrmc : rm.find? c with
        | none => exact hacc | some ec => exact mapFresh_insert k acc hacc c ec (hfr c ec hrmc)
  exact hgo (abiCallPreserved abi) .empty (fun _ _ h => by cases h)

private theorem evalSym_normSelect_s2 (slots effEnv : Nat → Option Int64) (c t f : SymExpr)
    (vc vt vf : Int64)
    (hc : evalSym slots effEnv c = some vc)
    (ht : evalSym slots effEnv t = some vt)
    (hf : evalSym slots effEnv f = some vf) :
    evalSym slots effEnv (normSelect c t f) = some (if vc != 0 then vt else vf) :=
  evalSym_normSelect slots effEnv c t f vc vt vf hc ht hf

private theorem normSelect_fresh_s2 (nextEff : Nat) (c t f : SymExpr)
    (hc : FreshEffs nextEff c) (ht : FreshEffs nextEff t) (hf : FreshEffs nextEff f) :
    FreshEffs nextEff (normSelect c t f) :=
  normSelect_fresh nextEff c t f hc ht hf

private theorem execParCopy_keep (moves : List (RegId × RegId)) :
    ∀ (r0 r1 : RegId → Option Int64) (u : RegId),
      execParCopy r0 moves = some r1 → (moves.map Prod.fst).contains u = false → r1 u = r0 u := by
  induction moves with | nil => intro r0 r1 u h _; simp [execParCopy] at h; subst h; rfl | cons p rest ih =>
      intro r0 r1 u h hnot; simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hnot
      simp only [execParCopy] at h; cases hs : r0 p.2 with | none => simp [hs] at h | some v =>
          simp only [hs] at h; rw [ih (regSet r0 p.1 v) r1 u h hnot.2]
          simp only [regSet, hnot.1, Bool.false_eq_true, ite_false]

/-- Slot environment mapping parameter indices `< calleeSeedBase` to `args[i]?` and caller callee-saved slots
    `calleeSeedBase + r` to `some (callerVals r)` for arbitrary `callerVals : RegId → Int64`! -/
def mirSlotEnv (args : List Int64) (callerVals : RegId → Int64) (i : Nat) : Option Int64 :=
  if i < calleeSeedBase then args[i]? else some (callerVals (i - calleeSeedBase))

private theorem initSymMap_slot_lt (ps : List VarId) (k : VarId) (e : SymExpr)
    (hf : (initSymMap ps).find? k = some e) : ∃ i, i < ps.length ∧ e = .slot i := by
  have hgo : ∀ (idx : Nat) (acc : NatMap SymExpr) (qs : List VarId),
      (∀ u x, acc.find? u = some x → ∃ i, i < idx ∧ x = .slot i) →
      (initSymMap.go idx acc qs).find? k = some e → ∃ i, i < idx + qs.length ∧ e = .slot i := by
    intro idx acc qs
    induction qs generalizing idx acc with | nil => intro hacc h; simpa using hacc k e h | cons p rest ih =>
        intro hacc h; simp only [initSymMap.go] at h
        have h1 : ∀ u x, (acc.insert p (.slot idx)).find? u = some x → ∃ i, i < idx + 1 ∧ x = .slot i := by
          intro u x hu; rw [NatMap.find?_insert] at hu; cases hup : (u == p) with
          | true => simp only [hup, ite_true, Option.some.injEq] at hu; subst hu; exact ⟨idx, Nat.lt_succ_self idx, rfl⟩
          | false =>
              simp only [hup, Bool.false_eq_true, ite_false] at hu
              obtain ⟨i, hi, hx⟩ := hacc u x hu; exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
        obtain ⟨i, hi, he⟩ := ih (idx + 1) (acc.insert p (.slot idx)) h1 h
        exact ⟨i, by simpa [Nat.add_assoc, Nat.add_comm 1] using hi, he⟩
  simpa using hgo 0 .empty ps (fun _ _ h => by cases h) hf

private theorem initSymMap_agrees_mirSlotEnv (e0 : AirEnv) (ps : List VarId) (args : List Int64) (e : AirEnv)
    (callerVals : RegId → Int64) (hdist : varsDistinct ps = true) (hbind : envBindList e0 ps args = some e)
    (hlt : ps.length < calleeSeedBase) :
    SymAgrees (mirSlotEnv args callerVals) (fun _ => none) (initSymMap ps) e := by
  have hbase := initSymMap_agrees_any e0 ps args e hdist hbind
  intro v ex hf
  obtain ⟨i, hi, rfl⟩ := initSymMap_slot_lt ps v ex hf
  obtain ⟨val, hv1, hv2⟩ := hbase v (.slot i) hf
  have hlti : i < calleeSeedBase := Nat.lt_trans hi hlt
  exact ⟨val, by simpa [evalSym, mirSlotEnv, hlti] using hv1, hv2⟩

private theorem regAgrees_mirSlotEnv (params : List RegId) (args : List Int64)
    (regs0 : RegId → Option Int64) (callerVals : RegId → Int64)
    (hag0 : RegAgrees (fun i => args[i]?) (fun _ => none) (initSymMap params) regs0)
    (hlt : params.length < calleeSeedBase) :
    RegAgrees (mirSlotEnv args callerVals) (fun _ => none) (initSymMap params) regs0 := by
  intro r ex hf
  obtain ⟨i, hi, rfl⟩ := initSymMap_slot_lt params r ex hf
  obtain ⟨val, hv1, hv2⟩ := hag0 r (.slot i) hf
  have hlti : i < calleeSeedBase := Nat.lt_trans hi hlt
  exact ⟨val, by simpa [evalSym, mirSlotEnv, hlti] using hv1, hv2⟩

private theorem initMirEntrySymMap_fresh (saved params : List RegId) :
    MapFresh 0 (initMirEntrySymMap saved params) := by
  have hgo : ∀ (ss : List RegId) (acc : NatMap SymExpr),
      MapFresh 0 acc → MapFresh 0 (ss.foldl (fun a r => if params.contains r then a else a.insert r (.slot (calleeSeedBase + r))) acc) := by
    intro ss
    induction ss with | nil => intro acc hacc; exact hacc | cons s rest ih =>
        intro acc hacc; simp only [List.foldl_cons]; apply ih; cases hp : params.contains s with
        | true => simp only [ite_true]; exact hacc | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact mapFresh_insert 0 acc hacc s (.slot (calleeSeedBase + s)) trivial
  exact hgo saved (initSymMap params) (initSymMap_fresh params)

private theorem initMirEntrySymMap_agrees (saved params : List RegId) (args : List Int64)
    (regs0 : RegId → Option Int64) (callerVals : RegId → Int64)
    (hag0 : RegAgrees (fun i => args[i]?) (fun _ => none) (initSymMap params) regs0)
    (hdom : ∀ r e, (initSymMap params).find? r = some e → params.contains r = true)
    (hlt : params.length < calleeSeedBase) :
    RegAgrees (mirSlotEnv args callerVals) (fun _ => none)
      (initMirEntrySymMap saved params) (seedCalleeRegsWith callerVals saved params regs0) := by
  have hagM := regAgrees_mirSlotEnv params args regs0 callerVals hag0 hlt
  have hbase : RegAgrees (mirSlotEnv args callerVals) (fun _ => none)
      (initSymMap params) (seedCalleeRegsWith callerVals saved params regs0) := by
    intro r e hf
    obtain ⟨v, hv1, hv2⟩ := hagM r e hf
    have hp := hdom r e hf
    exact ⟨v, hv1, by simp only [seedCalleeRegsWith, hp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]; exact hv2⟩
  have hgo : ∀ (ss : List RegId) (acc : NatMap SymExpr),
      (∀ r, r ∈ ss → saved.contains r = true) →
      RegAgrees (mirSlotEnv args callerVals) (fun _ => none) acc (seedCalleeRegsWith callerVals saved params regs0) →
      RegAgrees (mirSlotEnv args callerVals) (fun _ => none)
        (ss.foldl (fun a r => if params.contains r then a else a.insert r (.slot (calleeSeedBase + r))) acc)
        (seedCalleeRegsWith callerVals saved params regs0) := by
    intro ss
    induction ss with | nil => intro acc _ hacc; exact hacc | cons s rest ih =>
        intro acc hsub hacc; simp only [List.foldl_cons]; apply ih _ (fun x hx => hsub x (List.Mem.tail s hx))
        cases hp : params.contains s with | true => simp only [ite_true]; exact hacc | false =>
            simp only [Bool.false_eq_true, ite_false]; intro r e hf; rw [NatMap.find?_insert] at hf
            cases hrs : (r == s) with
            | true =>
                simp only [hrs, ite_true, Option.some.injEq] at hf; subst hf
                have hrEq : r = s := beq_iff_eq.mp hrs; subst hrEq
                have hge : ¬ (calleeSeedBase + r < calleeSeedBase) := Nat.not_lt.mpr (Nat.le_add_right _ _)
                refine ⟨callerVals r, ?_, ?_⟩
                · simp [evalSym, mirSlotEnv, hge]
                · simp only [seedCalleeRegsWith, hsub r (List.Mem.head rest), hp, Bool.not_false, Bool.and_self, ite_true]
            | false => simp only [hrs, Bool.false_eq_true, ite_false] at hf; exact hacc r e hf
  exact hgo saved (initSymMap params) (fun x hx => List.contains_iff_mem.mpr hx) hbase

private theorem initSymMap_dom (params : List RegId) (r : RegId) (e : SymExpr)
    (hf : (initSymMap params).find? r = some e) : params.contains r = true := by
  have hgo : ∀ (idx : Nat) (acc : NatMap SymExpr) (ps : List RegId),
      (∀ u x, acc.find? u = some x → params.contains u = true) →
      (∀ u, ps.contains u = true → params.contains u = true) →
      (initSymMap.go idx acc ps).find? r = some e → params.contains r = true := by
    intro idx acc ps
    induction ps generalizing idx acc with | nil => intro hacc _ h; exact hacc r e h | cons p rest ih =>
        intro hacc hsub h
        apply ih (idx + 1) (acc.insert p (.slot idx)) _ (fun u hu => hsub u (by simp only [List.contains_cons, hu, Bool.or_true])) h
        intro u x hux; rw [NatMap.find?_insert] at hux; cases hup : (u == p) with
        | true => have huEq : u = p := beq_iff_eq.mp hup; subst huEq; exact hsub u (by simp)
        | false => simp only [hup, Bool.false_eq_true, ite_false] at hux; exact hacc u x hux
  exact hgo 0 .empty params (fun _ _ h => by cases h) (fun _ h => h) hf

private theorem regAgrees_stepEff_keep (slots effEnv : Nat → Option Int64) (rm : NatMap SymExpr) (regs : RegId → Option Int64)
    (k : Nat) (hag : RegAgrees slots effEnv rm regs) (hfr : MapFresh k rm) (v : Int64) :
    RegAgrees slots (fun i => if i == k then some v else effEnv i) rm regs := by
  intro u e' hf; obtain ⟨w, hw1, hw2⟩ := hag u e' hf
  exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv k v e' (hfr u e' hf)]; exact hw1, hw2⟩

private theorem slotAgrees_stepEff (slots effEnv : Nat → Option Int64) (sm : NatMap SymExpr) (sl : Nat → Option Int64)
    (k : Nat) (hag : SlotAgrees slots effEnv sm sl) (hfr : MapFresh k sm) (v : Int64) :
    SlotAgrees slots (fun i => if i == k then some v else effEnv i) sm sl := by
  intro u e' hf; obtain ⟨w, hw1, hw2⟩ := hag u e' hf
  exact ⟨w, by rw [evalSym_setEff_irrel slots effEnv k v e' (hfr u e' hf)]; exact hw1, hw2⟩

private def FlagFresh (k : Nat) : Option (SymExpr × SymExpr × Bool) → Prop
  | none => True
  | some (a, b, _) => FreshEffs k a ∧ FreshEffs k b

private theorem flagAgrees_stepEff (slots effEnv : Nat → Option Int64) (fl : Option (SymExpr × SymExpr × Bool))
    (mfl : Option (Int64 × Int64 × Bool)) (k : Nat) (v : Int64)
    (hag : FlagAgrees slots effEnv fl mfl) (hfr : FlagFresh k fl) :
    FlagAgrees slots (fun i => if i == k then some v else effEnv i) fl mfl := by
  cases fl with | none => trivial | some p =>
      obtain ⟨va, vb, ha, hb, hm⟩ := hag
      exact ⟨va, vb, by rw [evalSym_setEff_irrel slots effEnv k v p.1 hfr.1]; exact ha,
             by rw [evalSym_setEff_irrel slots effEnv k v p.2.1 hfr.2]; exact hb, hm⟩

private theorem symLookupList_reg (slots effEnv : Nat → Option Int64) (rm : NatMap SymExpr) (regs : RegId → Option Int64)
    (hag : RegAgrees slots effEnv rm regs) (rs : List RegId) (es : List SymExpr) (h : symLookupList rm rs = some es) :
    ∃ vs, es.mapM (evalSym slots effEnv) = some vs ∧ evalRegList regs rs = some vs := by
  induction rs generalizing es with
  | nil => simp [symLookupList] at h; subst h; exact (.intro ([]) (.intro rfl rfl)) | cons r rest ih =>
      simp only [symLookupList] at h; cases hr : rm.find? r with | none => simp [hr] at h | some er =>
          cases hrest : symLookupList rm rest with | none => simp [hr, hrest] at h | some es' =>
              simp only [hr, hrest, Option.some.injEq] at h; subst h
              obtain ⟨v, hve, hvr⟩ := hag r er hr
              obtain ⟨vs, hm, hrg⟩ := ih es' hrest
              exact ⟨v :: vs, by simp [List.mapM_cons, hve, hm], by simp [evalRegList, hvr, hrg]⟩

private theorem symBindParams_reg (slots effEnv : Nat → Option Int64)
    (rs : List RegId) (es : List SymExpr) (vs : List Int64) (rm rm' : NatMap SymExpr) (regs regs' : RegId → Option Int64)
    (hag : RegAgrees slots effEnv rm regs) (hm : es.mapM (evalSym slots effEnv) = some vs)
    (hsb : symBindParams rm rs es = some rm') (hrb : regBindList regs rs vs = some regs') :
    RegAgrees slots effEnv rm' regs' := by
  induction rs generalizing es vs rm regs with
  | nil =>
      cases es with
      | nil => cases vs with | nil => simp [symBindParams] at hsb; simp [regBindList] at hrb; subst hsb; subst hrb; exact hag | cons _ _ => simp [List.mapM_nil] at hm
      | cons _ _ => simp [symBindParams] at hsb
  | cons r rs ih =>
      cases es with | nil => simp [symBindParams] at hsb | cons e es' =>
          simp only [List.mapM_cons] at hm; cases he : evalSym slots effEnv e with | none => simp [he] at hm | some v =>
              cases hms : es'.mapM (evalSym slots effEnv) with | none => simp [he, hms] at hm | some vs' =>
                  simp only [he, hms, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hm
                  subst hm; simp only [symBindParams] at hsb; simp only [regBindList] at hrb
                  exact ih es' vs' (rm.insert r e) (regSet regs r v) (regAgrees_insert slots effEnv rm regs hag r e v he) hms hsb hrb

private theorem regBindList_isSome_iff (r0 : RegId → Option Int64) (rs : List RegId) (vs : List Int64) :
    (regBindList r0 rs vs).isSome = (rs.length == vs.length) := by
  induction rs generalizing vs r0 with | nil => cases vs <;> rfl | cons r rs ih => cases vs <;> simp [regBindList, ih]



private theorem symExecParCopy_sound (slots effEnv : Nat → Option Int64) (rm rm' : NatMap SymExpr)
    (regs : RegId → Option Int64) (k : Nat) (ms : List (RegId × RegId))
    (hag : RegAgrees slots effEnv rm regs) (hfr : MapFresh k rm) (h : symExecParCopy rm ms = some rm') :
    ∃ regs', execParCopy regs ms = some regs' ∧ RegAgrees slots effEnv rm' regs' ∧ MapFresh k rm' := by
  induction ms generalizing rm regs with
  | nil => simp [symExecParCopy] at h; subst h; exact (.intro regs (.intro rfl (.intro hag hfr))) | cons p rest ih =>
      simp only [symExecParCopy] at h; cases hs : rm.find? p.2 with | none => simp [hs] at h | some es =>
          simp only [hs] at h; cases (hag p.2 es hs); rename_i v hpat21; cases hpat21; rename_i hve hvr
          obtain ⟨regs', hex, hag', hfr'⟩ := ih (rm.insert p.1 es) (regSet regs p.1 v)
            (regAgrees_insert slots effEnv rm regs hag p.1 es v hve)
            (mapFresh_insert k rm hfr p.1 es (hfr p.2 es hs)) h
          exact ⟨regs', by simp [execParCopy, hvr, hex], hag', hfr'⟩

private theorem symExecSafepoint_sound (slots effEnv : Nat → Option Int64) (rm rm' sm : NatMap SymExpr)
    (regs : RegId → Option Int64) (sl : Nat → Option Int64) (k : Nat)
    (ls : List Nat) (rels : List (RegId × Nat))
    (hag : RegAgrees slots effEnv rm regs) (hsag : SlotAgrees slots effEnv sm sl)
    (hfr : MapFresh k rm) (hsfr : MapFresh k sm) (h : symExecSafepoint rm sm ls rels = some rm') :
    ∃ regs', execSafepoint regs sl ls rels = some regs' ∧ RegAgrees slots effEnv rm' regs' ∧ MapFresh k rm' := by
  simp only [symExecSafepoint] at h
  cases hls : ls.all (fun s => match sm.find? s with | some e => symExprGcSlotOk e | none => false) with
  | false => simp [hls] at h
  | true =>
      simp only [hls, ite_true] at h; have hls' : ls.all (fun s => (sl s).isSome) = true := by
        rw [List.all_eq_true] at hls |-; intro s hs; have h1 := hls s hs
        cases hf : sm.find? s with
        | none => simp [hf] at h1
        | some e => obtain ⟨v, _, hvs⟩ := hsag s e hf; simp [hvs]
      have hgo : ∀ (rs : List (RegId × Nat)) (r : NatMap SymExpr) (rg : RegId → Option Int64),
          RegAgrees slots effEnv r rg → MapFresh k r →
          symExecSafepoint.go sm r rs = some rm' →
          ∃ rg', execSafepoint.go sl rg rs = some rg' ∧ RegAgrees slots effEnv rm' rg' ∧ MapFresh k rm' := by
        intro rs; induction rs with
        | nil => intro r rg hag0 hfr0 hg; simp [symExecSafepoint.go] at hg; subst hg; exact ⟨rg, rfl, hag0, hfr0⟩
        | cons p rest ih =>
            intro r rg hag0 hfr0 hg; simp only [symExecSafepoint.go] at hg; cases hsm : sm.find? p.2 with
            | none => simp [hsm] at hg | some es =>
                simp only [hsm] at hg; cases (hsag p.2 es hsm); rename_i v hpat22; cases hpat22; rename_i hve hvs
                obtain ⟨rg', hex, hag', hfr'⟩ := ih (r.insert p.1 es) (regSet rg p.1 v)
                  (regAgrees_insert slots effEnv r rg hag0 p.1 es v hve)
                  (mapFresh_insert k r hfr0 p.1 es (hsfr p.2 es hsm)) hg
                exact ⟨rg', by simp [execSafepoint.go, hvs, hex], hag', hfr'⟩
      obtain ⟨rg', hex, hag', hfr'⟩ := hgo rels rm regs hag hfr h
      exact ⟨rg', by simp [execSafepoint, hls', hex], hag', hfr'⟩

private theorem evalMirInsts_det (abi : TargetAbi) (mod : MirMod) (fn : MirFn)
    (insts : List MirInst) (term : MirTerm) (st : MirState) (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalMirInsts abi mod fn insts term st f1 = .done o1)
    (h2 : evalMirInsts abi mod fn insts term st f2 = .done o2) : o1 = o2 := by
  let fm := Nat.max f1 f2
  have hm1 := (evalMir_mono_aux abi mod f1).1 fn insts term st o1 fm (Nat.le_max_left _ _) h1
  have hm2 := (evalMir_mono_aux abi mod f2).1 fn insts term st o2 fm (Nat.le_max_right _ _) h2
  rw [hm1] at hm2; cases hm2; rfl

private theorem symExecMirPureInsts_sound (abi : TargetAbi) (mod : MirMod) (fn : MirFn)
    (slots effEnv : Nat → Option Int64) (facts : List SymExpr)
    (hfa : Low3FactsHold slots effEnv facts) (nextEff : Nat) :
    ∀ (insts : List MirInst) (rm rm' : NatMap SymExpr) (w0 w' : List RegId) (st : MirState),
      RegAgrees slots effEnv rm st.regs → MapFresh nextEff rm →
      symExecMirPureInsts rm facts w0 insts = some (rm', w') →
      ∃ regs' fl', RegAgrees slots effEnv rm' regs' ∧ MapFresh nextEff rm' ∧
        (∀ u, w'.contains u = false → w0.contains u = false → regs' u = st.regs u) ∧
        (∀ u, w0.contains u = true → w'.contains u = true) ∧
        ∀ term fuel, evalMirInsts abi mod fn insts term st fuel =
          evalMirInsts abi mod fn [] term { st with regs := regs', flags := fl' } fuel := by
  intro insts
  induction insts with
  | nil =>
      intro rm rm' w0 w' st hrag hrfr h; cases h
      exact ⟨st.regs, st.flags, hrag, hrfr, fun _ _ _ => rfl, fun _ hu => hu, fun _ _ => rfl⟩
  | cons ins rest ih =>
      intro rm rm' w0 w' st hrag hrfr h; cases ins with
      | movReg d s =>
          dsimp only [symExecMirPureInsts] at h; cases hs : rm.find? s with | none => rw [hs] at h; cases h | some es =>
              rw [hs] at h; dsimp only at h; cases (hrag s es hs); rename_i vs hpat27; cases hpat27; rename_i hse hsv
              obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w' { st with regs := regSet st.regs d vs }
                (regAgrees_insert slots effEnv rm st.regs hrag d es vs hse)
                (mapFresh_insert nextEff rm hrfr d es (hrfr s es hs)) h
              refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                rw [evalMirInsts]; rw [hsv]; exact h5 term fuel⟩
              have hne : (u == d) = false := by
                cases hud : (u == d) with
                | false => rfl
                | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
              have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
              rw [h3 u hnu hnd0]; simp [regSet, hne]
      | movImm d imm cl =>
          dsimp only [symExecMirPureInsts] at h
          obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
            { st with regs := regSet st.regs d imm, flags := if cl then none else st.flags }
            (regAgrees_insert slots effEnv rm st.regs hrag d (.const imm) imm rfl)
            (mapFresh_insert nextEff rm hrfr d (.const imm) trivial) h
          refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
            rw [evalMirInsts]; exact h5 term fuel⟩
          have hne : (u == d) = false := by
            cases hud : (u == d) with
            | false => rfl
            | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
          have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
          rw [h3 u hnu hnd0]; simp [regSet, hne]
      | parCopy moves =>
          dsimp only [symExecMirPureInsts] at h; cases hpc : checkParCopy moves with
          | false => rw [hpc] at h; cases h | true =>
              simp only [hpc, ite_true] at h; cases hrm1 : symExecParCopy rm moves with
              | none => rw [hrm1] at h; cases h | some rm1 =>
                  rw [hrm1] at h; dsimp only at h
                  obtain ⟨regs1, hex, hrag1, hrfr1⟩ := symExecParCopy_sound slots effEnv rm rm1 st.regs nextEff moves hrag hrfr hrm1
                  obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih rm1 rm' (moves.map Prod.fst ++ w0) w' { st with regs := regs1 } hrag1 hrfr1 h
                  refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_append, hu, Bool.or_true]), fun term fuel => by
                    rw [evalMirInsts]; rw [hex]; exact h5 term fuel⟩
                  have hnm : (moves.map Prod.fst).contains u = false := by
                    cases hm : (moves.map Prod.fst).contains u with
                    | false => rfl
                    | true => have hmem := h4 u (by simp only [List.contains_append, hm, Bool.true_or]); rw [hnu] at hmem; cases hmem
                  have hna : (moves.map Prod.fst ++ w0).contains u = false := by simp only [List.contains_append, hnm, hnu0, Bool.or_self]
                  rw [h3 u hnu hna]; exact execParCopy_keep moves st.regs regs1 u hex hnm
      | aluBin op d a b cl =>
          dsimp only [symExecMirPureInsts] at h; cases ha : rm.find? a with | none => rw [ha] at h; cases h | some ea =>
              cases hb : rm.find? b with | none => rw [ha, hb] at h; cases h | some eb =>
                  rw [ha, hb] at h; dsimp only at h
                  obtain ⟨va, hae, hav⟩ := hrag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
                  have hev := evalSym_normBinFacts slots effEnv facts hfa op ea eb va vb hae hbe
                  obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                    { st with regs := regSet st.regs d (evalPureBin op va vb), flags := if cl then none else st.flags }
                    (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                    (mapFresh_insert nextEff rm hrfr d _ (normBinFacts_fresh nextEff facts op ea eb (hrfr a ea ha) (hrfr b eb hb))) h
                  refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                    rw [evalMirInsts]; rw [hav, hbv]; exact h5 term fuel⟩
                  have hne : (u == d) = false := by
                    cases hud : (u == d) with
                    | false => rfl
                    | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
                  have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
                  rw [h3 u hnu hnd0]; simp [regSet, hne]
      | aluImm op d a imm cl =>
          dsimp only [symExecMirPureInsts] at h; cases ha : rm.find? a with | none => rw [ha] at h; cases h | some ea =>
              rw [ha] at h; dsimp only at h; cases (hrag a ea ha); rename_i va hpat46; cases hpat46; rename_i hae hav
              have hev := evalSym_normBinFacts slots effEnv facts hfa op ea (.const imm) va imm hae rfl
              obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                { st with regs := regSet st.regs d (evalPureBin op va imm), flags := if cl then none else st.flags }
                (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                (mapFresh_insert nextEff rm hrfr d _ (normBinFacts_fresh nextEff facts op ea (.const imm) (hrfr a ea ha) trivial)) h
              refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                rw [evalMirInsts]; rw [hav]; exact h5 term fuel⟩
              have hne : (u == d) = false := by
                cases hud : (u == d) with
                | false => rfl
                | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
              have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
              rw [h3 u hnu hnd0]; simp [regSet, hne]
      | aluUn op d a cl =>
          dsimp only [symExecMirPureInsts] at h; cases ha : rm.find? a with | none => rw [ha] at h; cases h | some ea =>
              rw [ha] at h; dsimp only at h; cases (hrag a ea ha); rename_i va hpat47; cases hpat47; rename_i hae hav
              have hev := evalSym_normUn slots effEnv op ea va hae
              obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                { st with regs := regSet st.regs d (evalPureUn op va), flags := if cl then none else st.flags }
                (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                (mapFresh_insert nextEff rm hrfr d _ (normUn_fresh nextEff op ea (hrfr a ea ha))) h
              refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                rw [evalMirInsts]; rw [hav]; exact h5 term fuel⟩
              have hne : (u == d) = false := by
                cases hud : (u == d) with
                | false => rfl
                | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
              have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
              rw [h3 u hnu hnd0]; simp [regSet, hne]
      | select d c t f0 =>
          dsimp only [symExecMirPureInsts] at h; cases hc : rm.find? c with | none => rw [hc] at h; cases h | some ec =>
              cases ht : rm.find? t with | none => rw [hc, ht] at h; cases h | some et =>
                  cases hf : rm.find? f0 with | none => rw [hc, ht, hf] at h; cases h | some ef =>
                      rw [hc, ht, hf] at h; dsimp only at h
                      obtain ⟨vc, hce, hcv⟩ := hrag c ec hc
                      obtain ⟨vt, hte, htv⟩ := hrag t et ht
                      obtain ⟨vf, hfe, hfv⟩ := hrag f0 ef hf
                      have hev := evalSym_normSelect_s2 slots effEnv ec et ef vc vt vf hce hte hfe
                      obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                        { st with regs := regSet st.regs d (if vc != 0 then vt else vf) }
                        (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                        (mapFresh_insert nextEff rm hrfr d _ (normSelect_fresh_s2 nextEff ec et ef (hrfr c ec hc) (hrfr t et ht) (hrfr f0 ef hf))) h
                      refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                        rw [evalMirInsts]; rw [hcv, htv, hfv]; exact h5 term fuel⟩
                      have hne : (u == d) = false := by
                        cases hud : (u == d) with
                        | false => rfl
                        | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
                      have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
                      rw [h3 u hnu hnd0]; simp [regSet, hne]
      | madd d a b c =>
          dsimp only [symExecMirPureInsts] at h; cases ha : rm.find? a with | none => rw [ha] at h; cases h | some ea =>
              cases hb : rm.find? b with | none => rw [ha, hb] at h; cases h | some eb =>
                  cases hc : rm.find? c with | none => rw [ha, hb, hc] at h; cases h | some ec =>
                      rw [ha, hb, hc] at h; dsimp only at h
                      obtain ⟨va, hae, hav⟩ := hrag a ea ha
                      obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
                      obtain ⟨vc, hce, hcv⟩ := hrag c ec hc
                      have hev := evalSym_normBinFacts slots effEnv facts hfa .add ec _ vc (tvMul64 va vb) hce
                        (evalSym_normBinFacts slots effEnv facts hfa .mul ea eb va vb hae hbe)
                      have hfrV := normBinFacts_fresh nextEff facts .add ec _ (hrfr c ec hc)
                        (normBinFacts_fresh nextEff facts .mul ea eb (hrfr a ea ha) (hrfr b eb hb))
                      obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                        { st with regs := regSet st.regs d (tvAdd64 vc (tvMul64 va vb)) }
                        (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                        (mapFresh_insert nextEff rm hrfr d _ hfrV) h
                      refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                        rw [evalMirInsts]; rw [hav, hbv, hcv]; exact h5 term fuel⟩
                      have hne : (u == d) = false := by
                        cases hud : (u == d) with
                        | false => rfl
                        | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
                      have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
                      rw [h3 u hnu hnd0]; simp [regSet, hne]
      | msub d a b c =>
          dsimp only [symExecMirPureInsts] at h; cases ha : rm.find? a with | none => rw [ha] at h; cases h | some ea =>
              cases hb : rm.find? b with | none => rw [ha, hb] at h; cases h | some eb =>
                  cases hc : rm.find? c with | none => rw [ha, hb, hc] at h; cases h | some ec =>
                      rw [ha, hb, hc] at h; dsimp only at h
                      obtain ⟨va, hae, hav⟩ := hrag a ea ha
                      obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
                      obtain ⟨vc, hce, hcv⟩ := hrag c ec hc
                      have hev := evalSym_normBinFacts slots effEnv facts hfa .sub ec _ vc (tvMul64 va vb) hce
                        (evalSym_normBinFacts slots effEnv facts hfa .mul ea eb va vb hae hbe)
                      have hfrV := normBinFacts_fresh nextEff facts .sub ec _ (hrfr c ec hc)
                        (normBinFacts_fresh nextEff facts .mul ea eb (hrfr a ea ha) (hrfr b eb hb))
                      obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                        { st with regs := regSet st.regs d (tvSub64 vc (tvMul64 va vb)) }
                        (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                        (mapFresh_insert nextEff rm hrfr d _ hfrV) h
                      refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                        rw [evalMirInsts]; rw [hav, hbv, hcv]; exact h5 term fuel⟩
                      have hne : (u == d) = false := by
                        cases hud : (u == d) with
                        | false => rfl
                        | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
                      have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
                      rw [h3 u hnu hnd0]; simp [regSet, hne]
      | lea d b off =>
          dsimp only [symExecMirPureInsts] at h; cases hb : rm.find? b with | none => rw [hb] at h; cases h | some eb =>
              rw [hb] at h; dsimp only at h; cases (hrag b eb hb); rename_i vb hpat66; cases hpat66; rename_i hbe hbv
              have hev := evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
              obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih _ rm' (d :: w0) w'
                { st with regs := regSet st.regs d (tvAdd64 vb off) }
                (regAgrees_insert slots effEnv rm st.regs hrag d _ _ hev)
                (mapFresh_insert nextEff rm hrfr d _ (normBinFacts_fresh nextEff facts .add eb (.const off) (hrfr b eb hb) trivial)) h
              refine ⟨regs', fl', h1, h2, fun u hnu hnu0 => ?_, fun u hu => h4 u (by simp only [List.contains_cons, hu, Bool.or_true]), fun term fuel => by
                rw [evalMirInsts]; rw [hbv]; exact h5 term fuel⟩
              have hne : (u == d) = false := by
                cases hud : (u == d) with
                | false => rfl
                | true => have hmem := h4 u (by simp only [List.contains_cons, hud, Bool.true_or]); rw [hnu] at hmem; cases hmem
              have hnd0 : (d :: w0).contains u = false := by simp only [List.contains_cons, hne, hnu0, Bool.or_self]
              rw [h3 u hnu hnd0]; simp [regSet, hne]
      | nop =>
          obtain ⟨regs', fl', h1, h2, h3, h4, h5⟩ := ih rm rm' w0 w' st hrag hrfr h
          exact ⟨regs', fl', h1, h2, h3, h4, fun term fuel => by rw [evalMirInsts]; exact h5 term fuel⟩
      | divS _ _ _ | remS _ _ _ | cmpReg _ _ | cmpImm _ _ | testReg _ _ | testImm _ _
      | loadMem _ _ _ _ | loadMemX _ _ _ _ _ _ | storeMem _ _ _ _ | spill _ _ | reload _ _
      | tcStore _ _ _ | callDirect _ _ _ | callRt _ _ _ | gcSafepoint _ _ | printReg _
      | allocReg _ _ | reuseReg _ _ _ | checkBoundsReg _ _ _ | checkTagReg _ _ _ | clobberFlags | clobberReg _ _ =>
          cases h

private theorem mergeMirRegs_sound (slots effEnv : Nat → Option Int64) (nextEff : Nat)
    (ec : SymExpr) (cv : Int64) (hce : evalSym slots effEnv ec = some cv) (hcf : FreshEffs nextEff ec)
    (rmT rmF : NatMap SymExpr) (regsT regsF : RegId → Option Int64)
    (hagT : RegAgrees slots effEnv rmT regsT) (hagF : RegAgrees slots effEnv rmF regsF)
    (hfrT : MapFresh nextEff rmT) (hfrF : MapFresh nextEff rmF) :
    ∀ (ws : List RegId) (base rmJ : NatMap SymExpr),
      (∀ u e, base.find? u = some e → ws.contains u = false →
        ∃ v, evalSym slots effEnv e = some v ∧ (if cv != 0 then regsT else regsF) u = some v) →
      MapFresh nextEff base →
      mergeMirRegs ec rmT rmF base ws = some rmJ →
      RegAgrees slots effEnv rmJ (if cv != 0 then regsT else regsF) ∧ MapFresh nextEff rmJ := by
  intro ws
  induction ws with
  | nil => intro base rmJ hbase hfrB h; cases h; exact (.intro (fun u e hu => hbase u e hu rfl) hfrB) | cons r rs ih =>
      intro base rmJ hbase hfrB h; dsimp only [mergeMirRegs] at h; cases ht : rmT.find? r with
      | none => rw [ht] at h; cases h | some eT =>
          cases hf : rmF.find? r with | none => rw [ht, hf] at h; cases h | some eF =>
              rw [ht, hf] at h; dsimp only at h
              obtain ⟨vT, hTe, hTv⟩ := hagT r eT ht
              obtain ⟨vF, hFe, hFv⟩ := hagF r eF hf
              have hsel := evalSym_normSelect_s2 slots effEnv ec eT eF cv vT vF hce hTe hFe
              have hfr' := mapFresh_insert nextEff base hfrB r _ (normSelect_fresh_s2 nextEff ec eT eF hcf (hfrT r eT ht) (hfrF r eF hf))
              apply ih (base.insert r (normSelect ec eT eF)) rmJ _ hfr' h; intro u e hu hnot
              rw [NatMap.find?_insert] at hu; cases hur : (u == r) with
              | true =>
                  simp only [hur, ite_true, Option.some.injEq] at hu; subst hu
                  have huEq : u = r := beq_iff_eq.mp hur; subst huEq
                  refine (.intro (if cv != 0 then vT else vF) (.intro hsel ?_)); cases hcvb : (cv != 0)
                  · simp only [Bool.false_eq_true, ite_false]; exact hFv
                  · simp only [ite_true]; exact hTv
              | false =>
                  simp only [hur, Bool.false_eq_true, ite_false] at hu
                  exact hbase u e hu (by simp only [List.contains_cons, hur, hnot, Bool.or_self])

set_option maxHeartbeats 1600000 in
/-- Two-way soundness of `symExecMirTree` (0 sorry!). -/
theorem symExecMirTree_sound (abi : TargetAbi) (mod : MirMod) (depth : Nat) :
    ∀ (fn : MirFn) (cuts : List Stage2CutSpec)
      (rm sm : NatMap SymExpr) (fl : Option (SymExpr × SymExpr × Bool))
      (facts : List SymExpr) (nextEff : Nat)
      (insts : List MirInst) (term : MirTerm) (tree : SymTree)
      (slots effEnv : Nat → Option Int64) (st : MirState),
      RegAgrees slots effEnv rm st.regs →
      SlotAgrees slots effEnv sm st.slots →
      FlagAgrees slots effEnv fl st.flags →
      MapFresh nextEff rm → MapFresh nextEff sm →
      FlagFresh nextEff fl →
      Low3FactsHold slots effEnv facts →
      (∀ e, e ∈ facts → FreshEffs nextEff e) →
      symExecMirTree abi fn cuts depth rm sm fl facts nextEff insts term = some tree →
      ∀ (onCall : String → List Int64 → AirState → Nat → EvalRes)
        (onCut : BlockId → List Int64 → AirState → Nat → EvalRes),
        (∀ nm as st' o f1 f2, f1 ≤ f2 → onCall nm as st' f1 = .done o → onCall nm as st' f2 = .done o) →
        (∀ cid as st' o f1 f2, f1 ≤ f2 → onCut cid as st' f1 = .done o → onCut cid as st' f2 = .done o) →
        (∀ o f1,
          (∀ nm as st' o' f', f' < f1 → evalMirFnSt abi mod nm as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
          (∀ (cs : Stage2CutSpec) (b : MirBlk) (as : List Int64) (st' : MirState) (o' : Obs) (f' : Nat), findMirCut? cuts cs.mirCut = some cs → findMirBlk? fn cs.mirCut = some b →
            evalRegList st'.regs cs.liveRegs = some as → f' < f1 →
            evalMirInsts abi mod fn b.insts b.term { st' with flags := none } f' = .done o' →
            ∃ f2, onCut cs.mirCut as st'.ast f2 = .done o') →
          evalMirInsts abi mod fn insts term st f1 = .done o →
          ∃ f2, evalSymTree onCall onCut slots nextEff effEnv tree st.ast f2 = .done o) ∧
        (∀ o f2,
          (∀ nm as st' o' f', f' < f2 → onCall nm as st' f' = .done o' → ∃ f1, evalMirFnSt abi mod nm as st' f1 = .done o') →
          (∀ (cs : Stage2CutSpec) (b : MirBlk) (as : List Int64) (st' : MirState) (o' : Obs) (f' : Nat), findMirCut? cuts cs.mirCut = some cs → findMirBlk? fn cs.mirCut = some b →
            evalRegList st'.regs cs.liveRegs = some as → f' < f2 →
            onCut cs.mirCut as st'.ast f' = .done o' →
            ∃ f1, evalMirInsts abi mod fn b.insts b.term { st' with flags := none } f1 = .done o') →
          evalSymTree onCall onCut slots nextEff effEnv tree st.ast f2 = .done o →
          ∃ f1, evalMirInsts abi mod fn insts term st f1 = .done o) := by
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsym; simp [symExecMirTree, symExecMirTreeFast] at hsym
  | succ depth ihD =>
      intro fn cuts rm sm fl facts nextEff insts; induction insts generalizing rm sm fl facts nextEff with
      | nil =>
          intro term tree slots effEnv st hrag hsag hflag hrfr hsfr hffr hfa hff hsym onCall onCut hCm hCutM
          unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym
          simp only [buildMirBlkMap_find?, buildMirCutMap_find?, symExecMirTreeFast_eq] at hsym; cases term with
          | ret r =>
              cases hr : rm.find? r with | none => simp [hr] at hsym | some er =>
                  simp only [hr, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨v, hve, hvr⟩ := hrag r er hr
                  exact ⟨fun o f1 _ _ h1 => by simp only [evalMirInsts, hvr] at h1; exact ⟨0, by simp only [evalSymTree, List.mapM_cons, List.mapM_nil, hve, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact h1⟩,
                         fun o f2 _ _ h2 => by simp only [evalSymTree, List.mapM_cons, List.mapM_nil, hve, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h2; exact ⟨0, by simp only [evalMirInsts, hvr]; exact h2⟩⟩
          | trap k =>
              simp only [Option.some.injEq] at hsym; subst hsym
              exact ⟨fun _ _ _ _ h => ⟨0, by simpa [evalMirInsts, evalSymTree] using h⟩,
                     fun _ _ _ _ h => ⟨0, by simpa [evalMirInsts, evalSymTree] using h⟩⟩
          | tailcall callee argRegs =>
              cases ha : symLookupList rm argRegs with | none => simp [ha] at hsym | some eargs =>
                  simp only [ha, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vs, hme, hvr⟩ := symLookupList_reg slots effEnv rm st.regs hrag argRegs eargs ha
                  refine ⟨?_, ?_⟩
                  . intro o f1 hC _ h1; cases f1 with
                    | zero => simp [evalMirInsts] at h1 | succ f1' =>
                        simp only [evalMirInsts, hvr] at h1
                        obtain ⟨f2, hf2⟩ := hC callee vs st.ast o f1' (Nat.lt_succ_self f1') h1
                        exact ⟨f2 + 1, by simp only [evalSymTree, hme]; exact hf2⟩
                  . intro o f2 hC _ h2; cases f2 with
                    | zero => simp [evalSymTree] at h2 | succ f2' =>
                        simp only [evalSymTree, hme] at h2
                        obtain ⟨f1, hf1⟩ := hC callee vs st.ast o f2' (Nat.lt_succ_self f2') h2
                        exact ⟨f1 + 1, by simp only [evalMirInsts, hvr]; exact hf1⟩
          | jmp tgt argRegs =>
              cases hb : findMirBlk? fn tgt with
              | none => have hb0 : fn.blks.find? (fun b => b.blkId == tgt) = none := hb; simp [hb0] at hsym | some b =>
                  have hb' : fn.blks.find? (fun b => b.blkId == tgt) = some b := hb; simp only [hb'] at hsym
                  have hStepRm : ∀ rm',
                      (if argRegs.isEmpty && b.paramRegs.isEmpty then some rm else symLookupList rm argRegs >>= symBindParams rm b.paramRegs) = some rm' →
                      ∃ regs',
                        (if argRegs.isEmpty && b.paramRegs.isEmpty then some st.regs else evalRegList st.regs argRegs >>= regBindList st.regs b.paramRegs) = some regs' ∧
                        RegAgrees slots effEnv rm' regs' ∧ MapFresh nextEff rm' := by
                    intro rm' hrm'
                    cases he : (argRegs.isEmpty && b.paramRegs.isEmpty) with
                    | true => simp only [he, ite_true, Option.some.injEq] at hrm' ⊢; subst hrm'; exact ⟨st.regs, rfl, hrag, hrfr⟩
                    | false =>
                        simp only [he, Bool.false_eq_true, ite_false, Option.bind_eq_bind] at hrm' ⊢
                        cases hla : symLookupList rm argRegs with | none => simp [hla] at hrm' | some eargs =>
                            simp only [hla, Option.bind_some] at hrm'
                            obtain ⟨vs, hme, hvr⟩ := symLookupList_reg slots effEnv rm st.regs hrag argRegs eargs hla
                            have hlen : b.paramRegs.length = vs.length :=
                              (symBindParams_len rm rm' b.paramRegs eargs hrm').trans (list_mapM_len _ eargs vs hme)
                            cases hrb : regBindList st.regs b.paramRegs vs with
                            | none => have his := regBindList_isSome_iff st.regs b.paramRegs vs; rw [hrb, hlen] at his; simp at his
                            | some regs' =>
                                exact ⟨regs', by simp [hvr, hrb],
                                       symBindParams_reg slots effEnv b.paramRegs eargs vs rm rm' st.regs regs' hrag hme hrm' hrb,
                                       symBindParams_fresh nextEff b.paramRegs eargs rm rm' hrfr (symLookupList_fresh nextEff rm hrfr argRegs eargs hla) hrm'⟩
                  cases hrm' : (if argRegs.isEmpty && b.paramRegs.isEmpty then some rm else symLookupList rm argRegs >>= symBindParams rm b.paramRegs) with
                  | none => simp only [hrm'] at hsym; cases hsym | some rm' =>
                      simp only [hrm'] at hsym
                      obtain ⟨regs', hregs', hrag', hrfr'⟩ := hStepRm rm' hrm'
                      have hJmpEq : ∀ f', evalMirInsts abi mod fn [] (.jmp tgt argRegs) st (f' + 1) =
                          evalMirInsts abi mod fn b.insts b.term { st with regs := regs', flags := none } f' := by
                        intro f'; simp only [evalMirInsts, hb]
                        cases he : (argRegs.isEmpty && b.paramRegs.isEmpty) <;> simp only [he, ite_true, Bool.false_eq_true, ite_false] at hregs' ⊢
                        · rw [hregs']
                        · cases hregs'; rfl
                      cases hcs : findMirCut? cuts tgt with
                      | some cs =>
                          have hcs0 : cuts.find? (fun c => c.mirCut == tgt) = some cs := hcs; simp only [hcs0] at hsym
                          have hmid : cs.mirCut = tgt := beq_iff_eq.mp (List.find?_some (p := fun (c : Stage2CutSpec) => c.mirCut == tgt) hcs)
                          cases hlr : symLookupList rm' cs.liveRegs with | none => simp [hlr] at hsym | some elive =>
                              simp only [hlr, Option.map_some, Option.some.injEq] at hsym; subst hsym
                              obtain ⟨vs, hme, hvr⟩ := symLookupList_reg slots effEnv rm' regs' hrag' cs.liveRegs elive hlr
                              refine ⟨?_, ?_⟩
                              . intro o f1 _ hK h1; cases f1 with
                                | zero => simp [evalMirInsts] at h1 | succ f1' =>
                                    rw [hJmpEq f1'] at h1
                                    have hcs' : findMirCut? cuts cs.mirCut = some cs := by rw [hmid]; exact hcs
                                    have hb' : findMirBlk? fn cs.mirCut = some b := by rw [hmid]; exact hb
                                    obtain ⟨f2, hf2⟩ := hK cs b vs { st with regs := regs' } o f1' hcs' hb' hvr (Nat.lt_succ_self f1') h1
                                    rw [hmid] at hf2
                                    exact ⟨f2 + 1, by simp only [evalSymTree, hme]; exact hf2⟩
                              . intro o f2 _ hK h2; cases f2 with
                                | zero => simp [evalSymTree] at h2 | succ f2' =>
                                    simp only [evalSymTree, hme] at h2
                                    have hcs' : findMirCut? cuts cs.mirCut = some cs := by rw [hmid]; exact hcs
                                    have hb' : findMirBlk? fn cs.mirCut = some b := by rw [hmid]; exact hb
                                    obtain ⟨f1', hf1⟩ := hK cs b vs { st with regs := regs' } o f2' hcs' hb' hvr (Nat.lt_succ_self f2') (by rw [hmid]; exact h2)
                                    exact ⟨f1' + 1, by rw [hJmpEq f1']; exact hf1⟩
                      | none =>
                          have hcs0 : cuts.find? (fun c => c.mirCut == tgt) = none := hcs; simp only [hcs0] at hsym
                          obtain ⟨hF, hB⟩ := ihD fn cuts rm' sm none facts nextEff b.insts b.term tree slots effEnv
                            { st with regs := regs', flags := none } hrag' hsag trivial hrfr' hsfr trivial hfa hff hsym onCall onCut hCm hCutM
                          refine ⟨?_, ?_⟩
                          . intro o f1 hC hK h1; cases f1 with
                            | zero => simp [evalMirInsts] at h1 | succ f1' =>
                                rw [hJmpEq f1'] at h1; exact hF o f1'
                                  (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                  (fun cs b0 as st' o' f' h1' h2' h3' hlt => hK cs b0 as st' o' f' h1' h2' h3' (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                          . intro o f2 hC hK h2; cases (hB o f2 hC hK h2); rename_i f1' hf1
                            exact ⟨f1' + 1, by rw [hJmpEq f1']; exact hf1⟩
          | jcc condOp tb fb =>
              cases fl with | none => simp at hsym | some fp =>
                  cases hbt : findMirBlk? fn tb with
                  | none => have hbt0 : fn.blks.find? (fun b => b.blkId == tb) = none := hbt; simp [hbt0] at hsym
                  | some bt =>
                      cases hbf : findMirBlk? fn fb with
                      | none =>
                          have hbt0 : fn.blks.find? (fun b => b.blkId == tb) = some bt := hbt
                          have hbf0 : fn.blks.find? (fun b => b.blkId == fb) = none := hbf; simp [hbt0, hbf0] at hsym
                      | some bf =>
                          have hbt' : fn.blks.find? (fun b => b.blkId == tb) = some bt := hbt
                          have hbf' : fn.blks.find? (fun b => b.blkId == fb) = some bf := hbf
                          simp only [hbt', hbf'] at hsym
                          obtain ⟨va, vb, hae, hbe, hmfl⟩ := hflag
                          let ec := symMirFlagCond abi facts condOp fp.1 fp.2.1 fp.2.2
                          have hce : evalSym slots effEnv ec = some (evalMirFlagCond abi condOp va vb fp.2.2) :=
                            symMirFlagCond_eval abi slots effEnv facts hfa condOp fp.1 fp.2.1 va vb fp.2.2 hae hbe
                          have hecFr : FreshEffs nextEff ec := symMirFlagCond_fresh abi nextEff facts condOp fp.1 fp.2.1 fp.2.2 hffr.1 hffr.2
                          cases hmrg : ((match symExecMirPureInsts rm facts [] bt.insts,
                                symExecMirPureInsts rm facts [] bf.insts,
                                bt.term, bf.term with
                              | some (rmT, _), some (rmF, _), .ret rT, .ret rF =>
                                  match rmT.find? rT, rmF.find? rF with
                                  | some eT, some eF => some (SymTree.ret [normSelect ec eT eF]) | _, _ => none
                              | some (rmT, wT), some (rmF, wF), .jmp j1 [], .jmp j2 [] =>
                                  if j1 == j2 then
                                    match fn.blks.find? (fun (b : MirBlk) => b.blkId == j1), mergeMirRegs ec rmT rmF rm (wT ++ wF) with
                                    | some jBlk, some rmJ =>
                                        if jBlk.paramRegs.isEmpty then
                                          match cuts.find? (fun (c : Stage2CutSpec) => c.mirCut == j1) with
                                          | some cs => (symLookupList rmJ cs.liveRegs).map (SymTree.jmp j1)
                                          | none => symExecMirTree abi fn cuts depth rmJ sm none facts nextEff jBlk.insts jBlk.term
                                        else none
                                    | _, _ => none
                                  else none
                              | _, _, _, _ => none) : Option SymTree) with
                        | some mt =>
                            have hmrg' : (match symExecMirPureInsts rm facts [] bt.insts, symExecMirPureInsts rm facts [] bf.insts, bt.term, bf.term with
                              | some (rmT, _), some (rmF, _), .ret rT, .ret rF =>
                                  match rmT.find? rT, rmF.find? rF with
                                  | some eT, some eF => some (SymTree.ret [normSelect (symMirFlagCond abi facts condOp fp.1 fp.2.1 fp.2.2) eT eF])
                                  | _, _ => none
                              | some (rmT, wT), some (rmF, wF), .jmp j1 [], .jmp j2 [] =>
                                  if j1 == j2 then
                                    match fn.blks.find? (fun (b : MirBlk) => b.blkId == j1), mergeMirRegs (symMirFlagCond abi facts condOp fp.1 fp.2.1 fp.2.2) rmT rmF rm (wT ++ wF) with
                                    | some jBlk, some rmJ =>
                                        if jBlk.paramRegs.isEmpty then
                                          match cuts.find? (fun (c : Stage2CutSpec) => c.mirCut == j1) with
                                          | some cs => (symLookupList rmJ cs.liveRegs).map (SymTree.jmp j1)
                                          | none => symExecMirTree abi fn cuts depth rmJ sm none facts nextEff jBlk.insts jBlk.term
                                        else none
                                    | _, _ => none
                                  else none
                              | _, _, _, _ => none) = some mt := hmrg
                            rw [hmrg'] at hsym; simp only [Option.some.injEq] at hsym; subst hsym
                            cases hpT : symExecMirPureInsts rm facts [] bt.insts with
                            | none => simp [hpT] at hmrg | some pT =>
                                rcases pT with ⟨rmT, wT⟩
                                cases hpF : symExecMirPureInsts rm facts [] bf.insts with
                                | none => simp [hpT, hpF] at hmrg | some pF =>
                                    rcases pF with ⟨rmF, wF⟩
                                    obtain ⟨regsT, flT, hagT, hfrT, hkeepT, _, hevT⟩ :=
                                      symExecMirPureInsts_sound abi mod fn slots effEnv facts hfa nextEff bt.insts rm rmT [] wT { st with flags := none } hrag hrfr hpT
                                    obtain ⟨regsF, flF, hagF, hfrF, hkeepF, _, hevF⟩ :=
                                      symExecMirPureInsts_sound abi mod fn slots effEnv facts hfa nextEff bf.insts rm rmF [] wF { st with flags := none } hrag hrfr hpF
                                    cases hbtT : bt.term with
                                    | trap _ | tailcall _ _ | jcc _ _ _ => simp [hpT, hpF, hbtT] at hmrg | ret rT =>
                                        cases hbfT : bf.term with
                                        | trap _ | tailcall _ _ | jcc _ _ _ | jmp _ _ => simp [hpT, hpF, hbtT, hbfT] at hmrg
                                        | ret rF =>
                                            simp only [hpT, hpF, hbtT, hbfT] at hmrg; cases hrT : rmT.find? rT with
                                            | none => simp [hrT] at hmrg | some eT =>
                                                cases hrF : rmF.find? rF with
                                                | none => simp [hrT, hrF] at hmrg | some eF =>
                                                    simp only [hrT, hrF, Option.some.injEq] at hmrg; subst hmrg
                                                    obtain ⟨vT, hTe, hTv⟩ := hagT rT eT hrT
                                                    obtain ⟨vF, hFe, hFv⟩ := hagF rF eF hrF
                                                    have hsel := evalSym_normSelect_s2 slots effEnv ec eT eF (evalMirFlagCond abi condOp va vb fp.2.2) vT vF hce hTe hFe
                                                    refine ⟨?_, ?_⟩
                                                    . intro o f1 _ _ h1; cases f1 with
                                                      | zero => simp [evalMirInsts] at h1 | succ f1' =>
                                                          cases hcvb : (evalMirFlagCond abi condOp va vb fp.2.2 != 0)
                                                          · simp only [evalMirInsts, hmfl, hcvb, Bool.false_eq_true, ite_false, hbf] at h1
                                                            rw [hevF] at h1; simp only [hbfT, evalMirInsts, hFv] at h1
                                                            exact ⟨0, by simp only [evalSymTree, List.mapM_cons, List.mapM_nil, hsel, hcvb, Bool.false_eq_true, ite_false, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact h1⟩
                                                          · simp only [evalMirInsts, hmfl, hcvb, ite_true, hbt] at h1
                                                            rw [hevT] at h1; simp only [hbtT, evalMirInsts, hTv] at h1
                                                            exact ⟨0, by simp only [evalSymTree, List.mapM_cons, List.mapM_nil, hsel, hcvb, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]; exact h1⟩
                                                    · intro o f2 _ _ h2
                                                      simp only [evalSymTree, List.mapM_cons, List.mapM_nil, hsel, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h2
                                                      cases hcvb : (evalMirFlagCond abi condOp va vb fp.2.2 != 0)
                                                      · simp only [hcvb, Bool.false_eq_true, ite_false] at h2
                                                        refine ⟨1, ?_⟩
                                                        simp only [evalMirInsts, hmfl, hcvb, Bool.false_eq_true, ite_false, hbf]
                                                        rw [hevF]; simp only [hbfT, evalMirInsts, hFv]; exact h2
                                                      . simp only [hcvb, ite_true] at h2; refine (.intro 1 ?_)
                                                        simp only [evalMirInsts, hmfl, hcvb, ite_true, hbt]
                                                        rw [hevT]; simp only [hbtT, evalMirInsts, hTv]; exact h2
                                    | jmp j1 a1 =>
                                        cases a1 with | cons _ _ => simp [hpT, hpF, hbtT] at hmrg | nil =>
                                            cases hbfT : bf.term with
                                            | trap _ | tailcall _ _ | jcc _ _ _ | ret _ => simp [hpT, hpF, hbtT, hbfT] at hmrg
                                            | jmp j2 a2 =>
                                                cases a2 with | cons _ _ => simp [hpT, hpF, hbtT, hbfT] at hmrg | nil =>
                                                    simp only [hpT, hpF, hbtT, hbfT] at hmrg
                                                    cases hjEq : (j1 == j2) with
                                                    | false => simp [hjEq] at hmrg | true =>
                                                        have hj12 : j1 = j2 := beq_iff_eq.mp hjEq; subst hj12
                                                        simp only [hjEq, ite_true] at hmrg
                                                        cases hjb : fn.blks.find? (fun b => b.blkId == j1) with
                                                        | none => simp [hjb] at hmrg | some jBlk =>
                                                            cases hmrJ : mergeMirRegs ec rmT rmF rm (wT ++ wF) with
                                                            | none => simp [hjb, hmrJ] at hmrg | some rmJ =>
                                                                simp only [hjb, hmrJ] at hmrg
                                                                cases hpE : jBlk.paramRegs.isEmpty with
                                                                | false => simp [hpE] at hmrg | true =>
                                                                    simp only [hpE, ite_true] at hmrg
                                                                    have hjb' : findMirBlk? fn j1 = some jBlk := hjb
                                                                    obtain ⟨hagJ, hfrJ⟩ := mergeMirRegs_sound slots effEnv nextEff ec (evalMirFlagCond abi condOp va vb fp.2.2) hce hecFr
                                                                      rmT rmF regsT regsF hagT hagF hfrT hfrF (wT ++ wF) rm rmJ
                                                                      (fun u e hu hnot => by
                                                                        simp only [List.contains_append, Bool.or_eq_false_iff] at hnot
                                                                        obtain ⟨v, hv1, hv2⟩ := hrag u e hu
                                                                        refine ⟨v, hv1, ?_⟩
                                                                        cases hcvb : (evalMirFlagCond abi condOp va vb fp.2.2 != 0)
                                                                        · simp only [Bool.false_eq_true, ite_false]; rw [hkeepF u hnot.2 rfl]; exact hv2
                                                                        · simp only [ite_true]; rw [hkeepT u hnot.1 rfl]; exact hv2)
                                                                      hrfr hmrJ
                                                                    let regsJ := if evalMirFlagCond abi condOp va vb fp.2.2 != 0 then regsT else regsF
                                                                    have hEvalJcc : ∀ f1,
                                                                        (f1 = 0 → evalMirInsts abi mod fn [] (.jcc condOp tb fb) st f1 = .timeout) ∧
                                                                        (f1 = 1 → evalMirInsts abi mod fn [] (.jcc condOp tb fb) st f1 = .timeout) ∧
                                                                        (∀ f1', f1 = f1' + 2 →
                                                                          evalMirInsts abi mod fn [] (.jcc condOp tb fb) st f1 =
                                                                          evalMirInsts abi mod fn jBlk.insts jBlk.term { st with regs := regsJ, flags := none } f1') := by
                                                                      intro f1
                                                                      refine ⟨fun h0 => by subst h0; simp [evalMirInsts], fun h1 => ?_, fun f1' h2 => ?_⟩
                                                                      · subst h1
                                                                        cases hcvb : (evalMirFlagCond abi condOp va vb fp.2.2 != 0)
                                                                        · simp only [evalMirInsts, hmfl, hcvb, Bool.false_eq_true, ite_false, hbf]
                                                                          rw [hevF]; simp [hbfT, evalMirInsts]
                                                                        · simp only [evalMirInsts, hmfl, hcvb, ite_true, hbt]
                                                                          rw [hevT]; simp [hbtT, evalMirInsts]
                                                                      · subst h2
                                                                        cases hcvb : (evalMirFlagCond abi condOp va vb fp.2.2 != 0)
                                                                        · simp only [evalMirInsts, hmfl, hcvb, Bool.false_eq_true, ite_false, hbf]
                                                                          rw [hevF]; simp only [hbfT, evalMirInsts, hjb', hpE, List.isEmpty_nil, Bool.and_self, ite_true]
                                                                          simp only [regsJ, hcvb, Bool.false_eq_true, ite_false]
                                                                        · simp only [evalMirInsts, hmfl, hcvb, ite_true, hbt]
                                                                          rw [hevT]; simp only [hbtT, evalMirInsts, hjb', hpE, List.isEmpty_nil, Bool.and_self, ite_true]
                                                                          simp only [regsJ, hcvb, ite_true]
                                                                    cases hcsJ : findMirCut? cuts j1 with
                                                                    | some cs =>
                                                                        have hcs0 : cuts.find? (fun c => c.mirCut == j1) = some cs := hcsJ
                                                                        simp only [hcs0] at hmrg
                                                                        have hmid : cs.mirCut = j1 := beq_iff_eq.mp (List.find?_some (p := fun (c : Stage2CutSpec) => c.mirCut == j1) hcsJ)
                                                                        cases hlr : symLookupList rmJ cs.liveRegs with
                                                                        | none => simp [hlr] at hmrg | some elive =>
                                                                            simp only [hlr, Option.map_some, Option.some.injEq] at hmrg; subst hmrg
                                                                            obtain ⟨vs, hme, hvr⟩ := symLookupList_reg slots effEnv rmJ regsJ hagJ cs.liveRegs elive hlr
                                                                            refine ⟨?_, ?_⟩
                                                                            . intro o f1 _ hK h1; cases f1 with
                                                                              | zero => rw [(hEvalJcc 0).1 rfl] at h1; cases h1
                                                                              | succ f1a =>
                                                                                  cases f1a with
                                                                                  | zero => rw [(hEvalJcc 1).2.1 rfl] at h1; cases h1
                                                                                  | succ f1' =>
                                                                                      rw [(hEvalJcc (f1' + 2)).2.2 f1' rfl] at h1
                                                                                      have hcs' : findMirCut? cuts cs.mirCut = some cs := by rw [hmid]; exact hcsJ
                                                                                      have hb' : findMirBlk? fn cs.mirCut = some jBlk := by rw [hmid]; exact hjb'
                                                                                      obtain ⟨f2, hf2⟩ := hK cs jBlk vs { st with regs := regsJ } o f1' hcs' hb' hvr (by omega) h1
                                                                                      rw [hmid] at hf2
                                                                                      exact ⟨f2 + 1, by simp only [evalSymTree, hme]; exact hf2⟩
                                                                            . intro o f2 _ hK h2; cases f2 with
                                                                              | zero => simp [evalSymTree] at h2
                                                                              | succ f2' =>
                                                                                  simp only [evalSymTree, hme] at h2
                                                                                  have hcs' : findMirCut? cuts cs.mirCut = some cs := by rw [hmid]; exact hcsJ
                                                                                  have hb' : findMirBlk? fn cs.mirCut = some jBlk := by rw [hmid]; exact hjb'
                                                                                  obtain ⟨f1', hf1⟩ := hK cs jBlk vs { st with regs := regsJ } o f2' hcs' hb' hvr (Nat.lt_succ_self f2') (by rw [hmid]; exact h2)
                                                                                  exact ⟨f1' + 2, by rw [(hEvalJcc (f1' + 2)).2.2 f1' rfl]; exact hf1⟩
                                                                    | none =>
                                                                        have hcs0 : cuts.find? (fun c => c.mirCut == j1) = none := hcsJ
                                                                        simp only [hcs0] at hmrg
                                                                        obtain ⟨hF, hB⟩ := ihD fn cuts rmJ sm none facts nextEff jBlk.insts jBlk.term mt
                                                                          slots effEnv { st with regs := regsJ, flags := none } hagJ hsag trivial hfrJ hsfr trivial hfa hff hmrg onCall onCut hCm hCutM
                                                                        refine ⟨?_, ?_⟩
                                                                        . intro o f1 hC hK h1; cases f1 with
                                                                          | zero => rw [(hEvalJcc 0).1 rfl] at h1; cases h1
                                                                          | succ f1a =>
                                                                              cases f1a with
                                                                              | zero => rw [(hEvalJcc 1).2.1 rfl] at h1; cases h1
                                                                              | succ f1' =>
                                                                                  rw [(hEvalJcc (f1' + 2)).2.2 f1' rfl] at h1
                                                                                  exact hF o f1'
                                                                                    (fun nm as st' o' f' hlt => hC nm as st' o' f' (by omega))
                                                                                    (fun cs b0 as st' o' f' h1' h2' h3' hlt => hK cs b0 as st' o' f' h1' h2' h3' (by omega)) h1
                                                                        · intro o f2 hC hK h2
                                                                          obtain ⟨f1', hf1⟩ := hB o f2 hC hK h2
                                                                          exact ⟨f1' + 2, by rw [(hEvalJcc (f1' + 2)).2.2 f1' rfl]; exact hf1⟩
                        | none =>
                          have hmrg' : (match symExecMirPureInsts rm facts [] bt.insts, symExecMirPureInsts rm facts [] bf.insts, bt.term, bf.term with
                              | some (rmT, _), some (rmF, _), .ret rT, .ret rF =>
                                  match rmT.find? rT, rmF.find? rF with
                                  | some eT, some eF => some (SymTree.ret [normSelect (symMirFlagCond abi facts condOp fp.1 fp.2.1 fp.2.2) eT eF])
                                  | _, _ => none
                              | some (rmT, wT), some (rmF, wF), .jmp j1 [], .jmp j2 [] =>
                                  if j1 == j2 then
                                    match fn.blks.find? (fun (b : MirBlk) => b.blkId == j1), mergeMirRegs (symMirFlagCond abi facts condOp fp.1 fp.2.1 fp.2.2) rmT rmF rm (wT ++ wF) with
                                    | some jBlk, some rmJ =>
                                        if jBlk.paramRegs.isEmpty then
                                          match cuts.find? (fun (c : Stage2CutSpec) => c.mirCut == j1) with
                                          | some cs => (symLookupList rmJ cs.liveRegs).map (SymTree.jmp j1)
                                          | none => symExecMirTree abi fn cuts depth rmJ sm none facts nextEff jBlk.insts jBlk.term
                                        else none
                                    | _, _ => none
                                  else none
                              | _, _, _, _ => none) = none := hmrg
                          rw [hmrg'] at hsym; dsimp only at hsym
                          have hBr : ∀ (bid : BlockId) (b : MirBlk) (taken : Bool) (bTree : SymTree),
                              findMirBlk? fn bid = some b →
                              (evalMirFlagCond abi condOp va vb fp.2.2 != 0) = taken →
                              (match findMirCut? cuts bid with
                               | some cs => (symLookupList rm cs.liveRegs).map (.jmp bid)
                               | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec taken facts) nextEff b.insts b.term) = some bTree →
                              (∀ o f1',
                                (∀ nm as st' o' f', f' < f1' + 1 → evalMirFnSt abi mod nm as st' f' = .done o' → ∃ f2, onCall nm as st' f2 = .done o') →
                                (∀ (cs : Stage2CutSpec) (b0 : MirBlk) (as : List Int64) (st' : MirState) (o' : Obs) (f' : Nat), findMirCut? cuts cs.mirCut = some cs → findMirBlk? fn cs.mirCut = some b0 →
                                  evalRegList st'.regs cs.liveRegs = some as → f' < f1' + 1 →
                                  evalMirInsts abi mod fn b0.insts b0.term { st' with flags := none } f' = .done o' →
                                  ∃ f2, onCut cs.mirCut as st'.ast f2 = .done o') →
                                evalMirInsts abi mod fn b.insts b.term { st with flags := none } f1' = .done o →
                                ∃ f2, evalSymTree onCall onCut slots nextEff effEnv bTree st.ast f2 = .done o) ∧
                              (∀ o f2,
                                (∀ nm as st' o' f', f' < f2 → onCall nm as st' f' = .done o' → ∃ f1, evalMirFnSt abi mod nm as st' f1 = .done o') →
                                (∀ (cs : Stage2CutSpec) (b0 : MirBlk) (as : List Int64) (st' : MirState) (o' : Obs) (f' : Nat), findMirCut? cuts cs.mirCut = some cs → findMirBlk? fn cs.mirCut = some b0 →
                                  evalRegList st'.regs cs.liveRegs = some as → f' < f2 →
                                  onCut cs.mirCut as st'.ast f' = .done o' →
                                  ∃ f1, evalMirInsts abi mod fn b0.insts b0.term { st' with flags := none } f1 = .done o') →
                                evalSymTree onCall onCut slots nextEff effEnv bTree st.ast f2 = .done o →
                                ∃ f1', evalMirInsts abi mod fn b.insts b.term { st with flags := none } f1' = .done o) := by
                            intro bid b taken bTree hfb htak hbT
                            cases hcs : findMirCut? cuts bid with
                            | some cs =>
                                simp only [hcs] at hbT
                                have hmid : cs.mirCut = bid := beq_iff_eq.mp (List.find?_some (p := fun (c : Stage2CutSpec) => c.mirCut == bid) hcs)
                                cases hlr : symLookupList rm cs.liveRegs with
                                | none => simp [hlr] at hbT | some elive =>
                                    simp only [hlr, Option.map_some, Option.some.injEq] at hbT; subst hbT
                                    obtain ⟨vs, hme, hvr⟩ := symLookupList_reg slots effEnv rm st.regs hrag cs.liveRegs elive hlr
                                    refine ⟨?_, ?_⟩
                                    · intro o f1' _ hK h1
                                      have hcs' : findMirCut? cuts cs.mirCut = some cs := by rw [hmid]; exact hcs
                                      have hfb' : findMirBlk? fn cs.mirCut = some b := by rw [hmid]; exact hfb
                                      obtain ⟨f2, hf2⟩ := hK cs b vs st o f1' hcs' hfb' hvr (Nat.lt_succ_self f1') h1
                                      rw [hmid] at hf2; exact ⟨f2 + 1, by simp only [evalSymTree, hme]; exact hf2⟩
                                    . intro o f2 _ hK h2; cases f2 with
                                      | zero => simp [evalSymTree] at h2 | succ f2' =>
                                          simp only [evalSymTree, hme] at h2
                                          have hcs' : findMirCut? cuts cs.mirCut = some cs := by rw [hmid]; exact hcs
                                          have hfb' : findMirBlk? fn cs.mirCut = some b := by rw [hmid]; exact hfb
                                          exact hK cs b vs st o f2' hcs' hfb' hvr (Nat.lt_succ_self f2') (by rw [hmid]; exact h2)
                            | none =>
                                simp only [hcs] at hbT
                                obtain ⟨hF, hB⟩ := ihD fn cuts rm sm none (addCondFacts ec taken facts) nextEff b.insts b.term bTree
                                  slots effEnv { st with flags := none } hrag hsag trivial hrfr hsfr trivial
                                  (addCondFacts_sound slots effEnv ec _ taken facts hfa hce htak)
                                  (addCondFacts_fresh nextEff ec taken facts hecFr hff) hbT onCall onCut hCm hCutM
                                exact ⟨fun o f1' hC hK h1 => hF o f1'
                                  (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                  (fun cs b0 as st' o' f' h1' h2' h3' hlt => hK cs b0 as st' o' f' h1' h2' h3' (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1,
                                  hB⟩
                          cases htR : (match findMirCut? cuts tb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp tb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec true facts) nextEff bt.insts bt.term) with
                          | none =>
                              change (match (match findMirCut? cuts tb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp tb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec true facts) nextEff bt.insts bt.term), _ with | some tt, some ft => some (normIte ec tt ft) | _, _ => none) = some tree at hsym
                              rw [htR] at hsym; cases hsym
                          | some tt =>
                              cases hfR : (match findMirCut? cuts fb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp fb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec false facts) nextEff bf.insts bf.term) with
                              | none =>
                                  change (match (match findMirCut? cuts tb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp tb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec true facts) nextEff bt.insts bt.term), (match findMirCut? cuts fb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp fb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec false facts) nextEff bf.insts bf.term) with | some tt, some ft => some (normIte ec tt ft) | _, _ => none) = some tree at hsym
                                  rw [htR, hfR] at hsym; cases hsym
                              | some ft =>
                                  change (match (match findMirCut? cuts tb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp tb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec true facts) nextEff bt.insts bt.term), (match findMirCut? cuts fb with | some cs => (symLookupList rm cs.liveRegs).map (SymTree.jmp fb) | none => symExecMirTree abi fn cuts depth rm sm none (addCondFacts ec false facts) nextEff bf.insts bf.term) with | some tt, some ft => some (normIte ec tt ft) | _, _ => none) = some tree at hsym
                                  rw [htR, hfR] at hsym; simp only [Option.some.injEq] at hsym; subst hsym
                                  cases hnz : (evalMirFlagCond abi condOp va vb fp.2.2 != 0) with
                                  | true =>
                                      cases (hBr tb bt true tt hbt hnz htR); rename_i hF hB; refine (.intro ?_ ?_)
                                      . intro o f1 hC hK h1; cases f1 with
                                        | zero => simp [evalMirInsts] at h1 | succ f1' =>
                                            simp only [evalMirInsts, hmfl, hnz, ite_true, hbt] at h1
                                            cases (hF o f1' hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec _ hce]
                                            simp only [evalSymTree, hce, hnz, ite_true]; exact hf2
                                      · intro o f2 hC hK h2
                                        rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec _ hce] at h2
                                        simp only [evalSymTree, hce, hnz, ite_true] at h2
                                        obtain ⟨f1', hf1⟩ := hB o f2 hC hK h2
                                        exact ⟨f1' + 1, by simp only [evalMirInsts, hmfl, hnz, ite_true, hbt]; exact hf1⟩
                                  | false =>
                                      cases (hBr fb bf false ft hbf hnz hfR); rename_i hF hB; refine (.intro ?_ ?_)
                                      . intro o f1 hC hK h1; cases f1 with
                                        | zero => simp [evalMirInsts] at h1 | succ f1' =>
                                            simp only [evalMirInsts, hmfl, hnz, Bool.false_eq_true, ite_false, hbf] at h1
                                            cases (hF o f1' hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                                            rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec _ hce]
                                            simp only [evalSymTree, hce, hnz, Bool.false_eq_true, ite_false]; exact hf2
                                      · intro o f2 hC hK h2
                                        rw [evalSymTree_normIte onCall onCut slots nextEff effEnv ec _ hce] at h2
                                        simp only [evalSymTree, hce, hnz, Bool.false_eq_true, ite_false] at h2
                                        obtain ⟨f1', hf1⟩ := hB o f2 hC hK h2
                                        exact ⟨f1' + 1, by simp only [evalMirInsts, hmfl, hnz, Bool.false_eq_true, ite_false, hbf]; exact hf1⟩
      | cons ins rest ih =>
          intro term tree slots effEnv st hrag hsag hflag hrfr hsfr hffr hfa hff hsym onCall onCut hCm hCutM
          cases ins with
          | movReg dst src =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hs : rm.find? src with | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym; cases (hrag src es hs); rename_i v hpat178; cases hpat178; rename_i hve hvr
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst v }
                    (regAgrees_insert slots effEnv rm st.regs hrag dst es v hve) hsag hflag
                    (mapFresh_insert nextEff rm hrfr dst es (hrfr src es hs)) hsfr hffr hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hvr] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hvr]; exact hf1⟩⟩
          | movImm dst imm clob =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              have hfl' : FlagAgrees slots effEnv (if clob then none else fl) (if clob then none else st.flags) := by cases clob; exact hflag; trivial
              have hffr' : FlagFresh nextEff (if clob then none else fl) := by cases clob; exact hffr; trivial
              obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst imm, flags := if clob then none else st.flags }
                (regAgrees_insert slots effEnv rm st.regs hrag dst (.const imm) imm rfl) hsag hfl'
                (mapFresh_insert nextEff rm hrfr dst (.const imm) trivial) hsfr hffr' hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts]; exact hf1⟩⟩
          | parCopy moves =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hpc : checkParCopy moves with | false => simp [hpc] at hsym | true =>
                  simp only [hpc, ite_true] at hsym; cases hrm' : symExecParCopy rm moves with
                  | none => simp [hrm'] at hsym | some rm' =>
                      simp only [hrm'] at hsym
                      obtain ⟨regs', hex, hrag', hrfr'⟩ := symExecParCopy_sound slots effEnv rm rm' st.regs nextEff moves hrag hrfr hrm'
                      obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regs' }
                        hrag' hsag hflag hrfr' hsfr hffr hfa hff hsym onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hex] using h1),
                             fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hex]; exact hf1⟩⟩
          | aluBin op dst a b clob =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ea eb; cases (hrag a ea ha); rename_i va hpat183; cases hpat183; rename_i hae hav
              obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
              have hfl' : FlagAgrees slots effEnv (if clob then none else fl) (if clob then none else st.flags) := by cases clob; exact hflag; trivial
              have hffr' : FlagFresh nextEff (if clob then none else fl) := by cases clob; exact hffr; trivial
              obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (evalPureBin op va vb), flags := if clob then none else st.flags }
                (regAgrees_insert slots effEnv rm st.regs hrag dst (normBinFacts facts op ea eb) (evalPureBin op va vb)
                  (evalSym_normBinFacts slots effEnv facts hfa op ea eb va vb hae hbe))
                hsag hfl' (mapFresh_insert nextEff rm hrfr dst _ (normBinFacts_fresh nextEff facts op ea eb (hrfr a ea ha) (hrfr b eb hb)))
                hsfr hffr' hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav, hbv] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav, hbv]; exact hf1⟩⟩
          | aluImm op dst a imm clob =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a with | none => simp [ha] at hsym | some ea =>
                  simp only [ha] at hsym; cases (hrag a ea ha); rename_i va hpat185; cases hpat185; rename_i hae hav
                  have hfl' : FlagAgrees slots effEnv (if clob then none else fl) (if clob then none else st.flags) := by cases clob; exact hflag; trivial
                  have hffr' : FlagFresh nextEff (if clob then none else fl) := by cases clob; exact hffr; trivial
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (evalPureBin op va imm), flags := if clob then none else st.flags }
                    (regAgrees_insert slots effEnv rm st.regs hrag dst (normBinFacts facts op ea (.const imm)) (evalPureBin op va imm)
                      (evalSym_normBinFacts slots effEnv facts hfa op ea (.const imm) va imm hae rfl))
                    hsag hfl' (mapFresh_insert nextEff rm hrfr dst _ (normBinFacts_fresh nextEff facts op ea (.const imm) (hrfr a ea ha) trivial))
                    hsfr hffr' hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav]; exact hf1⟩⟩
          | aluUn op dst a clob =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a with | none => simp [ha] at hsym | some ea =>
                  simp only [ha] at hsym; cases (hrag a ea ha); rename_i va hpat186; cases hpat186; rename_i hae hav
                  have hfl' : FlagAgrees slots effEnv (if clob then none else fl) (if clob then none else st.flags) := by cases clob; exact hflag; trivial
                  have hffr' : FlagFresh nextEff (if clob then none else fl) := by cases clob; exact hffr; trivial
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (evalPureUn op va), flags := if clob then none else st.flags }
                    (regAgrees_insert slots effEnv rm st.regs hrag dst (normUn op ea) (evalPureUn op va)
                      (evalSym_normUn slots effEnv op ea va hae))
                    hsag hfl' (mapFresh_insert nextEff rm hrfr dst _ (normUn_fresh nextEff op ea (hrfr a ea ha)))
                    hsfr hffr' hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav]; exact hf1⟩⟩
          | select dst c t f0 =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hc : rm.find? c <;> cases ht : rm.find? t <;> cases hf0 : rm.find? f0 <;> simp only [hc, ht, hf0] at hsym
              all_goals try contradiction
              rename_i ec et ef; cases (hrag c ec hc); rename_i vc hpat187; cases hpat187; rename_i hce hcv
              obtain ⟨vt, hte, htv⟩ := hrag t et ht
              obtain ⟨vf, hfe, hfv⟩ := hrag f0 ef hf0
              have hev := evalSym_normSelect_s2 slots effEnv ec et ef vc vt vf hce hte hfe
              obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (if vc != 0 then vt else vf) }
                (regAgrees_insert slots effEnv rm st.regs hrag dst (normSelect ec et ef) (if vc != 0 then vt else vf) hev) hsag hflag
                (mapFresh_insert nextEff rm hrfr dst (normSelect ec et ef) (normSelect_fresh_s2 nextEff ec et ef (hrfr c ec hc) (hrfr t et ht) (hrfr f0 ef hf0)))
                hsfr hffr hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hcv, htv, hfv] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hcv, htv, hfv]; exact hf1⟩⟩
          | madd dst a b c =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> cases hc : rm.find? c <;> simp only [ha, hb, hc] at hsym
              all_goals try contradiction
              rename_i ea eb ec; cases (hrag a ea ha); rename_i va hpat191; cases hpat191; rename_i hae hav
              obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
              obtain ⟨vc, hce, hcv⟩ := hrag c ec hc
              let ve := normBinFacts facts .add ec (normBinFacts facts .mul ea eb)
              have hve : evalSym slots effEnv ve = some (tvAdd64 vc (tvMul64 va vb)) :=
                evalSym_normBinFacts slots effEnv facts hfa .add ec _ vc (tvMul64 va vb) hce
                  (evalSym_normBinFacts slots effEnv facts hfa .mul ea eb va vb hae hbe)
              have hfrV : FreshEffs nextEff ve := normBinFacts_fresh nextEff facts .add ec _ (hrfr c ec hc) (normBinFacts_fresh nextEff facts .mul ea eb (hrfr a ea ha) (hrfr b eb hb))
              obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (tvAdd64 vc (tvMul64 va vb)) }
                (regAgrees_insert slots effEnv rm st.regs hrag dst ve _ hve) hsag hflag
                (mapFresh_insert nextEff rm hrfr dst ve hfrV) hsfr hffr hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav, hbv, hcv] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav, hbv, hcv]; exact hf1⟩⟩
          | msub dst a b c =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> cases hc : rm.find? c <;> simp only [ha, hb, hc] at hsym
              all_goals try contradiction
              rename_i ea eb ec; cases (hrag a ea ha); rename_i va hpat195; cases hpat195; rename_i hae hav
              obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
              obtain ⟨vc, hce, hcv⟩ := hrag c ec hc
              let ve := normBinFacts facts .sub ec (normBinFacts facts .mul ea eb)
              have hve : evalSym slots effEnv ve = some (tvSub64 vc (tvMul64 va vb)) :=
                evalSym_normBinFacts slots effEnv facts hfa .sub ec _ vc (tvMul64 va vb) hce
                  (evalSym_normBinFacts slots effEnv facts hfa .mul ea eb va vb hae hbe)
              have hfrV : FreshEffs nextEff ve := normBinFacts_fresh nextEff facts .sub ec _ (hrfr c ec hc) (normBinFacts_fresh nextEff facts .mul ea eb (hrfr a ea ha) (hrfr b eb hb))
              obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (tvSub64 vc (tvMul64 va vb)) }
                (regAgrees_insert slots effEnv rm st.regs hrag dst ve _ hve) hsag hflag
                (mapFresh_insert nextEff rm hrfr dst ve hfrV) hsfr hffr hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav, hbv, hcv] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav, hbv, hcv]; exact hf1⟩⟩
          | lea dst base off =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hb : rm.find? base with | none => simp [hb] at hsym | some eb =>
                  simp only [hb] at hsym; cases (hrag base eb hb); rename_i vb hpat199; cases hpat199; rename_i hbe hbv
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst (tvAdd64 vb off) }
                    (regAgrees_insert slots effEnv rm st.regs hrag dst (normBinFacts facts .add eb (.const off)) (tvAdd64 vb off)
                      (evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl))
                    hsag hflag (mapFresh_insert nextEff rm hrfr dst _ (normBinFacts_fresh nextEff facts .add eb (.const off) (hrfr base eb hb) trivial))
                    hsfr hffr hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hbv] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hbv]; exact hf1⟩⟩
          | divS dst a b =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ea eb
              cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm none facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨va, hae, hav⟩ := hrag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
                  obtain ⟨hF, hB⟩ := ih _ _ none _ _ term cont slots (fun i => if i == nextEff then some (tvDivS64 va vb) else effEnv i)
                    { st with regs := regSet st.regs dst (tvDivS64 va vb), flags := none }
                    (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst (tvDivS64 va vb))
                    (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr (tvDivS64 va vb)) trivial
                    (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    (mapFresh_mono (Nat.le_succ nextEff) hsfr) trivial
                    (low3Facts_stepEff slots effEnv facts nextEff (tvDivS64 va vb) hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                  refine ⟨?_, ?_⟩
                  . intro o f1 hC hK h1; simp only [evalMirInsts, hav, hbv] at h1; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h1; cases (hF o f1 hC hK h1); rename_i f2 hf2
                      exact ⟨f2, by simp only [evalSymTree, hae, hbe, hz, Bool.false_eq_true, ite_false]; exact hf2⟩
                    · simp only [hz, ite_true] at h1
                      exact ⟨0, by simp only [evalSymTree, hae, hbe, hz, ite_true]; exact h1⟩
                  . intro o f2 hC hK h2; simp only [evalSymTree, hae, hbe] at h2; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                      exact ⟨f1, by simp only [evalMirInsts, hav, hbv, hz, Bool.false_eq_true, ite_false]; exact hf1⟩
                    · simp only [hz, ite_true] at h2
                      exact ⟨0, by simp only [evalMirInsts, hav, hbv, hz, ite_true]; exact h2⟩
          | remS dst a b =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ea eb
              cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm none facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨va, hae, hav⟩ := hrag a ea ha
                  obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
                  obtain ⟨hF, hB⟩ := ih _ _ none _ _ term cont slots (fun i => if i == nextEff then some (tvRemS64 va vb) else effEnv i)
                    { st with regs := regSet st.regs dst (tvRemS64 va vb), flags := none }
                    (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst (tvRemS64 va vb))
                    (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr (tvRemS64 va vb)) trivial
                    (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    (mapFresh_mono (Nat.le_succ nextEff) hsfr) trivial
                    (low3Facts_stepEff slots effEnv facts nextEff (tvRemS64 va vb) hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                  refine ⟨?_, ?_⟩
                  . intro o f1 hC hK h1; simp only [evalMirInsts, hav, hbv] at h1; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h1; cases (hF o f1 hC hK h1); rename_i f2 hf2
                      exact ⟨f2, by simp only [evalSymTree, hae, hbe, hz, Bool.false_eq_true, ite_false]; exact hf2⟩
                    · simp only [hz, ite_true] at h1
                      exact ⟨0, by simp only [evalSymTree, hae, hbe, hz, ite_true]; exact h1⟩
                  . intro o f2 hC hK h2; simp only [evalSymTree, hae, hbe] at h2; cases hz : (vb == 0)
                    . simp only [hz, Bool.false_eq_true, ite_false] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                      exact ⟨f1, by simp only [evalMirInsts, hav, hbv, hz, Bool.false_eq_true, ite_false]; exact hf1⟩
                    · simp only [hz, ite_true] at h2
                      exact ⟨0, by simp only [evalMirInsts, hav, hbv, hz, ite_true]; exact h2⟩
          | cmpReg a b =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ea eb; cases (hrag a ea ha); rename_i va hpat208; cases hpat208; rename_i hae hav
              obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
              obtain ⟨hF, hB⟩ := ih _ _ (some (ea, eb, false)) _ _ term tree slots effEnv { st with flags := some (va, vb, false) }
                hrag hsag ⟨va, vb, hae, hbe, rfl⟩ hrfr hsfr ⟨hrfr a ea ha, hrfr b eb hb⟩ hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav, hbv] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav, hbv]; exact hf1⟩⟩
          | cmpImm a imm =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a with | none => simp [ha] at hsym | some ea =>
                  simp only [ha] at hsym; cases (hrag a ea ha); rename_i va hpat210; cases hpat210; rename_i hae hav
                  obtain ⟨hF, hB⟩ := ih _ _ (some (ea, .const imm, false)) _ _ term tree slots effEnv { st with flags := some (va, imm, false) }
                    hrag hsag ⟨va, imm, hae, rfl, rfl⟩ hrfr hsfr ⟨hrfr a ea ha, trivial⟩ hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav]; exact hf1⟩⟩
          | testReg a b =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a <;> cases hb : rm.find? b <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ea eb; cases (hrag a ea ha); rename_i va hpat211; cases hpat211; rename_i hae hav
              obtain ⟨vb, hbe, hbv⟩ := hrag b eb hb
              have hand := evalSym_normBinFacts slots effEnv facts hfa .bitAnd ea eb va vb hae hbe
              have handF := normBinFacts_fresh nextEff facts .bitAnd ea eb (hrfr a ea ha) (hrfr b eb hb)
              obtain ⟨hF, hB⟩ := ih _ _ (some (normBinFacts facts .bitAnd ea eb, .const 0, true)) _ _ term tree slots effEnv { st with flags := some (tvAnd64 va vb, 0, true) }
                hrag hsag ⟨tvAnd64 va vb, 0, hand, rfl, rfl⟩ hrfr hsfr ⟨handF, trivial⟩ hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav, hbv] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav, hbv]; exact hf1⟩⟩
          | testImm a imm =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? a with | none => simp [ha] at hsym | some ea =>
                  simp only [ha] at hsym; cases (hrag a ea ha); rename_i va hpat213; cases hpat213; rename_i hae hav
                  have hand := evalSym_normBinFacts slots effEnv facts hfa .bitAnd ea (.const imm) va imm hae rfl
                  have handF := normBinFacts_fresh nextEff facts .bitAnd ea (.const imm) (hrfr a ea ha) trivial
                  obtain ⟨hF, hB⟩ := ih _ _ (some (normBinFacts facts .bitAnd ea (.const imm), .const 0, true)) _ _ term tree slots effEnv { st with flags := some (tvAnd64 va imm, 0, true) }
                    hrag hsag ⟨tvAnd64 va imm, 0, hand, rfl, rfl⟩ hrfr hsfr ⟨handF, trivial⟩ hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hav] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hav]; exact hf1⟩⟩
          | loadMem dst base off width =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hb : rm.find? base with | none => simp [hb] at hsym | some eb =>
                  simp only [hb] at hsym
                  cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨vb, hbe, hbv⟩ := hrag base eb hb
                      have haddr := evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
                      let rv := memReadBytes st.ast.mem (vb + off) width
                      obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                        { st with regs := regSet st.regs dst rv }
                        (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst rv)
                        (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr rv)
                        (flagAgrees_stepEff slots effEnv fl st.flags nextEff rv hflag hffr)
                        (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                        (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                        (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                        (low3Facts_stepEff slots effEnv facts nextEff rv hfa hff)
                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hbv] using h1)
                               exact ⟨f2, by simp only [evalSymTree, haddr]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, haddr] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalMirInsts, hbv]; exact hf1⟩⟩
          | loadMemX dst base idx scale off width =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hb : rm.find? base <;> cases hi : rm.find? idx <;> simp only [hb, hi] at hsym
              all_goals try contradiction
              rename_i eb ei
              cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vb, hbe, hbv⟩ := hrag base eb hb
                  obtain ⟨vi, hie, hiv⟩ := hrag idx ei hi
                  have haddr : evalSym slots effEnv
                      (normBinFacts facts .add (normBinFacts facts .add eb (.const off)) (normBinFacts facts .mul ei (.const scale))) =
                      some (vb + off + tvMul64 vi scale) :=
                    evalSym_normBinFacts slots effEnv facts hfa .add _ _ (vb + off) (tvMul64 vi scale)
                      (evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl)
                      (evalSym_normBinFacts slots effEnv facts hfa .mul ei (.const scale) vi scale hie rfl)
                  let rv := memReadBytes st.ast.mem (vb + off + tvMul64 vi scale) width
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                    { st with regs := regSet st.regs dst rv }
                    (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst rv)
                    (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr rv)
                    (flagAgrees_stepEff slots effEnv fl st.flags nextEff rv hflag hffr)
                    (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                    (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                    (low3Facts_stepEff slots effEnv facts nextEff rv hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => by
                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hbv, hiv] using h1)
                           exact ⟨f2, by simp only [evalSymTree, haddr]; exact hf2⟩,
                         fun o f2 hC hK h2 => by
                           simp only [evalSymTree, haddr] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                           exact ⟨f1, by simp only [evalMirInsts, hbv, hiv]; exact hf1⟩⟩
          | storeMem base off src width =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hb : rm.find? base <;> cases hs : rm.find? src <;> simp only [hb, hs] at hsym
              all_goals try contradiction
              rename_i eb es
              cases hcont : symExecMirTree abi fn cuts (depth + 1) rm sm fl facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vb, hbe, hbv⟩ := hrag base eb hb
                  obtain ⟨vs, hse, hsv⟩ := hrag src es hs
                  have haddr := evalSym_normBinFacts slots effEnv facts hfa .add eb (.const off) vb off hbe rfl
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some vs else effEnv i)
                    { st with ast := { st.ast with mem := memWriteBytes st.ast.mem (vb + off) vs width } }
                    (regAgrees_stepEff_keep slots effEnv rm st.regs nextEff hrag hrfr vs)
                    (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr vs)
                    (flagAgrees_stepEff slots effEnv fl st.flags nextEff vs hflag hffr)
                    (mapFresh_mono (Nat.le_succ nextEff) hrfr) (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                    (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                    (low3Facts_stepEff slots effEnv facts nextEff vs hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => by
                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hbv, hsv] using h1)
                           exact ⟨f2, by simp only [evalSymTree, haddr, hse]; exact hf2⟩,
                         fun o f2 hC hK h2 => by
                           simp only [evalSymTree, haddr, hse] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                           exact ⟨f1, by simp only [evalMirInsts, hbv, hsv]; exact hf1⟩⟩
          | spill sl src =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hs : rm.find? src with | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym; cases (hrag src es hs); rename_i v hpat224; cases hpat224; rename_i hve hvr
                  have hsag' : SlotAgrees slots effEnv (sm.insert sl es) (slotSet st.slots sl v) :=
                    regAgrees_insert slots effEnv sm st.slots hsag sl es v hve
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with slots := slotSet st.slots sl v }
                    hrag hsag' hflag hrfr (mapFresh_insert nextEff sm hsfr sl es (hrfr src es hs)) hffr hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hvr] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hvr]; exact hf1⟩⟩
          | reload dst sl =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hs : sm.find? sl with | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym; cases (hsag sl es hs); rename_i v hpat225; cases hpat225; rename_i hve hvs
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst v }
                    (regAgrees_insert slots effEnv rm st.regs hrag dst es v hve) hsag hflag
                    (mapFresh_insert nextEff rm hrfr dst es (hsfr sl es hs)) hsfr hffr hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hvs] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hvs]; exact hf1⟩⟩
          | tcStore off width src =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hs : rm.find? src with | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym; cases htc : checkNativeTcWrite abi.tcSize off width with
                  | false => simp [htc] at hsym | true =>
                      simp only [htc, ite_true] at hsym
                      obtain ⟨v, _, hvr⟩ := hrag src es hs
                      obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv st hrag hsag hflag hrfr hsfr hffr hfa hff hsym onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hvr, htc] using h1),
                             fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hvr, htc, ite_true]; exact hf1⟩⟩
          | callDirect callee argRegs retReg =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : symLookupList rm argRegs with | none => simp [ha] at hsym | some eargs =>
                  simp only [ha] at hsym
                  cases hcont : symExecMirTree abi fn cuts (depth + 1) ((symClobberCallerRegs abi rm).insert retReg (.eff nextEff)) sm none facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨argVals, hme, hvr⟩ := symLookupList_reg slots effEnv rm st.regs hrag argRegs eargs ha
                      have hclAg := regAgrees_clobberCaller abi slots effEnv rm st.regs hrag
                      have hclFr := mapFresh_clobberCaller abi nextEff rm hrfr; refine (.intro ?_ ?_)
                      . intro o f1 hC hK h1; cases f1 with
                        | zero => simp [evalMirInsts] at h1 | succ f1' =>
                            simp only [evalMirInsts, hvr] at h1
                            cases hc : evalMirFnSt abi mod callee argVals st.ast f1' with
                            | timeout => simp [hc] at h1 | done co =>
                                simp only [hc] at h1
                                obtain ⟨fc2, hfc2⟩ := hC callee argVals st.ast co f1' (Nat.lt_succ_self f1') hc
                                cases co with
                                | ub | trap _ _ => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                | ret rvs tr' =>
                                    cases rvs with
                                    | nil => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                    | cons rv rt =>
                                        cases rt with
                                        | cons _ _ => exact ⟨fc2 + 1, by simp only [evalSymTree, hme, hfc2]; exact h1⟩
                                        | nil =>
                                            obtain ⟨hF, _⟩ := ih _ _ none _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                              { st with regs := regSet (clobberCallerRegs abi st.regs) retReg rv, flags := none, ast := { st.ast with trace := tr' } }
                                              (regAgrees_stepEff slots effEnv _ _ nextEff hclAg hclFr retReg rv)
                                              (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr rv) trivial
                                              (mapFresh_insert (nextEff + 1) _ (mapFresh_mono (Nat.le_succ nextEff) hclFr) retReg (.eff nextEff) (Nat.lt_succ_self nextEff))
                                              (mapFresh_mono (Nat.le_succ nextEff) hsfr) trivial
                                              (low3Facts_stepEff slots effEnv facts nextEff rv hfa hff)
                                              (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                                            obtain ⟨fn2, hfn2⟩ := hF o f1'
                                              (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f1')))
                                              (fun cs b0 as st' o' f' h1' h2' h3' hlt => hK cs b0 as st' o' f' h1' h2' h3' (Nat.lt_trans hlt (Nat.lt_succ_self f1'))) h1
                                            let fm := Nat.max fc2 fn2
                                            have hfcM := hCm callee argVals st.ast (.ret [rv] tr') fc2 fm (Nat.le_max_left _ _) hfc2
                                            have hfnM := evalSymTree_mono onCall onCut hCm hCutM cont slots _ (nextEff + 1) { st.ast with trace := tr' } o fn2 fm (Nat.le_max_right _ _) hfn2
                                            exact ⟨fm + 1, by simp only [evalSymTree, hme, hfcM]; exact hfnM⟩
                      . intro o f2 hC hK h2; cases f2 with
                        | zero => simp [evalSymTree] at h2 | succ f2' =>
                            simp only [evalSymTree, hme] at h2; cases hc : onCall callee argVals st.ast f2' with
                            | timeout => simp [hc] at h2 | done co =>
                                simp only [hc] at h2
                                obtain ⟨fc1, hfc1⟩ := hC callee argVals st.ast co f2' (Nat.lt_succ_self f2') hc
                                cases co with
                                | ub | trap _ _ => exact ⟨fc1 + 1, by simp only [evalMirInsts, hvr, hfc1]; exact h2⟩
                                | ret rvs tr' =>
                                    cases rvs with
                                    | nil => exact ⟨fc1 + 1, by simp only [evalMirInsts, hvr, hfc1]; exact h2⟩
                                    | cons rv rt =>
                                        cases rt with
                                        | cons _ _ => exact ⟨fc1 + 1, by simp only [evalMirInsts, hvr, hfc1]; exact h2⟩
                                        | nil =>
                                            obtain ⟨_, hB⟩ := ih _ _ none _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                                              { st with regs := regSet (clobberCallerRegs abi st.regs) retReg rv, flags := none, ast := { st.ast with trace := tr' } }
                                              (regAgrees_stepEff slots effEnv _ _ nextEff hclAg hclFr retReg rv)
                                              (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr rv) trivial
                                              (mapFresh_insert (nextEff + 1) _ (mapFresh_mono (Nat.le_succ nextEff) hclFr) retReg (.eff nextEff) (Nat.lt_succ_self nextEff))
                                              (mapFresh_mono (Nat.le_succ nextEff) hsfr) trivial
                                              (low3Facts_stepEff slots effEnv facts nextEff rv hfa hff)
                                              (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                                            obtain ⟨fn1, hfn1⟩ := hB o f2'
                                              (fun nm as st' o' f' hlt => hC nm as st' o' f' (Nat.lt_trans hlt (Nat.lt_succ_self f2')))
                                              (fun cs b0 as st' o' f' h1' h2' h3' hlt => hK cs b0 as st' o' f' h1' h2' h3' (Nat.lt_trans hlt (Nat.lt_succ_self f2'))) h2
                                            let fm := Nat.max fc1 fn1
                                            have hfcM := (evalMir_mono_aux abi mod fc1).2 callee argVals st.ast (.ret [rv] tr') fm (Nat.le_max_left _ _) hfc1
                                            have hfnM := (evalMir_mono_aux abi mod fn1).1 fn rest term _ o fm (Nat.le_max_right _ _) hfn1
                                            exact ⟨fm + 1, by simp only [evalMirInsts, hvr, hfcM]; exact hfnM⟩
          | callRt sym argRegs retReg =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : symLookupList rm argRegs with | none => simp [ha] at hsym | some eargs =>
                  simp only [ha] at hsym
                  cases hcont : symExecMirTree abi fn cuts (depth + 1) ((symClobberCallerRegs abi rm).insert retReg (.eff nextEff)) sm none facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨argVals, hme, hvr⟩ := symLookupList_reg slots effEnv rm st.regs hrag argRegs eargs ha
                      have hclAg := regAgrees_clobberCaller abi slots effEnv rm st.regs hrag
                      have hclFr := mapFresh_clobberCaller abi nextEff rm hrfr
                      let rv := rtCallStepVal sym argVals st.ast.rtSeq
                      obtain ⟨hF, hB⟩ := ih _ _ none _ _ term cont slots (fun i => if i == nextEff then some rv else effEnv i)
                        { st with regs := regSet (clobberCallerRegs abi st.regs) retReg rv, flags := none, ast := { st.ast with rtSeq := st.ast.rtSeq + 1 } }
                        (regAgrees_stepEff slots effEnv _ _ nextEff hclAg hclFr retReg rv)
                        (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr rv) trivial
                        (mapFresh_insert (nextEff + 1) _ (mapFresh_mono (Nat.le_succ nextEff) hclFr) retReg (.eff nextEff) (Nat.lt_succ_self nextEff))
                        (mapFresh_mono (Nat.le_succ nextEff) hsfr) trivial
                        (low3Facts_stepEff slots effEnv facts nextEff rv hfa hff)
                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hvr] using h1)
                               exact ⟨f2, by simp only [evalSymTree, hme]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, hme] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalMirInsts, hvr]; exact hf1⟩⟩
          | gcSafepoint ls rels =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hsp : symExecSafepoint rm sm ls rels with | none => simp [hsp] at hsym | some rm' =>
                  simp only [hsp] at hsym
                  obtain ⟨regs', hex, hrag', hrfr'⟩ := symExecSafepoint_sound slots effEnv rm rm' sm st.regs st.slots nextEff ls rels hrag hsag hrfr hsfr hsp
                  obtain ⟨hF, hB⟩ := ih _ _ none _ _ term tree slots effEnv { st with regs := regs', flags := none }
                    hrag' hsag trivial hrfr' hsfr trivial hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hex] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hex]; exact hf1⟩⟩
          | printReg src =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hs : rm.find? src with | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym
                  cases hcont : symExecMirTree abi fn cuts (depth + 1) rm sm fl facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨vv, hve, hvr⟩ := hrag src es hs
                      obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some vv else effEnv i)
                        { st with ast := { st.ast with trace := st.ast.trace ++ [vv] } }
                        (regAgrees_stepEff_keep slots effEnv rm st.regs nextEff hrag hrfr vv)
                        (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr vv)
                        (flagAgrees_stepEff slots effEnv fl st.flags nextEff vv hflag hffr)
                        (mapFresh_mono (Nat.le_succ nextEff) hrfr) (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                        (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                        (low3Facts_stepEff slots effEnv facts nextEff vv hfa hff)
                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hvr] using h1)
                               exact ⟨f2, by simp only [evalSymTree, hve]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, hve] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalMirInsts, hvr]; exact hf1⟩⟩
          | allocReg dst sz =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hs : rm.find? sz with | none => simp [hs] at hsym | some es =>
                  simp only [hs] at hsym
                  cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨vs, hse, hsv⟩ := hrag sz es hs
                      let ptr := st.ast.nextAlloc; let nxt := ptr + (if vs.toInt > 0 then vs else 8)
                      obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some ptr else effEnv i)
                        { st with regs := regSet st.regs dst ptr, ast := { st.ast with nextAlloc := nxt } }
                        (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst ptr)
                        (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr ptr)
                        (flagAgrees_stepEff slots effEnv fl st.flags nextEff ptr hflag hffr)
                        (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                        (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                        (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                        (low3Facts_stepEff slots effEnv facts nextEff ptr hfa hff)
                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                      exact ⟨fun o f1 hC hK h1 => by
                               obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hsv] using h1)
                               exact ⟨f2, by simp only [evalSymTree, hse]; exact hf2⟩,
                             fun o f2 hC hK h2 => by
                               simp only [evalSymTree, hse] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                               exact ⟨f1, by simp only [evalMirInsts, hsv]; exact hf1⟩⟩
          | reuseReg dst buf sz =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases hb : rm.find? buf <;> cases hs : rm.find? sz <;> simp only [hb, hs] at hsym
              all_goals try contradiction
              rename_i eb es
              cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term with
              | none => simp [hcont] at hsym | some cont =>
                  simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                  obtain ⟨vb, hbe, hbv⟩ := hrag buf eb hb
                  obtain ⟨vs, _, hsv⟩ := hrag sz es hs
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some vb else effEnv i)
                    { st with regs := regSet st.regs dst vb }
                    (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst vb)
                    (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr vb)
                    (flagAgrees_stepEff slots effEnv fl st.flags nextEff vb hflag hffr)
                    (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                    (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                    (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                    (low3Facts_stepEff slots effEnv facts nextEff vb hfa hff)
                    (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => by
                           obtain ⟨f2, hf2⟩ := hF o f1 hC hK (by simpa [evalMirInsts, hbv, hsv] using h1)
                           exact ⟨f2, by simp only [evalSymTree, hbe]; exact hf2⟩,
                         fun o f2 hC hK h2 => by
                           simp only [evalSymTree, hbe] at h2; cases (hB o f2 hC hK h2); rename_i f1 hf1
                           exact ⟨f1, by simp only [evalMirInsts, hbv, hsv]; exact hf1⟩⟩
          | checkBoundsReg dst idx len =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              cases ha : rm.find? idx <;> cases hb : rm.find? len <;> simp only [ha, hb] at hsym
              all_goals try contradiction
              rename_i ei el; cases (hrag idx ei ha); rename_i vi hpat244; cases hpat244; rename_i hie hiv
              obtain ⟨vl, hle, hlv⟩ := hrag len el hb
              cases hsafe : symEffAlwaysSafe (.checkBounds ei el) with
              | true =>
                  simp only [hsafe, ite_true] at hsym; have hoob : (vi.toInt < 0 || vi.toInt >= vl.toInt) = false := by
                    cases ei <;> cases el <;> simp [symEffAlwaysSafe] at hsafe
                    rename_i ci cl; simp [evalSym] at hie hle; subst hie; subst hle
                    have h1 : ¬ (ci.toInt < 0) := by omega
                    have h2 : ¬ (ci.toInt ≥ cl.toInt) := by omega
                    simp [h1, h2]
                  obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv { st with regs := regSet st.regs dst vi }
                    (regAgrees_insert slots effEnv rm st.regs hrag dst ei vi hie) hsag hflag
                    (mapFresh_insert nextEff rm hrfr dst ei (hrfr idx ei ha)) hsfr hffr hfa hff hsym onCall onCut hCm hCutM
                  exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts, hiv, hlv, hoob] using h1),
                         fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts, hiv, hlv, hoob, Bool.false_eq_true, ite_false]; exact hf1⟩⟩
              | false =>
                  simp only [hsafe, Bool.false_eq_true, ite_false] at hsym
                  cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst (.eff nextEff)) sm fl facts (nextEff + 1) rest term with
                  | none => simp [hcont] at hsym | some cont =>
                      simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                      obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots (fun i => if i == nextEff then some vi else effEnv i)
                        { st with regs := regSet st.regs dst vi }
                        (regAgrees_stepEff slots effEnv rm st.regs nextEff hrag hrfr dst vi)
                        (slotAgrees_stepEff slots effEnv sm st.slots nextEff hsag hsfr vi)
                        (flagAgrees_stepEff slots effEnv fl st.flags nextEff vi hflag hffr)
                        (mapFresh_insert (nextEff + 1) rm (mapFresh_mono (Nat.le_succ nextEff) hrfr) dst (.eff nextEff) (Nat.lt_succ_self nextEff))
                        (mapFresh_mono (Nat.le_succ nextEff) hsfr)
                        (by cases fl with | none => trivial | some p => exact ⟨freshEffs_mono (Nat.le_succ nextEff) hffr.1, freshEffs_mono (Nat.le_succ nextEff) hffr.2⟩)
                        (low3Facts_stepEff slots effEnv facts nextEff vi hfa hff)
                        (fun e he => freshEffs_mono (Nat.le_succ nextEff) (hff e he)) hcont onCall onCut hCm hCutM
                      refine ⟨?_, ?_⟩
                      . intro o f1 hC hK h1; simp only [evalMirInsts, hiv, hlv] at h1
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
                          exact ⟨f1, by simp only [evalMirInsts, hiv, hlv, hoob, Bool.false_eq_true, ite_false]; exact hf1⟩
                        · simp only [hoob, ite_true] at h2
                          exact ⟨0, by simp only [evalMirInsts, hiv, hlv, hoob, ite_true]; exact h2⟩
          | checkTagReg dst v tag =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              by_cases hge8 : tag ≥ 8
              · simp [hge8] at hsym
              . simp only [hge8, ite_false] at hsym; have hlt8 : tag < 8 := by omega
                cases hv : rm.find? v with | none => simp [hv] at hsym | some ev =>
                    simp only [hv] at hsym
                    cases hcont : symExecMirTree abi fn cuts (depth + 1) (rm.insert dst ev) sm fl (if tag == 0 then ev :: facts else facts) nextEff rest term with
                    | none => simp only [hcont, Option.map_none] at hsym; cases hsym | some cont =>
                        simp only [hcont, Option.map_some, Option.some.injEq] at hsym; subst hsym
                        obtain ⟨vv, hve, hvv⟩ := hrag v ev hv
                        let cond := normBinFacts facts .eq (normBinFacts facts .bitAnd ev (.const 7)) (.const (Int64.ofNat tag))
                        have hcond : evalSym slots effEnv cond = some (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag)) :=
                          evalSym_normBinFacts slots effEnv facts hfa .eq _ (.const (Int64.ofNat tag)) (tvAnd64 vv 7) (Int64.ofNat tag)
                            (evalSym_normBinFacts slots effEnv facts hfa .bitAnd ev (.const 7) vv 7 hve rfl) rfl
                        have hTagIff : (tvEq64 (tvAnd64 vv 7) (Int64.ofNat tag) != 0) = !((vv.toUInt64 &&& 7).toNat != tag) := by
                          have h7 : (tvAnd64 vv 7 == Int64.ofNat tag) = ((vv.toUInt64 &&& 7).toNat == tag) := by
                            simp only [tvAnd64, BEq.beq]; have h1 : (vv &&& 7).toUInt64 = (vv.toUInt64 &&& 7) := rfl
                            have h2 : (Int64.ofNat tag).toUInt64.toNat = tag := by change tag % 18446744073709551616 = tag; omega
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
                            refine ⟨?_, ?_⟩
                            . intro o f1 _ _ h1; simp only [evalMirInsts, hvv, hbad, ite_true] at h1
                              refine ⟨0, ?_⟩
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond]
                              simp only [evalSymTree, hcond, hcnz, Bool.false_eq_true, ite_false]; exact h1
                            · intro o f2 _ _ h2
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond] at h2
                              simp only [evalSymTree, hcond, hcnz, Bool.false_eq_true, ite_false] at h2
                              exact ⟨0, by simp only [evalMirInsts, hvv, hbad, ite_true]; exact h2⟩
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
                              · simp only [ite_true]; intro e he; cases he with | head => exact hrfr v ev hv | tail _ hm => exact hff e hm
                            obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term cont slots effEnv { st with regs := regSet st.regs dst vv }
                              (regAgrees_insert slots effEnv rm st.regs hrag dst ev vv hve) hsag hflag
                              (mapFresh_insert nextEff rm hrfr dst ev (hrfr v ev hv)) hsfr hffr hfa' hff' hcont onCall onCut hCm hCutM
                            refine ⟨?_, ?_⟩
                            · intro o f1 hC hK h1
                              simp only [evalMirInsts, hvv, hbad, Bool.false_eq_true, ite_false] at h1
                              cases (hF o f1 hC hK h1); rename_i f2 hf2; refine (.intro f2 ?_)
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond]
                              simp only [evalSymTree, hcond, hcnz, ite_true]; exact hf2
                            · intro o f2 hC hK h2
                              rw [evalSymTree_normIte onCall onCut slots nextEff effEnv cond _ hcond] at h2
                              simp only [evalSymTree, hcond, hcnz, ite_true] at h2
                              obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2
                              exact ⟨f1, by simp only [evalMirInsts, hvv, hbad, Bool.false_eq_true, ite_false]; exact hf1⟩
          | clobberFlags =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              obtain ⟨hF, hB⟩ := ih rm sm none facts nextEff term tree slots effEnv { st with flags := none } hrag hsag trivial hrfr hsfr trivial hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts]; exact hf1⟩⟩
          | clobberReg dst clob =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              have hrag' : RegAgrees slots effEnv (rm.erase dst) (regUnset st.regs dst) := by
                intro u e hu; rw [NatMap.find?_erase] at hu; cases hud : (u == dst) with
                | true => simp [hud] at hu | false =>
                    simp only [hud, Bool.false_eq_true, ite_false] at hu
                    obtain ⟨v, hv1, hv2⟩ := hrag u e hu
                    exact ⟨v, hv1, by simp [regUnset, hud, hv2]⟩
              have hrfr' : MapFresh nextEff (rm.erase dst) := by
                intro u e hu; rw [NatMap.find?_erase] at hu; cases hud : (u == dst) with
                | true => simp [hud] at hu
                | false => simp only [hud, Bool.false_eq_true, ite_false] at hu; exact hrfr u e hu
              have hfl' : FlagAgrees slots effEnv (if clob then none else fl) (if clob then none else st.flags) := by
                cases clob with | false => exact hflag | true => trivial
              have hffr' : FlagFresh nextEff (if clob then none else fl) := by
                cases clob with | false => exact hffr | true => trivial
              obtain ⟨hF, hB⟩ := ih (rm.erase dst) sm (if clob then none else fl) facts nextEff term tree slots effEnv
                { st with regs := regUnset st.regs dst, flags := if clob then none else st.flags }
                hrag' hsag hfl' hrfr' hsfr hffr' hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts]; exact hf1⟩⟩
          | nop =>
              unfold symExecMirTree symExecMirTreeFast symExecMirInstsAux at hsym; dsimp only at hsym; simp only [symExecMirInstsAux_eq] at hsym
              obtain ⟨hF, hB⟩ := ih _ _ _ _ _ term tree slots effEnv st hrag hsag hflag hrfr hsfr hffr hfa hff hsym onCall onCut hCm hCutM
              exact ⟨fun o f1 hC hK h1 => hF o f1 hC hK (by simpa [evalMirInsts] using h1),
                     fun o f2 hC hK h2 => by obtain ⟨f1, hf1⟩ := hB o f2 hC hK h2; exact ⟨f1, by simp only [evalMirInsts]; exact hf1⟩⟩

private theorem checkModMir_find_pair (optMod : AirMod) (abi : TargetAbi) (wit : Stage2Witness)
    (fsL : List AirFn) (fsM : List MirFn) (nm : String)
    (h : checkModMirRefines optMod abi wit fsL fsM = true) :
    (∀ fL, fsL.find? (fun f => f.name == nm) = some fL →
      ∃ fM, fsM.find? (fun f => f.name == nm) = some fM ∧ checkMirFnRefines optMod abi wit fL fM = true) ∧
    (∀ fM, fsM.find? (fun f => f.name == nm) = some fM →
      ∃ fL, fsL.find? (fun f => f.name == nm) = some fL ∧ checkMirFnRefines optMod abi wit fL fM = true) := by
  induction fsL generalizing fsM with
  | nil => cases fsM with | nil => exact ⟨fun _ hf => by simp at hf, fun _ hf => by simp at hf⟩ | cons _ _ => simp [checkModMirRefines] at h
  | cons fL rL ih =>
      cases fsM with | nil => simp [checkModMirRefines] at h | cons fM rM =>
          simp only [checkModMirRefines, Bool.and_eq_true] at h; have hnm : fL.name = fM.name := by
            have := h.1; simp only [checkMirFnRefines_eq, Bool.and_eq_true] at this; exact beq_iff_eq.mp this.1.1.1.1.1.1.1
          cases (ih rM h.2); rename_i ih1 ih2; constructor
          . intro g hg; simp only [List.find?_cons] at hg |-; cases heq : (fL.name == nm)
            · simp only [heq] at hg; have heqM : (fM.name == nm) = false := by rw [← hnm]; exact heq
              simp only [heqM]; exact ih1 g hg
            · simp only [heq, Option.some.injEq] at hg; subst hg
              have heqM : (fM.name == nm) = true := by rw [← hnm]; exact heq
              exact ⟨fM, by simp [heqM], h.1⟩
          . intro g hg; simp only [List.find?_cons] at hg |-; cases heq : (fM.name == nm)
            · simp only [heq] at hg; have heqL : (fL.name == nm) = false := by rw [hnm]; exact heq
              simp only [heqL]; exact ih2 g hg
            · simp only [heq, Option.some.injEq] at hg; subst hg
              have heqL : (fL.name == nm) = true := by rw [hnm]; exact heq
              exact ⟨fL, by simp [heqL], h.1⟩

private theorem s2CutsBijective_find_air {cs : List Stage2CutSpec} (hb : s2CutsBijective cs = true)
    {c : Stage2CutSpec} (hmem : c ∈ cs) : cs.find? (fun q => q.airCut == c.airCut) = some c := by
  induction cs with | nil => cases hmem | cons q qs ih =>
      have hb := s2CutsBijective_cons q qs hb; cases hmem with | head => simp | tail _ hmt =>
          have hne : (q.airCut == c.airCut) = false := by
            by_cases he : q.airCut == c.airCut
            · have h1 : qs.any (fun r => r.airCut == q.airCut || r.mirCut == q.mirCut) = true := by
                rw [List.any_eq_true]; exact ⟨c, hmt, by simp [(beq_iff_eq.mp he).symm]⟩
              rw [hb.1] at h1; contradiction
            · exact Bool.eq_false_iff.mpr he
          simp only [List.find?_cons, hne]; exact ih hb.2 hmt

private theorem s2CutsBijective_find_mir {cs : List Stage2CutSpec} (hb : s2CutsBijective cs = true)
    {c : Stage2CutSpec} (hmem : c ∈ cs) :
    (cs.map (fun q => (q.mirCut, q.airCut))).find? (fun p => p.1 == c.mirCut) = some (c.mirCut, c.airCut) := by
  induction cs with | nil => cases hmem | cons q qs ih =>
      have hb := s2CutsBijective_cons q qs hb; cases hmem with | head => simp | tail _ hmt =>
          have hne : (q.mirCut == c.mirCut) = false := by
            by_cases he : q.mirCut == c.mirCut
            · have h1 : qs.any (fun r => r.airCut == q.airCut || r.mirCut == q.mirCut) = true := by
                rw [List.any_eq_true]; exact ⟨c, hmt, by simp [(beq_iff_eq.mp he).symm]⟩
              rw [hb.1] at h1; contradiction
            · exact Bool.eq_false_iff.mpr he
          simp only [List.map_cons, List.find?_cons, hne]; exact ih hb.2 hmt

private theorem evalSymTree_rename_s2
    (onCall : String → List Int64 → AirState → Nat → EvalRes)
    (onCutL onCutM : BlockId → List Int64 → AirState → Nat → EvalRes)
    (cmap : List (BlockId × BlockId))
    (hCutEq : ∀ cid as st f,
      onCutL (match cmap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st f =
      onCutM cid as st f)
    (t : SymTree) :
    ∀ slots effIdx effEnv st fuel,
      evalSymTree onCall onCutL slots effIdx effEnv (renameSymTreeCuts cmap t) st fuel =
      evalSymTree onCall onCutM slots effIdx effEnv t st fuel := by
  induction t with
  | ret _ | trap _ | tailcall _ _ => intro _ _ _ _ _; rfl | jmp cid es =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts]
      cases hmap : cmap.find? (fun p => p.1 == cid) with
      | none =>
          cases fuel with | zero => simp [evalSymTree] | succ f' =>
            simp only [evalSymTree]; cases es.mapM (evalSym slots effEnv) with
            | none => rfl | some vs => have := hCutEq cid vs st f'; simp [hmap] at this; exact this
      | some p =>
          cases fuel with | zero => simp [evalSymTree] | succ f' =>
            simp only [evalSymTree]; cases es.mapM (evalSym slots effEnv) with
            | none => rfl | some vs => have := hCutEq cid vs st f'; simp [hmap] at this; exact this
  | branch c tb fb iht ihf =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts, evalSymTree]; cases evalSym slots effEnv c with
      | none => rfl | some cv =>
          by_cases hnz : (cv != 0)
          · simp only [hnz, ite_true]; exact iht _ _ _ _ _
          · simp only [hnz]; exact ihf _ _ _ _ _
  | letJoin lhs cont ihl ihc =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts, evalSymTree]; rw [ihl]
      cases evalSymTree onCall onCutM slots effIdx effEnv lhs st fuel with | timeout => rfl | done ol =>
          cases ol with | ub | trap _ _ => rfl | ret rvs _ =>
              cases rvs with | nil => rfl | cons v rs => cases rs with | nil => exact ihc _ _ _ _ _ | cons _ _ => rfl
  | eff e next ih =>
      intro slots effIdx effEnv st fuel; simp only [renameSymTreeCuts, evalSymTree]; cases e with
      | divS ea eb =>
          dsimp only; cases evalSym slots effEnv ea <;> cases evalSym slots effEnv eb <;> dsimp only <;> try rfl
          rename_i va vb; cases (vb == 0)
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | remS ea eb =>
          dsimp only; cases evalSym slots effEnv ea <;> cases evalSym slots effEnv eb <;> dsimp only <;> try rfl
          rename_i va vb; cases (vb == 0)
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | checkBounds ei el =>
          dsimp only; cases evalSym slots effEnv ei <;> cases evalSym slots effEnv el <;> dsimp only <;> try rfl
          rename_i vi vl; cases (decide (vi.toInt < 0) || decide (vi.toInt ≥ vl.toInt))
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | checkTag ev tag =>
          dsimp only; cases evalSym slots effEnv ev <;> dsimp only <;> try rfl
          rename_i vv; cases ((vv.toUInt64 &&& 7).toNat != tag)
          · simp only [Bool.false_eq_true, ite_false]; exact ih _ _ _ _ _
          · rfl
      | load ea w => dsimp only; cases evalSym slots effEnv ea with | none => rfl | some _ => exact ih _ _ _ _ _
      | store ea ev w => dsimp only; cases evalSym slots effEnv ea with | none => rfl | some _ => cases evalSym slots effEnv ev with | none => rfl | some _ => exact ih _ _ _ _ _
      | call callee eargs =>
          dsimp only; cases fuel with | zero => rfl | succ f' =>
            cases List.mapM (evalSym slots effEnv) eargs with | none => rfl | some vs =>
              dsimp only; cases onCall callee vs st f' with | timeout => rfl | done co =>
                cases co with | ub | trap _ _ => rfl | ret rvs tr' =>
                  cases rvs with | nil => rfl | cons rv rt => cases rt with | nil => exact ih _ _ _ _ _ | cons _ _ => rfl
      | callRt sym eargs => dsimp only; cases List.mapM (evalSym slots effEnv) eargs with | none => rfl | some _ => exact ih _ _ _ _ _
      | printI64 ev | allocFresh ev | reuseInPlace ev _ => dsimp only; cases evalSym slots effEnv ev with | none => rfl | some _ => exact ih _ _ _ _ _
      | tvecLen _ ev _ =>
          dsimp only; cases evalSym slots effEnv ev with
          | none => rfl | some _ => dsimp only; split <;> exact ih _ _ _ _ _
      | i64Clz ev =>
          dsimp only; cases evalSym slots effEnv ev with
          | none => rfl | some _ => dsimp only; split <;> exact ih _ _ _ _ _

private noncomputable def mirCutOracle (abi : TargetAbi) (mod : MirMod) (fn : MirFn) (cuts : List Stage2CutSpec)
    (mid : BlockId) (as : List Int64) (ast : AirState) (_ : Nat) : EvalRes :=
  letI := Classical.propDecidable
  if h : ∃ o, ∀ (cs : Stage2CutSpec) (b : MirBlk) (st' : MirState), findMirCut? cuts mid = some cs → findMirBlk? fn mid = some b →
      evalRegList st'.regs cs.liveRegs = some as → st'.ast = ast →
      ∃ f, evalMirInsts abi mod fn b.insts b.term { st' with flags := none } f = .done o
  then .done (Classical.choose h) else .timeout

private noncomputable def airCutOracleS2 (mod : AirMod) (fn : AirFn)
    (cid : BlockId) (as : List Int64) (ast : AirState) (_ : Nat) : EvalRes :=
  letI := Classical.propDecidable
  if h : ∃ o, ∀ b e0 e', findBlk? fn cid = some b → envBindList e0 b.params as = some e' →
      ∃ f, evalAirInsts mod fn b.insts b.term e' ast f = .done o
  then .done (Classical.choose h) else .timeout

private theorem regAgrees_of_evalRegList (rs : List RegId) (vs : List Int64) (regs : RegId → Option Int64)
    (hdist : varsDistinct rs = true) (hev : evalRegList regs rs = some vs) :
    RegAgrees (fun i => vs[i]?) (fun _ => none) (initSymMap rs) regs := by
  have hgo : ∀ (idx : Nat) (m : NatMap SymExpr) (ps : List RegId) (as : List Int64),
      varsDistinct ps = true →
      (∀ r, ps.contains r = true → m.find? r = none) →
      (∀ i, i < as.length → (fun k => vs[k]?) (idx + i) = as[i]?) →
      RegAgrees (fun k => vs[k]?) (fun _ => none) m regs →
      evalRegList regs ps = some as →
      RegAgrees (fun k => vs[k]?) (fun _ => none) (initSymMap.go idx m ps) regs := by
    intro idx m ps
    induction ps generalizing idx m with | nil => intro as _ _ _ hag _; exact hag | cons p ps ih =>
        intro as hdist hdisj hshift hag hev; have hdist := varsDistinct_cons p ps hdist
        simp only [evalRegList] at hev; cases hp : regs p with | none => simp [hp] at hev | some a =>
            cases hr : evalRegList regs ps with | none => simp [hp, hr] at hev | some as' =>
                simp only [hp, hr, Option.some.injEq] at hev; subst hev
                have hag' : RegAgrees (fun k => vs[k]?) (fun _ => none) (m.insert p (.slot idx)) regs := by
                  intro r e hf; rw [NatMap.find?_insert] at hf; by_cases hrp : r == p
                  · simp [hrp] at hf; subst hf
                    have ha0 : vs[idx]? = some a := by simpa using hshift 0 (Nat.zero_lt_succ _)
                    exact ⟨a, by simp [evalSym, ha0], by rw [beq_iff_eq.mp hrp]; exact hp⟩
                  · simp [hrp] at hf; exact hag r e hf
                exact ih (idx + 1) (m.insert p (.slot idx)) as' hdist.2
                  (fun r hmem => by
                    rw [NatMap.find?_insert]; have hne : (r == p) = false := by
                      by_cases h1 : r = p
                      · subst h1; rw [hdist.1] at hmem; contradiction
                      · simp [BEq.beq, h1]
                    simp [hne]; exact hdisj r (by simp only [List.contains_cons, hmem, Bool.or_true]))
                  (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hshift (i + 1) (Nat.succ_lt_succ hi))
                  hag' hr
  exact hgo 0 .empty rs vs hdist (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ hf => by cases hf) hev

private theorem evalAirInsts_det_s2 (mod : AirMod) (fn : AirFn) (insts : List AirInst) (term : AirTerm)
    (env : AirEnv) (st : AirState) (o1 o2 : Obs) (f1 f2 : Nat)
    (h1 : evalAirInsts mod fn insts term env st f1 = .done o1)
    (h2 : evalAirInsts mod fn insts term env st f2 = .done o2) : o1 = o2 := by
  let fm := Nat.max f1 f2
  have hm1 := (evalAir_mono_aux f1).1 mod fn insts term env st o1 fm (Nat.le_max_left _ _) h1
  have hm2 := (evalAir_mono_aux f2).1 mod fn insts term env st o2 fm (Nat.le_max_right _ _) h2
  rw [hm1] at hm2; cases hm2; rfl

private theorem regBindList_keep (ps : List RegId) (as : List Int64) (r0 r1 : RegId → Option Int64) (v : RegId)
    (hbind : regBindList r0 ps as = some r1) (hnot : ps.contains v = false) : r1 v = r0 v := by
  induction ps generalizing as r0 with
  | nil => cases as <;> simp [regBindList] at hbind; subst hbind; rfl | cons q qs ih =>
      cases as with | nil => simp [regBindList] at hbind | cons b bs =>
          simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
          simp only [regBindList] at hbind; rw [ih bs (regSet r0 q b) hbind hnot.2]; simp [regSet, BEq.beq, hnot.1]

private theorem evalRegList_of_regBind (rs : List RegId) (vs : List Int64) (r0 rg : RegId → Option Int64)
    (hd : varsDistinct rs = true) (hb : regBindList r0 rs vs = some rg) : evalRegList rg rs = some vs := by
  induction rs generalizing vs r0 with | nil => cases vs <;> simp [regBindList] at hb; rfl | cons r rest ih =>
      cases vs with | nil => simp [regBindList] at hb | cons v vs' =>
          have hd := varsDistinct_cons r rest hd; simp only [regBindList] at hb
          have hkeep : rg r = some v := by simpa [regSet] using regBindList_keep rest vs' (regSet r0 r v) rg r hb hd.1
          simp [evalRegList, hkeep, ih vs' (regSet r0 r v) hd.2 hb]

/-- Complete two-way finite simulation between `optMod` (AIR-L) and `mirMod` (Physical MIR) (0 sorry!). -/
theorem checkStage2Mod_eval_eq (optMod : AirMod) (mirMod : MirMod) (abi : TargetAbi) (wit : Stage2Witness)
    (hchk : checkStage2Mod optMod mirMod abi wit = true) :
    ∀ (fnName : String) (args : List Int64) (ast : AirState) (o : Obs),
      (∃ f1, evalAirFn optMod fnName args ast f1 = .done o) ↔
      (∃ f2, evalMirFnSt abi mirMod fnName args ast f2 = .done o) := by
  have hMod : checkModMirRefines optMod abi wit optMod.funcs mirMod.funcs = true := by
    simp only [checkStage2Mod, checkModMirRefinesFast_eq, Bool.and_eq_true] at hchk; exact hchk.2
  -- Forward (`optMod -> mirMod`) by strong induction on `f1`:
  have hFwdAll : ∀ f1,
      (∀ fnName args ast o, evalAirFn optMod fnName args ast f1 = .done o →
        ∃ f2, evalMirFnSt abi mirMod fnName args ast f2 = .done o) ∧
      (∀ (fL : AirFn) (fM : MirFn) (cs : Stage2CutSpec) (bL : AirBlk) (bM : MirBlk) (e0L eL : AirEnv) (args : List Int64) (ast : AirState) (o : Obs),
        checkMirFnRefines optMod abi wit fL fM = true →
        cs ∈ (resolveFnS2Wit wit fL fM).1 →
        findBlk? fL cs.airCut = some bL → findMirBlk? fM cs.mirCut = some bM →
        envBindList e0L bL.params args = some eL →
        evalAirInsts optMod fL bL.insts bL.term eL ast f1 = .done o →
        ∀ stM : MirState, evalRegList stM.regs cs.liveRegs = some args → stM.ast = ast →
        ∃ f2, evalMirInsts abi mirMod fM bM.insts bM.term { stM with flags := none } f2 = .done o) := by
    intro f1
    refine Nat.strongRecOn f1 ?_
    intro f1 ih
    have hRunBlk : ∀ (fL : AirFn) (fM : MirFn) (bL : AirBlk) (bM : MirBlk) (psL : List VarId) (rm0 : NatMap SymExpr)
        (slotEnv : Nat → Option Int64) (e0L eL : AirEnv) (stM : MirState) (o : Obs),
        checkMirFnRefines optMod abi wit fL fM = true →
        SymAgrees slotEnv (fun _ => none) (initSymMap psL) eL →
        RegAgrees slotEnv (fun _ => none) rm0 stM.regs →
        MapFresh 0 rm0 →
        (let (cuts, dep) := resolveFnS2Wit wit fL fM
         match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap psL) [] 0 bL.insts bL.term,
               symExecMirTree abi fM cuts dep rm0 .empty none [] 0 bM.insts bM.term with
         | some tL, some tM => tL = renameSymTreeCuts (cuts.map (fun c => (c.mirCut, c.airCut))) tM | _, _ => False) ->
        evalAirInsts optMod fL bL.insts bL.term eL stM.ast f1 = .done o →
        ∃ f2, evalMirInsts abi mirMod fM bM.insts bM.term { stM with flags := none } f2 = .done o := by
      intro fL fM bL bM psL rm0 slotEnv e0L eL stM o hfn heagL hragM hrfrM hEqT h1
      have hfn0 := hfn
      simp only [checkMirFnRefines_eq, Bool.and_eq_true] at hfn
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hbij⟩, _⟩, hblks⟩ := hfn
      generalize hrw : resolveFnS2Wit wit fL fM = rw at hbij hblks hEqT
      rcases rw with ⟨cuts, dep⟩
      cases hfLb : fL.blks <;> cases hfMb : fM.blks <;> simp only [hfLb, hfMb] at hblks
      all_goals try contradiction
      cases hsh0 : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 _ _ with
      | none => rw [hsh0] at hblks; cases hblks | some _ =>
          cases hsm0 : symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 _ _ with
          | none => rw [hsh0, hsm0] at hblks; cases hblks | some _ =>
              rw [hsh0, hsm0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks; dsimp only at hEqT
              cases htL : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
              | none => rw [htL] at hEqT; exact False.elim hEqT | some tL =>
                  cases htM : symExecMirTree abi fM cuts dep rm0 .empty none [] 0 bM.insts bM.term with
                  | none => rw [htL, htM] at hEqT; exact False.elim hEqT | some tM =>
                      rw [htL, htM] at hEqT; dsimp only at hEqT; let revMap := cuts.map (fun c => (c.mirCut, c.airCut))
                      let onCutL : BlockId → List Int64 → AirState → Nat → EvalRes := fun aid as st' f' =>
                        match cuts.find? (fun c => c.airCut == aid) with
                        | some cs => mirCutOracle abi mirMod fM cuts cs.mirCut as st' f' | none => .timeout
                      let onCutM : BlockId → List Int64 → AirState → Nat → EvalRes := fun mid as st' f' =>
                        match findMirCut? cuts mid with
                        | some _ => mirCutOracle abi mirMod fM cuts mid as st' f' | none => onCutL mid as st' f'
                      have honLMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutL c as st' fa = .done o' → onCutL c as st' fb = .done o' := by intro c as st' o' fa fb _ h; exact h
                      have honMMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutM c as st' fa = .done o' → onCutM c as st' fb = .done o' := by intro c as st' o' fa fb _ h; exact h
                      obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL (cuts.map (·.airCut)) []
                        (initSymMap psL) [] 0 bL.insts bL.term tL slotEnv (fun _ => none) eL stM.ast
                        heagL (initSymMap_fresh psL)
                        (fun _ hm => by cases hm) (fun _ hm => by cases hm) htL
                      obtain ⟨hFL, _⟩ := hSndL (evalMirFnSt abi mirMod) onCutL (fun _ _ _ _ _ _ hle h => (evalMir_mono_aux abi mirMod _).2 _ _ _ _ _ hle h) honLMono
                      have hCutFwd : ∀ c b as e1 e1' st' o' f', (cuts.map (·.airCut)).contains c = true → findBlk? fL c = some b →
                          envBindList e1 b.params as = some e1' → f' < f1 →
                          evalAirInsts optMod fL b.insts b.term e1' st' f' = .done o' → ∃ f2, onCutL c as st' f2 = .done o' := by
                        intro c b as e1 e1' st' o' f' hcm hfb hbe hlt hev
                        rw [List.contains_iff_exists_mem_beq] at hcm
                        obtain ⟨x, hx, hxe⟩ := hcm; rw [List.mem_map] at hx; obtain ⟨cs, hcsm, hcsx⟩ := hx
                        have hca : cs.airCut = c := hcsx.trans (beq_iff_eq.mp hxe).symm
                        have hfindC := s2CutsBijective_find_air hbij hcsm; rw [hca] at hfindC
                        have hcp := hblks.2 cs hcsm; simp only [checkMirCutPair, hca, hfb] at hcp
                        cases hfbM : findMirBlk? fM cs.mirCut with | none => simp [hfbM] at hcp | some bM' =>
                            simp only [hfbM, Bool.and_eq_true, beq_iff_eq] at hcp
                            have hlenM : cs.liveRegs.length = as.length := by
                              rw [← hcp.1.1.1]; have his := envBindList_isSome_iff e1 b.params as; rw [hbe] at his; exact beq_iff_eq.mp his.symm
                            cases hrg0 : regBindList emptyRegs cs.liveRegs as with
                            | none => have his := regBindList_isSome_iff emptyRegs cs.liveRegs as; rw [hrg0, hlenM] at his; simp at his
                            | some rg0 =>
                                have hev0 := evalRegList_of_regBind cs.liveRegs as emptyRegs rg0 hcp.1.2 hrg0
                                have hall : ∀ (cs0 : Stage2CutSpec) (b0 : MirBlk) (st0 : MirState), findMirCut? cuts cs.mirCut = some cs0 → findMirBlk? fM cs.mirCut = some b0 →
                                    evalRegList st0.regs cs0.liveRegs = some as → st0.ast = st' →
                                    ∃ f2, evalMirInsts abi mirMod fM b0.insts b0.term { st0 with flags := none } f2 = .done o' := by
                                  intro cs0 b0 st0 hfc0 hfb0 hrgS hast0
                                  have hfcS : findMirCut? cuts cs.mirCut = some cs := by
                                    have hgo : ∀ qs, s2CutsBijective qs = true → cs ∈ qs → findMirCut? qs cs.mirCut = some cs := by
                                      intro qs; induction qs with | nil => intro _ hm; cases hm | cons q qr ihq =>
                                        intro hbq hm; have hbq := s2CutsBijective_cons q qr hbq
                                        cases hm with | head => simp [findMirCut?] | tail _ hmt =>
                                          have hne : (q.mirCut == cs.mirCut) = false := by
                                            by_cases he : q.mirCut == cs.mirCut
                                            · have h1 : qr.any (fun r => r.airCut == q.airCut || r.mirCut == q.mirCut) = true := by
                                                rw [List.any_eq_true]; exact ⟨cs, hmt, by simp [(beq_iff_eq.mp he).symm]⟩
                                              rw [hbq.1] at h1; contradiction
                                            · exact Bool.eq_false_iff.mpr he
                                          simp only [findMirCut?, List.find?_cons, hne]; exact ihq hbq.2 hmt
                                    exact hgo cuts hbij hcsm
                                  rw [hfcS] at hfc0; cases hfc0; rw [hfbM] at hfb0; cases hfb0
                                  exact (ih f' hlt).2 fL fM cs b bM' e1 e1' as st' o' hfn0 (by rw [hrw]; exact hcsm) (by rw [hca]; exact hfb) hfbM hbe hev st0 hrgS hast0
                                refine (.intro 0 ?_); simp only [onCutL, hfindC]; unfold mirCutOracle; split
                                . rename_i hex; congr 1; have hfcS : findMirCut? cuts cs.mirCut = some cs := by
                                    have hgo : ∀ qs, s2CutsBijective qs = true → cs ∈ qs → findMirCut? qs cs.mirCut = some cs := by
                                      intro qs; induction qs with | nil => intro _ hm; cases hm | cons q qr ihq =>
                                        intro hbq hm; have hbq := s2CutsBijective_cons q qr hbq
                                        cases hm with | head => simp [findMirCut?] | tail _ hmt =>
                                          have hne : (q.mirCut == cs.mirCut) = false := by
                                            by_cases he : q.mirCut == cs.mirCut
                                            · have h1 : qr.any (fun r => r.airCut == q.airCut || r.mirCut == q.mirCut) = true := by
                                                rw [List.any_eq_true]; exact ⟨cs, hmt, by simp [(beq_iff_eq.mp he).symm]⟩
                                              rw [hbq.1] at h1; contradiction
                                            · exact Bool.eq_false_iff.mpr he
                                          simp only [findMirCut?, List.find?_cons, hne]; exact ihq hbq.2 hmt
                                    exact hgo cuts hbij hcsm
                                  let st0 : MirState := { regs := rg0, slots := emptySlots, flags := none, ast := st' }
                                  obtain ⟨fa, hfa'⟩ := Classical.choose_spec hex cs bM' st0 hfcS hfbM hev0 rfl
                                  obtain ⟨fb, hfb'⟩ := hall cs bM' st0 hfcS hfbM hev0 rfl
                                  exact evalMirInsts_det abi mirMod fM bM'.insts bM'.term { st0 with flags := none } _ o' fa fb hfa' hfb'
                                · rename_i hnex; exact absurd ⟨o', hall⟩ hnex
                      obtain ⟨ft, hft⟩ := hFL o f1 (fun nm as st' o' f' hlt => (ih f' hlt).1 nm as st' o') hCutFwd h1
                      rw [hEqT] at hft; have hCutRen : forall cid as st' f',
                          onCutL (match revMap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st' f' =
                          onCutM cid as st' f' := by
                        intro cid as st' f'
                        cases hfc : findMirCut? cuts cid with
                        | none =>
                            have hnone : revMap.find? (fun p => p.1 == cid) = none := by
                              cases hf : revMap.find? (fun p => p.1 == cid) with | none => rfl | some p =>
                                  have hm0 := List.mem_of_find?_eq_some hf
                                  have hpe : p.1 = cid := beq_iff_eq.mp (List.find?_some (p := fun (q : BlockId × BlockId) => q.1 == cid) hf)
                                  simp only [revMap, List.mem_map] at hm0; obtain ⟨q, hqm, hqp⟩ := hm0
                                  have hq2 : q.mirCut = cid := by cases hqp; exact hpe
                                  have hcon : (findMirCut? cuts cid).isSome = true := by
                                    have h1 := List.find?_isSome (p := fun (r : Stage2CutSpec) => r.mirCut == cid) (xs := cuts)
                                    simp only [findMirCut?]; rw [h1]; exact ⟨q, hqm, by rw [hq2]; exact beq_self_eq_true cid⟩
                                  rw [hfc] at hcon; cases hcon
                            simp only [onCutM, hfc, hnone]
                        | some cs =>
                            have hcsm := List.mem_of_find?_eq_some hfc
                            have hmid : cs.mirCut = cid := beq_iff_eq.mp (List.find?_some (p := fun (q : Stage2CutSpec) => q.mirCut == cid) hfc)
                            have hfindR := s2CutsBijective_find_mir hbij hcsm; rw [hmid] at hfindR
                            have hfindA := s2CutsBijective_find_air hbij hcsm
                            simp only [onCutM, hfc, revMap] at hfindR ⊢; rw [hfindR]; dsimp only [onCutL]; rw [hfindA]; dsimp only; rw [hmid]
                      rw [evalSymTree_rename_s2 (evalMirFnSt abi mirMod) onCutL onCutM revMap hCutRen tM] at hft
                      obtain ⟨_, hBM⟩ := symExecMirTree_sound abi mirMod dep fM cuts rm0 .empty none [] 0
                        bM.insts bM.term tM slotEnv (fun _ => none) { stM with flags := none }
                        hragM (fun _ _ hf => by cases hf) trivial
                        hrfrM (fun _ _ hf => by cases hf) trivial (fun _ hm => by cases hm) (fun _ hm => by cases hm)
                        htM (evalMirFnSt abi mirMod) onCutM (fun _ _ _ _ _ _ hle h => (evalMir_mono_aux abi mirMod _).2 _ _ _ _ _ hle h) honMMono
                      exact hBM o ft (fun nm as st' o' f' _ h => ⟨f', h⟩)
                        (fun cs b as st' o' f' hfc hfb hrg _ hc => by
                          simp only [onCutM, hfc] at hc; unfold mirCutOracle at hc; split at hc
                          · rename_i hex; simp only [EvalRes.done.injEq] at hc; subst hc
                            exact Classical.choose_spec hex cs b st' hfc hfb hrg rfl
                          · cases hc) hft
    refine ⟨?_, ?_⟩
    . intro fnName args ast o h1; simp only [evalAirFn] at h1; cases hfL : findFn? optMod fnName with
      | none =>
          simp only [hfL] at h1; cases hfM : findMirFn? mirMod fnName with
          | none => exact (.intro 0 (by simp only [evalMirFnSt, hfM]; exact h1)) | some fM =>
              obtain ⟨fL, hfL', _⟩ := (checkModMir_find_pair optMod abi wit optMod.funcs mirMod.funcs fnName hMod).2 fM hfM
              change findFn? optMod fnName = some fL at hfL'; rw [hfL] at hfL'; cases hfL'
      | some fL =>
          obtain ⟨fM, hfM0, hfn⟩ := (checkModMir_find_pair optMod abi wit optMod.funcs mirMod.funcs fnName hMod).1 fL hfL
          have hfM : findMirFn? mirMod fnName = some fM := hfM0; have hfn0 := hfn
          simp only [checkMirFnRefines_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfn
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hplen⟩, hplt⟩, hdistL⟩, hdistM⟩, _⟩, _⟩, hblks⟩ := hfn
          cases hfLb : fL.blks with | nil => simp [hfLb] at hblks | cons bL0 _ =>
          cases hfMb : fM.blks with | nil => simp [hfLb, hfMb] at hblks | cons bM0 _ =>
            simp only [hfL, hfLb] at h1
            cases hbindL : envBindList emptyEnv fL.params args with
            | none =>
                simp only [hbindL] at h1
                have hne : fM.paramRegs.length ≠ args.length := by
                  rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hbindL] at his; simp at his; exact his
                have hbindM : regBindList emptyRegs fM.paramRegs args = none := by
                  cases hb : regBindList emptyRegs fM.paramRegs args with
                  | none => rfl | some _ => have his := regBindList_isSome_iff emptyRegs fM.paramRegs args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                exact ⟨0, by simp only [evalMirFnSt, hfM, hfMb, hbindM]; exact h1⟩
            | some eL0 =>
                simp only [hbindL] at h1; have hlen : fM.paramRegs.length = args.length := by
                  rw [← hplen]; have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hbindL] at his; exact beq_iff_eq.mp his.symm
                cases hbindM : regBindList emptyRegs fM.paramRegs args with
                | none => have his := regBindList_isSome_iff emptyRegs fM.paramRegs args; rw [hbindM, hlen] at his; simp at his
                | some regs0 =>
                    have hEqT : (let (cuts, dep) := resolveFnS2Wit wit fL fM
                        match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term,
                              symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 bM0.insts bM0.term with
                        | some tL, some tM => tL = renameSymTreeCuts (cuts.map (fun c => (c.mirCut, c.airCut))) tM | _, _ => False) := by
                      simp only [hfLb, hfMb] at hblks; generalize resolveFnS2Wit wit fL fM = rw at hblks ⊢; rcases rw with ⟨cuts, dep⟩; dsimp only at hblks ⊢
                      cases ht1 : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                      | none => rw [ht1] at hblks; cases hblks
                      | some t1 => cases ht2 : symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 bM0.insts bM0.term with
                        | none => rw [ht1, ht2] at hblks; cases hblks
                        | some t2 => rw [ht1, ht2] at hblks; simp only [Bool.and_eq_true] at hblks; exact symTreeEq_eq _ _ hblks.1
                    let stM0 : MirState := { regs := seedCalleeRegs fM.savedCalleeRegs fM.paramRegs regs0, slots := emptySlots, flags := none, ast := ast }
                    have hrag0 := initMirEntrySymMap_agrees fM.savedCalleeRegs fM.paramRegs args regs0 (fun _ => 0)
                      (regAgrees_of_evalRegList fM.paramRegs args regs0 hdistM (evalRegList_of_regBind fM.paramRegs args emptyRegs regs0 hdistM hbindM))
                      (initSymMap_dom fM.paramRegs) (by rw [← hplen]; exact hplt)
                    obtain ⟨f2, hf2⟩ := hRunBlk fL fM bL0 bM0 fL.params (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs)
                      (mirSlotEnv args (fun _ => 0)) emptyEnv eL0 stM0 o hfn0
                      (initSymMap_agrees_mirSlotEnv emptyEnv fL.params args eL0 (fun _ => 0) hdistL hbindL hplt)
                      hrag0 (initMirEntrySymMap_fresh fM.savedCalleeRegs fM.paramRegs) hEqT h1
                    exact ⟨f2, by simp only [evalMirFnSt, hfM, hfMb, hbindM]; exact hf2⟩
    · intro fL fM cs bL bM e0L eL args ast o hfn hmem hbL hbM hbindL h1 stM hregM hastM
      have hfn0 := hfn; simp only [checkMirFnRefines_eq, Bool.and_eq_true] at hfn; obtain ⟨_, hblks⟩ := hfn
      have hcp : varsDistinct bL.params = true ∧ varsDistinct cs.liveRegs = true ∧
          (let (cuts, dep) := resolveFnS2Wit wit fL fM
           match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term,
                 symExecMirTree abi fM cuts dep (initSymMap cs.liveRegs) .empty none [] 0 bM.insts bM.term with
           | some tL, some tM => tL = renameSymTreeCuts (cuts.map (fun c => (c.mirCut, c.airCut))) tM | _, _ => False) := by
        generalize resolveFnS2Wit wit fL fM = rw at hmem hblks ⊢; rcases rw with ⟨cuts, dep⟩
        cases hfLb : fL.blks <;> cases hfMb : fM.blks <;> simp only [hfLb, hfMb] at hblks
        all_goals try contradiction
        cases ht1 : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 _ _ with
        | none => rw [ht1] at hblks; cases hblks
        | some _ => cases ht2 : symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 _ _ with
          | none => rw [ht1, ht2] at hblks; cases hblks | some _ =>
              rw [ht1, ht2] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks
              have hc := hblks.2 cs hmem; simp only [checkMirCutPair, hbL, hbM, Bool.and_eq_true] at hc
              refine ⟨hc.1.1.2, hc.1.2, ?_⟩; dsimp only
              cases h1' : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term with
              | none => rw [h1'] at hc; cases hc.2
              | some t1 => cases h2' : symExecMirTree abi fM cuts dep (initSymMap cs.liveRegs) .empty none [] 0 bM.insts bM.term with
                | none => rw [h1', h2'] at hc; cases hc.2 | some t2 => rw [h1', h2'] at hc; exact symTreeEq_eq _ _ hc.2
      subst hastM; exact hRunBlk fL fM bL bM bL.params (initSymMap cs.liveRegs) (fun i => args[i]?) e0L eL stM o hfn0
        (initSymMap_agrees_any e0L bL.params args eL hcp.1 hbindL)
        (regAgrees_of_evalRegList cs.liveRegs args stM.regs hcp.2.1 hregM) (initSymMap_fresh cs.liveRegs) hcp.2.2 h1
  -- Backward (`mirMod -> optMod`) by strong induction on `f2` (exact mirror!):
  have hBwdAll : ∀ f2,
      (∀ fnName args ast o, evalMirFnSt abi mirMod fnName args ast f2 = .done o →
        ∃ f1, evalAirFn optMod fnName args ast f1 = .done o) ∧
      (∀ (fL : AirFn) (fM : MirFn) (cs : Stage2CutSpec) (bL : AirBlk) (bM : MirBlk) (stM : MirState) (args : List Int64) (o : Obs),
        checkMirFnRefines optMod abi wit fL fM = true →
        cs ∈ (resolveFnS2Wit wit fL fM).1 →
        findBlk? fL cs.airCut = some bL → findMirBlk? fM cs.mirCut = some bM →
        evalRegList stM.regs cs.liveRegs = some args →
        evalMirInsts abi mirMod fM bM.insts bM.term { stM with flags := none } f2 = .done o →
        ∀ e0L eL, envBindList e0L bL.params args = some eL →
        ∃ f1, evalAirInsts optMod fL bL.insts bL.term eL stM.ast f1 = .done o) := by
    intro f2
    refine Nat.strongRecOn f2 ?_
    intro f2 ih
    have hRunBlkB : ∀ (fL : AirFn) (fM : MirFn) (bL : AirBlk) (bM : MirBlk) (psL : List VarId) (rm0 : NatMap SymExpr)
        (slotEnv : Nat → Option Int64) (e0L eL : AirEnv) (stM : MirState) (o : Obs),
        checkMirFnRefines optMod abi wit fL fM = true →
        SymAgrees slotEnv (fun _ => none) (initSymMap psL) eL →
        RegAgrees slotEnv (fun _ => none) rm0 stM.regs →
        MapFresh 0 rm0 →
        (let (cuts, dep) := resolveFnS2Wit wit fL fM
         match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap psL) [] 0 bL.insts bL.term,
               symExecMirTree abi fM cuts dep rm0 .empty none [] 0 bM.insts bM.term with
         | some tL, some tM => tL = renameSymTreeCuts (cuts.map (fun c => (c.mirCut, c.airCut))) tM | _, _ => False) →
        evalMirInsts abi mirMod fM bM.insts bM.term { stM with flags := none } f2 = .done o →
        ∃ f1, evalAirInsts optMod fL bL.insts bL.term eL stM.ast f1 = .done o := by
      intro fL fM bL bM psL rm0 slotEnv e0L eL stM o hfn heagL hragM hrfrM hEqT h2
      have hfn0 := hfn; simp only [checkMirFnRefines_eq, Bool.and_eq_true] at hfn
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hbij⟩, _⟩, hblks⟩ := hfn
      generalize hrw : resolveFnS2Wit wit fL fM = rw at hbij hblks hEqT; rcases rw with ⟨cuts, dep⟩
      cases hfLb : fL.blks <;> cases hfMb : fM.blks <;> simp only [hfLb, hfMb] at hblks
      all_goals try contradiction
      cases hsh0 : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 _ _ with
      | none => rw [hsh0] at hblks; cases hblks | some _ =>
          cases hsm0 : symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 _ _ with
          | none => rw [hsh0, hsm0] at hblks; cases hblks | some _ =>
              rw [hsh0, hsm0] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks; dsimp only at hEqT
              cases htL : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap psL) [] 0 bL.insts bL.term with
              | none => rw [htL] at hEqT; exact False.elim hEqT | some tL =>
                  cases htM : symExecMirTree abi fM cuts dep rm0 .empty none [] 0 bM.insts bM.term with
                  | none => rw [htL, htM] at hEqT; exact False.elim hEqT | some tM =>
                      rw [htL, htM] at hEqT; dsimp only at hEqT; let revMap := cuts.map (fun c => (c.mirCut, c.airCut))
                      let onCutL := airCutOracleS2 optMod fL
                      let onCutM : BlockId → List Int64 → AirState → Nat → EvalRes := fun mid as st' f' =>
                        match revMap.find? (fun p => p.1 == mid) with
                        | some (_, a') => airCutOracleS2 optMod fL a' as st' f'
                        | none => airCutOracleS2 optMod fL mid as st' f'
                      have honLMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutL c as st' fa = .done o' → onCutL c as st' fb = .done o' := by intro c as st' o' fa fb _ h; exact h
                      have honMMono : ∀ c as st' o' fa fb, fa ≤ fb → onCutM c as st' fa = .done o' → onCutM c as st' fb = .done o' := by intro c as st' o' fa fb _ h; exact h
                      obtain ⟨hFM, _⟩ := symExecMirTree_sound abi mirMod dep fM cuts rm0 .empty none [] 0
                        bM.insts bM.term tM slotEnv (fun _ => none) { stM with flags := none }
                        hragM (fun _ _ hf => by cases hf) trivial
                        hrfrM (fun _ _ hf => by cases hf) trivial (fun _ hm => by cases hm) (fun _ hm => by cases hm)
                        htM (evalAirFn optMod) onCutM (evalAirFn_mono optMod) honMMono
                      have hCutBwd : ∀ (cs : Stage2CutSpec) (b : MirBlk) (as : List Int64) (st' : MirState) (o' : Obs) (f' : Nat), findMirCut? cuts cs.mirCut = some cs → findMirBlk? fM cs.mirCut = some b →
                          evalRegList st'.regs cs.liveRegs = some as → f' < f2 →
                          evalMirInsts abi mirMod fM b.insts b.term { st' with flags := none } f' = .done o' →
                          ∃ f1, onCutM cs.mirCut as st'.ast f1 = .done o' := by
                        intro cs b as st' o' f' hfc hfb hrg hlt hev
                        have hcsm := List.mem_of_find?_eq_some hfc
                        have hfindR := s2CutsBijective_find_mir hbij hcsm
                        have hcp := hblks.2 cs hcsm; simp only [checkMirCutPair, hfb] at hcp
                        cases hfbL : findBlk? fL cs.airCut with | none => simp [hfbL] at hcp | some bL' =>
                            simp only [hfbL, Bool.and_eq_true, beq_iff_eq] at hcp
                            have hlenL : bL'.params.length = as.length := by
                              rw [hcp.1.1.1]
                              have hgo : ∀ ps vs, evalRegList st'.regs ps = some vs → ps.length = vs.length := by
                                intro ps; induction ps with | nil => intro vs hv; simp [evalRegList] at hv; subst hv; rfl | cons p pr ihp =>
                                  intro vs hv; simp only [evalRegList] at hv
                                  cases hp : st'.regs p <;> cases hpr : evalRegList st'.regs pr <;> simp [hp, hpr] at hv
                                  subst hv; exact congrArg Nat.succ (ihp _ hpr)
                              exact hgo cs.liveRegs as hrg
                            cases hbe0 : envBindList emptyEnv bL'.params as with
                            | none => have his := envBindList_isSome_iff emptyEnv bL'.params as; rw [hbe0, hlenL] at his; simp at his
                            | some eL0 =>
                                have hall : ∀ b0 e1 e2, findBlk? fL cs.airCut = some b0 → envBindList e1 b0.params as = some e2 →
                                    ∃ f1, evalAirInsts optMod fL b0.insts b0.term e2 st'.ast f1 = .done o' := by
                                  intro b0 e1 e2 hfb0 hbe0'; rw [hfbL] at hfb0; cases hfb0
                                  exact (ih f' hlt).2 fL fM cs bL' b st' as o' hfn0 (by rw [hrw]; exact hcsm) hfbL hfb hrg hev e1 e2 hbe0'
                                refine ⟨0, ?_⟩
                                simp only [onCutM, revMap] at hfindR ⊢; rw [hfindR]; dsimp only; unfold airCutOracleS2
                                split
                                · rename_i hex; congr 1
                                  obtain ⟨fa, hfa'⟩ := Classical.choose_spec hex bL' emptyEnv eL0 hfbL hbe0
                                  obtain ⟨fb, hfb'⟩ := hall bL' emptyEnv eL0 hfbL hbe0
                                  exact evalAirInsts_det_s2 optMod fL bL'.insts bL'.term eL0 st'.ast _ o' fa fb hfa' hfb'
                                · rename_i hnex; exact absurd ⟨o', hall⟩ hnex
                      obtain ⟨ft, hft⟩ := hFM o f2 (fun nm as st' o' f' hlt => (ih f' hlt).1 nm as st' o') hCutBwd h2
                      have hCutRen : ∀ cid as st' f',
                          onCutL (match revMap.find? (fun p => p.1 == cid) with | some (_, c') => c' | none => cid) as st' f' =
                          onCutM cid as st' f' := fun cid as st' f' => by simp only [onCutM, onCutL]; cases revMap.find? (fun p => p.1 == cid) <;> rfl
                      rw [← evalSymTree_rename_s2 (evalAirFn optMod) onCutL onCutM revMap hCutRen tM, ← hEqT] at hft
                      obtain ⟨hSndL, _⟩ := symExecAirTree_sound optMod dep fL (cuts.map (·.airCut)) []
                        (initSymMap psL) [] 0 bL.insts bL.term tL slotEnv (fun _ => none) eL stM.ast
                        heagL (initSymMap_fresh psL)
                        (fun _ hm => by cases hm) (fun _ hm => by cases hm) htL
                      obtain ⟨_, hBL⟩ := hSndL (evalAirFn optMod) onCutL (evalAirFn_mono optMod) honLMono
                      exact hBL o ft (fun nm as st' o' f' _ h => ⟨f', h⟩)
                        (fun c b as e1 e1' st' o' f' _ hfb hbe _ hc => by
                          simp only [onCutL] at hc; unfold airCutOracleS2 at hc; split at hc
                          · rename_i hex; simp only [EvalRes.done.injEq] at hc; subst hc
                            exact Classical.choose_spec hex b e1 e1' hfb hbe
                          · cases hc) hft
    refine ⟨?_, ?_⟩
    . intro fnName args ast o h2; simp only [evalMirFnSt] at h2; cases hfM : findMirFn? mirMod fnName with
      | none =>
          simp only [hfM] at h2; cases hfL : findFn? optMod fnName with
          | none => exact (.intro 0 (by simp only [evalAirFn, hfL]; exact h2)) | some fL =>
              obtain ⟨fM, hfM', _⟩ := (checkModMir_find_pair optMod abi wit optMod.funcs mirMod.funcs fnName hMod).1 fL hfL
              change findMirFn? mirMod fnName = some fM at hfM'; rw [hfM] at hfM'; cases hfM'
      | some fM =>
          obtain ⟨fL, hfL0, hfn⟩ := (checkModMir_find_pair optMod abi wit optMod.funcs mirMod.funcs fnName hMod).2 fM hfM
          have hfL : findFn? optMod fnName = some fL := hfL0
          have hfn0 := hfn; simp only [checkMirFnRefines_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfn
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hplen⟩, hplt⟩, hdistL⟩, hdistM⟩, _⟩, _⟩, hblks⟩ := hfn
          cases hfLb : fL.blks with | nil => simp [hfLb] at hblks | cons bL0 _ =>
          cases hfMb : fM.blks with | nil => simp [hfLb, hfMb] at hblks | cons bM0 _ =>
            simp only [hfM, hfMb] at h2
            cases hbindM : regBindList emptyRegs fM.paramRegs args with
            | none =>
                simp only [hbindM] at h2
                have hne : fL.params.length ≠ args.length := by
                  rw [hplen]; have his := regBindList_isSome_iff emptyRegs fM.paramRegs args; rw [hbindM] at his; simp at his; exact his
                have hbindL : envBindList emptyEnv fL.params args = none := by
                  cases hb : envBindList emptyEnv fL.params args with
                  | none => rfl | some _ => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hb] at his; exact absurd (beq_iff_eq.mp his.symm) hne
                exact ⟨0, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact h2⟩
            | some regs0 =>
                simp only [hbindM] at h2; have hlen : fL.params.length = args.length := by
                  rw [hplen]; have his := regBindList_isSome_iff emptyRegs fM.paramRegs args; rw [hbindM] at his; exact beq_iff_eq.mp his.symm
                cases hbindL : envBindList emptyEnv fL.params args with
                | none => have his := envBindList_isSome_iff emptyEnv fL.params args; rw [hbindL, hlen] at his; simp at his
                | some eL0 =>
                    have hEqT : (let (cuts, dep) := resolveFnS2Wit wit fL fM
                        match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term,
                              symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 bM0.insts bM0.term with
                        | some tL, some tM => tL = renameSymTreeCuts (cuts.map (fun c => (c.mirCut, c.airCut))) tM | _, _ => False) := by
                      simp only [hfLb, hfMb] at hblks; generalize resolveFnS2Wit wit fL fM = rw at hblks ⊢; rcases rw with ⟨cuts, dep⟩; dsimp only at hblks ⊢
                      cases ht1 : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 bL0.insts bL0.term with
                      | none => rw [ht1] at hblks; cases hblks
                      | some t1 => cases ht2 : symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 bM0.insts bM0.term with
                        | none => rw [ht1, ht2] at hblks; cases hblks
                        | some t2 => rw [ht1, ht2] at hblks; simp only [Bool.and_eq_true] at hblks; exact symTreeEq_eq _ _ hblks.1
                    let stM0 : MirState := { regs := seedCalleeRegs fM.savedCalleeRegs fM.paramRegs regs0, slots := emptySlots, flags := none, ast := ast }
                    have hrag0 := initMirEntrySymMap_agrees fM.savedCalleeRegs fM.paramRegs args regs0 (fun _ => 0)
                      (regAgrees_of_evalRegList fM.paramRegs args regs0 hdistM (evalRegList_of_regBind fM.paramRegs args emptyRegs regs0 hdistM hbindM))
                      (initSymMap_dom fM.paramRegs) (by rw [← hplen]; exact hplt)
                    obtain ⟨f1, hf1⟩ := hRunBlkB fL fM bL0 bM0 fL.params (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs)
                      (mirSlotEnv args (fun _ => 0)) emptyEnv eL0 stM0 o hfn0
                      (initSymMap_agrees_mirSlotEnv emptyEnv fL.params args eL0 (fun _ => 0) hdistL hbindL hplt)
                      hrag0 (initMirEntrySymMap_fresh fM.savedCalleeRegs fM.paramRegs) hEqT h2
                    exact ⟨f1, by simp only [evalAirFn, hfL, hfLb, hbindL]; exact hf1⟩
    · intro fL fM cs bL bM stM args o hfn hmem hbL hbM hregM h2 e0L eL hbindL
      have hfn0 := hfn; simp only [checkMirFnRefines_eq, Bool.and_eq_true] at hfn; obtain ⟨_, hblks⟩ := hfn
      have hcp : varsDistinct bL.params = true ∧ varsDistinct cs.liveRegs = true ∧
          (let (cuts, dep) := resolveFnS2Wit wit fL fM
           match symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term,
                 symExecMirTree abi fM cuts dep (initSymMap cs.liveRegs) .empty none [] 0 bM.insts bM.term with
           | some tL, some tM => tL = renameSymTreeCuts (cuts.map (fun c => (c.mirCut, c.airCut))) tM | _, _ => False) := by
        generalize resolveFnS2Wit wit fL fM = rw at hmem hblks ⊢; rcases rw with ⟨cuts, dep⟩
        cases hfLb : fL.blks <;> cases hfMb : fM.blks <;> simp only [hfLb, hfMb] at hblks
        all_goals try contradiction
        cases ht1 : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap fL.params) [] 0 _ _ with
        | none => rw [ht1] at hblks; cases hblks
        | some _ => cases ht2 : symExecMirTree abi fM cuts dep (initMirEntrySymMap fM.savedCalleeRegs fM.paramRegs) .empty none [] 0 _ _ with
          | none => rw [ht1, ht2] at hblks; cases hblks | some _ =>
              rw [ht1, ht2] at hblks; simp only [Bool.and_eq_true, List.all_eq_true] at hblks
              have hc := hblks.2 cs hmem; simp only [checkMirCutPair, hbL, hbM, Bool.and_eq_true] at hc
              refine ⟨hc.1.1.2, hc.1.2, ?_⟩; dsimp only
              cases h1' : symExecAirTree optMod fL (cuts.map (·.airCut)) [] dep (initSymMap bL.params) [] 0 bL.insts bL.term with
              | none => rw [h1'] at hc; cases hc.2
              | some t1 => cases h2' : symExecMirTree abi fM cuts dep (initSymMap cs.liveRegs) .empty none [] 0 bM.insts bM.term with
                | none => rw [h1', h2'] at hc; cases hc.2 | some t2 => rw [h1', h2'] at hc; exact symTreeEq_eq _ _ hc.2
      exact hRunBlkB fL fM bL bM bL.params (initSymMap cs.liveRegs) (fun i => args[i]?) e0L eL stM o hfn0
        (initSymMap_agrees_any e0L bL.params args eL hcp.1 hbindL)
        (regAgrees_of_evalRegList cs.liveRegs args stM.regs hcp.2.1 hregM) (initSymMap_fresh cs.liveRegs) hcp.2.2 h2
  intro fnName args ast o
  exact ⟨fun ⟨f1, h1⟩ => (hFwdAll f1).1 fnName args ast o h1,
         fun ⟨f2, h2⟩ => (hBwdAll f2).1 fnName args ast o h2⟩

/-- Stage 2 Refinement Soundness Theorem (`checkStage2Mod = true -> RefinesL2Mir`, universal over `ast`, 0 sorry!). -/
theorem checkStage2Mod_sound (optMod : AirMod) (mirMod : MirMod) (abi : TargetAbi) (wit : Stage2Witness)
    (hchk : checkStage2Mod optMod mirMod abi wit = true) :
    RefinesL2Mir optMod mirMod abi := by
  intro ast fnName args tgtObs _ hNotUb hTgt
  have heq := checkStage2Mod_eval_eq optMod mirMod abi wit hchk fnName args ast
  refine ⟨tgtObs, ?_, ?_⟩
  · cases tgtObs with
    | fin o => exact (heq o).mpr hTgt | diverge =>
        intro f1; cases hr : evalAirFn optMod fnName args ast f1 with | timeout => rfl | done o =>
            cases ((heq o).mp (.intro f1 hr)); rename_i f2 hf2; have h2 := hTgt f2; rw [hf2] at h2; contradiction
  · cases tgtObs with
    | diverge => trivial | fin o =>
        cases o with
        | ub => exact absurd ((heq .ub).mpr hTgt) hNotUb | ret _ _ => exact (.intro rfl rfl)
        | trap _ _ => exact ⟨rfl, rfl⟩

/-! ### Self-Contained Stage 2 ABI & Parallel-Copy Negative Sanity Theorems -/

theorem checkNativeTcWrite_rejects_65480 : checkNativeTcWrite 65536 65480 8 = false := rfl
theorem checkNativeTcWrite_rejects_header : checkNativeTcWrite 65536 128 8 = false := rfl
theorem checkParCopy_kills_swap_clobber : checkParCopy [(0, 1), (1, 0)] = false := rfl
theorem checkParCopy_kills_live_clobber : checkParCopy [(3, 0)] [3] = false := rfl
theorem checkMirCalleeSave_rejects_unrestored :
    checkMirCalleeSaveRestore x64Abi
      { name := "f", paramRegs := [7], frameBytes := 0, savedCalleeRegs := [3],
        blks := [{ blkId := 0, paramRegs := [], insts := [.spill 0 3, .movImm 3 99, .movReg 0 7], term := .ret 0 }] } = false := rfl
theorem checkMirCalleeSave_rejects_swapped_restore :
    checkMirCalleeSaveRestore x64Abi
      { name := "f", paramRegs := [7], frameBytes := 8, savedCalleeRegs := [3, 14],
        blks := [{ blkId := 0, paramRegs := [],
                   insts := [.spill 0 3, .spill 1 14, .reload 3 1, .reload 14 0, .movReg 0 7], term := .ret 0 }] } = false := rfl
theorem op163_clobbers_flags_rejected :
    (symExecMirTree x64Abi
      { name := "f", paramRegs := [7], frameBytes := 8, savedCalleeRegs := [],
        blks := [{ blkId := 0, paramRegs := [], insts := [.testImm 7 7, .movImm 11 0 true], term := .jcc .ne 1 2 },
                 { blkId := 1, paramRegs := [], insts := [], term := .trap .tagFail },
                 { blkId := 2, paramRegs := [], insts := [.movReg 0 7], term := .ret 0 }] }
      [] 16 (initSymMap [7]) .empty none [] 0 [.testImm 7 7, .movImm 11 0 true] (.jcc .ne 1 2)).isNone = true := rfl

#print axioms buildMirBlkMap_find?
#print axioms buildMirCutMap_find?
#print axioms evalMir_mono_aux
#print axioms symExecMirTree_sound
#print axioms checkStage2Mod_eval_eq
#print axioms checkStage2Mod_sound
#print axioms checkNativeTcWrite_rejects_65480
#print axioms checkNativeTcWrite_rejects_header
#print axioms checkParCopy_kills_swap_clobber
#print axioms checkParCopy_kills_live_clobber
#print axioms checkMirCalleeSave_rejects_unrestored
#print axioms checkMirCalleeSave_rejects_swapped_restore
#print axioms op163_clobbers_flags_rejected

end AlienTV
