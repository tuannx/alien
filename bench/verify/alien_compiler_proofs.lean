-- Alien Compiler Pass Translation Validation -- Kernel-Checked Lean 4.36.0 Formal Proofs
-- Self-contained using Lean 4 Init only: zero Mathlib, zero custom axioms, zero sorry / sorryAx.
--
-- Formalizes and proves four foundational compiler-pass translation-validation pillars
-- matching Alien's exact x86-64 backend conventions:
--   1. x86-64 Assembler Encoding Bounds (`src/xa_ir_asm.aln`):
--      signed i32 round-trip, rel32 branch target exactness, SIB `idx ≠ rsp` guard,
--      and `mov r32, 0` RFLAGS preservation vs `xor r32, r32` RFLAGS clobbering.
--   2. GC-Root Safepoint Soundness Across `rt_alloc` (`src/xa_be_x64.aln`):
--      Cheney semi-space relocation commutation (single-step & multi-step execution)
--      plus unspilled live-register dangling-pointer counterexample.
--   3. TCO Stack-Frame Preservation & Entry Type-Guard Invariance (`src/xa_comp_mod.aln`):
--      constant stack depth across arbitrary `n`-step `tailCall`/`selfTCO` chains
--      and inductive preservation of `ParamTypesOK` across `bodylbl` self-TCO jumps.
--   4. Certified Executable IR Validator:
--      constructive `verifyIRFn`, soundness theorem `verifyIRFn_sound`, GC-commutation
--      corollary, and `decide`-certified Alien kernels (`consAllocKernel`, `tcoSumLoopKernel`).

namespace AlienCompilerProofs

/-! ============================================================================
    Shared Register Model (matching `xa-reg-name` in `src/xa_ir_asm.aln`)
    ============================================================================ -/

/-- x86-64 general-purpose registers matching Alien's `xa-reg-name` numbering `0..15`. -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

@[simp] def Reg.code : Reg → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- High REX register bit (`xa-reg-hi`). -/
@[simp] def Reg.hi (r : Reg) : Nat := if r.code ≥ 8 then 1 else 0

/-- Low 3-bit ModRM/SIB register encoding (`xa-reg-lo`). -/
@[simp] def Reg.lo (r : Reg) : Nat := r.code % 8

/-- Inverse lookup from 4-bit x86-64 register code `0..15`. -/
@[simp] def Reg.ofCode : Nat → Option Reg
  | 0  => some .rax | 1  => some .rcx | 2  => some .rdx | 3  => some .rbx
  | 4  => some .rsp | 5  => some .rbp | 6  => some .rsi | 7  => some .rdi
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

/-- System V AMD64 / Alien callee-saved GPRs (`rbx, r14, r15` saved in `xa-rt-pro-with`,
    plus frame/heap-cursor regs `rbp, r12, r13`). -/
@[simp] def Reg.isCalleeSaved : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- System V AMD64 / Alien caller-saved scratch & argument GPRs. -/
@[simp] def Reg.isCallerSaved : Reg → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

/-- Complete enumeration of all 16 GPRs. -/
def allRegs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem mem_allRegs (r : Reg) : r ∈ allRegs := by
  cases r <;> decide


/-! ============================================================================
    Part 1: x86-64 Assembler Encoding Bounds (`src/xa_ir_asm.aln`)
    ============================================================================ -/

abbrev I32_MIN  : Int := -2147483648
abbrev I32_MAX  : Int :=  2147483647
abbrev U32_HALF : Int :=  2147483648  -- 2^31
abbrev U32_MOD  : Int :=  4294967296  -- 2^32
abbrev U32_MAX  : Int :=  4294967295  -- 2^32 - 1

/-- Signed 32-bit range predicate matching `xa-i32-fits` / `xa-chk-i32`. -/
@[simp] def fitsI32 (v : Int) : Prop := -2147483648 ≤ v ∧ v ≤ 2147483647

/-- Executable boolean counterpart of `fitsI32`. -/
@[simp] def fitsI32B (v : Int) : Bool :=
  decide (-2147483648 ≤ v) && decide (v ≤ 2147483647)

/-- Unsigned 32-bit range predicate matching `xa-u32-fits` (`0 ≤ v ≤ 2^32 - 1`). -/
@[simp] def fitsU32 (v : Int) : Prop := 0 ≤ v ∧ v ≤ 4294967295

/-- Executable boolean counterpart of `fitsU32`. -/
@[simp] def fitsU32B (v : Int) : Bool :=
  decide (0 ≤ v) && decide (v ≤ 4294967295)

theorem fitsI32B_iff (v : Int) : fitsI32B v = true ↔ fitsI32 v := by
  simp [fitsI32B, fitsI32]

/-- Two's-complement 32-bit unsigned image `v mod 2^32` as `Nat`. -/
@[simp] def toU32Nat (v : Int) : Nat := (Int.emod v U32_MOD).toNat

/-- Little-endian 4-byte two's-complement encoder matching `xa-pk-u32`. -/
def encodeI32 (v : Int) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let u := toU32Nat v
  ( UInt8.ofNat (u % 256)
  , UInt8.ofNat ((u / 256) % 256)
  , UInt8.ofNat ((u / 65536) % 256)
  , UInt8.ofNat ((u / 16777216) % 256) )

/-- Little-endian 4-byte signed two's-complement decoder. -/
def decodeI32 (bs : UInt8 × UInt8 × UInt8 × UInt8) : Int :=
  let (b0, b1, b2, b3) := bs
  let u : Nat :=
    b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat
  if (u : Int) ≥ U32_HALF then (u : Int) - U32_MOD else (u : Int)

private theorem uint8_toNat_ofNat_lt {n : Nat} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  change (BitVec.ofNat 8 n).toNat = n; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

private theorem le4_reconstruct {u : Nat} (hu : u < 4294967296) :
    (u % 256) + 256 * ((u / 256) % 256) +
    65536 * ((u / 65536) % 256) + 16777216 * ((u / 16777216) % 256) = u := by omega

/-- Every 4-byte sequence decodes into the signed 32-bit range `[-2^31, 2^31 - 1]`. -/
theorem decodeI32_fitsI32 (bs : UInt8 × UInt8 × UInt8 × UInt8) :
    fitsI32 (decodeI32 bs) := by
  rcases bs with ⟨b0, b1, b2, b3⟩
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt; unfold decodeI32 fitsI32
  dsimp only [U32_HALF, U32_MOD]
  split <;> omega

/-- Exact round-trip soundness of `xa-chk-i32` + little-endian 4-byte encoding. -/
theorem decodeI32_encodeI32 (v : Int) (hv : fitsI32 v) :
    decodeI32 (encodeI32 v) = v := by
  unfold encodeI32 decodeI32; dsimp only [U32_HALF, U32_MOD]
  have hmod_lo : 0 <= Int.emod v 4294967296 := Int.emod_nonneg v (by decide)
  have hmod_hi : Int.emod v 4294967296 < 4294967296 := Int.emod_lt_of_pos v (by decide)
  have hu_lt : toU32Nat v < 4294967296 := by dsimp only [toU32Nat, U32_MOD]; omega
  rw [uint8_toNat_ofNat_lt (Nat.mod_lt _ (by decide)), uint8_toNat_ofNat_lt (Nat.mod_lt _ (by decide)),
      uint8_toNat_ofNat_lt (Nat.mod_lt _ (by decide)), uint8_toNat_ofNat_lt (Nat.mod_lt _ (by decide)),
      le4_reconstruct hu_lt]
  have hu_eq : ((toU32Nat v : Nat) : Int) = Int.emod v 4294967296 := by dsimp only [toU32Nat, U32_MOD]; omega
  rw [hu_eq]
  rcases hv with ⟨hlo, hhi⟩
  by_cases hneg : 0 <= v
  . have he : Int.emod v 4294967296 = v := Int.emod_eq_of_lt hneg (by omega); rw [he]; split <;> omega
  · have hpos : 0 ≤ v + 4294967296 := by omega
    have hlt  : v + 4294967296 < 4294967296 := by omega
    have he   : Int.emod v 4294967296 = v + 4294967296 := by
      calc Int.emod v 4294967296
          = Int.emod (v + 4294967296) 4294967296 := (Int.add_emod_right v 4294967296).symm
        _ = v + 4294967296 := Int.emod_eq_of_lt hpos hlt
    rw [he]; split <;> omega

/-- Exact RIP-relative `rel32` branch/call/data displacement target resolution
    matching `xa-enc-rel5-raw`, `xa-enc-jcc-raw`, and `xa-enc-ripop-raw`. -/
theorem rel32_branch_target_exact (target nextPC : Int)
    (h : fitsI32 (target - nextPC)) :
    nextPC + decodeI32 (encodeI32 (target - nextPC)) = target := by rw [decodeI32_encodeI32 (target - nextPC) h]; omega

/-- Alien's SIB index guard (`src/xa_ir_asm.aln:1580,1593`): `idx ≠ rsp` (reg 4). -/
@[simp] def validSIBIdx (idx : Reg) : Bool := decide (idx ≠ .rsp)

/-- Raw x86-64 SIB byte `(scale << 6) | (idx.lo << 3) | base.lo`. -/
def rawSIBByte (scale : Fin 4) (idx base : Reg) : UInt8 :=
  UInt8.ofNat (scale.val * 64 + idx.lo * 8 + base.lo)

/-- Guarded x86-64 `(REX.X, SIB)` encoder matching `xa-enc-idxop-raw`. -/
def encodeSIB (scale : Fin 4) (idx base : Reg) : Option (UInt8 × UInt8) :=
  if validSIBIdx idx then
    some (UInt8.ofNat idx.hi, rawSIBByte scale idx base)
  else
    none

/-- x86-64 ISA "no index register" SIB encoding: `REX.X = 0` and `SIB.index = 4`. -/
@[simp] def isNoIndexSIB (rexX sib : UInt8) : Prop :=
  rexX = 0 ∧ (sib.toNat / 8) % 8 = 4

/-- x86-64 ISA SIB index field decoder combining `REX.X` with `SIB[5:3]`. -/
def decodeSIBIdx (rexX sib : UInt8) : Option Reg :=
  let il := (sib.toNat / 8) % 8
  if rexX = 0 ∧ il = 4 then none
  else Reg.ofCode (rexX.toNat * 8 + il)

private theorem rawSIBByte_idx_field (scale : Fin 4) (idx base : Reg) :
    ((rawSIBByte scale idx base).toNat / 8) % 8 = idx.lo := by
  unfold rawSIBByte; have hs : scale.val < 4 := scale.isLt; have hi : idx.lo < 8 := Nat.mod_lt _ (by decide)
  have hb : base.lo < 8 := Nat.mod_lt _ (by decide); have hlt : scale.val * 64 + idx.lo * 8 + base.lo < 256 := by omega
  rw [uint8_toNat_ofNat_lt hlt]; omega

/-- Alien's `idx ≠ rsp` guard ensures `encodeSIB` NEVER emits the x86-64 "no index"
    `(REX.X = 0, SIB.index = 4)` misencoding, and that the emitted `(REX.X, SIB)`
    always decodes back to the exact index register `idx`. -/
theorem sib_guard_forbids_rsp (scale : Fin 4) (idx base : Reg) (rexX sib : UInt8)
    (h : encodeSIB scale idx base = some (rexX, sib)) :
    idx ≠ .rsp ∧ ¬ isNoIndexSIB rexX sib ∧ decodeSIBIdx rexX sib = some idx := by
  unfold encodeSIB at h; by_cases hrsp : idx = .rsp; . subst hrsp; simp at h
  · have hv : validSIBIdx idx = true := by simp [hrsp]
    rw [hv] at h; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hfld := rawSIBByte_idx_field scale idx base; refine .intro hrsp (.intro ?_ ?_)
    · intro hno
      rcases hno with ⟨hx0, hil4⟩
      rw [hfld] at hil4; cases idx <;> simp at hrsp hx0 hil4
    . unfold decodeSIBIdx; dsimp only; rw [hfld]; cases idx <;> simp_all

/-- Explicit rejection of `rsp` as a SIB index register. -/
theorem encodeSIB_rsp_none (scale : Fin 4) (base : Reg) :
    encodeSIB scale .rsp base = none := by rfl

/-- `r12` (`code = 12`, `REX.X = 1`, `SIB.index = 4`) IS a valid x86-64 SIB index
    and is accepted by Alien's guard (matching ISA semantics). -/
theorem encodeSIB_r12_valid (scale : Fin 4) (base : Reg) :
    ∃ rexX sib, encodeSIB scale .r12 base = some (rexX, sib) ∧
      ¬ isNoIndexSIB rexX sib ∧ decodeSIBIdx rexX sib = some .r12 := by
  refine .intro (UInt8.ofNat 1) (.intro (rawSIBByte scale .r12 base) (.intro rfl ?_))
  have h := sib_guard_forbids_rsp scale .r12 base (UInt8.ofNat 1) (rawSIBByte scale .r12 base) rfl
  exact .intro h.2.1 h.2.2

/-- Architectural x86-64 arithmetic status flags (`RFLAGS`). -/
structure RFlags where
  zf : Bool  -- Zero Flag
  sf : Bool  -- Sign Flag
  cf : Bool  -- Carry Flag
  of : Bool  -- Overflow Flag
  pf : Bool  -- Parity Flag
  deriving DecidableEq, Repr

/-- Minimal x86-64 CPU register + flags state for immediate-zero encoding validation. -/
structure CPUState where
  regs   : Reg → UInt64
  rflags : RFlags

def parityEvenLow8 (v : UInt64) : Bool :=
  let b := v.toNat % 256
  let pop :=
    (b % 2) + ((b / 2) % 2) + ((b / 4) % 2) + ((b / 8) % 2) +
    ((b / 16) % 2) + ((b / 32) % 2) + ((b / 64) % 2) + ((b / 128) % 2)
  pop % 2 == 0

/-- Semantics of `mov r32, imm32` (`B8+rd id`, selected by `xa-enc-movri-raw` via `xa-u32-fits`):
    zero-extends `imm` to 64 bits and leaves `RFLAGS` strictly unchanged. -/
def execMovImm32 (dst : Reg) (imm : UInt32) (st : CPUState) : CPUState :=
  { regs   := fun r => if r = dst then imm.toUInt64 else st.regs r
  , rflags := st.rflags }

/-- Semantics of `xor r32, r32` (`31 /r`, the clobbering zero-idiom):
    writes 32-bit XOR (zero-extended) to `dst` and overwrites `ZF, SF, CF, OF, PF`. -/
def execXorRR32 (dst src : Reg) (st : CPUState) : CPUState :=
  let a : UInt32 := (st.regs dst).toUInt32
  let b : UInt32 := (st.regs src).toUInt32
  let res : UInt32 := a ^^^ b
  let res64 : UInt64 := res.toUInt64
  { regs   := fun r => if r = dst then res64 else st.regs r
  , rflags := { zf := res == 0
              , sf := (res.toNat / 2147483648) % 2 == 1
              , cf := false
              , of := false
              , pf := parityEvenLow8 res64 } }

/-- Encoding choice of `xa-enc-movri-raw` (`src/xa_ir_asm.aln:1466-1475`). -/
inductive MovRIEncoding where
  | movImm32 (imm : UInt32)
  | movImmI32SignExt (imm : Int)
  | movImm64 (imm : Int)
  deriving DecidableEq, Repr

def encodeMovRI (imm : Int) : MovRIEncoding :=
  if fitsU32B imm then .movImm32 (UInt32.ofNat imm.toNat)
  else if fitsI32B imm then .movImmI32SignExt imm
  else .movImm64 imm

/-- Because `xa-u32-fits` accepts `0`, `xa-enc-movri-raw` encodes `mov-ri dst 0`
    as `mov r32, 0` (never `xor r32, r32`), preserving `RFLAGS` before `cmovcc`/`jcc`. -/
theorem encodeMovRI_zero_uses_movImm32 : encodeMovRI 0 = .movImm32 0 := by decide

/-- `mov r32, 0` zeroes `dst` while strictly preserving every bit of `RFLAGS`. -/
theorem mov_zero_preserves_rflags (dst : Reg) (st : CPUState) :
    (execMovImm32 dst 0 st).rflags = st.rflags ∧
    (execMovImm32 dst 0 st).regs dst = 0 := by simp [execMovImm32]

/-- Counterexample: `xor r32, r32` clobbers `RFLAGS` (e.g. forcing `ZF = true, CF = false`),
    breaking flag-dependent sequences such as `cmp` -> `mov-ri r, 0` -> `cmovcc`/`jcc`. -/
theorem xor_zero_clobbers_rflags (dst : Reg) :
    ∃ st : CPUState, (execXorRR32 dst dst st).rflags ≠ st.rflags := by
  refine ⟨{ regs := fun _ => 0
          , rflags := { zf := false, sf := false, cf := true, of := false, pf := false } }, ?_⟩
  intro h
  have hzf : (execXorRR32 dst dst
    { regs := fun _ => 0
    , rflags := { zf := false, sf := false, cf := true, of := false, pf := false } }).rflags.zf
    = false := congrArg RFlags.zf h
  simp [execXorRR32] at hzf


/-! ============================================================================
    Part 2: GC-Root Safepoint Soundness Across `rt_alloc` (`src/xa_be_x64.aln`)
    ============================================================================ -/

abbrev Addr := Nat

/-- Low-tagged Alien machine word: 61-bit fixnum, `nil` (`7`), or heap pointer. -/
inductive Word where
  | fix (n : Int)
  | nil
  | ptr (a : Addr)
  deriving DecidableEq, Repr

/-- Relocate a machine word under a heap address map `σ : Addr → Addr`. -/
def Word.reloc (σ : Addr → Addr) : Word → Word
  | .fix n => .fix n
  | .nil   => .nil
  | .ptr a => .ptr (σ a)

@[simp] theorem Word.reloc_fix (σ : Addr → Addr) (n : Int) : (Word.fix n).reloc σ = .fix n := rfl
@[simp] theorem Word.reloc_nil (σ : Addr → Addr) : Word.nil.reloc σ = .nil := rfl
@[simp] theorem Word.reloc_ptr (σ : Addr → Addr) (a : Addr) : (Word.ptr a).reloc σ = .ptr (σ a) := rfl

/-- True iff `w` is an immediate (`fix` or `nil`) requiring no GC pointer relocation. -/
@[simp] def Word.isNonPtr : Word → Bool
  | .fix _ => true
  | .nil   => true
  | .ptr _ => false

@[simp] theorem Word.reloc_id (w : Word) : w.reloc id = w := by cases w <;> rfl

theorem Word.reloc_id_fun (w : Word) : w.reloc (fun a => a) = w := by cases w <;> rfl

theorem Word.reloc_comp (τ σ : Addr → Addr) (w : Word) :
    (w.reloc σ).reloc τ = w.reloc (fun a => τ (σ a)) := by
  cases w <;> rfl

theorem Word.reloc_of_isNonPtr {w : Word} (σ : Addr → Addr) (h : w.isNonPtr = true) :
    w.reloc σ = w := by
  cases w <;> simp at h |-

/-- Function injectivity (Init-only, no Mathlib). -/
def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

/-- Simple cons-cell heap `Addr → Option (Word × Word)`. -/
abbrev Heap := Addr → Option (Word × Word)

def writeHeap (H : Heap) (a : Addr) (cell : Word × Word) : Heap :=
  fun x => if x = a then some cell else H x

/-- A Cheney GC relocation bijection onto its to-space image, equipped with a partial
    inverse `inv` (so reclaimed from-space addresses map to `none` in the new heap). -/
structure GCReloc where
  fwd     : Addr → Addr
  inv     : Addr → Option Addr
  fwd_inv : ∀ a, inv (fwd a) = some a
  inv_fwd : ∀ b a, inv b = some a → fwd a = b

theorem GCReloc.fwd_injective (g : GCReloc) : Injective g.fwd := by
  intro x y h; have h1 : g.inv (g.fwd x) = g.inv (g.fwd y) := congrArg g.inv h; rw [g.fwd_inv, g.fwd_inv] at h1
  exact Option.some.inj h1

/-- Identity GC relocation (fast-path bump allocation without collection). -/
def GCReloc.id : GCReloc where
  fwd := fun a => a
  inv := fun a => some a
  fwd_inv := fun _ => rfl
  inv_fwd := fun _ _ h => (Option.some.inj h).symm

/-- Cheney semi-space copying relocation shifting all live objects up by `shift` addresses
    and reclaiming old from-space addresses `< shift`. -/
def cheneyShift (shift : Nat) : GCReloc where
  fwd := fun a => a + shift
  inv := fun b => if shift ≤ b then some (b - shift) else none
  fwd_inv := fun a => by
    have h : shift ≤ a + shift := Nat.le_add_left shift a
    simp [h]
  inv_fwd := fun b a h => by
    split at h
    · next hle =>
        have heq : b - shift = a := Option.some.inj h
        rw [← heq]
        exact Nat.sub_add_cancel hle
    · cases h

/-- Constructive Cheney heap relocation: copies every cell at `a` to `g.fwd a` with
    relocated `(car, cdr)` fields, and leaves all addresses outside `im(g.fwd)` empty. -/
def relocHeap (g : GCReloc) (H : Heap) : Heap := fun b =>
  match g.inv b with
  | none   => none
  | some a =>
      match H a with
      | none            => none
      | some (car, cdr) => some (car.reloc g.fwd, cdr.reloc g.fwd)

/-- Injective graph-preserving heap isomorphism under relocation `σ : Addr → Addr`. -/
def HeapReloc (σ : Addr → Addr) (H₁ H₂ : Heap) : Prop :=
  Injective σ ∧
  ∀ a : Addr, (H₁ a).map (fun p => (p.1.reloc σ, p.2.reloc σ)) = H₂ (σ a)

theorem relocHeap_id (H : Heap) : relocHeap GCReloc.id H = H := by
  funext b; unfold relocHeap GCReloc.id; dsimp only; cases hb : H b with
  | none => rfl
  | some p =>
      rcases p with ⟨c, d⟩
      simp [Word.reloc_id_fun]

theorem relocHeap_preserves_heapReloc (g : GCReloc) (H : Heap) :
    HeapReloc g.fwd H (relocHeap g H) := by
  refine .intro g.fwd_injective ?_; intro a; unfold relocHeap; rw [g.fwd_inv]; dsimp only; cases H a <;> rfl

theorem heapReloc_id (H : Heap) : HeapReloc id H H := by
  refine .intro (fun _ _ h => h) ?_; intro a; dsimp only [id]; cases hb : H a with
  | none => rfl
  | some p =>
      rcases p with ⟨c, d⟩
      simp

theorem heapReloc_comp {σ τ : Addr → Addr} {H₁ H₂ H₃ : Heap}
    (h1 : HeapReloc σ H₁ H₂) (h2 : HeapReloc τ H₂ H₃) :
    HeapReloc (fun a => τ (σ a)) H₁ H₃ := by
  refine ⟨fun x y hxy => h1.1 x y (h2.1 (σ x) (σ y) hxy), ?_⟩
  intro a; have ha1 := h1.2 a
  have ha2 := h2.2 (σ a)
  rw [<- ha2, <- ha1]
  cases H₁ a with
  | none => rfl
  | some p =>
      rcases p with ⟨c, d⟩
      simp [Word.reloc_comp]

/-- x86-64 IR instruction subset modeling register ops, GC-traced stack slots (`[rbp - 8*k]`),
    fixnum arithmetic, SIB indexed address calculation, `rt_alloc` cons allocation,
    relative branches, and `ret`. -/
inductive IRInstr where
  | movRR     (dst src : Reg)
  | loadImm   (dst : Reg) (imm : Int)
  | loadNil   (dst : Reg)
  | loadSlot  (dst : Reg) (slot : Nat)
  | storeSlot (slot : Nat) (src : Reg)
  | addFx     (dst src : Reg)
  | addImm    (dst : Reg) (imm : Int)
  | loadCar   (dst ptr : Reg)
  | loadCdr   (dst ptr : Reg)
  | leaSIB    (dst base idx : Reg) (scale : Fin 4) (disp : Int)
  | jmpRel    (rel : Int)
  | callAlloc
  | ret
  deriving DecidableEq, Repr

/-- Abstract x86-64 machine state with `nslots` GC-traced stack slots `[rbp - 40 - 8*k]`. -/
structure MachState (nslots : Nat) where
  regs   : Reg → Word
  slots  : Fin nslots → Word
  heap   : Heap
  halted : Bool

@[simp] def setReg (regs : Reg → Word) (dst : Reg) (w : Word) : Reg → Word :=
  fun r => if r = dst then w else regs r

@[simp] def setSlot {nslots : Nat} (slots : Fin nslots → Word) (k : Fin nslots) (w : Word) :
    Fin nslots → Word :=
  fun j => if j = k then w else slots j

/-- Register-list utilities (duplicate-free removal via `filter`). -/
def insertReg (r : Reg) (rs : List Reg) : List Reg :=
  if r ∈ rs then rs else r :: rs

def removeReg (r : Reg) (rs : List Reg) : List Reg :=
  rs.filter (fun y => decide (y ≠ r))

theorem mem_insertReg (x r : Reg) (rs : List Reg) :
    x ∈ insertReg r rs ↔ x = r ∨ x ∈ rs := by
  unfold insertReg; split
  · next h =>
      constructor; . intro hx; exact Or.inr hx
      · intro hx; rcases hx with rfl | hx <;> assumption
  · simp

theorem mem_removeReg (x r : Reg) (rs : List Reg) :
    x ∈ removeReg r rs ↔ x ∈ rs ∧ x ≠ r := by
  simp [removeReg]

/-- Backward register liveness transfer function: registers read by `instr` or live across it. -/
def liveBefore (instr : IRInstr) (liveAfter : List Reg) : List Reg :=
  match instr with
  | .movRR dst src           => insertReg src (removeReg dst liveAfter)
  | .loadImm dst _           => removeReg dst liveAfter
  | .loadNil dst             => removeReg dst liveAfter
  | .loadSlot dst _          => removeReg dst liveAfter
  | .storeSlot _ src         => insertReg src liveAfter
  | .addFx dst src           => insertReg dst (insertReg src liveAfter)
  | .addImm dst _            => insertReg dst liveAfter
  | .loadCar dst ptr         => insertReg ptr (removeReg dst liveAfter)
  | .loadCdr dst ptr         => insertReg ptr (removeReg dst liveAfter)
  | .leaSIB dst base idx _ _ => insertReg base (insertReg idx (removeReg dst liveAfter))
  | .jmpRel _                => liveAfter
  | .callAlloc               => insertReg .rdi (insertReg .rsi (removeReg .rax liveAfter))
  | .ret                     => insertReg .rax liveAfter

/-- Backward liveness over an instruction sequence ending with live registers `liveEnd`. -/
def liveBeforeSeq (code : List IRInstr) (liveEnd : List Reg) : List Reg :=
  match code with
  | []            => liveEnd
  | instr :: rest => liveBefore instr (liveBeforeSeq rest liveEnd)

/-- Forward may-be-pointer register transfer: tracks which registers may hold heap pointers
    (non-members are guaranteed to hold fixnum/nil immediates). -/
def nextPtrRegs (ptrRegs : List Reg) (instr : IRInstr) : List Reg :=
  match instr with
  | .movRR dst src      => if src ∈ ptrRegs then insertReg dst ptrRegs else removeReg dst ptrRegs
  | .loadImm dst _      => removeReg dst ptrRegs
  | .loadNil dst        => removeReg dst ptrRegs
  | .loadSlot dst _     => insertReg dst ptrRegs
  | .storeSlot _ _      => ptrRegs
  | .addFx dst _        => removeReg dst ptrRegs
  | .addImm dst _       => removeReg dst ptrRegs
  | .loadCar dst _      => insertReg dst ptrRegs
  | .loadCdr dst _      => insertReg dst ptrRegs
  | .leaSIB dst _ _ _ _ => removeReg dst ptrRegs
  | .jmpRel _           => ptrRegs
  | .callAlloc          => insertReg .rax ptrRegs
  | .ret                => ptrRegs

/-- Static safepoint & slot-bounds checker for a single IR instruction:
    - At `callAlloc`, NO live register other than `.rax` (the freshly allocated result)
      or registers statically proven to hold non-pointer immediates (`r ∉ ptrRegs`)
      may survive across allocation.
    - At `loadSlot`/`storeSlot`, `slot < nslots`. -/
def safepointSafe (nslots : Nat) (ptrRegs liveRegs : List Reg) (instr : IRInstr) : Bool :=
  match instr with
  | .callAlloc        => liveRegs.all (fun r => decide (r = .rax ∨ r ∉ ptrRegs))
  | .loadSlot _ slot  => decide (slot < nslots)
  | .storeSlot slot _ => decide (slot < nslots)
  | _                 => true

/-- Semantic invariant matching `ptrRegs`: every register outside `ptrRegs` holds a
    fixnum or `nil` (never a heap pointer). -/
def NonPtrSafe {nslots : Nat} (ptrRegs : List Reg) (s : MachState nslots) : Prop :=
  ∀ r : Reg, r ∉ ptrRegs → (s.regs r).isNonPtr = true

theorem nonPtrSafe_allRegs {nslots : Nat} (s : MachState nslots) :
    NonPtrSafe allRegs s := by intro r hr; exact absurd (mem_allRegs r) hr

/-- State relocation relation on live registers `L`, all GC-traced stack slots, and heap. -/
def StateReloc {nslots : Nat} (L : List Reg) (σ : Addr → Addr)
    (s₁ s₂ : MachState nslots) : Prop :=
  HeapReloc σ s₁.heap s₂.heap ∧
  (∀ k : Fin nslots, s₂.slots k = (s₁.slots k).reloc σ) ∧
  (∀ r : Reg, r ∈ L → s₂.regs r = (s₁.regs r).reloc σ) ∧
  s₁.halted = s₂.halted

theorem stateReloc_id {nslots : Nat} (L : List Reg) (s : MachState nslots) :
    StateReloc L id s s := by
  refine .intro (heapReloc_id s.heap) (.intro ?_ (.intro ?_ rfl)); . intro k; exact (Word.reloc_id _).symm
  . intro r _; exact (Word.reloc_id _).symm

/-- Single-step operational semantics of `IRInstr`.
    At `callAlloc`, `rt_b_cons` saves args `rdi, rsi`, invokes Cheney GC `g` on the heap
    and GC-traced stack slots (NOT general registers!), and allocates the cons cell
    `(car', cdr')` at `allocAddr`, returning `.ptr allocAddr` in `rax`. -/
def stepIR (nslots : Nat) (instr : IRInstr) (s : MachState nslots)
    (g : GCReloc) (allocAddr : Addr) : Option (MachState nslots) :=
  match instr with
  | .movRR dst src =>
      some { s with regs := setReg s.regs dst (s.regs src) }
  | .loadImm dst imm =>
      some { s with regs := setReg s.regs dst (.fix imm) }
  | .loadNil dst =>
      some { s with regs := setReg s.regs dst .nil }
  | .loadSlot dst slot =>
      if h : slot < nslots then
        some { s with regs := setReg s.regs dst (s.slots ⟨slot, h⟩) }
      else none
  | .storeSlot slot src =>
      if h : slot < nslots then
        some { s with slots := setSlot s.slots ⟨slot, h⟩ (s.regs src) }
      else none
  | .addFx dst src =>
      match s.regs dst, s.regs src with
      | .fix a, .fix b => some { s with regs := setReg s.regs dst (.fix (a + b)) }
      | _, _ => none
  | .addImm dst imm =>
      match s.regs dst with
      | .fix a => some { s with regs := setReg s.regs dst (.fix (a + imm)) }
      | _ => none
  | .loadCar dst ptr =>
      match s.regs ptr with
      | .ptr a =>
          match s.heap a with
          | some (c, _) => some { s with regs := setReg s.regs dst c }
          | none => none
      | _ => none
  | .loadCdr dst ptr =>
      match s.regs ptr with
      | .ptr a =>
          match s.heap a with
          | some (_, d) => some { s with regs := setReg s.regs dst d }
          | none => none
      | _ => none
  | .leaSIB dst base idx scale disp =>
      match s.regs base, s.regs idx with
      | .fix b, .fix i =>
          some { s with regs := setReg s.regs dst (.fix (b + i * Int.ofNat (2 ^ scale.val) + disp)) }
      | _, _ => none
  | .jmpRel _ =>
      some s
  | .callAlloc =>
      let h1 := relocHeap g s.heap
      let car' := (s.regs .rdi).reloc g.fwd
      let cdr' := (s.regs .rsi).reloc g.fwd
      if h1 allocAddr = none then
        some { regs   := setReg s.regs .rax (.ptr allocAddr)
             , slots  := fun k => (s.slots k).reloc g.fwd
             , heap   := writeHeap h1 allocAddr (car', cdr')
             , halted := s.halted }
      else none
  | .ret =>
      some { s with halted := true }

/-- Cumulative relocation map updated after executing `instr` with GC step `g`. -/
@[simp] def stepReloc (instr : IRInstr) (σ : Addr → Addr) (g : GCReloc) : Addr → Addr :=
  match instr with
  | .callAlloc => fun a => g.fwd (σ a)
  | _          => σ

/-- Single-step GC relocation commutation:
    for ANY `safepointSafe` instruction, executing with an arbitrary Cheney GC relocation `g`
    at `callAlloc` commutes strictly with un-relocated execution, preserving `StateReloc`
    and `NonPtrSafe`. -/
theorem gc_relocation_commutes_step
    {nslots : Nat} (instr : IRInstr) (ptrRegs liveAfter : List Reg)
    (σ : Addr → Addr) (g : GCReloc) (a₁ : Addr)
    (s₁ s₂ s₁' : MachState nslots)
    (hrel  : StateReloc (liveBefore instr liveAfter) σ s₁ s₂)
    (hnp   : NonPtrSafe ptrRegs s₁)
    (hsafe : safepointSafe nslots ptrRegs liveAfter instr = true)
    (hstep : stepIR nslots instr s₁ GCReloc.id a₁ = some s₁') :
    ∃ s₂',
      stepIR nslots instr s₂ g (g.fwd (σ a₁)) = some s₂' ∧
      StateReloc liveAfter (stepReloc instr σ g) s₁' s₂' ∧
      NonPtrSafe (nextPtrRegs ptrRegs instr) s₁' := by
  rcases hrel with ⟨hheap, hslots, hregs, hhalt⟩
  cases instr with
  | movRR dst src =>
      simp only [stepIR, Option.some.injEq] at hstep; subst hstep
      refine ⟨{ s₂ with regs := setReg s₂.regs dst (s₂.regs src) }, rfl, ?_, ?_⟩
      · refine ⟨hheap, hslots, ?_, hhalt⟩
        intro r hr; by_cases hrd : r = dst
        · subst hrd
          simp only [setReg, ite_true]
          exact hregs src ((mem_insertReg src src _).mpr (Or.inl rfl))
        · simp only [setReg, hrd, ite_false]
          exact hregs r ((mem_insertReg r src _).mpr (Or.inr ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)))
      · intro r hr
        dsimp only [nextPtrRegs] at hr; split at hr
        · next hsrc =>
            rw [mem_insertReg] at hr
            have hrd : r ≠ dst := fun h => hr (Or.inl h)
            have hrp : r ∉ ptrRegs := fun h => hr (Or.inr h)
            simp only [setReg, hrd, ite_false]; exact hnp r hrp
        · next hsrc =>
            by_cases hrd : r = dst
            . subst hrd; simp only [setReg, ite_true]; exact hnp src hsrc
            · have hrp : r ∉ ptrRegs := fun h => hr ((mem_removeReg r dst _).mpr ⟨h, hrd⟩)
              simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | loadImm dst imm =>
      simp only [stepIR, Option.some.injEq] at hstep; subst hstep
      refine ⟨{ s₂ with regs := setReg s₂.regs dst (.fix imm) }, rfl, ?_, ?_⟩
      · refine ⟨hheap, hslots, ?_, hhalt⟩
        intro r hr; by_cases hrd : r = dst
        . subst hrd; simp [setReg]
        · simp only [setReg, hrd, ite_false]
          exact hregs r ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)
      · intro r hr
        by_cases hrd : r = dst
        . subst hrd; simp [setReg]
        · have hrp : r ∉ ptrRegs := fun h => hr ((mem_removeReg r dst _).mpr ⟨h, hrd⟩)
          simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | loadNil dst =>
      simp only [stepIR, Option.some.injEq] at hstep; subst hstep
      refine ⟨{ s₂ with regs := setReg s₂.regs dst .nil }, rfl, ?_, ?_⟩
      · refine ⟨hheap, hslots, ?_, hhalt⟩
        intro r hr; by_cases hrd : r = dst
        . subst hrd; simp [setReg]
        · simp only [setReg, hrd, ite_false]
          exact hregs r ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)
      · intro r hr
        by_cases hrd : r = dst
        . subst hrd; simp [setReg]
        · have hrp : r ∉ ptrRegs := fun h => hr ((mem_removeReg r dst _).mpr ⟨h, hrd⟩)
          simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | loadSlot dst slot =>
      have hsl : slot < nslots := by simp only [safepointSafe, decide_eq_true_eq] at hsafe; exact hsafe
      simp only [stepIR, hsl, dite_true, Option.some.injEq] at hstep; subst hstep
      refine ⟨{ s₂ with regs := setReg s₂.regs dst (s₂.slots ⟨slot, hsl⟩) }, ?_, ?_, ?_⟩
      . simp [stepIR, hsl]
      · refine ⟨hheap, hslots, ?_, hhalt⟩
        intro r hr; by_cases hrd : r = dst
        · subst hrd
          simp only [setReg, ite_true]
          exact hslots ⟨slot, hsl⟩
        · simp only [setReg, hrd, ite_false]
          exact hregs r ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)
      · intro r hr
        have hrd : r ≠ dst := fun h => hr ((mem_insertReg r dst _).mpr (Or.inl h))
        have hrp : r ∉ ptrRegs := fun h => hr ((mem_insertReg r dst _).mpr (Or.inr h))
        simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | storeSlot slot src =>
      have hsl : slot < nslots := by simp only [safepointSafe, decide_eq_true_eq] at hsafe; exact hsafe
      simp only [stepIR, hsl, dite_true, Option.some.injEq] at hstep; subst hstep
      refine ⟨{ s₂ with slots := setSlot s₂.slots ⟨slot, hsl⟩ (s₂.regs src) }, ?_, ?_, ?_⟩
      . simp [stepIR, hsl]
      · refine ⟨hheap, ?_, ?_, hhalt⟩
        · intro k
          by_cases hk : k = ⟨slot, hsl⟩
          . subst hk; simp only [setSlot, ite_true]; exact hregs src ((mem_insertReg src src _).mpr (Or.inl rfl))
          . simp only [setSlot, hk, ite_false]; exact hslots k
        . intro r hr; exact hregs r ((mem_insertReg r src _).mpr (Or.inr hr))
      . exact hnp
  | addFx dst src =>
      unfold stepIR at hstep
      have hdst : s₂.regs dst = (s₁.regs dst).reloc σ :=
        hregs dst ((mem_insertReg dst dst _).mpr (Or.inl rfl))
      have hsrc : s₂.regs src = (s₁.regs src).reloc σ :=
        hregs src ((mem_insertReg src dst _).mpr (Or.inr ((mem_insertReg src src _).mpr (Or.inl rfl))))
      cases h1 : s₁.regs dst with
      | nil => simp [h1] at hstep
      | ptr _ => simp [h1] at hstep
      | fix a =>
          cases h2 : s₁.regs src with
          | nil => simp [h1, h2] at hstep
          | ptr _ => simp [h1, h2] at hstep
          | fix b =>
              simp only [h1, h2, Option.some.injEq] at hstep; subst hstep; rw [h1] at hdst; rw [h2] at hsrc
              refine ⟨{ s₂ with regs := setReg s₂.regs dst (.fix (a + b)) }, ?_, ?_, ?_⟩
              . simp [stepIR, hdst, hsrc]
              · refine ⟨hheap, hslots, ?_, hhalt⟩
                intro r hr; by_cases hrd : r = dst
                . subst hrd; simp [setReg]
                · simp only [setReg, hrd, ite_false]
                  exact hregs r ((mem_insertReg r dst _).mpr (Or.inr ((mem_insertReg r src _).mpr (Or.inr hr))))
              · intro r hr
                by_cases hrd : r = dst
                . subst hrd; simp [setReg]
                · have hrp : r ∉ ptrRegs := fun h => hr ((mem_removeReg r dst _).mpr ⟨h, hrd⟩)
                  simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | addImm dst imm =>
      unfold stepIR at hstep
      have hdst : s₂.regs dst = (s₁.regs dst).reloc σ :=
        hregs dst ((mem_insertReg dst dst _).mpr (Or.inl rfl))
      cases h1 : s₁.regs dst with
      | nil => simp [h1] at hstep
      | ptr _ => simp [h1] at hstep
      | fix a =>
          simp only [h1, Option.some.injEq] at hstep; subst hstep; rw [h1] at hdst
          refine ⟨{ s₂ with regs := setReg s₂.regs dst (.fix (a + imm)) }, ?_, ?_, ?_⟩
          . simp [stepIR, hdst]
          · refine ⟨hheap, hslots, ?_, hhalt⟩
            intro r hr; by_cases hrd : r = dst
            . subst hrd; simp [setReg]
            . simp only [setReg, hrd, ite_false]; exact hregs r ((mem_insertReg r dst _).mpr (Or.inr hr))
          · intro r hr
            by_cases hrd : r = dst
            . subst hrd; simp [setReg]
            · have hrp : r ∉ ptrRegs := fun h => hr ((mem_removeReg r dst _).mpr ⟨h, hrd⟩)
              simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | loadCar dst ptr =>
      unfold stepIR at hstep
      have hptr : s₂.regs ptr = (s₁.regs ptr).reloc σ :=
        hregs ptr ((mem_insertReg ptr ptr _).mpr (Or.inl rfl))
      cases hp : s₁.regs ptr with
      | fix _ => simp [hp] at hstep
      | nil => simp [hp] at hstep
      | ptr a =>
          cases hh : s₁.heap a with
          | none => simp [hp, hh] at hstep
          | some cell =>
              rcases cell with ⟨c, d⟩
              simp only [hp, hh, Option.some.injEq] at hstep; subst hstep; rw [hp] at hptr
              have hh2 : s₂.heap (σ a) = some (c.reloc σ, d.reloc σ) := by
                have := hheap.2 a; rw [hh] at this; exact this.symm
              refine ⟨{ s₂ with regs := setReg s₂.regs dst (c.reloc σ) }, ?_, ?_, ?_⟩
              . simp [stepIR, hptr, hh2]
              · refine ⟨hheap, hslots, ?_, hhalt⟩
                intro r hr; by_cases hrd : r = dst
                . subst hrd; simp [setReg]
                · simp only [setReg, hrd, ite_false]
                  exact hregs r ((mem_insertReg r ptr _).mpr (Or.inr ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)))
              · intro r hr
                have hrd : r ≠ dst := fun h => hr ((mem_insertReg r dst _).mpr (Or.inl h))
                have hrp : r ∉ ptrRegs := fun h => hr ((mem_insertReg r dst _).mpr (Or.inr h))
                simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | loadCdr dst ptr =>
      unfold stepIR at hstep
      have hptr : s₂.regs ptr = (s₁.regs ptr).reloc σ :=
        hregs ptr ((mem_insertReg ptr ptr _).mpr (Or.inl rfl))
      cases hp : s₁.regs ptr with
      | fix _ => simp [hp] at hstep
      | nil => simp [hp] at hstep
      | ptr a =>
          cases hh : s₁.heap a with
          | none => simp [hp, hh] at hstep
          | some cell =>
              rcases cell with ⟨c, d⟩
              simp only [hp, hh, Option.some.injEq] at hstep; subst hstep; rw [hp] at hptr
              have hh2 : s₂.heap (σ a) = some (c.reloc σ, d.reloc σ) := by
                have := hheap.2 a; rw [hh] at this; exact this.symm
              refine ⟨{ s₂ with regs := setReg s₂.regs dst (d.reloc σ) }, ?_, ?_, ?_⟩
              . simp [stepIR, hptr, hh2]
              · refine ⟨hheap, hslots, ?_, hhalt⟩
                intro r hr; by_cases hrd : r = dst
                . subst hrd; simp [setReg]
                · simp only [setReg, hrd, ite_false]
                  exact hregs r ((mem_insertReg r ptr _).mpr (Or.inr ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)))
              · intro r hr
                have hrd : r ≠ dst := fun h => hr ((mem_insertReg r dst _).mpr (Or.inl h))
                have hrp : r ∉ ptrRegs := fun h => hr ((mem_insertReg r dst _).mpr (Or.inr h))
                simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | leaSIB dst base idx scale disp =>
      unfold stepIR at hstep
      have hbase : s₂.regs base = (s₁.regs base).reloc σ :=
        hregs base ((mem_insertReg base base _).mpr (Or.inl rfl))
      have hidx : s₂.regs idx = (s₁.regs idx).reloc σ :=
        hregs idx ((mem_insertReg idx base _).mpr (Or.inr ((mem_insertReg idx idx _).mpr (Or.inl rfl))))
      cases h1 : s₁.regs base with
      | nil => simp [h1] at hstep
      | ptr _ => simp [h1] at hstep
      | fix b =>
          cases h2 : s₁.regs idx with
          | nil => simp [h1, h2] at hstep
          | ptr _ => simp [h1, h2] at hstep
          | fix i =>
              simp only [h1, h2, Option.some.injEq] at hstep; subst hstep; rw [h1] at hbase; rw [h2] at hidx
              refine ⟨{ s₂ with regs := setReg s₂.regs dst (.fix (b + i * Int.ofNat (2 ^ scale.val) + disp)) }, ?_, ?_, ?_⟩
              . simp [stepIR, hbase, hidx]
              · refine ⟨hheap, hslots, ?_, hhalt⟩
                intro r hr; by_cases hrd : r = dst
                . subst hrd; simp [setReg]
                · simp only [setReg, hrd, ite_false]
                  exact hregs r ((mem_insertReg r base _).mpr (Or.inr ((mem_insertReg r idx _).mpr
                    (Or.inr ((mem_removeReg r dst _).mpr ⟨hr, hrd⟩)))))
              · intro r hr
                by_cases hrd : r = dst
                . subst hrd; simp [setReg]
                · have hrp : r ∉ ptrRegs := fun h => hr ((mem_removeReg r dst _).mpr ⟨h, hrd⟩)
                  simp only [setReg, hrd, ite_false]; exact hnp r hrp
  | jmpRel _ =>
      simp only [stepIR, Option.some.injEq] at hstep; subst hstep
      exact ⟨s₂, rfl, ⟨hheap, hslots, hregs, hhalt⟩, hnp⟩
  | callAlloc =>
      unfold stepIR at hstep; dsimp only at hstep; rw [relocHeap_id] at hstep; split at hstep
      · next hfree1 =>
          simp only [Option.some.injEq] at hstep; subst hstep
          have hrel_g : HeapReloc (fun a => g.fwd (σ a)) s₁.heap (relocHeap g s₂.heap) :=
            heapReloc_comp hheap (relocHeap_preserves_heapReloc g s₂.heap)
          have hfree2 : relocHeap g s₂.heap (g.fwd (σ a₁)) = none := by
            have := hrel_g.2 a₁
            rw [hfree1] at this; exact this.symm
          have hrdi : s₂.regs .rdi = (s₁.regs .rdi).reloc σ :=
            hregs .rdi ((mem_insertReg .rdi .rdi _).mpr (Or.inl rfl))
          have hrsi : s₂.regs .rsi = (s₁.regs .rsi).reloc σ :=
            hregs .rsi ((mem_insertReg .rsi .rdi _).mpr (Or.inr ((mem_insertReg .rsi .rsi _).mpr (Or.inl rfl))))
          refine ⟨{ regs   := setReg s₂.regs .rax (.ptr (g.fwd (σ a₁)))
                  , slots  := fun k => (s₂.slots k).reloc g.fwd
                  , heap   := writeHeap (relocHeap g s₂.heap) (g.fwd (σ a₁))
                                ((s₂.regs .rdi).reloc g.fwd, (s₂.regs .rsi).reloc g.fwd)
                  , halted := s₂.halted }, ?_, ?_, ?_⟩
          . unfold stepIR; dsimp only; rw [hfree2]; simp
          · refine ⟨?_, ?_, ?_, hhalt⟩
            · refine ⟨hrel_g.1, ?_⟩
              intro a; dsimp only [stepReloc]
              by_cases ha : a = a₁
              · subst ha
                simp only [writeHeap, ite_true, Option.map_some]; rw [hrdi, hrsi]
                have hcar_id : (s₁.regs .rdi).reloc GCReloc.id.fwd = s₁.regs .rdi := Word.reloc_id_fun _
                have hcdr_id : (s₁.regs .rsi).reloc GCReloc.id.fwd = s₁.regs .rsi := Word.reloc_id_fun _
                rw [hcar_id, hcdr_id, Word.reloc_comp, Word.reloc_comp]
              · have hne : g.fwd (σ a) ≠ g.fwd (σ a₁) := fun h => ha (hrel_g.1 a a₁ h)
                simp only [writeHeap, ha, hne, ite_false]; exact hrel_g.2 a
            · intro k
              dsimp only [stepReloc]; rw [hslots k, Word.reloc_comp]
              have hk_id : (s₁.slots k).reloc GCReloc.id.fwd = s₁.slots k := Word.reloc_id_fun _
              rw [hk_id]
            · intro r hr
              dsimp only [stepReloc]; by_cases hrax : r = .rax
              . subst hrax; simp [setReg]
              · simp only [setReg, hrax, ite_false]
                have hsafe_all : ∀ x ∈ liveAfter, x = .rax ∨ x ∉ ptrRegs := by
                  simpa [safepointSafe, List.all_eq_true] using hsafe
                have hr_nonptr_reg : r ∉ ptrRegs := by
                  rcases hsafe_all r hr with heq | hnot
                  . exact absurd heq hrax
                  . exact hnot
                have hnonptr : (s₁.regs r).isNonPtr = true := hnp r hr_nonptr_reg
                have hmem_before : r ∈ liveBefore .callAlloc liveAfter :=
                  (mem_insertReg r .rdi _).mpr (Or.inr ((mem_insertReg r .rsi _).mpr
                    (Or.inr ((mem_removeReg r .rax _).mpr ⟨hr, hrax⟩))))
                have hr2 : s₂.regs r = (s₁.regs r).reloc σ := hregs r hmem_before
                rw [hr2, Word.reloc_of_isNonPtr σ hnonptr,
                    Word.reloc_of_isNonPtr (fun a => g.fwd (σ a)) hnonptr]
          · intro r hr
            have hrax : r ≠ .rax := fun h => hr ((mem_insertReg r .rax _).mpr (Or.inl h))
            have hrp  : r ∉ ptrRegs := fun h => hr ((mem_insertReg r .rax _).mpr (Or.inr h))
            simp only [setReg, hrax, ite_false]; exact hnp r hrp
      . simp at hstep
  | ret =>
      simp only [stepIR, Option.some.injEq] at hstep; subst hstep
      refine ⟨{ s₂ with halted := true }, rfl, ?_, hnp⟩
      refine ⟨hheap, hslots, ?_, rfl⟩
      intro r hr; exact hregs r ((mem_insertReg r .rax _).mpr (Or.inr hr))

/-- Whole-sequence safepoint & slot-bounds invariant (Prop). -/
def allSafepointsSafeFrom (nslots : Nat) (ptrRegs liveEnd : List Reg) : List IRInstr → Prop
  | [] => True
  | instr :: rest =>
      let liveAfter := liveBeforeSeq rest liveEnd
      (match instr with
       | .callAlloc        => ∀ r, r ∈ liveAfter → r = .rax ∨ r ∉ ptrRegs
       | .loadSlot _ slot  => slot < nslots
       | .storeSlot slot _ => slot < nslots
       | _                 => True) ∧
      allSafepointsSafeFrom nslots (nextPtrRegs ptrRegs instr) liveEnd rest

/-- Top-level safepoint & slot-bounds invariant for a function body (all regs may hold
    pointers at entry; `.rax` is the live return register at exit). -/
def allSafepointsSafe (nslots : Nat) (code : List IRInstr) : Prop :=
  allSafepointsSafeFrom nslots allRegs [.rax] code

private theorem safepointSafe_of_prop {nslots : Nat} {ptrRegs liveAfter : List Reg}
    {instr : IRInstr}
    (h : match instr with
         | .callAlloc        => ∀ r, r ∈ liveAfter → r = .rax ∨ r ∉ ptrRegs
         | .loadSlot _ slot  => slot < nslots
         | .storeSlot slot _ => slot < nslots
         | _                 => True) :
    safepointSafe nslots ptrRegs liveAfter instr = true := by
  cases instr <;> simp [safepointSafe, List.all_eq_true] at h |- <;> exact h

/-- Helper extracting next fresh address from schedule (defaults to `0`). -/
@[simp] def headAddr : List Addr → Addr
  | a :: _ => a
  | []     => 0

@[simp] def tailAddr : List Addr → List Addr
  | _ :: tl => tl
  | []      => []

/-- Helper extracting next GC relocation from schedule (defaults to `GCReloc.id`). -/
@[simp] def headGC : List GCReloc → GCReloc
  | g :: _ => g
  | []     => GCReloc.id

@[simp] def tailGC : List GCReloc → List GCReloc
  | _ :: tl => tl
  | []      => []

/-- Straight-line execution WITHOUT GC (identity relocation at every `callAlloc`). -/
def execNoGC (nslots : Nat) :
    List IRInstr → List Addr → MachState nslots → Option (MachState nslots)
  | [], _, s => some s
  | instr :: rest, addrs, s =>
      match stepIR nslots instr s GCReloc.id (headAddr addrs) with
      | none    => none
      | some s' => execNoGC nslots rest (tailAddr addrs) s'

/-- Straight-line execution WITH an arbitrary Cheney GC relocation schedule `gcs`,
    tracking the cumulative relocation map `σ`. -/
def execWithGC (nslots : Nat) :
    List IRInstr → List Addr → List GCReloc → (Addr → Addr) →
    MachState nslots → Option (MachState nslots × (Addr → Addr))
  | [], _, _, σ, s => some (s, σ)
  | instr :: rest, addrs, gcs, σ, s =>
      let g := headGC gcs
      match stepIR nslots instr s g (g.fwd (σ (headAddr addrs))) with
      | none    => none
      | some s' => execWithGC nslots rest (tailAddr addrs) (tailGC gcs) (stepReloc instr σ g) s'

private theorem gc_relocation_commutes_exec_aux
    {nslots : Nat} (code : List IRInstr) (addrs : List Addr) (gcs : List GCReloc)
    (ptrRegs liveEnd : List Reg) (σ : Addr → Addr)
    (s₁ s₂ s₁' : MachState nslots)
    (hrel  : StateReloc (liveBeforeSeq code liveEnd) σ s₁ s₂)
    (hnp   : NonPtrSafe ptrRegs s₁)
    (hsafe : allSafepointsSafeFrom nslots ptrRegs liveEnd code)
    (hexec : execNoGC nslots code addrs s₁ = some s₁') :
    ∃ s₂' σ',
      execWithGC nslots code addrs gcs σ s₂ = some (s₂', σ') ∧
      StateReloc liveEnd σ' s₁' s₂' := by
  induction code generalizing addrs gcs ptrRegs σ s₁ s₂ with
  | nil =>
      simp only [execNoGC, Option.some.injEq] at hexec; subst hexec
      exact ⟨s₂, σ, rfl, hrel⟩
  | cons instr rest ih =>
      rcases hsafe with ⟨hhead, hrest⟩
      dsimp only [execNoGC] at hexec
      cases hst : stepIR nslots instr s₁ GCReloc.id (headAddr addrs) with
      | none => rw [hst] at hexec; cases hexec
      | some s₁_mid =>
          rw [hst] at hexec; have hsb := safepointSafe_of_prop hhead
          rcases gc_relocation_commutes_step instr ptrRegs (liveBeforeSeq rest liveEnd)
            σ (headGC gcs) (headAddr addrs) s₁ s₂ s₁_mid hrel hnp hsb hst with
            ⟨s₂_mid, hst2, hrel_mid, hnp_mid⟩
          rcases ih (tailAddr addrs) (tailGC gcs) (nextPtrRegs ptrRegs instr)
            (stepReloc instr σ (headGC gcs)) s₁_mid s₂_mid hrel_mid hnp_mid hrest hexec with
            ⟨s₂', σ', hex2, hrel_end⟩
          refine ⟨s₂', σ', ?_, hrel_end⟩
          dsimp only [execWithGC]; rw [hst2]; exact hex2

/-- Multi-step GC relocation commutation:
    for ANY `allSafepointsSafe` IR sequence and ANY initial machine state `s`,
    invoking an arbitrary schedule of Cheney GC relocations `gcs` across `callAlloc`
    commutes strictly with un-relocated execution: the final heap is `σ'`-isomorphic,
    the return value in `rax` is `σ'`-relocated, and all GC-traced slots are `σ'`-relocated. -/
theorem gc_relocation_commutes_exec
    {nslots : Nat} (code : List IRInstr) (addrs : List Addr) (gcs : List GCReloc)
    (s s₁' : MachState nslots)
    (hsafe : allSafepointsSafe nslots code)
    (hexec : execNoGC nslots code addrs s = some s₁') :
    ∃ s₂' σ',
      execWithGC nslots code addrs gcs id s = some (s₂', σ') ∧
      HeapReloc σ' s₁'.heap s₂'.heap ∧
      s₂'.regs .rax = (s₁'.regs .rax).reloc σ' ∧
      (∀ k : Fin nslots, s₂'.slots k = (s₁'.slots k).reloc σ') ∧
      s₁'.halted = s₂'.halted := by
  rcases gc_relocation_commutes_exec_aux code addrs gcs allRegs [.rax] id s s s₁'
    (stateReloc_id _ s) (nonPtrSafe_allRegs s) hsafe hexec with ⟨s₂', σ', hex2, hrel⟩
  rcases hrel with ⟨hh, hs, hr, hha⟩
  exact ⟨s₂', σ', hex2, hh, hr .rax (by decide), hs, hha⟩

/-- Concrete unspilled-root program: leaves live heap pointer in `.rbx` across `callAlloc`
    and then dereferences `car(rbx)` via `loadCar`. -/
def buggyUnspilledKernel : List IRInstr :=
  [.callAlloc, .loadCar .rax .rbx, .ret]

/-- Initial machine state with live cell `(10 . 20)` at addr `0` held ONLY in untraced `.rbx`. -/
def unspilledInitState : MachState 1 where
  regs   := fun r => match r with | .rbx => .ptr 0 | .rdi => .fix 1 | .rsi => .nil | _ => .nil
  slots  := fun _ => .nil
  heap   := fun a => if a = 0 then some (.fix 10, .fix 20) else none
  halted := false

/-- Counterexample: if a live heap pointer stays in a register (`.rbx`) instead of a GC-traced
    stack slot across `rt_alloc`, Cheney semi-space GC (`cheneyShift 100`) moves the cell to
    address `100` and reclaims address `0`:
    1. No-GC execution succeeds and loads `.fix 10` into `.rax`.
    2. With Cheney GC, `callAlloc` leaves `.rbx = .ptr 0` while `heap 0 = none` (dangling!).
    3. Dereferencing `.rbx` after GC faults (`= none`).
    4. Our static checker `safepointSafe` catches and rejects the unspilled safepoint! -/
theorem unspilled_reg_root_dangles_after_gc :
    (∃ sNoGC, execNoGC 1 buggyUnspilledKernel [1, 2, 3] unspilledInitState = some sNoGC ∧
              sNoGC.regs .rax = .fix 10) ∧
    (∃ sGC, stepIR 1 .callAlloc unspilledInitState (cheneyShift 100) 101 = some sGC ∧
            sGC.regs .rbx = .ptr 0 ∧
            sGC.heap 0 = none ∧
            sGC.heap 100 = some (.fix 10, .fix 20) ∧
            stepIR 1 (.loadCar .rax .rbx) sGC GCReloc.id 102 = none) ∧
    execWithGC 1 buggyUnspilledKernel [1, 2, 3] [cheneyShift 100] id unspilledInitState = none ∧
    safepointSafe 1 allRegs (liveBeforeSeq [.loadCar .rax .rbx, .ret] [.rax]) .callAlloc = false := by
  have hfree_id : relocHeap GCReloc.id unspilledInitState.heap 1 = none := by
    simp [relocHeap, GCReloc.id, unspilledInitState]
  have hstep_id : stepIR 1 .callAlloc unspilledInitState GCReloc.id 1 =
      some { regs := setReg unspilledInitState.regs .rax (.ptr 1)
           , slots := fun k => (unspilledInitState.slots k).reloc GCReloc.id.fwd
           , heap := writeHeap (relocHeap GCReloc.id unspilledInitState.heap) 1
                       ((unspilledInitState.regs .rdi).reloc GCReloc.id.fwd,
                        (unspilledInitState.regs .rsi).reloc GCReloc.id.fwd)
           , halted := false } := by dsimp only [stepIR]; rw [hfree_id]; rfl
  have hcell0_id : writeHeap (relocHeap GCReloc.id unspilledInitState.heap) 1
                     ((unspilledInitState.regs .rdi).reloc GCReloc.id.fwd,
                       (unspilledInitState.regs .rsi).reloc GCReloc.id.fwd) 0 = some (.fix 10,
                       .fix 20) := by simp [writeHeap, relocHeap, GCReloc.id, unspilledInitState]
  have hfree_gc : relocHeap (cheneyShift 100) unspilledInitState.heap 101 = none := by
    simp [relocHeap, cheneyShift, unspilledInitState]
  have hstep_gc : stepIR 1 .callAlloc unspilledInitState (cheneyShift 100) 101 =
      some { regs := setReg unspilledInitState.regs .rax (.ptr 101)
           , slots := fun k => (unspilledInitState.slots k).reloc (cheneyShift 100).fwd
           , heap := writeHeap (relocHeap (cheneyShift 100) unspilledInitState.heap) 101
                       ((unspilledInitState.regs .rdi).reloc (cheneyShift 100).fwd,
                        (unspilledInitState.regs .rsi).reloc (cheneyShift 100).fwd)
           , halted := false } := by dsimp only [stepIR]; rw [hfree_gc]; rfl
  have h0_gc : writeHeap (relocHeap (cheneyShift 100) unspilledInitState.heap) 101
                 ((unspilledInitState.regs .rdi).reloc (cheneyShift 100).fwd,
                  (unspilledInitState.regs .rsi).reloc (cheneyShift 100).fwd) 0 = none := by
    simp [writeHeap, relocHeap, cheneyShift]
  have hload_gc : stepIR 1 (.loadCar .rax .rbx)
      { regs := setReg unspilledInitState.regs .rax (.ptr 101)
      , slots := fun k => (unspilledInitState.slots k).reloc (cheneyShift 100).fwd
      , heap := writeHeap (relocHeap (cheneyShift 100) unspilledInitState.heap) 101
                  ((unspilledInitState.regs .rdi).reloc (cheneyShift 100).fwd,
                   (unspilledInitState.regs .rsi).reloc (cheneyShift 100).fwd)
      , halted := false } GCReloc.id 102 = none := by
    dsimp only [stepIR]
    have hrbx : setReg unspilledInitState.regs .rax (.ptr 101) .rbx = .ptr 0 := by simp [setReg, unspilledInitState]
    rw [hrbx]; dsimp only; rw [h0_gc]
  refine .intro ?_ (.intro ?_ (.intro ?_ ?_))
  · refine ⟨{ regs := setReg (setReg unspilledInitState.regs .rax (.ptr 1)) .rax (.fix 10)
            , slots := fun k => (unspilledInitState.slots k).reloc GCReloc.id.fwd
            , heap := writeHeap (relocHeap GCReloc.id unspilledInitState.heap) 1
                        ((unspilledInitState.regs .rdi).reloc GCReloc.id.fwd,
                         (unspilledInitState.regs .rsi).reloc GCReloc.id.fwd)
            , halted := true }, ?_, by simp [setReg]⟩
    dsimp only [execNoGC, buggyUnspilledKernel, headAddr, tailAddr]; rw [hstep_id]; dsimp only [stepIR]
    have hrbx : setReg unspilledInitState.regs .rax (.ptr 1) .rbx = .ptr 0 := by simp [setReg, unspilledInitState]
    rw [hrbx]; dsimp only; rw [hcell0_id]
  · refine ⟨_, hstep_gc, ?_, h0_gc, ?_, hload_gc⟩
    (. simp [setReg, unspilledInitState]); . simp [writeHeap, relocHeap, cheneyShift, unspilledInitState]
  · dsimp only [execWithGC, buggyUnspilledKernel, headAddr, tailAddr, headGC, tailGC, id]
    have h101 : (cheneyShift 100).fwd 1 = 101 := rfl; rw [h101, hstep_gc]; dsimp only [stepIR]
    have hrbx : setReg unspilledInitState.regs .rax (.ptr 101) .rbx = .ptr 0 := by simp [setReg, unspilledInitState]
    rw [hrbx]; dsimp only; rw [h0_gc]
  . decide


/-! ============================================================================
    Part 3: TCO Stack-Frame Preservation & Entry Type-Guard Invariance
    (`src/xa_comp_mod.aln`)
    ============================================================================ -/

/-- Alien function parameter type annotations checked by `xa-emit-param-type-guard`. -/
inductive ParamType where
  | any | fixnum | f64 | str | sym | pair | fn | list | vec
  deriving DecidableEq, Repr

/-- Typed runtime values corresponding to Alien's low-tag + box-subtag discipline. -/
inductive RuntimeVal where
  | fix  (n : Int)
  | flt  (bits : UInt64)
  | str  (s : String)
  | sym  (s : String)
  | pair (a b : Addr)
  | fn   (id : Nat)
  | nil
  | vec  (a : Addr)
  deriving Repr

/-- Dynamic tag-guard check corresponding to `xa-emit-param-type-guard`. -/
@[simp] def valMatchesType (t : ParamType) (v : RuntimeVal) : Bool :=
  match t, v with
  | .any,    _         => true
  | .fixnum, .fix _    => true
  | .f64,    .flt _    => true
  | .str,    .str _    => true
  | .sym,    .sym _    => true
  | .pair,   .pair _ _ => true
  | .fn,     .fn _     => true
  | .list,   .nil      => true
  | .list,   .pair _ _ => true
  | .vec,    .vec _    => true
  | _,       _         => false

/-- Proposition that every argument matches its declared parameter type. -/
def ParamTypesOK : List ParamType → List RuntimeVal → Prop
  | [], [] => True
  | t :: ts, v :: vs => valMatchesType t v = true ∧ ParamTypesOK ts vs
  | _, _ => False

/-- Executable boolean parameter-type guard matching `xa-emit-param-entry-typed`. -/
def paramTypesOKB : List ParamType → List RuntimeVal → Bool
  | [], [] => true
  | t :: ts, v :: vs => valMatchesType t v && paramTypesOKB ts vs
  | _, _ => false

theorem paramTypesOKB_iff (pts : List ParamType) (vals : List RuntimeVal) :
    paramTypesOKB pts vals = true ↔ ParamTypesOK pts vals := by
  induction pts generalizing vals with
  | nil => cases vals <;> simp [paramTypesOKB, ParamTypesOK]
  | cons t ts ih =>
      cases vals with
      | nil => simp [paramTypesOKB, ParamTypesOK]
      | cons v vs => simp [paramTypesOKB, ParamTypesOK, ih vs]

/-- Abstract call-stack frame state modeling `flbl` (entry guards) vs `bodylbl` (TCO target). -/
structure FrameState where
  frameDepth : Nat
  paramTypes : List ParamType
  paramVals  : List RuntimeVal
  atBodyLbl  : Bool
  deriving Repr

/-- Call-stack frame transitions matching `src/xa_comp_mod.aln` and `src/xa_be_x64.aln`. -/
inductive FrameAction where
  | enterBody                                                     -- entry guards -> bodylbl
  | call     (calleeTypes : List ParamType) (args : List RuntimeVal)
  | ret      (callerTypes : List ParamType) (callerVals : List RuntimeVal)
  | tailCall (calleeTypes : List ParamType) (args : List RuntimeVal)
  | selfTCO  (nextArgs : List RuntimeVal)
  deriving Repr

/-- Single-step call-frame transition semantics:
    - `enterBody`: verifies `paramTypesOKB` (else traps `rt_err_type`) and enters `bodylbl`.
    - `call`: pushes a frame (`frameDepth + 1`) and enters callee at `flbl` (`atBodyLbl = false`).
    - `ret`: pops a frame (`frameDepth - 1`).
    - `tailCall`: runs `xa-emit-tail-jmp-to` + callee prologue (net `frameDepth` unchanged),
      entering callee entry (`atBodyLbl = false`) so callee's entry guards run.
    - `selfTCO`: overwrites parameter regs/slots and jumps directly to `bodylbl`
      (bypassing entry guards, `frameDepth` unchanged, `atBodyLbl = true`). -/
def stepFrame (act : FrameAction) (st : FrameState) : Option FrameState :=
  match act with
  | .enterBody =>
      if paramTypesOKB st.paramTypes st.paramVals then
        some { st with atBodyLbl := true }
      else
        none
  | .call calleeTypes args =>
      some { frameDepth := st.frameDepth + 1
           , paramTypes := calleeTypes
           , paramVals  := args
           , atBodyLbl  := false }
  | .ret callerTypes callerVals =>
      if st.frameDepth > 0 then
        some { frameDepth := st.frameDepth - 1
             , paramTypes := callerTypes
             , paramVals  := callerVals
             , atBodyLbl  := true }
      else none
  | .tailCall calleeTypes args =>
      if st.frameDepth > 0 then
        some { frameDepth := st.frameDepth
             , paramTypes := calleeTypes
             , paramVals  := args
             , atBodyLbl  := false }
      else none
  | .selfTCO nextArgs =>
      if st.atBodyLbl then
        some { st with paramVals := nextArgs, atBodyLbl := true }
      else none

/-- Predicate identifying frame-neutral TCO/body-entry transitions. -/
@[simp] def isTCOAction : FrameAction → Prop
  | .tailCall _ _ => True
  | .selfTCO _    => True
  | .enterBody    => True
  | _             => False

/-- Execute a finite trace of frame actions. -/
def execFrameTrace : List FrameAction → FrameState → Option FrameState
  | [], st => some st
  | a :: rest, st =>
      match stepFrame a st with
      | none     => none
      | some st' => execFrameTrace rest st'

/-- Execute `n` steps governed by an arbitrary transition policy `policy`. -/
def execFrameN : Nat → (Nat → FrameState → FrameAction) → FrameState → Option FrameState
  | 0, _, st => some st
  | n + 1, policy, st =>
      match stepFrame (policy n st) st with
      | none     => none
      | some st' => execFrameN n policy st'

/-- A normal `call` followed by a matching `ret` restores exact stack frame depth. -/
theorem call_ret_balanced_depth (st : FrameState)
    (calleeTypes callerTypes : List ParamType) (args callerVals : List RuntimeVal) :
    ∃ st', execFrameTrace [.call calleeTypes args, .ret callerTypes callerVals] st = some st' ∧
           st'.frameDepth = st.frameDepth := by
  refine ⟨{ frameDepth := st.frameDepth
          , paramTypes := callerTypes
          , paramVals  := callerVals
          , atBodyLbl  := true }, ?_, rfl⟩
  simp [execFrameTrace, stepFrame]

private theorem tco_step_preserves_depth {act : FrameAction} {st st' : FrameState}
    (htco : isTCOAction act) (hstep : stepFrame act st = some st') :
    st'.frameDepth = st.frameDepth := by
  cases act with
  | enterBody =>
      dsimp only [stepFrame] at hstep; split at hstep; . simp only [Option.some.injEq] at hstep; subst hstep; rfl
      . cases hstep
  | tailCall ct args =>
      dsimp only [stepFrame] at hstep; split at hstep; . simp only [Option.some.injEq] at hstep; subst hstep; rfl
      . cases hstep
  | selfTCO nextArgs =>
      dsimp only [stepFrame] at hstep; split at hstep; . simp only [Option.some.injEq] at hstep; subst hstep; rfl
      . cases hstep
  | call _ _ => cases htco
  | ret _ _  => cases htco

/-- Arbitrary `n`-step chains of `tailCall` / `selfTCO` (and callee entry guards)
    keep `frameDepth` strictly constant (`= st.frameDepth`), ruling out stack overflow
    at any iteration count (1M+ iterations and beyond). -/
theorem tco_constant_stack_depth (n : Nat) (policy : Nat → FrameState → FrameAction)
    (st st' : FrameState)
    (htco : ∀ k s, isTCOAction (policy k s))
    (hexec : execFrameN n policy st = some st') :
    st'.frameDepth = st.frameDepth := by
  induction n generalizing st with
  | zero => simp only [execFrameN, Option.some.injEq] at hexec; subst hexec; rfl
  | succ m ih =>
      unfold execFrameN at hexec; cases hstep : stepFrame (policy m st) st with
      | none => simp [hstep] at hexec
      | some st_mid =>
          rw [hstep] at hexec; have h1 : st_mid.frameDepth = st.frameDepth := tco_step_preserves_depth (htco m st) hstep
          have h2 : st'.frameDepth = st_mid.frameDepth := ih st_mid hexec; exact h2.trans h1

/-- Explicit trace-list form of `tco_constant_stack_depth`. -/
theorem tco_trace_constant_stack_depth (actions : List FrameAction) (st st' : FrameState)
    (htco : ∀ a ∈ actions, isTCOAction a)
    (hexec : execFrameTrace actions st = some st') :
    st'.frameDepth = st.frameDepth := by
  induction actions generalizing st with
  | nil => simp only [execFrameTrace, Option.some.injEq] at hexec; subst hexec; rfl
  | cons a rest ih =>
      unfold execFrameTrace at hexec; cases hstep : stepFrame a st with
      | none => simp [hstep] at hexec
      | some st_mid =>
          rw [hstep] at hexec
          have h1 : st_mid.frameDepth = st.frameDepth := tco_step_preserves_depth (htco a (by simp)) hstep
          have h2 : st'.frameDepth = st_mid.frameDepth := ih st_mid (fun b hb => htco b (by simp [hb])) hexec
          exact h2.trans h1

/-- Concrete 1,000,000-iteration specialization confirming 0 stack growth. -/
theorem tco_million_steps_constant_depth (policy : Nat → FrameState → FrameAction)
    (st st' : FrameState)
    (htco : ∀ k s, isTCOAction (policy k s))
    (hexec : execFrameN 1000000 policy st = some st') :
    st'.frameDepth = st.frameDepth := tco_constant_stack_depth 1000000 policy st st' htco hexec

/-- Executes `n` recursive `selfTCO` jumps directly back to `bodylbl` (bypassing entry guards). -/
def execSelfTCON (nextArgs : List RuntimeVal → List RuntimeVal) :
    Nat → FrameState → Option FrameState
  | 0, st => some st
  | n + 1, st =>
      match stepFrame (.selfTCO (nextArgs st.paramVals)) st with
      | none     => none
      | some st' => execSelfTCON nextArgs n st'

/-- Entry Type-Guard Invariance across Self-TCO (`src/xa_comp_mod.aln`):
    if the function's entry guards before `bodylbl` succeed once (`enterBody`),
    and every recursive `selfTCO` jump supplies well-typed arguments, then jumping
    directly to `bodylbl` (bypassing entry guards) preserves `ParamTypesOK`, `atBodyLbl = true`,
    and constant `frameDepth` for ALL iterations `n : Nat`. -/
theorem self_tco_preserves_param_type_invariant
    (nextArgs : List RuntimeVal → List RuntimeVal)
    (st₀ st₁ : FrameState)
    (hentry : stepFrame .enterBody st₀ = some st₁)
    (hwt : ∀ vals, ParamTypesOK st₀.paramTypes vals → ParamTypesOK st₀.paramTypes (nextArgs vals)) :
    ∀ n : Nat, ∃ st_n,
      execSelfTCON nextArgs n st₁ = some st_n ∧
      st_n.frameDepth = st₀.frameDepth ∧
      st_n.atBodyLbl = true ∧
      st_n.paramTypes = st₀.paramTypes ∧
      ParamTypesOK st₀.paramTypes st_n.paramVals := by
  have h1 : st₁ = { st₀ with atBodyLbl := true } ∧ ParamTypesOK st₀.paramTypes st₀.paramVals := by
    dsimp only [stepFrame] at hentry; split at hentry
    . next hok => simp only [Option.some.injEq] at hentry; exact .intro hentry.symm ((paramTypesOKB_iff _ _).mp hok)
    . cases hentry
  rcases h1 with ⟨rfl, hok0⟩
  intro n
  have haux : ∀ k (st : FrameState),
      st.frameDepth = st₀.frameDepth →
      st.atBodyLbl = true →
      st.paramTypes = st₀.paramTypes →
      ParamTypesOK st₀.paramTypes st.paramVals →
      ∃ st_k,
        execSelfTCON nextArgs k st = some st_k ∧
        st_k.frameDepth = st₀.frameDepth ∧
        st_k.atBodyLbl = true ∧
        st_k.paramTypes = st₀.paramTypes ∧
        ParamTypesOK st₀.paramTypes st_k.paramVals := by
    intro k; induction k with
    | zero => intro st hd hb hp hok; exact .intro st (.intro rfl (.intro hd (.intro hb (.intro hp hok))))
    | succ m ih =>
        intro st hd hb hp hok
        have hstep : stepFrame (.selfTCO (nextArgs st.paramVals)) st =
            some { st with paramVals := nextArgs st.paramVals, atBodyLbl := true } := by simp [stepFrame, hb]
        rcases ih { st with paramVals := nextArgs st.paramVals, atBodyLbl := true }
          hd rfl hp (hwt st.paramVals hok) with ⟨st_m, hex, hdm, hbm, hpm, hokm⟩
        refine .intro st_m (.intro ?_ (.intro hdm (.intro hbm (.intro hpm hokm)))); unfold execSelfTCON; rw [hstep]
        exact hex
  exact haux n { st₀ with atBodyLbl := true } rfl rfl rfl hok0

/-- Counterexample showing why self-TCO argument type discipline is necessary:
    bypassing entry guards at `bodylbl` with an ill-typed `selfTCO` argument violates
    `ParamTypesOK` without trapping! -/
theorem untyped_self_tco_violates_param_type :
    let st₀ : FrameState := ⟨1, [.fixnum], [.fix 5], false⟩
    ∃ st₁ st₂,
      stepFrame .enterBody st₀ = some st₁ ∧
      stepFrame (.selfTCO [.str "oops"]) st₁ = some st₂ ∧
      st₂.atBodyLbl = true ∧
      ¬ ParamTypesOK st₂.paramTypes st₂.paramVals := by
  refine ⟨⟨1, [.fixnum], [.fix 5], true⟩, ⟨1, [.fixnum], [.str "oops"], true⟩, rfl, rfl, rfl, ?_⟩
  intro h; simp [ParamTypesOK, valMatchesType] at h

/-- Guarded self-TCO transition (A3-C1, matching gradual `any -> T` self-TCO in
    `src/xa_comp_mod.aln` / `src/xa_be_x64.aln`): checks `paramTypesOKB st.paramTypes nextArgs`
    before jumping to `bodylbl`, reusing the current stack frame (`frameDepth` unchanged, `O(1)`),
    and trapping (`none`) immediately on any argument type mismatch. -/
@[simp] def stepSelfTCOGuarded (nextArgs : List RuntimeVal) (st : FrameState) : Option FrameState :=
  if st.atBodyLbl then
    if paramTypesOKB st.paramTypes nextArgs then
      some { st with paramVals := nextArgs, atBodyLbl := true }
    else
      none
  else
    none

/-- Execute `n` iterations of guarded self-TCO under an ARBITRARY (untyped / gradual `any -> T`)
    argument transition function `nextArgs`. -/
def execSelfTCOGuardedN (nextArgs : List RuntimeVal → List RuntimeVal) :
    Nat → FrameState → Option FrameState
  | 0, st => some st
  | n + 1, st =>
      match stepSelfTCOGuarded (nextArgs st.paramVals) st with
      | none     => none
      | some st' => execSelfTCOGuardedN nextArgs n st'

/-- Gradual-typing soundness theorem for guarded self-TCO (A3-C1):
    When self-TCO checks `ParamTypesOK` on non-statically-proven arguments before jumping
    to `bodylbl`, `ParamTypesOK` and constant `O(1)` stack depth (`st_n.frameDepth = st₀.frameDepth`)
    hold unconditionally for ALL `n : Nat` and ANY arbitrary (gradual `any -> T`) transition
    `nextArgs` — with ZERO static well-typedness hypothesis on `nextArgs`! -/
theorem self_tco_untyped_with_guard_preserves_param_type
    (nextArgs : List RuntimeVal → List RuntimeVal)
    (st₀ st₁ st_n : FrameState) (n : Nat)
    (hentry : stepFrame .enterBody st₀ = some st₁)
    (hexec : execSelfTCOGuardedN nextArgs n st₁ = some st_n) :
    st_n.frameDepth = st₀.frameDepth ∧
    st_n.atBodyLbl = true ∧
    st_n.paramTypes = st₀.paramTypes ∧
    ParamTypesOK st₀.paramTypes st_n.paramVals := by
  have h1 : st₁ = { st₀ with atBodyLbl := true } ∧ ParamTypesOK st₀.paramTypes st₀.paramVals := by
    dsimp only [stepFrame] at hentry; split at hentry
    . next hok => simp only [Option.some.injEq] at hentry; exact .intro hentry.symm ((paramTypesOKB_iff _ _).mp hok)
    . cases hentry
  rcases h1 with ⟨rfl, hok0⟩
  have haux : ∀ k (st stF : FrameState),
      st.frameDepth = st₀.frameDepth →
      st.atBodyLbl = true →
      st.paramTypes = st₀.paramTypes →
      ParamTypesOK st₀.paramTypes st.paramVals →
      execSelfTCOGuardedN nextArgs k st = some stF →
      stF.frameDepth = st₀.frameDepth ∧
      stF.atBodyLbl = true ∧
      stF.paramTypes = st₀.paramTypes ∧
      ParamTypesOK st₀.paramTypes stF.paramVals := by
    intro k; induction k with
    | zero => intro st stF hd hb hp hok hx; simp only [execSelfTCOGuardedN,
        Option.some.injEq] at hx; subst hx; exact .intro hd (.intro hb (.intro hp hok))
    | succ m ih =>
        intro st stF hd hb hp hok hx; unfold execSelfTCOGuardedN at hx
        cases hstep : stepSelfTCOGuarded (nextArgs st.paramVals) st with
        | none => rw [hstep] at hx; cases hx
        | some st' =>
            rw [hstep] at hx; unfold stepSelfTCOGuarded at hstep; simp only [hb, reduceIte] at hstep; split at hstep
            · next hguard =>
                simp only [Option.some.injEq] at hstep; subst hstep
                have hok' : ParamTypesOK st₀.paramTypes (nextArgs st.paramVals) := by
                  rw [<- hp]; exact (paramTypesOKB_iff _ _).mp hguard
                exact ih { st with paramVals := nextArgs st.paramVals, atBodyLbl := true } stF hd rfl hp hok' hx
            . cases hstep
  exact haux n { st₀ with atBodyLbl := true } st_n rfl rfl rfl hok0 hexec

/-- Guarded self-TCO traps (`= none`) on the exact ill-typed gradual argument that bypassed
    unguarded `selfTCO` in `untyped_self_tco_violates_param_type`. -/
theorem guarded_self_tco_traps_ill_typed :
    let st₀ : FrameState := ⟨1, [.fixnum], [.fix 5], false⟩
    ∃ st₁,
      stepFrame .enterBody st₀ = some st₁ ∧
      stepSelfTCOGuarded [.str "oops"] st₁ = none := by
  exact ⟨⟨1, [.fixnum], [.fix 5], true⟩, rfl, rfl⟩


/-! ============================================================================
    Part 4: Certified Executable IR Validator & Concrete Alien Kernel Proofs
    ============================================================================ -/

/-- Encoding-bound invariant (Prop) for a single IR instruction. -/
@[simp] def encBoundsOK : IRInstr → Prop
  | .loadImm _ imm         => fitsI32 imm
  | .addImm _ imm          => fitsI32 imm
  | .leaSIB _ _ idx _ disp => validSIBIdx idx = true ∧ fitsI32 disp
  | .jmpRel rel            => fitsI32 rel
  | _                      => True

/-- Encoding-bound invariant (Prop) for an entire IR instruction sequence. -/
def allEncBoundsOK : List IRInstr → Prop
  | []            => True
  | instr :: rest => encBoundsOK instr ∧ allEncBoundsOK rest

/-- Executable single-instruction encoding-bound checker. -/
def encBoundsOKB : IRInstr → Bool
  | .loadImm _ imm         => fitsI32B imm
  | .addImm _ imm          => fitsI32B imm
  | .leaSIB _ _ idx _ disp => validSIBIdx idx && fitsI32B disp
  | .jmpRel rel            => fitsI32B rel
  | _                      => true

/-- Executable whole-sequence encoding-bound checker. -/
def allEncBoundsOKB : List IRInstr → Bool
  | []            => true
  | instr :: rest => encBoundsOKB instr && allEncBoundsOKB rest

/-- Executable whole-sequence safepoint & slot-bounds checker. -/
def allSafepointsSafeB (nslots : Nat) (ptrRegs liveEnd : List Reg) : List IRInstr → Bool
  | [] => true
  | instr :: rest =>
      let liveAfter := liveBeforeSeq rest liveEnd
      safepointSafe nslots ptrRegs liveAfter instr &&
      allSafepointsSafeB nslots (nextPtrRegs ptrRegs instr) liveEnd rest

/-- Constructive executable IR function validator checking:
    1. All x86-64 immediate/displacement/rel32 bounds (`fitsI32`) and SIB `idx ≠ rsp` guards.
    2. All GC stack slot indices `< nslots`.
    3. All `callAlloc` safepoints have no unspilled live heap-pointer registers. -/
def verifyIRFn (nslots : Nat) (code : List IRInstr) : Bool :=
  allEncBoundsOKB code && allSafepointsSafeB nslots allRegs [.rax] code

private theorem encBoundsOKB_sound (instr : IRInstr) (h : encBoundsOKB instr = true) :
    encBoundsOK instr := by
  cases instr with
  | loadImm _ imm => simp only [encBoundsOKB, fitsI32B_iff] at h; exact h
  | addImm _ imm => simp only [encBoundsOKB, fitsI32B_iff] at h; exact h
  | leaSIB _ _ idx _ disp => simp only [encBoundsOKB, Bool.and_eq_true, fitsI32B_iff] at h; exact h
  | jmpRel rel => simp only [encBoundsOKB, fitsI32B_iff] at h; exact h
  | movRR _ _ | loadNil _ | loadSlot _ _ | storeSlot _ _
  | addFx _ _ | loadCar _ _ | loadCdr _ _ | callAlloc | ret =>
      trivial

private theorem allEncBoundsOKB_sound (code : List IRInstr) (h : allEncBoundsOKB code = true) :
    allEncBoundsOK code := by
  induction code with
  | nil => trivial
  | cons instr rest ih => simp only [allEncBoundsOKB,
      Bool.and_eq_true] at h; exact .intro (encBoundsOKB_sound instr h.1) (ih h.2)

private theorem allSafepointsSafeB_sound (nslots : Nat) (ptrRegs liveEnd : List Reg)
    (code : List IRInstr) (h : allSafepointsSafeB nslots ptrRegs liveEnd code = true) :
    allSafepointsSafeFrom nslots ptrRegs liveEnd code := by
  induction code generalizing ptrRegs with
  | nil => trivial
  | cons instr rest ih =>
      simp only [allSafepointsSafeB, Bool.and_eq_true] at h; refine .intro ?_ (ih (nextPtrRegs ptrRegs instr) h.2)
      have h1 := h.1; cases instr with
      | callAlloc => simpa [safepointSafe, List.all_eq_true] using h1
      | loadSlot _ slot => simpa [safepointSafe] using h1
      | storeSlot slot _ => simpa [safepointSafe] using h1
      | movRR _ _ | loadImm _ _ | loadNil _ | addFx _ _ | addImm _ _
      | loadCar _ _ | loadCdr _ _ | leaSIB _ _ _ _ _ | jmpRel _ | ret => trivial

/-- Soundness of the certified executable IR validator `verifyIRFn`. -/
theorem verifyIRFn_sound (nslots : Nat) (code : List IRInstr)
    (h : verifyIRFn nslots code = true) :
    allEncBoundsOK code ∧ allSafepointsSafe nslots code := by
  simp only [verifyIRFn, Bool.and_eq_true] at h
  exact .intro (allEncBoundsOKB_sound code h.1) (allSafepointsSafeB_sound nslots allRegs [.rax] code h.2)

/-- End-to-end translation-validation corollary: any IR function accepted by `verifyIRFn`
    automatically commutes with arbitrary Cheney GC relocations at every `callAlloc`. -/
theorem verifyIRFn_implies_gc_commutes
    {nslots : Nat} (code : List IRInstr) (addrs : List Addr) (gcs : List GCReloc)
    (s s₁' : MachState nslots)
    (hver  : verifyIRFn nslots code = true)
    (hexec : execNoGC nslots code addrs s = some s₁') :
    ∃ s₂' σ',
      execWithGC nslots code addrs gcs id s = some (s₂', σ') ∧
      HeapReloc σ' s₁'.heap s₂'.heap ∧
      s₂'.regs .rax = (s₁'.regs .rax).reloc σ' ∧
      (∀ k : Fin nslots, s₂'.slots k = (s₁'.slots k).reloc σ') ∧
      s₁'.halted = s₂'.halted :=
  gc_relocation_commutes_exec code addrs gcs s s₁' (verifyIRFn_sound nslots code hver).2 hexec

/-- Representative Alien `(cons x (cons y nil))` kernel with spill-before-alloc,
    safepoint `callAlloc`, and post-alloc reload from GC-traced stack slots (`nslots = 2`). -/
def consAllocKernel : List IRInstr :=
  [ .storeSlot 0 .rdi   -- spill x into GC-traced slot 0 ([rbp - 40])
  , .storeSlot 1 .rsi   -- spill y into GC-traced slot 1 ([rbp - 48])
  , .loadSlot  .rdi 1   -- arg0 := y
  , .loadNil   .rsi     -- arg1 := nil
  , .callAlloc          -- allocate (y . nil) -> rax   [SAFEPOINT: only rax live]
  , .movRR     .rsi .rax -- arg1 := (y . nil)
  , .loadSlot  .rdi 0   -- reload GC-relocated x from slot 0
  , .callAlloc          -- allocate (x . (y . nil)) -> rax [SAFEPOINT: only rax live]
  , .ret                -- return rax
  ]

/-- Representative Alien TCO sum-loop kernel (`sum(n, acc) -> sum(n-1, acc+n)`)
    exercising `mov r32, 0`, fixnum add, negative i32 add, valid SIB `lea`, slot access,
    and negative `rel32` self-TCO back-edge (`nslots = 1`). -/
def tcoSumLoopKernel : List IRInstr :=
  [ .loadImm   .r10 0                              -- mov r10d, 0 (fitsI32, RFLAGS-safe)
  , .addFx     .r14 .rbx                           -- acc := acc + n
  , .addImm    .rbx (-1)                           -- n   := n - 1 (fitsI32 (-1))
  , .leaSIB    .r11 .r14 .r10 ⟨3, by decide⟩ 8     -- idx = r10 ≠ rsp, scale = 8, disp = 8
  , .storeSlot 0 .r14                              -- spill acc into slot 0 (< 1)
  , .loadSlot  .rax 0                              -- load return value into rax
  , .jmpRel    (-24)                               -- back-edge rel32 (fitsI32 (-24))
  , .ret
  ]

/-- Machine-checked certification of `consAllocKernel` via `decide` + `verifyIRFn_sound`. -/
theorem consAllocKernel_certified :
    verifyIRFn 2 consAllocKernel = true ∧
    allEncBoundsOK consAllocKernel ∧
    allSafepointsSafe 2 consAllocKernel := by
  have h : verifyIRFn 2 consAllocKernel = true := by decide
  exact .intro h (verifyIRFn_sound 2 consAllocKernel h)

/-- End-to-end GC commutation certification for `consAllocKernel`. -/
theorem consAllocKernel_gc_safe (addrs : List Addr) (gcs : List GCReloc)
    (s s₁' : MachState 2)
    (hexec : execNoGC 2 consAllocKernel addrs s = some s₁') :
    ∃ s₂' σ',
      execWithGC 2 consAllocKernel addrs gcs id s = some (s₂', σ') ∧
      HeapReloc σ' s₁'.heap s₂'.heap ∧
      s₂'.regs .rax = (s₁'.regs .rax).reloc σ' ∧
      (∀ k : Fin 2, s₂'.slots k = (s₁'.slots k).reloc σ') ∧
      s₁'.halted = s₂'.halted :=
  verifyIRFn_implies_gc_commutes consAllocKernel addrs gcs s s₁' consAllocKernel_certified.1 hexec

/-- Machine-checked certification of `tcoSumLoopKernel` via `decide` + `verifyIRFn_sound`. -/
theorem tcoSumLoopKernel_certified :
    verifyIRFn 1 tcoSumLoopKernel = true ∧
    allEncBoundsOK tcoSumLoopKernel ∧
    allSafepointsSafe 1 tcoSumLoopKernel := by
  have h : verifyIRFn 1 tcoSumLoopKernel = true := by decide
  exact .intro h (verifyIRFn_sound 1 tcoSumLoopKernel h)

/-- Negative validation checks confirming `verifyIRFn` rejects all 4 bug classes:
    bad SIB `idx = rsp`, out-of-range i32 immediate, out-of-bounds slot, and unspilled GC root. -/
theorem verifyIRFn_rejects_bad_kernels :
    verifyIRFn 1 [.leaSIB .rax .rbx .rsp ⟨0, by decide⟩ 0, .ret] = false ∧
    verifyIRFn 1 [.loadImm .rax 2147483648, .ret] = false ∧
    verifyIRFn 1 [.loadSlot .rax 1, .ret] = false ∧
    verifyIRFn 1 buggyUnspilledKernel = false := by decide


/-! ============================================================================
    Part 5: Live Raw IR Stream Encoding Validator (`xa-dump-air-lean` Bridge)
    ============================================================================ -/

/-- Signed 8-bit range predicate for short relative branches (`rel8`: `-128 ≤ v ≤ 127`). -/
@[simp] def fitsI8 (v : Int) : Prop := -128 ≤ v ∧ v ≤ 127

/-- Executable boolean counterpart of `fitsI8`. -/
@[simp] def fitsI8B (v : Int) : Bool :=
  decide (-128 ≤ v) && decide (v ≤ 127)

theorem fitsI8B_iff (v : Int) : fitsI8B v = true ↔ fitsI8 v := by
  simp [fitsI8B, fitsI8]

/-- 64-bit immediate range predicate (accepts signed i64 `[-2^63, 2^63-1]` and unsigned u64 `[0, 2^64-1]`). -/
@[simp] def fitsI64OrU64 (v : Int) : Prop :=
  -9223372036854775808 ≤ v ∧ v < 18446744073709551616

/-- Executable boolean counterpart of `fitsI64OrU64`. -/
@[simp] def fitsI64OrU64B (v : Int) : Bool :=
  decide (-9223372036854775808 ≤ v) && decide (v < 18446744073709551616)

theorem fitsI64OrU64B_iff (v : Int) : fitsI64OrU64B v = true ↔ fitsI64OrU64 v := by
  simp [fitsI64OrU64B, fitsI64OrU64]

/-- Exact raw x86-64 IR encoding check record emitted by `xa-dump-air-lean` for every
    lowered machine instruction in a compiled Alien program. `memImm32` models the
    store-immediate form `mov qword [base+disp32], imm32` (`REX.W C7 /0 id`, IR opcode 142
    `mov-mi64`, encoded by `xa-enc-mov-mi64-raw`), whose imm32 the CPU sign-extends to 64 bits. -/
inductive RawEncCheck where
  | movImm64   (dst : Nat) (imm : Int)
  | shiftImm   (op dst : Nat) (imm : Int)
  | aluImm32   (op dst : Nat) (imm : Int)
  | regReg     (op dst src : Nat)
  | regMem     (op reg base : Nat) (disp : Int)
  | memImm32   (op base : Nat) (disp imm : Int)
  | sibOp      (op reg base idx scale : Nat) (disp : Int)
  | vexOp      (op dst src1 src2 : Nat)
  | vexImm     (op : Nat) (dst : Nat) (src : Nat) (imm : Nat)
  | branchRel  (op : Nat) (rel : Int)
  | branchRel8 (op : Nat) (rel : Int)
  | invalidOp  (op : Nat)
  deriving DecidableEq, Repr

/-- Exact x86-64 architectural encoding bounds (Prop) for a single raw IR check record. -/
@[simp] def rawEncBoundsOK : RawEncCheck → Prop
  | .movImm64 dst imm                 => dst < 16 ∧ fitsI64OrU64 imm
  | .shiftImm _ dst imm               => dst < 16 ∧ 0 ≤ imm ∧ imm < 64
  | .aluImm32 _ dst imm               => dst < 16 ∧ fitsI32 imm
  | .regReg _ dst src                 => dst < 16 ∧ src < 16
  | .regMem _ reg base disp           => reg < 16 ∧ base < 16 ∧ fitsI32 disp
  | .memImm32 _ base disp imm         => base < 16 ∧ fitsI32 disp ∧ fitsI32 imm
  | .sibOp _ reg base idx scale disp  =>
      reg < 16 ∧ base < 16 ∧ idx < 16 ∧ idx ≠ 4 ∧ scale < 4 ∧ fitsI32 disp
  | .vexOp _ dst src1 src2            => dst < 16 ∧ src1 < 16 ∧ src2 < 16
  | .vexImm _ dst src imm             => dst < 16 ∧ src < 16 ∧ imm < 256
  | .branchRel _ rel                  => fitsI32 rel
  | .branchRel8 _ rel                 => fitsI8 rel
  | .invalidOp _                      => False

/-- Executable boolean encoding-bound checker for a single `RawEncCheck` record. -/
@[simp] def rawEncBoundsOKB : RawEncCheck → Bool
  | .movImm64 dst imm =>
      decide (dst < 16) && fitsI64OrU64B imm
  | .shiftImm _ dst imm =>
      decide (dst < 16) && decide (0 ≤ imm) && decide (imm < 64)
  | .aluImm32 _ dst imm =>
      decide (dst < 16) && fitsI32B imm
  | .regReg _ dst src =>
      decide (dst < 16) && decide (src < 16)
  | .regMem _ reg base disp =>
      decide (reg < 16) && decide (base < 16) && fitsI32B disp
  | .memImm32 _ base disp imm =>
      decide (base < 16) && fitsI32B disp && fitsI32B imm
  | .sibOp _ reg base idx scale disp =>
      decide (reg < 16) && decide (base < 16) && decide (idx < 16) &&
      decide (idx ≠ 4) && decide (scale < 4) && fitsI32B disp
  | .vexOp _ dst src1 src2 =>
      decide (dst < 16) && decide (src1 < 16) && decide (src2 < 16)
  | .vexImm _ dst src imm =>
      decide (dst < 16) && decide (src < 16) && decide (imm < 256)
  | .branchRel _ rel =>
      fitsI32B rel
  | .branchRel8 _ rel =>
      fitsI8B rel
  | .invalidOp _ =>
      false

/-- Whole-stream architectural encoding-bound invariant (Prop). -/
def allRawEncBoundsOK : List RawEncCheck → Prop
  | []        => True
  | c :: rest => rawEncBoundsOK c ∧ allRawEncBoundsOK rest

/-- Executable live IR stream validator checked by the Lean 4 kernel on `xa-dump-air-lean` output. -/
def verifyRawIRStream : List RawEncCheck → Bool
  | []        => true
  | c :: rest => rawEncBoundsOKB c && verifyRawIRStream rest

/-- Exact equivalence between executable `rawEncBoundsOKB` and propositional `rawEncBoundsOK`. -/
theorem rawEncBoundsOKB_iff (c : RawEncCheck) :
    rawEncBoundsOKB c = true ↔ rawEncBoundsOK c := by
  cases c <;> simp [rawEncBoundsOKB, rawEncBoundsOK, and_assoc]

/-- Soundness of `verifyRawIRStream`: whenever `verifyRawIRStream cs = true`, EVERY raw IR
    instruction in the dumped live stream satisfies x86-64 register, 64-bit immediate, shift-count,
    SIB `idx ≠ rsp`, scale `< 4`, VEX imm8 `< 256`, store-immediate disp32/imm32, `rel32`/`rel8`
    bounds, and valid-opcode checks! -/
theorem verifyRawIRStream_sound (cs : List RawEncCheck)
    (h : verifyRawIRStream cs = true) :
    allRawEncBoundsOK cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih => simp only [verifyRawIRStream,
      Bool.and_eq_true] at h; exact .intro ((rawEncBoundsOKB_iff c).mp h.1) (ih h.2)

/-- Membership projection of the whole-stream invariant: every record of a stream satisfying
    `allRawEncBoundsOK` individually satisfies `rawEncBoundsOK`. -/
theorem allRawEncBoundsOK_mem {cs : List RawEncCheck} {c : RawEncCheck}
    (h : allRawEncBoundsOK cs) (hc : c ∈ cs) : rawEncBoundsOK c := by
  induction cs with
  | nil => cases hc
  | cons d rest ih =>
      simp only [allRawEncBoundsOK] at h; rcases List.mem_cons.mp hc with heq | hrest; . rw [heq]; exact h.1
      . exact ih h.2 hrest

/-- Exact acceptance condition of the opcode-142 `mov-mi64` record: a single `.memImm32`
    check passes iff its base is a GPR (`< 16`) and both its displacement and its
    sign-extended immediate fit in signed 32 bits (the same three range checks that
    `xa-enc-mov-mi64-raw` performs via `xa-chk-reg16`, the memory tail, and `xa-chk-i32`). -/
theorem memImm32_accept_iff (op base : Nat) (disp imm : Int) :
    verifyRawIRStream [.memImm32 op base disp imm] = true ↔
      base < 16 ∧ fitsI32 disp ∧ fitsI32 imm := by
  have h := rawEncBoundsOKB_iff (.memImm32 op base disp imm); simp only [verifyRawIRStream, Bool.and_true]; exact h

/-- Stream-level soundness of every accepted store-immediate record: in ANY stream accepted by
    `verifyRawIRStream` (in particular the live `-O2` dynamic GC slot-count stores
    `mov qword [rbp-8], count` and slot nil fills `mov qword [rbp-16-8i], 7` that
    `xa-gcd-rewrite` / `xa-rt-pro-dyn` emit), each `.memImm32` names a valid GPR base and its
    disp32 and imm32 fields survive the little-endian two's-complement encoding exactly, so the
    CPU's sign extension of the imm32 stores precisely `imm` at precisely `base + disp`. -/
theorem verifyRawIRStream_memImm32_exact (cs : List RawEncCheck)
    (h : verifyRawIRStream cs = true) (op base : Nat) (disp imm : Int)
    (hmem : RawEncCheck.memImm32 op base disp imm ∈ cs) :
    base < 16 ∧ decodeI32 (encodeI32 disp) = disp ∧ decodeI32 (encodeI32 imm) = imm := by
  have hb : base < 16 /\ fitsI32 disp /\ fitsI32 imm := allRawEncBoundsOK_mem (verifyRawIRStream_sound cs h) hmem
  exact .intro hb.1 (.intro (decodeI32_encodeI32 disp hb.2.1) (decodeI32_encodeI32 imm hb.2.2))

/-- The signed imm32 bound of `.memImm32` is tight: the first value above it, `2^31`, would be
    stored by the CPU's sign extension as `-2^31`, so accepting it would silently corrupt the qword. -/
theorem memImm32_imm_bound_tight :
    decodeI32 (encodeI32 2147483648) = -2147483648 ∧
    verifyRawIRStream [.memImm32 142 5 (-8) 2147483648] = false := by decide

/-- Completeness witness for the dynamic `-O2` GC slot-count pass (`xa-gcd-run` declines frames
    with more than 50 GC slots): every count store `mov qword [rbp-8], n` with `n ≤ 50` and
    every slot nil fill `mov qword [rbp-16-8i], 7` with `i < 50` passes `verifyRawIRStream`. -/
theorem gcd_frame_stores_accepted :
    (∀ n : Fin 51, verifyRawIRStream [.memImm32 142 5 (-8) (n.val : Int)] = true) ∧
    (∀ i : Fin 50, verifyRawIRStream [.memImm32 142 5 (-16 - 8 * (i.val : Int)) 7] = true) := by
  decide

/-- Any out-of-range short relative branch (`rel8 ∉ [-128, 127]`) is unconditionally rejected. -/
theorem branchRel8_oob_rejected (op : Nat) (rel : Int)
    (hoob : rel < -128 ∨ rel > 127) :
    verifyRawIRStream [.branchRel8 op rel] = false := by
  unfold verifyRawIRStream rawEncBoundsOKB fitsI8B; rcases hoob with hlt | hgt
  . have h1 : decide (-128 <= rel) = false := decide_eq_false (by omega); simp [h1]
  . have h2 : decide (rel <= 127) = false := decide_eq_false (by omega); simp [h2]

/-- Any unrecognized/invalid IR opcode fails closed unconditionally (`false` / `False`). -/
theorem invalidOp_rejected (op : Nat) :
    verifyRawIRStream [.invalidOp op] = false ∧ ¬ rawEncBoundsOK (.invalidOp op) :=
  ⟨rfl, id⟩

/-- Negative rejection certification: `verifyRawIRStream` strictly rejects invalid GPR/YMM indices,
    out-of-range 64-bit immediates, shift counts, `i32`/`rel32`/`rel8` overflows, store-immediate
    bases `≥ 16` and disp32/imm32 overflows, VEX `imm8 ≥ 256`, SIB `idx = rsp (4)`, invalid SIB
    scales, and unknown opcodes. -/
theorem verifyRawIRStream_rejects_bad :
    verifyRawIRStream [.movImm64 16 0] = false ∧
    verifyRawIRStream [.movImm64 0 (-9223372036854775809)] = false ∧
    verifyRawIRStream [.movImm64 0 18446744073709551616] = false ∧
    verifyRawIRStream [.shiftImm 0 0 64] = false ∧
    verifyRawIRStream [.shiftImm 0 0 (-1)] = false ∧
    verifyRawIRStream [.aluImm32 0 0 2147483648] = false ∧
    verifyRawIRStream [.regReg 0 16 0] = false ∧
    verifyRawIRStream [.regReg 0 0 16] = false ∧
    verifyRawIRStream [.regMem 0 0 16 0] = false ∧
    verifyRawIRStream [.regMem 0 0 0 (-2147483649)] = false ∧
    verifyRawIRStream [.memImm32 142 16 (-8) 7] = false ∧
    verifyRawIRStream [.memImm32 142 5 2147483648 7] = false ∧
    verifyRawIRStream [.memImm32 142 5 (-2147483649) 7] = false ∧
    verifyRawIRStream [.memImm32 142 5 (-8) 4294967295] = false ∧
    verifyRawIRStream [.memImm32 142 5 (-8) (-2147483649)] = false ∧
    verifyRawIRStream [.sibOp 0 0 0 4 0 0] = false ∧
    verifyRawIRStream [.sibOp 0 0 0 1 4 0] = false ∧
    verifyRawIRStream [.vexOp 0 16 0 0] = false ∧
    verifyRawIRStream [.vexImm 0 16 0 0] = false ∧
    verifyRawIRStream [.vexImm 0 0 16 0] = false ∧
    verifyRawIRStream [.vexImm 0 0 0 256] = false ∧
    verifyRawIRStream [.branchRel 0 2147483648] = false ∧
    verifyRawIRStream [.branchRel8 0 128] = false ∧
    verifyRawIRStream [.branchRel8 0 (-129)] = false ∧
    verifyRawIRStream [.invalidOp 999] = false := by decide

/-! ============================================================================
    Section 11: Disjoint-Bit `l.or -> l.add` BCE, Wasm32 Shadow-Slot Coloring &
                Guarded `g_memlim` Loop-Split Soundness
    ============================================================================ -/

/-- Bitwise helper on `Nat`: if `a &&& b = 0`, then `a ||| b = a + b` (pure Init induction, zero axioms). -/
private theorem nat_or_eq_add_of_and_zero : ∀ (a b : Nat), (a &&& b) = 0 → (a ||| b) = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    by_cases ha : a = 0
    · subst ha; simp
    · have hdiv : (a / 2) &&& (b / 2) = 0 := by
        have h : (a &&& b) >>> 1 = 0 := by rw [hand]; rfl
        rw [Nat.shiftRight_and_distrib] at h
        simpa [Nat.shiftRight_eq_div_pow] using h
      have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        have h : (a ||| b) >>> 1 = (a >>> 1) ||| (b >>> 1) := Nat.shiftRight_or_distrib
        simpa [Nat.shiftRight_eq_div_pow] using h
      have ha0 : (a &&& b).testBit 0 = false := by rw [hand]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at ha0
      have hor0 : (a ||| b).testBit 0 = (decide (a % 2 = 1) || decide (b % 2 = 1)) := by
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero]
      rw [Nat.testBit_zero] at hor0
      have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hc2 | hc2 <;>
        simp_all
      have hrecomp : (a ||| b) = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := (Nat.div_add_mod (a ||| b) 2).symm
      rw [hrecomp, hor_div, hrec, hor_mod]
      omega

/-- Exact 64-bit two's-complement bit-disjointness: if `(a &&& b) = 0`, then `(a ||| b) = a + b`. -/
theorem or_disjoint_eq_add_u64 (a b : UInt64) (h : (a &&& b) = 0) :
    (a ||| b) = a + b := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hand : a.toNat &&& b.toNat = 0 := by have := congrArg UInt64.toNat h; simpa [UInt64.toNat_and] using this
  have hnat := nat_or_eq_add_of_and_zero a.toNat b.toNat hand
  have hlt : a.toNat ||| b.toNat < 2 ^ 64 := (a ||| b).toBitVec.isLt; show (a ||| b).toNat = (a + b).toNat
  rw [UInt64.toNat_or, UInt64.toNat_add, hnat, Nat.mod_eq_of_lt (hnat ▸ hlt)]

/-- Disjoint mask `l.and` rule (`xa-air-opt-or-disjoint-p`): `(m &&& c) = 0 -> ((y &&& m) ||| c) = (y &&& m) + c`. -/
theorem or_disjoint_mask_eq_add (y m c : UInt64) (h : (m &&& c) = 0) :
    ((y &&& m) ||| c) = (y &&& m) + c := by
  apply or_disjoint_eq_add_u64; have hbv : m.toBitVec &&& c.toBitVec = 0#64 := congrArg UInt64.toBitVec h
  apply UInt64.eq_of_toBitVec_eq; change (y.toBitVec &&& m.toBitVec) &&& c.toBitVec = 0#64
  rw [BitVec.and_assoc, hbv, BitVec.and_zero]

/-- Disjoint shift `l.shl` rule (`xa-air-opt-or-disjoint-p`): `s <= 20` and `c < 2^s` implies `((y <<< s) ||| c) = (y <<< s) + c`. -/
theorem or_disjoint_shl_eq_add (y c : UInt64) (s : Nat) (hs : s ≤ 20) (hc : c.toNat < 2 ^ s) :
    ((y <<< UInt64.ofNat s) ||| c) = (y <<< UInt64.ofNat s) + c := by
  apply or_disjoint_eq_add_u64; apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft]
  have hs64 : ((UInt64.ofNat s).toBitVec % 64).toNat = s := by
    change ((BitVec.ofNat 64 s) % 64#64).toNat = s; simp [BitVec.toNat_umod, BitVec.toNat_ofNat]; omega
  ext i hi; simp only [BitVec.getElem_and, UInt64.toBitVec_zero, BitVec.getElem_zero, Bool.and_eq_false_iff]
  by_cases hlt : i < s; . left; rw [BitVec.shiftLeft_eq', hs64, BitVec.getElem_shiftLeft]; simp [hlt]
  · right
    have hge : s <= i := Nat.le_of_not_lt hlt; have hpow : 2 ^ s <= 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    have hdiv : c.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc hpow)
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- Tagged-fixnum `+3` trailing-zero shift rule (`xa-air-opt-tag0-i64-p`): `y &&& 7 = 0`, `s <= 17`, `c < 2^(s+3)`. -/
theorem or_disjoint_tag0_shl_eq_add (y c : UInt64) (s : Nat) (hs : s ≤ 17)
    (htag : (y &&& 7) = 0) (hc : c.toNat < 2 ^ (s + 3)) :
    ((y <<< UInt64.ofNat s) ||| c) = (y <<< UInt64.ofNat s) + c := by
  apply or_disjoint_eq_add_u64; apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft]
  have htagbv : y.toBitVec &&& (7#64) = 0#64 := congrArg UInt64.toBitVec htag
  have hs64 : ((UInt64.ofNat s).toBitVec % 64).toNat = s := by
    change ((BitVec.ofNat 64 s) % 64#64).toNat = s; simp [BitVec.toNat_umod, BitVec.toNat_ofNat]; omega
  ext i hi; simp only [BitVec.getElem_and, UInt64.toBitVec_zero, BitVec.getElem_zero, Bool.and_eq_false_iff]
  by_cases hlt : i < s + 3
  · left
    rw [BitVec.shiftLeft_eq', hs64, BitVec.getElem_shiftLeft]; by_cases hls : i < s; . simp [hls]
    · have hge : s ≤ i := Nat.le_of_not_lt hls
      have hsub : i - s < 3 := by omega
      have hb : (y.toBitVec &&& 7#64)[i - s]'(by omega) = false := by rw [htagbv]; simp
      simp only [BitVec.getElem_and] at hb
      have h7 : (7#64)[i - s]'(by omega) = true := by
        have hcases : i - s = 0 \/ i - s = 1 \/ i - s = 2 := by omega
        rcases hcases with h0 | h1 | h2; (. simp [h0]); (. simp [h1]); . simp [h2]
      rw [h7, Bool.and_true] at hb; simp [hls, hb]
  · right
    have hge : s + 3 <= i := Nat.le_of_not_lt hlt
    have hpow : 2 ^ (s + 3) <= 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    have hdiv : c.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc hpow)
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- Wasm32 interference-graph shadow-slot coloring & same-slot `ssync` invalidation soundness:
    if `slot` separates all distinct pairs in `across`, spilling `across` assigns unique slots (no root collisions)
    and preserving only `sync` names not sharing a slot with a different name in `across` preserves exact slot-local equality. -/
theorem wasm_shadow_color_ssync_sound
    (slot : Nat → Nat) (across : List Nat) (loc : Nat → Nat) (mem : Nat → Nat) (sync : Nat → Bool)
    (hcolor : ∀ u v, u ∈ across → v ∈ across → u ≠ v → slot u ≠ slot v)
    (hsync : ∀ u, sync u = true → mem (slot u) = loc u) :
    (∀ u v, u ∈ across → v ∈ across → slot u = slot v → u = v) ∧
    (∀ u, sync u = true → (∀ v, v ∈ across → slot v = slot u → v = u) →
      (match across.find? (fun v => decide (slot v = slot u)) with
        | some v => loc v
        | none => mem (slot u)) = loc u) := by
  constructor
  · intro u v hu hv heq
    by_cases huv : u = v; (. exact huv); . exact False.elim (hcolor u v hu hv huv heq)
  · intro u hsu hno
    cases hf : across.find? (fun v => decide (slot v = slot u)) with
    | none => exact hsync u hsu
    | some v =>
      have hvmem : v ∈ across := List.mem_of_find?_eq_some hf
      have hvdec : decide (slot v = slot u) = true :=
        @List.find?_some Nat (fun w => decide (slot w = slot u)) v across hf
      have hveq : slot v = slot u := of_decide_eq_true hvdec; have huv : v = u := hno v hvmem hveq; rw [huv]

/-- Wasm32 non-trapping preheader `g_memlim` loop-split soundness:
    when `4096 <= base` and `base + max_off + width <= memlim`, every loop iteration offset `off <= max_off`
    satisfies linear-memory safety `4096 <= base + off` and `base + off + width <= memlim`. -/
theorem wasm_memlim_guard_split_sound
    (base off max_off width memlim : Nat)
    (hlo : 4096 ≤ base)
    (hhi : base + max_off + width ≤ memlim)
    (hoff : off ≤ max_off) :
    4096 ≤ base + off ∧ base + off + width ≤ memlim := by
  omega


/-! ============================================================================
    Axiom Footprint Certification (must contain ZERO sorryAx, ZERO custom axioms)
    ============================================================================ -/

#print axioms mem_allRegs
#print axioms fitsI32B_iff
#print axioms decodeI32_fitsI32
#print axioms decodeI32_encodeI32
#print axioms rel32_branch_target_exact
#print axioms sib_guard_forbids_rsp
#print axioms encodeSIB_rsp_none
#print axioms encodeSIB_r12_valid
#print axioms encodeMovRI_zero_uses_movImm32
#print axioms mov_zero_preserves_rflags
#print axioms xor_zero_clobbers_rflags
#print axioms Word.reloc_fix
#print axioms Word.reloc_nil
#print axioms Word.reloc_ptr
#print axioms Word.reloc_id
#print axioms Word.reloc_id_fun
#print axioms Word.reloc_comp
#print axioms Word.reloc_of_isNonPtr
#print axioms GCReloc.fwd_injective
#print axioms relocHeap_id
#print axioms relocHeap_preserves_heapReloc
#print axioms heapReloc_id
#print axioms heapReloc_comp
#print axioms mem_insertReg
#print axioms mem_removeReg
#print axioms nonPtrSafe_allRegs
#print axioms stateReloc_id
#print axioms gc_relocation_commutes_step
#print axioms gc_relocation_commutes_exec
#print axioms unspilled_reg_root_dangles_after_gc
#print axioms paramTypesOKB_iff
#print axioms call_ret_balanced_depth
#print axioms tco_constant_stack_depth
#print axioms tco_trace_constant_stack_depth
#print axioms tco_million_steps_constant_depth
#print axioms self_tco_preserves_param_type_invariant
#print axioms untyped_self_tco_violates_param_type
#print axioms self_tco_untyped_with_guard_preserves_param_type
#print axioms guarded_self_tco_traps_ill_typed
#print axioms verifyIRFn_sound
#print axioms verifyIRFn_implies_gc_commutes
#print axioms consAllocKernel_certified
#print axioms consAllocKernel_gc_safe
#print axioms tcoSumLoopKernel_certified
#print axioms verifyIRFn_rejects_bad_kernels
#print axioms fitsI8B_iff
#print axioms fitsI64OrU64B_iff
#print axioms rawEncBoundsOKB_iff
#print axioms verifyRawIRStream_sound
#print axioms allRawEncBoundsOK_mem
#print axioms memImm32_accept_iff
#print axioms verifyRawIRStream_memImm32_exact
#print axioms memImm32_imm_bound_tight
#print axioms gcd_frame_stores_accepted
#print axioms branchRel8_oob_rejected
#print axioms invalidOp_rejected
#print axioms verifyRawIRStream_rejects_bad
#print axioms or_disjoint_eq_add_u64
#print axioms or_disjoint_mask_eq_add
#print axioms or_disjoint_shl_eq_add
#print axioms or_disjoint_tag0_shl_eq_add
#print axioms wasm_shadow_color_ssync_sound
#print axioms wasm_memlim_guard_split_sound

end AlienCompilerProofs
