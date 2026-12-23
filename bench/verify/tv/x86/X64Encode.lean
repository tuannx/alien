/-
  X64Encode.lean -- Clean-room Lean 4.36.0 (Init-only) canonical x86-64 encoder and
  bidirectional canonical round-trip proofs (`decode_encode_roundtrip` and
  `encode_decode_canonical`).

  Matches `src/xa_ir_asm_enc.aln` byte-for-byte across all 107 Tier-1 opcodes, 5 streaming
  fusions, 2 width narrowings, streaming `movzx32`/`bt-ri`/`cmp-mi`, and all 10 canonical
  Intel 1..10-byte alignment NOPs.

  Design inspired by anthropics/rattle (https://github.com/anthropics/rattle, Anthropic PBC,
  Apache-2.0); implemented 100% clean-room from scratch.
  Zero sorry, standard Lean axioms only, Init-only.
-/

import X64Decode

namespace Alien.Tv.X64

/-! ### 1. Low-Level Canonical Encoders and Algebraic Bijection Lemmas -/

@[inline] def encodeU8 (v : BitVec 8) : UInt8 := UInt8.ofBitVec v

def encodeU16LE (v : BitVec 16) : List UInt8 :=
  [ UInt8.ofBitVec (v.extractLsb' 0 8)
  , UInt8.ofBitVec (v.extractLsb' 8 8) ]

def encodeU32LE (v : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (v.extractLsb' 0 8)
  , UInt8.ofBitVec (v.extractLsb' 8 8)
  , UInt8.ofBitVec (v.extractLsb' 16 8)
  , UInt8.ofBitVec (v.extractLsb' 24 8) ]

def encodeU64LE (v : BitVec 64) : List UInt8 :=
  encodeU32LE (v.extractLsb' 0 32) ++ encodeU32LE (v.extractLsb' 32 32)

@[inline] def packRex (w r x b : Bool) : UInt8 :=
  UInt8.ofNat (0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0))

@[inline] def packModRM (mod : BitVec 2) (reg rm : BitVec 3) : UInt8 :=
  UInt8.ofNat (mod.toNat * 64 + reg.toNat * 8 + rm.toNat)

@[inline] def packSIB (sc : BitVec 2) (idx base : BitVec 3) : UInt8 :=
  UInt8.ofNat (sc.toNat * 64 + idx.toNat * 8 + base.toNat)

theorem decodeU16LE_encodeU16LE (v : BitVec 16) :
    decodeU16LE (UInt8.ofBitVec (v.extractLsb' 0 8)) (UInt8.ofBitVec (v.extractLsb' 8 8)) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [decodeU16LE, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · have h1 : i - 8 < 8 := by omega
    simp only [h0, ↓reduceIte, decide_eq_true h1, Bool.true_and]
    congr 1; omega

theorem encodeU16LE_decodeU16LE (b0 b1 : UInt8) :
    encodeU16LE (decodeU16LE b0 b1) = [b0, b1] := by
  simp only [encodeU16LE, decodeU16LE, List.cons.injEq, and_true]
  constructor <;> (
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hD : decide (i < 8) = true := decide_eq_true hi
    simp only [hD, Bool.true_and]
    split <;> (first | omega | (congr 1; omega)))

theorem decodeU32LE_encodeU32LE (v : BitVec 32) :
    decodeU32LE
      (UInt8.ofBitVec (v.extractLsb' 0 8)) (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8)) (UInt8.ofBitVec (v.extractLsb' 24 8)) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [decodeU32LE, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i - 8 < 8
    · have hEq : 8 + (i - 8) = i := by omega
      simp [h0, h1, hEq]
    · by_cases h2 : i - 8 - 8 < 8
      · have hEq : 16 + (i - 8 - 8) = i := by omega
        simp [h0, h1, h2, hEq]
      · have h3 : i - 8 - 8 - 8 < 8 := by omega
        have hEq : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h0, h1, h2, h3, hEq]

theorem encodeU32LE_decodeU32LE (b0 b1 b2 b3 : UInt8) :
    encodeU32LE (decodeU32LE b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  simp only [encodeU32LE, decodeU32LE, List.cons.injEq, and_true]
  repeat' constructor
  all_goals (
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hD : decide (i < 8) = true := decide_eq_true hi
    simp only [hD, Bool.true_and]
    repeat (first | split | omega | (congr 1; omega)))

theorem decodeU64LE_encodeU64LE (v : BitVec 64) :
    let lo := v.extractLsb' 0 32
    let hi := v.extractLsb' 32 32
    decodeU64LE
      (UInt8.ofBitVec (lo.extractLsb' 0 8)) (UInt8.ofBitVec (lo.extractLsb' 8 8))
      (UInt8.ofBitVec (lo.extractLsb' 16 8)) (UInt8.ofBitVec (lo.extractLsb' 24 8))
      (UInt8.ofBitVec (hi.extractLsb' 0 8)) (UInt8.ofBitVec (hi.extractLsb' 8 8))
      (UInt8.ofBitVec (hi.extractLsb' 16 8)) (UInt8.ofBitVec (hi.extractLsb' 24 8)) = v := by
  dsimp only [decodeU64LE]
  rw [decodeU32LE_encodeU32LE, decodeU32LE_encodeU32LE]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 32
  · simp [h0]
  · have h1 : i - 32 < 32 := by omega
    simp only [h0, ↓reduceIte, decide_eq_true h1, Bool.true_and]; congr 1; omega

theorem encodeU64LE_decodeU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    encodeU64LE (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hlo : (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7).extractLsb' 0 32 = decodeU32LE b0 b1 b2 b3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeU64LE, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have hhi : (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7).extractLsb' 32 32 = decodeU32LE b4 b5 b6 b7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [decodeU64LE, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hD : decide (i < 32) = true := decide_eq_true hi
    simp only [hD, Bool.true_and]
    split <;> (first | omega | (congr 1; omega))
  simp only [encodeU64LE, hlo, hhi, encodeU32LE_decodeU32LE]; rfl

theorem unpackRex_packRex (w r x b : Bool) :
    unpackRex? (packRex w r x b) = some { w := w, r := r, x := x, b := b } := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide

theorem packRex_unpackRex (byte : UInt8) (rx : Rex) :
    unpackRex? byte = some rx → packRex rx.w rx.r rx.x rx.b = byte := by
  intro h
  simp only [unpackRex?] at h
  split at h
  · rename_i hRng
    injection h with hEq
    subst hEq
    simp only [packRex]
    have hLo : 64 ≤ byte.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng; exact hRng.1
    have hHi : byte.toNat ≤ 79 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng; exact hRng.2
    have hEqNat :
        64 + (if ((byte.toNat - 64) / 8 % 2 == 1) = true then 8 else 0) +
          (if ((byte.toNat - 64) / 4 % 2 == 1) = true then 4 else 0) +
          (if ((byte.toNat - 64) / 2 % 2 == 1) = true then 2 else 0) +
          (if ((byte.toNat - 64) % 2 == 1) = true then 1 else 0) = byte.toNat := by
      have hB : byte.toNat = 64 + (byte.toNat - 64) := by omega
      have hK : byte.toNat - 64 < 16 := by omega
      generalize byte.toNat - 64 = k at hB hK ⊢
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [hB]
      | _ + 16 => omega
    rw [hEqNat, UInt8.ofNat_toNat]
  · contradiction

theorem unpackModRM_packModRM (mod : BitVec 2) (reg rm : BitVec 3) :
    unpackModRM (packModRM mod reg rm) = { mod := mod, reg := reg, rm := rm } := by
  have hm : mod.toNat < 4 := mod.isLt
  have hr : reg.toNat < 8 := reg.isLt
  have hrm : rm.toNat < 8 := rm.isLt
  have hlt : mod.toNat * 64 + reg.toNat * 8 + rm.toNat < 256 := by omega
  have hToNat : (packModRM mod reg rm).toNat = mod.toNat * 64 + reg.toNat * 8 + rm.toNat := by
    simp only [packModRM]; exact UInt8.toNat_ofNat_of_lt hlt
  simp only [unpackModRM, hToNat]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

theorem packModRM_unpackModRM (b : UInt8) :
    packModRM (unpackModRM b).mod (unpackModRM b).reg (unpackModRM b).rm = b := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp only [unpackModRM, packModRM, BitVec.toNat_ofNat]
  have hEq : b.toNat / 64 % 4 * 64 + b.toNat / 8 % 8 % 8 * 8 + b.toNat % 8 % 8 = b.toNat := by omega
  rw [hEq, UInt8.ofNat_toNat]

theorem unpackSIB_packSIB (sc : BitVec 2) (idx base : BitVec 3) :
    unpackSIB (packSIB sc idx base) = { sc := sc, idx := idx, base := base } := by
  have hs : sc.toNat < 4 := sc.isLt
  have hi : idx.toNat < 8 := idx.isLt
  have hb : base.toNat < 8 := base.isLt
  have hlt : sc.toNat * 64 + idx.toNat * 8 + base.toNat < 256 := by omega
  have hToNat : (packSIB sc idx base).toNat = sc.toNat * 64 + idx.toNat * 8 + base.toNat := by
    simp only [packSIB]; exact UInt8.toNat_ofNat_of_lt hlt
  simp only [unpackSIB, hToNat]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

theorem packSIB_unpackSIB (b : UInt8) :
    packSIB (unpackSIB b).sc (unpackSIB b).idx (unpackSIB b).base = b := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp only [unpackSIB, packSIB, BitVec.toNat_ofNat]
  have hEq : b.toNat / 64 % 4 * 64 + b.toNat / 8 % 8 % 8 * 8 + b.toNat % 8 % 8 = b.toNat := by omega
  rw [hEq, UInt8.ofNat_toNat]

theorem signExtend8to32_of_i8Fits32 (d : BitVec 32) (h : X64Inst.i8Fits32 d = true) :
    signExtend8to32 (UInt8.ofBitVec (d.setWidth 8)) = d := by
  simpa [X64Inst.i8Fits32, signExtend8to32] using h

theorem i8Fits32_signExtend8to32 (b : UInt8) :
    X64Inst.i8Fits32 (signExtend8to32 b) = true := by
  simp only [X64Inst.i8Fits32, signExtend8to32, beq_iff_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_signExtend, hi]; intro _; omega

theorem encodeDispByte_signExtend8to32 (b : UInt8) :
    UInt8.ofBitVec ((signExtend8to32 b).setWidth 8) = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [signExtend8to32, BitVec.getLsbD_signExtend, hi]; intro _; omega

/-! ### 2. Canonical Memory-Tail Encoder and Bidirectional Round-Trip -/

@[inline] def encodeDispCanon (baseLo : BitVec 3) (disp : BitVec 32) : BitVec 2 × List UInt8 :=
  if disp == 0#32 && baseLo != 5#3 then (0#2, [])
  else if X64Inst.i8Fits32 disp then (1#2, [UInt8.ofBitVec (disp.setWidth 8)])
  else (2#2, encodeU32LE disp)

def encodeBaseDispTail (regLo : BitVec 3) (a : BaseDisp) : List UInt8 :=
  let bl := a.base.lo
  let (mod, dbs) := encodeDispCanon bl a.disp
  if bl == 4#3 then packModRM mod regLo 4#3 :: 0x24 :: dbs
  else packModRM mod regLo bl :: dbs

def encodeSibDispTail (regLo : BitVec 3) (a : SibDisp) : List UInt8 :=
  let bl := a.base.lo
  let (mod, dbs) := encodeDispCanon bl a.disp
  packModRM mod regLo 4#3 :: packSIB a.sc a.idx.lo bl :: dbs

theorem decodeDispCanon_encodeDispCanon (bl : BitVec 3) (disp : BitVec 32) (tail : List UInt8) :
    let p := encodeDispCanon bl disp
    decodeDispCanon p.1 bl (p.2 ++ tail) = some (disp, p.2.length, tail) := by
  dsimp only [encodeDispCanon]
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h0
    obtain ⟨hD0, hNe5⟩ := h0
    subst hD0; simp [decodeDispCanon, hNe5]
  · rename_i hNot0
    split
    · rename_i hI8
      simp only [decodeDispCanon, List.cons_append, List.nil_append]
      rw [signExtend8to32_of_i8Fits32 disp hI8]
      have hCond : (disp == 0#32 && bl != 5#3) = false := by
        cases h : (disp == 0#32 && bl != 5#3) <;> simp_all
      simp [hCond]
    · rename_i hNotI8
      simp only [decodeDispCanon, encodeU32LE, List.cons_append, List.nil_append]
      rw [decodeU32LE_encodeU32LE]; simp [hNotI8]

theorem encodeDispCanon_decodeDispCanon (mod : BitVec 2) (bl : BitVec 3)
    (bs : List UInt8) (disp : BitVec 32) (dLen : Nat) (rest : List UInt8)
    (h : decodeDispCanon mod bl bs = some (disp, dLen, rest)) :
    encodeDispCanon bl disp = (mod, bs.take dLen) ∧ bs = bs.take dLen ++ rest := by
  unfold decodeDispCanon at h
  split at h
  · rename_i hM0
    have hM0' : mod = 0#2 := by simpa using hM0
    subst hM0'
    split at h
    · contradiction
    · rename_i hNe5
      injection h with hP
      have hD : disp = 0#32 := (congrArg Prod.fst hP).symm
      have hL : dLen = 0 := (congrArg (fun x => x.2.1) hP).symm
      have hR : rest = bs := (congrArg (fun x => x.2.2) hP).symm
      subst hD; subst hL; subst hR
      have hNe5B : (bl != 5#3) = true := by
        cases hc : (bl == 5#3) <;> simp_all
      simp [encodeDispCanon, hNe5B]
  · rename_i hNe0
    split at h
    · rename_i hM1
      have hM1' : mod = 1#2 := by simpa using hM1
      subst hM1'
      cases bs with
      | nil => simp at h
      | cons d0 tl =>
        simp only at h
        split at h
        · contradiction
        · rename_i hCond
          injection h with hP
          have hD : disp = signExtend8to32 d0 := (congrArg Prod.fst hP).symm
          have hL : dLen = 1 := (congrArg (fun x => x.2.1) hP).symm
          have hR : rest = tl := (congrArg (fun x => x.2.2) hP).symm
          subst hD; subst hL; subst hR
          have hNot0 : (signExtend8to32 d0 == 0#32 && bl != 5#3) = false := by
            cases hc : (signExtend8to32 d0 == 0#32 && bl != 5#3) <;> simp_all
          simp [encodeDispCanon, hNot0, i8Fits32_signExtend8to32, encodeDispByte_signExtend8to32]
    · rename_i hNe1
      split at h
      · rename_i hM2
        have hM2' : mod = 2#2 := by simpa using hM2
        subst hM2'
        cases bs with
        | nil => simp at h
        | cons d0 r1 => cases r1 with
        | nil => simp at h
        | cons d1 r2 => cases r2 with
        | nil => simp at h
        | cons d2 r3 => cases r3 with
        | nil => simp at h
        | cons d3 tl =>
          simp only at h
          split at h
          · contradiction
          · rename_i hNotI8
            injection h with hP
            have hD : disp = decodeU32LE d0 d1 d2 d3 := (congrArg Prod.fst hP).symm
            have hL : dLen = 4 := (congrArg (fun x => x.2.1) hP).symm
            have hR : rest = tl := (congrArg (fun x => x.2.2) hP).symm
            subst hD; subst hL; subst hR
            have hNotZero : (decodeU32LE d0 d1 d2 d3 == 0#32) = false := by
              cases hz : (decodeU32LE d0 d1 d2 d3 == 0#32)
              · rfl
              · exfalso
                have hEq0 : decodeU32LE d0 d1 d2 d3 = 0#32 := by simpa using hz
                have : X64Inst.i8Fits32 (decodeU32LE d0 d1 d2 d3) = true := by rw [hEq0]; decide
                exact hNotI8 this
            simp [encodeDispCanon, hNotZero, hNotI8, encodeU32LE_decodeU32LE]
      · contradiction

theorem decodeMemTail_encodeBaseDisp (regLo : BitVec 3) (a : BaseDisp) (tail : List UInt8) :
    decodeMemTail false a.base.hi (encodeBaseDispTail regLo a ++ tail) =
      some (regLo, .baseDisp a, (encodeBaseDispTail regLo a).length, tail) := by
  cases a with
  | mk base disp =>
    have hModLt : (encodeDispCanon base.lo disp).1 ≠ 3#2 := by
      unfold encodeDispCanon
      split
      · decide
      · split <;> (dsimp only; decide)
    have hD := decodeDispCanon_encodeDispCanon base.lo disp tail
    have hModNe3 : ((encodeDispCanon base.lo disp).1 == 3#2) = false := by
      cases hc : ((encodeDispCanon base.lo disp).1 == 3#2)
      · rfl
      · exfalso; exact hModLt (by simpa using hc)
    unfold encodeBaseDispTail
    dsimp only
    split
    · rename_i hBl4
      have hBl4' : base.lo = 4#3 := by simpa using hBl4
      have hSIB : unpackSIB 0x24 = { sc := 0#2, idx := 4#3, base := 4#3 } := by decide
      simp only [List.cons_append, decodeMemTail, unpackModRM_packModRM,
        hModNe3, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hSIB]
      rw [← hBl4', hD]
      simp [Reg64.ofHiLo_hi_lo]; omega
    · rename_i hNe4
      have hNe4B : (base.lo == 4#3) = false := by cases hc : (base.lo == 4#3) <;> simp_all
      simp only [List.cons_append, decodeMemTail, unpackModRM_packModRM,
        hModNe3, hNe4B, ↓reduceIte, Bool.false_eq_true]
      rw [hD]
      simp [Reg64.ofHiLo_hi_lo]; omega

theorem decodeMemTail_encodeSibDisp (regLo : BitVec 3) (a : SibDisp) (hwf : a.wf = true) (tail : List UInt8) :
    decodeMemTail a.idx.hi a.base.hi (encodeSibDispTail regLo a ++ tail) =
      some (regLo, .sibDisp a, (encodeSibDispTail regLo a).length, tail) := by
  cases a with
  | mk base idx sc disp =>
    have hModLt : (encodeDispCanon base.lo disp).1 ≠ 3#2 := by
      unfold encodeDispCanon
      split
      · decide
      · split <;> (dsimp only; decide)
    have hD := decodeDispCanon_encodeDispCanon base.lo disp tail
    have hModNe3 : ((encodeDispCanon base.lo disp).1 == 3#2) = false := by
      cases hc : ((encodeDispCanon base.lo disp).1 == 3#2)
      · rfl
      · exfalso; exact hModLt (by simpa using hc)
    have hNotNoIdx : (!idx.hi && (idx.lo == 4#3)) = false := by
      simp only [SibDisp.wf, decide_eq_true_eq] at hwf
      cases hh : idx.hi
      · simp only [Bool.not_false, Bool.true_and]
        cases hl : (idx.lo == 4#3)
        · rfl
        · exfalso
          have hLo : idx.lo = 4#3 := by simpa using hl
          have hEq : idx = Reg64.ofHiLo false 4#3 := by rw [← hh, ← hLo, Reg64.ofHiLo_hi_lo]
          exact hwf (by rw [hEq]; rfl)
      · rfl
    unfold encodeSibDispTail
    dsimp only
    simp only [List.cons_append, decodeMemTail, unpackModRM_packModRM, unpackSIB_packSIB,
      hModNe3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hD, hNotNoIdx]
    simp [Reg64.ofHiLo_hi_lo]; omega

theorem encodeMemTail_decodeMemTail (rexX rexB : Bool) (bs : List UInt8)
    (regLo : BitVec 3) (mem : DecodedMem) (mLen : Nat) (rest : List UInt8)
    (h : decodeMemTail rexX rexB bs = some (regLo, mem, mLen, rest)) :
    (match mem with
     | .baseDisp a => rexX = false ∧ a.base.hi = rexB ∧ encodeBaseDispTail regLo a = bs.take mLen
     | .sibDisp a  => a.wf = true ∧ a.idx.hi = rexX ∧ a.base.hi = rexB ∧ encodeSibDispTail regLo a = bs.take mLen)
    ∧ bs = bs.take mLen ++ rest := by
  unfold decodeMemTail at h
  cases bs with
  | nil => simp at h
  | cons mrmB rest1 =>
    simp only at h
    split at h
    · contradiction
    · split at h
      · rename_i hRm4
        have hRm4' : (unpackModRM mrmB).rm = 4#3 := by simpa using hRm4
        cases rest1 with
        | nil => simp at h
        | cons sibB rest2 =>
          simp only at h
          cases hd : decodeDispCanon (unpackModRM mrmB).mod (unpackSIB sibB).base rest2 with
          | none => simp [hd] at h
          | some p =>
            obtain ⟨disp, dLen, rest3⟩ := p
            simp only [hd] at h
            have ⟨hED, hRest2⟩ := encodeDispCanon_decodeDispCanon _ _ _ _ _ _ hd
            split at h
            · rename_i hNoIdx
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hNoIdx
              obtain ⟨hRxF, hIdx4⟩ := hNoIdx
              split at h
              · rename_i hScBase
                simp only [Bool.and_eq_true, beq_iff_eq] at hScBase
                obtain ⟨hSc0, hBase4⟩ := hScBase
                injection h with hEq
                have hReg : regLo = (unpackModRM mrmB).reg := (congrArg Prod.fst hEq).symm
                have hMem : mem = .baseDisp { base := Reg64.ofHiLo rexB 4#3, disp := disp } :=
                  (congrArg (fun x => x.2.1) hEq).symm
                have hLen : mLen = 2 + dLen := (congrArg (fun x => x.2.2.1) hEq).symm
                have hR : rest = rest3 := (congrArg (fun x => x.2.2.2) hEq).symm
                subst hReg; subst hMem; subst hLen; subst hR
                have hSibEq : sibB = 0x24 := by
                  have := packSIB_unpackSIB sibB
                  rw [hSc0, hIdx4, hBase4] at this; exact this.symm
                have hMrmEq : packModRM (unpackModRM mrmB).mod (unpackModRM mrmB).reg 4#3 = mrmB := by
                  rw [← hRm4']; exact packModRM_unpackModRM mrmB
                have hTake : (mrmB :: sibB :: rest2).take (2 + dLen) = mrmB :: sibB :: rest2.take dLen := by
                  have : 2 + dLen = dLen + 2 := by omega
                  rw [this]; rfl
                refine ⟨⟨hRxF, Reg64.hi_ofHiLo _ _, ?_⟩, ?_⟩
                · simp only [encodeBaseDispTail, Reg64.lo_ofHiLo, beq_self_eq_true, ↓reduceIte]
                  rw [← hBase4, hED, hBase4, hMrmEq, hTake, hSibEq]
                · rw [hTake]; exact congrArg (mrmB :: sibB :: ·) hRest2
              · contradiction
            · rename_i hSibCase
              injection h with hEq
              have hReg : regLo = (unpackModRM mrmB).reg := (congrArg Prod.fst hEq).symm
              have hMem : mem = .sibDisp { base := Reg64.ofHiLo rexB (unpackSIB sibB).base,
                                           idx := Reg64.ofHiLo rexX (unpackSIB sibB).idx,
                                           sc := (unpackSIB sibB).sc, disp := disp } :=
                (congrArg (fun x => x.2.1) hEq).symm
              have hLen : mLen = 2 + dLen := (congrArg (fun x => x.2.2.1) hEq).symm
              have hR : rest = rest3 := (congrArg (fun x => x.2.2.2) hEq).symm
              subst hReg; subst hMem; subst hLen; subst hR
              have hWf : (Reg64.ofHiLo rexX (unpackSIB sibB).idx).val ≠ 4 := by
                intro h4
                cases rexX
                · simp [Reg64.ofHiLo] at h4
                  have hIdx4 : (unpackSIB sibB).idx = 4#3 := by apply BitVec.eq_of_toNat_eq; simp [h4]
                  simp [hIdx4] at hSibCase
                · simp [Reg64.ofHiLo] at h4; omega
              have hMrmEq : packModRM (unpackModRM mrmB).mod (unpackModRM mrmB).reg 4#3 = mrmB := by
                rw [← hRm4']; exact packModRM_unpackModRM mrmB
              have hTake : (mrmB :: sibB :: rest2).take (2 + dLen) = mrmB :: sibB :: rest2.take dLen := by
                have : 2 + dLen = dLen + 2 := by omega
                rw [this]; rfl
              refine ⟨⟨by simp [SibDisp.wf, hWf], Reg64.hi_ofHiLo _ _, Reg64.hi_ofHiLo _ _, ?_⟩, ?_⟩
              · simp only [encodeSibDispTail, Reg64.lo_ofHiLo]
                rw [hED, hMrmEq, packSIB_unpackSIB, hTake]
              · rw [hTake]; exact congrArg (mrmB :: sibB :: ·) hRest2
      · split at h
        · contradiction
        · rename_i hNe4 hRxF
          have hRxF' : rexX = false := by cases rexX <;> simp_all
          cases hd : decodeDispCanon (unpackModRM mrmB).mod (unpackModRM mrmB).rm rest1 with
          | none => simp [hd] at h
          | some p =>
            obtain ⟨disp, dLen, rest2⟩ := p
            simp only [hd] at h
            have ⟨hED, hRest1⟩ := encodeDispCanon_decodeDispCanon _ _ _ _ _ _ hd
            injection h with hEq
            have hReg : regLo = (unpackModRM mrmB).reg := (congrArg Prod.fst hEq).symm
            have hMem : mem = .baseDisp { base := Reg64.ofHiLo rexB (unpackModRM mrmB).rm, disp := disp } :=
              (congrArg (fun x => x.2.1) hEq).symm
            have hLen : mLen = 1 + dLen := (congrArg (fun x => x.2.2.1) hEq).symm
            have hR : rest = rest2 := (congrArg (fun x => x.2.2.2) hEq).symm
            subst hReg; subst hMem; subst hLen; subst hR
            have hTake : (mrmB :: rest1).take (1 + dLen) = mrmB :: rest1.take dLen := by
              have : 1 + dLen = dLen + 1 := by omega
              rw [this]; rfl
            refine ⟨⟨hRxF', Reg64.hi_ofHiLo _ _, ?_⟩, ?_⟩
            · have hNe4B : ((unpackModRM mrmB).rm == 4#3) = false := by
                cases hc : ((unpackModRM mrmB).rm == 4#3)
                · rfl
                · exact absurd hc hNe4
              simp only [encodeBaseDispTail, Reg64.lo_ofHiLo, hNe4B, Bool.false_eq_true, ↓reduceIte]
              rw [hED, packModRM_unpackModRM, hTake]
            · rw [hTake]; exact congrArg (mrmB :: ·) hRest1

/-! ### 3. Canonical Opcode Encoders -/

@[inline] def encodeAluRR64Op : AluRROp → UInt8
  | .add => 0x01 | .or_ => 0x09 | .adc => 0x11 | .sbb => 0x19
  | .and_ => 0x21 | .sub => 0x29 | .xor_ => 0x31 | .cmp => 0x39 | .test => 0x85

@[inline] def encodeAlu32RROp : Alu32RROp → UInt8
  | .add => 0x01 | .sub => 0x29 | .or_ => 0x09 | .and_ => 0x21 | .xor_ => 0x31

@[inline] def encodeRmwAluOp : RmwAluOp → UInt8
  | .add => 0x01 | .sub => 0x29 | .or_ => 0x09 | .and_ => 0x21 | .xor_ => 0x31

@[inline] def encodeAluRIOpExt : AluRIOp → BitVec 3
  | .add => 0#3 | .or_ => 1#3 | .and_ => 4#3 | .sub => 5#3 | .xor_ => 6#3 | .cmp => 7#3

@[inline] def encodeAluRIAccOp : AluRIOp → UInt8
  | .add => 0x05 | .or_ => 0x0D | .and_ => 0x25 | .sub => 0x2D | .xor_ => 0x35 | .cmp => 0x3D

@[inline] def encodeUnary64Ext : Unary64Op → BitVec 3
  | .not_ => 2#3 | .neg => 3#3 | .mul => 4#3 | .imul => 5#3 | .div => 6#3 | .idiv => 7#3

@[inline] def encodeShiftExt : ShiftOp → BitVec 3
  | .shl => 4#3 | .shr => 5#3 | .sar => 7#3

@[inline] def encodeShift32Ext : Shift32Op → BitVec 3
  | .shl => 4#3 | .shr => 5#3

@[inline] def optRexW0 (r x b : Bool) : List UInt8 :=
  if r || x || b then [packRex false r x b] else []

def encodeNop (k : Fin 10) : List UInt8 :=
  match k.val with
  | 0 => [0x90]
  | 1 => [0x66, 0x90]
  | 2 => [0x0F, 0x1F, 0x00]
  | 3 => [0x0F, 0x1F, 0x40, 0x00]
  | 4 => [0x0F, 0x1F, 0x44, 0x00, 0x00]
  | 5 => [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00]
  | 6 => [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00]
  | 7 => [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | 8 => [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  | _ => [0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

/-! ### 4. Canonical x86-64 Tier-1 Encoder -/

def encodeInstRaw : X64Inst → List UInt8
  | .movRR64 dst src => [packRex true src.hi false dst.hi, 0x89, packModRM 3#2 src.lo dst.lo]
  | .movRR32 dst src => optRexW0 src.hi false dst.hi ++ [0x89, packModRM 3#2 src.lo dst.lo]
  | .movImm32Z dst imm => (if dst.hi then [0x41] else []) ++ [UInt8.ofNat (0xB8 + dst.lo.toNat)] ++ encodeU32LE imm
  | .movImmSext32 dst imm => [packRex true false false dst.hi, 0xC7, packModRM 3#2 0#3 dst.lo] ++ encodeU32LE imm
  | .movImm64 dst imm => [packRex true false false dst.hi, UInt8.ofNat (0xB8 + dst.lo.toNat)] ++ encodeU64LE imm
  | .movRM64 dst addr => [packRex true dst.hi false addr.base.hi, 0x8B] ++ encodeBaseDispTail dst.lo addr
  | .movMR64 addr src => [packRex true src.hi false addr.base.hi, 0x89] ++ encodeBaseDispTail src.lo addr
  | .movRM32 dst addr => optRexW0 dst.hi false addr.base.hi ++ [0x8B] ++ encodeBaseDispTail dst.lo addr
  | .movMR32 addr src => optRexW0 src.hi false addr.base.hi ++ [0x89] ++ encodeBaseDispTail src.lo addr
  | .movMR16 addr src => [0x66] ++ optRexW0 src.hi false addr.base.hi ++ [0x89] ++ encodeBaseDispTail src.lo addr
  | .movMR8 addr src => [packRex false src.hi false addr.base.hi, 0x88] ++ encodeBaseDispTail src.lo addr
  | .movMI64 addr imm => [packRex true false false addr.base.hi, 0xC7] ++ encodeBaseDispTail 0#3 addr ++ encodeU32LE imm
  | .movZX8RM64 dst addr => [packRex true dst.hi false addr.base.hi, 0x0F, 0xB6] ++ encodeBaseDispTail dst.lo addr
  | .movZX8RM32 dst addr => [0x0F, 0xB6] ++ encodeBaseDispTail dst.lo addr
  | .movZX16RM64 dst addr => [packRex true dst.hi false addr.base.hi, 0x0F, 0xB7] ++ encodeBaseDispTail dst.lo addr
  | .movZX16RM32 dst addr => [0x0F, 0xB7] ++ encodeBaseDispTail dst.lo addr
  | .movSX16RM64 dst addr => [packRex true dst.hi false addr.base.hi, 0x0F, 0xBF] ++ encodeBaseDispTail dst.lo addr
  | .movSXD_RM64 dst addr => [packRex true dst.hi false addr.base.hi, 0x63] ++ encodeBaseDispTail dst.lo addr
  | .movZX_RB dst =>
    if dst.val ≤ 3 then [0x0F, 0xB6, packModRM 3#2 dst.lo dst.lo]
    else if dst.val ≤ 7 then [0x40, 0x0F, 0xB6, packModRM 3#2 dst.lo dst.lo]
    else [0x45, 0x0F, 0xB6, packModRM 3#2 dst.lo dst.lo]
  | .movSX_RR w dst src =>
    match w with
    | .w8  => [packRex true dst.hi false src.hi, 0x0F, 0xBE, packModRM 3#2 dst.lo src.lo]
    | .w16 => [packRex true dst.hi false src.hi, 0x0F, 0xBF, packModRM 3#2 dst.lo src.lo]
    | .w32 => [packRex true dst.hi false src.hi, 0x63, packModRM 3#2 dst.lo src.lo]
  | .movSIBLoad64 dst addr => [packRex true dst.hi addr.idx.hi addr.base.hi, 0x8B] ++ encodeSibDispTail dst.lo addr
  | .movSIBStore64 addr src => [packRex true src.hi addr.idx.hi addr.base.hi, 0x89] ++ encodeSibDispTail src.lo addr
  | .movSIBLoad32 dst addr => optRexW0 dst.hi addr.idx.hi addr.base.hi ++ [0x8B] ++ encodeSibDispTail dst.lo addr
  | .movSIBStore32 addr src => optRexW0 src.hi addr.idx.hi addr.base.hi ++ [0x89] ++ encodeSibDispTail src.lo addr
  | .movSIBStore8 addr src => [packRex false src.hi addr.idx.hi addr.base.hi, 0x88] ++ encodeSibDispTail src.lo addr
  | .movZX8SIB64 dst addr => [packRex true dst.hi addr.idx.hi addr.base.hi, 0x0F, 0xB6] ++ encodeSibDispTail dst.lo addr
  | .movZX16SIB64 dst addr => [packRex true dst.hi addr.idx.hi addr.base.hi, 0x0F, 0xB7] ++ encodeSibDispTail dst.lo addr
  | .movSXDSIB64 dst addr => [packRex true dst.hi addr.idx.hi addr.base.hi, 0x63] ++ encodeSibDispTail dst.lo addr
  | .movRipLoad dst disp => [packRex true dst.hi false false, 0x8B, packModRM 0#2 dst.lo 5#3] ++ encodeU32LE disp
  | .movRipStore disp src => [packRex true src.hi false false, 0x89, packModRM 0#2 src.lo 5#3] ++ encodeU32LE disp
  | .leaRM64 dst addr => [packRex true dst.hi false addr.base.hi, 0x8D] ++ encodeBaseDispTail dst.lo addr
  | .leaRM32 dst addr => optRexW0 dst.hi false addr.base.hi ++ [0x8D] ++ encodeBaseDispTail dst.lo addr
  | .leaRip dst disp => [packRex true dst.hi false false, 0x8D, packModRM 0#2 dst.lo 5#3] ++ encodeU32LE disp
  | .leaSIB64 dst addr => [packRex true dst.hi addr.idx.hi addr.base.hi, 0x8D] ++ encodeSibDispTail dst.lo addr
  | .leaSIB32 dst addr => optRexW0 dst.hi addr.idx.hi addr.base.hi ++ [0x8D] ++ encodeSibDispTail dst.lo addr
  | .aluRR64 op dst src => [packRex true src.hi false dst.hi, encodeAluRR64Op op, packModRM 3#2 src.lo dst.lo]
  | .aluRI64_i8 op dst imm => [packRex true false false dst.hi, 0x83, packModRM 3#2 (encodeAluRIOpExt op) dst.lo, encodeU8 imm]
  | .aluRI64_i32 op dst imm =>
    if dst.val == 0 then [0x48, encodeAluRIAccOp op] ++ encodeU32LE imm
    else [packRex true false false dst.hi, 0x81, packModRM 3#2 (encodeAluRIOpExt op) dst.lo] ++ encodeU32LE imm
  | .testRI8 dst imm =>
    if dst.val == 0 then [0xA8, encodeU8 imm]
    else if dst.val ≤ 3 then [0xF6, packModRM 3#2 0#3 dst.lo, encodeU8 imm]
    else if dst.val ≤ 7 then [0x40, 0xF6, packModRM 3#2 0#3 dst.lo, encodeU8 imm]
    else [0x41, 0xF6, packModRM 3#2 0#3 dst.lo, encodeU8 imm]
  | .testRI32 dst imm => [packRex true false false dst.hi, 0xF7, packModRM 3#2 0#3 dst.lo] ++ encodeU32LE imm
  | .imulRR64 dst src => [packRex true dst.hi false src.hi, 0x0F, 0xAF, packModRM 3#2 dst.lo src.lo]
  | .imulRRI64_i8 dst src imm => [packRex true dst.hi false src.hi, 0x6B, packModRM 3#2 dst.lo src.lo, encodeU8 imm]
  | .imulRRI64_i32 dst src imm => [packRex true dst.hi false src.hi, 0x69, packModRM 3#2 dst.lo src.lo] ++ encodeU32LE imm
  | .cqo => [0x48, 0x99]
  | .unary64 op src => [packRex true false false src.hi, 0xF7, packModRM 3#2 (encodeUnary64Ext op) src.lo]
  | .aluIdxMR64 op addr src => [packRex true src.hi addr.idx.hi addr.base.hi, encodeRmwAluOp op] ++ encodeSibDispTail src.lo addr
  | .cmpRipRM reg disp => [packRex true reg.hi false false, 0x3B, packModRM 0#2 reg.lo 5#3] ++ encodeU32LE disp
  | .cmpRipMR disp reg => [packRex true reg.hi false false, 0x39, packModRM 0#2 reg.lo 5#3] ++ encodeU32LE disp
  | .cmpMI64_i8 addr imm => [packRex true false false addr.base.hi, 0x83] ++ encodeBaseDispTail 7#3 addr ++ [encodeU8 imm]
  | .cmpMI64_i32 addr imm => [packRex true false false addr.base.hi, 0x81] ++ encodeBaseDispTail 7#3 addr ++ encodeU32LE imm
  | .cmpMI32_i8 addr imm => (if addr.base.hi then [0x41] else []) ++ [0x83] ++ encodeBaseDispTail 7#3 addr ++ [encodeU8 imm]
  | .cmpMI32_i32 addr imm => (if addr.base.hi then [0x41] else []) ++ [0x81] ++ encodeBaseDispTail 7#3 addr ++ encodeU32LE imm
  | .cmpMI16_i8 addr imm => [0x66] ++ (if addr.base.hi then [0x41] else []) ++ [0x83] ++ encodeBaseDispTail 7#3 addr ++ [encodeU8 imm]
  | .cmpMI16_i16 addr imm => [0x66] ++ (if addr.base.hi then [0x41] else []) ++ [0x81] ++ encodeBaseDispTail 7#3 addr ++ encodeU16LE imm
  | .cmpMI8 addr imm => (if addr.base.hi then [0x41] else []) ++ [0x80] ++ encodeBaseDispTail 7#3 addr ++ [encodeU8 imm]
  | .aluRR32 op dst src => optRexW0 src.hi false dst.hi ++ [encodeAlu32RROp op, packModRM 3#2 src.lo dst.lo]
  | .addRI32_i8 dst imm => (if dst.hi then [0x41] else []) ++ [0x83, packModRM 3#2 0#3 dst.lo, encodeU8 imm]
  | .addRI32_i32 dst imm =>
    if dst.val == 0 then [0x05] ++ encodeU32LE imm
    else (if dst.hi then [0x41] else []) ++ [0x81, packModRM 3#2 0#3 dst.lo] ++ encodeU32LE imm
  | .andRI32_i8 dst imm => [0x83, packModRM 3#2 4#3 dst.lo, encodeU8 imm]
  | .andRI32_i32 dst imm =>
    if dst.val == 0 then [0x25] ++ encodeU32LE imm
    else [0x81, packModRM 3#2 4#3 dst.lo] ++ encodeU32LE imm
  | .imulRR32 dst src => optRexW0 dst.hi false src.hi ++ [0x0F, 0xAF, packModRM 3#2 dst.lo src.lo]
  | .imulRRI32_i8 dst src imm => optRexW0 dst.hi false src.hi ++ [0x6B, packModRM 3#2 dst.lo src.lo, encodeU8 imm]
  | .imulRRI32_i32 dst src imm => optRexW0 dst.hi false src.hi ++ [0x69, packModRM 3#2 dst.lo src.lo] ++ encodeU32LE imm
  | .div32 src => (if src.hi then [0x41] else []) ++ [0xF7, packModRM 3#2 6#3 src.lo]
  | .shiftRI32_1 op dst => (if dst.hi then [0x41] else []) ++ [0xD1, packModRM 3#2 (encodeShift32Ext op) dst.lo]
  | .shiftRI32_imm op dst cnt => (if dst.hi then [0x41] else []) ++ [0xC1, packModRM 3#2 (encodeShift32Ext op) dst.lo, encodeU8 cnt]
  | .shiftRI64_1 op dst => [packRex true false false dst.hi, 0xD1, packModRM 3#2 (encodeShiftExt op) dst.lo]
  | .shiftRI64_imm op dst cnt => [packRex true false false dst.hi, 0xC1, packModRM 3#2 (encodeShiftExt op) dst.lo, encodeU8 cnt]
  | .shiftCL64 op dst => [packRex true false false dst.hi, 0xD3, packModRM 3#2 (encodeShiftExt op) dst.lo]
  | .rorRI32 dst cnt => (if dst.hi then [0x41] else []) ++ [0xC1, packModRM 3#2 1#3 dst.lo, encodeU8 cnt]
  | .rorRI64 dst cnt => [packRex true false false dst.hi, 0xC1, packModRM 3#2 1#3 dst.lo, encodeU8 cnt]
  | .bswap32 dst => (if dst.hi then [0x41] else []) ++ [0x0F, UInt8.ofNat (0xC8 + dst.lo.toNat)]
  | .bswap64 dst => [packRex true false false dst.hi, 0x0F, UInt8.ofNat (0xC8 + dst.lo.toNat)]
  | .popcnt64 dst src => [0xF3, packRex true dst.hi false src.hi, 0x0F, 0xB8, packModRM 3#2 dst.lo src.lo]
  | .bsf64 dst src => [packRex true dst.hi false src.hi, 0x0F, 0xBC, packModRM 3#2 dst.lo src.lo]
  | .bsr64 dst src => [packRex true dst.hi false src.hi, 0x0F, 0xBD, packModRM 3#2 dst.lo src.lo]
  | .tzcnt64 dst src => [0xF3, packRex true dst.hi false src.hi, 0x0F, 0xBC, packModRM 3#2 dst.lo src.lo]
  | .btRR64 base bit => [packRex true bit.hi false base.hi, 0x0F, 0xA3, packModRM 3#2 bit.lo base.lo]
  | .btRI64 base imm => [packRex true false false base.hi, 0x0F, 0xBA, packModRM 3#2 4#3 base.lo, encodeU8 imm]
  | .bmi2Shift64 op dst src cnt =>
    let pp : Nat := match op with | .shlx => 1 | .sarx => 2 | .shrx => 3
    let b1 : UInt8 := UInt8.ofNat ((if dst.hi then 0 else 128) + 64 + (if src.hi then 0 else 32) + 2)
    let b2 : UInt8 := UInt8.ofNat (128 + (15 - cnt.val) * 8 + pp)
    [0xC4, b1, b2, 0xF7, packModRM 3#2 dst.lo src.lo]
  | .jccRel8 cc rel => [UInt8.ofNat (0x70 + cc.val), encodeU8 rel]
  | .jccRel32 cc rel => [0x0F, UInt8.ofNat (0x80 + cc.val)] ++ encodeU32LE rel
  | .jmpRel8 rel => [0xEB, encodeU8 rel]
  | .jmpRel32 rel => [0xE9] ++ encodeU32LE rel
  | .callRel32 rel => [0xE8] ++ encodeU32LE rel
  | .ret => [0xC3]
  | .leave => [0xC9]
  | .callReg target => (if target.hi then [0x41] else []) ++ [0xFF, packModRM 3#2 2#3 target.lo]
  | .jmpReg target => (if target.hi then [0x41] else []) ++ [0xFF, packModRM 3#2 4#3 target.lo]
  | .pause => [0xF3, 0x90]
  | .cmovcc64 cc dst src => [packRex true dst.hi false src.hi, 0x0F, UInt8.ofNat (0x40 + cc.val), packModRM 3#2 dst.lo src.lo]
  | .setcc cc dst =>
    let opc2 := UInt8.ofNat (0x90 + cc.val)
    if dst.val ≤ 3 then [0x0F, opc2, packModRM 3#2 0#3 dst.lo]
    else if dst.val ≤ 7 then [0x40, 0x0F, opc2, packModRM 3#2 0#3 dst.lo]
    else [0x41, 0x0F, opc2, packModRM 3#2 0#3 dst.lo]
  | .pushReg src => (if src.hi then [0x41] else []) ++ [UInt8.ofNat (0x50 + src.lo.toNat)]
  | .popReg dst => (if dst.hi then [0x41] else []) ++ [UInt8.ofNat (0x58 + dst.lo.toNat)]
  | .pushImm8 imm => [0x6A, encodeU8 imm]
  | .pushImm32 imm => [0x68] ++ encodeU32LE imm
  | .gsLoad64 dst off => [0x65, packRex true dst.hi false false, 0x8B, packModRM 0#2 dst.lo 4#3, 0x25] ++ encodeU32LE off
  | .gsStore64 off src => [0x65, packRex true src.hi false false, 0x89, packModRM 0#2 src.lo 4#3, 0x25] ++ encodeU32LE off
  | .gsStoreImm64 off imm => [0x65, 0x48, 0xC7, 0x04, 0x25] ++ encodeU32LE off ++ encodeU32LE imm
  | .gsCmpStk off => [0x65, 0x48, 0x3B, 0x24, 0x25] ++ encodeU32LE off
  | .nop k => encodeNop k

def encodeInst (ins : X64Inst) : Option (List UInt8) :=
  if ins.wfInst then some (encodeInstRaw ins) else none

/-! ### 5. Fast Single-Step Reduction Lemmas -/

private theorem encodeU8_toNat (v : BitVec 8) : (encodeU8 v).toNat = v.toNat := rfl

private theorem ofNat_encodeU8 (v : BitVec 8) : BitVec.ofNat 8 (encodeU8 v).toNat = v := by
  apply BitVec.eq_of_toNat_eq; simp [encodeU8_toNat]

private theorem encodeU8_ofNat (b : UInt8) : encodeU8 (BitVec.ofNat 8 b.toNat) = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp [encodeU8]

private theorem rexW1_decode (r x b : Bool) (rest : List UInt8) :
    decodeBytes (packRex true r x b :: rest) =
      decodeRexW1 { w := true, r := r, x := x, b := b } rest := by
  cases r <;> cases x <;> cases b <;> rfl

private theorem rexW0_decode (r x b : Bool) (rest : List UInt8) :
    decodeBytes (packRex false r x b :: rest) =
      decodeRexW0 { w := false, r := r, x := x, b := b } rest := by
  cases r <;> cases x <;> cases b <;> rfl

private theorem bv3_cases (P : BitVec 3 → Prop)
    (h0 : P 0#3) (h1 : P 1#3) (h2 : P 2#3) (h3 : P 3#3)
    (h4 : P 4#3) (h5 : P 5#3) (h6 : P 6#3) (h7 : P 7#3) (x : BitVec 3) : P x := by
  have hx : x.toNat < 8 := x.isLt
  have hEq : x = BitVec.ofNat 3 x.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hEq]
  match h : x.toNat with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | _ + 8 => omega

private theorem fin16_cases (P : Fin 16 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩)
    (h8 : P ⟨8, by decide⟩) (h9 : P ⟨9, by decide⟩) (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩)
    (h12 : P ⟨12, by decide⟩) (h13 : P ⟨13, by decide⟩) (h14 : P ⟨14, by decide⟩) (h15 : P ⟨15, by decide⟩)
    (x : Fin 16) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | _ + 16 => omega

private theorem decodeBytes_pushLo (lo : BitVec 3) (tail : List UInt8) :
    decodeBytes (UInt8.ofNat (0x50 + lo.toNat) :: tail) = some (.pushReg (Reg64.ofHiLo false lo), 1) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeBytes_popLo (lo : BitVec 3) (tail : List UInt8) :
    decodeBytes (UInt8.ofNat (0x58 + lo.toNat) :: tail) = some (.popReg (Reg64.ofHiLo false lo), 1) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeBytes_movImm32Lo (lo : BitVec 3) (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeBytes (UInt8.ofNat (0xB8 + lo.toNat) :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.movImm32Z (Reg64.ofHiLo false lo) (decodeU32LE b0 b1 b2 b3), 5) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeBytes_jcc8 (cc : CondCode) (r0 : UInt8) (tail : List UInt8) :
    decodeBytes (UInt8.ofNat (0x70 + cc.val) :: r0 :: tail) =
      some (.jccRel8 cc (BitVec.ofNat 8 r0.toNat), 2) := by
  revert cc; apply fin16_cases <;> rfl

private theorem decode0FNoRex_jcc32 (cc : CondCode) (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decode0FNoRex (UInt8.ofNat (0x80 + cc.val) :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.jccRel32 cc (decodeU32LE b0 b1 b2 b3), 6) := by
  revert cc; apply fin16_cases <;> rfl

private theorem decode0FNoRex_setcc (cc : CondCode) (rm : BitVec 3) (hLe : rm.toNat ≤ 3) (tail : List UInt8) :
    decode0FNoRex (UInt8.ofNat (0x90 + cc.val) :: packModRM 3#2 0#3 rm :: tail) =
      some (.setcc cc (Reg64.ofHiLo false rm), 3) := by
  revert cc rm
  intro cc rm hLe
  revert rm
  apply bv3_cases
  iterate 4
    . intro _; revert cc; apply fin16_cases <;> rfl
  iterate 4
    . intro h; simp at h

private theorem decode0FNoRex_bswap32 (lo : BitVec 3) (tail : List UInt8) :
    decode0FNoRex (UInt8.ofNat (0xC8 + lo.toNat) :: tail) = some (.bswap32 (Reg64.ofHiLo false lo), 2) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeRexW0_pushHi (lo : BitVec 3) (tail : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (UInt8.ofNat (0x50 + lo.toNat) :: tail) =
      some (.pushReg (Reg64.ofHiLo true lo), 2) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeRexW0_popHi (lo : BitVec 3) (tail : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (UInt8.ofNat (0x58 + lo.toNat) :: tail) =
      some (.popReg (Reg64.ofHiLo true lo), 2) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeRexW0_movImm32Hi (lo : BitVec 3) (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (UInt8.ofNat (0xB8 + lo.toNat) :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.movImm32Z (Reg64.ofHiLo true lo) (decodeU32LE b0 b1 b2 b3), 6) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeRexW0_0F_bswap32 (lo : BitVec 3) (tail : List UInt8) :
    decodeRexW0_0F { w := false, r := false, x := false, b := true } (UInt8.ofNat (0xC8 + lo.toNat) :: tail) =
      some (.bswap32 (Reg64.ofHiLo true lo), 3) := by
  revert lo; apply bv3_cases <;> rfl

private theorem decodeRexW0_0F_setcc (cc : CondCode) (b : Bool) (rm : BitVec 3)
    (hGe : (Reg64.ofHiLo b rm).val ≥ 4) (tail : List UInt8) :
    decodeRexW0_0F { w := false, r := false, x := false, b := b }
      (UInt8.ofNat (0x90 + cc.val) :: packModRM 3#2 0#3 rm :: tail) =
      some (.setcc cc (Reg64.ofHiLo b rm), 4) := by
  cases b
  · revert rm
    apply bv3_cases
    · intro h; simp [Reg64.ofHiLo] at h
    · intro h; simp [Reg64.ofHiLo] at h
    · intro h; simp [Reg64.ofHiLo] at h
    · intro h; exfalso; have : (Reg64.ofHiLo false 3#3).val = 3 := rfl; omega
    iterate 4
      . intro _; revert cc; apply fin16_cases <;> rfl
  · revert rm
    apply bv3_cases <;> (intro _; revert cc; apply fin16_cases <;> rfl)

private theorem decodeRexW1_movImm64 (b : Bool) (lo : BitVec 3) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (tail : List UInt8) :
    decodeRexW1 { w := true, r := false, x := false, b := b }
      (UInt8.ofNat (0xB8 + lo.toNat) :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail) =
      some (.movImm64 (Reg64.ofHiLo b lo) (decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7), 10) := by
  cases b <;> (revert lo; apply bv3_cases <;> rfl)

private theorem decodeRexW1_0F_cmov (cc : CondCode) (r b : Bool) (rl bl : BitVec 3) (tail : List UInt8) :
    decodeRexW1_0F { w := true, r := r, x := false, b := b }
      (UInt8.ofNat (0x40 + cc.val) :: packModRM 3#2 rl bl :: tail) =
      some (.cmovcc64 cc (Reg64.ofHiLo r rl) (Reg64.ofHiLo b bl), 4) := by
  have hMod := unpackModRM_packModRM 3#2 rl bl
  revert cc
  apply fin16_cases <;> (
    rw [show decodeRexW1_0F { w := true, r := r, x := false, b := b } _ =
      (if (unpackModRM (packModRM 3#2 rl bl)).mod == 3#2 then
        some (.cmovcc64 _ (Reg64.ofHiLo r (unpackModRM (packModRM 3#2 rl bl)).reg)
                         (Reg64.ofHiLo b (unpackModRM (packModRM 3#2 rl bl)).rm), 4)
      else none) from rfl]
    simp [hMod])

private theorem decodeRexW1_0F_bswap64 (b : Bool) (lo : BitVec 3) (tail : List UInt8) :
    decodeRexW1_0F { w := true, r := false, x := false, b := b }
      (UInt8.ofNat (0xC8 + lo.toNat) :: tail) =
      some (.bswap64 (Reg64.ofHiLo b lo), 3) := by
  cases b <;> (revert lo; apply bv3_cases <;> rfl)

private theorem decodeBaseDispTail_head_info (regLo : BitVec 3) (a : BaseDisp) (tail : List UInt8) :
    ∃ m r, encodeBaseDispTail regLo a ++ tail = m :: r ∧
      ((unpackModRM m).mod == 3#2) = false ∧
      ((unpackModRM m).mod == 0#2 && (unpackModRM m).rm == 5#3) = false := by
  unfold encodeBaseDispTail encodeDispCanon
  dsimp only
  by_cases h0 : (a.disp == 0#32 && a.base.lo != 5#3) = true
  · simp only [h0, ↓reduceIte]
    have hNe5 : (a.base.lo == 5#3) = false := by
      simp only [Bool.and_eq_true, bne_iff_ne] at h0
      cases hc : (a.base.lo == 5#3)
      · rfl
      · exact absurd (by simpa using hc) h0.2
    by_cases h4 : (a.base.lo == 4#3) = true
    · simp only [h4, ↓reduceIte]
      exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩
    · simp only [h4]
      exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM, hNe5]⟩
  · simp only [h0]
    by_cases h8 : X64Inst.i8Fits32 a.disp = true
    · simp only [h8, ↓reduceIte]
      by_cases h4 : (a.base.lo == 4#3) = true
      · simp only [h4, ↓reduceIte]
        exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩
      · simp only [h4]
        exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩
    · simp only [h8]
      by_cases h4 : (a.base.lo == 4#3) = true
      · simp only [h4, ↓reduceIte]
        exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩
      · simp only [h4]
        exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩

private theorem decodeSibDispTail_head_info (regLo : BitVec 3) (a : SibDisp) (tail : List UInt8) :
    ∃ m r, encodeSibDispTail regLo a ++ tail = m :: r ∧
      ((unpackModRM m).mod == 3#2) = false ∧
      ((unpackModRM m).mod == 0#2 && (unpackModRM m).rm == 5#3) = false := by
  unfold encodeSibDispTail encodeDispCanon
  dsimp only
  by_cases h0 : (a.disp == 0#32 && a.base.lo != 5#3) = true
  · simp only [h0, ↓reduceIte]
    exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩
  · simp only [h0]
    by_cases h8 : X64Inst.i8Fits32 a.disp = true
    · simp only [h8, ↓reduceIte]
      exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩
    · simp only [h8]
      exact ⟨_, _, rfl, by simp [unpackModRM_packModRM], by simp [unpackModRM_packModRM]⟩

private theorem decodeBytes_nop (k : Fin 10) (tail : List UInt8) :
    decodeBytes (encodeNop k ++ tail) = some (.nop k, (encodeNop k).length) := by
  rcases k with ⟨v, hv⟩
  match v with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | _ + 10 => omega

private theorem decode66_rexW0_mem (r b : Bool) (tail : List UInt8) (hRB : r || b = true) :
    decode66 (packRex false r false b :: tail) = decode66Body true { w := false, r := r, x := false, b := b } 2 tail := by
  cases r <;> cases b <;> simp_all <;> rfl

private theorem decodeVexC4_bmi2_aux (op : Bmi2ShiftOp) (dh sh : Bool) (dl sl : BitVec 3) (cnt : Reg64) (tail : List UInt8) :
    let pp : Nat := match op with | .shlx => 1 | .sarx => 2 | .shrx => 3
    let b1 : UInt8 := UInt8.ofNat ((if dh then 0 else 128) + 64 + (if sh then 0 else 32) + 2)
    let b2 : UInt8 := UInt8.ofNat (128 + (15 - cnt.val) * 8 + pp)
    decodeVexC4 (b1 :: b2 :: 0xF7 :: packModRM 3#2 dl sl :: tail) =
      some (.bmi2Shift64 op (Reg64.ofHiLo dh dl) (Reg64.ofHiLo sh sl) cnt, 5) := by
  have hCnt : cnt.val < 16 := cnt.isLt
  have hMod := unpackModRM_packModRM 3#2 dl sl
  let pp : Nat := match op with | .shlx => 1 | .sarx => 2 | .shrx => 3
  have hPp : pp = 1 ∨ pp = 2 ∨ pp = 3 := by cases op <;> simp [pp]
  have hMod256 : (128 + (15 - cnt.val) * 8 + pp) % 256 = 128 + (15 - cnt.val) * 8 + pp :=
    Nat.mod_eq_of_lt (by omega)
  have e1 : (128 + (15 - cnt.val) * 8 + pp) / 128 % 2 = 1 := by omega
  have e2 : (128 + (15 - cnt.val) * 8 + pp) / 4 % 2 = 0 := by omega
  have e3 : 15 - (128 + (15 - cnt.val) * 8 + pp) / 8 % 16 = cnt.val := by omega
  have e4 : (128 + (15 - cnt.val) * 8 + pp) % 4 = pp := by omega
  cases op <;> (
    dsimp only [pp] at hMod256 e1 e2 e3 e4
    cases dh <;> cases sh <;> simp [decodeVexC4, hMod, hMod256, e1, e2, e3, e4])

private theorem decodeVexC4_bmi2 (op : Bmi2ShiftOp) (dst src cnt : Reg64) (tail : List UInt8) :
    let pp : Nat := match op with | .shlx => 1 | .sarx => 2 | .shrx => 3
    let b1 : UInt8 := UInt8.ofNat ((if dst.hi then 0 else 128) + 64 + (if src.hi then 0 else 32) + 2)
    let b2 : UInt8 := UInt8.ofNat (128 + (15 - cnt.val) * 8 + pp)
    decodeVexC4 (b1 :: b2 :: 0xF7 :: packModRM 3#2 dst.lo src.lo :: tail) =
      some (.bmi2Shift64 op dst src cnt, 5) := by
  have h := decodeVexC4_bmi2_aux op dst.hi src.hi dst.lo src.lo cnt tail
  rwa [Reg64.ofHiLo_hi_lo, Reg64.ofHiLo_hi_lo] at h

/-! ### 6. Fast Lazy-WHNF (`rfl`) Opcode Projection Lemmas -/

private theorem dB_0F (t : List UInt8) : decodeBytes (0x0F :: t) = decode0FNoRex t := rfl
private theorem dB_65 (t : List UInt8) : decodeBytes (0x65 :: t) = decodeGS t := rfl
private theorem dB_66 (t : List UInt8) : decodeBytes (0x66 :: t) = decode66 t := rfl
private theorem dB_F3 (t : List UInt8) : decodeBytes (0xF3 :: t) = decodeF3 t := rfl
private theorem dB_C4 (t : List UInt8) : decodeBytes (0xC4 :: t) = decodeVexC4 t := rfl

private theorem dNR_89 (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (0x89 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then some (.movRR32 (Reg64.ofHiLo false m.rm) (Reg64.ofHiLo false m.reg), 2)
      else match decodeMemTail false false (mrmB :: t) with
        | some (regLo, .baseDisp a, mLen, _) => some (.movMR32 a (Reg64.ofHiLo false regLo), 1 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBStore32 a (Reg64.ofHiLo false regLo), 1 + mLen)
        | none => none := rfl

private theorem dNR_89_rr (mrmB : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeBytes (0x89 :: mrmB :: t) =
      some (.movRR32 (Reg64.ofHiLo false (unpackModRM mrmB).rm) (Reg64.ofHiLo false (unpackModRM mrmB).reg), 2) := by
  rw [dNR_89]; simp only [hm, beq_self_eq_true, ↓reduceIte]

private theorem dNR_89_mem (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeBytes (0x89 :: mrmB :: t) =
      match decodeMemTail false false (mrmB :: t) with
      | some (regLo, .baseDisp a, mLen, _) => some (.movMR32 a (Reg64.ofHiLo false regLo), 1 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBStore32 a (Reg64.ofHiLo false regLo), 1 + mLen)
      | none => none := by
  rw [dNR_89]; simp only [hm, Bool.false_eq_true, ↓reduceIte]

private theorem dNR_8B (t : List UInt8) :
    decodeBytes (0x8B :: t) =
      match decodeMemTail false false t with
      | some (regLo, .baseDisp a, mLen, _) => some (.movRM32 (Reg64.ofHiLo false regLo) a, 1 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBLoad32 (Reg64.ofHiLo false regLo) a, 1 + mLen)
      | none => none := rfl

private theorem dNR_8D (t : List UInt8) :
    decodeBytes (0x8D :: t) =
      match decodeMemTail false false t with
      | some (regLo, .baseDisp a, mLen, _) => some (.leaRM32 (Reg64.ofHiLo false regLo) a, 1 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.leaSIB32 (Reg64.ofHiLo false regLo) a, 1 + mLen)
      | none => none := rfl

private theorem dNR_80 (t : List UInt8) :
    decodeBytes (0x80 :: t) =
      match decodeMemTail false false t with
      | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI8 a (BitVec.ofNat 8 i0.toNat), 1 + mLen + 1)
      | _ => none := rfl

private theorem dNR_83 (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (0x83 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        match t with
        | i0 :: _ =>
          if m.reg == 0#3 then some (.addRI32_i8 (Reg64.ofHiLo false m.rm) (BitVec.ofNat 8 i0.toNat), 3)
          else if m.reg == 4#3 && i0.toNat ≤ 127 then some (.andRI32_i8 (Reg64.ofHiLo false m.rm) (BitVec.ofNat 8 i0.toNat), 3)
          else none
        | _ => none
      else match decodeMemTail false false (mrmB :: t) with
        | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI32_i8 a (BitVec.ofNat 8 i0.toNat), 1 + mLen + 1)
        | _ => none := rfl

private theorem dNR_83_mem (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeBytes (0x83 :: mrmB :: t) =
      match decodeMemTail false false (mrmB :: t) with
      | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI32_i8 a (BitVec.ofNat 8 i0.toNat), 1 + mLen + 1)
      | _ => none := by
  rw [dNR_83]; simp only [hm, Bool.false_eq_true, ↓reduceIte]

private theorem dNR_83_rr (mrmB i0 : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeBytes (0x83 :: mrmB :: i0 :: t) =
      if (unpackModRM mrmB).reg == 0#3 then some (.addRI32_i8 (Reg64.ofHiLo false (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 3)
      else if (unpackModRM mrmB).reg == 4#3 && i0.toNat ≤ 127 then some (.andRI32_i8 (Reg64.ofHiLo false (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 3)
      else none := by
  rw [dNR_83]; simp only [hm, beq_self_eq_true, ↓reduceIte]

private theorem dNR_81 (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (0x81 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        match t with
        | i0 :: i1 :: i2 :: i3 :: _ =>
          let imm := decodeU32LE i0 i1 i2 i3
          if m.rm == 0#3 || X64Inst.i8Fits32 imm then none
          else if m.reg == 0#3 then some (.addRI32_i32 (Reg64.ofHiLo false m.rm) imm, 6)
          else if m.reg == 4#3 && X64Inst.lt2p31 imm then some (.andRI32_i32 (Reg64.ofHiLo false m.rm) imm, 6)
          else none
        | _ => none
      else match decodeMemTail false false (mrmB :: t) with
        | some (7#3, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: _) =>
          let imm := decodeU32LE i0 i1 i2 i3
          if X64Inst.i8Fits32 imm then none else some (.cmpMI32_i32 a imm, 1 + mLen + 4)
        | _ => none := rfl

private theorem dNR_81_mem (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeBytes (0x81 :: mrmB :: t) =
      match decodeMemTail false false (mrmB :: t) with
      | some (7#3, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: _) =>
        let imm := decodeU32LE i0 i1 i2 i3
        if X64Inst.i8Fits32 imm then none else some (.cmpMI32_i32 a imm, 1 + mLen + 4)
      | _ => none := by
  rw [dNR_81]; simp only [hm, Bool.false_eq_true, ↓reduceIte]

private theorem dNR_81_rr (mrmB i0 i1 i2 i3 : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeBytes (0x81 :: mrmB :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3
      if (unpackModRM mrmB).rm == 0#3 || X64Inst.i8Fits32 imm then none
      else if (unpackModRM mrmB).reg == 0#3 then some (.addRI32_i32 (Reg64.ofHiLo false (unpackModRM mrmB).rm) imm, 6)
      else if (unpackModRM mrmB).reg == 4#3 && X64Inst.lt2p31 imm then some (.andRI32_i32 (Reg64.ofHiLo false (unpackModRM mrmB).rm) imm, 6)
      else none := by
  rw [dNR_81]; simp only [hm, beq_self_eq_true, ↓reduceIte]

private theorem dNR_05 (i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeBytes (0x05 :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3
      if X64Inst.i8Fits32 imm then none else some (.addRI32_i32 Reg64.rax imm, 5) := rfl

private theorem dNR_25 (i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeBytes (0x25 :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3
      if X64Inst.i8Fits32 imm || !X64Inst.lt2p31 imm then none else some (.andRI32_i32 Reg64.rax imm, 5) := rfl

private theorem dNR_alu32_raw (op : Alu32RROp) (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (encodeAlu32RROp op :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        some (.aluRR32 op (Reg64.ofHiLo false (unpackModRM mrmB).rm) (Reg64.ofHiLo false (unpackModRM mrmB).reg), 2)
      else none := by
  cases op <;> rfl

private theorem dNR_alu32 (op : Alu32RROp) (mrmB : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeBytes (encodeAlu32RROp op :: mrmB :: t) =
      some (.aluRR32 op (Reg64.ofHiLo false (unpackModRM mrmB).rm) (Reg64.ofHiLo false (unpackModRM mrmB).reg), 2) := by
  rw [dNR_alu32_raw]; simp only [hm, beq_self_eq_true, ↓reduceIte]

private theorem dNR_6B (mrmB i0 : UInt8) (t : List UInt8) :
    decodeBytes (0x6B :: mrmB :: i0 :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        some (.imulRRI32_i8 (Reg64.ofHiLo false (unpackModRM mrmB).reg) (Reg64.ofHiLo false (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 3)
      else none := rfl

private theorem dNR_69 (mrmB i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeBytes (0x69 :: mrmB :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3
      if (unpackModRM mrmB).mod == 3#2 && !X64Inst.i8Fits32 imm then
        some (.imulRRI32_i32 (Reg64.ofHiLo false (unpackModRM mrmB).reg) (Reg64.ofHiLo false (unpackModRM mrmB).rm) imm, 6)
      else none := rfl

private theorem dNR_F7 (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (0xF7 :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 && (unpackModRM mrmB).reg == 6#3 then
        some (.div32 (Reg64.ofHiLo false (unpackModRM mrmB).rm), 2)
      else none := rfl

private theorem dNR_D1 (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (0xD1 :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        match decodeShift32Ext? (unpackModRM mrmB).reg with
        | some op => some (.shiftRI32_1 op (Reg64.ofHiLo false (unpackModRM mrmB).rm), 2)
        | none => none
      else none := rfl

private theorem dNR_C1 (mrmB c0 : UInt8) (t : List UInt8) :
    decodeBytes (0xC1 :: mrmB :: c0 :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        if (unpackModRM mrmB).reg == 1#3 && c0.toNat ≤ 31 then
          some (.rorRI32 (Reg64.ofHiLo false (unpackModRM mrmB).rm) (BitVec.ofNat 8 c0.toNat), 3)
        else match decodeShift32Ext? (unpackModRM mrmB).reg with
          | some op => if 2 ≤ c0.toNat && c0.toNat ≤ 31 then some (.shiftRI32_imm op (Reg64.ofHiLo false (unpackModRM mrmB).rm) (BitVec.ofNat 8 c0.toNat), 3) else none
          | none => none
      else none := rfl

private theorem dNR_FF (mrmB : UInt8) (t : List UInt8) :
    decodeBytes (0xFF :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        if (unpackModRM mrmB).reg == 2#3 then some (.callReg (Reg64.ofHiLo false (unpackModRM mrmB).rm), 2)
        else if (unpackModRM mrmB).reg == 4#3 then some (.jmpReg (Reg64.ofHiLo false (unpackModRM mrmB).rm), 2)
        else none
      else none := rfl

private theorem dNR_EB (r0 : UInt8) (t : List UInt8) :
    decodeBytes (0xEB :: r0 :: t) = some (.jmpRel8 (BitVec.ofNat 8 r0.toNat), 2) := rfl
private theorem dNR_E9 (r0 r1 r2 r3 : UInt8) (t : List UInt8) :
    decodeBytes (0xE9 :: r0 :: r1 :: r2 :: r3 :: t) = some (.jmpRel32 (decodeU32LE r0 r1 r2 r3), 5) := rfl
private theorem dNR_E8 (r0 r1 r2 r3 : UInt8) (t : List UInt8) :
    decodeBytes (0xE8 :: r0 :: r1 :: r2 :: r3 :: t) = some (.callRel32 (decodeU32LE r0 r1 r2 r3), 5) := rfl
private theorem dNR_6A (i0 : UInt8) (t : List UInt8) :
    decodeBytes (0x6A :: i0 :: t) = some (.pushImm8 (BitVec.ofNat 8 i0.toNat), 2) := rfl
private theorem dNR_68 (i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeBytes (0x68 :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3; if X64Inst.i8Fits32 imm then none else some (.pushImm32 imm, 5) := rfl
private theorem dNR_A8 (i0 : UInt8) (t : List UInt8) :
    decodeBytes (0xA8 :: i0 :: t) = if i0.toNat ≤ 127 then some (.testRI8 Reg64.rax (BitVec.ofNat 8 i0.toNat), 2) else none := rfl
private theorem dNR_F6 (mrmB i0 : UInt8) (t : List UInt8) :
    decodeBytes (0xF6 :: mrmB :: i0 :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 && m.reg == 0#3 && 1 ≤ m.rm.toNat && m.rm.toNat ≤ 3 && i0.toNat ≤ 127 then
        some (.testRI8 (Reg64.ofHiLo false m.rm) (BitVec.ofNat 8 i0.toNat), 3)
      else none := rfl

private theorem d0F_AF (mrmB : UInt8) (t : List UInt8) :
    decode0FNoRex (0xAF :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then some (.imulRR32 (Reg64.ofHiLo false (unpackModRM mrmB).reg) (Reg64.ofHiLo false (unpackModRM mrmB).rm), 3) else none := rfl
private theorem d0F_B6 (mrmB : UInt8) (t : List UInt8) :
    decode0FNoRex (0xB6 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        if m.reg == m.rm && m.rm.toNat ≤ 3 then some (.movZX_RB (Reg64.ofHiLo false m.rm), 3) else none
      else match decodeMemTail false false (mrmB :: t) with
        | some (regLo, .baseDisp a, mLen, _) => some (.movZX8RM32 (Reg64.ofHiLo false regLo) a, 2 + mLen)
        | _ => none := rfl
private theorem d0F_B6_mem (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decode0FNoRex (0xB6 :: mrmB :: t) =
      match decodeMemTail false false (mrmB :: t) with
      | some (regLo, .baseDisp a, mLen, _) => some (.movZX8RM32 (Reg64.ofHiLo false regLo) a, 2 + mLen)
      | _ => none := by
  rw [d0F_B6]; simp only [hm, Bool.false_eq_true, ↓reduceIte]
private theorem d0F_B7 (t : List UInt8) :
    decode0FNoRex (0xB7 :: t) =
      match decodeMemTail false false t with
      | some (regLo, .baseDisp a, mLen, _) => some (.movZX16RM32 (Reg64.ofHiLo false regLo) a, 2 + mLen)
      | _ => none := rfl

private theorem dW0_0F (rx : Rex) (t : List UInt8) : decodeRexW0 rx (0x0F :: t) = decodeRexW0_0F rx t := rfl
private theorem dW0_88 (rx : Rex) (t : List UInt8) :
    decodeRexW0 rx (0x88 :: t) =
      match decodeMemTail rx.x rx.b t with
      | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movMR8 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBStore8 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
      | none => none := rfl
private theorem dW0_F6 (rx : Rex) (mrmB i0 : UInt8) (t : List UInt8) :
    decodeRexW0 rx (0xF6 :: mrmB :: i0 :: t) =
      if rx.r || rx.x then none
      else let m := unpackModRM mrmB; let dst := Reg64.ofHiLo rx.b m.rm
        if m.mod == 3#2 && m.reg == 0#3 && dst.val ≥ 4 && i0.toNat ≤ 127 then
          some (.testRI8 dst (BitVec.ofNat 8 i0.toNat), 4)
        else none := rfl
private theorem dW0_80 (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x80 :: t) =
      match decodeMemTail false true t with
      | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI8 a (BitVec.ofNat 8 i0.toNat), 2 + mLen + 1)
      | _ => none := rfl
private theorem dW0_83 (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x83 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        match t with
        | i0 :: _ => if m.reg == 0#3 then some (.addRI32_i8 (Reg64.ofHiLo true m.rm) (BitVec.ofNat 8 i0.toNat), 4) else none
        | _ => none
      else match decodeMemTail false true (mrmB :: t) with
        | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI32_i8 a (BitVec.ofNat 8 i0.toNat), 2 + mLen + 1)
        | _ => none := rfl
private theorem dW0_83_mem (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x83 :: mrmB :: t) =
      match decodeMemTail false true (mrmB :: t) with
      | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI32_i8 a (BitVec.ofNat 8 i0.toNat), 2 + mLen + 1)
      | _ => none := by
  rw [dW0_83]; simp only [hm, Bool.false_eq_true, ↓reduceIte]
private theorem dW0_83_rr (mrmB i0 : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x83 :: mrmB :: i0 :: t) =
      if (unpackModRM mrmB).reg == 0#3 then some (.addRI32_i8 (Reg64.ofHiLo true (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 4) else none := by
  rw [dW0_83]; simp only [hm, beq_self_eq_true, ↓reduceIte]
private theorem dW0_81 (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x81 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        match t with
        | i0 :: i1 :: i2 :: i3 :: _ =>
          let imm := decodeU32LE i0 i1 i2 i3
          if m.reg == 0#3 && !X64Inst.i8Fits32 imm then some (.addRI32_i32 (Reg64.ofHiLo true m.rm) imm, 7) else none
        | _ => none
      else match decodeMemTail false true (mrmB :: t) with
        | some (7#3, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: _) =>
          let imm := decodeU32LE i0 i1 i2 i3; if X64Inst.i8Fits32 imm then none else some (.cmpMI32_i32 a imm, 2 + mLen + 4)
        | _ => none := rfl
private theorem dW0_81_mem (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x81 :: mrmB :: t) =
      match decodeMemTail false true (mrmB :: t) with
      | some (7#3, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: _) =>
        let imm := decodeU32LE i0 i1 i2 i3; if X64Inst.i8Fits32 imm then none else some (.cmpMI32_i32 a imm, 2 + mLen + 4)
      | _ => none := by
  rw [dW0_81]; simp only [hm, Bool.false_eq_true, ↓reduceIte]
private theorem dW0_81_rr (mrmB i0 i1 i2 i3 : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0x81 :: mrmB :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3
      if (unpackModRM mrmB).reg == 0#3 && !X64Inst.i8Fits32 imm then some (.addRI32_i32 (Reg64.ofHiLo true (unpackModRM mrmB).rm) imm, 7) else none := by
  rw [dW0_81]; simp only [hm, beq_self_eq_true, ↓reduceIte]
private theorem dW0_89 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 rx (0x89 :: mrmB :: t) =
      if !(rx.r || rx.x || rx.b) then none
      else let m := unpackModRM mrmB
        if m.mod == 3#2 then if rx.x then none else some (.movRR32 (Reg64.ofHiLo rx.b m.rm) (Reg64.ofHiLo rx.r m.reg), 3)
        else match decodeMemTail rx.x rx.b (mrmB :: t) with
          | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movMR32 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
          | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBStore32 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
          | none => none := rfl
private theorem dW0_89_rr (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (mrmB : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeRexW0 rx (0x89 :: mrmB :: t) =
      if rx.x then none else some (.movRR32 (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg), 3) := by
  rw [dW0_89]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm, beq_self_eq_true]
private theorem dW0_89_mem (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeRexW0 rx (0x89 :: mrmB :: t) =
      match decodeMemTail rx.x rx.b (mrmB :: t) with
      | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movMR32 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBStore32 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
      | none => none := by
  rw [dW0_89]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm]
private theorem dW0_8B_raw (rx : Rex) (t : List UInt8) :
    decodeRexW0 rx (0x8B :: t) =
      if !(rx.r || rx.x || rx.b) then none
      else match decodeMemTail rx.x rx.b t with
        | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movRM32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBLoad32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | none => none := rfl
private theorem dW0_8B (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (t : List UInt8) :
    decodeRexW0 rx (0x8B :: t) =
      match decodeMemTail rx.x rx.b t with
      | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movRM32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBLoad32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
      | none => none := by
  rw [dW0_8B_raw]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
private theorem dW0_8D_raw (rx : Rex) (t : List UInt8) :
    decodeRexW0 rx (0x8D :: t) =
      if !(rx.r || rx.x || rx.b) then none
      else match decodeMemTail rx.x rx.b t with
        | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.leaRM32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => some (.leaSIB32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | none => none := rfl
private theorem dW0_8D (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (t : List UInt8) :
    decodeRexW0 rx (0x8D :: t) =
      match decodeMemTail rx.x rx.b t with
      | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.leaRM32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => some (.leaSIB32 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
      | none => none := by
  rw [dW0_8D_raw]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
private theorem dW0_6B_raw (rx : Rex) (mrmB i0 : UInt8) (t : List UInt8) :
    decodeRexW0 rx (0x6B :: mrmB :: i0 :: t) =
      if !(rx.r || rx.x || rx.b) then none
      else if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then
        some (.imulRRI32_i8 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 4)
      else none := rfl
private theorem dW0_6B (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (mrmB i0 : UInt8) (t : List UInt8) :
    decodeRexW0 rx (0x6B :: mrmB :: i0 :: t) =
      if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then
        some (.imulRRI32_i8 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 4)
      else none := by
  rw [dW0_6B_raw]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
private theorem dW0_69_raw (rx : Rex) (mrmB i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeRexW0 rx (0x69 :: mrmB :: i0 :: i1 :: i2 :: i3 :: t) =
      if !(rx.r || rx.x || rx.b) then none
      else if rx.x then none else
        let imm := decodeU32LE i0 i1 i2 i3
        if (unpackModRM mrmB).mod == 3#2 && !X64Inst.i8Fits32 imm then
          some (.imulRRI32_i32 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) imm, 7)
        else none := rfl
private theorem dW0_69 (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (mrmB i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeRexW0 rx (0x69 :: mrmB :: i0 :: i1 :: i2 :: i3 :: t) =
      if rx.x then none else
        let imm := decodeU32LE i0 i1 i2 i3
        if (unpackModRM mrmB).mod == 3#2 && !X64Inst.i8Fits32 imm then
          some (.imulRRI32_i32 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) imm, 7)
        else none := by
  rw [dW0_69_raw]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
private theorem dW0_alu32_raw (op : Alu32RROp) (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 rx (encodeAlu32RROp op :: mrmB :: t) =
      if !(rx.r || rx.x || rx.b) then none
      else if rx.x then none
      else if (unpackModRM mrmB).mod == 3#2 then
        some (.aluRR32 op (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg), 3)
      else none := by
  cases op <;> rfl
private theorem dW0_alu32 (op : Alu32RROp) (rx : Rex) (hNZ : (rx.r || rx.x || rx.b) = true) (mrmB : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeRexW0 rx (encodeAlu32RROp op :: mrmB :: t) =
      if rx.x then none else some (.aluRR32 op (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg), 3) := by
  rw [dW0_alu32_raw]; simp only [hNZ, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm, beq_self_eq_true]
private theorem dW0_D1 (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0xD1 :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        match decodeShift32Ext? (unpackModRM mrmB).reg with
        | some op => some (.shiftRI32_1 op (Reg64.ofHiLo true (unpackModRM mrmB).rm), 3)
        | none => none
      else none := rfl
private theorem dW0_C1 (mrmB c0 : UInt8) (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0xC1 :: mrmB :: c0 :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        if (unpackModRM mrmB).reg == 1#3 && c0.toNat ≤ 31 then some (.rorRI32 (Reg64.ofHiLo true (unpackModRM mrmB).rm) (BitVec.ofNat 8 c0.toNat), 4)
        else match decodeShift32Ext? (unpackModRM mrmB).reg with
          | some op => if 2 ≤ c0.toNat && c0.toNat ≤ 31 then some (.shiftRI32_imm op (Reg64.ofHiLo true (unpackModRM mrmB).rm) (BitVec.ofNat 8 c0.toNat), 4) else none
          | none => none
      else none := rfl
private theorem dW0_F7 (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0xF7 :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 && (unpackModRM mrmB).reg == 6#3 then some (.div32 (Reg64.ofHiLo true (unpackModRM mrmB).rm), 3) else none := rfl
private theorem dW0_FF (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0 { w := false, r := false, x := false, b := true } (0xFF :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then
        if (unpackModRM mrmB).reg == 2#3 then some (.callReg (Reg64.ofHiLo true (unpackModRM mrmB).rm), 3)
        else if (unpackModRM mrmB).reg == 4#3 then some (.jmpReg (Reg64.ofHiLo true (unpackModRM mrmB).rm), 3)
        else none
      else none := rfl
private theorem dW0_0F_AF (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW0_0F rx (0xAF :: mrmB :: t) =
      if rx.x || !(rx.r || rx.b) then none
      else if (unpackModRM mrmB).mod == 3#2 then some (.imulRR32 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 4) else none := rfl

private theorem dW1_0F (rx : Rex) (t : List UInt8) : decodeRexW1 rx (0x0F :: t) = decodeRexW1_0F rx t := rfl
private theorem dW1_89 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x89 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        if rx.x then none else some (.movRR64 (Reg64.ofHiLo rx.b m.rm) (Reg64.ofHiLo rx.r m.reg), 3)
      else if m.mod == 0#2 && m.rm == 5#3 then
        if rx.x || rx.b then none
        else match t with | d0 :: d1 :: d2 :: d3 :: _ => some (.movRipStore (decodeU32LE d0 d1 d2 d3) (Reg64.ofHiLo rx.r m.reg), 7) | _ => none
      else match decodeMemTail rx.x rx.b (mrmB :: t) with
        | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movMR64 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBStore64 a (Reg64.ofHiLo rx.r regLo), 2 + mLen)
        | none => none := rfl
private theorem dW1_8B (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x8B :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 0#2 && m.rm == 5#3 then
        if rx.x || rx.b then none
        else match t with | d0 :: d1 :: d2 :: d3 :: _ => some (.movRipLoad (Reg64.ofHiLo rx.r m.reg) (decodeU32LE d0 d1 d2 d3), 7) | _ => none
      else match decodeMemTail rx.x rx.b (mrmB :: t) with
        | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movRM64 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => some (.movSIBLoad64 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | none => none := rfl
private theorem dW1_8D (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x8D :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 0#2 && m.rm == 5#3 then
        if rx.x || rx.b then none
        else match t with | d0 :: d1 :: d2 :: d3 :: _ => some (.leaRip (Reg64.ofHiLo rx.r m.reg) (decodeU32LE d0 d1 d2 d3), 7) | _ => none
      else match decodeMemTail rx.x rx.b (mrmB :: t) with
        | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.leaRM64 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => some (.leaSIB64 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | none => none := rfl
private theorem dW1_C7 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0xC7 :: mrmB :: t) =
      if rx.r || rx.x then none
      else let m := unpackModRM mrmB
        if m.mod == 3#2 then
          match t with | i0 :: i1 :: i2 :: i3 :: _ => if m.reg == 0#3 then some (.movImmSext32 (Reg64.ofHiLo rx.b m.rm) (decodeU32LE i0 i1 i2 i3), 7) else none | _ => none
        else match decodeMemTail false rx.b (mrmB :: t) with
          | some (0#3, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: _) => some (.movMI64 a (decodeU32LE i0 i1 i2 i3), 2 + mLen + 4)
          | _ => none := rfl
private theorem dW1_63 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x63 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then if rx.x then none else some (.movSX_RR .w32 (Reg64.ofHiLo rx.r m.reg) (Reg64.ofHiLo rx.b m.rm), 3)
      else match decodeMemTail rx.x rx.b (mrmB :: t) with
        | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movSXD_RM64 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen)
        | some (regLo, .sibDisp a, mLen, _)  => if a.sc == 2#2 then some (.movSXDSIB64 (Reg64.ofHiLo rx.r regLo) a, 2 + mLen) else none
        | none => none := rfl
private theorem dW1_83 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x83 :: mrmB :: t) =
      if rx.r || rx.x then none
      else let m := unpackModRM mrmB
        if m.mod == 3#2 then
          match t, decodeAluRIOpExt? m.reg with
          | i0 :: _, some op => some (.aluRI64_i8 op (Reg64.ofHiLo rx.b m.rm) (BitVec.ofNat 8 i0.toNat), 4)
          | _, _ => none
        else match decodeMemTail false rx.b (mrmB :: t) with
          | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI64_i8 a (BitVec.ofNat 8 i0.toNat), 2 + mLen + 1)
          | _ => none := rfl
private theorem dW1_81 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x81 :: mrmB :: t) =
      if rx.r || rx.x then none
      else let m := unpackModRM mrmB
        if m.mod == 3#2 then
          match t, decodeAluRIOpExt? m.reg with
          | i0 :: i1 :: i2 :: i3 :: _, some op =>
            let dst := Reg64.ofHiLo rx.b m.rm; let imm := decodeU32LE i0 i1 i2 i3
            if dst.val == 0 || X64Inst.i8Fits32 imm then none else some (.aluRI64_i32 op dst imm, 7)
          | _, _ => none
        else match decodeMemTail false rx.b (mrmB :: t) with
          | some (7#3, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: _) =>
            let imm := decodeU32LE i0 i1 i2 i3; if X64Inst.i8Fits32 imm then none else some (.cmpMI64_i32 a imm, 2 + mLen + 4)
          | _ => none := rfl
private theorem dW1_acc (op : AluRIOp) (i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeRexW1 { w := true, r := false, x := false, b := false } (encodeAluRIAccOp op :: i0 :: i1 :: i2 :: i3 :: t) =
      let imm := decodeU32LE i0 i1 i2 i3; if X64Inst.i8Fits32 imm then none else some (.aluRI64_i32 op Reg64.rax imm, 6) := by
  cases op <;> rfl
private theorem dW1_39 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x39 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then if rx.x then none else some (.aluRR64 .cmp (Reg64.ofHiLo rx.b m.rm) (Reg64.ofHiLo rx.r m.reg), 3)
      else if m.mod == 0#2 && m.rm == 5#3 then
        if rx.x || rx.b then none
        else match t with | d0 :: d1 :: d2 :: d3 :: _ => some (.cmpRipMR (decodeU32LE d0 d1 d2 d3) (Reg64.ofHiLo rx.r m.reg), 7) | _ => none
      else none := rfl
private theorem dW1_aluRR_other (op : AluRROp) (hNe : op ≠ .cmp) (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (encodeAluRR64Op op :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then if rx.x then none else some (.aluRR64 op (Reg64.ofHiLo rx.b m.rm) (Reg64.ofHiLo rx.r m.reg), 3)
      else match decodeRmwAluOp? (encodeAluRR64Op op), decodeMemTail rx.x rx.b (mrmB :: t) with
        | some rop, some (regLo, .sibDisp a, mLen, _) => if a.sc == 0#2 then some (.aluIdxMR64 rop a (Reg64.ofHiLo rx.r regLo), 2 + mLen) else none
        | _, _ => none := by
  cases op <;> first | (exfalso; exact hNe rfl) | rfl
private theorem dW1_aluRR (op : AluRROp) (rx : Rex) (mrmB : UInt8) (t : List UInt8) (hm : (unpackModRM mrmB).mod = 3#2) :
    decodeRexW1 rx (encodeAluRR64Op op :: mrmB :: t) =
      if rx.x then none else some (.aluRR64 op (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg), 3) := by
  cases op
  case cmp => rw [encodeAluRR64Op, dW1_39]; simp only [hm, beq_self_eq_true, ↓reduceIte]
  all_goals (rw [dW1_aluRR_other _ (by decide)]; simp only [hm, beq_self_eq_true, ↓reduceIte])
private theorem dW1_rmw_raw (op : RmwAluOp) (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (encodeRmwAluOp op :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then if rx.x then none else some (.aluRR64 (match op with | .add => .add | .sub => .sub | .or_ => .or_ | .and_ => .and_ | .xor_ => .xor_) (Reg64.ofHiLo rx.b m.rm) (Reg64.ofHiLo rx.r m.reg), 3)
      else match some op, decodeMemTail rx.x rx.b (mrmB :: t) with
        | some rop, some (regLo, .sibDisp a, mLen, _) => if a.sc == 0#2 then some (.aluIdxMR64 rop a (Reg64.ofHiLo rx.r regLo), 2 + mLen) else none
        | _, _ => none := by
  cases op <;> rfl
private theorem dW1_rmw (op : RmwAluOp) (rx : Rex) (mrmB : UInt8) (t : List UInt8) (hm : ((unpackModRM mrmB).mod == 3#2) = false) :
    decodeRexW1 rx (encodeRmwAluOp op :: mrmB :: t) =
      match decodeMemTail rx.x rx.b (mrmB :: t) with
      | some (regLo, .sibDisp a, mLen, _) => if a.sc == 0#2 then some (.aluIdxMR64 op a (Reg64.ofHiLo rx.r regLo), 2 + mLen) else none
      | _ => none := by
  rw [dW1_rmw_raw]; simp only [hm, Bool.false_eq_true, ↓reduceIte]
  rcases decodeMemTail rx.x rx.b (mrmB :: t) with _ | ⟨_, _ | _, _, _⟩ <;> rfl
private theorem dW1_3B (rx : Rex) (mrmB d0 d1 d2 d3 : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x3B :: mrmB :: d0 :: d1 :: d2 :: d3 :: t) =
      let m := unpackModRM mrmB
      if !rx.x && !rx.b && m.mod == 0#2 && m.rm == 5#3 then some (.cmpRipRM (Reg64.ofHiLo rx.r m.reg) (decodeU32LE d0 d1 d2 d3), 7) else none := rfl
private theorem dW1_39_rip (rx : Rex) (mrmB d0 d1 d2 d3 : UInt8) (t : List UInt8)
    (hm : (unpackModRM mrmB).mod = 0#2) (hrm : (unpackModRM mrmB).rm = 5#3) :
    decodeRexW1 rx (0x39 :: mrmB :: d0 :: d1 :: d2 :: d3 :: t) =
      if rx.x || rx.b then none else some (.cmpRipMR (decodeU32LE d0 d1 d2 d3) (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg), 7) := by
  rw [dW1_39]; simp only [hm, hrm, beq_self_eq_true, Bool.and_self, ↓reduceIte]; rfl
private theorem dW1_F7 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0xF7 :: mrmB :: t) =
      if rx.r || rx.x then none
      else let m := unpackModRM mrmB
        if m.mod == 3#2 then
          if m.reg == 0#3 then
            match t with | i0 :: i1 :: i2 :: i3 :: _ => let imm := decodeU32LE i0 i1 i2 i3; if X64Inst.gt127_32 imm then some (.testRI32 (Reg64.ofHiLo rx.b m.rm) imm, 7) else none | _ => none
          else match decodeUnary64Ext? m.reg with | some op => some (.unary64 op (Reg64.ofHiLo rx.b m.rm), 3) | none => none
        else none := rfl
private theorem dW1_6B (rx : Rex) (mrmB i0 : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x6B :: mrmB :: i0 :: t) =
      if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then
        some (.imulRRI64_i8 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 4)
      else none := rfl
private theorem dW1_69 (rx : Rex) (mrmB i0 i1 i2 i3 : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0x69 :: mrmB :: i0 :: i1 :: i2 :: i3 :: t) =
      if rx.x then none else let imm := decodeU32LE i0 i1 i2 i3
        if (unpackModRM mrmB).mod == 3#2 && !X64Inst.i8Fits32 imm then
          some (.imulRRI64_i32 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) imm, 7)
        else none := rfl
private theorem dW1_D1 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0xD1 :: mrmB :: t) =
      if rx.r || rx.x then none else if (unpackModRM mrmB).mod == 3#2 then
        match decodeShiftExt? (unpackModRM mrmB).reg with | some op => some (.shiftRI64_1 op (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 3) | none => none
      else none := rfl
private theorem dW1_D3 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0xD3 :: mrmB :: t) =
      if rx.r || rx.x then none else if (unpackModRM mrmB).mod == 3#2 then
        match decodeShiftExt? (unpackModRM mrmB).reg with | some op => some (.shiftCL64 op (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 3) | none => none
      else none := rfl
private theorem dW1_C1 (rx : Rex) (mrmB c0 : UInt8) (t : List UInt8) :
    decodeRexW1 rx (0xC1 :: mrmB :: c0 :: t) =
      if rx.r || rx.x then none else if (unpackModRM mrmB).mod == 3#2 then
        if (unpackModRM mrmB).reg == 1#3 && c0.toNat ≤ 63 then some (.rorRI64 (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (BitVec.ofNat 8 c0.toNat), 4)
        else match decodeShiftExt? (unpackModRM mrmB).reg with
          | some op => if c0.toNat ≠ 1 && c0.toNat ≤ 63 then some (.shiftRI64_imm op (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (BitVec.ofNat 8 c0.toNat), 4) else none
          | none => none
      else none := rfl

private theorem dW1_0F_A3 (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xA3 :: mrmB :: t) = if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then some (.btRR64 (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg), 4) else none := rfl
private theorem dW1_0F_AF (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xAF :: mrmB :: t) = if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then some (.imulRR64 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 4) else none := rfl
private theorem dW1_0F_BA (rx : Rex) (mrmB i0 : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xBA :: mrmB :: i0 :: t) = if rx.r || rx.x then none else if (unpackModRM mrmB).mod == 3#2 && (unpackModRM mrmB).reg == 4#3 && i0.toNat ≤ 63 then some (.btRI64 (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm) (BitVec.ofNat 8 i0.toNat), 5) else none := rfl
private theorem dW1_0F_BC (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xBC :: mrmB :: t) = if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then some (.bsf64 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 4) else none := rfl
private theorem dW1_0F_BD (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xBD :: mrmB :: t) = if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then some (.bsr64 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 4) else none := rfl
private theorem dW1_0F_BE (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xBE :: mrmB :: t) = if rx.x then none else if (unpackModRM mrmB).mod == 3#2 then some (.movSX_RR .w8 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 4) else none := rfl
private theorem dW1_0F_BF (rx : Rex) (mrmB : UInt8) (t : List UInt8) :
    decodeRexW1_0F rx (0xBF :: mrmB :: t) =
      if (unpackModRM mrmB).mod == 3#2 then if rx.x then none else some (.movSX_RR .w16 (Reg64.ofHiLo rx.r (unpackModRM mrmB).reg) (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm), 4)
      else if rx.x then none else match decodeMemTail false rx.b (mrmB :: t) with | some (regLo, .baseDisp a, mLen, _) => some (.movSX16RM64 (Reg64.ofHiLo rx.r regLo) a, 3 + mLen) | _ => none := rfl
private theorem dW1_0F_B6 (rx : Rex) (t : List UInt8) :
    decodeRexW1_0F rx (0xB6 :: t) =
      match decodeMemTail rx.x rx.b t with
      | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movZX8RM64 (Reg64.ofHiLo rx.r regLo) a, 3 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => if a.sc == 0#2 then some (.movZX8SIB64 (Reg64.ofHiLo rx.r regLo) a, 3 + mLen) else none
      | none => none := rfl
private theorem dW1_0F_B7 (rx : Rex) (t : List UInt8) :
    decodeRexW1_0F rx (0xB7 :: t) =
      match decodeMemTail rx.x rx.b t with
      | some (regLo, .baseDisp a, mLen, _) => if rx.x then none else some (.movZX16RM64 (Reg64.ofHiLo rx.r regLo) a, 3 + mLen)
      | some (regLo, .sibDisp a, mLen, _)  => if a.sc == 0#2 then some (.movZX16SIB64 (Reg64.ofHiLo rx.r regLo) a, 3 + mLen) else none
      | none => none := rfl

private theorem reg_ofHiLo_eq (r : Reg64) (b : Bool) (h : r.hi = b) : Reg64.ofHiLo b r.lo = r := by
  rw [← h]; exact Reg64.ofHiLo_hi_lo r

private theorem decodeMemTail_baseDisp_eq (regLo : BitVec 3) (a : BaseDisp) (b : Bool) (hb : a.base.hi = b) (tail : List UInt8) :
    decodeMemTail false b (encodeBaseDispTail regLo a ++ tail) =
      some (regLo, .baseDisp a, (encodeBaseDispTail regLo a).length, tail) := by
  rw [← hb]; exact decodeMemTail_encodeBaseDisp regLo a tail

private theorem decodeMemTail_sibDisp_eq (regLo : BitVec 3) (a : SibDisp) (hwf : a.wf = true)
    (ix b : Bool) (hix : a.idx.hi = ix) (hb : a.base.hi = b) (tail : List UInt8) :
    decodeMemTail ix b (encodeSibDispTail regLo a ++ tail) =
      some (regLo, .sibDisp a, (encodeSibDispTail regLo a).length, tail) := by
  rw [← hix, ← hb]; exact decodeMemTail_encodeSibDisp regLo a hwf tail

private theorem toBitVec_encodeU8 (v : BitVec 8) : (encodeU8 v).toBitVec = v := rfl

private theorem d66_89 (t : List UInt8) :
    decode66 (0x89 :: t) =
      match decodeMemTail false false t with
      | some (regLo, .baseDisp a, mLen, _) => some (.movMR16 a (Reg64.ofHiLo false regLo), 1 + 1 + mLen)
      | _ => none := rfl

private theorem d66_83 (t : List UInt8) :
    decode66 (0x83 :: t) =
      match decodeMemTail false false t with
      | some (7#3, .baseDisp a, mLen, i0 :: _) => some (.cmpMI16_i8 a (BitVec.ofNat 8 i0.toNat), 1 + 1 + mLen + 1)
      | _ => none := rfl

private theorem d66_81 (t : List UInt8) :
    decode66 (0x81 :: t) =
      match decodeMemTail false false t with
      | some (7#3, .baseDisp a, mLen, i0 :: i1 :: _) =>
        let imm := decodeU16LE i0 i1; if X64Inst.i8Fits16 imm then none else some (.cmpMI16_i16 a imm, 1 + 1 + mLen + 2)
      | _ => none := rfl

private theorem dF3_rex (r b : Bool) (opc2 mrmB : UInt8) (t : List UInt8) :
    decodeF3 (packRex true r false b :: 0x0F :: opc2 :: mrmB :: t) =
      let m := unpackModRM mrmB
      if m.mod == 3#2 then
        let dst := Reg64.ofHiLo r m.reg
        let src := Reg64.ofHiLo b m.rm
        match opc2 with
        | 0xB8 => some (.popcnt64 dst src, 5)
        | 0xBC => some (.tzcnt64 dst src, 5)
        | _    => none
      else none := by
  cases r <;> cases b <;> rfl

private theorem dGS_rex (r : Bool) (opc mrmB o0 o1 o2 o3 : UInt8) (t : List UInt8)
    (hOpc : opc = 0x8B ∨ opc = 0x89) :
    decodeGS (packRex true r false false :: opc :: mrmB :: 0x25 :: o0 :: o1 :: o2 :: o3 :: t) =
      let m := unpackModRM mrmB
      if m.mod == 0#2 && m.rm == 4#3 then
        let reg := Reg64.ofHiLo r m.reg
        let off := decodeU32LE o0 o1 o2 o3
        match opc with
        | 0x8B => some (.gsLoad64 reg off, 9)
        | 0x89 => some (.gsStore64 off reg, 9)
        | _    => none
      else none := by
  rcases hOpc with rfl | rfl <;> cases r <;> rfl

/-! ### 7. Proved Forward Canonical Round-Trip Theorem (`decode_encode_roundtrip`) -/

theorem decode_encode_roundtrip_append (ins : X64Inst) (bs tail : List UInt8)
    (hEnc : encodeInst ins = some bs) :
    decodeBytes (bs ++ tail) = some (ins, bs.length) := by
  unfold encodeInst at hEnc
  split at hEnc
  · rename_i hWf
    injection hEnc with hBs
    subst hBs
    cases ins with
    | movRR64 dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_89]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | movRR32 dst src =>
      have hM : (unpackModRM (packModRM 3#2 src.lo dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hS : src.hi <;> cases hD : dst.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
        rw [dNR_89_rr _ _ hM]; simp only [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS]
      all_goals (
        simp only [Bool.false_or, Bool.true_or, reduceIte, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil]
        rw [rexW0_decode, dW0_89_rr _ rfl _ _ hM]; simp only [Bool.false_eq_true, reduceIte, unpackModRM_packModRM,
            reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS])
    | movImm32Z dst imm =>
      simp only [encodeInstRaw, encodeU32LE, List.append_assoc, List.cons_append, List.nil_append]
      cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [decodeBytes_movImm32Lo, decodeU32LE_encodeU32LE, reg_ofHiLo_eq _ _ hD]; rfl
      · simp only [↓reduceIte, List.cons_append, List.nil_append]
        have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        rw [h41, rexW0_decode, decodeRexW0_movImm32Hi, decodeU32LE_encodeU32LE, reg_ofHiLo_eq _ _ hD]; rfl
    | movImmSext32 dst imm =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_C7]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | movImm64 dst imm =>
      simp only [encodeInstRaw, encodeU64LE, encodeU32LE, List.cons_append, List.nil_append]
      rw [rexW1_decode, decodeRexW1_movImm64, decodeU64LE_encodeU64LE, Reg64.ofHiLo_hi_lo]; rfl
    | movRM64 dst addr =>
      obtain ⟨m, r, hEq, _, hNotRip⟩ := decodeBaseDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_8B]; simp only [hNotRip, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movMR64 addr src =>
      obtain ⟨m, r, hEq, hNe3, hNotRip⟩ := decodeBaseDispTail_head_info src.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_89]; simp only [hNe3, hNotRip, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movRM32 dst addr =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hD : dst.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons]
        rw [dNR_8B, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hD]; omega
      all_goals (
        simp only [Bool.false_or, Bool.true_or, reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [rexW0_decode, dW0_8B _ rfl, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hD]; omega)
    | movMR32 addr src =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info src.lo addr tail
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hS : src.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons]
        rw [hEq, dNR_89_mem _ _ hNe3, ← hEq, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hS]; omega
      all_goals (
        simp only [Bool.false_or, Bool.true_or, reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [rexW0_decode, hEq, dW0_89_mem _ rfl _ _ hNe3, <- hEq,
            decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hS]; omega)
    | movMR16 addr src =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc, List.cons_append, List.nil_append]
      rw [dB_66]
      cases hS : src.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons]
        rw [d66_89, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hS]; omega
      · simp only [Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [decode66_rexW0_mem false true _ rfl]; simp only [decode66Body, Bool.false_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hS]; omega
      · simp only [Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [decode66_rexW0_mem true false _ rfl]; simp only [decode66Body, Bool.false_or, Bool.not_true, Bool.and_false]
        rw [decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hS]; omega
      · simp only [Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [decode66_rexW0_mem true true _ rfl]; simp only [decode66Body, Bool.false_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hS]; omega
    | movMR8 addr src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW0_decode, dW0_88, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movMI64 addr imm =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info 0#3 addr (encodeU32LE imm ++ tail)
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_append]
      rw [rexW1_decode, hEq, dW1_C7]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hNe3]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [encodeU32LE, decodeU32LE_encodeU32LE]; omega
    | movZX8RM64 dst addr =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, dW1_0F, dW1_0F_B6, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movZX8RM32 dst addr =>
      simp only [X64Inst.wfInst, Bool.and_eq_true, decide_eq_true_eq] at hWf
      have hD : dst.hi = false := by simp [Reg64.hi]; omega
      have hB : addr.base.hi = false := by simp [Reg64.hi]; omega
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [dB_0F, hEq, d0F_B6_mem _ _ hNe3, ← hEq, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hD]; omega
    | movZX16RM64 dst addr =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, dW1_0F, dW1_0F_B7, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movZX16RM32 dst addr =>
      simp only [X64Inst.wfInst, Bool.and_eq_true, decide_eq_true_eq] at hWf
      have hD : dst.hi = false := by simp [Reg64.hi]; omega
      have hB : addr.base.hi = false := by simp [Reg64.hi]; omega
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [dB_0F, d0F_B7, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hD]; omega
    | movSX16RM64 dst addr =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, dW1_0F, hEq, dW1_0F_BF]; simp only [hNe3, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movSXD_RM64 dst addr =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_63]; simp only [hNe3, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movZX_RB dst =>
      clear hWf; revert dst; apply fin16_cases <;> rfl
    | movSX_RR w dst src =>
      cases w
      · simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW1_decode, dW1_0F, dW1_0F_BE]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
      · simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW1_decode, dW1_0F, dW1_0F_BF]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
      · simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW1_decode, dW1_63]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | movSIBLoad64 dst addr =>
      obtain ⟨m, r, hEq, _, hNotRip⟩ := decodeSibDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_8B]; simp only [hNotRip, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeSibDisp _ _ hWf]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movSIBStore64 addr src =>
      obtain ⟨m, r, hEq, hNe3, hNotRip⟩ := decodeSibDispTail_head_info src.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_89]; simp only [hNe3, hNotRip, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeSibDisp _ _ hWf]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movSIBLoad32 dst addr =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hD : dst.hi <;> cases hI : addr.idx.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons]
        rw [dNR_8B, decodeMemTail_sibDisp_eq _ _ hWf _ _ hI hB]; simp [reg_ofHiLo_eq _ _ hD]; omega
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [rexW0_decode, dW0_8B _ rfl, decodeMemTail_sibDisp_eq _ _ hWf _ _ hI hB]; simp [reg_ofHiLo_eq _ _ hD]; omega)
    | movSIBStore32 addr src =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeSibDispTail_head_info src.lo addr tail
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hS : src.hi <;> cases hI : addr.idx.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons]
        rw [hEq, dNR_89_mem _ _ hNe3, ← hEq, decodeMemTail_sibDisp_eq _ _ hWf _ _ hI hB]; simp [reg_ofHiLo_eq _ _ hS]; omega
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [rexW0_decode, hEq, dW0_89_mem _ rfl _ _ hNe3, ← hEq, decodeMemTail_sibDisp_eq _ _ hWf _ _ hI hB]; simp [reg_ofHiLo_eq _ _ hS]; omega)
    | movSIBStore8 addr src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW0_decode, dW0_88, decodeMemTail_encodeSibDisp _ _ hWf]; simp [Reg64.ofHiLo_hi_lo]; omega
    | movZX8SIB64 dst addr =>
      simp only [X64Inst.wfInst, Bool.and_eq_true] at hWf
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, dW1_0F, dW1_0F_B6, decodeMemTail_encodeSibDisp _ _ hWf.1]; simp [hWf.2, Reg64.ofHiLo_hi_lo]; omega
    | movZX16SIB64 dst addr =>
      simp only [X64Inst.wfInst, Bool.and_eq_true] at hWf
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, dW1_0F, dW1_0F_B7, decodeMemTail_encodeSibDisp _ _ hWf.1]; simp [hWf.2, Reg64.ofHiLo_hi_lo]; omega
    | movSXDSIB64 dst addr =>
      simp only [X64Inst.wfInst, Bool.and_eq_true] at hWf
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeSibDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_63]; simp only [hNe3, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeSibDisp _ _ hWf.1]; simp [hWf.2, Reg64.ofHiLo_hi_lo]; omega
    | movRipLoad dst disp =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_8B]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | movRipStore disp src =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_89]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | leaRM64 dst addr =>
      obtain ⟨m, r, hEq, _, hNotRip⟩ := decodeBaseDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_8D]; simp only [hNotRip, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [Reg64.ofHiLo_hi_lo]; omega
    | leaRM32 dst addr =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hD : dst.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons]
        rw [dNR_8D, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hD]; omega
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [rexW0_decode, dW0_8D _ rfl, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [reg_ofHiLo_eq _ _ hD]; omega)
    | leaRip dst disp =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_8D]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | leaSIB64 dst addr =>
      obtain ⟨m, r, hEq, _, hNotRip⟩ := decodeSibDispTail_head_info dst.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_8D]; simp only [hNotRip, Bool.false_eq_true, ↓reduceIte]
      rw [← hEq, decodeMemTail_encodeSibDisp _ _ hWf]; simp [Reg64.ofHiLo_hi_lo]; omega
    | leaSIB32 dst addr =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hD : dst.hi <;> cases hI : addr.idx.hi <;> cases hB : addr.base.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons]
        rw [dNR_8D, decodeMemTail_sibDisp_eq _ _ hWf _ _ hI hB]; simp [reg_ofHiLo_eq _ _ hD]; omega
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
        rw [rexW0_decode, dW0_8D _ rfl, decodeMemTail_sibDisp_eq _ _ hWf _ _ hI hB]; simp [reg_ofHiLo_eq _ _ hD]; omega)
    | aluRR64 op dst src =>
      have hM : (unpackModRM (packModRM 3#2 src.lo dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_aluRR _ _ _ _ hM]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | aluRI64_i8 op dst imm =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_83]; cases op <;> simp [encodeAluRIOpExt, decodeAluRIOpExt?, unpackModRM_packModRM, toBitVec_encodeU8, Reg64.ofHiLo_hi_lo]
    | aluRI64_i32 op dst imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append]
      split
      · rename_i h0
        have hRax : dst = Reg64.rax := by rcases dst with ⟨v, hv⟩; simp [Reg64.rax] at h0 ⊢; exact h0
        subst hRax
        have h48 : (0x48 : UInt8) = packRex true false false false := rfl
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h48, rexW1_decode, dW1_acc]; simp [decodeU32LE_encodeU32LE, hWf]
      · rename_i hNe0
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW1_decode, dW1_81]
        cases op <;> simp [encodeAluRIOpExt, decodeAluRIOpExt?, unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo, hNe0, hWf]
    | testRI8 dst imm =>
      simp only [X64Inst.wfInst, decide_eq_true_eq] at hWf
      have hImm := encodeU8_toNat imm
      have hImmLe : (encodeU8 imm).toNat ≤ 127 := by omega
      clear hWf
      revert dst; apply fin16_cases
      · rw [show encodeInstRaw (.testRI8 ⟨0, by decide⟩ imm) ++ tail = 0xA8 :: encodeU8 imm :: tail from rfl]
        rw [dNR_A8]; simp [encodeInstRaw, hImmLe, toBitVec_encodeU8]; rfl
      · rw [show encodeInstRaw (.testRI8 ⟨1, by decide⟩ imm) ++ tail = 0xF6 :: packModRM 3#2 0#3 1#3 :: encodeU8 imm :: tail from rfl]
        rw [dNR_F6]; simp [encodeInstRaw, unpackModRM_packModRM, hImmLe, toBitVec_encodeU8]; rfl
      · rw [show encodeInstRaw (.testRI8 ⟨2, by decide⟩ imm) ++ tail = 0xF6 :: packModRM 3#2 0#3 2#3 :: encodeU8 imm :: tail from rfl]
        rw [dNR_F6]; simp [encodeInstRaw, unpackModRM_packModRM, hImmLe, toBitVec_encodeU8]; rfl
      · rw [show encodeInstRaw (.testRI8 ⟨3, by decide⟩ imm) ++ tail = 0xF6 :: packModRM 3#2 0#3 3#3 :: encodeU8 imm :: tail from rfl]
        rw [dNR_F6]; simp [encodeInstRaw, unpackModRM_packModRM, hImmLe, toBitVec_encodeU8]; rfl
      all_goals (
        first
        | (rw [show encodeInstRaw (.testRI8 _ imm) ++ tail = packRex false false false false :: 0xF6 :: packModRM 3#2 0#3 _ :: encodeU8 imm :: tail from rfl]
           rw [rexW0_decode, dW0_F6]; simp [encodeInstRaw, unpackModRM_packModRM, hImmLe, toBitVec_encodeU8]; decide)
        | (rw [show encodeInstRaw (.testRI8 _ imm) ++ tail = packRex false false false true :: 0xF6 :: packModRM 3#2 0#3 _ :: encodeU8 imm :: tail from rfl]
           rw [rexW0_decode, dW0_F6]; simp [encodeInstRaw, unpackModRM_packModRM, hImmLe, toBitVec_encodeU8]; decide))
    | testRI32 dst imm =>
      simp only [X64Inst.wfInst] at hWf
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_F7]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hWf, Reg64.ofHiLo_hi_lo]
    | imulRR64 dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_0F, dW1_0F_AF]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | imulRRI64_i8 dst src imm =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_6B]; simp [unpackModRM_packModRM, toBitVec_encodeU8, Reg64.ofHiLo_hi_lo]
    | imulRRI64_i32 dst src imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_69]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hWf, Reg64.ofHiLo_hi_lo]
    | cqo => rfl
    | unary64 op src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_F7]; cases op <;> simp [encodeUnary64Ext, decodeUnary64Ext?, unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | aluIdxMR64 op addr src =>
      simp only [X64Inst.wfInst, Bool.and_eq_true] at hWf
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeSibDispTail_head_info src.lo addr tail
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons]
      rw [rexW1_decode, hEq, dW1_rmw _ _ _ _ hNe3, ← hEq, decodeMemTail_encodeSibDisp _ _ hWf.1]
      simp [hWf.2, Reg64.ofHiLo_hi_lo]; omega
    | cmpRipRM reg disp =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_3B]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | cmpRipMR disp reg =>
      have hm : (unpackModRM (packModRM 0#2 reg.lo 5#3)).mod = 0#2 := by simp [unpackModRM_packModRM]
      have hrm : (unpackModRM (packModRM 0#2 reg.lo 5#3)).rm = 5#3 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_39_rip _ _ _ _ _ _ _ hm hrm]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | cmpMI64_i8 addr imm =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info 7#3 addr (encodeU8 imm :: tail)
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_append]
      rw [rexW1_decode, hEq, dW1_83]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hNe3]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
    | cmpMI64_i32 addr imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info 7#3 addr (encodeU32LE imm ++ tail)
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_append]
      rw [rexW1_decode, hEq, dW1_81]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hNe3]
      rw [← hEq, decodeMemTail_encodeBaseDisp]; simp [encodeU32LE, decodeU32LE_encodeU32LE, hWf]; omega
    | cmpMI32_i8 addr imm =>
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info 7#3 addr (encodeU8 imm :: tail)
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hB : addr.base.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_append]
        rw [hEq, dNR_83_mem _ _ hNe3, ← hEq, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_append]
        rw [h41, rexW0_decode, hEq, dW0_83_mem _ _ hNe3, ← hEq, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
    | cmpMI32_i32 addr imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      obtain ⟨m, r, hEq, hNe3, _⟩ := decodeBaseDispTail_head_info 7#3 addr (encodeU32LE imm ++ tail)
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hB : addr.base.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_append]
        rw [hEq, dNR_81_mem _ _ hNe3, ← hEq, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [encodeU32LE, decodeU32LE_encodeU32LE, hWf]; omega
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_append]
        rw [h41, rexW0_decode, hEq, dW0_81_mem _ _ hNe3, ← hEq, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [encodeU32LE, decodeU32LE_encodeU32LE, hWf]; omega
    | cmpMI16_i8 addr imm =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]; rw [dB_66]
      cases hB : addr.base.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_append]
        rw [d66_83, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
      · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_append]
        have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        rw [h41, decode66_rexW0_mem false true _ rfl]; simp only [decode66Body, Bool.false_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [decodeMemTail_baseDisp_eq _ _ _ hB]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
    | cmpMI16_i16 addr imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]; rw [dB_66]
      cases hB : addr.base.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_append]
        rw [d66_81, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [encodeU16LE, decodeU16LE_encodeU16LE, hWf]; omega
      · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_append]
        have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        rw [h41, decode66_rexW0_mem false true _ rfl]; simp only [decode66Body, Bool.false_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [decodeMemTail_baseDisp_eq _ _ _ hB]; simp [encodeU16LE, decodeU16LE_encodeU16LE, hWf]; omega
    | cmpMI8 addr imm =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hB : addr.base.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_append]
        rw [dNR_80, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_append]
        rw [h41, rexW0_decode, dW0_80, decodeMemTail_baseDisp_eq _ _ _ hB]; simp [toBitVec_encodeU8, toBitVec_encodeU8]; omega
    | aluRR32 op dst src =>
      have hM : (unpackModRM (packModRM 3#2 src.lo dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hS : src.hi <;> cases hD : dst.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
        rw [dNR_alu32 _ _ _ hM]; simp only [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hS, reg_ofHiLo_eq _ _ hD]
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW0_decode, dW0_alu32 _ _ rfl _ _ hM]; simp only [Bool.false_eq_true, ↓reduceIte, unpackModRM_packModRM, reg_ofHiLo_eq _ _ hS, reg_ofHiLo_eq _ _ hD])
    | addRI32_i8 dst imm =>
      have hM : (unpackModRM (packModRM 3#2 0#3 dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_83_rr _ _ _ hM]; simp only [unpackModRM_packModRM, beq_self_eq_true, ↓reduceIte, ofNat_encodeU8, reg_ofHiLo_eq _ _ hD]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_83_rr _ _ _ hM]; simp only [unpackModRM_packModRM, beq_self_eq_true, ↓reduceIte, ofNat_encodeU8, reg_ofHiLo_eq _ _ hD]
    | addRI32_i32 dst imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      have hM : (unpackModRM (packModRM 3#2 0#3 dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, encodeU32LE, List.append_assoc, List.cons_append, List.nil_append]
      split
      · rename_i h0
        have hRax : dst = Reg64.rax := by rcases dst with ⟨v, hv⟩; simp [Reg64.rax] at h0 ⊢; exact h0
        subst hRax; simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_05]; simp [decodeU32LE_encodeU32LE, hWf]
      · rename_i hNe0
        cases hD : dst.hi
        · have hLoNe0 : (dst.lo == 0#3) = false := by
            cases hc : (dst.lo == 0#3)
            · rfl
            · exfalso; have hLo : dst.lo = 0#3 := by simpa using hc
              have : dst = Reg64.ofHiLo false 0#3 := by rw [← hD, ← hLo, Reg64.ofHiLo_hi_lo]
              exact hNe0 (by rw [this]; rfl)
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
          rw [dNR_81_rr _ _ _ _ _ _ hM]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hLoNe0, hWf, reg_ofHiLo_eq _ _ hD]
        · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
          simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          rw [h41, rexW0_decode, dW0_81_rr _ _ _ _ _ _ hM]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hWf, reg_ofHiLo_eq _ _ hD]
    | andRI32_i8 dst imm =>
      simp only [X64Inst.wfInst, Bool.and_eq_true, decide_eq_true_eq] at hWf
      have hD : dst.hi = false := by simp [Reg64.hi]; omega
      have hM : (unpackModRM (packModRM 3#2 4#3 dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dNR_83_rr _ _ _ hM]; simp [unpackModRM_packModRM, encodeU8_toNat, hWf.2, reg_ofHiLo_eq _ _ hD]
    | andRI32_i32 dst imm =>
      simp only [X64Inst.wfInst, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hWf
      have hD : dst.hi = false := by simp [Reg64.hi]; omega
      have hM : (unpackModRM (packModRM 3#2 4#3 dst.lo)).mod = 3#2 := by simp [unpackModRM_packModRM]
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append]
      split
      · rename_i h0
        have hRax : dst = Reg64.rax := by rcases dst with ⟨v, hv⟩; simp [Reg64.rax] at h0 ⊢; exact h0
        subst hRax; simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_25]; simp [decodeU32LE_encodeU32LE, hWf.1.2, hWf.2]
      · rename_i hNe0
        have hLoNe0 : (dst.lo == 0#3) = false := by
          cases hc : (dst.lo == 0#3)
          · rfl
          · exfalso; have hLo : dst.lo = 0#3 := by simpa using hc
            have : dst = Reg64.ofHiLo false 0#3 := by rw [← hD, ← hLo, Reg64.ofHiLo_hi_lo]
            exact hNe0 (by rw [this]; rfl)
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_81_rr _ _ _ _ _ _ hM]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hLoNe0, hWf.1.2, hWf.2, reg_ofHiLo_eq _ _ hD]
    | imulRR32 dst src =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hD : dst.hi <;> cases hS : src.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
        rw [dB_0F, d0F_AF]; simp [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS]
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW0_decode, dW0_0F, dW0_0F_AF]; simp [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS])
    | imulRRI32_i8 dst src imm =>
      simp only [encodeInstRaw, optRexW0, List.append_assoc]
      cases hD : dst.hi <;> cases hS : src.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
        rw [dNR_6B]; simp [unpackModRM_packModRM, toBitVec_encodeU8, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS]
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW0_decode, dW0_6B _ rfl]; simp [unpackModRM_packModRM, toBitVec_encodeU8, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS])
    | imulRRI32_i32 dst src imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      simp only [encodeInstRaw, optRexW0, encodeU32LE, List.append_assoc]
      cases hD : dst.hi <;> cases hS : src.hi
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
        rw [dNR_69]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hWf, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS]
      all_goals (
        simp only [Bool.false_or, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [rexW0_decode, dW0_69 _ rfl]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, hWf, reg_ofHiLo_eq _ _ hD, reg_ofHiLo_eq _ _ hS])
    | div32 src =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hS : src.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_F7]; simp [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hS]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_F7]; simp [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hS]
    | shiftRI32_1 op dst =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases op <;> cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_D1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_D1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD]
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_D1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_D1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, reg_ofHiLo_eq _ _ hD]
    | shiftRI32_imm op dst cnt =>
      simp only [X64Inst.wfInst, Bool.and_eq_true, decide_eq_true_eq] at hWf
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases op <;> cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_C1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, encodeU8_toNat, hWf.1, hWf.2, reg_ofHiLo_eq _ _ hD]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_C1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, encodeU8_toNat, hWf.1, hWf.2, reg_ofHiLo_eq _ _ hD]
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_C1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, encodeU8_toNat, hWf.1, hWf.2, reg_ofHiLo_eq _ _ hD]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_C1]; simp [encodeShift32Ext, decodeShift32Ext?, unpackModRM_packModRM, encodeU8_toNat, hWf.1, hWf.2, reg_ofHiLo_eq _ _ hD]
    | shiftRI64_1 op dst =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_D1]; cases op <;> simp [encodeShiftExt, decodeShiftExt?, unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | shiftRI64_imm op dst cnt =>
      simp only [X64Inst.wfInst, Bool.and_eq_true, decide_eq_true_eq] at hWf
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_C1]; cases op <;> simp [encodeShiftExt, decodeShiftExt?, unpackModRM_packModRM, encodeU8_toNat, hWf.1, hWf.2, Reg64.ofHiLo_hi_lo]
    | shiftCL64 op dst =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_D3]; cases op <;> simp [encodeShiftExt, decodeShiftExt?, unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | rorRI32 dst cnt =>
      simp only [X64Inst.wfInst, decide_eq_true_eq] at hWf
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_C1]; simp [unpackModRM_packModRM, encodeU8_toNat, hWf, reg_ofHiLo_eq _ _ hD]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_C1]; simp [unpackModRM_packModRM, encodeU8_toNat, hWf, reg_ofHiLo_eq _ _ hD]
    | rorRI64 dst cnt =>
      simp only [X64Inst.wfInst, decide_eq_true_eq] at hWf
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_C1]; simp [unpackModRM_packModRM, encodeU8_toNat, hWf, Reg64.ofHiLo_hi_lo]
    | bswap32 dst =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [dB_0F, decode0FNoRex_bswap32, reg_ofHiLo_eq _ _ hD]; rfl
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        rw [h41, rexW0_decode, dW0_0F, decodeRexW0_0F_bswap32, reg_ofHiLo_eq _ _ hD]; rfl
    | bswap64 dst =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append]
      rw [rexW1_decode, dW1_0F, decodeRexW1_0F_bswap64, Reg64.ofHiLo_hi_lo]; rfl
    | popcnt64 dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dB_F3, dF3_rex]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | bsf64 dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_0F, dW1_0F_BC]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | bsr64 dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_0F, dW1_0F_BD]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | tzcnt64 dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dB_F3, dF3_rex]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | btRR64 base bit =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_0F, dW1_0F_A3]; simp [unpackModRM_packModRM, Reg64.ofHiLo_hi_lo]
    | btRI64 base imm =>
      simp only [X64Inst.wfInst, decide_eq_true_eq] at hWf
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [rexW1_decode, dW1_0F, dW1_0F_BA]; simp [unpackModRM_packModRM, encodeU8_toNat, hWf, Reg64.ofHiLo_hi_lo]
    | bmi2Shift64 op dst src cnt =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append]; rw [dB_C4]; exact decodeVexC4_bmi2 op dst src cnt tail
    | jccRel8 cc rel =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append]; rw [decodeBytes_jcc8, ofNat_encodeU8]; rfl
    | jccRel32 cc rel =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append]
      rw [dB_0F, decode0FNoRex_jcc32, decodeU32LE_encodeU32LE]; rfl
    | jmpRel8 rel =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dNR_EB, ofNat_encodeU8]
    | jmpRel32 rel =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dNR_E9, decodeU32LE_encodeU32LE]
    | callRel32 rel =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dNR_E8, decodeU32LE_encodeU32LE]
    | ret => rfl
    | leave => rfl
    | callReg target | jmpReg target =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hT : target.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil]
        rw [dNR_FF]; simp [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hT]
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [h41, rexW0_decode, dW0_FF]; simp [unpackModRM_packModRM, reg_ofHiLo_eq _ _ hT]
    | pause => rfl
    | cmovcc64 cc dst src =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append]
      rw [rexW1_decode, dW1_0F, decodeRexW1_0F_cmov, Reg64.ofHiLo_hi_lo, Reg64.ofHiLo_hi_lo]; rfl
    | setcc cc dst =>
      simp only [encodeInstRaw]
      split
      · rename_i hLe3
        have hD : dst.hi = false := by simp [Reg64.hi]; omega
        have hLo : dst.lo.toNat ≤ 3 := by simp [Reg64.lo]; omega
        simp only [List.cons_append, List.nil_append]; rw [dB_0F, decode0FNoRex_setcc cc dst.lo hLo tail, reg_ofHiLo_eq _ _ hD]; rfl
      · rename_i hGt3
        split
        · rename_i hLe7
          have hD : dst.hi = false := by simp [Reg64.hi]; omega
          have h40 : (0x40 : UInt8) = packRex false false false false := rfl
          have hGe4 : (Reg64.ofHiLo false dst.lo).val ≥ 4 := by rw [reg_ofHiLo_eq _ _ hD]; omega
          simp only [List.cons_append, List.nil_append]; rw [h40, rexW0_decode, dW0_0F, decodeRexW0_0F_setcc cc false dst.lo hGe4 tail, reg_ofHiLo_eq _ _ hD]; rfl
        · rename_i hGt7
          have hD : dst.hi = true := by simp [Reg64.hi]; omega
          have h41 : (0x41 : UInt8) = packRex false false false true := rfl
          have hGe4 : (Reg64.ofHiLo true dst.lo).val ≥ 4 := by rw [reg_ofHiLo_eq _ _ hD]; omega
          simp only [List.cons_append, List.nil_append]; rw [h41, rexW0_decode, dW0_0F, decodeRexW0_0F_setcc cc true dst.lo hGe4 tail, reg_ofHiLo_eq _ _ hD]; rfl
    | pushReg src =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hS : src.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [decodeBytes_pushLo, reg_ofHiLo_eq _ _ hS]; rfl
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        rw [h41, rexW0_decode, decodeRexW0_pushHi, reg_ofHiLo_eq _ _ hS]; rfl
    | popReg dst =>
      simp only [encodeInstRaw, List.append_assoc, List.cons_append, List.nil_append]
      cases hD : dst.hi
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [decodeBytes_popLo, reg_ofHiLo_eq _ _ hD]; rfl
      · have h41 : (0x41 : UInt8) = packRex false false false true := rfl
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        rw [h41, rexW0_decode, decodeRexW0_popHi, reg_ofHiLo_eq _ _ hD]; rfl
    | pushImm8 imm =>
      simp only [encodeInstRaw, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dNR_6A, ofNat_encodeU8]
    | pushImm32 imm =>
      simp only [X64Inst.wfInst, Bool.not_eq_true'] at hWf
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dNR_68]; simp [decodeU32LE_encodeU32LE, hWf]
    | gsLoad64 dst off =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dB_65, dGS_rex _ _ _ _ _ _ _ _ (Or.inl rfl)]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | gsStore64 off src =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [dB_65, dGS_rex _ _ _ _ _ _ _ _ (Or.inr rfl)]; simp [unpackModRM_packModRM, decodeU32LE_encodeU32LE, Reg64.ofHiLo_hi_lo]
    | gsStoreImm64 off imm | gsCmpStk off =>
      simp only [encodeInstRaw, encodeU32LE, List.cons_append, List.nil_append, List.length_cons, List.length_nil]; rw [dB_65]
      simp [decodeGS, decodeU32LE_encodeU32LE]
    | nop k => exact decodeBytes_nop k tail
  · contradiction

/-- Forward canonical round-trip theorem on exact byte lists (`0 sorry`). -/
theorem decode_encode_roundtrip (ins : X64Inst) (bs : List UInt8)
    (hEnc : encodeInst ins = some bs) :
    decodeBytes bs = some (ins, bs.length) := by
  have h := decode_encode_roundtrip_append ins bs [] hEnc
  simpa using h

/-! ### 8. Backward Canonicality Lemmas & `encode_decode_canonical` (`0 sorry`) -/

private theorem decodeCcOffset?_eq (base : Nat) (b : UInt8) (cc : CondCode)
    (h : decodeCcOffset? base b = some cc) : UInt8.ofNat (base + cc.val) = b := by
  unfold decodeCcOffset? at h
  split at h
  · rename_i hRng
    injection h with hEq; subst hEq
    have : base + (b.toNat - base) = b.toNat := by omega
    simp only [this, UInt8.ofNat_toNat]
  · contradiction

private theorem decodeRegOffset?_eq (base : Nat) (b : UInt8) (lo : BitVec 3)
    (h : decodeRegOffset? base b = some lo) : UInt8.ofNat (base + lo.toNat) = b := by
  unfold decodeRegOffset? at h
  split at h
  · rename_i hRng
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
    injection h with hEq; subst hEq
    have hSub : (BitVec.ofNat 3 (b.toNat - base)).toNat = b.toNat - base := by
      simp [Nat.mod_eq_of_lt (by omega : b.toNat - base < 8)]
    rw [hSub]
    have : base + (b.toNat - base) = b.toNat := by omega
    rw [this, UInt8.ofNat_toNat]
  · contradiction

private theorem encodeAluRR64Op_decode (b : UInt8) (op : AluRROp)
    (h : decodeAluRR64Op? b = some op) : encodeAluRR64Op op = b := by
  unfold decodeAluRR64Op? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem encodeAlu32RROp_decode (b : UInt8) (op : Alu32RROp)
    (h : decodeAlu32RROp? b = some op) : encodeAlu32RROp op = b := by
  unfold decodeAlu32RROp? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem encodeRmwAluOp_decode (b : UInt8) (op : RmwAluOp)
    (h : decodeRmwAluOp? b = some op) : encodeRmwAluOp op = b := by
  unfold decodeRmwAluOp? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem encodeAluRIOpExt_decode (e : BitVec 3) (op : AluRIOp)
    (h : decodeAluRIOpExt? e = some op) : encodeAluRIOpExt op = e := by
  unfold decodeAluRIOpExt? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem encodeUnary64Ext_decode (e : BitVec 3) (op : Unary64Op)
    (h : decodeUnary64Ext? e = some op) : encodeUnary64Ext op = e := by
  unfold decodeUnary64Ext? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem encodeShiftExt_decode (e : BitVec 3) (op : ShiftOp)
    (h : decodeShiftExt? e = some op) : encodeShiftExt op = e := by
  unfold decodeShiftExt? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem encodeShift32Ext_decode (e : BitVec 3) (op : Shift32Op)
    (h : decodeShift32Ext? e = some op) : encodeShift32Ext op = e := by
  unfold decodeShift32Ext? at h; split at h <;> (try contradiction) <;> (injection h with he; subst he; rfl)

private theorem take_add_cons {α} (x : α) (xs : List α) (k : Nat) :
    (x :: xs).take (1 + k) = x :: xs.take k := by
  rw [Nat.add_comm]; rfl

private theorem take_add2_cons {α} (x y : α) (xs : List α) (k : Nat) :
    (x :: y :: xs).take (2 + k) = x :: y :: xs.take k := by
  rw [Nat.add_comm]; rfl

private theorem take_add3_cons {α} (x y z : α) (xs : List α) (k : Nat) :
    (x :: y :: z :: xs).take (3 + k) = x :: y :: z :: xs.take k := by
  rw [Nat.add_comm]; rfl

private theorem take_mem_append_len (bs rest suf : List UInt8) (mLen k : Nat)
    (hSplit : bs = bs.take mLen ++ rest) (hLen : (bs.take mLen).length = mLen)
    (hPref : rest.take k = suf) :
    bs.take (mLen + k) = bs.take mLen ++ suf := by
  have h0 : bs.take (mLen + k) = (bs.take mLen ++ rest).take (mLen + k) := congrArg (List.take (mLen + k)) hSplit
  rw [h0, List.take_append, hLen]
  have h1 : List.take (mLen + k) (List.take mLen bs) = List.take mLen bs :=
    List.take_of_length_le (by omega)
  have h2 : mLen + k - mLen = k := by omega
  rw [h1, h2, hPref]

private theorem decodeDispCanon_len_le (mod : BitVec 2) (bl : BitVec 3)
    (bs : List UInt8) (disp : BitVec 32) (dLen : Nat) (rest : List UInt8)
    (h : decodeDispCanon mod bl bs = some (disp, dLen, rest)) : dLen ≤ bs.length := by
  unfold decodeDispCanon at h
  split at h
  · split at h; · contradiction
    · injection h with hp; have hl : dLen = 0 := (congrArg (fun x => x.2.1) hp).symm; omega
  · split at h
    · cases bs with
      | nil => simp at h
      | cons a1 t1 =>
        simp only at h; split at h; · contradiction
        · injection h with hp; have hl : dLen = 1 := (congrArg (fun x => x.2.1) hp).symm; simp; omega
    · split at h
      · cases bs with
        | nil => simp at h
        | cons a1 t1 => cases t1 with
        | nil => simp at h
        | cons a2 t2 => cases t2 with
        | nil => simp at h
        | cons a3 t3 => cases t3 with
        | nil => simp at h
        | cons a4 t4 =>
          simp only at h; split at h; · contradiction
          · injection h with hp; have hl : dLen = 4 := (congrArg (fun x => x.2.1) hp).symm; simp; omega
      · contradiction

private theorem memTail_len_le (rexX rexB : Bool) (bs : List UInt8)
    (regLo : BitVec 3) (mem : DecodedMem) (mLen : Nat) (rest : List UInt8)
    (h : decodeMemTail rexX rexB bs = some (regLo, mem, mLen, rest)) :
    (bs.take mLen).length = mLen := by
  have hLe : mLen ≤ bs.length := by
    unfold decodeMemTail at h
    cases bs with
    | nil => simp at h
    | cons mrmB r1 =>
      simp only at h
      split at h; · contradiction
      split at h
      · cases r1 with
        | nil => simp at h
        | cons sibB r2 =>
          simp only at h
          cases hd : decodeDispCanon (unpackModRM mrmB).mod (unpackSIB sibB).base r2 with
          | none => simp [hd] at h
          | some p =>
            obtain ⟨d, dLen, r3⟩ := p
            have hDLe := decodeDispCanon_len_le _ _ _ _ _ _ hd
            simp only [hd] at h
            split at h
            · split at h
              · injection h with hp; have hl : mLen = 2 + dLen := (congrArg (fun x => x.2.2.1) hp).symm; simp; omega
              · contradiction
            · injection h with hp; have hl : mLen = 2 + dLen := (congrArg (fun x => x.2.2.1) hp).symm; simp; omega
      · split at h; · contradiction
        cases hd : decodeDispCanon (unpackModRM mrmB).mod (unpackModRM mrmB).rm r1 with
        | none => simp [hd] at h
        | some p =>
          obtain ⟨d, dLen, r2⟩ := p
          have hDLe := decodeDispCanon_len_le _ _ _ _ _ _ hd
          simp only [hd] at h
          injection h with hp; have hl : mLen = 1 + dLen := (congrArg (fun x => x.2.2.1) hp).symm; simp; omega
  simp [hLe]

private theorem bwd_decodeGS (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decodeGS rs = some (ins, n)) :
    encodeInst ins = some ((0x65 :: rs).take n) := by
  unfold decodeGS at h
  split at h
  · injection h with hP; cases hP
    simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeU32LE_decodeU32LE]
  · injection h with hP; cases hP
    simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeU32LE_decodeU32LE]
  · rename_i rexB opc mrmB o0 o1 o2 o3 _ _ _
    cases hrx : unpackRex? rexB with
    | none => simp [hrx] at h
    | some rx =>
      have hPR := packRex_unpackRex rexB rx hrx
      simp only [hrx] at h
      split at h
      · rename_i hRx
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRx
        split at h
        · rename_i hM
          simp only [Bool.and_eq_true, beq_iff_eq] at hM
          have hMrm : packModRM 0#2 (unpackModRM mrmB).reg 4#3 = mrmB := by
            rw [← hM.1, ← hM.2]; exact packModRM_unpackModRM mrmB
          have hRexEq : packRex true rx.r false false = rexB := by
            rw [hRx.1.1, hRx.1.2, hRx.2] at hPR; exact hPR
          split at h
          · injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
          · injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
          · contradiction
        · contradiction
      · contradiction
  · contradiction

private theorem encodeU8_toBitVec (b : UInt8) : encodeU8 b.toBitVec = b := rfl

/-- Helper: a REX byte with `w` fixed and `x` cleared. -/
private theorem rex_noX {b0 : UInt8} {w r x b W : Bool} (hPR : packRex w r x b = b0) (hW : w = W)
    (hX : x = false) : packRex W r false b = b0 := by
  subst hW hX; exact hPR

/-- Helper: a REX byte with `w` fixed and `r`, `x` cleared. -/
private theorem rex_noRX {b0 : UInt8} {w r x b W : Bool} (hPR : packRex w r x b = b0) (hW : w = W)
    (hR : r = false) (hX : x = false) : packRex W false false b = b0 := by
  subst hW hR hX; exact hPR

/-- Helper: a register-direct (`mod = 3`) ModRM byte re-encodes to itself. -/
private theorem packModRM_mod3 {b : UInt8} (hM : ((unpackModRM b).mod == 3#2) = true) :
    packModRM 3#2 (unpackModRM b).reg (unpackModRM b).rm = b := by
  rw [<- (beq_iff_eq.mp hM)]; exact packModRM_unpackModRM b

private theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all
private theorem or_l_false {a b : Bool} (h : ¬ (a || b) = true) : a = false := by cases a <;> simp_all
private theorem or_r_false {a b : Bool} (h : ¬ (a || b) = true) : b = false := by cases b <;> simp_all
private theorem or3_1_false {a b c : Bool} (h : ¬ (a || b || c) = true) : a = false := by cases a <;> simp_all
private theorem or3_2_false {a b c : Bool} (h : ¬ (a || b || c) = true) : b = false := by cases b <;> simp_all
private theorem or3_3_false {a b c : Bool} (h : ¬ (a || b || c) = true) : c = false := by cases c <;> simp_all
private theorem or3_3_true {a b c : Bool} (h : ¬ (a || b || !c) = true) : c = true := by cases c <;> simp_all
private theorem or_not_true {a : Bool} (h : ¬ (!a) = true) : a = true := by cases a <;> simp_all

private theorem bwd_decodeMem_imm1 (rexX rexB : Bool) (tail : List UInt8) (regExp : BitVec 3)
    (a : BaseDisp) (mLen : Nat) (i0 : UInt8) (r2 : List UInt8)
    (hm : decodeMemTail rexX rexB tail = some (regExp, .baseDisp a, mLen, i0 :: r2)) :
    rexX = false ∧ a.base.hi = rexB ∧ encodeBaseDispTail regExp a ++ [i0] = tail.take (mLen + 1) := by
  have ⟨⟨hX, hB, hEnc⟩, hSplit⟩ := encodeMemTail_decodeMemTail rexX rexB tail regExp (.baseDisp a) mLen (i0 :: r2) hm
  have hLen := memTail_len_le rexX rexB tail regExp (.baseDisp a) mLen (i0 :: r2) hm
  have hTake := take_mem_append_len tail (i0 :: r2) [i0] mLen 1 hSplit hLen rfl
  exact ⟨hX, hB, by rw [hEnc, ← hTake]⟩

private theorem bwd_decodeMem_imm2 (rexX rexB : Bool) (tail : List UInt8) (regExp : BitVec 3)
    (a : BaseDisp) (mLen : Nat) (i0 i1 : UInt8) (r2 : List UInt8)
    (hm : decodeMemTail rexX rexB tail = some (regExp, .baseDisp a, mLen, i0 :: i1 :: r2)) :
    rexX = false ∧ a.base.hi = rexB ∧ encodeBaseDispTail regExp a ++ [i0, i1] = tail.take (mLen + 2) := by
  have ⟨⟨hX, hB, hEnc⟩, hSplit⟩ := encodeMemTail_decodeMemTail rexX rexB tail regExp (.baseDisp a) mLen (i0 :: i1 :: r2) hm
  have hLen := memTail_len_le rexX rexB tail regExp (.baseDisp a) mLen (i0 :: i1 :: r2) hm
  have hTake := take_mem_append_len tail (i0 :: i1 :: r2) [i0, i1] mLen 2 hSplit hLen rfl
  exact ⟨hX, hB, by rw [hEnc, ← hTake]⟩

private theorem bwd_decodeMem_imm4 (rexX rexB : Bool) (tail : List UInt8) (regExp : BitVec 3)
    (a : BaseDisp) (mLen : Nat) (i0 i1 i2 i3 : UInt8) (r2 : List UInt8)
    (hm : decodeMemTail rexX rexB tail = some (regExp, .baseDisp a, mLen, i0 :: i1 :: i2 :: i3 :: r2)) :
    rexX = false ∧ a.base.hi = rexB ∧ encodeBaseDispTail regExp a ++ [i0, i1, i2, i3] = tail.take (mLen + 4) := by
  have ⟨⟨hX, hB, hEnc⟩, hSplit⟩ := encodeMemTail_decodeMemTail rexX rexB tail regExp (.baseDisp a) mLen (i0 :: i1 :: i2 :: i3 :: r2) hm
  have hLen := memTail_len_le rexX rexB tail regExp (.baseDisp a) mLen (i0 :: i1 :: i2 :: i3 :: r2) hm
  have hTake := take_mem_append_len tail (i0 :: i1 :: i2 :: i3 :: r2) [i0, i1, i2, i3] mLen 4 hSplit hLen rfl
  exact ⟨hX, hB, by rw [hEnc, ← hTake]⟩

private theorem bwd_decode66Body (hasRex : Bool) (rx : Rex) (pfxLen : Nat) (bs : List UInt8)
    (ins : X64Inst) (n : Nat)
    (h : decode66Body hasRex rx pfxLen bs = some (ins, n))
    (hPfx : if hasRex then pfxLen = 2 else pfxLen = 1 ∧ rx = { w := false, r := false, x := false, b := false }) :
    encodeInst ins = some ((if hasRex then [0x66, packRex rx.w rx.r rx.x rx.b] else [0x66]) ++ bs.take (n - pfxLen))
      ∧ pfxLen ≤ n := by
  unfold decode66Body at h
  split at h
  · rename_i tail
    split at h; · contradiction
    · rename_i hOk
      have hW : rx.w = false := by cases h1 : rx.w <;> simp_all
      have hX : rx.x = false := by cases h1 : rx.x <;> simp_all
      cases hm : decodeMemTail false rx.b tail with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
        cases mem with | sibDisp _ => simp at h | baseDisp a =>
        simp only at h; injection h with hP; cases hP
        have ⟨⟨_, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false rx.b tail regLo (.baseDisp a) mLen rest hm
        refine ⟨?_, by omega⟩
        cases hasRex
        · obtain ⟨rfl, rfl⟩ := hPfx
          have hSub : 1 + 1 + mLen - 1 = 1 + mLen := by omega
          rw [hSub, take_add_cons, ← hEncT]
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi]
        · subst hPfx
          have hRB : (rx.r || rx.b) = true := by
            cases h1 : rx.r <;> cases h2 : rx.b
            · simp [h1, h2] at hOk
            · rfl
            · rfl
            · rfl
          have hSub : 2 + 1 + mLen - 2 = 1 + mLen := by omega
          rw [hSub, take_add_cons, ← hEncT]
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hW, hX, hRB]
  · rename_i tail
    split at h; · contradiction
    · rename_i hOk
      have hW : rx.w = false := by cases h1 : rx.w <;> simp_all
      have hX : rx.x = false := by cases h1 : rx.x <;> simp_all
      have hR : rx.r = false := by cases h1 : rx.r <;> simp_all
      split at h
      · rename_i _ a mLen i0 rest2 hm
        injection h with hP; cases hP
        have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm1 false rx.b tail 7#3 a mLen i0 rest2 hm
        refine ⟨?_, by omega⟩
        cases hasRex
        · obtain ⟨rfl, rfl⟩ := hPfx
          have hSub : 1 + 1 + mLen + 1 - 1 = 1 + (mLen + 1) := by omega
          rw [hSub, take_add_cons, ← hMT]
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, encodeU8_toBitVec]
        · subst hPfx
          have hB : rx.b = true := by
            cases h1 : rx.b
            · simp [h1] at hOk
            · rfl
          have hSub : 2 + 1 + mLen + 1 - 2 = 1 + (mLen + 1) := by omega
          have h41 : packRex false false false true = 0x41 := rfl
          rw [hSub, take_add_cons, ← hMT]
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hW, hX, hR, hB, hBHi, h41, encodeU8_toBitVec]
      · contradiction
  · rename_i tail
    split at h; · contradiction
    · rename_i hOk
      have hW : rx.w = false := by cases h1 : rx.w <;> simp_all
      have hX : rx.x = false := by cases h1 : rx.x <;> simp_all
      have hR : rx.r = false := by cases h1 : rx.r <;> simp_all
      split at h
      · rename_i _ a mLen i0 i1 rest2 hm
        dsimp only at h; split at h
        · contradiction
        · rename_i hNotI8
          have hNotI8B := bool_eq_false_of_ne_true hNotI8
          injection h with hP; cases hP
          have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm2 false rx.b tail 7#3 a mLen i0 i1 rest2 hm
          refine ⟨?_, by omega⟩
          cases hasRex
          · obtain ⟨rfl, rfl⟩ := hPfx
            have hSub : 1 + 1 + mLen + 2 - 1 = 1 + (mLen + 2) := by omega
            rw [hSub, take_add_cons, ← hMT]
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, hNotI8B, encodeU16LE_decodeU16LE]
          · subst hPfx
            have hB : rx.b = true := by
              cases h1 : rx.b
              · simp [h1] at hOk
              · rfl
            have hSub : 2 + 1 + mLen + 2 - 2 = 1 + (mLen + 2) := by omega
            have h41 : packRex false false false true = 0x41 := rfl
            rw [hSub, take_add_cons, ← hMT]
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hW, hX, hR, hB, hBHi, h41, hNotI8B, encodeU16LE_decodeU16LE]
      · contradiction
  · contradiction

private theorem bwd_decode66 (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decode66 rs = some (ins, n)) :
    encodeInst ins = some ((0x66 :: rs).take n) := by
  unfold decode66 at h
  split at h
  iterate 4
    . injection h with hP; cases hP; rfl
  · rename_i b1 rest1 _ _ _ _
    cases hrx : unpackRex? b1 with
    | some rx =>
      simp only [hrx] at h
      have ⟨hEnc, hGe⟩ := bwd_decode66Body true rx 2 rest1 ins n h rfl
      rw [packRex_unpackRex b1 rx hrx] at hEnc
      have hTake : (0x66 :: b1 :: rest1).take n = [0x66, b1] ++ rest1.take (n - 2) := by
        calc (0x66 :: b1 :: rest1).take n
            = (0x66 :: b1 :: rest1).take (2 + (n - 2)) := congrArg (List.take · _) (by omega)
          _ = [0x66, b1] ++ rest1.take (n - 2) := take_add2_cons _ _ _ _
      rwa [hTake]
    | none =>
      simp only [hrx] at h
      have ⟨hEnc, hGe⟩ := bwd_decode66Body false { w := false, r := false, x := false, b := false } 1 (b1 :: rest1) ins n h ⟨rfl, rfl⟩
      have hTake : (0x66 :: b1 :: rest1).take n = [0x66] ++ (b1 :: rest1).take (n - 1) := by
        calc (0x66 :: b1 :: rest1).take n
            = (0x66 :: b1 :: rest1).take (1 + (n - 1)) := congrArg (List.take · _) (by omega)
          _ = [0x66] ++ (b1 :: rest1).take (n - 1) := take_add_cons _ _ _
      rwa [hTake]
  · contradiction

private theorem bwd_decodeF3 (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decodeF3 rs = some (ins, n)) :
    encodeInst ins = some ((0xF3 :: rs).take n) := by
  unfold decodeF3 at h
  split at h
  · injection h with hP; cases hP; rfl
  · rename_i rexB opc2 mrmB _ _
    cases hrx : unpackRex? rexB with
    | none => simp [hrx] at h
    | some rx =>
      have hPR := packRex_unpackRex rexB rx hrx
      simp only [hrx] at h
      split at h
      · rename_i hRx
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRx
        split at h
        · rename_i hM
          have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
          have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by
            rw [← hM']; exact packModRM_unpackModRM mrmB
          have hRexEq : packRex true rx.r false rx.b = rexB := by
            rw [hRx.1, hRx.2] at hPR; exact hPR
          split at h
          · injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
          · injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
          · contradiction
        · contradiction
      · contradiction
  · contradiction

private theorem bwd_decodeVexC4 (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decodeVexC4 rs = some (ins, n)) :
    encodeInst ins = some ((0xC4 :: rs).take n) := by
  cases rs with
  | nil => simp [decodeVexC4] at h
  | cons b1 r1 => cases r1 with
  | nil => simp [decodeVexC4] at h
  | cons b2 r2 => cases r2 with
  | nil => simp [decodeVexC4] at h
  | cons opc r3 => cases r3 with
  | nil => simp [decodeVexC4] at h
  | cons mrmB r4 =>
    by_cases hF7 : opc = 0xF7
    · subst hF7
      simp only [decodeVexC4] at h
      have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
      have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
        obtain ⟨⟨⟨⟨hM5, hXInv⟩, hW⟩, hL⟩, hMod3⟩ := hCond
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by
          rw [← hMod3]; exact packModRM_unpackModRM mrmB
        have hB1Eq : UInt8.ofNat ((if (!((b1.toNat / 128) % 2 == 1)) then 0 else 128) + 64 + (if (!((b1.toNat / 32) % 2 == 1)) then 0 else 32) + 2) = b1 := by
          have hEq : (if (!((b1.toNat / 128) % 2 == 1)) = true then 0 else 128) + 64 + (if (!((b1.toNat / 32) % 2 == 1)) = true then 0 else 32) + 2 = b1.toNat := by
            cases h1 : ((b1.toNat / 128) % 2 == 1) <;> cases h2 : ((b1.toNat / 32) % 2 == 1) <;> (simp_all; omega)
          rw [hEq, UInt8.ofNat_toNat]
        have hB2Eq (pp : Nat) (hpp : b2.toNat % 4 = pp) :
            UInt8.ofNat (128 + (15 - (15 - (b2.toNat / 8) % 16)) * 8 + pp) = b2 := by
          have hEq : 128 + (15 - (15 - (b2.toNat / 8) % 16)) * 8 + pp = b2.toNat := by
            have : b2.toNat / 4 % 2 = 0 := by
              cases hc : (b2.toNat / 4 % 2 == 1)
              · simp only [beq_eq_false_iff_ne] at hc; omega
              · exact absurd hc (by simp [hL])
            omega
          rw [hEq, UInt8.ofNat_toNat]
        cases hpp : b2.toNat % 4 with
        | zero => simp [hpp] at h
        | succ k => cases k with
          | zero =>
            simp only [hpp] at h; injection h with hP; cases hP
            simp only [encodeInst, X64Inst.wfInst, ↓reduceIte, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, hB1Eq, hB2Eq 1 hpp]; rfl
          | succ k => cases k with
            | zero =>
              simp only [hpp] at h; injection h with hP; cases hP
              simp only [encodeInst, X64Inst.wfInst, ↓reduceIte, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, hB1Eq, hB2Eq 2 hpp]; rfl
            | succ k => cases k with
              | zero =>
                simp only [hpp] at h; injection h with hP; cases hP
                simp only [encodeInst, X64Inst.wfInst, ↓reduceIte, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, hB1Eq, hB2Eq 3 hpp]; rfl
              | succ _ => simp [hpp] at h
      · contradiction
    · unfold decodeVexC4 at h; cases h2 : (opc == 0xF7) <;> (try (exact absurd (by simpa using h2) hF7)); simp [hF7] at h

private theorem reg_val_lt8_of_hi_false (r : Reg64) (h : r.hi = false) : r.val < 8 := by
  simp only [Reg64.hi, decide_eq_false_iff_not] at h; omega

private theorem reg_ofHiLo_false_val (lo : BitVec 3) : (Reg64.ofHiLo false lo).val = lo.toNat := by
  simp [Reg64.ofHiLo]

private theorem bwd_decode0FNoRex (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decode0FNoRex rs = some (ins, n)) :
    encodeInst ins = some ((0x0F :: rs).take n) := by
  unfold decode0FNoRex at h
  split at h
  iterate 5
    . injection h with hP; cases hP; rfl
  · rename_i mrmB _
    dsimp only at h; split at h
    · rename_i hM
      have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
      have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← hM']; exact packModRM_unpackModRM mrmB
      injection h with hP; cases hP
      simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
    · contradiction
  · rename_i tail
    cases tail with
    | nil => simp at h
    | cons mrmB t1 =>
      simp only at h; split at h
      · rename_i hM
        split at h
        · rename_i hC
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
          have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
          have hMrm : packModRM 3#2 (unpackModRM mrmB).rm (unpackModRM mrmB).rm = mrmB := by
            have := packModRM_unpackModRM mrmB; rwa [hM', hC.1] at this
          injection h with hP; cases hP
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, reg_ofHiLo_false_val, hC.2, Reg64.lo_ofHiLo, hMrm]
        · contradiction
      · cases hm : decodeMemTail false false (mrmB :: t1) with
        | none => simp [hm] at h
        | some p =>
          obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
          cases mem with | sibDisp _ => simp at h | baseDisp a =>
          simp only at h; injection h with hP; cases hP
          have ⟨⟨_, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false (mrmB :: t1) regLo (.baseDisp a) mLen rest hm
          have hBLt : a.base.val < 8 := reg_val_lt8_of_hi_false a.base hBHi
          have hDLt : (Reg64.ofHiLo false regLo).val < 8 := by simp [Reg64.ofHiLo]; exact regLo.isLt
          rw [take_add2_cons, ← hEncT]
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hDLt, hBLt, Reg64.lo_ofHiLo]
  · rename_i tail
    cases hm : decodeMemTail false false tail with
    | none => simp [hm] at h
    | some p =>
      obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
      cases mem with | sibDisp _ => simp at h | baseDisp a =>
      simp only at h; injection h with hP; cases hP
      have ⟨⟨_, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false tail regLo (.baseDisp a) mLen rest hm
      have hBLt : a.base.val < 8 := reg_val_lt8_of_hi_false a.base hBHi
      have hDLt : (Reg64.ofHiLo false regLo).val < 8 := by simp [Reg64.ofHiLo]; exact regLo.isLt
      rw [take_add2_cons, ← hEncT]
      simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hDLt, hBLt, Reg64.lo_ofHiLo]
  · rename_i opc2 tail _ _ _ _ _ _ _ _
    cases hc1 : decodeCcOffset? 0x80 opc2 with
    | some cc =>
      simp only [hc1] at h
      match tail with
      | r0 :: r1 :: r2 :: r3 :: _ =>
        simp only at h; injection h with hP; cases hP
        simp [encodeInst, X64Inst.wfInst, encodeInstRaw, decodeCcOffset?_eq 0x80 opc2 cc hc1, encodeU32LE_decodeU32LE]
      | [] | [_] | [_, _] | [_, _, _] =>
        have hLt90 : opc2.toNat < 0x90 := by
          unfold decodeCcOffset? at hc1
          split at hc1
          · omega
          · contradiction
        have hc2 : decodeCcOffset? 0x90 opc2 = none := by
          unfold decodeCcOffset?
          split
          · omega
          · rfl
        have hr : decodeRegOffset? 0xC8 opc2 = none := by
          unfold decodeRegOffset?
          split
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
          · rfl
        simp [hc2, hr] at h
    | none =>
      simp only [hc1] at h
      cases hc2 : decodeCcOffset? 0x90 opc2 with
      | some cc =>
        simp only [hc2] at h
        cases tail with
        | nil =>
          simp only at h
          cases hr : decodeRegOffset? 0xC8 opc2 with
          | none => simp [hr] at h
          | some lo => simp only [hr] at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xC8 opc2 lo hr]
        | cons mrmB _ =>
          simp only at h; split at h
          · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
            have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hC.1.1, ← hC.1.2]; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, decodeCcOffset?_eq 0x90 opc2 cc hc2, reg_ofHiLo_false_val, hC.2, Reg64.lo_ofHiLo, hMrm]
          · contradiction
      | none =>
        simp only [hc2] at h
        cases hr : decodeRegOffset? 0xC8 opc2 with
        | none => simp [hr] at h
        | some lo =>
          simp only [hr] at h; injection h with hP; cases hP
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xC8 opc2 lo hr]
  · contradiction

private theorem bwd_decodeNoRex (b0 : UInt8) (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decodeNoRex b0 rs = some (ins, n)) :
    encodeInst ins = some ((b0 :: rs).take n) := by
  unfold decodeNoRex at h
  split at h
  · exact bwd_decode0FNoRex rs ins n h
  · injection h with hP; cases hP; rfl
  · injection h with hP; cases hP; rfl
  · injection h with hP; cases hP; rfl
  · cases rs with | nil => simp at h | cons r0 _ => simp only at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeU8_toBitVec]
  · cases rs with | nil => simp at h | cons r0 t1 => cases t1 with | nil => simp at h | cons r1 t2 => cases t2 with | nil => simp at h | cons r2 t3 => cases t3 with | nil => simp at h | cons r3 _ => simp only at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeU32LE_decodeU32LE]
  · cases rs with | nil => simp at h | cons r0 t1 => cases t1 with | nil => simp at h | cons r1 t2 => cases t2 with | nil => simp at h | cons r2 t3 => cases t3 with | nil => simp at h | cons r3 _ => simp only at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeU32LE_decodeU32LE]
  · cases rs with | nil => simp at h | cons i0 _ => simp only at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeU8_toBitVec]
  · cases rs with | nil => simp at h | cons i0 t1 => cases t1 with | nil => simp at h | cons i1 t2 => cases t2 with | nil => simp at h | cons i2 t3 => cases t3 with | nil => simp at h | cons i3 _ =>
    simp only at h; split at h
    · contradiction
    · rename_i hNI; have hNIB := bool_eq_false_of_ne_true hNI; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hNIB, encodeU32LE_decodeU32LE]
  · cases rs with | nil => simp at h | cons i0 _ =>
    simp only at h; split at h
    · rename_i hLe; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.rax, hLe, encodeU8_toBitVec]
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons i0 _ =>
    simp only at h; split at h
    · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
      have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hC.1.1.1.1, ← hC.1.1.1.2]; exact packModRM_unpackModRM mrmB
      have hNe0 : ((Reg64.ofHiLo false (unpackModRM mrmB).rm).val == 0) = false := by simp [Reg64.ofHiLo]; omega
      injection h with hP; cases hP
      simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, reg_ofHiLo_false_val, hC.1.2, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec]; omega
    · contradiction
  · cases rs with | nil => simp at h | cons i0 t1 => cases t1 with | nil => simp at h | cons i1 t2 => cases t2 with | nil => simp at h | cons i2 t3 => cases t3 with | nil => simp at h | cons i3 _ =>
    simp only at h; split at h
    · contradiction
    · rename_i hNI; have hNIB := bool_eq_false_of_ne_true hNI; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.rax, hNIB, encodeU32LE_decodeU32LE]
  · cases rs with | nil => simp at h | cons i0 t1 => cases t1 with | nil => simp at h | cons i1 t2 => cases t2 with | nil => simp at h | cons i2 t3 => cases t3 with | nil => simp at h | cons i3 _ =>
    simp only at h; split at h
    · contradiction
    · rename_i hC
      have hNIB : X64Inst.i8Fits32 (decodeU32LE i0 i1 i2 i3) = false := or_l_false hC
      have hLt : X64Inst.lt2p31 (decodeU32LE i0 i1 i2 i3) = true := by simpa using or_r_false hC
      injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.rax, hNIB, hLt, encodeU32LE_decodeU32LE]
  · split at h
    · rename_i _ a mLen i0 r2 hm
      injection h with hP; cases hP
      have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm1 false false rs 7#3 a mLen i0 r2 hm
      have hAssoc : 1 + mLen + 1 = 1 + (mLen + 1) := by omega
      rw [hAssoc, take_add_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, encodeU8_toBitVec]
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB tail =>
    simp only at h; split at h
    · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
      cases tail with | nil => simp at h | cons i0 _ =>
      simp only at h; split at h
      · rename_i hR0; have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using hR0 : (unpackModRM mrmB).reg = 0#3)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec]
      · split at h
        · rename_i _ hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
          have hMrm : packModRM 3#2 4#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← hC.1]; exact packModRM_unpackModRM mrmB
          have hDLt : (Reg64.ofHiLo false (unpackModRM mrmB).rm).val < 8 := by simp [Reg64.ofHiLo]; exact (unpackModRM mrmB).rm.isLt
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hDLt, hC.2, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec]
        · contradiction
    · split at h
      · rename_i _ a mLen i0 r2 hm
        injection h with hP; cases hP
        have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm1 false false (mrmB :: tail) 7#3 a mLen i0 r2 hm
        have hAssoc : 1 + mLen + 1 = 1 + (mLen + 1) := by omega
        rw [hAssoc, take_add_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, encodeU8_toBitVec]
      · contradiction
  · cases rs with | nil => simp at h | cons mrmB tail =>
    simp only at h; split at h
    · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
      cases tail with | nil => simp at h | cons i0 t1 => cases t1 with | nil => simp at h | cons i1 t2 => cases t2 with | nil => simp at h | cons i2 t3 => cases t3 with | nil => simp at h | cons i3 _ =>
      simp only at h; split at h; · contradiction
      · rename_i hNotZeroI8
        have hRmNe0 : (unpackModRM mrmB).rm ≠ 0#3 := by intro he; exact hNotZeroI8 (by simp [he])
        have hValNe0 : ((Reg64.ofHiLo false (unpackModRM mrmB).rm).val == 0) = false := by
          simp only [beq_eq_false_iff_ne, Reg64.ofHiLo]; intro hz; apply hRmNe0; apply BitVec.eq_of_toNat_eq; simpa using hz
        have hNIB : X64Inst.i8Fits32 (decodeU32LE i0 i1 i2 i3) = false := or_r_false hNotZeroI8
        split at h
        · rename_i hR0; have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using hR0 : (unpackModRM mrmB).reg = 0#3)]; exact packModRM_unpackModRM mrmB
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hNIB, hValNe0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU32LE_decodeU32LE]
        · split at h
          · rename_i _ hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
            have hMrm : packModRM 3#2 4#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← hC.1]; exact packModRM_unpackModRM mrmB
            have hDLt : (Reg64.ofHiLo false (unpackModRM mrmB).rm).val < 8 := by simp [Reg64.ofHiLo]; exact (unpackModRM mrmB).rm.isLt
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hDLt, hNIB, hC.2, hValNe0, Reg64.lo_ofHiLo, hMrm, encodeU32LE_decodeU32LE]
          · contradiction
    · split at h
      · rename_i _ a mLen i0 i1 i2 i3 r2 hm
        split at h
        · contradiction
        · rename_i hNI; have hNIB := bool_eq_false_of_ne_true hNI
          injection h with hP; cases hP
          have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm4 false false (mrmB :: tail) 7#3 a mLen i0 i1 i2 i3 r2 hm
          have hAssoc : 1 + mLen + 4 = 1 + (mLen + 4) := by omega
          rw [hAssoc, take_add_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, hNIB, encodeU32LE_decodeU32LE]
      · contradiction
  · cases rs with | nil => simp at h | cons mrmB tail =>
    simp only at h; split at h
    . rename_i hM; have hMrm := packModRM_mod3 hM
      injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
    · cases hm : decodeMemTail false false (mrmB :: tail) with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
        cases mem with
        | baseDisp a => simp only at h; injection h with hP; cases hP; have ⟨⟨_, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false (mrmB :: tail) regLo (.baseDisp a) mLen rest hm; rw [take_add_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi]
        | sibDisp a  => simp only at h; injection h with hP; cases hP; have ⟨⟨hWfA, hIHi, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false (mrmB :: tail) regLo (.sibDisp a) mLen rest hm; rw [take_add_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi]
  · cases hm : decodeMemTail false false rs with
    | none => simp [hm] at h
    | some p =>
      obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
      cases mem with
      | baseDisp a => simp only at h; injection h with hP; cases hP; have ⟨⟨_, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false rs regLo (.baseDisp a) mLen rest hm; rw [take_add_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi]
      | sibDisp a  => simp only at h; injection h with hP; cases hP; have ⟨⟨hWfA, hIHi, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false rs regLo (.sibDisp a) mLen rest hm; rw [take_add_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi]
  · cases hm : decodeMemTail false false rs with
    | none => simp [hm] at h
    | some p =>
      obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
      cases mem with
      | baseDisp a => simp only at h; injection h with hP; cases hP; have ⟨⟨_, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false rs regLo (.baseDisp a) mLen rest hm; rw [take_add_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi]
      | sibDisp a  => simp only at h; injection h with hP; cases hP; have ⟨⟨hWfA, hIHi, hBHi, hEncT⟩, _⟩ := encodeMemTail_decodeMemTail false false rs regLo (.sibDisp a) mLen rest hm; rw [take_add_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi]
  · cases rs with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons i0 _ =>
    simp only at h; split at h
    . rename_i hM; have hMrm := packModRM_mod3 hM
      injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec]
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons i0 t2 => cases t2 with | nil => simp at h | cons i1 t3 => cases t3 with | nil => simp at h | cons i2 t4 => cases t4 with | nil => simp at h | cons i3 _ =>
    simp only at h; split at h
    · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hC
      have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← hC.1]; exact packModRM_unpackModRM mrmB
      injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU32LE_decodeU32LE]
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB _ =>
    simp only at h; split at h
    · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
      cases hsh : decodeShift32Ext? (unpackModRM mrmB).reg with
      | none => simp [hsh] at h
      | some op =>
        simp only [hsh] at h; injection h with hP; cases hP
        have hMrm : packModRM 3#2 (encodeShift32Ext op) (unpackModRM mrmB).rm = mrmB := by
          rw [encodeShift32Ext_decode _ _ hsh, ← hM']; exact packModRM_unpackModRM mrmB
        simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons c0 _ =>
    simp only at h; split at h
    · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
      split at h
      · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        have hMrm : packModRM 3#2 1#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← hC.1]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec]
      · cases hsh : decodeShift32Ext? (unpackModRM mrmB).reg with
        | none => simp [hsh] at h
        | some op =>
          simp only [hsh] at h; split at h
          · rename_i hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
            have hMrm : packModRM 3#2 (encodeShift32Ext op) (unpackModRM mrmB).rm = mrmB := by rw [encodeShift32Ext_decode _ _ hsh, ← hM']; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.1, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec]
          · contradiction
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB _ =>
    simp only at h; split at h
    · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
      have hMrm : packModRM 3#2 6#3 (unpackModRM mrmB).rm = mrmB := by rw [← hC.1, ← hC.2]; exact packModRM_unpackModRM mrmB
      injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
    · contradiction
  · cases rs with | nil => simp at h | cons mrmB _ =>
    simp only at h; split at h
    · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
      split at h
      · rename_i h2; have hMrm : packModRM 3#2 2#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using h2 : (unpackModRM mrmB).reg = 2#3)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
      · split at h
        · rename_i _ h4; have hMrm : packModRM 3#2 4#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using h4 : (unpackModRM mrmB).reg = 4#3)]; exact packModRM_unpackModRM mrmB
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
        · contradiction
    · contradiction
  iterate 5
    . cases rs with | nil => simp at h | cons mrmB _ =>
      simp only [decodeAlu32RROp?] at h; split at h
      . rename_i hM; have hMrm := packModRM_mod3 hM
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, encodeAlu32RROp,
            Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm]
      . contradiction
  · cases hr1 : decodeRegOffset? 0x50 b0 with
    | some lo => simp only [hr1] at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0x50 b0 lo hr1]
    | none =>
      simp only [hr1] at h
      cases hr2 : decodeRegOffset? 0x58 b0 with
      | some lo => simp only [hr2] at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0x58 b0 lo hr2]
      | none =>
        simp only [hr2] at h
        cases hc : decodeCcOffset? 0x70 b0 with
        | some cc =>
          simp only [hc] at h
          cases rs with
          | cons r0 _ => simp only at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, decodeCcOffset?_eq 0x70 b0 cc hc, encodeU8_toBitVec]
          | nil =>
            simp only at h
            cases hr3 : decodeRegOffset? 0xB8 b0 with | none => simp [hr3] at h | some _ => simp [hr3] at h
        | none =>
          simp only [hc] at h
          cases hr3 : decodeRegOffset? 0xB8 b0 with
          | none => simp [hr3] at h
          | some lo =>
            simp only [hr3] at h
            cases rs with | nil => simp at h | cons i0 t1 => cases t1 with | nil => simp at h | cons i1 t2 => cases t2 with | nil => simp at h | cons i2 t3 => cases t3 with | nil => simp at h | cons i3 _ =>
            simp only at h; injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xB8 b0 lo hr3, encodeU32LE_decodeU32LE]

private theorem bwd_decodeRexW0_0F (b0 : UInt8) (rx : Rex) (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (hW : rx.w = false) (hRx : unpackRex? b0 = some rx)
    (h : decodeRexW0_0F rx rs = some (ins, n)) :
    encodeInst ins = some ((b0 :: 0x0F :: rs).take n) := by
  have hPR := packRex_unpackRex b0 rx hRx
  unfold decodeRexW0_0F at h
  split at h
  · rename_i mrmB _
    split at h
    · contradiction
    · rename_i hNX
      have hX : rx.x = false := bool_eq_false_of_ne_true hNX
      dsimp only at h; split at h
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq] at hC
        obtain ⟨⟨hMod3, hRB⟩, hRegRm⟩ := hC
        split at h
        · rename_i hGe4
          have hGe4' : (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm).val ≥ 4 := by simpa using hGe4
          have hNotLe3 : ¬ (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm).val ≤ 3 := by omega
          have hMrm : packModRM 3#2 (unpackModRM mrmB).rm (unpackModRM mrmB).rm = mrmB := by
            have := packModRM_unpackModRM mrmB; rwa [hMod3, hRegRm] at this
          injection h with hP; cases hP
          cases hB : rx.b
          · have hR : rx.r = false := by rw [hRB, hB]
            have h40 : b0 = 0x40 := by rw [← hPR, hW, hR, hX, hB]; rfl
            have hLe7 : (Reg64.ofHiLo false (unpackModRM mrmB).rm).val ≤ 7 := by simp [Reg64.ofHiLo]; have := (unpackModRM mrmB).rm.isLt; omega
            rw [hB] at hNotLe3
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hNotLe3, hLe7, Reg64.lo_ofHiLo, hMrm, h40]
          · have hR : rx.r = true := by rw [hRB, hB]
            have h45 : b0 = 0x45 := by rw [← hPR, hW, hR, hX, hB]; rfl
            have hNotLe7 : ¬ (Reg64.ofHiLo true (unpackModRM mrmB).rm).val ≤ 7 := by simp [Reg64.ofHiLo]; omega
            rw [hB] at hNotLe3
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hNotLe3, hNotLe7, Reg64.lo_ofHiLo, hMrm, h45]
        · contradiction
      · contradiction
  · rename_i mrmB _
    split at h
    · contradiction
    · rename_i hCond
      have hX : rx.x = false := or_l_false hCond
      have hRB : (rx.r || rx.b) = true := by cases hr : rx.r <;> cases hb : rx.b <;> simp_all
      dsimp only at h; split at h
      · rename_i hM
        have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← hM']; exact packModRM_unpackModRM mrmB
        have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
        injection h with hP; cases hP
        simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRB, hRexEq, hMrm]
      · contradiction
  · rename_i opc2 tail _ _
    split at h
    · contradiction
    · rename_i hNX
      have hX : rx.x = false := bool_eq_false_of_ne_true hNX
      cases hc : decodeCcOffset? 0x90 opc2 with
      | some cc =>
        simp only [hc] at h
        cases tail with
        | nil =>
          have hLt : opc2.toNat < 0xA0 := by
            unfold decodeCcOffset? at hc
            split at hc
            · omega
            · contradiction
          have hr : decodeRegOffset? 0xC8 opc2 = none := by
            unfold decodeRegOffset?; split
            · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
            · rfl
          simp [hr] at h
        | cons mrmB _ =>
          simp only at h
          split at h
          · contradiction
          · rename_i hNR
            have hR : rx.r = false := bool_eq_false_of_ne_true hNR
            split at h
            · rename_i hC
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
              have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hC.1.1, ← hC.1.2]; exact packModRM_unpackModRM mrmB
              have hNotLe3 : ¬ (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm).val ≤ 3 := by omega
              injection h with hP; cases hP
              cases hB : rx.b
              · have h40 : b0 = 0x40 := by rw [← hPR, hW, hR, hX, hB]; rfl
                have hLe7 : (Reg64.ofHiLo false (unpackModRM mrmB).rm).val ≤ 7 := by simp [Reg64.ofHiLo]; have := (unpackModRM mrmB).rm.isLt; omega
                rw [hB] at hNotLe3
                simp [encodeInst, X64Inst.wfInst, encodeInstRaw, decodeCcOffset?_eq 0x90 opc2 cc hc, hNotLe3, hLe7, Reg64.lo_ofHiLo, hMrm, h40]
              · have h41 : b0 = 0x41 := by rw [← hPR, hW, hR, hX, hB]; rfl
                have hNotLe7 : ¬ (Reg64.ofHiLo true (unpackModRM mrmB).rm).val ≤ 7 := by simp [Reg64.ofHiLo]; omega
                rw [hB] at hNotLe3
                simp [encodeInst, X64Inst.wfInst, encodeInstRaw, decodeCcOffset?_eq 0x90 opc2 cc hc, hNotLe3, hNotLe7, Reg64.lo_ofHiLo, hMrm, h41]
            · contradiction
      | none =>
        simp only [hc] at h
        cases hr : decodeRegOffset? 0xC8 opc2 with
        | none => simp [hr] at h
        | some lo =>
          simp only [hr] at h; split at h
          · rename_i hRB
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRB
            have h41 : b0 = 0x41 := by rw [← hPR, hW, hRB.1, hX, hRB.2]; rfl
            injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xC8 opc2 lo hr, h41]
          · contradiction
  · contradiction

private theorem bwd_decodeRexW0 (b0 : UInt8) (rx : Rex) (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (hW : rx.w = false) (hRx : unpackRex? b0 = some rx)
    (h : decodeRexW0 rx rs = some (ins, n)) :
    encodeInst ins = some ((b0 :: rs).take n) := by
  have hPR := packRex_unpackRex b0 rx hRx
  unfold decodeRexW0 at h
  split at h
  · rename_i tail; exact bwd_decodeRexW0_0F b0 rx tail ins n hW hRx h
  · rename_i tail
    cases hm : decodeMemTail rx.x rx.b tail with
    | none => simp [hm] at h
    | some p =>
      obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
      cases mem with
      | baseDisp a =>
        simp only at h; split at h
        · contradiction
        · rename_i hNX
          have hX : rx.x = false := bool_eq_false_of_ne_true hNX
          injection h with hP; cases hP
          have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.baseDisp a) mLen rest hm).1
          have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
          rw [take_add2_cons, ← hEncT]
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
      | sibDisp a =>
        simp only at h; injection h with hP; cases hP
        have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.sibDisp a) mLen rest hm).1
        have hRexEq : packRex false rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
        rw [take_add2_cons, ← hEncT]
        simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
  · rename_i mrmB i0 _
    split at h
    · contradiction
    · rename_i hNRX
      have hR : rx.r = false := or_l_false hNRX
      have hX : rx.x = false := or_r_false hNRX
      dsimp only at h; split at h
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        obtain ⟨⟨⟨hMod3, hReg0⟩, hGe4⟩, hI0Le⟩ := hC
        have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hMod3, ← hReg0]; exact packModRM_unpackModRM mrmB
        have hNe0 : ((Reg64.ofHiLo rx.b (unpackModRM mrmB).rm).val == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
        have hNotLe3 : ¬ (Reg64.ofHiLo rx.b (unpackModRM mrmB).rm).val ≤ 3 := by omega
        injection h with hP; cases hP
        cases hB : rx.b
        · have h40 : b0 = 0x40 := by rw [← hPR, hW, hR, hX, hB]; rfl
          have hLe7 : (Reg64.ofHiLo false (unpackModRM mrmB).rm).val ≤ 7 := by simp [Reg64.ofHiLo]; have := (unpackModRM mrmB).rm.isLt; omega
          rw [hB] at hNe0 hNotLe3
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hI0Le, hNe0, hNotLe3, hLe7, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec, h40]
        · have h41 : b0 = 0x41 := by rw [← hPR, hW, hR, hX, hB]; rfl
          have hNotLe7 : ¬ (Reg64.ofHiLo true (unpackModRM mrmB).rm).val ≤ 7 := by simp [Reg64.ofHiLo]; omega
          rw [hB] at hNe0 hNotLe3
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hI0Le, hNe0, hNotLe3, hNotLe7, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec, h41]
      · contradiction
  · rename_i opc tail _ _ _
    split at h
    · contradiction
    · rename_i hNZ
      have hNZB : (rx.r || rx.x || rx.b) = true := or_not_true hNZ
      split at h
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          split at h
          · rename_i _ a mLen i0 r2 hm
            injection h with hP; cases hP
            have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm1 false true tail 7#3 a mLen i0 r2 hm
            have hAssoc : 2 + mLen + 1 = 2 + (mLen + 1) := by omega
            rw [hAssoc, take_add2_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, encodeU8_toBitVec, h41]
          · contradiction
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases tail with | nil => simp at h | cons mrmB t2 =>
          simp only at h; split at h
          · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
            cases t2 with | nil => simp at h | cons i0 _ =>
            simp only at h; split at h
            · rename_i hR0; have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using hR0 : (unpackModRM mrmB).reg = 0#3)]; exact packModRM_unpackModRM mrmB
              injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec, h41]
            · contradiction
          · split at h
            · rename_i _ a mLen i0 r2 hm
              injection h with hP; cases hP
              have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm1 false true (mrmB :: t2) 7#3 a mLen i0 r2 hm
              have hAssoc : 2 + mLen + 1 = 2 + (mLen + 1) := by omega
              rw [hAssoc, take_add2_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, encodeU8_toBitVec, h41]
            · contradiction
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases tail with | nil => simp at h | cons mrmB t2 =>
          simp only at h; split at h
          · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
            cases t2 with | nil => simp at h | cons i0 r1 => cases r1 with | nil => simp at h | cons i1 r2 => cases r2 with | nil => simp at h | cons i2 r3 => cases r3 with | nil => simp at h | cons i3 _ =>
            simp only at h; split at h
            · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hC
              have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← hC.1]; exact packModRM_unpackModRM mrmB
              have hNe0 : ((Reg64.ofHiLo true (unpackModRM mrmB).rm).val == 0) = false := by simp [Reg64.ofHiLo]
              injection h with hP; cases hP
              simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, hNe0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU32LE_decodeU32LE, h41]
            · contradiction
          · split at h
            · rename_i _ a mLen i0 i1 i2 i3 r2 hm
              split at h
              · contradiction
              · rename_i hNI; have hNIB := bool_eq_false_of_ne_true hNI
                injection h with hP; cases hP
                have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm4 false true (mrmB :: t2) 7#3 a mLen i0 i1 i2 i3 r2 hm
                have hAssoc : 2 + mLen + 4 = 2 + (mLen + 4) := by omega
                rw [hAssoc, take_add2_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, hNIB, encodeU32LE_decodeU32LE, h41]
            · contradiction
      · cases tail with | nil => simp at h | cons mrmB t2 =>
        simp only at h; split at h
        · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
          split at h; · contradiction
          · rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
            have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
            have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← hM']; exact packModRM_unpackModRM mrmB
            have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRB, hRexEq, hMrm]
        · cases hm : decodeMemTail rx.x rx.b (mrmB :: t2) with
          | none => simp [hm] at h
          | some p =>
            obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
            cases mem with
            | baseDisp a =>
              simp only at h; split at h; · contradiction
              · rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
                have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
                injection h with hP; cases hP
                have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.baseDisp a) mLen rest hm).1
                have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
                rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRB, hRexEq]
            | sibDisp a =>
              simp only at h; injection h with hP; cases hP
              have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.sibDisp a) mLen rest hm).1
              have hRexEq : packRex false rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
              rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hNZB, hRexEq]
      · cases hm : decodeMemTail rx.x rx.b tail with
        | none => simp [hm] at h
        | some p =>
          obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
          cases mem with
          | baseDisp a =>
            simp only at h; split at h; · contradiction
            · rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
              have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
              injection h with hP; cases hP
              have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.baseDisp a) mLen rest hm).1
              have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
              rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRB, hRexEq]
          | sibDisp a =>
            simp only at h; injection h with hP; cases hP
            have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.sibDisp a) mLen rest hm).1
            have hRexEq : packRex false rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hNZB, hRexEq]
      · cases hm : decodeMemTail rx.x rx.b tail with
        | none => simp [hm] at h
        | some p =>
          obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
          cases mem with
          | baseDisp a =>
            simp only at h; split at h; · contradiction
            · rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
              have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
              injection h with hP; cases hP
              have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.baseDisp a) mLen rest hm).1
              have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
              rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRB, hRexEq]
          | sibDisp a =>
            simp only at h; injection h with hP; cases hP
            have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.sibDisp a) mLen rest hm).1
            have hRexEq : packRex false rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hNZB, hRexEq]
      · split at h; · contradiction
        · rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
          have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
          have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
          cases tail with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons i0 _ =>
          simp only at h; split at h
          . rename_i hM; have hMrm := packModRM_mod3 hM
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRB, hRexEq, hMrm, encodeU8_toBitVec]
          · contradiction
      · split at h; · contradiction
        · rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
          have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
          have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
          cases tail with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons i0 t2 => cases t2 with | nil => simp at h | cons i1 t3 => cases t3 with | nil => simp at h | cons i2 t4 => cases t4 with | nil => simp at h | cons i3 _ =>
          simp only at h; split at h
          · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hC
            have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← hC.1]; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRB, hRexEq, hMrm, encodeU32LE_decodeU32LE]
          · contradiction
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases tail with | nil => simp at h | cons mrmB _ =>
          simp only at h; split at h
          · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
            cases hsh : decodeShift32Ext? (unpackModRM mrmB).reg with
            | none => simp [hsh] at h
            | some op =>
              simp only [hsh] at h; injection h with hP; cases hP
              have hMrm : packModRM 3#2 (encodeShift32Ext op) (unpackModRM mrmB).rm = mrmB := by
                rw [encodeShift32Ext_decode _ _ hsh, ← hM']; exact packModRM_unpackModRM mrmB
              simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, h41]
          · contradiction
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases tail with | nil => simp at h | cons mrmB t1 => cases t1 with | nil => simp at h | cons c0 _ =>
          simp only at h; split at h
          · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
            split at h
            · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
              have hMrm : packModRM 3#2 1#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← hC.1]; exact packModRM_unpackModRM mrmB
              injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec, h41]
            · cases hsh : decodeShift32Ext? (unpackModRM mrmB).reg with
              | none => simp [hsh] at h
              | some op =>
                simp only [hsh] at h; split at h
                · rename_i hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
                  have hMrm : packModRM 3#2 (encodeShift32Ext op) (unpackModRM mrmB).rm = mrmB := by rw [encodeShift32Ext_decode _ _ hsh, ← hM']; exact packModRM_unpackModRM mrmB
                  injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.1, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, encodeU8_toBitVec, h41]
                · contradiction
          · contradiction
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases tail with | nil => simp at h | cons mrmB _ =>
          simp only at h; split at h
          · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
            have hMrm : packModRM 3#2 6#3 (unpackModRM mrmB).rm = mrmB := by rw [← hC.1, ← hC.2]; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, h41]
          · contradiction
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases tail with | nil => simp at h | cons mrmB _ =>
          simp only at h; split at h
          · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
            split at h
            · rename_i h2; have hMrm : packModRM 3#2 2#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using h2 : (unpackModRM mrmB).reg = 2#3)]; exact packModRM_unpackModRM mrmB
              injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, h41]
            · split at h
              · rename_i _ h4; have hMrm : packModRM 3#2 4#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using h4 : (unpackModRM mrmB).reg = 4#3)]; exact packModRM_unpackModRM mrmB
                injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hMrm, h41]
              · contradiction
          · contradiction
      -- 5 alu32-rr arms (`0x01 | 0x29 | 0x09 | 0x21 | 0x31`)
      iterate 5
        . split at h; . contradiction
          . rename_i hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
            have hRB : (rx.r || rx.b) = true := by rw [hX] at hNZB; simpa using hNZB
            have hRexEq : packRex false rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
            cases tail with | nil => simp at h | cons mrmB _ =>
            simp only [decodeAlu32RROp?] at h; split at h
            . rename_i hM; have hMrm := packModRM_mod3 hM
              injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, optRexW0,
                  encodeAlu32RROp, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRB, hRexEq, hMrm]
            . contradiction
      -- push/pop/movImm32Z hi
      · split at h; · contradiction
        · rename_i hCond
          have h41 : b0 = 0x41 := by
            rw [<- hPR, hW, or3_1_false hCond, or3_2_false hCond, or3_3_true hCond]; rfl
          cases hr1 : decodeRegOffset? 0x50 opc with
          | some lo => simp only [hr1] at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0x50 opc lo hr1, h41]
          | none =>
            simp only [hr1] at h
            cases hr2 : decodeRegOffset? 0x58 opc with
            | some lo => simp only [hr2] at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0x58 opc lo hr2, h41]
            | none =>
              simp only [hr2] at h
              cases hr3 : decodeRegOffset? 0xB8 opc with
              | none => simp [hr3] at h
              | some lo =>
                simp only [hr3] at h
                cases tail with | nil => simp at h | cons i0 t1 => cases t1 with | nil => simp at h | cons i1 t2 => cases t2 with | nil => simp at h | cons i2 t3 => cases t3 with | nil => simp at h | cons i3 _ =>
                simp only at h; injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xB8 opc lo hr3, encodeU32LE_decodeU32LE, h41]
  · contradiction

private theorem bwd_decodeRexW1_0F (b0 : UInt8) (rx : Rex) (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (hW : rx.w = true) (hRx : unpackRex? b0 = some rx)
    (h : decodeRexW1_0F rx rs = some (ins, n)) :
    encodeInst ins = some ((b0 :: 0x0F :: rs).take n) := by
  have hPR := packRex_unpackRex b0 rx hRx
  unfold decodeRexW1_0F at h
  split at h
  iterate 2
    . rename_i mrmB _
      split at h; . contradiction
      . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
        dsimp only at h; split at h
        . rename_i hM; have hMrm := packModRM_mod3 hM
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo,
              Reg64.lo_ofHiLo, hRexEq, hMrm]
        . contradiction
  · rename_i mrmB i0 _
    split at h; · contradiction
    . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
      dsimp only at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        have hMrm : packModRM 3#2 4#3 (unpackModRM mrmB).rm = mrmB := by rw [← hC.1.1, ← hC.1.2]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU8_toBitVec]
      · contradiction
  iterate 3
    . rename_i mrmB _
      split at h; . contradiction
      . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
        dsimp only at h; split at h
        . rename_i hM; have hMrm := packModRM_mod3 hM
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo,
              Reg64.lo_ofHiLo, hRexEq, hMrm]
        . contradiction
  · rename_i tail
    cases tail with | nil => simp at h | cons mrmB t1 =>
    simp only at h; split at h
    · rename_i hM; split at h; · contradiction
      . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
    · split at h; · contradiction
      · rename_i _ hNX; have hX : rx.x = false := bool_eq_false_of_ne_true hNX
        have hRexEq : packRex true rx.r false rx.b = b0 := by rw [hW, hX] at hPR; exact hPR
        cases hm : decodeMemTail false rx.b (mrmB :: t1) with
        | none => simp [hm] at h
        | some p =>
          obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
          cases mem with | sibDisp _ => simp at h | baseDisp a =>
          simp only at h; injection h with hP; cases hP
          have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail false rx.b (mrmB :: t1) regLo (.baseDisp a) mLen rest hm).1
          rw [take_add3_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
  · rename_i tail
    cases hm : decodeMemTail rx.x rx.b tail with
    | none => simp [hm] at h
    | some p =>
      obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
      cases mem with
      | baseDisp a =>
        simp only at h; split at h; · contradiction
        . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
          injection h with hP; cases hP
          have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.baseDisp a) mLen rest hm).1
          rw [take_add3_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
      | sibDisp a =>
        simp only at h; split at h
        · rename_i hSc0
          have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
          injection h with hP; cases hP
          have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.sibDisp a) mLen rest hm).1
          rw [take_add3_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, hSc0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
        · contradiction
  · rename_i tail
    cases hm : decodeMemTail rx.x rx.b tail with
    | none => simp [hm] at h
    | some p =>
      obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
      cases mem with
      | baseDisp a =>
        simp only at h; split at h; · contradiction
        . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
          injection h with hP; cases hP
          have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.baseDisp a) mLen rest hm).1
          rw [take_add3_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
      | sibDisp a =>
        simp only at h; split at h
        · rename_i hSc0
          have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
          injection h with hP; cases hP
          have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b tail regLo (.sibDisp a) mLen rest hm).1
          rw [take_add3_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, hSc0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
        · contradiction
  · rename_i opc2 tail _ _ _ _ _ _ _ _ _
    cases hc : decodeCcOffset? 0x40 opc2 with
    | some cc =>
      simp only [hc] at h
      cases tail with
      | nil =>
        have hLt : opc2.toNat < 0x50 := by
          unfold decodeCcOffset? at hc
          split at hc
          · omega
          · contradiction
        have hr : decodeRegOffset? 0xC8 opc2 = none := by
          unfold decodeRegOffset?
          split
          · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
          · rfl
        simp [hr] at h
      | cons mrmB _ =>
        simp only at h; split at h; · contradiction
        . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
          split at h
          · rename_i hM; have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, decodeCcOffset?_eq 0x40 opc2 cc hc, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
          · contradiction
    | none =>
      simp only [hc] at h
      cases hr : decodeRegOffset? 0xC8 opc2 with
      | none => simp [hr] at h
      | some lo =>
        simp only [hr] at h; split at h; · contradiction
        . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xC8 opc2 lo hr, hRexEq]
  · contradiction

private theorem bwd_decodeRexW1 (b0 : UInt8) (rx : Rex) (rs : List UInt8) (ins : X64Inst) (n : Nat)
    (hW : rx.w = true) (hRx : unpackRex? b0 = some rx)
    (h : decodeRexW1 rx rs = some (ins, n)) :
    encodeInst ins = some ((b0 :: rs).take n) := by
  have hPR := packRex_unpackRex b0 rx hRx
  unfold decodeRexW1 at h
  split at h
  · rename_i tail; exact bwd_decodeRexW1_0F b0 rx tail ins n hW hRx h
  · split at h
    · rename_i hC; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
      have h48 : b0 = 0x48 := by rw [← hPR, hW, hC.1.1, hC.1.2, hC.2]; rfl
      injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, h48]
    · contradiction
  · rename_i tail
    split at h; · contradiction
    . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
      cases tail with | nil => simp at h | cons mrmB t2 =>
      simp only at h; split at h
      · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
        cases t2 with | nil => simp at h | cons i0 r1 => cases r1 with | nil => simp at h | cons i1 r2 => cases r2 with | nil => simp at h | cons i2 r3 => cases r3 with | nil => simp at h | cons i3 _ =>
        simp only at h; split at h
        · rename_i hR0; have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using hR0 : (unpackModRM mrmB).reg = 0#3)]; exact packModRM_unpackModRM mrmB
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
        · contradiction
      · split at h
        · rename_i _ a mLen i0 i1 i2 i3 r2 hm
          injection h with hP; cases hP
          have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm4 false rx.b (mrmB :: t2) 0#3 a mLen i0 i1 i2 i3 r2 hm
          have hAssoc : 2 + mLen + 4 = 2 + (mLen + 4) := by omega
          rw [hAssoc, take_add2_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, hRexEq, encodeU32LE_decodeU32LE]
        · contradiction
  · rename_i tail
    split at h; · contradiction
    . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
      cases tail with | nil => simp at h | cons mrmB t2 =>
      simp only at h; split at h
      · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
        split at h
        · rename_i hR0
          cases t2 with | nil => simp at h | cons i0 r1 => cases r1 with | nil => simp at h | cons i1 r2 => cases r2 with | nil => simp at h | cons i2 r3 => cases r3 with | nil => simp at h | cons i3 _ =>
          simp only at h; split at h
          · rename_i hGt
            have hMrm : packModRM 3#2 0#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← (by simpa using hR0 : (unpackModRM mrmB).reg = 0#3)]; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hGt, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
          · contradiction
        · cases hu : decodeUnary64Ext? (unpackModRM mrmB).reg with
          | none => simp [hu] at h
          | some op =>
            simp only [hu] at h; injection h with hP; cases hP
            have hMrm : packModRM 3#2 (encodeUnary64Ext op) (unpackModRM mrmB).rm = mrmB := by rw [encodeUnary64Ext_decode _ _ hu, ← hM']; exact packModRM_unpackModRM mrmB
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
      · contradiction
  iterate 2
    . rename_i mrmB _
      split at h; . contradiction
      . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
        dsimp only at h; split at h
        . rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
          cases hsh : decodeShiftExt? (unpackModRM mrmB).reg with
          | none => simp [hsh] at h
          | some op =>
            simp only [hsh] at h; injection h with hP; cases hP
            have hMrm : packModRM 3#2 (encodeShiftExt op) (unpackModRM mrmB).rm = mrmB := by
              rw [encodeShiftExt_decode _ _ hsh, <- hM']; exact packModRM_unpackModRM mrmB
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
        . contradiction
  · rename_i mrmB c0 _
    split at h; · contradiction
    . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
      dsimp only at h; split at h
      · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
        split at h
        · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
          have hMrm : packModRM 3#2 1#3 (unpackModRM mrmB).rm = mrmB := by rw [← hM', ← hC.1]; exact packModRM_unpackModRM mrmB
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU8_toBitVec]
        · cases hsh : decodeShiftExt? (unpackModRM mrmB).reg with
          | none => simp [hsh] at h
          | some op =>
            simp only [hsh] at h; split at h
            · rename_i hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
              have hMrm : packModRM 3#2 (encodeShiftExt op) (unpackModRM mrmB).rm = mrmB := by rw [encodeShiftExt_decode _ _ hsh, ← hM']; exact packModRM_unpackModRM mrmB
              injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.1, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU8_toBitVec]
            · contradiction
      · contradiction
  · rename_i tail
    split at h; · contradiction
    . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
      cases tail with | nil => simp at h | cons mrmB t2 =>
      simp only at h; split at h
      · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
        cases t2 with | nil => simp at h | cons i0 _ =>
        cases ha : decodeAluRIOpExt? (unpackModRM mrmB).reg with
        | none => simp [ha] at h
        | some op =>
          simp only [ha] at h; injection h with hP; cases hP
          have hMrm : packModRM 3#2 (encodeAluRIOpExt op) (unpackModRM mrmB).rm = mrmB := by rw [encodeAluRIOpExt_decode _ _ ha, ← hM']; exact packModRM_unpackModRM mrmB
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU8_toBitVec]
      · split at h
        · rename_i _ a mLen i0 r2 hm
          injection h with hP; cases hP
          have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm1 false rx.b (mrmB :: t2) 7#3 a mLen i0 r2 hm
          have hAssoc : 2 + mLen + 1 = 2 + (mLen + 1) := by omega
          rw [hAssoc, take_add2_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, hRexEq, encodeU8_toBitVec]
        · contradiction
  · rename_i tail
    split at h; · contradiction
    . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
      cases tail with | nil => simp at h | cons mrmB t2 =>
      simp only at h; split at h
      · rename_i hM; have hM' : (unpackModRM mrmB).mod = 3#2 := by simpa using hM
        cases t2 with | nil => simp at h | cons i0 r1 => cases r1 with | nil => simp at h | cons i1 r2 => cases r2 with | nil => simp at h | cons i2 r3 => cases r3 with | nil => simp at h | cons i3 _ =>
        cases ha : decodeAluRIOpExt? (unpackModRM mrmB).reg with
        | none => simp [ha] at h
        | some op =>
          simp only [ha] at h; split at h; · contradiction
          · rename_i hC
            have hNe0 : ((Reg64.ofHiLo rx.b (unpackModRM mrmB).rm).val == 0) = false := or_l_false hC
            have hNIB : X64Inst.i8Fits32 (decodeU32LE i0 i1 i2 i3) = false := or_r_false hC
            have hMrm : packModRM 3#2 (encodeAluRIOpExt op) (unpackModRM mrmB).rm = mrmB := by rw [encodeAluRIOpExt_decode _ _ ha, ← hM']; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hNIB, hNe0, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
      · split at h
        · rename_i _ a mLen i0 i1 i2 i3 r2 hm
          split at h
          · contradiction
          · rename_i hNI; have hNIB := bool_eq_false_of_ne_true hNI
            injection h with hP; cases hP
            have ⟨_, hBHi, hMT⟩ := bwd_decodeMem_imm4 false rx.b (mrmB :: t2) 7#3 a mLen i0 i1 i2 i3 r2 hm
            have hAssoc : 2 + mLen + 4 = 2 + (mLen + 4) := by omega
            rw [hAssoc, take_add2_cons, ← hMT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hBHi, hRexEq, hNIB, encodeU32LE_decodeU32LE]
        · contradiction
  · rename_i mrmB i0 _
    split at h; · contradiction
    . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
      dsimp only at h; split at h
      · rename_i hM; have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU8_toBitVec]
      · contradiction
  · rename_i mrmB i0 i1 i2 i3 _
    split at h; · contradiction
    . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
      dsimp only at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hC
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← hC.1]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hC.2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
      · contradiction
  · rename_i tail
    cases tail with | nil => simp at h | cons mrmB t2 =>
    simp only at h; split at h
    · rename_i hM; split at h; · contradiction
      . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
    · cases hm : decodeMemTail rx.x rx.b (mrmB :: t2) with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
        cases mem with
        | baseDisp a =>
          simp only at h; split at h; · contradiction
          . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
            injection h with hP; cases hP
            have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.baseDisp a) mLen rest hm).1
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
        | sibDisp a =>
          simp only at h; split at h
          · rename_i hSc2; have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
            injection h with hP; cases hP
            have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.sibDisp a) mLen rest hm).1
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, hSc2, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
          · contradiction
  · rename_i tail
    cases tail with | nil => simp at h | cons mrmB t2 =>
    simp only at h; split at h
    · rename_i hM; split at h; · contradiction
      . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
    · split at h
      · rename_i _ hRip; simp only [Bool.and_eq_true, beq_iff_eq] at hRip
        split at h; · contradiction
        · rename_i hNXB
          have hX : rx.x = false := or_l_false hNXB
          have hB : rx.b = false := or_r_false hNXB
          have hRexEq : packRex true rx.r false false = b0 := by rw [hW, hX, hB] at hPR; exact hPR
          have hMrm : packModRM 0#2 (unpackModRM mrmB).reg 5#3 = mrmB := by rw [← hRip.1, ← hRip.2]; exact packModRM_unpackModRM mrmB
          cases t2 with | nil => simp at h | cons d0 r1 => cases r1 with | nil => simp at h | cons d1 r2 => cases r2 with | nil => simp at h | cons d2 r3 => cases r3 with | nil => simp at h | cons d3 _ =>
          simp only at h; injection h with hP; cases hP
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
      · cases hm : decodeMemTail rx.x rx.b (mrmB :: t2) with
        | none => simp [hm] at h
        | some p =>
          obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
          cases mem with
          | baseDisp a =>
            simp only at h; split at h; · contradiction
            . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
              injection h with hP; cases hP
              have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.baseDisp a) mLen rest hm).1
              rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
          | sibDisp a =>
            simp only at h; injection h with hP; cases hP
            have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
            have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.sibDisp a) mLen rest hm).1
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
  · rename_i tail
    cases tail with | nil => simp at h | cons mrmB t2 =>
    simp only at h; split at h
    · rename_i hRip; simp only [Bool.and_eq_true, beq_iff_eq] at hRip
      split at h; · contradiction
      · rename_i hNXB
        have hX : rx.x = false := or_l_false hNXB
        have hB : rx.b = false := or_r_false hNXB
        have hRexEq : packRex true rx.r false false = b0 := by rw [hW, hX, hB] at hPR; exact hPR
        have hMrm : packModRM 0#2 (unpackModRM mrmB).reg 5#3 = mrmB := by rw [← hRip.1, ← hRip.2]; exact packModRM_unpackModRM mrmB
        cases t2 with | nil => simp at h | cons d0 r1 => cases r1 with | nil => simp at h | cons d1 r2 => cases r2 with | nil => simp at h | cons d2 r3 => cases r3 with | nil => simp at h | cons d3 _ =>
        simp only at h; injection h with hP; cases hP
        simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
    · cases hm : decodeMemTail rx.x rx.b (mrmB :: t2) with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
        cases mem with
        | baseDisp a =>
          simp only at h; split at h; · contradiction
          . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
            injection h with hP; cases hP
            have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.baseDisp a) mLen rest hm).1
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
        | sibDisp a =>
          simp only at h; injection h with hP; cases hP
          have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
          have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.sibDisp a) mLen rest hm).1
          rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
  · rename_i tail
    cases tail with | nil => simp at h | cons mrmB t2 =>
    simp only at h; split at h
    · rename_i hRip; simp only [Bool.and_eq_true, beq_iff_eq] at hRip
      split at h; · contradiction
      · rename_i hNXB
        have hX : rx.x = false := or_l_false hNXB
        have hB : rx.b = false := or_r_false hNXB
        have hRexEq : packRex true rx.r false false = b0 := by rw [hW, hX, hB] at hPR; exact hPR
        have hMrm : packModRM 0#2 (unpackModRM mrmB).reg 5#3 = mrmB := by rw [← hRip.1, ← hRip.2]; exact packModRM_unpackModRM mrmB
        cases t2 with | nil => simp at h | cons d0 r1 => cases r1 with | nil => simp at h | cons d1 r2 => cases r2 with | nil => simp at h | cons d2 r3 => cases r3 with | nil => simp at h | cons d3 _ =>
        simp only at h; injection h with hP; cases hP
        simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
    · cases hm : decodeMemTail rx.x rx.b (mrmB :: t2) with
      | none => simp [hm] at h
      | some p =>
        obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
        cases mem with
        | baseDisp a =>
          simp only at h; split at h; · contradiction
          . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
            injection h with hP; cases hP
            have ⟨_, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.baseDisp a) mLen rest hm).1
            rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hBHi, hRexEq]
        | sibDisp a =>
          simp only at h; injection h with hP; cases hP
          have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
          have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.sibDisp a) mLen rest hm).1
          rw [take_add2_cons, ← hEncT]; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
  · rename_i mrmB d0 d1 d2 d3 _
    dsimp only at h; split at h
    · rename_i hC; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
      obtain ⟨⟨⟨hX, hB⟩, hMod0⟩, hRm5⟩ := hC
      have hRexEq : packRex true rx.r false false = b0 := by rw [hW, hX, hB] at hPR; exact hPR
      have hMrm : packModRM 0#2 (unpackModRM mrmB).reg 5#3 = mrmB := by rw [← hMod0, ← hRm5]; exact packModRM_unpackModRM mrmB
      injection h with hP; cases hP
      simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
    · contradiction
  -- 6 accumulator imm32 arms (`0x05`, `0x0D`, `0x25`, `0x2D`, `0x35`, `0x3D`)
  iterate 6
    . rename_i i0 i1 i2 i3 _; split at h; . contradiction
      . rename_i hC; have hR : rx.r = false := or3_1_false hC
        have hX : rx.x = false := or3_2_false hC
        have hB : rx.b = false := or3_3_false hC
        have h48 : b0 = 0x48 := by rw [<- hPR, hW, hR, hX, hB]; rfl
        dsimp only at h; split at h; . contradiction
        . rename_i hNI; have hNIB := bool_eq_false_of_ne_true hNI
          injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeAluRIAccOp, Reg64.rax,
              hNIB, encodeU32LE_decodeU32LE, h48]
  -- 0x39 (cmp rr / cmpRipMR)
  · rename_i tail
    cases tail with | nil => simp at h | cons mrmB t2 =>
    simp only at h; split at h
    · rename_i hM; split at h; · contradiction
      . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
        have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
        injection h with hP; cases hP; simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeAluRR64Op, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
    · split at h
      · rename_i _ hRip; simp only [Bool.and_eq_true, beq_iff_eq] at hRip
        split at h; · contradiction
        · rename_i hNXB
          have hX : rx.x = false := or_l_false hNXB
          have hB : rx.b = false := or_r_false hNXB
          have hRexEq : packRex true rx.r false false = b0 := by rw [hW, hX, hB] at hPR; exact hPR
          have hMrm : packModRM 0#2 (unpackModRM mrmB).reg 5#3 = mrmB := by rw [← hRip.1, ← hRip.2]; exact packModRM_unpackModRM mrmB
          cases t2 with | nil => simp at h | cons d0 r1 => cases r1 with | nil => simp at h | cons d1 r2 => cases r2 with | nil => simp at h | cons d2 r3 => cases r3 with | nil => simp at h | cons d3 _ =>
          simp only at h; injection h with hP; cases hP
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm, encodeU32LE_decodeU32LE]
      · contradiction
  -- movImm64 (0xB8..0xBF) or aluRR64 / aluIdxMR64
  · rename_i opc tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    cases hr : decodeRegOffset? 0xB8 opc with
    | some lo =>
      simp only [hr] at h
      have hNotAlu : decodeAluRR64Op? opc = none := by
        unfold decodeRegOffset? at hr; split at hr
        · rename_i hRng; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
          unfold decodeAluRR64Op?; split <;> first | rfl | (exfalso; simp at hRng)
        · contradiction
      match tail with
      | b0' :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
        simp only at h; split at h; · contradiction
        . rename_i hNRX; have hRexEq := rex_noRX hPR hW (or_l_false hNRX) (or_r_false hNRX)
          injection h with hP; cases hP
          simp [encodeInst, X64Inst.wfInst, encodeInstRaw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, decodeRegOffset?_eq 0xB8 opc lo hr, hRexEq, encodeU64LE_decodeU64LE]
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
        simp [hNotAlu] at h
    | none =>
      simp only [hr] at h
      cases ha : decodeAluRR64Op? opc with
      | none => simp [ha] at h
      | some op =>
        simp only [ha] at h
        cases tail with | nil => simp at h | cons mrmB t2 =>
        simp only at h; split at h
        · rename_i hM; split at h; · contradiction
          . rename_i hNX; have hX := bool_eq_false_of_ne_true hNX; have hRexEq := rex_noX hPR hW hX
            have hMrm : packModRM 3#2 (unpackModRM mrmB).reg (unpackModRM mrmB).rm = mrmB := by rw [← (by simpa using hM : (unpackModRM mrmB).mod = 3#2)]; exact packModRM_unpackModRM mrmB
            injection h with hP; cases hP
            simp [encodeInst, X64Inst.wfInst, encodeInstRaw, encodeAluRR64Op_decode _ _ ha, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hRexEq, hMrm]
        · cases hrmw : decodeRmwAluOp? opc with
          | none => simp [hrmw] at h
          | some rop =>
            simp only [hrmw] at h
            cases hm : decodeMemTail rx.x rx.b (mrmB :: t2) with
            | none => simp [hm] at h
            | some p =>
              obtain ⟨regLo, mem, mLen, rest⟩ := p; simp only [hm] at h
              cases mem with | baseDisp _ => simp at h | sibDisp a =>
              simp only at h; split at h
              · rename_i hSc0
                have hRexEq : packRex true rx.r rx.x rx.b = b0 := by rw [hW] at hPR; exact hPR
                injection h with hP; cases hP
                have ⟨hWfA, hIHi, hBHi, hEncT⟩ := (encodeMemTail_decodeMemTail rx.x rx.b (mrmB :: t2) regLo (.sibDisp a) mLen rest hm).1
                rw [take_add2_cons, ← hEncT]
                simp [encodeInst, X64Inst.wfInst, encodeInstRaw, hWfA, hSc0, encodeRmwAluOp_decode _ _ hrmw, Reg64.hi_ofHiLo, Reg64.lo_ofHiLo, hIHi, hBHi, hRexEq]
              · contradiction
  · contradiction

/-- Backward canonical round-trip theorem:
    every byte prefix accepted by `decodeBytes` re-encodes to those exact canonical bytes (`0 sorry`). -/
theorem encode_decode_canonical (bs : List UInt8) (ins : X64Inst) (n : Nat)
    (h : decodeBytes bs = some (ins, n)) :
    encodeInst ins = some (bs.take n) := by
  unfold decodeBytes at h
  split at h
  · contradiction
  · exact bwd_decodeGS _ ins n h
  · exact bwd_decode66 _ ins n h
  · exact bwd_decodeF3 _ ins n h
  · exact bwd_decodeVexC4 _ ins n h
  · rename_i b0 rs _ _ _ _
    cases hrx : unpackRex? b0 with
    | none => simp only [hrx] at h; exact bwd_decodeNoRex b0 rs ins n h
    | some rx =>
      simp only [hrx] at h
      cases hw : rx.w
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
        exact bwd_decodeRexW0 b0 rx rs ins n hw hrx h
      · simp only [hw, ↓reduceIte] at h
        exact bwd_decodeRexW1 b0 rx rs ins n hw hrx h

end Alien.Tv.X64

#print axioms Alien.Tv.X64.decodeU16LE_encodeU16LE
#print axioms Alien.Tv.X64.encodeU16LE_decodeU16LE
#print axioms Alien.Tv.X64.decodeU32LE_encodeU32LE
#print axioms Alien.Tv.X64.encodeU32LE_decodeU32LE
#print axioms Alien.Tv.X64.decodeU64LE_encodeU64LE
#print axioms Alien.Tv.X64.encodeU64LE_decodeU64LE
#print axioms Alien.Tv.X64.unpackRex_packRex
#print axioms Alien.Tv.X64.packRex_unpackRex
#print axioms Alien.Tv.X64.unpackModRM_packModRM
#print axioms Alien.Tv.X64.packModRM_unpackModRM
#print axioms Alien.Tv.X64.unpackSIB_packSIB
#print axioms Alien.Tv.X64.packSIB_unpackSIB
#print axioms Alien.Tv.X64.signExtend8to32_of_i8Fits32
#print axioms Alien.Tv.X64.i8Fits32_signExtend8to32
#print axioms Alien.Tv.X64.encodeDispByte_signExtend8to32
#print axioms Alien.Tv.X64.decodeDispCanon_encodeDispCanon
#print axioms Alien.Tv.X64.encodeDispCanon_decodeDispCanon
#print axioms Alien.Tv.X64.decodeMemTail_encodeBaseDisp
#print axioms Alien.Tv.X64.decodeMemTail_encodeSibDisp
#print axioms Alien.Tv.X64.encodeMemTail_decodeMemTail
#print axioms Alien.Tv.X64.decode_encode_roundtrip_append
#print axioms Alien.Tv.X64.decode_encode_roundtrip
#print axioms Alien.Tv.X64.encode_decode_canonical
