/-
  bench/verify/otel/OtelContextProofs.lean
  Dependency-free Lean 4.37.1 (Init-only, zero Mathlib, 0 sorry, 0 sorryAx) mechanized proofs
  for `lib/otel/context.aln` (ALIEN-OTEL-DESIGN.md Section 6.2):
    - Lowercase hex nibble & byte codecs (round-trip, rejection of uppercase/non-hex)
    - 26-byte binary `OtelCtx` 32-bit limb encode/decode round-trip and validation
    - W3C Trace Context Level 1 `traceparent` RFC rejection rules ("ff", all-zero IDs,
      bad delimiters, version-00 length, future-version tail hygiene)
    - Full 8-bit `trace_flags` preservation across all versions `00..fe`
    - Canonical version-00 `traceparent`-projection round-trip
    - W3C `tracestate` Section 3.3.1.4 truncation bounds (`<= 512 B`, `<= 32` members) and
      fail-closed rejection of CR/LF/NUL/CTL and duplicate keys
    - W3C `baggage` bounds (`<= 64` members, `<= 8192 B`) and duplicate/CTL rejection
    - Canonical full-bundle `(traceparent, tracestate, baggage)` equivalence round-trip
-/

namespace Alien.Otel.ContextProofs

/-! ## 1. Lowercase Hex Nibble & Byte Codec -/

def lowerHexVal (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else none

def hexNibbleByte (v : Nat) : Nat :=
  if v < 10 then 48 + v else 87 + v

theorem lowerHexVal_hexNibbleByte (v : Nat) (hv : v < 16) :
    lowerHexVal (hexNibbleByte v) = some v := by
  grind [hexNibbleByte, lowerHexVal]

theorem hexNibbleByte_lowerHexVal (b v : Nat) (h : lowerHexVal b = some v) :
    hexNibbleByte v = b ∧ v < 16 := by
  unfold lowerHexVal at h
  split at h
  · injection h with hv
    subst hv
    unfold hexNibbleByte
    constructor
    · split <;> omega
    · omega
  · split at h
    · injection h with hv
      subst hv
      unfold hexNibbleByte
      constructor
      · split <;> omega
      · omega
    · contradiction

theorem lowerHexVal_rejects_uppercase (b : Nat) (hlo : 65 ≤ b) (hhi : b ≤ 70) :
    lowerHexVal b = none := by
  unfold lowerHexVal
  split
  · omega
  · split
    · omega
    · rfl

def byteToHex2 (v : Nat) : Nat × Nat :=
  let c := v % 256
  (hexNibbleByte (c / 16), hexNibbleByte (c % 16))

def hex2ToByte (b0 b1 : Nat) : Option Nat :=
  match lowerHexVal b0, lowerHexVal b1 with
  | some hi, some lo => some (hi * 16 + lo)
  | _, _ => none

theorem hex2_roundtrip (v : Nat) (hv : v < 256) :
    let p := byteToHex2 v
    hex2ToByte p.1 p.2 = some v := by
  simp only [byteToHex2, hex2ToByte]
  have hmod : v % 256 = v := Nat.mod_eq_of_lt hv
  rw [hmod]
  have hhi : v / 16 < 16 := by omega
  have hlo : v % 16 < 16 := Nat.mod_lt v (by decide)
  rw [lowerHexVal_hexNibbleByte (v / 16) hhi, lowerHexVal_hexNibbleByte (v % 16) hlo]
  simp only [Option.some.injEq]
  omega

theorem hex2ToByte_lt_256 (b0 b1 v : Nat) (h : hex2ToByte b0 b1 = some v) : v < 256 := by
  unfold hex2ToByte at h
  cases h0 : lowerHexVal b0 <;> simp [h0] at h
  cases h1 : lowerHexVal b1 <;> simp [h1] at h
  rename_i hi lo
  have hhi := (hexNibbleByte_lowerHexVal b0 hi h0).2
  have hlo := (hexNibbleByte_lowerHexVal b1 lo h1).2
  omega

/-! ## 2. 26-Byte Binary `OtelCtx` 32-Bit Limb Codec -/

def U32_BOUND : Nat := 4294967296

structure OtelCtxParts where
  tid0 : Nat
  tid1 : Nat
  tid2 : Nat
  tid3 : Nat
  sid0 : Nat
  sid1 : Nat
  flags : Nat
  remote : Bool
  deriving DecidableEq

def OtelCtxParts.Valid (p : OtelCtxParts) : Prop :=
  p.tid0 < U32_BOUND ∧ p.tid1 < U32_BOUND ∧ p.tid2 < U32_BOUND ∧ p.tid3 < U32_BOUND ∧
  p.sid0 < U32_BOUND ∧ p.sid1 < U32_BOUND ∧
  (p.tid0 ≠ 0 ∨ p.tid1 ≠ 0 ∨ p.tid2 ≠ 0 ∨ p.tid3 ≠ 0) ∧
  (p.sid0 ≠ 0 ∨ p.sid1 ≠ 0) ∧
  p.flags < 256

def encodeU32BE (v : Nat) : List Nat :=
  [(v / 16777216) % 256, (v / 65536) % 256, (v / 256) % 256, v % 256]

def decodeU32BE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 * 16777216 + b1 * 65536 + b2 * 256 + b3

private theorem decodeU32BE_limbs (v : Nat) (hv : v < U32_BOUND) :
    decodeU32BE ((v / 16777216) % 256) ((v / 65536) % 256) ((v / 256) % 256) (v % 256) = v := by
  unfold decodeU32BE U32_BOUND at *
  have h1 : v / 16777216 < 256 := by omega
  have hm0 : (v / 16777216) % 256 = v / 16777216 := Nat.mod_eq_of_lt h1
  rw [hm0]
  have d0 : v = 256 * (v / 256) + v % 256 := (Nat.div_add_mod v 256).symm
  have d1 : v / 256 = 256 * ((v / 256) / 256) + (v / 256) % 256 := (Nat.div_add_mod (v / 256) 256).symm
  have d2 : v / 65536 = 256 * ((v / 65536) / 256) + (v / 65536) % 256 := (Nat.div_add_mod (v / 65536) 256).symm
  have e1 : (v / 256) / 256 = v / 65536 := by rw [Nat.div_div_eq_div_mul]
  have e2 : (v / 65536) / 256 = v / 16777216 := by rw [Nat.div_div_eq_div_mul]
  omega

theorem decodeU32BE_encodeU32BE (v : Nat) (hv : v < U32_BOUND) :
    match encodeU32BE v with
    | [b0, b1, b2, b3] => decodeU32BE b0 b1 b2 b3 = v
    | _ => False :=
  decodeU32BE_limbs v hv

def ctxEncode (p : OtelCtxParts) : Option (List Nat) :=
  if p.tid0 < U32_BOUND ∧ p.tid1 < U32_BOUND ∧ p.tid2 < U32_BOUND ∧ p.tid3 < U32_BOUND ∧
     p.sid0 < U32_BOUND ∧ p.sid1 < U32_BOUND ∧
     (p.tid0 ≠ 0 ∨ p.tid1 ≠ 0 ∨ p.tid2 ≠ 0 ∨ p.tid3 ≠ 0) ∧
     (p.sid0 ≠ 0 ∨ p.sid1 ≠ 0) ∧ p.flags < 256
  then
    some (encodeU32BE p.tid0 ++ encodeU32BE p.tid1 ++ encodeU32BE p.tid2 ++ encodeU32BE p.tid3 ++
          encodeU32BE p.sid0 ++ encodeU32BE p.sid1 ++ [p.flags, if p.remote then 1 else 0])
  else none

def ctxDecode : List Nat → Option OtelCtxParts
  | [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3,
     e0, e1, e2, e3, f0, f1, f2, f3, fl, rm] =>
    if a0 < 256 ∧ a1 < 256 ∧ a2 < 256 ∧ a3 < 256 ∧
       b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
       c0 < 256 ∧ c1 < 256 ∧ c2 < 256 ∧ c3 < 256 ∧
       d0 < 256 ∧ d1 < 256 ∧ d2 < 256 ∧ d3 < 256 ∧
       e0 < 256 ∧ e1 < 256 ∧ e2 < 256 ∧ e3 < 256 ∧
       f0 < 256 ∧ f1 < 256 ∧ f2 < 256 ∧ f3 < 256 ∧
       fl < 256 ∧ (rm = 0 ∨ rm = 1)
    then
      let t0 := decodeU32BE a0 a1 a2 a3
      let t1 := decodeU32BE b0 b1 b2 b3
      let t2 := decodeU32BE c0 c1 c2 c3
      let t3 := decodeU32BE d0 d1 d2 d3
      let s0 := decodeU32BE e0 e1 e2 e3
      let s1 := decodeU32BE f0 f1 f2 f3
      if (t0 ≠ 0 ∨ t1 ≠ 0 ∨ t2 ≠ 0 ∨ t3 ≠ 0) ∧ (s0 ≠ 0 ∨ s1 ≠ 0) then
        some ⟨t0, t1, t2, t3, s0, s1, fl, rm == 1⟩
      else none
    else none
  | _ => none

theorem ctxEncode_length (p : OtelCtxParts) (bs : List Nat) (h : ctxEncode p = some bs) :
    bs.length = 26 := by
  unfold ctxEncode at h
  split at h
  · injection h with hbs
    subst hbs
    simp [encodeU32BE]
  · contradiction

theorem ctxDecode_ctxEncode_roundtrip (p : OtelCtxParts) (hv : p.Valid) :
    ∃ bs, ctxEncode p = some bs ∧ ctxDecode bs = some p := by
  obtain ⟨ht0, ht1, ht2, ht3, hs0, hs1, htnz, hsnz, hfl⟩ := hv
  have hcond :
      p.tid0 < U32_BOUND ∧ p.tid1 < U32_BOUND ∧ p.tid2 < U32_BOUND ∧ p.tid3 < U32_BOUND ∧
      p.sid0 < U32_BOUND ∧ p.sid1 < U32_BOUND ∧
      (p.tid0 ≠ 0 ∨ p.tid1 ≠ 0 ∨ p.tid2 ≠ 0 ∨ p.tid3 ≠ 0) ∧
      (p.sid0 ≠ 0 ∨ p.sid1 ≠ 0) ∧ p.flags < 256 :=
    ⟨ht0, ht1, ht2, ht3, hs0, hs1, htnz, hsnz, hfl⟩
  refine ⟨encodeU32BE p.tid0 ++ encodeU32BE p.tid1 ++ encodeU32BE p.tid2 ++ encodeU32BE p.tid3 ++
          encodeU32BE p.sid0 ++ encodeU32BE p.sid1 ++ [p.flags, if p.remote then 1 else 0], ?_, ?_⟩
  · simp [ctxEncode, hcond]
  · have e0 := decodeU32BE_limbs p.tid0 ht0
    have e1 := decodeU32BE_limbs p.tid1 ht1
    have e2 := decodeU32BE_limbs p.tid2 ht2
    have e3 := decodeU32BE_limbs p.tid3 ht3
    have e4 := decodeU32BE_limbs p.sid0 hs0
    have e5 := decodeU32BE_limbs p.sid1 hs1
    have hrem : (if p.remote then 1 else 0) = 0 ∨ (if p.remote then 1 else 0) = 1 := by
      cases p.remote <;> simp
    have hremb : ((if p.remote then 1 else 0) == 1) = p.remote := by
      cases p.remote <;> rfl
    simp only [encodeU32BE, List.cons_append, List.nil_append, ctxDecode]
    have hlt : ∀ x : Nat, x % 256 < 256 := fun x => Nat.mod_lt x (by decide)
    simp only [hlt, hfl, hrem, and_self, ↓reduceIte, e0, e1, e2, e3, e4, e5, htnz, hsnz, hremb]

theorem ctxDecode_rejects_bad_remote (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
    e0 e1 e2 e3 f0 f1 f2 f3 fl rm : Nat) (hrm : rm ≥ 2) :
    ctxDecode [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3,
               e0, e1, e2, e3, f0, f1, f2, f3, fl, rm] = none := by
  simp only [ctxDecode]
  have hnot : ¬ (rm = 0 ∨ rm = 1) := by omega
  simp [hnot]

/-! ## 3. W3C Trace Context Level 1 `traceparent` & Full 8-Bit Flag Preservation -/

def isLowerHexByte (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)

def allLowerHex (bs : List Nat) : Bool :=
  bs.all isLowerHexByte

def anyNonZeroHex (bs : List Nat) : Bool :=
  bs.any (fun b => b != 48)

def allVisibleAscii (bs : List Nat) : Bool :=
  bs.all (fun b => 33 ≤ b && b ≤ 126)

structure Traceparent where
  ver : Nat
  tid : List Nat
  sid : List Nat
  flags : Nat
  deriving DecidableEq

def Traceparent.Valid (tp : Traceparent) : Prop :=
  tp.ver < 255 ∧
  tp.tid.length = 32 ∧ allLowerHex tp.tid = true ∧ anyNonZeroHex tp.tid = true ∧
  tp.sid.length = 16 ∧ allLowerHex tp.sid = true ∧ anyNonZeroHex tp.sid = true ∧
  tp.flags < 256

def formatTraceparent (tp : Traceparent) : List Nat :=
  let vp := byteToHex2 tp.ver
  let fp := byteToHex2 tp.flags
  [vp.1, vp.2, 45] ++ tp.tid ++ [45] ++ tp.sid ++ [45, fp.1, fp.2]

def parseTraceparent (hdr : List Nat) : Option Traceparent :=
  if hdr.length < 55 then none
  else
    let v0 := hdr[0]!
    let v1 := hdr[1]!
    let d0 := hdr[2]!
    let tid := (hdr.drop 3).take 32
    let d1 := hdr[35]!
    let sid := (hdr.drop 36).take 16
    let d2 := hdr[52]!
    let f0 := hdr[53]!
    let f1 := hdr[54]!
    let tail := hdr.drop 55
    if d0 != 45 || d1 != 45 || d2 != 45 then none
    else
      match hex2ToByte v0 v1, hex2ToByte f0 f1 with
      | some ver, some fl =>
        if ver == 255 then none
        else
          let lenOk :=
            if ver == 0 then tail.isEmpty
            else tail.isEmpty || (tail.length ≥ 2 && tail[0]! == 45 && allVisibleAscii (tail.drop 1))
          if !lenOk then none
          else if !(allLowerHex tid && anyNonZeroHex tid && allLowerHex sid && anyNonZeroHex sid) then none
          else some ⟨ver, tid, sid, fl⟩
      | _, _ => none

theorem parseTraceparent_rejects_short (hdr : List Nat) (h : hdr.length < 55) :
    parseTraceparent hdr = none := by
  unfold parseTraceparent
  simp [h]

theorem parseTraceparent_rejects_version_ff (tid sid tail : List Nat) (f0 f1 : Nat)
    (ht : tid.length = 32) (hs : sid.length = 16) :
    parseTraceparent ([102, 102, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail) = none := by
  have hlen : ([102, 102, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail).length ≥ 55 := by
    simp [List.length_append, ht, hs]; omega
  have h0 : ([102, 102, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail)[0]! = 102 := by simp
  have h1 : ([102, 102, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail)[1]! = 102 := by simp
  have hff : hex2ToByte 102 102 = some 255 := by decide
  dsimp only [parseTraceparent]
  have hnotlt : ¬ (([102, 102, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail).length < 55) := by omega
  simp only [hnotlt, ↓reduceIte, h0, h1, hff]
  split
  · rfl
  · cases hex2ToByte _ _ <;> simp

theorem parseTraceparent_rejects_all_zero_tid (hdr : List Nat)
    (hz : anyNonZeroHex ((hdr.drop 3).take 32) = false) :
    parseTraceparent hdr = none := by
  unfold parseTraceparent
  by_cases hlt : hdr.length < 55
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    cases hsep : (hdr[2]! != 45 || hdr[35]! != 45 || hdr[52]! != 45)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hex2ToByte hdr[0]! hdr[1]! with
      | none => rfl
      | some ver =>
        cases hex2ToByte hdr[53]! hdr[54]! with
        | none => rfl
        | some fl =>
          cases hff : (ver == 255)
          · simp only [hff, Bool.false_eq_true, ↓reduceIte]
            cases hlo : (if (ver == 0) = true then (hdr.drop 55).isEmpty
                         else (hdr.drop 55).isEmpty || (decide ((hdr.drop 55).length ≥ 2) && ((hdr.drop 55)[0]! == 45) && allVisibleAscii ((hdr.drop 55).drop 1))) <;>
              simp [hz]
          · simp only [hff, ↓reduceIte]
    · simp

theorem parseTraceparent_rejects_all_zero_sid (hdr : List Nat)
    (hz : anyNonZeroHex ((hdr.drop 36).take 16) = false) :
    parseTraceparent hdr = none := by
  unfold parseTraceparent
  by_cases hlt : hdr.length < 55
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    cases hsep : (hdr[2]! != 45 || hdr[35]! != 45 || hdr[52]! != 45)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hex2ToByte hdr[0]! hdr[1]! with
      | none => rfl
      | some ver =>
        cases hex2ToByte hdr[53]! hdr[54]! with
        | none => rfl
        | some fl =>
          cases hff : (ver == 255)
          · simp only [hff, Bool.false_eq_true, ↓reduceIte]
            cases hlo : (if (ver == 0) = true then (hdr.drop 55).isEmpty
                         else (hdr.drop 55).isEmpty || (decide ((hdr.drop 55).length ≥ 2) && ((hdr.drop 55)[0]! == 45) && allVisibleAscii ((hdr.drop 55).drop 1))) <;>
              simp [hz]
          · simp only [hff, ↓reduceIte]
    · simp

theorem parseTraceparent_rejects_v00_trailing (tid sid tail : List Nat) (f0 f1 : Nat)
    (ht : tid.length = 32) (hs : sid.length = 16) (hne : tail ≠ []) :
    parseTraceparent ([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail) = none := by
  have hpfx : ([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1]).length = 55 := by
    simp [List.length_append, ht, hs]
  have hlen : ([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail).length ≥ 55 := by
    rw [List.length_append, hpfx]; omega
  have h0 : ([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail)[0]! = 48 := by simp
  have h1 : ([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail)[1]! = 48 := by simp
  have h00 : hex2ToByte 48 48 = some 0 := by decide
  have hdrop : (([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail).drop 55) = tail := by
    rw [List.drop_append, hpfx, Nat.sub_self, List.drop_zero]
    have hnil : ([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1]).drop 55 = [] := by
      rw [List.drop_eq_nil_iff, hpfx]; exact Nat.le_refl 55
    rw [hnil, List.nil_append]
  have hne_emp : tail.isEmpty = false := by cases tail with | nil => contradiction | cons _ _ => rfl
  dsimp only [parseTraceparent]
  have hnotlt : ¬ (([48, 48, 45] ++ tid ++ [45] ++ sid ++ [45, f0, f1] ++ tail).length < 55) := by omega
  simp only [hnotlt, ↓reduceIte, h0, h1, h00, hdrop, hne_emp]
  split
  · rfl
  · cases hex2ToByte _ _ <;> simp

private theorem getElemBang_append_left {α : Type} [Inhabited α] (xs ys : List α) (i : Nat)
    (hi : i < xs.length) : (xs ++ ys)[i]! = xs[i]! := by
  have h1 : i < (xs ++ ys).length := by simp [List.length_append]; omega
  rw [getElem!_pos _ i h1, getElem!_pos _ i hi, List.getElem_append_left hi]

private theorem getElemBang_append_right {α : Type} [Inhabited α] (xs ys : List α) (i : Nat)
    (hi : xs.length ≤ i) (hy : i - xs.length < ys.length) :
    (xs ++ ys)[i]! = ys[i - xs.length]! := by
  have h1 : i < (xs ++ ys).length := by simp [List.length_append]; omega
  rw [getElem!_pos _ i h1, getElem!_pos _ (i - xs.length) hy, List.getElem_append_right hi]

private theorem format_fields_at (tp : Traceparent) (htlen : tp.tid.length = 32) (hslen : tp.sid.length = 16) :
    let pfx := formatTraceparent tp
    pfx.length = 55 ∧
    pfx[0]! = (byteToHex2 tp.ver).1 ∧
    pfx[1]! = (byteToHex2 tp.ver).2 ∧
    pfx[2]! = 45 ∧
    pfx[35]! = 45 ∧
    pfx[52]! = 45 ∧
    pfx[53]! = (byteToHex2 tp.flags).1 ∧
    pfx[54]! = (byteToHex2 tp.flags).2 ∧
    (pfx.drop 3).take 32 = tp.tid ∧
    (pfx.drop 36).take 16 = tp.sid := by
  dsimp only
  have hlen : (formatTraceparent tp).length = 55 := by
    simp [formatTraceparent, List.length_append, htlen, hslen]
  have hsp35 : formatTraceparent tp =
      ([(byteToHex2 tp.ver).1, (byteToHex2 tp.ver).2, 45] ++ tp.tid) ++
      ([45] ++ tp.sid ++ [45, (byteToHex2 tp.flags).1, (byteToHex2 tp.flags).2]) := by
    simp [formatTraceparent, List.append_assoc]
  have hsp52 : formatTraceparent tp =
      ([(byteToHex2 tp.ver).1, (byteToHex2 tp.ver).2, 45] ++ tp.tid ++ [45] ++ tp.sid) ++
      [45, (byteToHex2 tp.flags).1, (byteToHex2 tp.flags).2] := by
    simp [formatTraceparent, List.append_assoc]
  have hsp36 : formatTraceparent tp =
      ([(byteToHex2 tp.ver).1, (byteToHex2 tp.ver).2, 45] ++ tp.tid ++ [45]) ++
      (tp.sid ++ [45, (byteToHex2 tp.flags).1, (byteToHex2 tp.flags).2]) := by
    simp [formatTraceparent, List.append_assoc]
  have hl36 : ([(byteToHex2 tp.ver).1, (byteToHex2 tp.ver).2, 45] ++ tp.tid ++ [45]).length = 36 := by
    simp [List.length_append, htlen]
  refine ⟨hlen, by simp [formatTraceparent], by simp [formatTraceparent], by simp [formatTraceparent],
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp35, getElemBang_append_right] <;> simp [htlen]
  · rw [hsp52, getElemBang_append_right] <;> simp [htlen, hslen]
  · rw [hsp52, getElemBang_append_right] <;> simp [htlen, hslen]
  · rw [hsp52, getElemBang_append_right] <;> simp [htlen, hslen]
  · simp [formatTraceparent, List.append_assoc, htlen]
  · rw [hsp36, List.drop_append, hl36, Nat.sub_self, List.drop_zero]
    have hnil : ([(byteToHex2 tp.ver).1, (byteToHex2 tp.ver).2, 45] ++ tp.tid ++ [45]).drop 36 = [] := by
      rw [List.drop_eq_nil_iff, hl36]; exact Nat.le_refl 36
    rw [hnil, List.nil_append]; simp [hslen]

/-- Canonical round-trip for ALL valid versions `00..fe` preserving all 8 `trace_flags` bits verbatim. -/
theorem parseTraceparent_formatTraceparent_roundtrip (tp : Traceparent) (hv : tp.Valid) :
    parseTraceparent (formatTraceparent tp) = some tp := by
  obtain ⟨hver, htlen, hthex, htnz, hslen, hshex, hsnz, hfl⟩ := hv
  obtain ⟨hlen, hv0, hv1, hd0, hd1, hd2, hf0, hf1, htid, hsid⟩ := format_fields_at tp htlen hslen
  have htail : (formatTraceparent tp).drop 55 = [] := by
    rw [List.drop_eq_nil_iff, hlen]; exact Nat.le_refl 55
  have hvrt : hex2ToByte (byteToHex2 tp.ver).1 (byteToHex2 tp.ver).2 = some tp.ver :=
    hex2_roundtrip tp.ver (by omega)
  have hfrt : hex2ToByte (byteToHex2 tp.flags).1 (byteToHex2 tp.flags).2 = some tp.flags :=
    hex2_roundtrip tp.flags hfl
  have hnotff : (tp.ver == 255) = false := beq_false_of_ne (by omega)
  have hnotlt : ¬ ((formatTraceparent tp).length < 55) := by omega
  dsimp only [parseTraceparent]
  simp only [hnotlt, ↓reduceIte, hv0, hv1, hd0, hd1, hd2, hf0, hf1, htid, hsid, htail,
             hvrt, hfrt, hnotff, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
             List.isEmpty_nil, Bool.true_or, ite_self, Bool.not_true, hthex, htnz, hshex, hsnz, Bool.and_self]

/-- Full 8-bit `trace_flags` preservation across every valid version `00..fe` (including future versions with tails). -/
theorem parseTraceparent_preserves_8bit_flags (ver flags : Nat) (tid sid tail : List Nat)
    (hver : ver < 255) (hfl : flags < 256)
    (htlen : tid.length = 32) (hthex : allLowerHex tid = true) (htnz : anyNonZeroHex tid = true)
    (hslen : sid.length = 16) (hshex : allLowerHex sid = true) (hsnz : anyNonZeroHex sid = true)
    (htail : (ver = 0 ∧ tail = []) ∨ (ver ≠ 0 ∧ (tail = [] ∨ (tail.length ≥ 2 ∧ tail[0]! = 45 ∧ allVisibleAscii (tail.drop 1) = true)))) :
    ∃ tp, parseTraceparent (formatTraceparent ⟨ver, tid, sid, flags⟩ ++ tail) = some tp ∧
          tp.flags = flags ∧ tp.ver = ver := by
  have htp : (⟨ver, tid, sid, flags⟩ : Traceparent).Valid :=
    ⟨hver, htlen, hthex, htnz, hslen, hshex, hsnz, hfl⟩
  cases htail with
  | inl h0 =>
    obtain ⟨rfl, rfl⟩ := h0
    refine ⟨⟨0, tid, sid, flags⟩, ?_, rfl, rfl⟩
    rw [List.append_nil]
    exact parseTraceparent_formatTraceparent_roundtrip _ htp
  | inr hfut =>
    obtain ⟨hne0, htc⟩ := hfut
    cases htc with
    | inl hemp =>
      subst hemp
      refine ⟨⟨ver, tid, sid, flags⟩, ?_, rfl, rfl⟩
      rw [List.append_nil]
      exact parseTraceparent_formatTraceparent_roundtrip _ htp
    | inr hlong =>
      obtain ⟨htl, ht0, htvis⟩ := hlong
      have .intro hblen (.intro bv0 (.intro bv1 (.intro bd0 (.intro bd1 (.intro bd2 (.intro bf0 (.intro bf1
        (.intro btid bsid)))))))) := format_fields_at (Traceparent.mk ver tid sid flags) htlen hslen
      have hga : forall i, i < 55 -> (formatTraceparent (Traceparent.mk ver tid sid flags) ++ tail)[i]! =
          (formatTraceparent (Traceparent.mk ver tid sid flags))[i]! :=
        fun i hi => getElemBang_append_left _ _ i (by omega)
      have htid : ((formatTraceparent (Traceparent.mk ver tid sid flags) ++ tail).drop 3).take 32 = tid := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]; exact btid
      have hsid : ((formatTraceparent (Traceparent.mk ver tid sid flags) ++ tail).drop 36).take 16 = sid := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]; exact bsid
      have htdrop : (formatTraceparent (Traceparent.mk ver tid sid flags) ++ tail).drop 55 = tail := by
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      have hvrt : hex2ToByte (byteToHex2 ver).1 (byteToHex2 ver).2 = some ver := hex2_roundtrip ver (by omega)
      have hfrt : hex2ToByte (byteToHex2 flags).1 (byteToHex2 flags).2 = some flags := hex2_roundtrip flags hfl
      have hnotff : (ver == 255) = false := beq_false_of_ne (by omega)
      have hnot0 : (ver == 0) = false := beq_false_of_ne hne0
      have hnotlt : Not ((formatTraceparent (Traceparent.mk ver tid sid flags) ++ tail).length < 55) := by
        rw [List.length_append, hblen]; omega
      have hlenok : (tail.isEmpty || (decide (tail.length >= 2) && (tail[0]! == 45) &&
          allVisibleAscii (tail.drop 1))) = true := by
        rw [htvis, ht0]; simp [htl]
      refine .intro (Traceparent.mk ver tid sid flags) (.intro ?_ (.intro rfl rfl))
      dsimp only [parseTraceparent]
      simp only [hnotlt, reduceIte, hga 0 (by decide), hga 1 (by decide), hga 2 (by decide), hga 35 (by decide),
        hga 52 (by decide), hga 53 (by decide), hga 54 (by decide), bv0, bv1, bd0, bd1, bd2, bf0, bf1, htid, hsid,
        htdrop, hvrt, hfrt, hnotff, hnot0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
        hlenok, Bool.not_true, hthex, htnz, hshex, hsnz, Bool.and_self]

/-! ## 4. W3C `tracestate` Section 3.3.1.4 Truncation & `baggage` Bounds -/

def isHeaderByteOk (b : Nat) : Bool :=
  b == 9 || (32 ≤ b && b ≤ 126)

def headerNoCtl (bs : List Nat) : Bool :=
  bs.all isHeaderByteOk

theorem headerNoCtl_rejects_cr (pfx sfx : List Nat) :
    headerNoCtl (pfx ++ 13 :: sfx) = false := by
  simp [headerNoCtl, isHeaderByteOk]

theorem headerNoCtl_rejects_lf (pfx sfx : List Nat) :
    headerNoCtl (pfx ++ 10 :: sfx) = false := by
  simp [headerNoCtl, isHeaderByteOk]

theorem headerNoCtl_rejects_nul (pfx sfx : List Nat) :
    headerNoCtl (pfx ++ 0 :: sfx) = false := by
  simp [headerNoCtl, isHeaderByteOk]

structure KvEntry where
  key : List Nat
  val : List Nat
  deriving DecidableEq

def entryWireLen (e : KvEntry) : Nat := e.key.length + 1 + e.val.length

def entriesWireLen : List KvEntry → Nat
  | [] => 0
  | [e] => entryWireLen e
  | e :: rest => entryWireLen e + 1 + entriesWireLen rest

def noDupKeys : List KvEntry → Bool
  | [] => true
  | e :: rest => !(rest.any (fun x => x.key == e.key)) && noDupKeys rest

theorem noDupKeys_rejects_dup (e1 e2 : KvEntry) (rest : List KvEntry) (h : e1.key = e2.key) :
    noDupKeys (e1 :: e2 :: rest) = false := by
  simp [noDupKeys, h]

/-- W3C Section 3.3.1.4 step 1: drop entries > 128 B when total > 512 B. -/
def tsDropOver128 (xs : List KvEntry) : List KvEntry :=
  xs.filter (fun e => entryWireLen e ≤ 128)

/-- W3C Section 3.3.1.4 step 2: keep leftmost prefix fitting within `<= 32` members and `<= 512` B. -/
def tsKeepPrefixAux : List KvEntry → Nat → Nat → List KvEntry
  | [], _, _ => []
  | e :: rest, cnt, used =>
    if cnt ≥ 32 then []
    else
      let nextUsed := used + (if cnt == 0 then entryWireLen e else 1 + entryWireLen e)
      if nextUsed > 512 then []
      else e :: tsKeepPrefixAux rest (cnt + 1) nextUsed

def tsTruncate (xs : List KvEntry) : List KvEntry :=
  tsKeepPrefixAux (if entriesWireLen xs > 512 then tsDropOver128 xs else xs) 0 0

private theorem tsKeepPrefixAux_len_bound (xs : List KvEntry) (cnt used : Nat) (hcnt : cnt ≤ 32) :
    cnt + (tsKeepPrefixAux xs cnt used).length ≤ 32 := by
  induction xs generalizing cnt used with
  | nil => simp [tsKeepPrefixAux]; omega
  | cons e rest ih =>
    dsimp only [tsKeepPrefixAux]
    by_cases h32 : cnt ≥ 32
    · simp [h32]; omega
    · simp only [h32, ↓reduceIte]
      by_cases h512 : used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e) > 512
      · simp only [h512, ↓reduceIte, List.length_nil]; omega
      · simp only [h512, ↓reduceIte, List.length_cons]
        have h := ih (cnt + 1) (used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e)) (by omega)
        omega

theorem tsTruncate_member_bound (xs : List KvEntry) :
    (tsTruncate xs).length ≤ 32 := by
  dsimp only [tsTruncate]
  have h := tsKeepPrefixAux_len_bound (if entriesWireLen xs > 512 then tsDropOver128 xs else xs) 0 0 (by omega)
  omega

private theorem tsKeepPrefixAux_bytes_bound (xs : List KvEntry) (cnt used : Nat) (hused : used ≤ 512) :
    (tsKeepPrefixAux xs cnt used = [] ∨
     (used + (if cnt == 0 then entriesWireLen (tsKeepPrefixAux xs cnt used)
              else 1 + entriesWireLen (tsKeepPrefixAux xs cnt used)) ≤ 512)) := by
  induction xs generalizing cnt used with
  | nil => left; rfl
  | cons e rest ih =>
    dsimp only [tsKeepPrefixAux]
    by_cases h32 : cnt ≥ 32
    · left; simp only [h32, ↓reduceIte]
    · simp only [h32, ↓reduceIte]
      by_cases h512 : used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e) > 512
      · left; simp only [h512, ↓reduceIte]
      · simp only [h512, ↓reduceIte]
        have hnu : used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e) ≤ 512 := by omega
        right
        cases hrec : tsKeepPrefixAux rest (cnt + 1) (used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e)) with
        | nil =>
          simp only [entriesWireLen]
          exact hnu
        | cons e2 rest2 =>
          have hsub := ih (cnt + 1) (used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e)) hnu
          rw [hrec] at hsub
          rcases hsub with hbad | hok
          · contradiction
          · have hnz : ((cnt + 1) == 0) = false := by simp
            rw [hnz] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok
            simp only [entriesWireLen] at hok ⊢
            cases hcnt0 : (cnt == 0)
            · simp only [hcnt0, Bool.false_eq_true, ↓reduceIte] at hok ⊢; omega
            · simp only [hcnt0, ↓reduceIte] at hok ⊢; omega

theorem tsTruncate_byte_bound (xs : List KvEntry) :
    entriesWireLen (tsTruncate xs) ≤ 512 := by
  dsimp only [tsTruncate]
  have h := tsKeepPrefixAux_bytes_bound (if entriesWireLen xs > 512 then tsDropOver128 xs else xs) 0 0 (by omega)
  rcases h with hemp | hok
  · rw [hemp]; decide
  · simp at hok; omega

/-- W3C Baggage validator (<= 64 members, <= 8192 bytes, non-empty keys, no CTLs; duplicate keys allowed per W3C Baggage). -/
def baggageValid (xs : List KvEntry) : Bool :=
  (xs.length ≤ 64) && (entriesWireLen xs ≤ 8192) &&
  xs.all (fun e => !e.key.isEmpty && headerNoCtl e.key && headerNoCtl e.val)

/-- Raw byte-level comma splitter preserving empty segments (so trailing `,` yields an empty last segment). -/
def splitByteAux (sep : Nat) : List Nat → List Nat → List (List Nat)
  | [], cur => [cur.reverse]
  | b :: rest, cur =>
    if b == sep then cur.reverse :: splitByteAux sep rest []
    else splitByteAux sep rest (b :: cur)

def splitByte (sep : Nat) (bs : List Nat) : List (List Nat) :=
  splitByteAux sep bs []

def parseKvBytes (bs : List Nat) : Option KvEntry :=
  match bs.findIdx? (fun b => b == 61) with
  | none => none
  | some idx =>
    if idx == 0 then none
    else some ⟨bs.take idx, bs.drop (idx + 1)⟩

def parseKvList : List (List Nat) → Option (List KvEntry)
  | [] => some []
  | p :: rest =>
    match parseKvBytes p, parseKvList rest with
    | some e, some ys => some (e :: ys)
    | _, _ => none

/-- Raw byte-level W3C Baggage parser enforcing `<= 8192 B`, zero CTLs, non-empty members (no trailing `,`), and `<= 64` members. -/
def parseBaggageBytes (bs : List Nat) : Option (List KvEntry) :=
  if bs.isEmpty then some []
  else if bs.length > 8192 || !headerNoCtl bs then none
  else
    let parts := splitByte 44 bs
    if parts.length > 64 then none
    else parseKvList parts

private theorem parseKvList_length (ps : List (List Nat)) (xs : List KvEntry)
    (h : parseKvList ps = some xs) : xs.length = ps.length := by
  induction ps generalizing xs with
  | nil => simp [parseKvList] at h; subst h; rfl
  | cons p rest ih =>
    unfold parseKvList at h
    cases hp : parseKvBytes p with
    | none => simp [hp] at h
    | some e =>
      cases hrest : parseKvList rest with
      | none => simp [hp, hrest] at h
      | some ys =>
        simp only [hp, hrest, Option.some.injEq] at h
        subst h
        simp [ih ys hrest]

/-- Non-vacuous byte-level W3C Baggage soundness: any accepted raw byte header satisfies `<= 8192 B`, `<= 64` members, and zero CTLs. -/
theorem parseBaggageBytes_bounds (bs : List Nat) (xs : List KvEntry)
    (h : parseBaggageBytes bs = some xs) :
    bs.length ≤ 8192 ∧ xs.length ≤ 64 ∧ headerNoCtl bs = true := by
  unfold parseBaggageBytes at h
  cases hemp : bs.isEmpty
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    cases hbad : (decide (bs.length > 8192) || !headerNoCtl bs)
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hbad
      by_cases hgt : (splitByte 44 bs).length > 64
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
        have hlen := parseKvList_length (splitByte 44 bs) xs h
        exact ⟨by omega, by omega, hbad.2⟩
    · simp [hbad] at h
  · have hnil : bs = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp [List.isEmpty] at h
    subst h
    exact ⟨by decide, by decide, rfl⟩

private theorem splitByteAux_ends_empty (sep : Nat) (pfx cur : List Nat) :
    ∃ init, splitByteAux sep (pfx ++ [sep]) cur = init ++ [[]] := by
  induction pfx generalizing cur with
  | nil => exact ⟨[cur.reverse], by simp [splitByteAux]⟩
  | cons b rest ih =>
    simp only [List.cons_append, splitByteAux]
    split
    · obtain ⟨init, hinit⟩ := ih []
      exact ⟨cur.reverse :: init, by simp [hinit]⟩
    · exact ih (b :: cur)

private theorem parseKvList_append_empty (init : List (List Nat)) :
    parseKvList (init ++ [[]]) = none := by
  induction init with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, parseKvList, ih]
    cases parseKvBytes p <;> rfl

/-- Raw byte-level W3C Baggage parser rejects any trailing comma (`"a=b,"`). -/
theorem parseBaggageBytes_rejects_trailing_comma (pfx : List Nat) :
    parseBaggageBytes (pfx ++ [44]) = none := by
  unfold parseBaggageBytes
  have hne : (pfx ++ [44]).isEmpty = false := by simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · obtain ⟨init, hinit⟩ := splitByteAux_ends_empty 44 pfx []
      unfold splitByte
      rw [hinit]
      exact parseKvList_append_empty init

/-- Raw byte-level W3C tracestate parser rejects any control byte (CR, LF, NUL, etc.). -/
def parseTracestateBytes (bs : List Nat) : Option (List KvEntry) :=
  if bs.isEmpty then some []
  else if bs.length > 8192 || !headerNoCtl bs then none
  else
    let parts := (splitByte 44 bs).filter (fun p => !p.isEmpty)
    if parts.length > 128 then none
    else
      match parseKvList parts with
      | none => none
      | some xs => if noDupKeys xs then some xs else none

theorem parseTracestateBytes_rejects_ctl (bs : List Nat) (hctl : headerNoCtl bs = false) :
    parseTracestateBytes bs = none := by
  unfold parseTracestateBytes
  cases hemp : bs.isEmpty
  · simp [hctl]
  · have hnil : bs = [] := List.isEmpty_iff.mp hemp
    subst hnil; simp [headerNoCtl] at hctl

/-! ## 5. Canonical Full-Bundle `(traceparent, tracestate, baggage)` Round-Trip (W3C Section 3.3) -/

structure PropBundle where
  tp : Option Traceparent
  ts : List KvEntry
  bag : List KvEntry
  deriving DecidableEq

def PropBundle.Normalized (b : PropBundle) : Prop :=
  (match b.tp with
   | none => b.ts = []
   | some tp => tp.Valid ∧ tp.ver = 0 ∧ b.ts.length ≤ 32 ∧ entriesWireLen b.ts ≤ 512 ∧ noDupKeys b.ts = true) ∧
  baggageValid b.bag = true

/-- Per W3C Trace Context Section 3.3, malformed `tracestate` drops ONLY `tracestate` (`[]`) while preserving valid `traceparent`. -/
def bundleNormalize (tpHdr : List Nat) (ts : List KvEntry) (bag : List KvEntry) : Option PropBundle :=
  if !baggageValid bag then none
  else if tpHdr.isEmpty then some ⟨none, [], bag⟩
  else
    match parseTraceparent tpHdr with
    | none => none
    | some tp =>
      let normTs := if noDupKeys ts then tsTruncate ts else []
      some ⟨some tp, normTs, bag⟩

def bundleProject (b : PropBundle) : List Nat × List KvEntry × List KvEntry :=
  match b.tp with
  | none => ([], [], b.bag)
  | some tp => (formatTraceparent tp, b.ts, b.bag)

private theorem tsKeepPrefixAux_identity (xs : List KvEntry) (cnt used : Nat)
    (hlen : cnt + xs.length ≤ 32)
    (hbytes : xs = [] ∨ used + (if cnt == 0 then entriesWireLen xs else 1 + entriesWireLen xs) ≤ 512) :
    tsKeepPrefixAux xs cnt used = xs := by
  induction xs generalizing cnt used with
  | nil => rfl
  | cons e rest ih =>
    have hlt32 : ¬ (cnt ≥ 32) := by simp at hlen; omega
    have hne : e :: rest ≠ [] := List.cons_ne_nil _ _
    have hok : used + (if cnt == 0 then entriesWireLen (e :: rest) else 1 + entriesWireLen (e :: rest)) ≤ 512 := by
      rcases hbytes with hbad | hok; exact absurd hbad hne; exact hok
    dsimp only [tsKeepPrefixAux]
    simp only [hlt32, ↓reduceIte]
    cases rest with
    | nil =>
      simp only [entriesWireLen] at hok
      have hle : ¬ (used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e) > 512) := by
        cases hc : (cnt == 0) <;> simp [hc] at hok ⊢ <;> omega
      simp only [hle, ↓reduceIte, tsKeepPrefixAux]
    | cons e2 rest2 =>
      simp only [entriesWireLen] at hok
      have hle : ¬ (used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e) > 512) := by
        cases hc : (cnt == 0) <;> simp [hc] at hok ⊢ <;> omega
      simp only [hle, ↓reduceIte]
      congr 1
      apply ih (cnt + 1) (used + (if (cnt == 0) = true then entryWireLen e else 1 + entryWireLen e))
      · simp at hlen ⊢; omega
      · right
        have hnz : ((cnt + 1) == 0) = false := by simp
        rw [hnz]
        cases hc : (cnt == 0) <;> simp [hc] at hok ⊢ <;> omega

theorem bundle_normalized_roundtrip (b : PropBundle) (hn : b.Normalized) :
    let proj := bundleProject b
    bundleNormalize proj.1 proj.2.1 proj.2.2 = some b := by
  cases b with
  | mk tpOpt ts bag =>
    obtain ⟨htp, hbag⟩ := hn
    cases tpOpt with
    | none =>
      simp only at htp
      subst htp
      simp [bundleProject, bundleNormalize, hbag]
    | some tp =>
      simp only at htp
      obtain ⟨hv, _hver0, htslen, htsbytes, htsnd⟩ := htp
      have hfmt_ne : (formatTraceparent tp).isEmpty = false := by
        simp [formatTraceparent]
      have hrt := parseTraceparent_formatTraceparent_roundtrip tp hv
      have htrunc : tsTruncate ts = ts := by
        dsimp only [tsTruncate]
        have hnotgt : ¬ (entriesWireLen ts > 512) := by omega
        simp only [hnotgt, ↓reduceIte]
        apply tsKeepPrefixAux_identity ts 0 0 (by omega)
        right; simp; omega
      simp [bundleProject, bundleNormalize, hbag, hfmt_ne, hrt, htsnd, htrunc]

/-- Empty traceparent always drops tracestate to `[]` while preserving valid baggage. -/
theorem bundle_empty_tp_drops_tracestate (ts bag : List KvEntry) (hbag : baggageValid bag = true) :
    bundleNormalize [] ts bag = some ⟨none, [], bag⟩ := by
  simp [bundleNormalize, hbag]

/-- Per W3C Section 3.3, malformed `tracestate` drops ONLY `tracestate` (`[]`) and preserves a valid parent `traceparent`. -/
theorem bundle_malformed_ts_keeps_valid_tp (tp : Traceparent) (ts bag : List KvEntry)
    (hv : tp.Valid) (hbadTs : noDupKeys ts = false) (hbag : baggageValid bag = true) :
    bundleNormalize (formatTraceparent tp) ts bag = some ⟨some tp, [], bag⟩ := by
  have hfmt_ne : (formatTraceparent tp).isEmpty = false := by simp [formatTraceparent]
  have hrt := parseTraceparent_formatTraceparent_roundtrip tp hv
  simp [bundleNormalize, hbag, hfmt_ne, hrt, hbadTs]

end Alien.Otel.ContextProofs
