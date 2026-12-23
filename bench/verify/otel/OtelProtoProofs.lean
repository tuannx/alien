/-
  bench/verify/otel/OtelProtoProofs.lean
  Dependency-free Lean 4.37.1 (Init-only, zero Mathlib, 0 sorry, 0 sorryAx) mechanized proofs
  for pure integer/byte `lib/otel/proto_wire.aln` (ZERO f64, ZERO sjson; ALIEN-OTEL-DESIGN.md Section 6.2):
    - Frozen `OTEL_RAW_V1` header, `otel_flags_u32` bit layout, non-zero top-level trace_id/span_id,
      all-zero parent_span_id root sentinel, TLV tag/singleton/count-parity, and cap enforcement
    - Protobuf varint & tag encoding validity and exact round-trip decoding
    - Exact Protobuf submessage length-delimited framing length conservation & decode round-trip
    - RFC 3629 `otel-sanitize-utf8` output well-formedness & idempotence on valid UTF-8
-/

namespace Alien.Otel.ProtoProofs

/-! ## 1. Frozen `OTEL_RAW_V1` Header, Flags, TLV & Cap Validation -/

def RAW_HDR_LEN : Nat := 80
def RAW_MAX_NAME : Nat := 1024
def RAW_MAX_INLINE_TLV : Nat := 2048
def RAW_MAX_DYN_TLV : Nat := 16384
def RAW_MAX_VAL_DEPTH : Nat := 8
def RAW_MAX_VAL_NODES : Nat := 256
def RAW_MAX_VAL_BYTES : Nat := 4096
def RAW_MAX_ATTRS : Nat := 128
def RAW_MAX_EVENTS : Nat := 128
def RAW_MAX_LINKS : Nat := 128

structure RawHeader where
  magic : Nat
  flags : Nat
  tidNonZero : Bool
  sidNonZero : Bool
  pidNonZero : Bool
  eventCnt : Nat
  nameLen : Nat
  inlineTlvLen : Nat
  dynTlvLen : Nat
  reserved : Nat
  totalBytes : Nat
  deriving DecidableEq

/-- Exact bit layout of `otel_flags_u32` (Section 4.4). -/
def flagsValid (fl : Nat) : Bool :=
  let hasRem := (fl / 256) % 2
  let isRem := (fl / 512) % 2
  let rMid := (fl / 1024) % 64
  let skind := (fl / 65536) % 8
  let scode := (fl / 524288) % 4
  let rHi1 := (fl / 2097152) % 8
  let icnt := (fl / 16777216) % 8
  let rHi2 := (fl / 134217728) % 32
  (rMid == 0) && (rHi1 == 0) && (rHi2 == 0) &&
  (!(isRem == 1 && hasRem == 0)) &&
  (skind ≤ 5) && (scode ≤ 2) && (icnt ≤ 4)

def MAGIC_OTR1 : Nat := 0x3152544F

def headerValid (h : RawHeader) : Bool :=
  (h.magic == MAGIC_OTR1) &&
  flagsValid h.flags &&
  (h.reserved == 0) &&
  h.tidNonZero &&
  h.sidNonZero &&
  (h.nameLen ≤ RAW_MAX_NAME) &&
  (h.inlineTlvLen ≤ RAW_MAX_INLINE_TLV) &&
  (h.dynTlvLen ≤ RAW_MAX_DYN_TLV) &&
  (h.eventCnt ≤ RAW_MAX_EVENTS) &&
  (RAW_HDR_LEN + h.nameLen + h.inlineTlvLen + h.dynTlvLen == h.totalBytes)

theorem flagsValid_rejects_remote_without_has (fl : Nat)
    (his : (fl / 512) % 2 = 1) (hno : (fl / 256) % 2 = 0) :
    flagsValid fl = false := by
  unfold flagsValid
  simp [his, hno]

theorem flagsValid_rejects_reserved_mid (fl : Nat) (h : (fl / 1024) % 64 ≠ 0) :
    flagsValid fl = false := by
  unfold flagsValid
  have h1 : ((fl / 1024) % 64 == 0) = false := beq_false_of_ne h
  simp [h1]

theorem flagsValid_rejects_reserved_hi1 (fl : Nat) (h : (fl / 2097152) % 8 ≠ 0) :
    flagsValid fl = false := by
  unfold flagsValid
  have h1 : ((fl / 2097152) % 8 == 0) = false := beq_false_of_ne h
  simp [h1]

theorem flagsValid_rejects_reserved_hi2 (fl : Nat) (h : (fl / 134217728) % 32 ≠ 0) :
    flagsValid fl = false := by
  grind [flagsValid]

theorem flagsValid_rejects_bad_span_kind (fl : Nat) (h : (fl / 65536) % 8 ≥ 6) :
    flagsValid fl = false := by
  unfold flagsValid
  have h1 : decide ((fl / 65536) % 8 ≤ 5) = false := by simp; omega
  simp [h1]

theorem flagsValid_rejects_bad_status_code (fl : Nat) (h : (fl / 524288) % 4 = 3) :
    flagsValid fl = false := by
  unfold flagsValid
  simp [h]

theorem flagsValid_rejects_bad_inline_cnt (fl : Nat) (h : (fl / 16777216) % 8 ≥ 5) :
    flagsValid fl = false := by
  unfold flagsValid
  have h1 : decide ((fl / 16777216) % 8 ≤ 4) = false := by simp; omega
  simp [h1]

theorem headerValid_rejects_zero_tid (h : RawHeader) (hz : h.tidNonZero = false) :
    headerValid h = false := by
  unfold headerValid; simp [hz]

theorem headerValid_rejects_zero_sid (h : RawHeader) (hz : h.sidNonZero = false) :
    headerValid h = false := by
  unfold headerValid; simp [hz]

/-- Concrete 80-byte raw header reader checking magic `"OTR1"`, flags, non-zero tid/sid, and exact length. -/
def rdU16Le (bs : List Nat) (off : Nat) : Nat :=
  bs[off]! + bs[off + 1]! * 256

def rdU32Le (bs : List Nat) (off : Nat) : Nat :=
  bs[off]! + bs[off + 1]! * 256 + bs[off + 2]! * 65536 + bs[off + 3]! * 16777216

def anyNonZeroByte (bs : List Nat) : Bool :=
  bs.any (fun b => b != 0)

def headerValidBytes (raw : List Nat) : Bool :=
  if raw.length < 80 then false
  else
    let magic := rdU32Le raw 0
    let fl := rdU32Le raw 4
    let tidNz := anyNonZeroByte ((raw.drop 8).take 16)
    let sidNz := anyNonZeroByte ((raw.drop 24).take 8)
    let evCnt := rdU16Le raw 62
    let nlen := rdU32Le raw 64
    let ilen := rdU32Le raw 68
    let dlen := rdU32Le raw 72
    let rsv := rdU32Le raw 76
    (magic == MAGIC_OTR1) && flagsValid fl && (rsv == 0) &&
    tidNz && sidNz && (nlen ≤ RAW_MAX_NAME) && (ilen ≤ RAW_MAX_INLINE_TLV) &&
    (dlen ≤ RAW_MAX_DYN_TLV) && (evCnt ≤ RAW_MAX_EVENTS) &&
    (RAW_HDR_LEN + nlen + ilen + dlen == raw.length)

/-- Non-vacuous witness: a real 80-byte root span with all-zero `parent_span_id` (bytes 32..39 = 0) passes `headerValidBytes`. -/
def rootSpanWitness80 : List Nat :=
  [79, 84, 82, 49, 1, 0, 0, 0] ++
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
  [1, 0, 0, 0, 0, 0, 0, 0] ++
  [0, 0, 0, 0, 0, 0, 0, 0] ++
  List.replicate 40 0

theorem headerValidBytes_accepts_concrete_root_span :
    headerValidBytes rootSpanWitness80 = true ∧
    anyNonZeroByte ((rootSpanWitness80.drop 32).take 8) = false := by
  exact ⟨by decide, by decide⟩

/-- Root-span sentinel: flipping `pidNonZero` to `false` (all-zero `parent_span_id`) leaves header validity unchanged. -/
theorem headerValid_accepts_zero_parent_span_id (h : RawHeader) :
    headerValid { h with pidNonZero := false } = headerValid h := by
  rfl

theorem headerValid_rejects_length_mismatch (h : RawHeader)
    (hne : RAW_HDR_LEN + h.nameLen + h.inlineTlvLen + h.dynTlvLen ≠ h.totalBytes) :
    headerValid h = false := by
  grind [RAW_HDR_LEN, headerValid]

theorem headerValid_total_size_bound (h : RawHeader) (hv : headerValid h = true) :
    h.totalBytes ≤ 19536 := by
  unfold headerValid RAW_HDR_LEN RAW_MAX_NAME RAW_MAX_INLINE_TLV RAW_MAX_DYN_TLV at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  omega

/-- Abstract TLV stream validator enforcing inline `0x04`-only, dyn singleton `0x02`/`0x03`, and cap parity. -/
def inlineTlvsValid (expectedCnt : Nat) (tags : List Nat) : Bool :=
  (tags.length == expectedCnt) && (expectedCnt ≤ 4) && tags.all (fun t => t == 4)

theorem inlineTlvsValid_rejects_non04 (cnt : Nat) (pfx sfx : List Nat) (t : Nat) (ht : t ≠ 4) :
    inlineTlvsValid cnt (pfx ++ t :: sfx) = false := by
  unfold inlineTlvsValid
  have h1 : (t == 4) = false := beq_false_of_ne ht
  simp [h1]

structure DynState where
  hasStatusMsg : Bool
  hasTracestate : Bool
  attrCnt : Nat
  evCnt : Nat
  lkCnt : Nat
  deriving DecidableEq

def stepDynTlv (st : DynState) (tag : Nat) : Option DynState :=
  match tag with
  | 2 => if st.hasStatusMsg then none else some { st with hasStatusMsg := true }
  | 3 => if st.hasTracestate then none else some { st with hasTracestate := true }
  | 4 => if st.attrCnt ≥ RAW_MAX_ATTRS then none else some { st with attrCnt := st.attrCnt + 1 }
  | 5 => if st.evCnt ≥ RAW_MAX_EVENTS then none else some { st with evCnt := st.evCnt + 1 }
  | 6 => if st.lkCnt ≥ RAW_MAX_LINKS then none else some { st with lkCnt := st.lkCnt + 1 }
  | _ => none

def foldDynTlvs : DynState → List Nat → Option DynState
  | st, [] => some st
  | st, t :: rest =>
    match stepDynTlv st t with
    | none => none
    | some st' => foldDynTlvs st' rest

theorem stepDynTlv_preserves_caps (st st' : DynState) (tag : Nat)
    (ha : st.attrCnt ≤ RAW_MAX_ATTRS) (he : st.evCnt ≤ RAW_MAX_EVENTS) (hl : st.lkCnt ≤ RAW_MAX_LINKS)
    (h : stepDynTlv st tag = some st') :
    st'.attrCnt ≤ RAW_MAX_ATTRS ∧ st'.evCnt ≤ RAW_MAX_EVENTS ∧ st'.lkCnt ≤ RAW_MAX_LINKS := by
  match tag with
  | 2 | 3 | 4 | 5 | 6 =>
    simp only [stepDynTlv] at h
    split at h
    . contradiction
    . injection h with hs
      subst hs
      refine .intro ?_ (.intro ?_ ?_) <;> (try simp only) <;> omega
  | 0 | 1 | _ + 7 =>
    simp [stepDynTlv] at h

theorem foldDynTlvs_enforces_caps (st st' : DynState) (tags : List Nat)
    (ha : st.attrCnt ≤ RAW_MAX_ATTRS) (he : st.evCnt ≤ RAW_MAX_EVENTS) (hl : st.lkCnt ≤ RAW_MAX_LINKS)
    (h : foldDynTlvs st tags = some st') :
    st'.attrCnt ≤ RAW_MAX_ATTRS ∧ st'.evCnt ≤ RAW_MAX_EVENTS ∧ st'.lkCnt ≤ RAW_MAX_LINKS := by
  induction tags generalizing st with
  | nil =>
    injection h with hs; subst hs; exact ⟨ha, he, hl⟩
  | cons t rest ih =>
    unfold foldDynTlvs at h
    cases hs : stepDynTlv st t with
    | none => simp [hs] at h
    | some st1 =>
      simp only [hs] at h
      have hc := stepDynTlv_preserves_caps st st1 t ha he hl hs
      exact ih st1 hc.1 hc.2.1 hc.2.2 h

theorem stepDynTlv_rejects_dup_status_msg (st : DynState) (h : st.hasStatusMsg = true) :
    stepDynTlv st 2 = none := by
  simp [stepDynTlv, h]

theorem stepDynTlv_rejects_dup_tracestate (st : DynState) (h : st.hasTracestate = true) :
    stepDynTlv st 3 = none := by
  simp [stepDynTlv, h]

theorem stepDynTlv_rejects_unknown_tag (st : DynState) (t : Nat) (h : t < 2 ∨ t > 6) :
    stepDynTlv st t = none := by
  match t with
  | 0 | 1 => rfl
  | 2 | 3 | 4 | 5 | 6 => omega
  | _ + 7 => rfl

/-- Full record TLV validation combining inline `0x04` count (`icnt <= 4`), dyn TLVs, and `event_cnt` parity. -/
def decodeRecordTlvs (h : RawHeader) (inlineTags dynTags : List Nat) : Option DynState :=
  let icnt := (h.flags / 16777216) % 8
  if !headerValid h || !inlineTlvsValid icnt inlineTags then none
  else
    match foldDynTlvs ⟨false, false, icnt, 0, 0⟩ dynTags with
    | none => none
    | some st => if st.evCnt == h.eventCnt then some st else none

/-- Combined `inline + dyn` attributes NEVER exceed 128 and `st.evCnt == h.eventCnt` holds on every decoded record. -/
theorem decodeRecordTlvs_parity_and_combined_cap (h : RawHeader) (itags dtags : List Nat) (st : DynState)
    (hok : decodeRecordTlvs h itags dtags = some st) :
    st.attrCnt ≤ RAW_MAX_ATTRS ∧ st.evCnt = h.eventCnt ∧ st.evCnt ≤ RAW_MAX_EVENTS ∧ st.lkCnt ≤ RAW_MAX_LINKS := by
  unfold decodeRecordTlvs at hok
  cases hbad : (!headerValid h || !inlineTlvsValid ((h.flags / 16777216) % 8) itags)
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
    have hi4 : (h.flags / 16777216) % 8 ≤ 4 := by
      unfold inlineTlvsValid at hbad
      have h2 := hbad.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.1.2
    cases hf : foldDynTlvs ⟨false, false, (h.flags / 16777216) % 8, 0, 0⟩ dtags with
    | none => simp [hf] at hok
    | some st0 =>
      simp only [hf] at hok
      cases heq : (st0.evCnt == h.eventCnt)
      · simp [heq] at hok
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hok
        subst hok
        have hc := foldDynTlvs_enforces_caps ⟨false, false, (h.flags / 16777216) % 8, 0, 0⟩ st0 dtags
          (by dsimp only; unfold RAW_MAX_ATTRS; omega) (by dsimp only; decide) (by dsimp only; decide) hf
        exact ⟨hc.1, beq_iff_eq.mp heq, hc.2.1, hc.2.2⟩
  · simp [hbad] at hok

/-- Bare event/link attribute sequence validator enforcing `<= 128` attrs and exact byte consumption. -/
def bareAttrsValid (attrCount : Nat) (attrLens : List Nat) (payloadBytes : Nat) : Bool :=
  (attrCount ≤ RAW_MAX_ATTRS) && (attrLens.length == attrCount) &&
  (attrLens.foldl (· + ·) 0 == payloadBytes)

theorem bareAttrsValid_enforces_cap_and_exact_end (cnt : Nat) (lens : List Nat) (nbytes : Nat)
    (h : bareAttrsValid cnt lens nbytes = true) :
    cnt ≤ RAW_MAX_ATTRS ∧ lens.length = cnt ∧ lens.foldl (· + ·) 0 = nbytes := by
  grind [RAW_MAX_ATTRS, bareAttrsValid]

/-- Recursive `val_tag` attribute tree enforcing `depth <= 8`, `nodes <= 256`, and `encoded <= 4096 B`. -/
inductive ValTree where
  | scalar (encodedBytes : Nat)
  | container (children : List ValTree)

mutual
  def valTreeNodes : ValTree → Nat
    | .scalar _ => 1
    | .container cs => 1 + valListNodes cs
  def valListNodes : List ValTree → Nat
    | [] => 0
    | c :: rest => valTreeNodes c + valListNodes rest
end

mutual
  def valTreeDepth : ValTree → Nat
    | .scalar _ => 0
    | .container cs => 1 + valListMaxDepth cs
  def valListMaxDepth : List ValTree → Nat
    | [] => 0
    | c :: rest => max (valTreeDepth c) (valListMaxDepth rest)
end

mutual
  def valTreeBytes : ValTree → Nat
    | .scalar b => b
    | .container cs => 3 + valListBytes cs
  def valListBytes : List ValTree → Nat
    | [] => 0
    | c :: rest => valTreeBytes c + valListBytes rest
end

def valTreeValid (t : ValTree) : Bool :=
  (valTreeDepth t ≤ RAW_MAX_VAL_DEPTH) &&
  (valTreeNodes t ≤ RAW_MAX_VAL_NODES) &&
  (valTreeBytes t ≤ RAW_MAX_VAL_BYTES)

theorem valTreeValid_enforces_bounds (t : ValTree) (h : valTreeValid t = true) :
    valTreeDepth t ≤ 8 ∧ valTreeNodes t ≤ 256 ∧ valTreeBytes t ≤ 4096 := by
  unfold valTreeValid RAW_MAX_VAL_DEPTH RAW_MAX_VAL_NODES RAW_MAX_VAL_BYTES at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem valTreeValid_rejects_depth_gt_8 (t : ValTree) (hd : valTreeDepth t > 8) :
    valTreeValid t = false := by
  unfold valTreeValid RAW_MAX_VAL_DEPTH
  have h1 : decide (valTreeDepth t ≤ 8) = false := by simp; omega
  simp [h1]

/-! ## 2. Protobuf 64-Bit Varint (Max 10 Bytes), Tag & Submessage Framing Length Conservation -/

def POW2_64 : Nat := 18446744073709551616

def encodeVarint (n : Nat) : List Nat :=
  if h : n < 128 then [n]
  else ((n % 128) + 128) :: encodeVarint (n / 128)
termination_by n
decreasing_by omega

/-- Strictly 64-bit bounded Protobuf varint decoder: rejects > 10 bytes and 10th byte > 1 (`>= 2^64`). -/
def decodeVarintAux : List Nat → Nat → Nat → Nat → Option (Nat × List Nat)
  | [], _, _, _ => none
  | b :: rest, step, shift, acc =>
    if step ≥ 10 then none
    else if step == 9 then
      if b ≤ 1 then some (acc + b * shift, rest) else none
    else if b < 128 then some (acc + b * shift, rest)
    else decodeVarintAux rest (step + 1) (shift * 128) (acc + (b - 128) * shift)

def decodeVarint (bs : List Nat) : Option (Nat × List Nat) :=
  decodeVarintAux bs 0 1 0

theorem encodeVarint_nonempty (n : Nat) : encodeVarint n ≠ [] := by
  unfold encodeVarint
  split <;> simp

/-- Rejects any 11-byte (overlong) varint stream whose first 10 bytes all carry continuation bit `>= 128`. -/
theorem decodeVarint_rejects_11_bytes (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) (tail : List Nat)
    (h0 : b0 ≥ 128) (h1 : b1 ≥ 128) (h2 : b2 ≥ 128) (h3 : b3 ≥ 128) (h4 : b4 ≥ 128)
    (h5 : b5 ≥ 128) (h6 : b6 ≥ 128) (h7 : b7 ≥ 128) (h8 : b8 ≥ 128) (h9 : b9 ≥ 128) :
    decodeVarint (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: tail) = none := by
  unfold decodeVarint
  simp [decodeVarintAux, Nat.not_lt.mpr h0, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, Nat.not_lt.mpr h4,
    Nat.not_lt.mpr h5, Nat.not_lt.mpr h6, Nat.not_lt.mpr h7, Nat.not_lt.mpr h8, Nat.not_le.mpr (by omega : 1 < b9)]

private theorem decodeVarintAux_encodeVarint (n step shift acc : Nat) (tail : List Nat)
    (hbound : step < 10 ∧ (step = 9 → n ≤ 1) ∧ (step < 9 → n < 2 ^ (64 - 7 * step))) :
    decodeVarintAux (encodeVarint n ++ tail) step shift acc = some (acc + n * shift, tail) := by
  induction n using Nat.strongRecOn generalizing step shift acc with
  | ind n ih =>
    obtain ⟨hs10, hs9, hslt⟩ := hbound
    unfold encodeVarint
    by_cases h9 : step = 9
    · subst h9
      have hle1 : n ≤ 1 := hs9 rfl
      have hlt128 : n < 128 := by omega
      simp [hlt128, decodeVarintAux, hle1]
    · have hlt9 : step < 9 := by omega
      have h9f : (step == 9) = false := beq_false_of_ne h9
      have hge10f : ¬ (step ≥ 10) := by omega
      split
      · rename_i hlt
        simp [decodeVarintAux, hge10f, h9f, hlt]
      · rename_i hge
        have hsub : n / 128 < n := by omega
        have hnotlt : ¬ ((n % 128) + 128 < 128) := by omega
        simp only [List.cons_append, decodeVarintAux, hge10f, ↓reduceIte, h9f, Bool.false_eq_true, hnotlt, Nat.add_sub_cancel]
        have hnext : step + 1 < 10 ∧ (step + 1 = 9 → n / 128 ≤ 1) ∧
            (step + 1 < 9 → n / 128 < 2 ^ (64 - 7 * (step + 1))) := by
          refine ⟨by omega, ?_, ?_⟩
          · intro h8
            have hs8 : step = 8 := by omega
            subst hs8
            have hnb := hslt (by omega)
            have h256 : 2 ^ (64 - 7 * 8) = 256 := rfl
            rw [h256] at hnb
            omega
          · intro hlt8
            have hnb := hslt hlt9
            have hpow : 2 ^ (64 - 7 * step) = 2 ^ (64 - 7 * (step + 1)) * 128 := by
              have h1 : 64 - 7 * step = (64 - 7 * (step + 1)) + 7 := by omega
              rw [h1, Nat.pow_add]
            rw [hpow] at hnb
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnb)
        rw [ih (n / 128) hsub (step + 1) (shift * 128) (acc + (n % 128) * shift) hnext]
        congr 2
        conv => rhs; rw [<- Nat.div_add_mod n 128]
        simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
        omega

/-- Exact 64-bit Protobuf varint decode-after-encode round-trip for ALL `n < 2^64` with arbitrary trailing bytes. -/
theorem decodeVarint_encodeVarint (n : Nat) (tail : List Nat) (hn : n < POW2_64) :
    decodeVarint (encodeVarint n ++ tail) = some (n, tail) := by
  unfold decodeVarint
  rw [decodeVarintAux_encodeVarint n 0 1 0 tail ⟨by omega, by omega, fun _ => by simpa [POW2_64] using hn⟩]
  simp

def encodeTag (fnum wt : Nat) : List Nat :=
  encodeVarint (fnum * 8 + wt)

def decodeTag (bs : List Nat) : Option (Nat × Nat × List Nat) :=
  match decodeVarint bs with
  | none => none
  | some (raw, rest) =>
    let fnum := raw / 8
    let wt := raw % 8
    if fnum == 0 || wt > 5 then none
    else some (fnum, wt, rest)

theorem decodeTag_encodeTag (fnum wt : Nat) (tail : List Nat)
    (hf : fnum ≥ 1) (hfmax : fnum ≤ 536870911) (hwt : wt ≤ 5) :
    decodeTag (encodeTag fnum wt ++ tail) = some (fnum, wt, tail) := by
  unfold decodeTag encodeTag
  have hlt : fnum * 8 + wt < POW2_64 := by unfold POW2_64; omega
  rw [decodeVarint_encodeVarint (fnum * 8 + wt) tail hlt]
  have hdiv : (fnum * 8 + wt) / 8 = fnum := by omega
  have hmod : (fnum * 8 + wt) % 8 = wt := by omega
  have hf0 : (fnum == 0) = false := beq_false_of_ne (by omega)
  have hwt5 : decide (wt > 5) = false := by simp; omega
  dsimp only
  simp [hdiv, hmod, hf0, hwt5]

/-- Length-delimited Protobuf submessage framing (`tag(fnum, 2) || varint(|body|) || body`). -/
def frameSubmsg (fnum : Nat) (body : List Nat) : List Nat :=
  encodeTag fnum 2 ++ encodeVarint body.length ++ body

def unframeSubmsg (bs : List Nat) : Option (Nat × List Nat × List Nat) :=
  match decodeTag bs with
  | some (fnum, 2, r1) =>
    match decodeVarint r1 with
    | some (n, r2) =>
      if r2.length < n then none
      else some (fnum, r2.take n, r2.drop n)
    | none => none
  | _ => none

/-- Exact submessage framing length conservation. -/
theorem frameSubmsg_length (fnum : Nat) (body : List Nat) :
    (frameSubmsg fnum body).length =
      (encodeTag fnum 2).length + (encodeVarint body.length).length + body.length := by
  simp [frameSubmsg, List.length_append, Nat.add_assoc]

/-- Exact submessage framing round-trip for valid field numbers (`1..2^29-1`) and 64-bit lengths. -/
theorem unframeSubmsg_frameSubmsg (fnum : Nat) (body tail : List Nat)
    (hf : fnum ≥ 1) (hfmax : fnum ≤ 536870911) (hlen : body.length < POW2_64) :
    unframeSubmsg (frameSubmsg fnum body ++ tail) = some (fnum, body, tail) := by
  unfold unframeSubmsg frameSubmsg
  rw [List.append_assoc, List.append_assoc]
  simp only [decodeTag_encodeTag fnum 2 (encodeVarint body.length ++ (body ++ tail)) hf hfmax (by decide)]
  simp only [decodeVarint_encodeVarint body.length (body ++ tail) hlen]
  simp

/-! ## 3. RFC 3629 `otel-sanitize-utf8` Well-Formedness & Idempotence -/

def isCont (b : Nat) : Bool := 128 ≤ b && b ≤ 191

def isUtf8Lead2 (b : Nat) : Bool := 194 ≤ b && b ≤ 223
def isUtf8Lead3 (b : Nat) : Bool := 224 ≤ b && b ≤ 239
def isUtf8Lead4 (b : Nat) : Bool := 240 ≤ b && b ≤ 244

def utf8Ok3 (b b1 b2 : Nat) : Bool :=
  (if b == 224 then (160 ≤ b1 && b1 ≤ 191)
   else if b == 237 then (128 ≤ b1 && b1 ≤ 159)
   else isCont b1) && isCont b2

def utf8Ok4 (b b1 b2 b3 : Nat) : Bool :=
  (if b == 240 then (144 ≤ b1 && b1 ≤ 191)
   else if b == 244 then (128 ≤ b1 && b1 ≤ 143)
   else isCont b1) && isCont b2 && isCont b3

def validUtf8 : List Nat → Bool
  | [] => true
  | b :: rest =>
    if b < 128 then validUtf8 rest
    else if isUtf8Lead2 b then
      match rest with
      | b1 :: r1 => isCont b1 && validUtf8 r1
      | [] => false
    else if isUtf8Lead3 b then
      match rest with
      | b1 :: b2 :: r2 => utf8Ok3 b b1 b2 && validUtf8 r2
      | _ => false
    else if isUtf8Lead4 b then
      match rest with
      | b1 :: b2 :: b3 :: r3 => utf8Ok4 b b1 b2 b3 && validUtf8 r3
      | _ => false
    else false

def FFFD_BYTES : List Nat := [239, 191, 189]

def sanitizeUtf8 : List Nat → List Nat
  | [] => []
  | b :: rest =>
    if b < 128 then b :: sanitizeUtf8 rest
    else if isUtf8Lead2 b then
      match rest with
      | b1 :: r1 => if isCont b1 then b :: b1 :: sanitizeUtf8 r1 else FFFD_BYTES ++ sanitizeUtf8 (b1 :: r1)
      | [] => FFFD_BYTES
    else if isUtf8Lead3 b then
      match rest with
      | b1 :: b2 :: r2 =>
        if utf8Ok3 b b1 b2 then b :: b1 :: b2 :: sanitizeUtf8 r2
        else FFFD_BYTES ++ sanitizeUtf8 (b1 :: b2 :: r2)
      | r => FFFD_BYTES ++ sanitizeUtf8 r
    else if isUtf8Lead4 b then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if utf8Ok4 b b1 b2 b3 then b :: b1 :: b2 :: b3 :: sanitizeUtf8 r3
        else FFFD_BYTES ++ sanitizeUtf8 (b1 :: b2 :: b3 :: r3)
      | r => FFFD_BYTES ++ sanitizeUtf8 r
    else FFFD_BYTES ++ sanitizeUtf8 rest

private theorem validUtf8_fffd_cons (xs : List Nat) (h : validUtf8 xs = true) :
    validUtf8 (FFFD_BYTES ++ xs) = true := by
  simp [FFFD_BYTES, validUtf8, isUtf8Lead2, isUtf8Lead3, utf8Ok3, isCont, h]

private theorem sanitizeUtf8_valid_aux (n : Nat) :
    ∀ bs : List Nat, bs.length ≤ n → validUtf8 (sanitizeUtf8 bs) = true := by
  induction n with
  | zero =>
    intro bs hlen
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro bs hlen
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp only [List.length_cons] at hlen
      have hrest : validUtf8 (sanitizeUtf8 rest) = true := ih rest (by omega)
      unfold sanitizeUtf8
      by_cases hb1 : b < 128
      · simp only [hb1, ↓reduceIte]
        unfold validUtf8; simp [hb1, hrest]
      · simp only [hb1, ↓reduceIte]
        cases h2 : isUtf8Lead2 b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h3 : isUtf8Lead3 b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h4 : isUtf8Lead4 b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact validUtf8_fffd_cons _ hrest
            · simp only [↓reduceIte]
              cases rest with
              | nil => exact validUtf8_fffd_cons [] rfl
              | cons b1 rest1 =>
                cases rest1 with
                | nil => exact validUtf8_fffd_cons _ hrest
                | cons b2 rest2 =>
                  cases rest2 with
                  | nil => exact validUtf8_fffd_cons _ hrest
                  | cons b3 r3 =>
                    cases hok4 : utf8Ok4 b b1 b2 b3
                    · simp only [hok4, Bool.false_eq_true, ↓reduceIte]
                      exact validUtf8_fffd_cons _ hrest
                    · simp only [hok4, ↓reduceIte]
                      have hr3 : validUtf8 (sanitizeUtf8 r3) = true := ih r3 (by simp at hlen; omega)
                      simp [validUtf8, hb1, h2, h3, h4, hok4, hr3]
          · simp only [↓reduceIte]
            cases rest with
            | nil => exact validUtf8_fffd_cons [] rfl
            | cons b1 rest1 =>
              cases rest1 with
              | nil => exact validUtf8_fffd_cons _ hrest
              | cons b2 r2 =>
                cases hok3 : utf8Ok3 b b1 b2
                · simp only [hok3, Bool.false_eq_true, ↓reduceIte]
                  exact validUtf8_fffd_cons _ hrest
                · simp only [hok3, ↓reduceIte]
                  have hr2 : validUtf8 (sanitizeUtf8 r2) = true := ih r2 (by simp at hlen; omega)
                  simp [validUtf8, hb1, h2, h3, hok3, hr2]
        · simp only [↓reduceIte]
          cases rest with
          | nil => exact validUtf8_fffd_cons [] rfl
          | cons b1 r1 =>
            cases hc1 : isCont b1
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              exact validUtf8_fffd_cons _ hrest
            · simp only [hc1, ↓reduceIte]
              have hr1 : validUtf8 (sanitizeUtf8 r1) = true := ih r1 (by simp at hlen; omega)
              simp [validUtf8, hb1, h2, hc1, hr1]

/-- `sanitizeUtf8` ALWAYS produces strictly valid RFC 3629 UTF-8 for every arbitrary byte sequence. -/
theorem sanitizeUtf8_always_valid (bs : List Nat) :
    validUtf8 (sanitizeUtf8 bs) = true :=
  sanitizeUtf8_valid_aux bs.length bs (Nat.le_refl _)

private theorem sanitizeUtf8_idemp_aux (n : Nat) :
    ∀ bs : List Nat, bs.length ≤ n → validUtf8 bs = true → sanitizeUtf8 bs = bs := by
  induction n with
  | zero =>
    intro bs hlen _
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro bs hlen hv
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp only [List.length_cons] at hlen
      unfold sanitizeUtf8
      by_cases hb1 : b < 128
      · unfold validUtf8 at hv; simp only [hb1, ↓reduceIte] at hv
        simp [hb1, ih rest (by omega) hv]
      · simp only [hb1, ↓reduceIte]
        unfold validUtf8 at hv
        simp only [hb1, ↓reduceIte] at hv
        cases h2 : isUtf8Lead2 b
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          cases h3 : isUtf8Lead3 b
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            cases h4 : isUtf8Lead4 b
            · simp [h4] at hv
            · simp only [h4, ↓reduceIte] at hv ⊢
              cases rest with
              | nil => simp at hv
              | cons b1 rest1 =>
                cases rest1 with
                | nil => simp at hv
                | cons b2 rest2 =>
                  cases rest2 with
                  | nil => simp at hv
                  | cons b3 r3 =>
                    simp only [Bool.and_eq_true] at hv
                    simp [hv.1, ih r3 (by simp at hlen; omega) hv.2]
          · simp only [h3, ↓reduceIte] at hv ⊢
            cases rest with
            | nil => simp at hv
            | cons b1 rest1 =>
              cases rest1 with
              | nil => simp at hv
              | cons b2 r2 =>
                simp only [Bool.and_eq_true] at hv
                simp [hv.1, ih r2 (by simp at hlen; omega) hv.2]
        · simp only [h2, ↓reduceIte] at hv ⊢
          cases rest with
          | nil => simp at hv
          | cons b1 r1 =>
            simp only [Bool.and_eq_true] at hv
            simp [hv.1, ih r1 (by simp at hlen; omega) hv.2]

/-- `sanitizeUtf8` is the identity on all already-valid RFC 3629 UTF-8 byte sequences (zero-copy fast path). -/
theorem sanitizeUtf8_idempotent (bs : List Nat) (h : validUtf8 bs = true) :
    sanitizeUtf8 bs = bs :=
  sanitizeUtf8_idemp_aux bs.length bs (Nat.le_refl _) h

end Alien.Otel.ProtoProofs
