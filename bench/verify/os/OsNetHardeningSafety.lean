-- @alien-proof: design-spec
-- Protocol-level QUIC OOO reassembly, HPACK Huffman/header/dynamic-table, and SYN-cookie state-machine specs (NH1..NH18); extracted runtime constant/helper correspondence is proved in OsNetHardeningExtractionProofs.lean.
/-
  OsNetHardeningSafety: Init-only Lean 4.36.0 universal safety proofs (NH1..NH18) for
  AlienNet post-v3 security hardening and pure RFC codecs:
    1. QUIC v1 bounded non-overlapping sorted OOO STREAM/CRYPTO interval-geometry
       reassembly & PTO clamp (lib/os/net_quic_reasm.aln, NH1..NH6; payload conflict
       rejection ERR_PROTO is enforced at the byte-comparison layer in os_net_quic_reasm).
    2. RFC 7541 Appendix B HPACK Huffman strict Section 5.2 EOS-padding / max-out caps
       and RFC 9113 strict request header / whole-entry FIFO dynamic-table invariants
       (lib/os/net_h2.aln & lib/os/net_h2_huff.aln, NH7..NH12).
    3. TCP server M1 S5 automatic 60 s / 120 s idle expiry, backward-clock invalidation,
       and two-stage capacity-triggered SYN-cookie secret-epoch rotation guaranteeing
       strict post-recovery ledger headroom (lib/os/net_tcp_srv.aln, NH13..NH18).

  Init-only Lean 4.36.0, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

namespace OsNetHardeningSafety

set_option linter.unusedVariables false

-- =============================================================================
-- 1. QUIC Bounded Out-of-Order Interval Reassembly & PTO Clamp (NH1..NH6)
-- =============================================================================

/-- Maximum disjoint out-of-order segments per stream/CRYPTO space (QUIC-REASM-MAX-SEGS). -/
def QUIC_REASM_MAX_SEGS : Nat := 64

/-- Interval segment `(off, slen)` modeling one `(off . data)` entry in `os_net_quic_reasm`. -/
structure Seg where
  off : Nat
  slen : Nat
  deriving DecidableEq, Repr

/-- End offset `off + slen` of a segment. -/
def Seg.endOff (s : Seg) : Nat := s.off + s.slen

/-- Total buffered bytes across a segment list (matches `seg-stats`). -/
def segBytes : List Seg -> Nat
  | [] => 0
  | s :: rest => s.slen + segBytes rest

/-- Strict sortedness, non-emptiness, non-overlap, and `[floor, cap]` containment. -/
def SegsWellFormed (floor cap : Nat) : List Seg -> Prop
  | [] => True
  | s :: rest =>
      0 < s.slen /\ floor <= s.off /\ s.endOff <= cap /\
      SegsWellFormed s.endOff cap rest

private theorem segsWellFormed_mono_floor {f1 f2 cap : Nat} {segs : List Seg}
    (hle : f1 <= f2) (hwf : SegsWellFormed f2 cap segs) :
    SegsWellFormed f1 cap segs := by
  cases segs with
  | nil => trivial
  | cons s rest =>
    rcases hwf with ⟨hpos, hge, hcap, hrest⟩
    exact ⟨hpos, Nat.le_trans hle hge, hcap, hrest⟩

/-- Pure interval insertion modeling `insert-seg` on sorted non-overlapping segments. -/
def insertSeg (segs : List Seg) (off slen : Nat) : List Seg :=
  if slen == 0 then segs
  else match segs with
  | [] => [⟨off, slen⟩]
  | s :: rest =>
      let dEnd := off + slen
      let sEnd := s.endOff
      if sEnd <= off then
        s :: insertSeg rest off slen
      else if dEnd <= s.off then
        ⟨off, slen⟩ :: s :: rest
      else if off <= s.off && sEnd <= dEnd then
        insertSeg rest off slen
      else if s.off <= off && dEnd <= sEnd then
        s :: rest
      else if off < s.off then
        ⟨off, s.off - off⟩ :: s :: rest
      else
        s :: insertSeg rest sEnd (dEnd - sEnd)
termination_by segs.length

private theorem insertSeg_wf :
    ∀ (segs : List Seg) (floor cap off slen : Nat),
      SegsWellFormed floor cap segs ->
      0 < slen -> floor <= off -> off + slen <= cap ->
      SegsWellFormed floor cap (insertSeg segs off slen)
  | [], floor, cap, off, slen, _, hpos, hfl, hcap => by
      have hne : (slen == 0) = false := by cases slen with | zero => omega | succ _ => rfl
      simp only [insertSeg, hne]
      exact ⟨hpos, hfl, hcap, trivial⟩
  | s :: rest, floor, cap, off, slen, hwf, hpos, hfl, hcap => by
      have hne : (slen == 0) = false := by cases slen with | zero => omega | succ _ => rfl
      rcases hwf with ⟨hspos, hsfl, hscap, hrest⟩
      unfold insertSeg
      simp only [hne]
      by_cases h1 : s.endOff <= off
      · simp only [h1, ↓reduceIte]
        exact ⟨hspos, hsfl, hscap, insertSeg_wf rest s.endOff cap off slen hrest hpos h1 hcap⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : off + slen <= s.off
        · simp only [h2, ↓reduceIte]
          exact ⟨hpos, hfl, hcap, hspos, h2, hscap, hrest⟩
        · simp only [h2, ↓reduceIte]
          by_cases h3 : off <= s.off ∧ s.endOff <= off + slen
          · have hb3 : (decide (off <= s.off) && decide (s.endOff <= off + slen)) = true := by
              simp [h3.1, h3.2]
            simp only [hb3, ↓reduceIte]
            have hrest' : SegsWellFormed floor cap rest :=
              segsWellFormed_mono_floor (Nat.le_trans hsfl (Nat.le_add_right s.off s.slen)) hrest
            exact insertSeg_wf rest floor cap off slen hrest' hpos hfl hcap
          · have hb3 : (decide (off <= s.off) && decide (s.endOff <= off + slen)) = false := by
              by_cases ha : off <= s.off
              · have hb : ¬ (s.endOff <= off + slen) := fun h => h3 ⟨ha, h⟩
                simp [ha, hb]
              · simp [ha]
            simp only [hb3]
            by_cases h4 : s.off <= off ∧ off + slen <= s.endOff
            · have hb4 : (decide (s.off <= off) && decide (off + slen <= s.endOff)) = true := by
                simp [h4.1, h4.2]
              simp only [hb4, ↓reduceIte]
              exact ⟨hspos, hsfl, hscap, hrest⟩
            · have hb4 : (decide (s.off <= off) && decide (off + slen <= s.endOff)) = false := by
                by_cases ha : s.off <= off
                · have hb : ¬ (off + slen <= s.endOff) := fun h => h4 ⟨ha, h⟩
                  simp [ha, hb]
                · simp [ha]
              simp only [hb4]
              by_cases h5 : off < s.off
              · simp only [h5, ↓reduceIte]
                have hlen : 0 < s.off - off := by omega
                refine ⟨hlen, hfl, ?_, hspos, ?_, hscap, hrest⟩
                · simp only [Seg.endOff]; unfold Seg.endOff at *; omega
                · simp only [Seg.endOff]; omega
              · simp only [h5, ↓reduceIte]
                have hgt : s.endOff < off + slen := by unfold Seg.endOff at *; omega
                have hrem : 0 < off + slen - s.endOff := by omega
                have hcap2 : s.endOff + (off + slen - s.endOff) <= cap := by omega
                exact ⟨hspos, hsfl, hscap,
                  insertSeg_wf rest s.endOff cap s.endOff (off + slen - s.endOff)
                    hrest hrem (Nat.le_refl _) hcap2⟩

/-- Contiguous prefix drain starting at `expectOff`, returning `(drBytes, remSegs)`. -/
def drainPrefix (segs : List Seg) (expectOff : Nat) : Nat × List Seg :=
  match segs with
  | [] => (0, [])
  | s :: rest =>
      if s.off == expectOff then
        let r := drainPrefix rest (expectOff + s.slen)
        (s.slen + r.1, r.2)
      else
        (0, s :: rest)

private theorem drainPrefix_wf :
    ∀ (segs : List Seg) (expectOff cap : Nat),
      expectOff <= cap ->
      SegsWellFormed expectOff cap segs ->
      expectOff + (drainPrefix segs expectOff).1 <= cap /\
      SegsWellFormed (expectOff + (drainPrefix segs expectOff).1) cap (drainPrefix segs expectOff).2
  | [], expectOff, cap, hle, _ => by
      simp [drainPrefix, SegsWellFormed, hle]
  | s :: rest, expectOff, cap, hle, hwf => by
      rcases hwf with ⟨hspos, hsfl, hscap, hrest⟩
      unfold drainPrefix
      by_cases heq : s.off == expectOff
      · simp only [heq, ↓reduceIte]
        have hseq : s.off = expectOff := beq_iff_eq.mp heq
        have hend : s.endOff = expectOff + s.slen := by unfold Seg.endOff; omega
        have hcap' : expectOff + s.slen <= cap := by rw [<- hend]; exact hscap
        have hrest' : SegsWellFormed (expectOff + s.slen) cap rest := by rw [<- hend]; exact hrest
        have ih := drainPrefix_wf rest (expectOff + s.slen) cap hcap' hrest'
        have hadd : expectOff + (s.slen + (drainPrefix rest (expectOff + s.slen)).1) =
            (expectOff + s.slen) + (drainPrefix rest (expectOff + s.slen)).1 := by omega
        rw [hadd]
        exact ih
      · simp only [heq]
        exact ⟨hle, hspos, hsfl, hscap, hrest⟩

/-- Output record of one `os-net-quic-reasm-step`. -/
structure ReasmOut where
  nextOff : Nat
  highestOff : Nat
  freshLen : Nat
  ooo : List Seg
  deriving DecidableEq, Repr

/-- Exact pure model of `os-net-quic-reasm-step` (lib/os/net_quic_reasm.aln). -/
def reasmStep (curOff highestOff : Nat) (ooo : List Seg)
    (off dlen cap : Nat) : Option ReasmOut :=
  if highestOff < curOff || curOff > cap || highestOff > cap || off > cap || dlen > cap - off then
    none
  else
    let endOff := off + dlen
    let newHi := if endOff > highestOff then endOff else highestOff
    if dlen == 0 || endOff <= curOff then
      some ⟨curOff, newHi, 0, ooo⟩
    else
      let adjOff := if off < curOff then curOff else off
      let adjLen := if off < curOff then endOff - curOff else dlen
      let segs1 := insertSeg ooo adjOff adjLen
      let dr := drainPrefix segs1 curOff
      let nextOff := curOff + dr.1
      let rem := dr.2
      if rem.length > QUIC_REASM_MAX_SEGS || segBytes rem > cap then
        none
      else
        some ⟨nextOff, newHi, dr.1, rem⟩

/-- NH1: Out-of-cap or malformed offset/length inputs are unconditionally rejected. -/
theorem NH1_reasm_cap_rejects_overflow
    (curOff highestOff off dlen cap : Nat) (ooo : List Seg)
    (hbad : highestOff < curOff \/ curOff > cap \/ highestOff > cap \/ off > cap \/ dlen > cap - off) :
    reasmStep curOff highestOff ooo off dlen cap = none := by
  unfold reasmStep
  have hcond :
      (decide (highestOff < curOff) || decide (curOff > cap) || decide (highestOff > cap) ||
       decide (off > cap) || decide (dlen > cap - off)) = true := by
    rcases hbad with h | h | h | h | h <;> simp [h]
  simp [hcond]

/-- NH2: Any accepted `reasmStep` preserves well-formedness, monotonicity, and `cap` containment. -/
theorem NH2_reasm_step_preserves_wellformed
    (curOff highestOff off dlen cap : Nat) (ooo : List Seg) (out : ReasmOut)
    (hwf : SegsWellFormed curOff cap ooo)
    (hstep : reasmStep curOff highestOff ooo off dlen cap = some out) :
    curOff <= out.nextOff /\
    highestOff <= out.highestOff /\
    out.highestOff <= cap /\
    out.nextOff <= cap /\
    SegsWellFormed out.nextOff cap out.ooo := by
  unfold reasmStep at hstep
  by_cases hbad :
      (decide (highestOff < curOff) || decide (curOff > cap) || decide (highestOff > cap) ||
       decide (off > cap) || decide (dlen > cap - off)) = true
  · simp [hbad] at hstep
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstep
    have hcur_le_hi : curOff <= highestOff := by
      by_cases h : curOff <= highestOff
      · exact h
      · exfalso; apply hbad; simp [show highestOff < curOff by omega]
    have hcur_cap : curOff <= cap := by
      by_cases h : curOff <= cap
      · exact h
      · exfalso; apply hbad; simp [show curOff > cap by omega]
    have hhi_cap : highestOff <= cap := by
      by_cases h : highestOff <= cap
      · exact h
      · exfalso; apply hbad; simp [show highestOff > cap by omega]
    have hoff_cap : off <= cap := by
      by_cases h : off <= cap
      · exact h
      · exfalso; apply hbad; simp [show off > cap by omega]
    have hdlen_cap : dlen <= cap - off := by
      by_cases h : dlen <= cap - off
      · exact h
      · exfalso; apply hbad; simp [show dlen > cap - off by omega]
    have hend_cap : off + dlen <= cap := by omega
    by_cases hnoop : (decide (dlen = 0) || decide (off + dlen <= curOff)) = true
    · have hnoop' : ((dlen == 0) || decide (off + dlen <= curOff)) = true := by
        simpa [beq_iff_eq] using hnoop
      simp only [hnoop', ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      refine ⟨Nat.le_refl _, ?_, ?_, hcur_cap, hwf⟩
      · dsimp only; split <;> omega
      · dsimp only; split <;> omega
    · have hnoop' : ((dlen == 0) || decide (off + dlen <= curOff)) = false := by
        cases h : ((dlen == 0) || decide (off + dlen <= curOff))
        · rfl
        · exfalso; apply hnoop; simpa [beq_iff_eq] using h
      simp only [hnoop', Bool.false_eq_true, ↓reduceIte] at hstep
      have hdpos : 0 < dlen := by
        cases dlen with
        | zero => exfalso; apply hnoop; simp
        | succ _ => omega
      have hend_gt : curOff < off + dlen := by
        by_cases h : curOff < off + dlen
        · exact h
        · exfalso; apply hnoop; simp [show off + dlen <= curOff by omega]
      have hadjPos : 0 < (if off < curOff then off + dlen - curOff else dlen) := by
        split <;> omega
      have hadjFl : curOff <= (if off < curOff then curOff else off) := by
        split <;> omega
      have hadjCap : (if off < curOff then curOff else off) +
          (if off < curOff then off + dlen - curOff else dlen) <= cap := by
        split <;> omega
      have hwf1 := insertSeg_wf ooo curOff cap
        (if off < curOff then curOff else off)
        (if off < curOff then off + dlen - curOff else dlen)
        hwf hadjPos hadjFl hadjCap
      have hdr := drainPrefix_wf
        (insertSeg ooo (if off < curOff then curOff else off)
          (if off < curOff then off + dlen - curOff else dlen))
        curOff cap hcur_cap hwf1
      by_cases hlim :
          (decide ((drainPrefix (insertSeg ooo (if off < curOff then curOff else off)
              (if off < curOff then off + dlen - curOff else dlen)) curOff).2.length > QUIC_REASM_MAX_SEGS) ||
           decide (segBytes (drainPrefix (insertSeg ooo (if off < curOff then curOff else off)
              (if off < curOff then off + dlen - curOff else dlen)) curOff).2 > cap)) = true
      · simp [hlim] at hstep
      · simp only [hlim, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨Nat.le_add_right _ _, ?_, ?_, hdr.1, hdr.2⟩
        · dsimp only; split <;> omega
        · dsimp only; split <;> omega

/-- NH3: Any accepted `reasmStep` enforces `ooo.length <= 64` and `segBytes ooo <= cap`
    (assuming the initial buffered queue already satisfies the bounds on the no-op branch). -/
theorem NH3_reasm_step_bounded_segs_and_bytes
    (curOff highestOff off dlen cap : Nat) (ooo : List Seg) (out : ReasmOut)
    (hinitLen : ooo.length <= QUIC_REASM_MAX_SEGS)
    (hinitBytes : segBytes ooo <= cap)
    (hstep : reasmStep curOff highestOff ooo off dlen cap = some out) :
    out.ooo.length <= QUIC_REASM_MAX_SEGS /\ segBytes out.ooo <= cap := by
  unfold reasmStep at hstep
  by_cases hbad :
      (decide (highestOff < curOff) || decide (curOff > cap) || decide (highestOff > cap) ||
       decide (off > cap) || decide (dlen > cap - off)) = true
  · simp [hbad] at hstep
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hnoop : ((dlen == 0) || decide (off + dlen <= curOff)) = true
    · simp only [hnoop, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      exact ⟨hinitLen, hinitBytes⟩
    · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at hstep
      let rem := (drainPrefix (insertSeg ooo (if off < curOff then curOff else off)
        (if off < curOff then off + dlen - curOff else dlen)) curOff).2
      by_cases hlim : (decide (rem.length > QUIC_REASM_MAX_SEGS) || decide (segBytes rem > cap)) = true
      · simp [rem, hlim] at hstep
      · simp only [rem, hlim, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        have h1 : ¬ (rem.length > QUIC_REASM_MAX_SEGS) := by intro hc; apply hlim; simp [hc]
        have h2 : ¬ (segBytes rem > cap) := by intro hc; apply hlim; simp [hc]
        exact ⟨Nat.le_of_not_gt h1, Nat.le_of_not_gt h2⟩

/-- NH4: Contiguous prefix drain conserves total byte count (`drBytes + segBytes rem = segBytes segs`). -/
theorem NH4_reasm_drain_exact_conservation :
    ∀ (segs : List Seg) (expectOff : Nat),
      (drainPrefix segs expectOff).1 + segBytes (drainPrefix segs expectOff).2 = segBytes segs
  | [], expectOff => by simp [drainPrefix, segBytes]
  | s :: rest, expectOff => by
      unfold drainPrefix
      by_cases heq : s.off == expectOff
      · simp only [heq, ↓reduceIte, segBytes]
        have ih := NH4_reasm_drain_exact_conservation rest (expectOff + s.slen)
        omega
      · simp [heq, segBytes]

/-- NH5: Empty or stale frames leave `curOff`, `freshLen = 0`, and `ooo` unchanged. -/
theorem NH5_reasm_stale_or_empty_is_noop
    (curOff highestOff off dlen cap : Nat) (ooo : List Seg)
    (hok : curOff <= highestOff /\ highestOff <= cap /\ off <= cap /\ dlen <= cap - off)
    (hnoop : dlen = 0 \/ off + dlen <= curOff) :
    ∃ newHi, reasmStep curOff highestOff ooo off dlen cap = some ⟨curOff, newHi, 0, ooo⟩ := by
  rcases hok with ⟨h1, h2, h3, h4⟩
  unfold reasmStep
  have hbad :
      (decide (highestOff < curOff) || decide (curOff > cap) || decide (highestOff > cap) ||
       decide (off > cap) || decide (dlen > cap - off)) = false := by
    have ha : ¬ (highestOff < curOff) := by omega
    have hb : ¬ (curOff > cap) := by omega
    have hc : ¬ (highestOff > cap) := by omega
    have hd : ¬ (off > cap) := by omega
    have he : ¬ (dlen > cap - off) := by omega
    simp [ha, hb, hc, hd, he]
  have hn : ((dlen == 0) || decide (off + dlen <= curOff)) = true := by
    rcases hnoop with h | h
    · subst h; simp
    · simp [h]
  simp only [hbad, Bool.false_eq_true, ↓reduceIte, hn]
  exact ⟨if off + dlen > highestOff then off + dlen else highestOff, rfl⟩

/-- Pure model of `os-net-quic-compute-pto-from-rtt` (lib/os/net_quic_reasm.aln). -/
def computePtoFromRtt (srtt rvar probes maxPtoMs : Int) : Int :=
  if maxPtoMs < 1 then 1
  else
    let s := if srtt < 0 then 0 else if srtt > maxPtoMs then maxPtoMs else srtt
    let rv := if rvar < 0 then 0 else if rvar > maxPtoMs then maxPtoMs else rvar
    let var4 := 4 * rv
    let base0 := s + (if var4 > 1 then var4 else 1) + 25
    let base := if base0 > maxPtoMs then maxPtoMs else base0
    let sh : Nat := if probes < 0 then 0 else if probes > 6 then 6 else probes.toNat
    let raw := base * Int.ofNat (2 ^ sh)
    if raw < 1 then 1 else if raw > maxPtoMs then maxPtoMs else raw

/-- NH6: Clamped RFC 9002 PTO is universally bounded in `[1, max 1 maxPtoMs]`. -/
theorem NH6_pto_clamped_positive (srtt rvar probes maxPtoMs : Int) :
    1 <= computePtoFromRtt srtt rvar probes maxPtoMs /\
    computePtoFromRtt srtt rvar probes maxPtoMs <= (if maxPtoMs < 1 then 1 else maxPtoMs) := by
  unfold computePtoFromRtt
  by_cases hm : maxPtoMs < 1
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    split
    · omega
    · split <;> omega

-- =============================================================================
-- 2. RFC 7541 HPACK Huffman & RFC 9113 Header Validation (NH7..NH12)
-- =============================================================================

/-- Exact RFC 7541 Section 5.2 trailing-bits verification (`1 <= nb <= 7`, no complete symbol). -/
def huffTerminalPadValid (nb rem : Nat) : Bool :=
  (1 <= nb && nb <= 7) && (rem == (2 ^ nb) - 1)

/-- NH7: Terminal Huffman padding accepts iff `1 <= nb <= 7` and all `nb` bits are `1` (EOS prefix),
    rejecting overlong (>= 8 bit) padding and any non-1 padding bit. -/
theorem NH7_huff_eos_padding_strict_iff (nb rem : Nat) :
    huffTerminalPadValid nb rem = true <-> (1 <= nb /\ nb <= 7 /\ rem = 2 ^ nb - 1) := by
  unfold huffTerminalPadValid
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Packed `(nb, rem)` budget state matching `huff-dec-burst` / `huff-dec-tail` (`nr = nb + 128 * rem`). -/
def huffEmitAllowed (remOut k : Nat) : Bool := decide (k <= remOut)

/-- Recursive output emission under `maxOut` budget. -/
def huffEmitN (remOut produced k : Nat) : Option (Nat × Nat) :=
  if huffEmitAllowed remOut k then some (remOut - k, produced + k) else none

/-- NH8: Every accepted Huffman symbol emission preserves `produced + remOut = maxOut` and `produced <= maxOut`. -/
theorem NH8_huff_max_out_enforced (maxOut remOut produced k remOut' produced' : Nat)
    (hinv : produced + remOut = maxOut)
    (hstep : huffEmitN remOut produced k = some (remOut', produced')) :
    produced' + remOut' = maxOut /\ produced' <= maxOut := by
  unfold huffEmitN huffEmitAllowed at hstep
  split at hstep
  · rename_i hk
    simp only [decide_eq_true_eq] at hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    omega
  · cases hstep

/-- RFC 7541 Section 4.1 entry size `len(name) + len(val) + 32`. -/
def hpackEntrySize (nlen vlen : Nat) : Nat := nlen + vlen + 32

/-- RFC 9113 header-list limits matching `H2-MAX-HEADERS = 128` and `H2-MAX-HEADER-LIST-SIZE = 16384`. -/
def H2_MAX_HEADERS : Nat := 128
def H2_MAX_HEADER_LIST_SIZE : Nat := 16384

/-- Accumulate one header into `(used, cnt)` enforcing both caps. -/
def hpackAdmitHeader (used cnt nlen vlen : Nat) : Option (Nat × Nat) :=
  let used2 := used + hpackEntrySize nlen vlen
  if cnt >= H2_MAX_HEADERS || used2 > H2_MAX_HEADER_LIST_SIZE then none
  else some (used2, cnt + 1)

/-- NH9: Every accepted HPACK header strictly increases `used` by >= 32 and preserves `used <= 16384` and `cnt <= 128`. -/
theorem NH9_hpack_header_list_cap_enforced (used cnt nlen vlen used' cnt' : Nat)
    (hstep : hpackAdmitHeader used cnt nlen vlen = some (used', cnt')) :
    used + 32 <= used' /\ used' <= H2_MAX_HEADER_LIST_SIZE /\ cnt' <= H2_MAX_HEADERS := by
  unfold hpackAdmitHeader hpackEntrySize H2_MAX_HEADERS H2_MAX_HEADER_LIST_SIZE at *
  by_cases hlim : (decide (cnt >= 128) || decide (used + (nlen + vlen + 32) > 16384)) = true
  · simp [hlim] at hstep
  · simp only [hlim, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    have h1 : ¬ (cnt >= 128) := by intro hc; apply hlim; simp [hc]
    have h2 : ¬ (used + (nlen + vlen + 32) > 16384) := by intro hc; apply hlim; simp [hc]
    omega

/-- RFC 9113 Section 8.2.2 forbidden request header predicate matching `h2-forbidden-req-hdr-p`. -/
def h2ForbiddenReqHdr (lname valLower : String) : Bool :=
  lname == "" ||
  lname.startsWith ":" ||
  lname == "connection" ||
  lname == "keep-alive" ||
  lname == "proxy-connection" ||
  lname == "transfer-encoding" ||
  (lname == "te" && valLower != "trailers") ||
  lname == "upgrade" ||
  lname == "host"

/-- NH10: All RFC 9113 Section 8.2.2 forbidden request headers (including `te != "trailers"` and `:*`) are rejected. -/
theorem NH10_h2_forbidden_headers_rejected (valLower : String) :
    h2ForbiddenReqHdr "" valLower = true /\
    h2ForbiddenReqHdr ":method" valLower = true /\
    h2ForbiddenReqHdr "connection" valLower = true /\
    h2ForbiddenReqHdr "keep-alive" valLower = true /\
    h2ForbiddenReqHdr "proxy-connection" valLower = true /\
    h2ForbiddenReqHdr "transfer-encoding" valLower = true /\
    h2ForbiddenReqHdr "upgrade" valLower = true /\
    h2ForbiddenReqHdr "host" valLower = true /\
    (valLower ≠ "trailers" -> h2ForbiddenReqHdr "te" valLower = true) := by
  refine ⟨by simp [h2ForbiddenReqHdr], by simp [h2ForbiddenReqHdr], by simp [h2ForbiddenReqHdr],
          by simp [h2ForbiddenReqHdr], by simp [h2ForbiddenReqHdr], by simp [h2ForbiddenReqHdr],
          by simp [h2ForbiddenReqHdr], by simp [h2ForbiddenReqHdr], ?_⟩
  intro hne
  unfold h2ForbiddenReqHdr
  have hneB : (valLower != "trailers") = true := by
    simp [bne_iff_ne, hne]
  simp [hneB]

/-- RFC 9110/9113 byte-level value smuggle & OWS-edge check matching `val-smuggle-and-bits` + `ows`. -/
def h2ValByteOk (b : UInt8) : Bool :=
  b != 0 && b != 10 && b != 13

def h2ValBytesOk (bs : List UInt8) : Bool :=
  bs.all h2ValByteOk &&
  match bs with
  | [] => true
  | b0 :: tail =>
      let bn := (b0 :: tail).getLast (by simp)
      b0 != 32 && b0 != 9 && bn != 32 && bn != 9

/-- NH11: Any header value containing CR (13), LF (10), or NUL (0), or leading SP (32)/HTAB (9) is rejected. -/
theorem NH11_h2_crlf_nul_ows_rejected (bs : List UInt8) :
    ((0 : UInt8) ∈ bs \/ (10 : UInt8) ∈ bs \/ (13 : UInt8) ∈ bs -> h2ValBytesOk bs = false) /\
    (∀ rest, h2ValBytesOk ((32 : UInt8) :: rest) = false /\ h2ValBytesOk ((9 : UInt8) :: rest) = false) := by
  constructor
  · intro hmem
    unfold h2ValBytesOk
    have hall : bs.all h2ValByteOk = false := by
      rw [List.all_eq_false]
      rcases hmem with h | h | h
      · exact ⟨0, h, by decide⟩
      · exact ⟨10, h, by decide⟩
      · exact ⟨13, h, by decide⟩
    simp [hall]
  · intro rest
    constructor <;> simp [h2ValBytesOk]

/-- Pure dynamic-table whole-entry FIFO eviction model matching `dyn-evict` / `os-net-h2-hpack-dyn-insert` / `dyn-resize`. -/
def H2_MAX_HEADER_TABLE_SIZE : Nat := 4096

/-- Sum of RFC 7541 Section 4.1 entry sizes across a dynamic-table entry list (newest at head, oldest at tail). -/
def dynTotalSize : List Nat -> Nat
  | [] => 0
  | e :: rest => e + dynTotalSize rest

structure DynTbl where
  entries : List Nat
  maxSize : Nat
  deriving DecidableEq, Repr

/-- Exact whole-entry oldest-first FIFO eviction matching `dyn-evict` in `lib/os/net_h2.aln`. -/
def dynEvictOldest (es : List Nat) (budget : Nat) : List Nat :=
  if dynTotalSize es <= budget then es
  else match hrev : es.reverse with
  | [] => []
  | _ :: rrest => dynEvictOldest rrest.reverse budget
termination_by es.length
decreasing_by
  have h1 := congrArg List.length hrev
  simp at h1
  simp; omega

private theorem dynEvictOldest_le (es : List Nat) (budget : Nat) :
    dynTotalSize (dynEvictOldest es budget) <= budget := by
  unfold dynEvictOldest
  split
  · assumption
  · split
    · simp [dynTotalSize]
    · rename_i _ rrest hrev
      have _ : rrest.length < es.length := by
        have h1 := congrArg List.length hrev
        simp at h1
        omega
      exact dynEvictOldest_le rrest.reverse budget
termination_by es.length

def dynInsert (tbl : DynTbl) (esz : Nat) : DynTbl :=
  if esz > tbl.maxSize then ⟨[], tbl.maxSize⟩
  else ⟨esz :: dynEvictOldest tbl.entries (tbl.maxSize - esz), tbl.maxSize⟩

def dynResize (tbl : DynTbl) (newMax : Nat) : Option DynTbl :=
  if newMax > H2_MAX_HEADER_TABLE_SIZE then none
  else some ⟨dynEvictOldest tbl.entries newMax, newMax⟩

/-- NH12: Whole-entry FIFO `dynInsert` and `dynResize` preserve `dynTotalSize entries <= maxSize <= 4096`
    and evict whole entries cleanly (e.g., inserting 40 into `[40]` at max 64 leaves `[40]` of size 40). -/
theorem NH12_h2_hpack_reset_sync_preserves_dyn_cap (tbl : DynTbl) (esz newMax : Nat)
    (hinv : dynTotalSize tbl.entries <= tbl.maxSize /\ tbl.maxSize <= H2_MAX_HEADER_TABLE_SIZE) :
    (dynTotalSize (dynInsert tbl esz).entries <= (dynInsert tbl esz).maxSize /\
     (dynInsert tbl esz).maxSize <= H2_MAX_HEADER_TABLE_SIZE) /\
    (∀ tbl2, dynResize tbl newMax = some tbl2 ->
      dynTotalSize tbl2.entries <= tbl2.maxSize /\ tbl2.maxSize <= H2_MAX_HEADER_TABLE_SIZE) := by
  constructor
  · unfold dynInsert
    split
    · exact ⟨Nat.zero_le _, hinv.2⟩
    · rename_i hle
      have hev := dynEvictOldest_le tbl.entries (tbl.maxSize - esz)
      dsimp only [dynTotalSize]
      omega
  · intro tbl2 hres
    unfold dynResize at hres
    split at hres
    · cases hres
    · rename_i hle
      simp only [Option.some.injEq] at hres
      subst hres
      dsimp only
      exact ⟨dynEvictOldest_le tbl.entries newMax, by omega⟩

-- =============================================================================
-- 3. TCP Server M1 S5 SYN-Cookie Auto-Rotation & Idle Expiry (NH13..NH18)
-- =============================================================================

/-- Constants matching `SRV-COOKIE-ROTATE-MS` (60 s) and `SRV-MAX-CONSUMED-COOKIES` (256). -/
def SRV_COOKIE_ROTATE_MS : Nat := 60000
def SRV_MAX_CONSUMED_COOKIES : Nat := 256

/-- Minimal listener SYN-cookie state modeling `maybe-auto-rotate-cookie` (lib/os/net_tcp_srv.aln). -/
structure CookieState where
  requireSynCookie : Bool
  curEpoch : Nat
  prevEpoch : Nat
  lastRotateMs : Nat
  consumed : List Nat -- epoch tag of each consumed cookie entry
  deriving DecidableEq, Repr

/-- Prune consumed-cookie ledger to entries belonging to `curEp` or `prevEp`. -/
def pruneCookies (es : List Nat) (curEp prevEp : Nat) : List Nat :=
  es.filter (fun ep => ep == curEp || ep == prevEp)

/-- Count consumed-cookie entries belonging to `ep`. -/
def countEpoch (es : List Nat) (ep : Nat) : Nat :=
  (es.filter (fun x => x == ep)).length

/-- Advance secret epoch by 1, prune expired entries, and stamp `nowMs`. -/
def rotateOnce (st : CookieState) (nowMs : Nat) : CookieState :=
  let newPrev := st.curEpoch
  let newCur := st.curEpoch + 1
  { st with
    curEpoch := newCur
    prevEpoch := newPrev
    consumed := pruneCookies st.consumed newCur newPrev
    lastRotateMs := nowMs }

/-- Two-stage full-ledger recovery matching `lib/os/net_tcp_srv.aln:444`: rotate once, and if the
    pruned ledger is still at cap (`>= 256`), advance epoch again and clear `consumed = []`. -/
def recoverFullLedger (st1 : CookieState) (nowMs : Nat) : CookieState :=
  if st1.consumed.length < SRV_MAX_CONSUMED_COOKIES then st1
  else
    let st2 := rotateOnce st1 nowMs
    if st2.consumed.length < SRV_MAX_CONSUMED_COOKIES then st2
    else { st2 with curEpoch := st2.curEpoch + 1, prevEpoch := 0, consumed := [], lastRotateMs := nowMs }

/-- Pure model of M1 S5 `maybe-auto-rotate-cookie` (lib/os/net_tcp_srv.aln, unbounded epoch Nat;
    runtime additionally saturates at ACC_MAX_ID = 2^52 - 1). -/
def maybeAutoRotate (st : CookieState) (nowMs : Nat) (onSyn : Bool) : CookieState :=
  if !st.requireSynCookie then st
  else if nowMs < st.lastRotateMs || nowMs - st.lastRotateMs >= 2 * SRV_COOKIE_ROTATE_MS then
    { st with
      curEpoch := st.curEpoch + 2
      prevEpoch := 0
      consumed := []
      lastRotateMs := nowMs }
  else
    let elapsed := nowMs - st.lastRotateMs
    let st1 :=
      if elapsed >= SRV_COOKIE_ROTATE_MS then rotateOnce st nowMs
      else if onSyn && countEpoch st.consumed st.curEpoch >= SRV_MAX_CONSUMED_COOKIES / 2 then rotateOnce st nowMs
      else st
    recoverFullLedger st1 nowMs

/-- NH13: After >= 120 s idle (or backward clock jump), `maybeAutoRotate` advances `curEpoch` by 2,
    clears `prevEpoch = 0`, and wipes `consumed = []` so no stale epoch can survive. -/
theorem NH13_idle_120s_wipes_stale_epochs (st : CookieState) (nowMs : Nat) (onSyn : Bool)
    (hreq : st.requireSynCookie = true)
    (hidle : nowMs < st.lastRotateMs \/ nowMs - st.lastRotateMs >= 2 * SRV_COOKIE_ROTATE_MS) :
    let st' := maybeAutoRotate st nowMs onSyn
    st'.curEpoch = st.curEpoch + 2 /\ st'.prevEpoch = 0 /\ st'.consumed = [] /\ st'.lastRotateMs = nowMs := by
  have hb : (decide (nowMs < st.lastRotateMs) || decide (nowMs - st.lastRotateMs >= 2 * SRV_COOKIE_ROTATE_MS)) = true := by
    cases hidle with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [maybeAutoRotate, hreq, hb]

/-- NH14: After `[60 s, 120 s)` idle with a non-full pruned ledger, `maybeAutoRotate` rotates once
    (`curEpoch + 1`, `prevEpoch = curEpoch`) and prunes all entries outside `{curEpoch + 1, curEpoch}`. -/
theorem NH14_idle_60s_rotates_once (st : CookieState) (nowMs : Nat) (onSyn : Bool)
    (hreq : st.requireSynCookie = true)
    (hge : st.lastRotateMs <= nowMs)
    (hlo : nowMs - st.lastRotateMs >= SRV_COOKIE_ROTATE_MS)
    (hhi : nowMs - st.lastRotateMs < 2 * SRV_COOKIE_ROTATE_MS)
    (hcap : (pruneCookies st.consumed (st.curEpoch + 1) st.curEpoch).length < SRV_MAX_CONSUMED_COOKIES) :
    let st' := maybeAutoRotate st nowMs onSyn
    st'.curEpoch = st.curEpoch + 1 /\ st'.prevEpoch = st.curEpoch /\
    st'.consumed = pruneCookies st.consumed (st.curEpoch + 1) st.curEpoch := by
  have hnotlt : ¬ (nowMs < st.lastRotateMs) := by omega
  have hnot2 : ¬ (nowMs - st.lastRotateMs >= 2 * SRV_COOKIE_ROTATE_MS) := by omega
  simp [maybeAutoRotate, recoverFullLedger, rotateOnce, hreq, hnotlt, hnot2, hlo, hcap]

/-- NH15: Secret epoch `curEpoch` is universally monotonic (`st'.curEpoch >= st.curEpoch`). -/
theorem NH15_epoch_strictly_monotonic (st : CookieState) (nowMs : Nat) (onSyn : Bool) :
    (maybeAutoRotate st nowMs onSyn).curEpoch >= st.curEpoch := by
  have hrec : ∀ s : CookieState, (recoverFullLedger s nowMs).curEpoch >= s.curEpoch := by
    intro s
    unfold recoverFullLedger
    split
    · omega
    · dsimp only
      split <;> simp [rotateOnce] <;> omega
  unfold maybeAutoRotate
  by_cases hreq : st.requireSynCookie
  · simp only [hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · by_cases h1 : nowMs - st.lastRotateMs >= SRV_COOKIE_ROTATE_MS
      · simp only [h1, ↓reduceIte]
        have hge := hrec (rotateOnce st nowMs)
        have hrot : (rotateOnce st nowMs).curEpoch = st.curEpoch + 1 := rfl
        omega
      · simp only [h1, ↓reduceIte]
        split
        · have hge := hrec (rotateOnce st nowMs)
          have hrot : (rotateOnce st nowMs).curEpoch = st.curEpoch + 1 := rfl
          omega
        · exact hrec st
  · simp [hreq]

/-- NH16: A full consumed-cookie ledger (`>= 256`) on an active SYN-cookie listener ALWAYS advances
    `curEpoch` strictly (`st'.curEpoch >= st.curEpoch + 1`) AND restores strict ledger headroom
    (`st'.consumed.length < 256`), ruling out permanent ledger wedging. -/
theorem NH16_cap_full_forces_rotation (st : CookieState) (nowMs : Nat) (onSyn : Bool)
    (hreq : st.requireSynCookie = true)
    (hfull : st.consumed.length >= SRV_MAX_CONSUMED_COOKIES) :
    (maybeAutoRotate st nowMs onSyn).curEpoch >= st.curEpoch + 1 /\
    (maybeAutoRotate st nowMs onSyn).consumed.length < SRV_MAX_CONSUMED_COOKIES := by
  have hrecLen : ∀ s : CookieState, (recoverFullLedger s nowMs).consumed.length < SRV_MAX_CONSUMED_COOKIES := by
    intro s
    unfold recoverFullLedger
    split
    · assumption
    · dsimp only
      split
      · assumption
      · simp [SRV_MAX_CONSUMED_COOKIES]
  have hrecEp : ∀ s : CookieState, (recoverFullLedger s nowMs).curEpoch >= s.curEpoch := by
    intro s
    unfold recoverFullLedger
    split
    · omega
    · dsimp only
      split <;> simp [rotateOnce] <;> omega
  unfold maybeAutoRotate
  simp only [hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [SRV_MAX_CONSUMED_COOKIES]
  · by_cases h1 : nowMs - st.lastRotateMs >= SRV_COOKIE_ROTATE_MS
    · simp only [h1, ↓reduceIte]
      have hge := hrecEp (rotateOnce st nowMs)
      have hrot : (rotateOnce st nowMs).curEpoch = st.curEpoch + 1 := rfl
      exact ⟨by omega, hrecLen _⟩
    · simp only [h1, ↓reduceIte]
      split
      · have hge := hrecEp (rotateOnce st nowMs)
        have hrot : (rotateOnce st nowMs).curEpoch = st.curEpoch + 1 := rfl
        exact ⟨by omega, hrecLen _⟩
      · have hnotlt : ¬ (st.consumed.length < SRV_MAX_CONSUMED_COOKIES) := by omega
        constructor
        · unfold recoverFullLedger; simp only [hnotlt, ↓reduceIte]
          split <;> simp [rotateOnce] <;> omega
        · exact hrecLen st

/-- NH17: Below full ledger cap, time rotation (`[60 s, 120 s)`) and half-cap SYN rotation
    never stack to jump `curEpoch` by `+2` (in-flight cookies remain valid in `prevEpoch`). -/
theorem NH17_no_double_stack_below_full_cap (st : CookieState) (nowMs : Nat) (onSyn : Bool)
    (hreq : st.requireSynCookie = true)
    (hge : st.lastRotateMs <= nowMs)
    (hhi : nowMs - st.lastRotateMs < 2 * SRV_COOKIE_ROTATE_MS)
    (hcap : st.consumed.length < SRV_MAX_CONSUMED_COOKIES)
    (hcapPruned : (pruneCookies st.consumed (st.curEpoch + 1) st.curEpoch).length < SRV_MAX_CONSUMED_COOKIES) :
    (maybeAutoRotate st nowMs onSyn).curEpoch <= st.curEpoch + 1 := by
  have hnotlt : ¬ (nowMs < st.lastRotateMs) := by omega
  have hnot2 : ¬ (nowMs - st.lastRotateMs >= 2 * SRV_COOKIE_ROTATE_MS) := by omega
  unfold maybeAutoRotate
  simp only [hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotlt, hnot2,
             decide_false, Bool.or_false]
  split
  · simp [recoverFullLedger, rotateOnce, hcapPruned]
  · split
    · simp [recoverFullLedger, rotateOnce, hcapPruned]
    · simp [recoverFullLedger, hcap]

/-- NH18: When `requireSynCookie = false`, `maybeAutoRotate` is the exact identity function. -/
theorem NH18_disabled_syn_cookie_is_identity (st : CookieState) (nowMs : Nat) (onSyn : Bool)
    (hdis : st.requireSynCookie = false) :
    maybeAutoRotate st nowMs onSyn = st := by
  simp [maybeAutoRotate, hdis]

end OsNetHardeningSafety

#print axioms OsNetHardeningSafety.NH1_reasm_cap_rejects_overflow
#print axioms OsNetHardeningSafety.NH2_reasm_step_preserves_wellformed
#print axioms OsNetHardeningSafety.NH3_reasm_step_bounded_segs_and_bytes
#print axioms OsNetHardeningSafety.NH4_reasm_drain_exact_conservation
#print axioms OsNetHardeningSafety.NH5_reasm_stale_or_empty_is_noop
#print axioms OsNetHardeningSafety.NH6_pto_clamped_positive
#print axioms OsNetHardeningSafety.NH7_huff_eos_padding_strict_iff
#print axioms OsNetHardeningSafety.NH8_huff_max_out_enforced
#print axioms OsNetHardeningSafety.NH9_hpack_header_list_cap_enforced
#print axioms OsNetHardeningSafety.NH10_h2_forbidden_headers_rejected
#print axioms OsNetHardeningSafety.NH11_h2_crlf_nul_ows_rejected
#print axioms OsNetHardeningSafety.NH12_h2_hpack_reset_sync_preserves_dyn_cap
#print axioms OsNetHardeningSafety.NH13_idle_120s_wipes_stale_epochs
#print axioms OsNetHardeningSafety.NH14_idle_60s_rotates_once
#print axioms OsNetHardeningSafety.NH15_epoch_strictly_monotonic
#print axioms OsNetHardeningSafety.NH16_cap_full_forces_rotation
#print axioms OsNetHardeningSafety.NH17_no_double_stack_below_full_cap
#print axioms OsNetHardeningSafety.NH18_disabled_syn_cookie_is_identity
