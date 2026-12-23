-- @alien-proof: design-spec
-- Protocol-level wireless v3 RadioGate, BLE handle/TX-gate, WPAN counter, and WWAN sequence state-machine specs (WSM1..WSM20); extracted runtime constant/helper correspondence is proved in OsNetWlSmExtractionProofs.lean.
/-
  OsNetWlSmSafety: Init-only Lean 4.36.0 sequential state-machine safety proofs for
  the four AlienOS Wireless Networking v3 trusted broker engines:
    1. RadioGateWord rundown/reopen/saturation model (sticky GATE_DEAD, BIT59 pub_seq
       exhaustion, admitted close-token underflow guard, Path A reopen preconditions).
    2. BLE 5.x ble_handle_word odd/even monotonicity, single-use odd_enc_armed_once
       (including across Command Status failure), bound 0x59 promotion, and sticky
       ble_tx_gate_word TX_GATE_EXHAUSTED (lib/os/net_ble_hci.aln).
    3. IEEE 802.15.4 / 6LoWPAN 256-wide durable TX counter block reservation & reboot
       restore (exact WPAN_TX_FC_MAX = 0xFFFFFFFE, WPAN_RX_FC_MAX = 0xFFFFFFFF), plus
       MIC-gated durable RX floor replay rejection (lib/os/net_wpan.aln).
    4. WWAN LTE/5G MBIM boot-lifetime session_id purge with strictly monotonic drain
       epoch, single-use WwandCutToken consumption (delta >= 1, 4-epoch binding), and
       consumed-set RX completion replay defense (sdu_seq >= 1) (lib/os/net_wwand.aln).

  Zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
  Specification: docs/ALIEN-OS-WIRELESS-DESIGN.md Sections 0.2, 4.1, 4.2, 4.3, 6.2.
-/

namespace OsNetWlSmSafety

set_option linter.unusedVariables false

-- =============================================================================
-- 1. RadioGateWord & PubCommitWord State Machine (Section 6.2)
-- =============================================================================

/-- Bounded constants matching lib/os/net_wl_abi.aln. -/
def GATE_EPOCH_MAX : Nat := 8388607
def PENDING_CLOSES_MAX : Nat := 127
def PUB_SEQ_MAX : Nat := 576460752303423487

/-- Per-radio 64-bit atomic RadioGateWord sequential model (Section 6.2). -/
structure RadioGate where
  closed : Bool
  dead : Bool
  pendingCloses : Nat
  gateEpoch : Nat
  activeCuts : Nat
  pubExhausted : Bool
  deriving DecidableEq, Repr

/-- True iff an operational cut is legally admissible under RadioGateWord. -/
def gateCutAdmissible (g : RadioGate) : Bool :=
  !g.closed && !g.dead && g.pendingCloses == 0 && !g.pubExhausted

/-- Operational-cut entry CAS (active_cuts++ iff open, clean, and non-exhausted). -/
def gateEnterCut (g : RadioGate) : Option RadioGate :=
  if gateCutAdmissible g then
    some { g with activeCuts := g.activeCuts + 1 }
  else
    none

/-- Operational-cut exit (rejects underflow when activeCuts == 0). -/
def gateExitCut (g : RadioGate) : Option RadioGate :=
  if g.activeCuts == 0 then none else some { g with activeCuts := g.activeCuts - 1 }

/-- Unified gate-enter-terminal: sticky GATE_CLOSED | GATE_DEAD, saturating gate_epoch. -/
def gateEnterTerminal (g : RadioGate) : RadioGate :=
  { g with closed := true, dead := true, gateEpoch := GATE_EPOCH_MAX }

/-- Pre-close step returning (updated gate, admitted close token flag). -/
def gateBeginClose (g : RadioGate) : RadioGate × Bool :=
  if g.dead || g.pendingCloses >= PENDING_CLOSES_MAX || g.gateEpoch + 1 >= GATE_EPOCH_MAX then
    (gateEnterTerminal g, false)
  else
    ({ g with closed := true, pendingCloses := g.pendingCloses + 1, gateEpoch := g.gateEpoch + 1 }, true)

/-- Post-close step matching wland/wwand: non-admitted is no-op; admitted underflow rejects; fatal/max enters terminal. -/
def gateFinishClose (g : RadioGate) (admitted : Bool) (fatal : Bool) : Option RadioGate :=
  if !admitted then
    some g
  else if g.pendingCloses == 0 then
    none
  else if g.dead then
    some { g with closed := true, dead := true, pendingCloses := g.pendingCloses - 1, gateEpoch := GATE_EPOCH_MAX }
  else if fatal || g.gateEpoch + 1 >= GATE_EPOCH_MAX then
    some (gateEnterTerminal { g with pendingCloses := g.pendingCloses - 1 })
  else
    some { g with closed := true, pendingCloses := g.pendingCloses - 1, gateEpoch := g.gateEpoch + 1 }

/-- Path A Step 5 reopen transition: requires closed, non-dead, non-exhausted, drained, fwQual, and exact gAck. -/
def gateReopen (g : RadioGate) (gAck : Nat) (fwQual : Bool) : Option RadioGate :=
  if !g.closed || g.dead || g.pubExhausted || g.pendingCloses != 0 || g.activeCuts != 0 ||
     g.gateEpoch != gAck || !fwQual then
    none
  else
    some { g with closed := false }

/-- Sticky BIT59 publication exhaustion latch when advancing pub_seq hits PUB_SEQ_MAX - 1. -/
def gatePubAdvance (g : RadioGate) (pubSeq : Nat) : RadioGate × Nat :=
  if g.pubExhausted || pubSeq + 1 >= PUB_SEQ_MAX then
    ({ g with closed := true, pubExhausted := true }, PUB_SEQ_MAX)
  else
    (g, pubSeq + 1)

/-- WSM1: Once RadioGateWord is closed, terminal, pending-close, or exhausted, no cut can enter. -/
theorem WSM1_gate_no_cut_when_closed_or_dead (g : RadioGate) :
    (g.closed = true ∨ g.dead = true ∨ g.pendingCloses ≠ 0 ∨ g.pubExhausted = true) →
    gateEnterCut g = none := by
  intro h
  unfold gateEnterCut gateCutAdmissible
  rcases h with hc | hd | hp | he
  · simp [hc]
  · simp [hd]
  · have hne : (g.pendingCloses == 0) = false := by
      cases hq : (g.pendingCloses == 0)
      · rfl
      · exact False.elim (hp (beq_iff_eq.mp hq))
    simp [hne]
  · simp [he]

/-- WSM2: gateEnterTerminal permanently blocks both new operational cuts and Path A reopen. -/
theorem WSM2_gate_terminal_blocks_all_cuts (g : RadioGate) (gAck : Nat) (fwQual : Bool) :
    let g' := gateEnterTerminal g
    g'.dead = true ∧ g'.closed = true ∧ gateEnterCut g' = none ∧ gateReopen g' gAck fwQual = none := by
  simp [gateEnterTerminal, gateEnterCut, gateCutAdmissible, gateReopen]

/-- WSM3: Sticky GATE_DEAD is preserved across beginClose, finishClose, enterTerminal, and blocks reopen. -/
theorem WSM3_gate_dead_is_sticky (g : RadioGate) (admitted fatal : Bool) (gAck : Nat) (fwQual : Bool)
    (h : g.dead = true) :
    (gateBeginClose g).1.dead = true ∧
    (gateEnterTerminal g).dead = true ∧
    gateReopen g gAck fwQual = none ∧
    (∀ g', gateFinishClose g admitted fatal = some g' → g'.dead = true) := by
  refine ⟨by simp [gateBeginClose, gateEnterTerminal, h],
          by simp [gateEnterTerminal],
          by simp [gateReopen, h], ?_⟩
  intro g' hfin
  unfold gateFinishClose at hfin
  cases admitted
  · simp at hfin; subst hfin; exact h
  · simp [h] at hfin
    rcases hfin with ⟨_, rfl⟩
    rfl

/-- WSM4: Pre-close always closes the gate immediately, stays monotone in gateEpoch, and blocks cuts. -/
theorem WSM4_gate_begin_close_closes_and_monotone (g : RadioGate) (hbound : g.gateEpoch ≤ GATE_EPOCH_MAX) :
    let g' := (gateBeginClose g).1
    g'.closed = true ∧ g.gateEpoch ≤ g'.gateEpoch ∧ gateEnterCut g' = none := by
  unfold gateBeginClose
  split
  · refine ⟨rfl, hbound, ?_⟩
    simp [gateEnterTerminal, gateEnterCut, gateCutAdmissible]
  · refine ⟨rfl, Nat.le_succ g.gateEpoch, ?_⟩
    simp [gateEnterCut, gateCutAdmissible]

/-- WSM5: Hitting pending_closes saturation (127) or gateEpoch exhaustion forces sticky GATE_DEAD and non-admitted close. -/
theorem WSM5_gate_saturation_forces_terminal (g : RadioGate)
    (hsat : g.pendingCloses ≥ PENDING_CLOSES_MAX ∨ g.gateEpoch + 1 ≥ GATE_EPOCH_MAX) :
    (gateBeginClose g).1.dead = true ∧
    (gateBeginClose g).1.gateEpoch = GATE_EPOCH_MAX ∧
    (gateBeginClose g).2 = false := by
  unfold gateBeginClose
  rcases hsat with hp | he
  · have hcond : (g.dead || decide (g.pendingCloses ≥ PENDING_CLOSES_MAX) || decide (g.gateEpoch + 1 ≥ GATE_EPOCH_MAX)) = true := by
      simp [hp]
    simp [hcond, gateEnterTerminal]
  · have hcond : (g.dead || decide (g.pendingCloses ≥ PENDING_CLOSES_MAX) || decide (g.gateEpoch + 1 ≥ GATE_EPOCH_MAX)) = true := by
      simp [he]
    simp [hcond, gateEnterTerminal]

/-- WSM6: Publication sequence exhaustion at PUB_SEQ_MAX - 1 latches pubExhausted and blocks cuts and reopen. -/
theorem WSM6_pub_seq_exhaustion_latches (g : RadioGate) (pubSeq gAck : Nat) (fwQual : Bool)
    (h : pubSeq + 1 ≥ PUB_SEQ_MAX) :
    let r := gatePubAdvance g pubSeq
    r.1.pubExhausted = true ∧ r.1.closed = true ∧ r.2 = PUB_SEQ_MAX ∧
    gateEnterCut r.1 = none ∧ gateReopen r.1 gAck fwQual = none := by
  unfold gatePubAdvance
  have hcond : (g.pubExhausted || decide (pubSeq + 1 ≥ PUB_SEQ_MAX)) = true := by simp [h]
  simp [hcond, gateEnterCut, gateCutAdmissible, gateReopen]

/-- WSM7: Cut entry/exit preserves activeCuts, and admitted finishClose rejects pending_closes underflow. -/
theorem WSM7_gate_enter_exit_balanced (g g1 : RadioGate) (fatal : Bool)
    (h : gateEnterCut g = some g1) :
    (gateExitCut g1 = some g) ∧
    (g.pendingCloses = 0 → gateFinishClose g true fatal = none) := by
  refine ⟨?_, ?_⟩
  · unfold gateEnterCut at h
    split at h
    · cases h
      simp [gateExitCut]
    · cases h
  · intro hz
    simp [gateFinishClose, hz]

-- =============================================================================
-- 2. BLE 5.x ble_handle_word & ble_tx_gate_word Monotonicity (Section 4.1)
-- =============================================================================

/-- Bounded constants matching lib/os/net_wl_abi.aln. -/
def BLE_HANDLE_EPOCH_MAX : Nat := 1073741822
def BLE_TX_GATE_EPOCH_MAX : Nat := 1073741823

/-- BLE handle-word + single-use encryption-attempt + retirement state model. -/
structure BleHandle where
  fencing : Bool
  seqExhausted : Bool
  handleEpoch : Nat
  attPubSeq : Nat
  hciHandle : Nat
  expectedOddEpoch : Nat
  encAttemptPending : Bool
  oddEncArmedOnce : Bool
  retired : Bool
  needsHciReset : Bool
  deriving DecidableEq, Repr

/-- Derived live_sec_gen: non-zero iff unfenced, non-exhausted, and handle_epoch is even > 0. -/
def bleLiveSecGen (h : BleHandle) : Nat :=
  if !h.fencing && !h.seqExhausted && h.handleEpoch > 0 && h.handleEpoch % 2 == 0 then
    h.handleEpoch
  else
    0

/-- Fence handle: sets bit 63 leaving handleEpoch intact and clearing encAttemptPending. -/
def bleFenceHandle (h : BleHandle) : BleHandle :=
  { h with fencing := true, encAttemptPending := false }

/-- Failed Command Status clears encAttemptPending while retaining single-use oddEncArmedOnce = true. -/
def bleClearEncPending (h : BleHandle) : BleHandle :=
  { h with encAttemptPending := false }

/-- Re-arm handle onto the next strictly greater ODD non-zero epoch, enforcing retirement & TX drain. -/
def bleRearmOdd (h : BleHandle) (newHandle : Nat) (activeTxSubmits : Nat) (txExhausted : Bool) :
    Option BleHandle :=
  let nextOdd := if h.handleEpoch % 2 == 0 then h.handleEpoch + 1 else h.handleEpoch + 2
  if !h.retired || h.needsHciReset || activeTxSubmits != 0 || txExhausted ||
     h.seqExhausted || nextOdd >= BLE_HANDLE_EPOCH_MAX then
    none
  else
    some { fencing := false, seqExhausted := false, handleEpoch := nextOdd,
           attPubSeq := 0, hciHandle := newHandle, expectedOddEpoch := nextOdd,
           encAttemptPending := false, oddEncArmedOnce := false,
           retired := false, needsHciReset := false }

/-- Single-use arm of HCI_LE_Enable_Encryption on the current odd handle_epoch. -/
def bleArmEnc (h : BleHandle) : Option BleHandle :=
  if h.fencing || h.seqExhausted || h.retired || h.handleEpoch % 2 == 0 ||
     h.oddEncArmedOnce || h.encAttemptPending then
    none
  else
    some { h with encAttemptPending := true, oddEncArmedOnce := true }

/-- Promote odd 2k+1 -> even 2k+2 on verified 0x59 matching handle, expected odd epoch, UART latch, and Bulk-IN drain. -/
def blePromoteEncV2 (h : BleHandle) (evtHandle : Nat) (drainOk : Bool) (uartOk : Bool) (pairOk : Bool) :
    Option BleHandle :=
  if h.fencing || h.seqExhausted || h.retired || !h.encAttemptPending ||
     !drainOk || !uartOk || !pairOk || evtHandle != h.hciHandle ||
     h.handleEpoch != h.expectedOddEpoch || h.handleEpoch % 2 == 0 ||
     h.handleEpoch + 1 >= BLE_HANDLE_EPOCH_MAX then
    none
  else
    some { h with handleEpoch := h.handleEpoch + 1, attPubSeq := 0, encAttemptPending := false }

/-- WSM8: Fencing immediately zeros derived live_sec_gen while leaving handleEpoch strictly intact. -/
theorem WSM8_ble_fence_zeros_sec_gen_preserves_epoch (h : BleHandle) :
    bleLiveSecGen (bleFenceHandle h) = 0 ∧ (bleFenceHandle h).handleEpoch = h.handleEpoch := by
  simp [bleFenceHandle, bleLiveSecGen]

/-- WSM9: Handle re-arm requires retirement & drained TX, and produces a strictly greater ODD unencrypted epoch. -/
theorem WSM9_ble_rearm_strict_odd_unencrypted (h h' : BleHandle) (nh act : Nat) (txEx : Bool)
    (hr : bleRearmOdd h nh act txEx = some h') :
    h.retired = true ∧ act = 0 ∧ txEx = false ∧
    h.handleEpoch < h'.handleEpoch ∧ h'.handleEpoch % 2 = 1 ∧ bleLiveSecGen h' = 0 := by
  unfold bleRearmOdd at hr
  dsimp only at hr
  by_cases he : h.handleEpoch % 2 = 0
  · simp [he] at hr
    rcases hr with ⟨⟨⟨⟨⟨⟨hret, _⟩, hact⟩, htx⟩, _⟩, _⟩, rfl⟩
    have hmod : (h.handleEpoch + 1) % 2 = 1 := by omega
    refine ⟨hret, hact, htx, Nat.lt_succ_self h.handleEpoch, hmod, ?_⟩
    simp [bleLiveSecGen, hmod]
  · have hbeq : (h.handleEpoch % 2 == 0) = false := by
      cases hq : (h.handleEpoch % 2 == 0)
      · rfl
      · exact False.elim (he (beq_iff_eq.mp hq))
    simp [hbeq] at hr
    rcases hr with ⟨⟨⟨⟨⟨⟨hret, _⟩, hact⟩, htx⟩, _⟩, _⟩, rfl⟩
    have hmod : (h.handleEpoch + 2) % 2 = 1 := by omega
    refine ⟨hret, hact, htx, by dsimp; omega, hmod, ?_⟩
    simp [bleLiveSecGen, hmod]

/-- WSM10: Single-use encryption arming rejects any retry on the same odd epoch, even after Command Status failure. -/
theorem WSM10_ble_arm_enc_single_use (h h1 : BleHandle) (ha : bleArmEnc h = some h1) :
    bleArmEnc h1 = none ∧ bleArmEnc (bleClearEncPending h1) = none := by
  unfold bleArmEnc at ha
  split at ha
  · cases ha
  · cases ha
    simp [bleArmEnc, bleClearEncPending]

/-- WSM11: Verified 0x59 promotion binds handle/drain/UART/pairing, advances odd -> strictly greater even live_sec_gen, and blocks replay. -/
theorem WSM11_ble_promote_strict_even_and_clears_pending (h h' : BleHandle) (eh : Nat)
    (d u p : Bool) (hp : blePromoteEncV2 h eh d u p = some h') :
    eh = h.hciHandle ∧ d = true ∧ u = true ∧ p = true ∧
    h.handleEpoch < h'.handleEpoch ∧ bleLiveSecGen h' = h'.handleEpoch ∧
    blePromoteEncV2 h' eh true true true = none := by
  unfold blePromoteEncV2 at hp
  split at hp
  · cases hp
  · rename_i hnot
    cases hp
    have hf : h.fencing = false := by cases h0 : h.fencing <;> simp [h0] at hnot ⊢
    have hs : h.seqExhausted = false := by cases h0 : h.seqExhausted <;> simp [hf, h0] at hnot ⊢
    have hr : h.retired = false := by cases h0 : h.retired <;> simp [hf, hs, h0] at hnot ⊢
    have hpnd : h.encAttemptPending = true := by cases h0 : h.encAttemptPending <;> simp [hf, hs, hr, h0] at hnot ⊢
    have hd : d = true := by cases h0 : d <;> simp [hf, hs, hr, hpnd, h0] at hnot ⊢
    have hu : u = true := by cases h0 : u <;> simp [hf, hs, hr, hpnd, hd, h0] at hnot ⊢
    have hpv : p = true := by cases h0 : p <;> simp [hf, hs, hr, hpnd, hd, hu, h0] at hnot ⊢
    have heh : (eh != h.hciHandle) = false := by
      cases h0 : (eh != h.hciHandle) <;> simp [hf, hs, hr, hpnd, hd, hu, hpv, h0] at hnot ⊢
    have hodd : h.handleEpoch % 2 ≠ 0 := by
      intro hz
      simp [hf, hs, hr, hpnd, hd, hu, hpv, heh, hz] at hnot
    have heven : (h.handleEpoch + 1) % 2 = 0 := by omega
    refine ⟨by simpa [bne_eq_false_iff_eq] using heh, hd, hu, hpv,
            Nat.lt_succ_self h.handleEpoch, ?_, ?_⟩
    · simp [bleLiveSecGen, hf, hs, heven]
    · simp [blePromoteEncV2]

/-- BLE outbound ACL gate word model (ble_tx_gate_word). -/
structure BleTxGate where
  fenced : Bool
  exhausted : Bool
  epoch : Nat
  activeSubmits : Nat
  deriving DecidableEq, Repr

/-- Fence ble_tx_gate_word: latches sticky TX_GATE_EXHAUSTED at BLE_TX_GATE_EPOCH_MAX - 1. -/
def bleTxGateFence (tg : BleTxGate) : BleTxGate :=
  if tg.exhausted || tg.epoch + 1 >= BLE_TX_GATE_EPOCH_MAX then
    { tg with fenced := true, exhausted := true, epoch := BLE_TX_GATE_EPOCH_MAX }
  else
    { tg with fenced := true, epoch := tg.epoch + 1 }

/-- Re-arm ble_tx_gate_word only when fenced, non-exhausted, drained, and below max - 1. -/
def bleTxGateRearm (tg : BleTxGate) : Option BleTxGate :=
  if !tg.fenced || tg.exhausted || tg.activeSubmits != 0 || tg.epoch + 1 >= BLE_TX_GATE_EPOCH_MAX then
    none
  else
    some { fenced := false, exhausted := false, epoch := tg.epoch + 1, activeSubmits := 0 }

/-- WSM12: Sticky TX_GATE_EXHAUSTED permanently blocks re-arm and stays latched across fencing. -/
theorem WSM12_ble_tx_gate_exhausted_is_sticky (tg : BleTxGate) (hex : tg.exhausted = true) :
    bleTxGateRearm tg = none ∧ (bleTxGateFence tg).exhausted = true := by
  simp [bleTxGateRearm, bleTxGateFence, hex]

/-- WSM13: Fencing at BLE_TX_GATE_EPOCH_MAX - 1 latches TX_GATE_EXHAUSTED and prevents any re-arm. -/
theorem WSM13_ble_tx_gate_saturation_blocks_rearm (tg : BleTxGate)
    (hsat : tg.epoch + 1 ≥ BLE_TX_GATE_EPOCH_MAX) :
    let tg' := bleTxGateFence tg
    tg'.fenced = true ∧ tg'.exhausted = true ∧ bleTxGateRearm tg' = none := by
  unfold bleTxGateFence
  have hcond : (tg.exhausted || decide (tg.epoch + 1 ≥ BLE_TX_GATE_EPOCH_MAX)) = true := by simp [hsat]
  simp [hcond, bleTxGateRearm]

-- =============================================================================
-- 3. IEEE 802.15.4 / 6LoWPAN CCM* Durable Counter & RX Floor (Section 4.2)
-- =============================================================================

/-- Exact constants matching lib/os/net_wpan.aln (WPAN-TX-FC-MAX = 0xFFFFFFFE, RX max = 0xFFFFFFFF). -/
def WPAN_TX_FC_MAX : Nat := 4294967294
def WPAN_RX_FC_MAX : Nat := 4294967295
def WPAN_TX_BLOCK : Nat := 256

/-- Per-peer durable CCM* frame counter state including 256-wide reserved block end. -/
structure WpanPeerCtr where
  nextTxFc : Nat
  reservedEnd : Nat
  hasLastRx : Bool
  lastRxFc : Nat
  deriving DecidableEq, Repr

/-- Reserve the next durable TX block (up to 256 nonces, capped at WPAN_TX_FC_MAX). -/
def wpanReserveBlock (c : WpanPeerCtr) (durableOk : Bool) : Option WpanPeerCtr :=
  if !durableOk || c.reservedEnd >= WPAN_TX_FC_MAX then
    none
  else
    let newEnd := if c.reservedEnd + WPAN_TX_BLOCK <= WPAN_TX_FC_MAX
                  then c.reservedEnd + WPAN_TX_BLOCK else WPAN_TX_FC_MAX
    some { c with reservedEnd := newEnd }

/-- Consume one TX CCM* nonce strictly inside the durably reserved block [0, reservedEnd). -/
def wpanTxConsume (c : WpanPeerCtr) : Option (WpanPeerCtr × Nat) :=
  if c.nextTxFc >= c.reservedEnd || c.nextTxFc >= WPAN_TX_FC_MAX then
    none
  else
    some ({ c with nextTxFc := c.nextTxFc + 1 }, c.nextTxFc)

/-- Reboot restore (wpan-peer-ctr-restore): jumps nextTxFc to durable reservedEnd, skipping any unspent block nonces. -/
def wpanRestoreAfterReboot (c : WpanPeerCtr) : WpanPeerCtr :=
  { c with nextTxFc := c.reservedEnd }

/-- Commit a MIC-verified RX CCM* frame counter floor (strictly monotonic once hasLastRx = true). -/
def wpanRxCommitFloor (c : WpanPeerCtr) (rxFc : Nat) (micOk : Bool) (durableOk : Bool) :
    Option WpanPeerCtr :=
  if !micOk || !durableOk || rxFc >= WPAN_RX_FC_MAX || (c.hasLastRx && rxFc <= c.lastRxFc) then
    none
  else
    some { c with hasLastRx := true, lastRxFc := rxFc }

/-- WSM14: Every pre-reboot emitted TX nonce is strictly below reservedEnd, hence strictly below any post-reboot nonce. -/
theorem WSM14_wpan_tx_counter_strictly_increasing (c c1 c2 c3 : WpanPeerCtr) (n1 n2 : Nat)
    (d : Bool)
    (h1 : wpanTxConsume c = some (c1, n1))
    (hr : wpanReserveBlock (wpanRestoreAfterReboot c1) d = some c2)
    (h2 : wpanTxConsume c2 = some (c3, n2)) :
    n1 < n2 ∧ n1 < WPAN_TX_FC_MAX ∧ n2 < WPAN_TX_FC_MAX := by
  unfold wpanTxConsume at h1
  split at h1
  · cases h1
  · rename_i hnot1
    cases h1
    have hlt_res : c.nextTxFc < c.reservedEnd := by
      rcases Nat.lt_or_ge c.nextTxFc c.reservedEnd with hlt | hge
      · exact hlt
      · simp [hge] at hnot1
    have hlt1 : c.nextTxFc < WPAN_TX_FC_MAX := by
      rcases Nat.lt_or_ge c.nextTxFc WPAN_TX_FC_MAX with hlt | hge
      · exact hlt
      · simp [hge] at hnot1
    unfold wpanRestoreAfterReboot wpanReserveBlock at hr
    dsimp only at hr
    by_cases hcap : c.reservedEnd + WPAN_TX_BLOCK ≤ WPAN_TX_FC_MAX
    · simp [hcap] at hr
      rcases hr with ⟨⟨_, hres_lt⟩, rfl⟩
      unfold wpanTxConsume at h2
      dsimp only at h2
      have hge1 : ¬(c.reservedEnd ≥ c.reservedEnd + WPAN_TX_BLOCK) := by
        unfold WPAN_TX_BLOCK; omega
      have hge2 : ¬(c.reservedEnd ≥ WPAN_TX_FC_MAX) := by omega
      simp [hge1, hge2] at h2
      rcases h2 with ⟨_, rfl⟩
      exact ⟨hlt_res, hlt1, by omega⟩
    · simp [hcap] at hr
      rcases hr with ⟨⟨_, hres_lt⟩, rfl⟩
      unfold wpanTxConsume at h2
      dsimp only at h2
      have hge2 : ¬(c.reservedEnd ≥ WPAN_TX_FC_MAX) := by omega
      simp [hge2] at h2
      rcases h2 with ⟨_, rfl⟩
      exact ⟨hlt_res, hlt1, by omega⟩

/-- WSM15: TX consumption halts fail-closed at WPAN_TX_FC_MAX (0xFFFFFFFE) or unreserved block boundary. -/
theorem WSM15_wpan_tx_halt_at_max_or_non_durable (c : WpanPeerCtr)
    (h : c.nextTxFc ≥ c.reservedEnd ∨ c.nextTxFc ≥ WPAN_TX_FC_MAX) :
    wpanTxConsume c = none := by
  unfold wpanTxConsume
  rcases h with hb | hm
  · simp [hb]
  · simp [hm]

/-- WSM16: Failed MIC rejects RX floor commit, and any committed rxFc permanently blocks replay (rxReplay <= rxFc). -/
theorem WSM16_wpan_rx_floor_blocks_replay (c c1 : WpanPeerCtr) (rxFc rxReplay : Nat)
    (m1 d1 m2 d2 : Bool)
    (hc : wpanRxCommitFloor c rxFc m1 d1 = some c1)
    (hle : rxReplay ≤ rxFc) :
    m1 = true ∧ d1 = true ∧ wpanRxCommitFloor c rxReplay false d2 = none ∧
    wpanRxCommitFloor c1 rxReplay m2 d2 = none := by
  unfold wpanRxCommitFloor at hc
  split at hc
  · cases hc
  · rename_i hnot
    cases hc
    have hm1 : m1 = true := by cases hm : m1 <;> simp [hm] at hnot ⊢
    have hd1 : d1 = true := by cases hd : d1 <;> simp [hm1, hd] at hnot ⊢
    refine ⟨hm1, hd1, by simp [wpanRxCommitFloor], ?_⟩
    unfold wpanRxCommitFloor
    simp [hle]

-- =============================================================================
-- 4. WWAN MBIM Session Purge, Single-Use Cut-Token & Consumed-Set RX Replay (4.3)
-- =============================================================================

/-- WWAN PDN + drain-epoch + single-use cut-token + consumed RX set state model. -/
structure WwanState where
  rfEp : Nat
  regGen : Nat
  pdnGen : Nat
  ifcEp : Nat
  usedBytes : Nat
  quotaBytes : Nat
  usedSessions : List Nat
  lastDrainEpoch : Nat
  outstandingCuts : List Nat
  consumedRxSeqs : List Nat
  deriving DecidableEq, Repr

/-- Session open: reusing a boot-lifetime session_id requires WL-QUAL-MBIM-SESSION-PURGE + strictly fresher drainEpoch. -/
def wwanSessionOpen (st : WwanState) (sid : Nat) (qualPurge : Bool) (drainProofOk : Bool)
    (drainEpoch : Nat) : Option WwanState :=
  let seen := st.usedSessions.contains sid
  if seen && (!qualPurge || !drainProofOk || drainEpoch <= st.lastDrainEpoch) then
    none
  else
    some { st with pdnGen := st.pdnGen + 1,
                   ifcEp := st.ifcEp + 1,
                   lastDrainEpoch := if seen then drainEpoch else st.lastDrainEpoch,
                   usedSessions := if seen then st.usedSessions else sid :: st.usedSessions }

/-- Single-use WwandCutToken commit: requires cutSeq in outstandingCuts, 4-epoch match, delta >= 1, and quota bound; removes cutSeq. -/
def wwanCutCommit (st : WwanState) (cutSeq tokRf tokReg tokPdn tokIfc delta : Nat) : Option WwanState :=
  if !(st.outstandingCuts.contains cutSeq) || delta == 0 ||
     tokRf != st.rfEp || tokReg != st.regGen || tokPdn != st.pdnGen || tokIfc != st.ifcEp ||
     st.usedBytes + delta > st.quotaBytes then
    none
  else
    some { st with usedBytes := st.usedBytes + delta,
                   outstandingCuts := st.outstandingCuts.filter (fun x => x != cutSeq) }

/-- One-use consumed-set RX completion consumption matching lib/os/net_wwand.aln (sdu_seq >= 1 and unseen). -/
def wwanRxConsume (st : WwanState) (sduSeq : Nat) : Option WwanState :=
  if sduSeq == 0 || st.consumedRxSeqs.contains sduSeq then
    none
  else
    some { st with consumedRxSeqs := sduSeq :: st.consumedRxSeqs }

/-- WSM17: Reusing a boot-lifetime session_id fails closed without purge qual, valid drain proof, and strictly newer drainEpoch. -/
theorem WSM17_wwan_session_reuse_requires_purge_and_drain (st : WwanState) (sid drainEpoch : Nat)
    (qualPurge drainProofOk : Bool)
    (hseen : st.usedSessions.contains sid = true)
    (hfail : qualPurge = false ∨ drainProofOk = false ∨ drainEpoch ≤ st.lastDrainEpoch) :
    wwanSessionOpen st sid qualPurge drainProofOk drainEpoch = none := by
  unfold wwanSessionOpen
  have hmem : sid ∈ st.usedSessions := List.contains_iff_mem.mp hseen
  rcases hfail with hq | hd | hle
  · simp [hq, hmem]
  · simp [hd, hmem]
  · simp [hle, hmem]

/-- WSM18: WwandCutToken commit enforces 4-epoch binding, delta >= 1, quota cap, and single-use token consumption. -/
theorem WSM18_wwan_cut_commit_epoch_and_quota_sound (st st' : WwanState)
    (cutSeq tokRf tokReg tokPdn tokIfc delta : Nat)
    (hc : wwanCutCommit st cutSeq tokRf tokReg tokPdn tokIfc delta = some st') :
    tokRf = st.rfEp ∧ tokReg = st.regGen ∧ tokPdn = st.pdnGen ∧ tokIfc = st.ifcEp ∧
    delta ≥ 1 ∧ st'.usedBytes ≤ st.quotaBytes ∧
    wwanCutCommit st' cutSeq tokRf tokReg tokPdn tokIfc delta = none := by
  unfold wwanCutCommit at hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
  split at hc
  · cases hc
  · rename_i hnot
    cases hc
    simp only [not_or, Classical.not_not] at hnot
    have hdel : delta ≥ 1 := by
      have hne : delta ≠ 0 := hnot.1.1.1.1.1.2
      omega
    have hq : st.usedBytes + delta ≤ st.quotaBytes := by
      have hng : ¬(st.usedBytes + delta > st.quotaBytes) := hnot.2
      omega
    refine ⟨hnot.1.1.1.1.2, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hdel, hq, ?_⟩
    unfold wwanCutCommit
    simp

/-- WSM19: Opening a new PDN session bumps pdnGen and invalidates every prior WwandCutToken. -/
theorem WSM19_wwan_session_open_invalidates_prior_cut (st st1 : WwanState) (sid dEp : Nat)
    (q0 d0 : Bool) (cseq rf0 reg0 ifc0 del0 : Nat)
    (ho : wwanSessionOpen st sid q0 d0 dEp = some st1) :
    wwanCutCommit st1 cseq rf0 reg0 st.pdnGen ifc0 del0 = none := by
  unfold wwanSessionOpen at ho
  dsimp only at ho
  split at ho
  · cases ho
  · cases ho
    unfold wwanCutCommit
    have hne : (st.pdnGen != st.pdnGen + 1) = true := by simp [bne_iff_ne]
    simp [hne]

/-- WSM20: RX completion consumption rejects sdu_seq = 0 and blocks any replay of a consumed sdu_seq. -/
theorem WSM20_wwan_rx_one_use_blocks_replay (st st1 : WwanState) (sduSeq : Nat)
    (hc : wwanRxConsume st sduSeq = some st1) :
    sduSeq ≥ 1 ∧ wwanRxConsume st 0 = none ∧ wwanRxConsume st1 sduSeq = none := by
  unfold wwanRxConsume at hc
  split at hc
  · cases hc
  · rename_i hnot
    cases hc
    have hnz : (sduSeq == 0) = false := by cases h : (sduSeq == 0) <;> simp [h] at hnot ⊢
    have hge : sduSeq ≥ 1 := by
      have hne : sduSeq ≠ 0 := by intro hz; simp [hz] at hnz
      omega
    refine ⟨hge, by simp [wwanRxConsume], ?_⟩
    unfold wwanRxConsume
    simp

end OsNetWlSmSafety

#print axioms OsNetWlSmSafety.WSM1_gate_no_cut_when_closed_or_dead
#print axioms OsNetWlSmSafety.WSM2_gate_terminal_blocks_all_cuts
#print axioms OsNetWlSmSafety.WSM3_gate_dead_is_sticky
#print axioms OsNetWlSmSafety.WSM4_gate_begin_close_closes_and_monotone
#print axioms OsNetWlSmSafety.WSM5_gate_saturation_forces_terminal
#print axioms OsNetWlSmSafety.WSM6_pub_seq_exhaustion_latches
#print axioms OsNetWlSmSafety.WSM7_gate_enter_exit_balanced
#print axioms OsNetWlSmSafety.WSM8_ble_fence_zeros_sec_gen_preserves_epoch
#print axioms OsNetWlSmSafety.WSM9_ble_rearm_strict_odd_unencrypted
#print axioms OsNetWlSmSafety.WSM10_ble_arm_enc_single_use
#print axioms OsNetWlSmSafety.WSM11_ble_promote_strict_even_and_clears_pending
#print axioms OsNetWlSmSafety.WSM12_ble_tx_gate_exhausted_is_sticky
#print axioms OsNetWlSmSafety.WSM13_ble_tx_gate_saturation_blocks_rearm
#print axioms OsNetWlSmSafety.WSM14_wpan_tx_counter_strictly_increasing
#print axioms OsNetWlSmSafety.WSM15_wpan_tx_halt_at_max_or_non_durable
#print axioms OsNetWlSmSafety.WSM16_wpan_rx_floor_blocks_replay
#print axioms OsNetWlSmSafety.WSM17_wwan_session_reuse_requires_purge_and_drain
#print axioms OsNetWlSmSafety.WSM18_wwan_cut_commit_epoch_and_quota_sound
#print axioms OsNetWlSmSafety.WSM19_wwan_session_open_invalidates_prior_cut
#print axioms OsNetWlSmSafety.WSM20_wwan_rx_one_use_blocks_replay
