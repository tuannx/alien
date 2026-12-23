-- @alien-proof: extracted
-- Mechanically extracted constant and behavioral refinement proofs connecting
-- OsNetWlSmExtracted (from lib/os/net_wl_abi.aln & lib/os/net_wpan.aln)
-- to the protocol model definitions in OsNetWlSmSafety.lean.
import AlienPrelude
import OsNetWlSmExtracted
import OsNetWlSmSafety

namespace OsNetWlSmExtractionProofs

open AlienPrelude
open OsNetWlSmExtracted
open OsNetWlSmSafety

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

private theorem aFxWrap_id {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aFxWrap x = x := by
  simp only [aFxWrap, aFxModVal, aFxHalf]
  by_cases hn : 0 <= x
  · have hm : Int.emod x 2305843009213693952 = x := Int.emod_eq_of_lt hn (by omega)
    rw [hm]; split <;> omega
  · have hm : Int.emod x 2305843009213693952 = x + 2305843009213693952 := by
      have h1 : Int.emod (x + 2305843009213693952) 2305843009213693952 = Int.emod x 2305843009213693952 :=
        Int.add_emod_right x 2305843009213693952
      rw [← h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; split <;> omega

private theorem aIsFix_true {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aIsFix x = true := by
  simp only [aIsFix, aFxHalf, decide_eq_true_eq]
  omega

private theorem aIn61_true {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aIn61 (AVal.int x) = true := by
  simp_all

private theorem aRet61_eq {x : Int} (hlo : -1152921504606846976 <= x)
    (hhi : x <= 1152921504606846975) : aRet61 (AVal.int x) = AVal.int x := by
  simp only [aRet61, aIn61_true hlo hhi, ↓reduceIte]

private theorem aFxAndInt_one_nat (n : Nat) (hhi : n <= 1152921504606846975) :
    aFxAndInt (n : Int) 1 = ((n % 2 : Nat) : Int) := by
  unfold aFxAndInt
  have hmodN : Int.emod (n : Int) aFxModVal = (n : Int) := by
    have h0 : (0 : Int) <= (n : Int) := Int.natCast_nonneg n
    have hlt : (n : Int) < 2305843009213693952 := by omega
    exact Int.emod_eq_of_lt h0 hlt
  have hmod1 : (Int.emod (1 : Int) aFxModVal).toNat = 1 := rfl
  rw [hmodN, Int.toNat_natCast, hmod1, Nat.and_one_is_mod, Int.ofNat_eq_natCast]
  have hmodLt : n % 2 < 2 := Nat.mod_lt n (by omega)
  exact aFxWrap_id (by omega) (by omega)

/-- WSME1: All eight mechanically extracted wireless v3 constants match their exact
    protocol model definitions in `OsNetWlSmSafety`, and all four projected radio-state
    ABI enum codes match `0..3`. -/
theorem WSME1_extracted_constants_match_model :
    wl_gate_epoch_max_int = Int.ofNat GATE_EPOCH_MAX ∧
    wl_pending_closes_max_int = Int.ofNat PENDING_CLOSES_MAX ∧
    wl_pub_seq_max_int = Int.ofNat PUB_SEQ_MAX ∧
    wl_handle_epoch_max_int = Int.ofNat BLE_HANDLE_EPOCH_MAX ∧
    wl_tx_gate_epoch_max_int = Int.ofNat BLE_TX_GATE_EPOCH_MAX ∧
    wpan_tx_fc_max_int = Int.ofNat WPAN_TX_FC_MAX ∧
    wpan_rx_fc_max_int = Int.ofNat WPAN_RX_FC_MAX ∧
    wpan_tx_block_stride_int = Int.ofNat WPAN_TX_BLOCK ∧
    wl_radio_active_int = 0 ∧
    wl_radio_rfkill_reserved_int = 1 ∧
    wl_radio_requalifying_int = 2 ∧
    wl_radio_dead_int = 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- WSME2: Extracted `wl_ble_handle_encrypted_p_typed` from `lib/os/net_wl_abi.aln`
    returns `true` iff the non-negative epoch is strictly positive and even. -/
theorem WSME2_extracted_ble_handle_encrypted_exact (ep : Nat)
    (hhi : ep <= 1152921504606846975) :
    wl_ble_handle_encrypted_p_typed (ep : Int) = decide (ep > 0 ∧ ep % 2 = 0) := by
  unfold wl_ble_handle_encrypted_p_typed
  rw [aFxWrap_id (by omega : (-1152921504606846976 : Int) <= (ep : Int)) (by omega)]
  rw [aFxAndInt_one_nat ep hhi]
  rw [aFxWrap_id (by omega : (-1152921504606846976 : Int) <= ((ep % 2 : Nat) : Int)) (by omega)]
  have hz : aFxWrap 0 = 0 := rfl
  rw [hz]
  by_cases hpos : ep > 0
  · by_cases hev : ep % 2 = 0
    · simp [hpos, hev]
    · have h2 : ¬ ((ep : Int) % 2 = 0) := by omega
      simp [hpos, hev, h2]
  · simp [hpos]

/-- WSME3: Extracted `wl_ble_live_sec_gen_typed` from `lib/os/net_wl_abi.aln` universally
    refines `OsNetWlSmSafety.bleLiveSecGen` for every `BleHandle` within 61-bit range. -/
theorem WSME3_extracted_ble_live_sec_gen_refines_model
    (h : BleHandle) (hhi : h.handleEpoch <= 1152921504606846975) :
    wl_ble_live_sec_gen_typed
      { fencing := h.fencing
        seq_exhausted := h.seqExhausted
        handle_epoch := (h.handleEpoch : Int)
        att_pub_seq := (h.attPubSeq : Int) } =
      (bleLiveSecGen h : Int) := by
  unfold wl_ble_live_sec_gen_typed bleLiveSecGen
  dsimp only
  rw [WSME2_extracted_ble_handle_encrypted_exact h.handleEpoch hhi]
  cases hf : h.fencing <;> cases hs : h.seqExhausted <;> simp
  · by_cases hpos : h.handleEpoch > 0
    · by_cases hev : h.handleEpoch % 2 = 0
      · simp [hpos, hev]
      · simp [hpos, hev]
    · simp [hpos]

/-- WSME4: Extracted `wl_radio_state_project` from `lib/os/net_wl_abi.aln` partitions all
    well-formed `(Scanpubcommit, Radiogateword)` inputs into `DEAD (3)`, `REQUALIFYING (2)`,
    and `ACTIVE (0)` with sticky terminal/exhaustion dominance over requalification and active. -/
theorem WSME4_extracted_radio_state_project_partition [AValModel]
    (quar term rfkill permInv seqEx gateClosed gateDead : Bool)
    (pubSeq pend gateEp actCuts : Int)
    (hpLo : -1152921504606846976 <= pubSeq) (hpHi : pubSeq <= 1152921504606846975)
    (hcLo : -1152921504606846976 <= pend) (hcHi : pend <= 1152921504606846975)
    (hgLo : -1152921504606846976 <= gateEp) (hgHi : gateEp <= 1152921504606846975)
    (haLo : -1152921504606846976 <= actCuts) (haHi : actCuts <= 1152921504606846975) :
    let bval (b : Bool) : AVal := if b then aTrue else AVal.nil
    let c := make_scanpubcommit (bval quar) (bval term) (bval rfkill) (bval permInv) (bval seqEx) (AVal.int pubSeq)
    let g := make_radiogateword (bval gateClosed) (AVal.int pend) (bval gateDead) (AVal.int gateEp) (AVal.int actCuts)
    ((term = true ∨ seqEx = true ∨ pubSeq >= (PUB_SEQ_MAX : Int) ∨ gateDead = true) ->
      wl_radio_state_project c g = AVal.int 3) ∧
    ((term = false ∧ seqEx = false ∧ pubSeq < (PUB_SEQ_MAX : Int) ∧ gateDead = false ∧
      (rfkill = true ∨ gateClosed = true)) ->
      wl_radio_state_project c g = AVal.int 2) ∧
    ((term = false ∧ seqEx = false ∧ pubSeq < (PUB_SEQ_MAX : Int) ∧ gateDead = false ∧
      rfkill = false ∧ gateClosed = false) ->
      wl_radio_state_project c g = AVal.int 0) := by
  dsimp only
  have hmaxRet : wl_pub_seq_max = AVal.int 576460752303423487 := rfl
  have hdeadRet : wl_radio_dead = AVal.int 3 := rfl
  have hreqRet : wl_radio_requalifying = AVal.int 2 := rfl
  have hactRet : wl_radio_active = AVal.int 0 := rfl
  have hpLt : pubSeq < 1152921504606846976 := by omega
  have hstep :
      wl_radio_state_project
        (make_scanpubcommit (if quar then aTrue else AVal.nil)
          (if term then aTrue else AVal.nil)
          (if rfkill then aTrue else AVal.nil)
          (if permInv then aTrue else AVal.nil)
          (if seqEx then aTrue else AVal.nil) (AVal.int pubSeq))
        (make_radiogateword (if gateClosed then aTrue else AVal.nil)
          (AVal.int pend)
          (if gateDead then aTrue else AVal.nil)
          (AVal.int gateEp) (AVal.int actCuts)) =
      if (term || seqEx || decide (pubSeq >= 576460752303423487) || gateDead) then AVal.int 3
      else if (rfkill || gateClosed) then AVal.int 2
      else AVal.int 0 := by
    unfold wl_radio_state_project wl_pub_word_exhausted_p
    rw [hmaxRet, hdeadRet, hreqRet, hactRet]
    simp only [make_scanpubcommit, make_radiogateword,
      aGuard, aIn61_true hpLo hpHi, aIn61_true hcLo hcHi,
      aIn61_true hgLo hgHi, aIn61_true haLo haHi, ↓reduceIte,
      aGuardTy, aIsBoxedStruct, scanpubcommit_term_latch, scanpubcommit_seq_exhausted,
      scanpubcommit_pub_seq, scanpubcommit_rfkill_or_requal,
      radiogateword_gate_dead, radiogateword_gate_closed,
      aVecRef]
    cases term <;> cases seqEx <;> cases gateDead <;> cases rfkill <;> cases gateClosed <;>
      by_cases h : pubSeq >= 576460752303423487 <;>
      simp [h, aFxGe, aIsFix, aFxHalf, aTruth, aBool, aRet61, aIn61, hpLo, hpHi, hpLt]
  rw [hstep]
  have hpubConst : (PUB_SEQ_MAX : Int) = 576460752303423487 := rfl
  rw [hpubConst]
  refine ⟨?_, ?_, ?_⟩
  · intro hdead
    rcases hdead with rfl | rfl | hge' | rfl
    · simp
    · simp
    · simp [hge']
    · simp
  · rintro ⟨rfl, rfl, hlt, rfl, hreq⟩
    have hnge : ¬ (pubSeq >= 576460752303423487) := by omega
    rcases hreq with rfl | rfl <;> simp [hnge]
  · rintro ⟨rfl, rfl, hlt, rfl, rfl, rfl⟩
    have hnge : ¬ (pubSeq >= 576460752303423487) := by omega
    simp [hnge]

end OsNetWlSmExtractionProofs

#print axioms OsNetWlSmExtractionProofs.WSME1_extracted_constants_match_model
#print axioms OsNetWlSmExtractionProofs.WSME2_extracted_ble_handle_encrypted_exact
#print axioms OsNetWlSmExtractionProofs.WSME3_extracted_ble_live_sec_gen_refines_model
#print axioms OsNetWlSmExtractionProofs.WSME4_extracted_radio_state_project_partition
