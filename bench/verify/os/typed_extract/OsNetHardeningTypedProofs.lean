-- @alien-proof: extracted
-- Lean 4.36.0 (Init-only, kernel-verified) proofs bridging live typed-extracted
-- AlienOS networking & wireless hardening sources (`OsNetHardeningTypedExtracted`:
-- `lib/os/net_quic_reasm.aln`, `lib/os/net_h2.aln`, `lib/os/net_wl_abi.aln`,
-- `lib/os/net_wpan.aln`, `lib/os/net_wl_failover.aln`) to `OsNetHardeningSafety`,
-- `OsNetWlSmSafety`, and `OsNetWlV4SmSafety`.
import Init
import AlienPrelude
import AlienTypedPrelude
import AlienSimp
import OsNetHardeningSafety
import OsNetWlSmSafety
import OsNetWlV4SmSafety
import OsNetHardeningTypedExtracted

namespace OsNetHardeningTypedProofs

open AlienPrelude AlienTypedPrelude AlienSimp OsNetHardeningTypedExtracted

/-! ## Section 1: Private Fixnum, Bitwise & List Helpers -/

private theorem nh_i64_toInt {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    (Int64.ofInt n).toInt = n :=
  alien_i64_ofInt_toInt (by alien_bounds) (by alien_bounds)

private theorem nh_inFix61I64 {n : Int} (hlo : -aFxHalf <= n) (hhi : n < aFxHalf) :
    alienInFix61I64 (Int64.ofInt n) :=
  alien_inFix61I64_ofInt n hlo hhi

private theorem nh_inFix61_ofNat {n : Nat} (h : n < 1152921504606846976) :
    alienInFix61 (Int.ofNat n) := by
  unfold alienInFix61 aFxHalf; rw [Int.ofNat_eq_natCast]; omega

private theorem nh_aRevAcc_aList (xs acc : List AVal) :
    aRevAcc (aList xs) (aList acc) = aList (xs.reverseAux acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

private theorem nh_aIsList_aOfList {a : Type} (f : a -> AVal) (xs : List a) :
    aIsList (aOfList f xs) = true := by cases xs <;> rfl

private theorem nh_aOfList_reverse {a : Type} (f : a -> AVal) (xs : List a) :
    aReverse (aOfList f xs) = aOfList f xs.reverse := by
  unfold aOfList aReverse
  rw [List.map_reverse, show AVal.nil = aList [] from rfl, nh_aRevAcc_aList, List.reverse]

private theorem nh_emod_eq (a b : Int) : Int.emod a b = a % b := rfl

private theorem nh_fxWrap_mod2 (z : Int) : aFxWrap z % 2 = z % 2 := by
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  rw [nh_emod_eq]
  split <;> omega

private theorem nh_aFxAnd_u32_odd (x : Int) : aFxAndInt (aFxOrInt x 1) 4294967295 % 2 = 1 := by
  have hm1 : (Int.emod 1 aFxModVal).toNat = 1 := by decide
  have hm4 : (Int.emod 4294967295 aFxModVal).toNat = 4294967295 := by decide
  have hor : aFxOrInt x 1 % 2 = 1 := by
    unfold aFxOrInt
    rw [hm1, nh_fxWrap_mod2]
    have hbit : (((Int.emod x aFxModVal).toNat ||| 1) : Nat) % 2 = 1 := by
      rw [Nat.or_mod_two_eq_one]; exact Or.inr rfl
    rw [Int.ofNat_eq_natCast]; omega
  have hor_m : (Int.emod (aFxOrInt x 1) aFxModVal).toNat % 2 = 1 := by
    rw [nh_emod_eq]; unfold aFxModVal; omega
  unfold aFxAndInt
  rw [hm4, nh_fxWrap_mod2]
  have hand : ((Int.emod (aFxOrInt x 1) aFxModVal).toNat &&& 4294967295) % 2 = 1 := by
    rw [Nat.and_mod_two_eq_one]; exact ⟨hor_m, by decide⟩
  rw [Int.ofNat_eq_natCast]; omega

private theorem nh_fxXor_u8 (a b : UInt8) :
    aFxXorInt (Int.ofNat a.toNat) (Int.ofNat b.toNat) = Int.ofNat (a.toNat ^^^ b.toNat) := by
  have ha := alien_u8_toNat_lt a; have hb := alien_u8_toNat_lt b
  have hx : (a.toNat ^^^ b.toNat) < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
  simp only [aFxXorInt, alien_emod_aFxModVal_ofNat (by omega : a.toNat < 1152921504606846976),
    alien_emod_aFxModVal_ofNat (by omega : b.toNat < 1152921504606846976),
    alien_fxWrap_ofNat (by omega : (a.toNat ^^^ b.toNat) < 1152921504606846976)]

private theorem nh_fxOr_u8 {d x : Nat} (hd : d < 256) (hx : x < 256) :
    aFxOrInt (Int.ofNat d) (Int.ofNat x) = Int.ofNat (d ||| x) := by
  have ho : (d ||| x) < 256 := Nat.or_lt_two_pow (n := 8) hd hx
  simp only [aFxOrInt, alien_emod_aFxModVal_ofNat (by omega : d < 1152921504606846976),
    alien_emod_aFxModVal_ofNat (by omega : x < 1152921504606846976),
    alien_fxWrap_ofNat (by omega : (d ||| x) < 1152921504606846976)]

private theorem nh_fxAnd_1_even (n : Int) : aFxAndInt n 1 = 0 <-> n % 2 = 0 := by
  have hm1 : (Int.emod 1 aFxModVal).toNat = 1 := by decide
  have hle : ((Int.emod n aFxModVal).toNat &&& 1) <= 1 := Nat.and_le_right
  unfold aFxAndInt
  rw [hm1, alien_fxWrap_ofNat (by omega : ((Int.emod n aFxModVal).toNat &&& 1) < 1152921504606846976),
      Nat.and_one_is_mod, Int.ofNat_eq_natCast, nh_emod_eq]
  unfold aFxModVal; omega

private theorem nh_ite_aTrue (t e : AVal) : (if aTruth aTrue = true then t else e) = t := rfl
private theorem nh_ite_aNil (t e : AVal) : (if aTruth AVal.nil = true then t else e) = e := rfl

private theorem nh_inFix_sub (a b : Int) : alienInFix61 (aFxSubInt a b) := alien_fxWrap_bounds _
private theorem nh_inFix_shl (a b : Int) : alienInFix61 (aFxShlInt a b) := alien_fxWrap_bounds _
private theorem nh_inFix_shr (a b : Int) : alienInFix61 (aFxShrInt a b) := alien_fxWrap_bounds _
private theorem nh_inFix_or (a b : Int) : alienInFix61 (aFxOrInt a b) := alien_fxWrap_bounds _

private theorem nh_nat_xor_eq_zero (a b : Nat) : (a ^^^ b) = 0 <-> a = b := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · intro h; subst h; exact Nat.xor_self a

private theorem nh_pto_shr_eq [AValModel] {maxPto sh : Int}
    (hm1 : 1 <= maxPto) (hm2 : maxPto < aFxHalf) (hs0 : 0 <= sh) (hs6 : sh <= 6) :
    aFxShrInt maxPto sh = maxPto / (2 : Int) ^ sh.toNat := by
  have hsh_mod : (Int.emod (aFxWrap sh) 64).toNat = sh.toNat := by
    rw [aFxWrap_of_bounds (by unfold aFxHalf; omega) (by unfold aFxHalf; omega), nh_emod_eq]; omega
  have hpow_pos : (0 : Int) < (2 : Int) ^ sh.toNat := Int.pow_pos (by omega)
  rcases alien_fdiv_nonneg (a := maxPto) (b := (2 : Int) ^ sh.toNat) (by omega) hpow_pos with ⟨hfd1, hfd2, hfd3⟩
  unfold aFxShrInt; dsimp only
  rw [hsh_mod, aFxWrap_of_bounds (by unfold aFxHalf; omega) hm2, hfd1]
  exact aFxWrap_of_bounds (by unfold aFxHalf; omega) (by unfold aFxHalf at *; omega)

private theorem nh_pto_shl_eq [AValModel] {base maxPto sh : Int}
    (hb0 : 0 <= base) (hm1 : 1 <= maxPto) (hm2 : maxPto < aFxHalf)
    (hs0 : 0 <= sh) (hs6 : sh <= 6) (hle : base <= aFxShrInt maxPto sh) :
    aFxShlInt base sh = base * (2 : Int) ^ sh.toNat /\ base * (2 : Int) ^ sh.toNat <= maxPto := by
  have hsh_mod : (Int.emod (aFxWrap sh) 64).toNat = sh.toNat := by
    rw [aFxWrap_of_bounds (by unfold aFxHalf; omega) (by unfold aFxHalf; omega), nh_emod_eq]; omega
  have hpow_pos : (0 : Int) < (2 : Int) ^ sh.toNat := Int.pow_pos (by omega)
  rw [nh_pto_shr_eq hm1 hm2 hs0 hs6] at hle
  have hmul : base * (2 : Int) ^ sh.toNat <= maxPto :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hle (by omega)) (Int.ediv_mul_le maxPto (by omega))
  have hbase_lt : base < 1152921504606846976 := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) <= (2 : Int) ^ sh.toNat) hb0
    unfold aFxHalf at hm2; omega
  have hbase_eq : base = Int.ofNat base.toNat := by rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hb0]
  have hmod_b : (Int.emod base aFxModVal).toNat = base.toNat := by
    rw [hbase_eq]; exact alien_emod_aFxModVal_ofNat (by omega)
  unfold aFxShlInt; dsimp only
  rw [hsh_mod, hmod_b, Nat.shiftLeft_eq]
  have heq : Int.ofNat (base.toNat * 2 ^ sh.toNat) = base * (2 : Int) ^ sh.toNat := by
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow, Int.toNat_of_nonneg hb0]; rfl
  rw [heq, aFxWrap_of_bounds (by have := Int.mul_nonneg hb0 (by omega : (0 : Int) <= (2 : Int) ^ sh.toNat); unfold aFxHalf; omega) (by omega)]
  exact ⟨rfl, hmul⟩

/-! ## Section 2: Constant Correspondence Across All 5 Subsystems (NHT1-NHT2) -/

/-- NHT1: All extracted QUIC and HTTP/2 HPACK constants (both `AlienNative` `Int64.toInt`
    and `AVal` via auto-generated `*_aval_bridge`) match `OsNetHardeningSafety`. -/
theorem NHT1_extracted_quic_h2_constants_match_model [AValModel] :
    (AlienNative.quic_reasm_max_segs.toInt = Int.ofNat OsNetHardeningSafety.QUIC_REASM_MAX_SEGS /\
     AlienNative.quic_max_alloc_bytes.toInt = 16777216 /\
     AlienNative.h2_max_header_table_size.toInt = Int.ofNat OsNetHardeningSafety.H2_MAX_HEADER_TABLE_SIZE /\
     AlienNative.h2_max_header_list_size.toInt = Int.ofNat OsNetHardeningSafety.H2_MAX_HEADER_LIST_SIZE /\
     AlienNative.h2_max_headers.toInt = Int.ofNat OsNetHardeningSafety.H2_MAX_HEADERS /\
     AlienNative.h2_err_compression_error.toInt = 9) /\
    (quic_reasm_max_segs = AVal.int 64 /\ quic_max_alloc_bytes = AVal.int 16777216 /\
     h2_max_header_table_size = AVal.int 4096 /\ h2_max_header_list_size = AVal.int 16384 /\
     h2_max_headers = AVal.int 128 /\ h2_err_compression_error = AVal.int 9) := by
  refine ⟨by decide, ?_⟩
  rw [AlienNative.quic_reasm_max_segs_aval_bridge, AlienNative.quic_max_alloc_bytes_aval_bridge,
      AlienNative.h2_max_header_table_size_aval_bridge, AlienNative.h2_max_header_list_size_aval_bridge,
      AlienNative.h2_max_headers_aval_bridge, AlienNative.h2_err_compression_error_aval_bridge]
  decide

/-- NHT2: All extracted Wireless v3, WPAN, and v4 Failover constants (both `AlienNative`
    and `AVal` via auto-generated `*_aval_bridge`) match `OsNetWlSmSafety` and `lib/os/`. -/
theorem NHT2_extracted_wl_wpan_failover_constants_match_model [AValModel] :
    (AlienNative.wl_radio_active.toInt = 0 /\ AlienNative.wl_radio_rfkill_reserved.toInt = 1 /\
     AlienNative.wl_radio_requalifying.toInt = 2 /\ AlienNative.wl_radio_dead.toInt = 3 /\
     AlienNative.wl_pub_seq_max.toInt = Int.ofNat OsNetWlSmSafety.PUB_SEQ_MAX /\
     AlienNative.wl_gate_epoch_max.toInt = Int.ofNat OsNetWlSmSafety.GATE_EPOCH_MAX /\
     AlienNative.wl_pending_closes_max.toInt = Int.ofNat OsNetWlSmSafety.PENDING_CLOSES_MAX /\
     AlienNative.wl_handle_epoch_max.toInt = Int.ofNat OsNetWlSmSafety.BLE_HANDLE_EPOCH_MAX /\
     AlienNative.wl_att_seq_max.toInt = 4294967295 /\
     AlienNative.wl_tx_gate_epoch_max.toInt = Int.ofNat OsNetWlSmSafety.BLE_TX_GATE_EPOCH_MAX /\
     AlienNative.wpan_tx_fc_max.toInt = Int.ofNat OsNetWlSmSafety.WPAN_TX_FC_MAX /\
     AlienNative.wpan_rx_fc_max.toInt = Int.ofNat OsNetWlSmSafety.WPAN_RX_FC_MAX /\
     AlienNative.wpan_tx_block_stride.toInt = Int.ofNat OsNetWlSmSafety.WPAN_TX_BLOCK /\
     AlienNative.wpan_op_trx_off_set.toInt = 1 /\ AlienNative.wpan_op_phy_config_read.toInt = 2 /\
     AlienNative.wpan_op_rx_fifo_flush.toInt = 3 /\ AlienNative.wpan_op_key_ram_init.toInt = 4 /\
     AlienNative.wpan_op_tx_enable.toInt = 10 /\ AlienNative.wpan_op_rx_enable.toInt = 11 /\
     AlienNative.fo_ifc_up.toInt = 0 /\ AlienNative.fo_ifc_fencing.toInt = 1 /\
     AlienNative.fo_ifc_down.toInt = 2 /\ AlienNative.fo_ifc_starting.toInt = 3 /\
     AlienNative.fo_ifc_dead.toInt = 4) /\
    (wl_radio_active = AVal.int 0 /\ wl_radio_rfkill_reserved = AVal.int 1 /\
     wl_radio_requalifying = AVal.int 2 /\ wl_radio_dead = AVal.int 3 /\
     wl_pub_seq_max = AVal.int 576460752303423487 /\ wl_gate_epoch_max = AVal.int 8388607 /\
     wl_pending_closes_max = AVal.int 127 /\ wl_handle_epoch_max = AVal.int 1073741822 /\
     wl_att_seq_max = AVal.int 4294967295 /\ wl_tx_gate_epoch_max = AVal.int 1073741823 /\
     wpan_tx_fc_max = AVal.int 4294967294 /\ wpan_rx_fc_max = AVal.int 4294967295 /\
     wpan_tx_block_stride = AVal.int 256 /\
     wpan_op_trx_off_set = AVal.int 1 /\ wpan_op_phy_config_read = AVal.int 2 /\
     wpan_op_rx_fifo_flush = AVal.int 3 /\ wpan_op_key_ram_init = AVal.int 4 /\
     wpan_op_tx_enable = AVal.int 10 /\ wpan_op_rx_enable = AVal.int 11 /\
     fo_ifc_up = AVal.int 0 /\ fo_ifc_fencing = AVal.int 1 /\ fo_ifc_down = AVal.int 2 /\
     fo_ifc_starting = AVal.int 3 /\ fo_ifc_dead = AVal.int 4) := by
  refine ⟨by decide, ?_⟩
  rw [AlienNative.wl_radio_active_aval_bridge, AlienNative.wl_radio_rfkill_reserved_aval_bridge,
      AlienNative.wl_radio_requalifying_aval_bridge, AlienNative.wl_radio_dead_aval_bridge,
      AlienNative.wl_pub_seq_max_aval_bridge, AlienNative.wl_gate_epoch_max_aval_bridge,
      AlienNative.wl_pending_closes_max_aval_bridge, AlienNative.wl_handle_epoch_max_aval_bridge,
      AlienNative.wl_att_seq_max_aval_bridge, AlienNative.wl_tx_gate_epoch_max_aval_bridge,
      AlienNative.wpan_tx_fc_max_aval_bridge, AlienNative.wpan_rx_fc_max_aval_bridge,
      AlienNative.wpan_tx_block_stride_aval_bridge, AlienNative.wpan_op_trx_off_set_aval_bridge,
      AlienNative.wpan_op_phy_config_read_aval_bridge, AlienNative.wpan_op_rx_fifo_flush_aval_bridge,
      AlienNative.wpan_op_key_ram_init_aval_bridge, AlienNative.wpan_op_tx_enable_aval_bridge,
      AlienNative.wpan_op_rx_enable_aval_bridge, AlienNative.fo_ifc_up_aval_bridge,
      AlienNative.fo_ifc_fencing_aval_bridge, AlienNative.fo_ifc_down_aval_bridge,
      AlienNative.fo_ifc_starting_aval_bridge, AlienNative.fo_ifc_dead_aval_bridge]
  decide

/-! ## Section 3: QUIC PTO Clamping, CT-Eq, ACK Conservation & Replay Window (NHT3-NHT6) -/

/-- NHT3: Extracted `os_net_quic_compute_pto_from_rtt` agrees between `AlienNative` and `AVal`,
    equals `OsNetHardeningSafety.computePtoFromRtt` exactly on every `fix61` input, and clamps
    universally to `[1, max 1 maxPtoMs]` (returning `1` when `maxPtoMs < 1`) via `NH6_pto_clamped_positive`. -/
theorem NHT3_extracted_quic_compute_pto_clamped_and_nh6_bridge [AValModel]
    (srtt rvar probes maxPto : Int64)
    (hs : alienInFix61I64 srtt) (hr : alienInFix61I64 rvar)
    (hp : alienInFix61I64 probes) (hm : alienInFix61I64 maxPto) :
    os_net_quic_compute_pto_from_rtt (aOfI64 srtt) (aOfI64 rvar) (aOfI64 probes) (aOfI64 maxPto) =
      aOfI64 (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto) /\
    (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto).toInt =
      OsNetHardeningSafety.computePtoFromRtt srtt.toInt rvar.toInt probes.toInt maxPto.toInt /\
    1 <= (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto).toInt /\
    (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto).toInt <=
      (if maxPto.toInt < 1 then 1 else maxPto.toInt) /\
    (maxPto.toInt < 1 -> (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto).toInt = 1) := by
  have hnh6 := OsNetHardeningSafety.NH6_pto_clamped_positive srtt.toInt rvar.toInt probes.toInt maxPto.toInt
  have h0b : alienInFix61I64 (Int64.ofInt 0) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h1b : alienInFix61I64 (Int64.ofInt 1) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h4b : alienInFix61I64 (Int64.ofInt 4) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h6b : alienInFix61I64 (Int64.ofInt 6) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h25b : alienInFix61I64 (Int64.ofInt 25) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h0e : (Int64.ofInt 0).toInt = 0 := by decide
  have h1e : (Int64.ofInt 1).toInt = 1 := by decide
  have h6e : (Int64.ofInt 6).toInt = 6 := by decide
  have h25e : (Int64.ofInt 25).toInt = 25 := by decide
  have h0l : AVal.int 0 = aOfI64 (Int64.ofInt 0) := rfl
  have h1l : AVal.int 1 = aOfI64 (Int64.ofInt 1) := rfl
  have h4l : AVal.int 4 = aOfI64 (Int64.ofInt 4) := rfl
  have h6l : AVal.int 6 = aOfI64 (Int64.ofInt 6) := rfl
  have h25l : AVal.int 25 = aOfI64 (Int64.ofInt 25) := rfl
  have hbridge : os_net_quic_compute_pto_from_rtt (aOfI64 srtt) (aOfI64 rvar) (aOfI64 probes) (aOfI64 maxPto) =
      aOfI64 (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto) := by
    unfold os_net_quic_compute_pto_from_rtt AlienNative.os_net_quic_compute_pto_from_rtt
    simp only [aIn61_aOfI64 hs, aIn61_aOfI64 hr, aIn61_aOfI64 hp, aIn61_aOfI64 hm, aGuard, ite_true,
      h0l, h1l, h4l, h6l, h25l, aFxLt_aOfI64 _ _ hm h1b, aFxLt_aOfI64 _ _ hs h0b, aFxGt_aOfI64 _ _ hs hm,
      aFxLt_aOfI64 _ _ hr h0b, aFxGt_aOfI64 _ _ hr hm, aFxLt_aOfI64 _ _ hp h0b, aFxGt_aOfI64 _ _ hp h6b,
      aFxDiv_aOfI64 _ _ hm h4b (by decide), aTruth_aOfBool]
    by_cases hlt1 : aFx61Lt maxPto (Int64.ofInt 1) = true
    · simp only [hlt1, ite_true, aRet61_aOfI64 h1b]
    · simp only [hlt1, Bool.false_eq_true, ite_false]
      let sv := if aFx61Lt srtt (Int64.ofInt 0) = true then (0 : Int) else if aFx61Gt srtt maxPto = true then maxPto.toInt else srtt.toInt
      let rvv := if aFx61Lt rvar (Int64.ofInt 0) = true then (0 : Int) else if aFx61Gt rvar maxPto = true then maxPto.toInt else rvar.toInt
      let shv := if aFx61Lt probes (Int64.ofInt 0) = true then (0 : Int) else if aFx61Gt probes (Int64.ofInt 6) = true then (6 : Int) else probes.toInt
      have hsi : alienInFix61I64 (Int64.ofInt sv) := by
        dsimp only [sv]; split
        · exact h0b
        · split
          · rw [Int64.ofInt_toInt]; exact hm
          · rw [Int64.ofInt_toInt]; exact hs
      have hrvi : alienInFix61I64 (Int64.ofInt rvv) := by
        dsimp only [rvv]; split
        · exact h0b
        · split
          · rw [Int64.ofInt_toInt]; exact hm
          · rw [Int64.ofInt_toInt]; exact hr
      have hshi : alienInFix61I64 (Int64.ofInt shv) := by
        dsimp only [shv]; split
        · exact h0b
        · split
          · exact h6b
          · rw [Int64.ofInt_toInt]; exact hp
      have hse : (if aFx61Lt srtt (Int64.ofInt 0) = true then aOfI64 (Int64.ofInt 0) else if aFx61Gt srtt maxPto = true then aOfI64 maxPto else aOfI64 srtt) = aOfI64 (Int64.ofInt sv) := by
        dsimp only [sv]; split
        · rfl
        · split <;> simp only [aOfI64, Int64.ofInt_toInt]
      have hrve : (if aFx61Lt rvar (Int64.ofInt 0) = true then aOfI64 (Int64.ofInt 0) else if aFx61Gt rvar maxPto = true then aOfI64 maxPto else aOfI64 rvar) = aOfI64 (Int64.ofInt rvv) := by
        dsimp only [rvv]; split
        · rfl
        · split <;> simp only [aOfI64, Int64.ofInt_toInt]
      have hshe : (if aFx61Lt probes (Int64.ofInt 0) = true then aOfI64 (Int64.ofInt 0) else if aFx61Gt probes (Int64.ofInt 6) = true then aOfI64 (Int64.ofInt 6) else aOfI64 probes) = aOfI64 (Int64.ofInt shv) := by
        dsimp only [shv]; split
        · rfl
        · split <;> simp only [aOfI64, Int64.ofInt_toInt]
      have hstep : ∀ (x y : AVal), x = aOfI64 (Int64.ofInt sv) -> y = aOfI64 (Int64.ofInt rvv) ->
          aRet61 (let var4 := if aTruth (aFxGt y (aOfI64 (aFx61Div maxPto (Int64.ofInt 4)))) then aOfI64 maxPto else aFxMul (aOfI64 (Int64.ofInt 4)) y
            let v1 := if aTruth (aFxGt var4 (aOfI64 (Int64.ofInt 1))) then var4 else aOfI64 (Int64.ofInt 1)
            let base := if aTruth (let o := aFxGt v1 (aFxSub (aOfI64 maxPto) x); if aTruth o then o else aFxGt (aOfI64 (Int64.ofInt 25)) (aFxSub (aOfI64 maxPto) (aFxAdd x v1)))
              then aOfI64 maxPto else aFxAdd x (aFxAdd v1 (aOfI64 (Int64.ofInt 25)))
            let sh := if aFx61Lt probes (Int64.ofInt 0) = true then aOfI64 (Int64.ofInt 0) else if aFx61Gt probes (Int64.ofInt 6) = true then aOfI64 (Int64.ofInt 6) else aOfI64 probes
            if aTruth (aFxGt base (aFxShr (aOfI64 maxPto) sh)) then aOfI64 maxPto
            else let raw := aFxShl base sh; if aTruth (aFxLt raw (aOfI64 (Int64.ofInt 1))) then aOfI64 (Int64.ofInt 1) else raw) =
          aOfI64 (Int64.ofInt (
            let var4 := if aFx61Gt (Int64.ofInt rvv) (aFx61Div maxPto (Int64.ofInt 4)) = true then maxPto else aFx61Mul (Int64.ofInt 4) (Int64.ofInt rvv)
            let v1 := if aFx61Gt var4 (Int64.ofInt 1) = true then var4.toInt else (1 : Int)
            let base := if (aFx61Gt (Int64.ofInt v1) (aFx61Sub maxPto (Int64.ofInt sv)) || aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1)))) = true
              then maxPto else aFx61Add (Int64.ofInt sv) (aFx61Add (Int64.ofInt v1) (Int64.ofInt 25))
            if aFx61Gt base (aFx61Shr maxPto (Int64.ofInt shv)) = true then maxPto.toInt
            else let raw := aFx61Shl base (Int64.ofInt shv); if aFx61Lt raw (Int64.ofInt 1) = true then (1 : Int) else raw.toInt)) := by
        intro x y hx hy
        rw [hx, hy]
        dsimp only
        rw [aFxGt_aOfI64 _ _ hrvi (aFx61Div_inFix61 _ _), aTruth_aOfBool, aFxMul_aOfI64 _ _ h4b hrvi]
        let var4i := if aFx61Gt (Int64.ofInt rvv) (aFx61Div maxPto (Int64.ofInt 4)) = true then maxPto else aFx61Mul (Int64.ofInt 4) (Int64.ofInt rvv)
        have hv4e : (if aFx61Gt (Int64.ofInt rvv) (aFx61Div maxPto (Int64.ofInt 4)) = true then aOfI64 maxPto else aOfI64 (aFx61Mul (Int64.ofInt 4) (Int64.ofInt rvv))) = aOfI64 var4i := by dsimp only [var4i]; split <;> rfl
        have hv4i : alienInFix61I64 var4i := by
          dsimp only [var4i]; split
          · exact hm
          · exact aFx61Mul_inFix61 _ _
        rw [hv4e, aFxGt_aOfI64 _ _ hv4i h1b, aTruth_aOfBool]
        let v1v := if aFx61Gt var4i (Int64.ofInt 1) = true then var4i.toInt else (1 : Int)
        have hv1e : (if aFx61Gt var4i (Int64.ofInt 1) = true then aOfI64 var4i else aOfI64 (Int64.ofInt 1)) = aOfI64 (Int64.ofInt v1v) := by dsimp only [v1v]; split <;> simp only [aOfI64, Int64.ofInt_toInt]
        have hv1i : alienInFix61I64 (Int64.ofInt v1v) := by
          dsimp only [v1v]; split
          · rw [Int64.ofInt_toInt]; exact hv4i
          · exact h1b
        rw [hv1e, aFxSub_aOfI64 _ _ hm hsi, aFxGt_aOfI64 _ _ hv1i (aFx61Sub_inFix61 _ _),
            aFxAdd_aOfI64 _ _ hsi hv1i, aFxSub_aOfI64 _ _ hm (aFx61Add_inFix61 _ _),
            aFxGt_aOfI64 _ _ h25b (aFx61Sub_inFix61 _ _), aOfBool_or_let, aTruth_aOfBool,
            aFxAdd_aOfI64 _ _ hv1i h25b, aFxAdd_aOfI64 _ _ hsi (aFx61Add_inFix61 _ _)]
        let basei := if (aFx61Gt (Int64.ofInt v1v) (aFx61Sub maxPto (Int64.ofInt sv)) || aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v)))) = true then maxPto else aFx61Add (Int64.ofInt sv) (aFx61Add (Int64.ofInt v1v) (Int64.ofInt 25))
        have hbe : (if (aFx61Gt (Int64.ofInt v1v) (aFx61Sub maxPto (Int64.ofInt sv)) || aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v)))) = true then aOfI64 maxPto else aOfI64 (aFx61Add (Int64.ofInt sv) (aFx61Add (Int64.ofInt v1v) (Int64.ofInt 25)))) = aOfI64 basei := by dsimp only [basei]; split <;> rfl
        have hbi : alienInFix61I64 basei := by
          dsimp only [basei]; split
          · exact hm
          · exact aFx61Add_inFix61 _ _
        rw [hbe, hshe, aFxShr_aOfI64 _ _ hm hshi, aFxGt_aOfI64 _ _ hbi (aFx61Shr_inFix61 _ _), aTruth_aOfBool,
            aFxShl_aOfI64 _ _ hbi hshi, aFxLt_aOfI64 _ _ (aFx61Shl_inFix61 _ _) h1b, aTruth_aOfBool]
        change aRet61 (if aFx61Gt basei (aFx61Shr maxPto (Int64.ofInt shv)) = true then aOfI64 maxPto
          else if aFx61Lt (aFx61Shl basei (Int64.ofInt shv)) (Int64.ofInt 1) = true then aOfI64 (Int64.ofInt 1)
          else aOfI64 (aFx61Shl basei (Int64.ofInt shv))) =
          aOfI64 (Int64.ofInt (if aFx61Gt basei (aFx61Shr maxPto (Int64.ofInt shv)) = true then maxPto.toInt
          else if aFx61Lt (aFx61Shl basei (Int64.ofInt shv)) (Int64.ofInt 1) = true then 1
          else (aFx61Shl basei (Int64.ofInt shv)).toInt))
        by_cases hg : aFx61Gt basei (aFx61Shr maxPto (Int64.ofInt shv)) = true
        · simp only [hg, ite_true, aRet61_aOfI64 hm, Int64.ofInt_toInt]
        · simp only [hg, Bool.false_eq_true, ite_false]
          by_cases hl : aFx61Lt (aFx61Shl basei (Int64.ofInt shv)) (Int64.ofInt 1) = true
          · simp only [hl, ite_true, aRet61_aOfI64 h1b]
          · simp only [hl, Bool.false_eq_true, ite_false, aRet61_aOfI64 (aFx61Shl_inFix61 _ _), Int64.ofInt_toInt]
      exact hstep _ _ hse hrve
  have hmod_eq : (AlienNative.os_net_quic_compute_pto_from_rtt srtt rvar probes maxPto).toInt =
      OsNetHardeningSafety.computePtoFromRtt srtt.toInt rvar.toInt probes.toInt maxPto.toInt := by
    unfold AlienNative.os_net_quic_compute_pto_from_rtt OsNetHardeningSafety.computePtoFromRtt
    by_cases hlt1 : maxPto.toInt < 1
    · have hb : aFx61Lt maxPto (Int64.ofInt 1) = true := by simp only [aFx61Lt, h1e, decide_eq_true_eq]; exact hlt1
      simp only [hb, ite_true, hlt1, h1e]
    · have hb : aFx61Lt maxPto (Int64.ofInt 1) = false := by simp only [aFx61Lt, h1e, decide_eq_false_iff_not]; exact hlt1
      simp only [hb, Bool.false_eq_true, ite_false, hlt1]
      have hm1 : 1 <= maxPto.toInt := by omega
      have h4e : (Int64.ofInt 4).toInt = 4 := by decide
      let sv := if srtt.toInt < 0 then (0 : Int) else if srtt.toInt > maxPto.toInt then maxPto.toInt else srtt.toInt
      let rvv := if rvar.toInt < 0 then (0 : Int) else if rvar.toInt > maxPto.toInt then maxPto.toInt else rvar.toInt
      let shv := if probes.toInt < 0 then (0 : Int) else if probes.toInt > 6 then (6 : Int) else probes.toInt
      have hsv_eq : (if aFx61Lt srtt (Int64.ofInt 0) = true then (0 : Int) else if aFx61Gt srtt maxPto = true then maxPto.toInt else srtt.toInt) = sv := by
        simp only [sv, aFx61Lt, aFx61Gt, h0e, decide_eq_true_eq]
      have hrv_eq : (if aFx61Lt rvar (Int64.ofInt 0) = true then (0 : Int) else if aFx61Gt rvar maxPto = true then maxPto.toInt else rvar.toInt) = rvv := by
        simp only [rvv, aFx61Lt, aFx61Gt, h0e, decide_eq_true_eq]
      have hsh_eq : (if aFx61Lt probes (Int64.ofInt 0) = true then (0 : Int) else if aFx61Gt probes (Int64.ofInt 6) = true then (6 : Int) else probes.toInt) = shv := by
        simp only [shv, aFx61Lt, aFx61Gt, h0e, h6e, decide_eq_true_eq]
      have hs_b : 0 <= sv /\ sv <= maxPto.toInt := by
        dsimp only [sv]; split
        · omega
        · split <;> omega
      have hrv_b : 0 <= rvv /\ rvv <= maxPto.toInt := by
        dsimp only [rvv]; split
        · omega
        · split <;> omega
      have hsh_b : 0 <= shv /\ shv <= 6 := by
        dsimp only [shv]; split
        · omega
        · split <;> omega
      have hsh_nat : (if probes.toInt < 0 then (0 : Nat) else if probes.toInt > 6 then 6 else probes.toInt.toNat) = shv.toNat := by
        dsimp only [shv]; split
        · rfl
        · split <;> rfl
      have hsie : (Int64.ofInt sv).toInt = sv := nh_i64_toInt (by alien_bounds) (by alien_bounds)
      have hrvie : (Int64.ofInt rvv).toInt = rvv := nh_i64_toInt (by alien_bounds) (by alien_bounds)
      have hshie : (Int64.ofInt shv).toInt = shv := nh_i64_toInt (by alien_bounds) (by alien_bounds)
      have hdiv4 : (aFx61Div maxPto (Int64.ofInt 4)).toInt = maxPto.toInt / 4 := by
        unfold aFx61Div aFx61OfInt; rw [h4e]
        have hfd := (alien_fdiv_nonneg (a := maxPto.toInt) (b := 4) (by omega) (by omega)).1
        have hlt : maxPto.toInt / 4 < aFxHalf := by have := hm.2; unfold aFxHalf at *; omega
        have hnn : 0 <= maxPto.toInt / 4 := by omega
        rw [hfd, aFxWrap_of_bounds (by unfold aFxHalf; omega) hlt]
        exact nh_i64_toInt (by unfold aFxHalf; omega) hlt
      let base0 := sv + (if 4 * rvv > 1 then 4 * rvv else 1) + 25
      let base_m := if base0 > maxPto.toInt then maxPto.toInt else base0
      let var4i := if aFx61Gt (Int64.ofInt rvv) (aFx61Div maxPto (Int64.ofInt 4)) = true then maxPto else aFx61Mul (Int64.ofInt 4) (Int64.ofInt rvv)
      let v1v := if aFx61Gt var4i (Int64.ofInt 1) = true then var4i.toInt else (1 : Int)
      let basei := if (aFx61Gt (Int64.ofInt v1v) (aFx61Sub maxPto (Int64.ofInt sv)) || aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v)))) = true then maxPto else aFx61Add (Int64.ofInt sv) (aFx61Add (Int64.ofInt v1v) (Int64.ofInt 25))
      have hbase_eq : basei.toInt = base_m := by
        have hsub1 : (aFx61Sub maxPto (Int64.ofInt sv)).toInt = maxPto.toInt - sv := by
          rw [aFx61Sub_no_wrap _ _ hm (nh_inFix61I64 (by alien_bounds) (by alien_bounds)) (by rw [hsie]; alien_bounds), hsie]
        by_cases hgt4 : rvv > maxPto.toInt / 4
        · have hv4g : aFx61Gt (Int64.ofInt rvv) (aFx61Div maxPto (Int64.ofInt 4)) = true := by
            simp only [aFx61Gt, hrvie, hdiv4, decide_eq_true_eq]; exact hgt4
          have hvar4_eq : var4i = maxPto := by dsimp only [var4i]; simp only [hv4g, ite_true]
          have hv1e : v1v = maxPto.toInt := by
            dsimp only [v1v]; rw [hvar4_eq]; simp only [aFx61Gt, h1e, decide_eq_true_eq]; split <;> omega
          have hbase_m_eq : base_m = maxPto.toInt := by
            dsimp only [base_m, base0]; split <;> omega
          have hcond : (aFx61Gt (Int64.ofInt v1v) (aFx61Sub maxPto (Int64.ofInt sv)) || aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v)))) = true := by
            rw [hv1e]
            by_cases hsv0 : sv = 0
            · have hadd1 : (aFx61Add (Int64.ofInt sv) (Int64.ofInt maxPto.toInt)).toInt = maxPto.toInt := by
                rw [aFx61Add_no_wrap _ _ (nh_inFix61I64 (by alien_bounds) (by alien_bounds)) (nh_inFix61I64 hm.1 hm.2)
                  (by rw [hsie, nh_i64_toInt hm.1 hm.2]; alien_bounds), hsie, nh_i64_toInt hm.1 hm.2]; omega
              have hsub2 : (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt maxPto.toInt))).toInt = 0 := by
                rw [aFx61Sub_no_wrap _ _ hm (aFx61Add_inFix61 _ _) (by rw [hadd1]; alien_bounds), hadd1]; omega
              have h2 : aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt maxPto.toInt))) = true := by
                simp only [aFx61Gt, h25e, hsub2, decide_eq_true_eq]; omega
              rw [h2, Bool.or_true]
            · have h1 : aFx61Gt (Int64.ofInt maxPto.toInt) (aFx61Sub maxPto (Int64.ofInt sv)) = true := by
                simp only [aFx61Gt, nh_i64_toInt hm.1 hm.2, hsub1, decide_eq_true_eq]; omega
              rw [h1, Bool.true_or]
          dsimp only [basei]; rw [hcond]; simp only [ite_true, hbase_m_eq]
        · have hv4g : aFx61Gt (Int64.ofInt rvv) (aFx61Div maxPto (Int64.ofInt 4)) = false := by
            simp only [aFx61Gt, hrvie, hdiv4, decide_eq_false_iff_not]; exact hgt4
          have h4rv_le : 4 * rvv <= maxPto.toInt := by omega
          have hmul4 : (aFx61Mul (Int64.ofInt 4) (Int64.ofInt rvv)).toInt = 4 * rvv := by
            unfold aFx61Mul aFx61OfInt aFxMulInt; rw [h4e, hrvie]
            have hlt4 : 4 * rvv < aFxHalf := by have := hm.2; omega
            rw [alien_fxWrap_idemp,
                aFxWrap_of_bounds (n := 4) (by unfold aFxHalf; omega) (by unfold aFxHalf; omega),
                aFxWrap_of_bounds (n := rvv) (by unfold aFxHalf; omega) (by have := hm.2; omega),
                aFxWrap_of_bounds (by unfold aFxHalf; omega) hlt4]
            exact nh_i64_toInt (by unfold aFxHalf; omega) hlt4
          have hvar4_eq : var4i = aFx61Mul (Int64.ofInt 4) (Int64.ofInt rvv) := by
            dsimp only [var4i]; simp only [hv4g, Bool.false_eq_true, ite_false]
          have hv1e : v1v = if 4 * rvv > 1 then 4 * rvv else 1 := by
            dsimp only [v1v]; rw [hvar4_eq]; simp only [aFx61Gt, hmul4, h1e, decide_eq_true_eq]
          have hv1_b : 1 <= v1v /\ v1v <= maxPto.toInt := by rw [hv1e]; split <;> omega
          have hv1ie : (Int64.ofInt v1v).toInt = v1v := nh_i64_toInt (by alien_bounds) (by alien_bounds)
          by_cases h1 : v1v > maxPto.toInt - sv
          · have hg1 : aFx61Gt (Int64.ofInt v1v) (aFx61Sub maxPto (Int64.ofInt sv)) = true := by
              simp only [aFx61Gt, hv1ie, hsub1, decide_eq_true_eq]; exact h1
            have hbo : base0 > maxPto.toInt := by dsimp only [base0]; rw [hv1e] at h1; omega
            dsimp only [basei, base_m]; simp only [hg1, Bool.true_or, ite_true, hbo]
          · have hg1 : aFx61Gt (Int64.ofInt v1v) (aFx61Sub maxPto (Int64.ofInt sv)) = false := by
              simp only [aFx61Gt, hv1ie, hsub1, decide_eq_false_iff_not]; exact h1
            have hadd1 : (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v)).toInt = sv + v1v := by
              rw [aFx61Add_no_wrap _ _ (nh_inFix61I64 (by alien_bounds) (by alien_bounds)) (nh_inFix61I64 (by alien_bounds) (by alien_bounds))
                (by rw [hsie, hv1ie]; alien_bounds), hsie, hv1ie]
            have hsub2 : (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v))).toInt = maxPto.toInt - (sv + v1v) := by
              rw [aFx61Sub_no_wrap _ _ hm (aFx61Add_inFix61 _ _) (by rw [hadd1]; alien_bounds), hadd1]
            by_cases h2 : 25 > maxPto.toInt - (sv + v1v)
            · have hg2 : aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v))) = true := by
                simp only [aFx61Gt, h25e, hsub2, decide_eq_true_eq]; exact h2
              have hbo : base0 > maxPto.toInt := by dsimp only [base0]; rw [hv1e] at h2; omega
              dsimp only [basei, base_m]; simp only [hg1, hg2, Bool.false_or, ite_true, hbo]
            · have hg2 : aFx61Gt (Int64.ofInt 25) (aFx61Sub maxPto (aFx61Add (Int64.ofInt sv) (Int64.ofInt v1v))) = false := by
                simp only [aFx61Gt, h25e, hsub2, decide_eq_false_iff_not]; exact h2
              have hadd2 : (aFx61Add (Int64.ofInt v1v) (Int64.ofInt 25)).toInt = v1v + 25 := by
                rw [aFx61Add_no_wrap _ _ (nh_inFix61I64 (by alien_bounds) (by alien_bounds)) h25b (by rw [hv1ie, h25e]; alien_bounds), hv1ie, h25e]
              have hadd3 : (aFx61Add (Int64.ofInt sv) (aFx61Add (Int64.ofInt v1v) (Int64.ofInt 25))).toInt = sv + (v1v + 25) := by
                rw [aFx61Add_no_wrap _ _ (nh_inFix61I64 (by alien_bounds) (by alien_bounds)) (aFx61Add_inFix61 _ _) (by rw [hsie, hadd2]; alien_bounds), hsie, hadd2]
              have hnbo : ¬ (base0 > maxPto.toInt) := by dsimp only [base0]; rw [hv1e] at h2; omega
              dsimp only [basei, base_m]; simp only [hg1, hg2, Bool.false_or, Bool.false_eq_true, ite_false, hadd3, hnbo]; dsimp only [base0]; rw [hv1e]; omega
      have hbase_pos : 1 <= base_m := by
        dsimp only [base_m, base0]; split
        · omega
        · split <;> omega
      have hfin : (Int64.ofInt (if aFx61Gt basei (aFx61Shr maxPto (Int64.ofInt shv)) = true then maxPto.toInt
          else let raw := aFx61Shl basei (Int64.ofInt shv); if aFx61Lt raw (Int64.ofInt 1) = true then 1 else raw.toInt)).toInt =
          (let raw := base_m * Int.ofNat (2 ^ shv.toNat); if raw < 1 then 1 else if raw > maxPto.toInt then maxPto.toInt else raw) := by
        have hshr_v : (aFx61Shr maxPto (Int64.ofInt shv)).toInt = maxPto.toInt / (2 : Int) ^ shv.toNat := by
          simp only [aFx61Shr, aFx61OfInt_toInt, hshie]
          have hw : aFxWrap (aFxShrInt maxPto.toInt shv) = aFxShrInt maxPto.toInt shv := by simp only [aFxShrInt, alien_fxWrap_idemp]
          rw [hw]; exact nh_pto_shr_eq hm1 hm.2 hsh_b.1 hsh_b.2
        have hpow_pos : (0 : Int) < (2 : Int) ^ shv.toNat := Int.pow_pos (by omega)
        have hpow_cast : Int.ofNat (2 ^ shv.toNat) = (2 : Int) ^ shv.toNat := by simp only [Int.ofNat_eq_natCast, Int.natCast_pow]; rfl
        have hraw_pos : 1 <= base_m * (2 : Int) ^ shv.toNat := by
          have := Int.mul_le_mul_of_nonneg_right hbase_pos (by omega : (0 : Int) <= (2 : Int) ^ shv.toNat); omega
        by_cases hg : aFx61Gt basei (aFx61Shr maxPto (Int64.ofInt shv)) = true
        · simp only [hg, ite_true, Int64.ofInt_toInt, hpow_cast]
          simp only [aFx61Gt, hbase_eq, hshr_v, decide_eq_true_eq] at hg
          have hgt_raw : base_m * (2 : Int) ^ shv.toNat > maxPto.toInt := by
            have h1 : maxPto.toInt / (2 : Int) ^ shv.toNat + 1 <= base_m := by omega
            have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) <= (2 : Int) ^ shv.toNat)
            have h3 := Int.emod_def maxPto.toInt ((2 : Int) ^ shv.toNat)
            have h4 := Int.emod_lt_of_pos maxPto.toInt hpow_pos
            rw [Int.add_mul, Int.one_mul] at h2
            rw [Int.mul_comm ((2 : Int) ^ shv.toNat)] at h3; omega
          have hnlt : ¬ (base_m * (2 : Int) ^ shv.toNat < 1) := by omega
          simp only [hnlt, ite_false, hgt_raw, ite_true]
        · simp only [hg, Bool.false_eq_true, ite_false, hpow_cast]
          have hle_shr : basei.toInt <= aFxShrInt maxPto.toInt shv := by
            simp only [aFx61Gt, hshr_v, decide_eq_true_eq] at hg
            rw [nh_pto_shr_eq hm1 hm.2 hsh_b.1 hsh_b.2]; omega
          have hshl := nh_pto_shl_eq (by rw [hbase_eq]; omega) hm1 hm.2 hsh_b.1 hsh_b.2 hle_shr
          have hraw_eq : (aFx61Shl basei (Int64.ofInt shv)).toInt = base_m * (2 : Int) ^ shv.toNat := by
            simp only [aFx61Shl, aFx61OfInt_toInt, hshie]
            have hw : aFxWrap (aFxShlInt basei.toInt shv) = aFxShlInt basei.toInt shv := by simp only [aFxShlInt, alien_fxWrap_idemp]
            rw [hw, hshl.1, hbase_eq]
          have hraw_le : base_m * (2 : Int) ^ shv.toNat <= maxPto.toInt := by rw [← hbase_eq]; exact hshl.2
          have hlt_f : aFx61Lt (aFx61Shl basei (Int64.ofInt shv)) (Int64.ofInt 1) = false := by
            simp only [aFx61Lt, hraw_eq, h1e, decide_eq_false_iff_not]; omega
          have hnlt : ¬ (base_m * (2 : Int) ^ shv.toNat < 1) := by omega
          have hngt : ¬ (base_m * (2 : Int) ^ shv.toNat > maxPto.toInt) := by omega
          simp only [hlt_f, Bool.false_eq_true, ite_false, hraw_eq, hnlt, hngt]
          exact nh_i64_toInt (by alien_bounds) (by alien_bounds)
      rw [hsv_eq, hrv_eq, hsh_eq, hsh_nat]
      exact hfin
  refine ⟨hbridge, hmod_eq, ?_, ?_, ?_⟩
  · rw [hmod_eq]; exact hnh6.1
  · rw [hmod_eq]; exact hnh6.2
  · intro hlt; rw [hmod_eq]; unfold OsNetHardeningSafety.computePtoFromRtt; simp only [hlt, ite_true]

private theorem nh_ct_eq_bytes_base (a b : Array UInt8) (d : Nat) (hd : d < 256) :
    AlienNative.ct_eq_bytes a b (Int64.ofInt (Int.ofNat a.size)) (Int64.ofInt (Int.ofNat a.size)) (Int64.ofInt (Int.ofNat d)) = decide (d = 0) := by
  have hd_f := nh_inFix61_ofNat (n := d) (by omega)
  have h0e : (Int64.ofInt 0).toInt = 0 := by decide
  have hde := nh_i64_toInt hd_f.1 hd_f.2
  rw [AlienNative.ct_eq_bytes]; simp only [ge_iff_le, Int.le_refl, dite_true, aFx61Eq, hde, h0e]
  by_cases hdz : d = 0 <;> simp [hdz]

private theorem nh_ct_eq_bytes_step (a b : Array UInt8) (hab : a.size = b.size)
    (hsize : a.size < 1152921504606846976) (i d : Nat) (hi_lt : i < a.size) (hd : d < 256) :
    AlienNative.ct_eq_bytes a b (Int64.ofInt (Int.ofNat i)) (Int64.ofInt (Int.ofNat a.size)) (Int64.ofInt (Int.ofNat d)) =
      AlienNative.ct_eq_bytes a b (Int64.ofInt (Int.ofNat (i + 1))) (Int64.ofInt (Int.ofNat a.size))
        (Int64.ofInt (Int.ofNat (d ||| ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat)))) := by
  have hb_lt : i < b.size := hab ▸ hi_lt
  have hsz_f := nh_inFix61_ofNat hsize; have hi_f := nh_inFix61_ofNat (n := i) (by omega)
  have hi1_f := nh_inFix61_ofNat (n := i + 1) (by omega); have hd_f := nh_inFix61_ofNat (n := d) (by omega)
  have hie := nh_i64_toInt hi_f.1 hi_f.2; have hsze := nh_i64_toInt hsz_f.1 hsz_f.2; have hde := nh_i64_toInt hd_f.1 hd_f.2
  have hnotge : ¬ (aFxWrap (Int64.ofInt (Int.ofNat i)).toInt >= aFxWrap (Int64.ofInt (Int.ofNat a.size)).toInt) := by
    rw [hie, hsze, alien_fxWrap_ofNat (by omega), alien_fxWrap_ofNat hsize, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  let ba : UInt8 := a[i]'hi_lt; let bb : UInt8 := b[i]'hb_lt; let d' : Nat := d ||| (ba.toNat ^^^ bb.toNat)
  have hba_lt := alien_u8_toNat_lt ba; have hbb_lt := alien_u8_toNat_lt bb
  have hxor_lt : (ba.toNat ^^^ bb.toNat) < 256 := Nat.xor_lt_two_pow (n := 8) hba_lt hbb_lt
  have hd'_lt : d' < 256 := Nat.or_lt_two_pow (n := 8) hd hxor_lt
  have hstep_i : aFx61Add (Int64.ofInt (Int.ofNat i)) (Int64.ofInt 1) = Int64.ofInt (Int.ofNat (i + 1)) := by
    apply Int64.toInt_inj.mp
    have h1e : (Int64.ofInt 1).toInt = 1 := by decide
    rw [aFx61Add_no_wrap _ _ (nh_inFix61I64 hi_f.1 hi_f.2) (nh_inFix61I64 (by alien_bounds) (by alien_bounds))
      (by rw [hie, h1e]; alien_bounds), hie, h1e, nh_i64_toInt hi1_f.1 hi1_f.2, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  have hbai : aStrByteAtI a (Int64.ofInt (Int.ofNat i)).toInt = ba := by
    rw [hie, aStrByteAtI_eq a _ (by rw [Int.ofNat_eq_natCast]; omega) (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega), aStrByteAt]
    simp [Int.toNat_natCast, ba, Array.getD, hi_lt]
  have hbbi : aStrByteAtI b (Int64.ofInt (Int.ofNat i)).toInt = bb := by
    rw [hie, aStrByteAtI_eq b _ (by rw [Int.ofNat_eq_natCast]; omega) (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega), aStrByteAt]
    simp [Int.toNat_natCast, bb, Array.getD, hb_lt]
  have hstep_d : aFx61Or (Int64.ofInt (Int.ofNat d)) (aFx61Xor (Int64.ofInt (Int.ofNat ba.toNat)) (Int64.ofInt (Int.ofNat bb.toNat))) = Int64.ofInt (Int.ofNat d') := by
    apply Int64.toInt_inj.mp
    simp only [aFx61Or, aFx61Xor, aFx61OfInt_toInt, hde,
      nh_i64_toInt (nh_inFix61_ofNat (n := ba.toNat) (by omega)).1 (nh_inFix61_ofNat (n := ba.toNat) (by omega)).2,
      nh_i64_toInt (nh_inFix61_ofNat (n := bb.toNat) (by omega)).1 (nh_inFix61_ofNat (n := bb.toNat) (by omega)).2,
      nh_fxXor_u8 ba bb, alien_fxWrap_ofNat (by omega : (ba.toNat ^^^ bb.toNat) < 1152921504606846976),
      nh_fxOr_u8 hd hxor_lt,
      nh_i64_toInt (nh_inFix61_ofNat (n := d') (by omega)).1 (nh_inFix61_ofNat (n := d') (by omega)).2]
    exact alien_fxWrap_ofNat (by omega : (d ||| ba.toNat ^^^ bb.toNat) < 1152921504606846976)
  conv => lhs; rw [AlienNative.ct_eq_bytes]
  simp only [hnotge, dite_false, hbai, hbbi, hstep_i, hstep_d]; rfl

private theorem nh_ct_eq_bytes_native (a b : Array UInt8) (hab : a.size = b.size)
    (hsize : a.size < 1152921504606846976) :
    ∀ (k i d : Nat), i + k = a.size -> d < 256 ->
      (AlienNative.ct_eq_bytes a b (Int64.ofInt (Int.ofNat i)) (Int64.ofInt (Int.ofNat a.size)) (Int64.ofInt (Int.ofNat d)) = true <->
        (d = 0 /\ ∀ j : Nat, i <= j -> (hj : j < a.size) -> a[j]'hj = b[j]'(hab ▸ hj))) := by
  intro k; induction k with
  | zero =>
    intro i d hik hd
    have hi : i = a.size := by omega
    subst hi
    rw [nh_ct_eq_bytes_base a b d hd, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, fun _ _ _ => by omega⟩, fun h => h.1⟩
  | succ k ih =>
    intro i d hik hd
    have hi_lt : i < a.size := by omega
    have hxor_lt : ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat) < 256 :=
      Nat.xor_lt_two_pow (n := 8) (alien_u8_toNat_lt _) (alien_u8_toNat_lt _)
    have hd'_lt : (d ||| ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat)) < 256 :=
      Nat.or_lt_two_pow (n := 8) hd hxor_lt
    rw [nh_ct_eq_bytes_step a b hab hsize i d hi_lt hd, ih (i + 1) _ (by omega) hd'_lt]
    have hdz : (d ||| ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat)) = 0 <-> (d = 0 /\ a[i]'hi_lt = b[i]'(hab ▸ hi_lt)) := by
      rw [Nat.or_eq_zero_iff, nh_nat_xor_eq_zero]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, UInt8.toNat_inj.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrArg UInt8.toNat h2⟩⟩
    rw [hdz]
    exact ⟨fun ⟨⟨h0, hba⟩, hall⟩ => ⟨h0, fun j hj1 hj2 => if hji : j = i then hji ▸ hba else hall j (by omega) hj2⟩,
           fun ⟨h0, hall⟩ => ⟨⟨h0, hall i (Nat.le_refl _) hi_lt⟩, fun j hj1 hj2 => hall j (by omega) hj2⟩⟩

private theorem nh_ct_eq_bytes_aval_zero [AValModel] (a b : Array UInt8) (d f : Nat)
    (hsize : a.size < 1152921504606846976) (hd : d < 256) :
    ct_eq_bytes (f + 1) (aOfStr a) (aOfStr b) (AVal.int (Int.ofNat a.size)) (AVal.int (Int.ofNat a.size)) (AVal.int (Int.ofNat d)) =
      aOfBool (decide (d = 0)) := by
  have hsz_f := nh_inFix61_ofNat hsize
  have hd_f := nh_inFix61_ofNat (n := d) (by omega)
  have hsa : aIsStr (aOfStr a) = true := rfl
  have hsb : aIsStr (aOfStr b) = true := rfl
  have hge_t : aFxGe (AVal.int (Int.ofNat a.size)) (AVal.int (Int.ofNat a.size)) = aTrue := by
    simp only [aFxGe, alien_isFix_of_bounds hsz_f, Bool.and_self, ite_true, ge_iff_le, Int.le_refl, decide_true, aBool]
  have heq_d : aFxEq (AVal.int (Int.ofNat d)) (AVal.int 0) = aOfBool (decide (d = 0)) := by
    simp only [aFxEq, alien_isFix_of_bounds hd_f, alien_isFix_of_bounds (by alien_bounds : alienInFix61 0),
      Bool.and_self, ite_true, aOfBool]
    by_cases hdz : d = 0 <;> simp [hdz]
  rw [ct_eq_bytes.eq_2, hsa, hsb, alien_aGuardTy_true, alien_aGuardTy_true,
      alien_in61_of_bounds hsz_f, alien_in61_of_bounds hd_f,
      alien_aGuard_true, alien_aGuard_true, alien_aGuard_true, hge_t, nh_ite_aTrue]
  exact heq_d

private theorem nh_ct_eq_aval_add1 [AValModel] {i : Nat} (hi : i + 1 < 1152921504606846976) :
    aFxAdd (AVal.int (Int.ofNat i)) (AVal.int 1) = AVal.int (Int.ofNat (i + 1)) := by
  have hi_f := nh_inFix61_ofNat (n := i) (by omega)
  have h1_f : alienInFix61 1 := by alien_bounds
  unfold aFxAdd; dsimp only
  rw [alien_isFix_of_bounds hi_f, alien_isFix_of_bounds h1_f]
  simp only [Bool.and_self, ite_true, aFxAddInt, alien_fxWrap_ofNat (by omega : i < 1152921504606846976),
    aFxWrap_of_bounds h1_f.1 h1_f.2]
  rw [show Int.ofNat i + 1 = Int.ofNat (i + 1) by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega,
      alien_fxWrap_ofNat hi]

private theorem nh_ct_eq_aval_diff [AValModel] (a b : Array UInt8) (hab : a.size = b.size)
    (hsize : a.size < 1152921504606846976) (i d : Nat) (hi_lt : i < a.size) (hd : d < 256) :
    aFxOr (AVal.int (Int.ofNat d))
      (aFxXor (aCharCodeAt (aOfStr a) (AVal.int (Int.ofNat i)))
              (aCharCodeAt (aOfStr b) (AVal.int (Int.ofNat i)))) =
      AVal.int (Int.ofNat (d ||| ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat))) := by
  have hb_lt : i < b.size := hab ▸ hi_lt
  have hi_f := nh_inFix61_ofNat (n := i) (by omega)
  have hd_f := nh_inFix61_ofNat (n := d) (by omega)
  have hba_lt := alien_u8_toNat_lt (a[i]'hi_lt)
  have hbb_lt := alien_u8_toNat_lt (b[i]'hb_lt)
  have hxor_lt : ((a[i]'hi_lt).toNat ^^^ (b[i]'hb_lt).toNat) < 256 := Nat.xor_lt_two_pow (n := 8) hba_lt hbb_lt
  have hba_f := nh_inFix61_ofNat (n := (a[i]'hi_lt).toNat) (by omega)
  have hbb_f := nh_inFix61_ofNat (n := (b[i]'hb_lt).toNat) (by omega)
  have hxor_f := nh_inFix61_ofNat (n := (a[i]'hi_lt).toNat ^^^ (b[i]'hb_lt).toNat) (by omega)
  have hba_av : aCharCodeAt (aOfStr a) (AVal.int (Int.ofNat i)) = AVal.int (Int.ofNat (a[i]'hi_lt).toNat) := by
    rw [aCharCodeAt_aOfStr a i hi_f hi_lt, aOfU8, aStrByteAt]; simp only [Array.getD, hi_lt, dite_true]; rfl
  have hbb_av : aCharCodeAt (aOfStr b) (AVal.int (Int.ofNat i)) = AVal.int (Int.ofNat (b[i]'hb_lt).toNat) := by
    rw [aCharCodeAt_aOfStr b i hi_f hb_lt, aOfU8, aStrByteAt]; simp only [Array.getD, hb_lt, dite_true]; rfl
  have hxor_av : aFxXor (AVal.int (Int.ofNat (a[i]'hi_lt).toNat)) (AVal.int (Int.ofNat (b[i]'hb_lt).toNat)) =
      AVal.int (Int.ofNat ((a[i]'hi_lt).toNat ^^^ (b[i]'hb_lt).toNat)) := by
    unfold aFxXor; dsimp only
    rw [alien_isFix_of_bounds hba_f, alien_isFix_of_bounds hbb_f, Bool.and_self]
    simp only [ite_true, nh_fxXor_u8]
  rw [hba_av, hbb_av, hxor_av]
  unfold aFxOr; dsimp only
  rw [alien_isFix_of_bounds hd_f, alien_isFix_of_bounds hxor_f, Bool.and_self]
  simp only [ite_true, nh_fxOr_u8 hd hxor_lt]

private theorem nh_ct_eq_bytes_aval_step [AValModel] (a b : Array UInt8) (hab : a.size = b.size)
    (hsize : a.size < 1152921504606846976) (i d f : Nat) (hi_lt : i < a.size) (hd : d < 256) :
    ct_eq_bytes (f + 1) (aOfStr a) (aOfStr b) (AVal.int (Int.ofNat i)) (AVal.int (Int.ofNat a.size)) (AVal.int (Int.ofNat d)) =
      ct_eq_bytes f (aOfStr a) (aOfStr b) (AVal.int (Int.ofNat (i + 1))) (AVal.int (Int.ofNat a.size))
        (AVal.int (Int.ofNat (d ||| ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat)))) := by
  have hsz_f := nh_inFix61_ofNat hsize
  have hi_f := nh_inFix61_ofNat (n := i) (by omega)
  have hd_f := nh_inFix61_ofNat (n := d) (by omega)
  have hgef : aFxGe (AVal.int (Int.ofNat i)) (AVal.int (Int.ofNat a.size)) = AVal.nil := by
    have hf : decide (Int.ofNat i >= Int.ofNat a.size) = false := by
      rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    simp only [aFxGe, alien_isFix_of_bounds hi_f, alien_isFix_of_bounds hsz_f, Bool.and_self, ite_true, hf, aBool, Bool.false_eq_true, ite_false]
  have hsa : aIsStr (aOfStr a) = true := rfl
  have hsb : aIsStr (aOfStr b) = true := rfl
  rw [ct_eq_bytes.eq_2, hsa, hsb, alien_aGuardTy_true, alien_aGuardTy_true,
      alien_in61_of_bounds hi_f, alien_in61_of_bounds hsz_f, alien_in61_of_bounds hd_f,
      alien_aGuard_true, alien_aGuard_true, alien_aGuard_true, hgef, nh_ite_aNil]
  exact congr (congrArg (fun x => ct_eq_bytes f (aOfStr a) (aOfStr b) x (AVal.int (Int.ofNat a.size)))
    (nh_ct_eq_aval_add1 (by omega))) (nh_ct_eq_aval_diff a b hab hsize i d hi_lt hd)

private theorem nh_ct_eq_bytes_aval [AValModel] (a b : Array UInt8) (hab : a.size = b.size)
    (hsize : a.size < 1152921504606846976) :
    ∀ (k i d fuel : Nat), i + k = a.size -> d < 256 -> fuel >= k + 1 ->
      ct_eq_bytes fuel (aOfStr a) (aOfStr b) (AVal.int (Int.ofNat i)) (AVal.int (Int.ofNat a.size)) (AVal.int (Int.ofNat d)) =
        aOfBool (AlienNative.ct_eq_bytes a b (Int64.ofInt (Int.ofNat i)) (Int64.ofInt (Int.ofNat a.size)) (Int64.ofInt (Int.ofNat d))) := by
  intro k; induction k with
  | zero =>
    intro i d fuel hik hd hfuel
    cases fuel with | zero => omega | succ f =>
    have hi : i = a.size := by omega
    subst hi
    rw [nh_ct_eq_bytes_base a b d hd]
    exact nh_ct_eq_bytes_aval_zero a b d f hsize hd
  | succ k ih =>
    intro i d fuel hik hd hfuel
    cases fuel with | zero => omega | succ f =>
    have hi_lt : i < a.size := by omega
    have hxor_lt : ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat) < 256 :=
      Nat.xor_lt_two_pow (n := 8) (alien_u8_toNat_lt _) (alien_u8_toNat_lt _)
    have hd'_lt : (d ||| ((a[i]'hi_lt).toNat ^^^ (b[i]'(hab ▸ hi_lt)).toNat)) < 256 :=
      Nat.or_lt_two_pow (n := 8) hd hxor_lt
    rw [nh_ct_eq_bytes_step a b hab hsize i d hi_lt hd,
        nh_ct_eq_bytes_aval_step a b hab hsize i d f hi_lt hd]
    exact ih (i + 1) _ f (by omega) hd'_lt (by omega)

/-- NHT4: Extracted `os_net_quic_ct_eq_str` and `AlienNative.ct_eq_bytes` are exact:
    length mismatch returns `AVal.nil` immediately, equal strings return `aTrue`,
    and for `a.size < 2^60` and `fuel >= a.size + 1`, `ct_eq_str a b = aTrue <-> a = b`. -/
theorem NHT4_extracted_quic_ct_eq_str_exact [AValModel] (a b : Array UInt8) (fuel : Nat)
    (ha : a.size < 1152921504606846976) (hb : b.size < 1152921504606846976) :
    (a.size ≠ b.size -> os_net_quic_ct_eq_str fuel (aOfStr a) (aOfStr b) = AVal.nil) /\
    (a.size = b.size -> fuel >= a.size + 1 ->
      (AlienNative.ct_eq_bytes a b (Int64.ofInt 0) (Int64.ofInt (Int.ofNat a.size)) (Int64.ofInt 0) = true <-> a = b) /\
      os_net_quic_ct_eq_str fuel (aOfStr a) (aOfStr b) = aOfBool (decide (a = b)) /\
      (os_net_quic_ct_eq_str fuel (aOfStr a) (aOfStr b) = aTrue <-> a = b)) /\
    (fuel >= a.size + 1 -> os_net_quic_ct_eq_str fuel (aOfStr a) (aOfStr a) = aTrue) := by
  have ha_f := nh_inFix61_ofNat ha; have hb_f := nh_inFix61_ofNat hb
  have hmain : ∀ (x y : Array UInt8), x.size < 1152921504606846976 -> y.size < 1152921504606846976 ->
      x.size = y.size -> fuel >= x.size + 1 ->
      (AlienNative.ct_eq_bytes x y (Int64.ofInt 0) (Int64.ofInt (Int.ofNat x.size)) (Int64.ofInt 0) = true <-> x = y) /\
      os_net_quic_ct_eq_str fuel (aOfStr x) (aOfStr y) = aOfBool (decide (x = y)) /\
      (os_net_quic_ct_eq_str fuel (aOfStr x) (aOfStr y) = aTrue <-> x = y) := by
    intro x y hx hy heq hfuel
    have hy_f := nh_inFix61_ofNat hy
    have haux1 : AlienNative.ct_eq_bytes x y (Int64.ofInt 0) (Int64.ofInt (Int.ofNat x.size)) (Int64.ofInt 0) = true <->
        (0 = 0 /\ ∀ j : Nat, 0 <= j -> (hj : j < x.size) -> x[j]'hj = y[j]'(heq ▸ hj)) :=
      nh_ct_eq_bytes_native x y heq hx x.size 0 0 (by omega) (by omega)
    have haux2 : ct_eq_bytes fuel (aOfStr x) (aOfStr y) (AVal.int 0) (AVal.int (Int.ofNat x.size)) (AVal.int 0) =
        aOfBool (AlienNative.ct_eq_bytes x y (Int64.ofInt 0) (Int64.ofInt (Int.ofNat x.size)) (Int64.ofInt 0)) :=
      nh_ct_eq_bytes_aval x y heq hx x.size 0 0 fuel (by omega) (by omega) hfuel
    have hiff : AlienNative.ct_eq_bytes x y (Int64.ofInt 0) (Int64.ofInt (Int.ofNat x.size)) (Int64.ofInt 0) = true <-> x = y := by
      rw [haux1]; exact ⟨fun ⟨_, hall⟩ => Array.ext heq (fun j hj1 _ => hall j (Nat.zero_le _) hj1),
        fun h => by subst h; exact ⟨rfl, fun _ _ _ => rfl⟩⟩
    have hbool : AlienNative.ct_eq_bytes x y (Int64.ofInt 0) (Int64.ofInt (Int.ofNat x.size)) (Int64.ofInt 0) = decide (x = y) := by
      by_cases h : x = y
      · rw [decide_eq_true h]; exact hiff.mpr h
      · rw [decide_eq_false h]
        cases hq : AlienNative.ct_eq_bytes x y (Int64.ofInt 0) (Int64.ofInt (Int.ofNat x.size)) (Int64.ofInt 0)
        · rfl
        · exact absurd (hiff.mp hq) h
    have hstr : os_net_quic_ct_eq_str fuel (aOfStr x) (aOfStr y) = aOfBool (decide (x = y)) := by
      have hsx : aIsStr (aOfStr x) = true := rfl
      have hsy : aIsStr (aOfStr y) = true := rfl
      have hfeq : aFxEq (aOfInt (Int.ofNat x.size)) (aOfInt (Int.ofNat y.size)) = aTrue := by
        simp only [aOfInt, heq, aFxEq, alien_isFix_of_bounds hy_f, Bool.and_self, ite_true, decide_true, aBool]
      unfold os_net_quic_ct_eq_str
      rw [hsx, hsy, alien_aGuardTy_true, alien_aGuardTy_true, aLen_aOfStr, aLen_aOfStr]
      dsimp only
      rw [hfeq]
      change ct_eq_bytes fuel (aOfStr x) (aOfStr y) (AVal.int 0) (AVal.int (Int.ofNat x.size)) (AVal.int 0) = _
      rw [haux2, hbool]
    refine ⟨hiff, hstr, ?_⟩
    rw [hstr]
    by_cases h : x = y
    · rw [decide_eq_true h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [decide_eq_false h]
      constructor
      · intro he; cases he
      · intro he; exact absurd he h
  refine ⟨?_, hmain a b ha hb, fun hf => ((hmain a a ha ha rfl hf).2.2).mpr rfl⟩
  intro hne
  have hsa : aIsStr (aOfStr a) = true := rfl
  have hsb : aIsStr (aOfStr b) = true := rfl
  have hneq : decide (Int.ofNat a.size = Int.ofNat b.size) = false := by
    rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  have hfeq : aFxEq (aOfInt (Int.ofNat a.size)) (aOfInt (Int.ofNat b.size)) = AVal.nil := by
    simp only [aOfInt, aFxEq, alien_isFix_of_bounds ha_f, alien_isFix_of_bounds hb_f, Bool.and_self, ite_true,
      hneq, aBool, Bool.false_eq_true, ite_false]
  unfold os_net_quic_ct_eq_str
  rw [hsa, hsb, alien_aGuardTy_true, alien_aGuardTy_true, aLen_aOfStr, aLen_aOfStr]
  dsimp only
  rw [hfeq]; rfl

def pktSumInt : List (Int64 × Int64) -> Int | [] => 0 | p :: ps => p.2.toInt + pktSumInt ps
def pktValid : List (Int64 × Int64) -> Prop | [] => True | p :: ps => alienInFix61I64 p.1 /\ alienInFix61I64 p.2 /\ 0 <= p.2.toInt /\ pktValid ps
def aOfPkts (pkts : List (Int64 × Int64)) : AVal := aOfList (aOfPair aOfI64 aOfI64) pkts

private theorem nh_pktSumInt_nn {pkts : List (Int64 × Int64)} (hv : pktValid pkts) : 0 <= pktSumInt pkts := by
  induction pkts with | nil => exact Int.le_refl 0 | cons _ _ ih => rcases hv with ⟨_, _, hnn, hr⟩; dsimp [pktSumInt]; have := ih hr; omega

private theorem nh_pktSumInt_rev (pkts : List (Int64 × Int64)) : pktSumInt pkts.reverse = pktSumInt pkts := by
  have h : ∀ xs ys, pktSumInt (xs.reverseAux ys) = pktSumInt xs + pktSumInt ys := by
    intro xs; induction xs with
    | nil => intro ys; simp only [List.reverseAux, pktSumInt, Int.zero_add]
    | cons _ _ ih => intro ys; simp only [List.reverseAux, ih, pktSumInt]; omega
  rw [List.reverse, h, pktSumInt, Int.add_zero]

private theorem nh_sum_pkts_exact [AValModel] (pkts : List (Int64 × Int64)) (acc : Int64) (fuel : Nat)
    (hv : pktValid pkts) (ha0 : 0 <= acc.toInt) (hs : acc.toInt + pktSumInt pkts < aFxHalf) (hf : fuel >= pkts.length + 1) :
    (AlienNative.sum_pkts_loop pkts acc).toInt = acc.toInt + pktSumInt pkts /\
    sum_pkts_loop fuel (aOfPkts pkts) (aOfI64 acc) = aOfI64 (AlienNative.sum_pkts_loop pkts acc) := by
  induction pkts generalizing acc fuel with
  | nil =>
    cases fuel with | zero => omega | succ _ =>
    have hai : alienInFix61I64 acc := by dsimp [pktSumInt] at hs; alien_bounds
    simp only [AlienNative.sum_pkts_loop, pktSumInt, Int.add_zero, sum_pkts_loop, aOfPkts, aOfList_nil,
      aIsList, aGuardTy, aGuard, aIn61_aOfI64 hai, aNull, aTruth, ite_true, aRet61_aOfI64 hai, and_self]
  | cons p ps ih =>
    cases fuel with
    | zero => omega
    | succ f =>
    rcases hv with ⟨_, hp2, _, hrest⟩
    have hpsnn := nh_pktSumInt_nn hrest
    have hai : alienInFix61I64 acc := by dsimp [pktSumInt] at hs; alien_bounds
    have hnx : (aFx61Add acc p.2).toInt = acc.toInt + p.2.toInt := aFx61Add_no_wrap acc p.2 hai hp2 (by dsimp [pktSumInt] at hs; alien_bounds)
    have hih := ih (aFx61Add acc p.2) f hrest (by rw [hnx]; omega) (by rw [hnx]; dsimp [pktSumInt] at hs; omega) (by simp at hf; omega)
    refine ⟨by simp only [AlienNative.sum_pkts_loop, hih.1, hnx, pktSumInt]; omega, ?_⟩
    unfold sum_pkts_loop AlienNative.sum_pkts_loop
    simp only [aOfPkts, aOfList_cons, aOfPair, aIsList, aGuardTy, aGuard, aIn61_aOfI64 hai, aNull, aTruth,
      Bool.false_eq_true, ite_true, ite_false, aCar, aCdr, aFxAdd_aOfI64 _ _ hai hp2]
    rw [show aOfList (aOfPair aOfI64 aOfI64) ps = aOfPkts ps from rfl, hih.2]
    exact aRet61_aOfI64 (by have h1 := hih.1; rw [hnx] at h1; dsimp [pktSumInt] at hs; alien_bounds)

private theorem nh_ack_credit_conserves [AValModel] (pkts rem : List (Int64 × Int64)) (lo hi acked : Int64) (fuel : Nat)
    (hv : pktValid pkts) (hrv : pktValid rem) (hlo : alienInFix61I64 lo) (hhi : alienInFix61I64 hi) (ha0 : 0 <= acked.toInt)
    (hs : acked.toInt + pktSumInt pkts + pktSumInt rem < aFxHalf) (hf : fuel >= pkts.length + 1) :
    ∃ (ao : Int64) (ro : List (Int64 × Int64)), pktValid ro /\ 0 <= ao.toInt /\
      ao.toInt + pktSumInt ro = acked.toInt + pktSumInt pkts + pktSumInt rem /\
      ack_credit_loop fuel (aOfPkts pkts) (aOfI64 lo) (aOfI64 hi) (aOfI64 acked) (aOfPkts rem) = AVal.pair (aOfI64 ao) (aOfPkts ro) := by
  induction pkts generalizing rem acked fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ =>
    have hrnn := nh_pktSumInt_nn hrv
    have hai : alienInFix61I64 acked := by dsimp [pktSumInt] at hs; alien_bounds
    have hvr : pktValid rem.reverse := by
      have h : ∀ xs ys, pktValid xs -> pktValid ys -> pktValid (xs.reverseAux ys) := by
        intro xs; induction xs with | nil => intro _ _ hy; exact hy | cons x _ ih => intro ys ⟨a,b,c,d⟩ hy; exact ih (x :: ys) d ⟨a,b,c,hy⟩
      exact h rem [] hrv trivial
    refine ⟨acked, rem.reverse, hvr, ha0, by rw [nh_pktSumInt_rev]; dsimp [pktSumInt]; omega, ?_⟩
    have his_rem : aIsList (aOfPkts rem) = true := nh_aIsList_aOfList _ _
    have his_nil : aIsList (aOfPkts []) = true := rfl
    unfold ack_credit_loop
    simp only [his_nil, his_rem, aGuardTy, aGuard, aIn61_aOfI64 hlo, aIn61_aOfI64 hhi, aIn61_aOfI64 hai, ite_true]
    simp only [aOfPkts, aOfList_nil, aNull, aTruth, ite_true, aCons, nh_aOfList_reverse, aIsPair]
  | cons p ps ih =>
    cases fuel with
    | zero => omega
    | succ f =>
    rcases hv with ⟨hp1, hp2, hp2nn, hrest⟩
    have hpsnn := nh_pktSumInt_nn hrest; have hrnn := nh_pktSumInt_nn hrv
    have hai : alienInFix61I64 acked := by dsimp [pktSumInt] at hs; alien_bounds
    have his_rem : aIsList (aOfPkts rem) = true := nh_aIsList_aOfList _ _
    have his_cons : aIsList (aOfPkts (p :: ps)) = true := rfl
    by_cases hc : aFx61Ge p.1 lo && aFx61Le p.1 hi
    · have hge := ((Bool.and_eq_true _ _).mp hc).1; have hle := ((Bool.and_eq_true _ _).mp hc).2
      have hadd := aFx61Add_no_wrap acked p.2 hai hp2 (by dsimp [pktSumInt] at hs; alien_bounds)
      rcases ih rem (aFx61Add acked p.2) f hrest hrv (by rw [hadd]; omega) (by rw [hadd]; dsimp [pktSumInt] at hs; omega) (by simp at hf; omega) with ⟨ao, ro, hro, hao, hcons, heq⟩
      refine ⟨ao, ro, hro, hao, by rw [hcons, hadd]; dsimp [pktSumInt]; omega, ?_⟩
      unfold ack_credit_loop
      simp only [his_cons, his_rem, aGuardTy, aGuard, aIn61_aOfI64 hlo, aIn61_aOfI64 hhi, aIn61_aOfI64 hai, ite_true]
      simp only [aOfPkts, aOfList_cons, aOfPair, aNull, aCar, aCdr,
        aFxGe_aOfI64 _ _ hp1 hlo, aFxLe_aOfI64 _ _ hp1 hhi, hge, hle,
        aOfBool, aBool, aTruth, Bool.false_eq_true, ite_false, ite_true, aFxAdd_aOfI64 _ _ hai hp2]
      rw [show aOfList (aOfPair aOfI64 aOfI64) ps = aOfPkts ps from rfl, show aOfList (aOfPair aOfI64 aOfI64) rem = aOfPkts rem from rfl, heq]
      simp only [aIsPair, ite_true]; rfl
    · have hnot : (if aFx61Ge p.1 lo = true then aOfBool (aFx61Le p.1 hi) else AVal.nil) = AVal.nil := by
        cases hg : aFx61Ge p.1 lo
        · rfl
        · have hl : aFx61Le p.1 hi = false := by cases hl' : aFx61Le p.1 hi <;> simp_all
          simp [hl, aOfBool, aBool]
      rcases ih (p :: rem) acked f hrest ⟨hp1, hp2, hp2nn, hrv⟩ ha0 (by dsimp [pktSumInt] at hs ⊢; omega) (by simp at hf; omega) with ⟨ao, ro, hro, hao, hcons, heq⟩
      refine ⟨ao, ro, hro, hao, by rw [hcons]; dsimp [pktSumInt]; omega, ?_⟩
      unfold ack_credit_loop
      simp only [his_cons, his_rem, aGuardTy, aGuard, aIn61_aOfI64 hlo, aIn61_aOfI64 hhi, aIn61_aOfI64 hai, ite_true]
      simp only [aOfPkts, aOfList_cons, aOfPair, aNull, aCar, aCdr,
        aFxGe_aOfI64 _ _ hp1 hlo, aFxLe_aOfI64 _ _ hp1 hhi, aTruth_aOfBool, hnot, aCons]
      simp only [aTruth, Bool.false_eq_true, ite_false]
      rw [show aOfList (aOfPair aOfI64 aOfI64) ps = aOfPkts ps from rfl,
          show AVal.pair (AVal.pair (aOfI64 p.1) (aOfI64 p.2)) (aOfList (aOfPair aOfI64 aOfI64) rem) = aOfPkts (p :: rem) from rfl, heq]
      simp only [aIsPair, ite_true]; rfl

/-- NHT5: Extracted QUIC TX packet recording, summing, and ACK crediting satisfy exact byte
    conservation across both `AlienNative` and `AVal`: `acked + sum_pkts(rem) = sum_pkts(pkts)`. -/
theorem NHT5_extracted_quic_tx_pkt_sum_and_ack_credit_conservation [AValModel]
    (pkts : List (Int64 × Int64)) (pn nb lo hi : Int64) (fuel : Nat)
    (hv : pktValid pkts) (hpn : alienInFix61I64 pn) (hnb : alienInFix61I64 nb) (hnb0 : 0 <= nb.toInt)
    (hlo : alienInFix61I64 lo) (hhi : alienInFix61I64 hi) (hsum : nb.toInt + pktSumInt pkts < aFxHalf)
    (hf : fuel >= pkts.length + 2) :
    (os_net_quic_record_tx_pkt (aOfPkts pkts) (aOfI64 pn) (aOfI64 nb) = aOfPkts (AlienNative.os_net_quic_record_tx_pkt pkts pn nb) /\
     (AlienNative.os_net_quic_sum_pkts (AlienNative.os_net_quic_record_tx_pkt pkts pn nb)).toInt = nb.toInt + (AlienNative.os_net_quic_sum_pkts pkts).toInt /\
     os_net_quic_sum_pkts fuel (aOfPkts pkts) = aOfI64 (AlienNative.os_net_quic_sum_pkts pkts)) /\
    (∃ (ao : Int64) (ro : List (Int64 × Int64)),
      os_net_quic_ack_credit_pkts fuel (aOfPkts pkts) (aOfI64 lo) (aOfI64 hi) = AVal.pair (aOfI64 ao) (aOfPkts ro) /\
      ao.toInt + (AlienNative.os_net_quic_sum_pkts ro).toInt = (AlienNative.os_net_quic_sum_pkts pkts).toInt /\
      os_net_quic_sum_pkts (ro.length + 1) (aOfPkts ro) = aOfI64 (AlienNative.os_net_quic_sum_pkts ro)) := by
  have h0e : (Int64.ofInt 0).toInt = 0 := by decide
  have h0l : AVal.int 0 = aOfI64 (Int64.ofInt 0) := rfl
  have hs0 := nh_sum_pkts_exact pkts (Int64.ofInt 0) fuel hv (by omega) (by rw [h0e]; omega) (by omega)
  have hs1 := nh_sum_pkts_exact ((pn, nb) :: pkts) (Int64.ofInt 0) fuel ⟨hpn, hnb, hnb0, hv⟩ (by omega) (by rw [h0e]; dsimp [pktSumInt]; omega) (by simp; omega)
  refine ⟨⟨by have his : aIsList (aOfPkts pkts) = true := nh_aIsList_aOfList _ _
              unfold os_net_quic_record_tx_pkt AlienNative.os_net_quic_record_tx_pkt
              simp only [his, aGuardTy, aGuard, aIn61_aOfI64 hpn, aIn61_aOfI64 hnb, aCons, ite_true]
              simp only [aIsList, ite_true]; rfl,
    by simp only [AlienNative.os_net_quic_sum_pkts, AlienNative.os_net_quic_record_tx_pkt, hs1.1, hs0.1, h0e, pktSumInt]; omega, ?_⟩, ?_⟩
  · unfold os_net_quic_sum_pkts AlienNative.os_net_quic_sum_pkts
    have his : aIsList (aOfPkts pkts) = true := nh_aIsList_aOfList _ _
    simp only [his, aGuardTy, ite_true, h0l]
    rw [hs0.2]
    exact aRet61_aOfI64 (by have h1 := hs0.1; rw [h0e] at h1; have := nh_pktSumInt_nn hv; alien_bounds)
  · rcases nh_ack_credit_conserves pkts [] lo hi (Int64.ofInt 0) fuel hv trivial hlo hhi (by omega) (by rw [h0e]; dsimp [pktSumInt]; omega) (by omega) with ⟨ao, ro, hro, hao, hcons, heq⟩
    have hcons' : ao.toInt + pktSumInt ro = pktSumInt pkts := by dsimp [pktSumInt] at hcons; omega
    have hsr := nh_sum_pkts_exact ro (Int64.ofInt 0) (ro.length + 1) hro (by omega) (by rw [h0e]; omega) (Nat.le_refl _)
    refine ⟨ao, ro, ?_, by simp only [AlienNative.os_net_quic_sum_pkts, hsr.1, hs0.1, h0e]; omega, ?_⟩
    · unfold os_net_quic_ack_credit_pkts
      have his : aIsList (aOfPkts pkts) = true := nh_aIsList_aOfList _ _
      simp only [his, aGuardTy, aGuard, aIn61_aOfI64 hlo, aIn61_aOfI64 hhi, ite_true, h0l]
      rw [show AVal.nil = aOfPkts [] from rfl, heq]
      simp only [aIsPair, ite_true]
    · unfold os_net_quic_sum_pkts AlienNative.os_net_quic_sum_pkts
      have his : aIsList (aOfPkts ro) = true := nh_aIsList_aOfList _ _
      simp only [his, aGuardTy, ite_true, h0l]
      rw [hsr.2]
      exact aRet61_aOfI64 (by have h1 := hsr.1; rw [h0e] at h1; have := nh_pktSumInt_nn hro; unfold alienInFix61I64 alienInFix61 aFxHalf at *; omega)

/-- NHT6: Extracted `os_net_quic_replay_mark_fields` rejects negative `pn` as no-op, is
    monotone in `lpn` (`lpn' >= lpn /\ lpn' >= pn`) for `pn >= 0`, and sets bit 0 of the
    low limb (`nlo % 2 = 1`) on every fresh high-water packet `pn > lpn`. -/
theorem NHT6_extracted_quic_replay_mark_monotonic_and_bit0 [AValModel]
    (lpn lo hi pn : Int) (hlpn : alienInFix61 lpn) (hlo : alienInFix61 lo)
    (hhi : alienInFix61 hi) (hpn : alienInFix61 pn) :
    (pn < 0 -> os_net_quic_replay_mark_fields (AVal.int lpn) (AVal.int lo) (AVal.int hi) (AVal.int pn) =
      AVal.vec [AVal.int lpn, AVal.int lo, AVal.int hi]) /\
    (0 <= pn -> ∃ lpn' nlo nhi : Int,
      os_net_quic_replay_mark_fields (AVal.int lpn) (AVal.int lo) (AVal.int hi) (AVal.int pn) =
        AVal.vec [AVal.int lpn', AVal.int nlo, AVal.int nhi] /\
      lpn' >= lpn /\ lpn' >= pn /\ (pn > lpn -> lpn' = pn /\ nlo % 2 = 1)) := by
  have h0f : alienInFix61 0 := by alien_bounds
  have h1f : alienInFix61 1 := by alien_bounds
  have h32f : alienInFix61 32 := by alien_bounds
  have h64f : alienInFix61 64 := by alien_bounds
  have hmf : alienInFix61 4294967295 := by alien_bounds
  constructor
  · intro hneg; have hlt : decide (pn < 0) = true := by rw [decide_eq_true_eq]; exact hneg
    simp only [os_net_quic_replay_mark_fields, aGuard, aGuardTy, alien_in61_of_bounds hlpn, alien_in61_of_bounds hlo,
      alien_in61_of_bounds hhi, alien_in61_of_bounds hpn, aFxLt, alien_isFix_of_bounds hpn, alien_isFix_of_bounds h0f,
      Bool.and_self, hlt, aBool, aTruth, aIsVec, ite_true]
  · intro hnn; have hlt : decide (pn < 0) = false := by rw [decide_eq_false_iff_not]; omega
    unfold os_net_quic_replay_mark_fields
    simp only [aGuard, aGuardTy, alien_in61_of_bounds hlpn, alien_in61_of_bounds hlo, alien_in61_of_bounds hhi,
      alien_in61_of_bounds hpn, ite_true]
    have hpn_lt0 : aFxLt (AVal.int pn) (AVal.int 0) = AVal.nil := by
      simp only [aFxLt, alien_isFix_of_bounds hpn, alien_isFix_of_bounds h0f, Bool.and_self, ite_true, hlt, aBool, Bool.false_eq_true, ite_false]
    rw [hpn_lt0]; simp only [show aTruth AVal.nil = false from rfl, Bool.false_eq_true, ite_false]
    by_cases hlneg : lpn < 0
    · have hl : aFxLt (AVal.int lpn) (AVal.int 0) = aTrue := by
        simp only [aFxLt, alien_isFix_of_bounds hlpn, alien_isFix_of_bounds h0f, Bool.and_self, ite_true, decide_eq_true hlneg, aBool]
      rw [hl]; simp only [show aTruth aTrue = true from rfl, aIsVec, ite_true]
      exact ⟨pn, 1, 0, rfl, by omega, Int.le_refl _, fun _ => ⟨rfl, by decide⟩⟩
    · have hl : aFxLt (AVal.int lpn) (AVal.int 0) = AVal.nil := by
        simp only [aFxLt, alien_isFix_of_bounds hlpn, alien_isFix_of_bounds h0f, Bool.and_self, ite_true, decide_eq_false hlneg, aBool, Bool.false_eq_true, ite_false]
      rw [hl]; simp only [show aTruth AVal.nil = false from rfl, Bool.false_eq_true, ite_false]
      by_cases hgt : pn > lpn
      · have hg : aFxGt (AVal.int pn) (AVal.int lpn) = aTrue := by
          simp only [aFxGt, alien_isFix_of_bounds hpn, alien_isFix_of_bounds hlpn, Bool.and_self, ite_true, decide_eq_true hgt, aBool]
        have hsub_sh : aFxSub (AVal.int pn) (AVal.int lpn) = AVal.int (aFxSubInt pn lpn) := by
          simp only [aFxSub, alien_isFix_of_bounds hpn, alien_isFix_of_bounds hlpn, Bool.and_self, ite_true]
        rw [hg]; simp only [show aTruth aTrue = true from rfl, ite_true, hsub_sh, aIsVec]
        have hshf : alienInFix61 (aFxSubInt pn lpn) := nh_inFix_sub pn lpn
        have hnhi : ∃ nhi : Int, (if aTruth (aFxGe (AVal.int (aFxSubInt pn lpn)) (AVal.int 64)) then AVal.int 0
             else if aTruth (aFxGe (AVal.int (aFxSubInt pn lpn)) (AVal.int 32)) then aFxAnd (aFxShl (AVal.int lo) (aFxSub (AVal.int (aFxSubInt pn lpn)) (AVal.int 32))) (AVal.int 4294967295)
             else aFxAnd (aFxOr (aFxShl (AVal.int hi) (AVal.int (aFxSubInt pn lpn))) (aFxShr (AVal.int lo) (aFxSub (AVal.int 32) (AVal.int (aFxSubInt pn lpn))))) (AVal.int 4294967295)) = AVal.int nhi := by
          split
          · exact ⟨0, rfl⟩
          · split
            · have hf1 := nh_inFix_sub (aFxSubInt pn lpn) 32
              have hf2 := nh_inFix_shl lo (aFxSubInt (aFxSubInt pn lpn) 32)
              rw [show aFxSub (AVal.int (aFxSubInt pn lpn)) (AVal.int 32) = AVal.int (aFxSubInt (aFxSubInt pn lpn) 32) by simp only [aFxSub, alien_isFix_of_bounds hshf, alien_isFix_of_bounds h32f, Bool.and_self, ite_true],
                  show aFxShl (AVal.int lo) (AVal.int (aFxSubInt (aFxSubInt pn lpn) 32)) = AVal.int (aFxShlInt lo (aFxSubInt (aFxSubInt pn lpn) 32)) by simp only [aFxShl, alien_isFix_of_bounds hlo, alien_isFix_of_bounds hf1, Bool.and_self, ite_true],
                  show aFxAnd (AVal.int (aFxShlInt lo (aFxSubInt (aFxSubInt pn lpn) 32))) (AVal.int 4294967295) = AVal.int (aFxAndInt (aFxShlInt lo (aFxSubInt (aFxSubInt pn lpn) 32)) 4294967295) by simp only [aFxAnd, alien_isFix_of_bounds hf2, alien_isFix_of_bounds hmf, Bool.and_self, ite_true]]
              exact ⟨_, rfl⟩
            · have hf1 := nh_inFix_sub 32 (aFxSubInt pn lpn)
              have hf2 := nh_inFix_shl hi (aFxSubInt pn lpn)
              have hf3 := nh_inFix_shr lo (aFxSubInt 32 (aFxSubInt pn lpn))
              have hf4 := nh_inFix_or (aFxShlInt hi (aFxSubInt pn lpn)) (aFxShrInt lo (aFxSubInt 32 (aFxSubInt pn lpn)))
              rw [show aFxSub (AVal.int 32) (AVal.int (aFxSubInt pn lpn)) = AVal.int (aFxSubInt 32 (aFxSubInt pn lpn)) by simp only [aFxSub, alien_isFix_of_bounds h32f, alien_isFix_of_bounds hshf, Bool.and_self, ite_true],
                  show aFxShl (AVal.int hi) (AVal.int (aFxSubInt pn lpn)) = AVal.int (aFxShlInt hi (aFxSubInt pn lpn)) by simp only [aFxShl, alien_isFix_of_bounds hhi, alien_isFix_of_bounds hshf, Bool.and_self, ite_true],
                  show aFxShr (AVal.int lo) (AVal.int (aFxSubInt 32 (aFxSubInt pn lpn))) = AVal.int (aFxShrInt lo (aFxSubInt 32 (aFxSubInt pn lpn))) by simp only [aFxShr, alien_isFix_of_bounds hlo, alien_isFix_of_bounds hf1, Bool.and_self, ite_true],
                  show aFxOr (AVal.int (aFxShlInt hi (aFxSubInt pn lpn))) (AVal.int (aFxShrInt lo (aFxSubInt 32 (aFxSubInt pn lpn)))) = AVal.int (aFxOrInt (aFxShlInt hi (aFxSubInt pn lpn)) (aFxShrInt lo (aFxSubInt 32 (aFxSubInt pn lpn)))) by simp only [aFxOr, alien_isFix_of_bounds hf2, alien_isFix_of_bounds hf3, Bool.and_self, ite_true],
                  show aFxAnd (AVal.int (aFxOrInt (aFxShlInt hi (aFxSubInt pn lpn)) (aFxShrInt lo (aFxSubInt 32 (aFxSubInt pn lpn))))) (AVal.int 4294967295) = AVal.int (aFxAndInt (aFxOrInt (aFxShlInt hi (aFxSubInt pn lpn)) (aFxShrInt lo (aFxSubInt 32 (aFxSubInt pn lpn)))) 4294967295) by simp only [aFxAnd, alien_isFix_of_bounds hf4, alien_isFix_of_bounds hmf, Bool.and_self, ite_true]]
              exact ⟨_, rfl⟩
        rcases hnhi with ⟨nhi, hnhi_eq⟩
        rw [hnhi_eq]
        simp only [aFxGe, alien_isFix_of_bounds hshf, alien_isFix_of_bounds h32f, Bool.and_self, ite_true]
        by_cases h32 : aFxSubInt pn lpn >= 32
        · have ht : decide (aFxSubInt pn lpn >= 32) = true := decide_eq_true h32
          simp only [ht, aBool, aTruth, ite_true]; exact ⟨pn, 1, nhi, rfl, by omega, Int.le_refl _, fun _ => ⟨rfl, by decide⟩⟩
        · have hf : decide (aFxSubInt pn lpn >= 32) = false := decide_eq_false h32
          have hf1 := nh_inFix_shl lo (aFxSubInt pn lpn)
          have hf2 := nh_inFix_or (aFxShlInt lo (aFxSubInt pn lpn)) 1
          simp only [hf, aBool, aTruth, Bool.false_eq_true, ite_false]
          rw [show aFxShl (AVal.int lo) (AVal.int (aFxSubInt pn lpn)) = AVal.int (aFxShlInt lo (aFxSubInt pn lpn)) by simp only [aFxShl, alien_isFix_of_bounds hlo, alien_isFix_of_bounds hshf, Bool.and_self, ite_true],
              show aFxOr (AVal.int (aFxShlInt lo (aFxSubInt pn lpn))) (AVal.int 1) = AVal.int (aFxOrInt (aFxShlInt lo (aFxSubInt pn lpn)) 1) by simp only [aFxOr, alien_isFix_of_bounds hf1, alien_isFix_of_bounds h1f, Bool.and_self, ite_true],
              show aFxAnd (AVal.int (aFxOrInt (aFxShlInt lo (aFxSubInt pn lpn)) 1)) (AVal.int 4294967295) = AVal.int (aFxAndInt (aFxOrInt (aFxShlInt lo (aFxSubInt pn lpn)) 1) 4294967295) by simp only [aFxAnd, alien_isFix_of_bounds hf2, alien_isFix_of_bounds hmf, Bool.and_self, ite_true]]
          exact ⟨pn, _, nhi, rfl, by omega, Int.le_refl _, fun _ => ⟨rfl, nh_aFxAnd_u32_odd _⟩⟩
      · have hg : aFxGt (AVal.int pn) (AVal.int lpn) = AVal.nil := by
          simp only [aFxGt, alien_isFix_of_bounds hpn, alien_isFix_of_bounds hlpn, Bool.and_self, ite_true, decide_eq_false hgt, aBool, Bool.false_eq_true, ite_false]
        have hsub_d : aFxSub (AVal.int lpn) (AVal.int pn) = AVal.int (aFxSubInt lpn pn) := by
          simp only [aFxSub, alien_isFix_of_bounds hlpn, alien_isFix_of_bounds hpn, Bool.and_self, ite_true]
        rw [hg]; simp only [show aTruth AVal.nil = false from rfl, Bool.false_eq_true, ite_false, hsub_d, aIsVec, ite_true]
        have hdf : alienInFix61 (aFxSubInt lpn pn) := nh_inFix_sub lpn pn
        have hnlo : ∃ nlo : Int, (if aTruth (aFxLt (AVal.int (aFxSubInt lpn pn)) (AVal.int 32)) then aFxOr (AVal.int lo) (aFxShl (AVal.int 1) (AVal.int (aFxSubInt lpn pn))) else AVal.int lo) = AVal.int nlo := by
          split
          · have hf1 := nh_inFix_shl 1 (aFxSubInt lpn pn)
            rw [show aFxShl (AVal.int 1) (AVal.int (aFxSubInt lpn pn)) = AVal.int (aFxShlInt 1 (aFxSubInt lpn pn)) by simp only [aFxShl, alien_isFix_of_bounds h1f, alien_isFix_of_bounds hdf, Bool.and_self, ite_true],
                show aFxOr (AVal.int lo) (AVal.int (aFxShlInt 1 (aFxSubInt lpn pn))) = AVal.int (aFxOrInt lo (aFxShlInt 1 (aFxSubInt lpn pn))) by simp only [aFxOr, alien_isFix_of_bounds hlo, alien_isFix_of_bounds hf1, Bool.and_self, ite_true]]
            exact ⟨_, rfl⟩
          · exact ⟨lo, rfl⟩
        have hnhi : ∃ nhi : Int, (if aTruth (if aTruth (aFxGe (AVal.int (aFxSubInt lpn pn)) (AVal.int 32)) then aFxLt (AVal.int (aFxSubInt lpn pn)) (AVal.int 64) else AVal.nil) then aFxOr (AVal.int hi) (aFxShl (AVal.int 1) (aFxSub (AVal.int (aFxSubInt lpn pn)) (AVal.int 32))) else AVal.int hi) = AVal.int nhi := by
          split
          · split
            · have hf1 := nh_inFix_sub (aFxSubInt lpn pn) 32
              have hf2 := nh_inFix_shl 1 (aFxSubInt (aFxSubInt lpn pn) 32)
              rw [show aFxSub (AVal.int (aFxSubInt lpn pn)) (AVal.int 32) = AVal.int (aFxSubInt (aFxSubInt lpn pn) 32) by simp only [aFxSub, alien_isFix_of_bounds hdf, alien_isFix_of_bounds h32f, Bool.and_self, ite_true],
                  show aFxShl (AVal.int 1) (AVal.int (aFxSubInt (aFxSubInt lpn pn) 32)) = AVal.int (aFxShlInt 1 (aFxSubInt (aFxSubInt lpn pn) 32)) by simp only [aFxShl, alien_isFix_of_bounds h1f, alien_isFix_of_bounds hf1, Bool.and_self, ite_true],
                  show aFxOr (AVal.int hi) (AVal.int (aFxShlInt 1 (aFxSubInt (aFxSubInt lpn pn) 32))) = AVal.int (aFxOrInt hi (aFxShlInt 1 (aFxSubInt (aFxSubInt lpn pn) 32))) by simp only [aFxOr, alien_isFix_of_bounds hhi, alien_isFix_of_bounds hf2, Bool.and_self, ite_true]]
              exact ⟨_, rfl⟩
            · exact ⟨hi, rfl⟩
          · exact ⟨hi, rfl⟩
        rcases hnlo with ⟨nlo, hnlo_eq⟩; rcases hnhi with ⟨nhi, hnhi_eq⟩
        rw [hnlo_eq, hnhi_eq]
        exact ⟨lpn, nlo, nhi, rfl, Int.le_refl _, by omega, fun h => absurd h hgt⟩

/-! ## Section 4: HTTP/2 HPACK Dynamic Table Clamping & Bounded Eviction (NHT7-NHT8) -/

/-- NHT7: Extracted `os_net_h2_hpack_dyn_new` agrees between `AlienNative` and `AVal`, creates an
    empty table (`entries = []`, `size = 0`), and clamps `max_size` strictly to `[0, 4096]`. -/
theorem NHT7_extracted_h2_hpack_dyn_new_clamped [AValModel] (maxSize : Int64) (hm : alienInFix61I64 maxSize) :
    let tbl := AlienNative.os_net_h2_hpack_dyn_new maxSize
    os_net_h2_hpack_dyn_new (aOfI64 maxSize) = AlienNative.aOf_H2dyntable tbl /\
    tbl.entries = [] /\ tbl.size.toInt = 0 /\ 0 <= tbl.max_size.toInt /\
    tbl.max_size.toInt <= Int.ofNat OsNetHardeningSafety.H2_MAX_HEADER_TABLE_SIZE := by
  have h0b : alienInFix61I64 (Int64.ofInt 0) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h4b : alienInFix61I64 (Int64.ofInt 4096) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h0e : (Int64.ofInt 0).toInt = 0 := by decide
  have h4e : (Int64.ofInt 4096).toInt = 4096 := by decide
  have hms_b : 0 <= (AlienNative.os_net_h2_hpack_dyn_new maxSize).max_size.toInt /\
      (AlienNative.os_net_h2_hpack_dyn_new maxSize).max_size.toInt <= 4096 := by
    unfold AlienNative.os_net_h2_hpack_dyn_new; simp only [aFx61Lt, aFx61Gt, h0e, h4e, decide_eq_true_eq]
    split; · rw [h0e]; omega
    · split; · rw [h4e]; omega
      · rw [Int64.ofInt_toInt]; omega
  refine ⟨?_, rfl, h0e, hms_b.1, hms_b.2⟩
  unfold os_net_h2_hpack_dyn_new AlienNative.os_net_h2_hpack_dyn_new AlienNative.aOf_H2dyntable
  have h0l : AVal.int 0 = aOfI64 (Int64.ofInt 0) := rfl; have h4l : AVal.int 4096 = aOfI64 (Int64.ofInt 4096) := rfl
  simp only [aIn61_aOfI64 hm, aGuard, ite_true, h0l, h4l, aFxLt_aOfI64 _ _ hm h0b, aFxGt_aOfI64 _ _ hm h4b, aTruth_aOfBool]
  split
  · simp only [make_h2dyntable, aIn61_aOfI64 h0b, aGuard, aGuardTy, aOfList_nil, ite_true]; rfl
  · split
    · simp only [make_h2dyntable, aIn61_aOfI64 h0b, aIn61_aOfI64 h4b, aGuard, aGuardTy, aOfList_nil, ite_true]; rfl
    · simp only [make_h2dyntable, aIn61_aOfI64 h0b, aIn61_aOfI64 hm, aGuard, aGuardTy, aOfList_nil, Int64.ofInt_toInt, ite_true]; rfl

def hpackEntrySz (e : Array UInt8 × Array UInt8) : Nat := OsNetHardeningSafety.hpackEntrySize e.1.size e.2.size
def hpackEntriesSizes (es : List (Array UInt8 × Array UInt8)) : List Nat := es.map hpackEntrySz
def aOfH2Entries (es : List (Array UInt8 × Array UInt8)) : AVal := aOfList (aOfPair aOfStr aOfStr) es

private theorem nh_hpack_esz_exact [AValModel] (nm vl : Array UInt8)
    (hsum : nm.size + vl.size + 32 < 1152921504606846976) :
    (AlienNative.hpack_entry_size nm vl).toInt = Int.ofNat (OsNetHardeningSafety.hpackEntrySize nm.size vl.size) /\
    hpack_entry_size (aOfStr nm) (aOfStr vl) = aOfI64 (AlienNative.hpack_entry_size nm vl) := by
  have hnm := nh_inFix61I64 (nh_inFix61_ofNat (n := nm.size) (by omega)).1 (nh_inFix61_ofNat (n := nm.size) (by omega)).2
  have hvl := nh_inFix61I64 (nh_inFix61_ofNat (n := vl.size) (by omega)).1 (nh_inFix61_ofNat (n := vl.size) (by omega)).2
  have h32 : alienInFix61I64 (Int64.ofInt 32) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have hnme := nh_i64_toInt (nh_inFix61_ofNat (n := nm.size) (by omega)).1 (nh_inFix61_ofNat (n := nm.size) (by omega)).2
  have hvle := nh_i64_toInt (nh_inFix61_ofNat (n := vl.size) (by omega)).1 (nh_inFix61_ofNat (n := vl.size) (by omega)).2
  have h32e : (Int64.ofInt 32).toInt = 32 := by decide
  have ha1 : (aFx61Add (Int64.ofInt (Int.ofNat nm.size)) (Int64.ofInt (Int.ofNat vl.size))).toInt = Int.ofNat (nm.size + vl.size) := by
    rw [aFx61Add_no_wrap _ _ hnm hvl (by rw [hnme, hvle]; alien_bounds), hnme, hvle, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  have ha2 : (AlienNative.hpack_entry_size nm vl).toInt = Int.ofNat (OsNetHardeningSafety.hpackEntrySize nm.size vl.size) := by
    unfold AlienNative.hpack_entry_size OsNetHardeningSafety.hpackEntrySize
    rw [aFx61Add_no_wrap _ _ (aFx61Add_inFix61 _ _) h32 (by rw [ha1, h32e]; alien_bounds), ha1, h32e, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  refine ⟨ha2, ?_⟩
  unfold hpack_entry_size AlienNative.hpack_entry_size
  have hnml : AVal.int (Int.ofNat nm.size) = aOfI64 (Int64.ofInt (Int.ofNat nm.size)) := by rw [aOfI64, hnme]
  have hvll : AVal.int (Int.ofNat vl.size) = aOfI64 (Int64.ofInt (Int.ofNat vl.size)) := by rw [aOfI64, hvle]
  have h32l : AVal.int 32 = aOfI64 (Int64.ofInt 32) := rfl
  simp only [aOfStr, aIsStr, aGuardTy, ite_true, aLen, Array.length_toList, hnml, hvll, h32l,
    aFxAdd_aOfI64 _ _ hnm hvl, aFxAdd_aOfI64 _ _ (aFx61Add_inFix61 _ _) h32, aRet61_aOfI64 (aFx61Add_inFix61 _ _)]

private theorem nh_dynTotalSize_rev (es : List Nat) : OsNetHardeningSafety.dynTotalSize es.reverse = OsNetHardeningSafety.dynTotalSize es := by
  have h : ∀ xs ys, OsNetHardeningSafety.dynTotalSize (xs.reverseAux ys) = OsNetHardeningSafety.dynTotalSize xs + OsNetHardeningSafety.dynTotalSize ys := by
    intro xs; induction xs with
    | nil => intro ys; simp only [List.reverseAux, OsNetHardeningSafety.dynTotalSize, Nat.zero_add]
    | cons _ _ ih => intro ys; simp only [List.reverseAux, ih, OsNetHardeningSafety.dynTotalSize]; omega
  rw [List.reverse, h, OsNetHardeningSafety.dynTotalSize, Nat.add_zero]

private theorem nh_dyn_evict_rev_exact [AValModel] (rev : List (Array UInt8 × Array UInt8)) (budget fuel : Nat)
    (hsz : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rev) <= 4096) (hb : budget <= 4096) (hf : fuel >= rev.length + 1) :
    ∃ rem : List (Array UInt8 × Array UInt8),
      OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem) <= budget /\
      hpackEntriesSizes rem = OsNetHardeningSafety.dynEvictOldest (hpackEntriesSizes rev.reverse) budget /\
      dyn_evict_rev fuel (aOfH2Entries rev) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rev)))) (AVal.int (Int.ofNat budget)) =
        AVal.pair (aOfH2Entries rem) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem)))) := by
  induction rev generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ =>
    have hb_f := nh_inFix61_ofNat (n := budget) (by omega)
    have h0_f := nh_inFix61_ofNat (n := 0) (by omega)
    have h0le : decide (Int.ofNat 0 <= Int.ofNat budget) = true := by
      rw [decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    refine ⟨[], by simp [hpackEntriesSizes, OsNetHardeningSafety.dynTotalSize], ?_, ?_⟩
    · unfold OsNetHardeningSafety.dynEvictOldest
      simp only [hpackEntriesSizes, List.reverse_nil, List.map_nil, OsNetHardeningSafety.dynTotalSize, Nat.zero_le, ite_true]
    · unfold dyn_evict_rev
      have h0l : aIsList (aOfH2Entries []) = true := rfl
      have hsz0 : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes []) = 0 := rfl
      have hle0 : aFxLe (AVal.int (Int.ofNat 0)) (AVal.int (Int.ofNat budget)) = aTrue := by
        simp only [aFxLe, alien_isFix_of_bounds h0_f, alien_isFix_of_bounds hb_f, Bool.and_self, ite_true, h0le, aBool]
      rw [h0l, alien_aGuardTy_true, hsz0, alien_in61_of_bounds h0_f, alien_in61_of_bounds hb_f,
          alien_aGuard_true, alien_aGuard_true]
      dsimp only
      rw [hle0, nh_ite_aTrue, nh_ite_aTrue, show aReverse (aOfH2Entries []) = aOfH2Entries [] from rfl,
          aCons, show aIsPair _ = true from rfl, alien_aGuardTy_true]
  | cons old rrest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
    have hsz_eq : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest)) =
        hpackEntrySz old + OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rrest) := rfl
    have hsz_rev : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest).reverse) =
        OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest)) := by
      simp only [hpackEntriesSizes, List.map_reverse, nh_dynTotalSize_rev]
    have hsz_f := nh_inFix61_ofNat (n := OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest))) (by omega)
    have hb_f := nh_inFix61_ofNat (n := budget) (by omega)
    by_cases hle : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest)) <= budget
    · refine ⟨(old :: rrest).reverse, by rw [hsz_rev]; exact hle, ?_, ?_⟩
      · unfold OsNetHardeningSafety.dynEvictOldest; rw [hsz_rev]; simp only [hle, ite_true]
      · have hle_t : aFxLe (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest))))) (AVal.int (Int.ofNat budget)) = aTrue := by
          have hld : decide (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest))) <= Int.ofNat budget) = true := by
            rw [decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [aFxLe, alien_isFix_of_bounds hsz_f, alien_isFix_of_bounds hb_f, Bool.and_self, ite_true, hld, aBool]
        have his : aIsList (aOfH2Entries (old :: rrest)) = true := rfl
        unfold dyn_evict_rev
        rw [his, alien_aGuardTy_true, alien_in61_of_bounds hsz_f, alien_in61_of_bounds hb_f,
            alien_aGuard_true, alien_aGuard_true]
        dsimp only
        rw [hle_t, nh_ite_aTrue, nh_ite_aTrue,
            show aReverse (aOfH2Entries (old :: rrest)) = aOfH2Entries (old :: rrest).reverse from nh_aOfList_reverse _ _,
            hsz_rev, aCons, show aIsPair _ = true from rfl, alien_aGuardTy_true]
    · rcases ih f (by omega) (by simp at hf; omega) with ⟨rem, hrl, hrm, hre⟩
      refine ⟨rem, hrl, ?_, ?_⟩
      · rw [hrm]; conv => rhs; unfold OsNetHardeningSafety.dynEvictOldest
        rw [hsz_rev]; simp only [hle, ite_false]
        split
        · rename_i hrev
          have h1 : (hpackEntriesSizes (old :: rrest).reverse).reverse = hpackEntrySz old :: hpackEntriesSizes rrest := by
            simp only [hpackEntriesSizes, List.map_reverse, List.reverse_reverse, List.map_cons]
          rw [h1] at hrev; cases hrev
        · rename_i _ rr hrev
          have h1 : (hpackEntriesSizes (old :: rrest).reverse).reverse = hpackEntrySz old :: hpackEntriesSizes rrest := by
            simp only [hpackEntriesSizes, List.map_reverse, List.reverse_reverse, List.map_cons]
          rw [h1] at hrev; injection hrev with _ hrr
          rw [<- hrr]; simp only [hpackEntriesSizes, List.map_reverse]
      · have hle_f : aFxLe (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest))))) (AVal.int (Int.ofNat budget)) = AVal.nil := by
          have hld : decide (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest))) <= Int.ofNat budget) = false := by
            rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [aFxLe, alien_isFix_of_bounds hsz_f, alien_isFix_of_bounds hb_f, Bool.and_self, ite_true, hld, aBool, Bool.false_eq_true, ite_false]
        have hesz_lt : old.1.size + old.2.size + 32 < 1152921504606846976 := by dsimp [hpackEntrySz, OsNetHardeningSafety.hpackEntrySize] at hsz_eq; omega
        have hesz_f := nh_inFix61_ofNat (n := OsNetHardeningSafety.hpackEntrySize old.1.size old.2.size) hesz_lt
        have hesz := nh_hpack_esz_exact old.1 old.2 hesz_lt
        have hsub : aFxSub (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest)))))
            (aOfI64 (AlienNative.hpack_entry_size old.1 old.2)) =
            AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rrest))) := by
          rw [aOfI64, hesz.1]
          simp only [aFxSub, alien_isFix_of_bounds hsz_f, alien_isFix_of_bounds hesz_f, Bool.and_self, ite_true,
            aFxSubInt, aFxWrap_of_bounds hsz_f.1 hsz_f.2, aFxWrap_of_bounds hesz_f.1 hesz_f.2]
          rw [show Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes (old :: rrest))) -
              Int.ofNat (OsNetHardeningSafety.hpackEntrySize old.1.size old.2.size) =
              Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rrest)) by
            dsimp [hpackEntrySz] at hsz_eq; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega,
            alien_fxWrap_ofNat (by omega)]
        have his : aIsList (aOfH2Entries (old :: rrest)) = true := rfl
        have hnull_f : aNull (aOfH2Entries (old :: rrest)) = AVal.nil := rfl
        have hcar_e : aCar (aOfH2Entries (old :: rrest)) = AVal.pair (aOfStr old.1) (aOfStr old.2) := rfl
        have hcdr_e : aCdr (aOfH2Entries (old :: rrest)) = aOfH2Entries rrest := rfl
        have hcar1 : aCar (AVal.pair (aOfStr old.1) (aOfStr old.2)) = aOfStr old.1 := rfl
        have hcdr1 : aCdr (AVal.pair (aOfStr old.1) (aOfStr old.2)) = aOfStr old.2 := rfl
        conv => lhs; unfold dyn_evict_rev
        rw [his, alien_aGuardTy_true, alien_in61_of_bounds hsz_f, alien_in61_of_bounds hb_f,
            alien_aGuard_true, alien_aGuard_true]
        dsimp only
        rw [hle_f, nh_ite_aNil, hnull_f, nh_ite_aNil,
            hcar_e, hcdr_e, hcar1, hcdr1, hesz.2, hsub, hre,
            show aIsPair _ = true from rfl, alien_aGuardTy_true]

/-- NHT8: Extracted `os_net_h2_hpack_dyn_insert` preserves `size' <= max_size <= 4096`,
    empties the table on oversized entries (`esz > max_size`), and matches
    `OsNetHardeningSafety.dynInsert` (the insertion branch of `NH12_h2_hpack_reset_sync_preserves_dyn_cap`;
    `dynResize` is outside this extracted slice). -/
theorem NHT8_extracted_h2_hpack_dyn_insert_bounded_and_nh12_insert_bridge [AValModel]
    (es : List (Array UInt8 × Array UInt8)) (maxSize : Nat) (name val : Array UInt8) (fuel : Nat)
    (hsz_le : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es) <= maxSize)
    (hms_le : maxSize <= OsNetHardeningSafety.H2_MAX_HEADER_TABLE_SIZE)
    (hesz_lt : name.size + val.size + 32 < 1152921504606846976) (hf : fuel >= es.length + 1) :
    let sz := OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)
    let tblAVal := make_h2dyntable (aOfH2Entries es) (AVal.int (Int.ofNat sz)) (AVal.int (Int.ofNat maxSize))
    let esz := OsNetHardeningSafety.hpackEntrySize name.size val.size
    let modelOut := OsNetHardeningSafety.dynInsert ⟨hpackEntriesSizes es, maxSize⟩ esz
    ∃ es' : List (Array UInt8 × Array UInt8),
      os_net_h2_hpack_dyn_insert fuel tblAVal (aOfStr name) (aOfStr val) =
        make_h2dyntable (aOfH2Entries es') (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es')))) (AVal.int (Int.ofNat maxSize)) /\
      hpackEntriesSizes es' = modelOut.entries /\
      OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es') <= maxSize /\
      maxSize <= OsNetHardeningSafety.H2_MAX_HEADER_TABLE_SIZE /\ (esz > maxSize -> es' = []) := by
  have hms4096 : maxSize <= 4096 := hms_le
  have hsz4096 : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es) <= 4096 := Nat.le_trans hsz_le hms4096
  have hsz_f := nh_inFix61_ofNat (n := OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)) (by omega)
  have hms_f := nh_inFix61_ofNat (n := maxSize) (by omega)
  have hesz_f := nh_inFix61_ofNat (n := OsNetHardeningSafety.hpackEntrySize name.size val.size) hesz_lt
  have hesz_ex := nh_hpack_esz_exact name val hesz_lt
  have his_es : aIsList (aOfH2Entries es) = true := nh_aIsList_aOfList _ _
  have htbl : make_h2dyntable (aOfH2Entries es) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)))) (AVal.int (Int.ofNat maxSize)) =
      AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)] := by
    simp only [make_h2dyntable, his_es, aGuardTy, alien_in61_of_bounds hsz_f, alien_in61_of_bounds hms_f, aGuard, ite_true]
  have hbox_tbl : aIsBoxedStruct "__struct_h2dyntable" 3 (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) = true := rfl
  have hms_get : h2dyntable_max_size (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) = AVal.int (Int.ofNat maxSize) := by
    unfold h2dyntable_max_size; simp only [hbox_tbl, aGuardTy, ite_true]
    rw [show aVecRef (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) (AVal.int 3) = AVal.int (Int.ofNat maxSize) from rfl]
    exact alien_ret61_of_bounds hms_f
  have hsz_get : h2dyntable_size (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) = AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))) := by
    unfold h2dyntable_size; simp only [hbox_tbl, aGuardTy, ite_true]
    rw [show aVecRef (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) (AVal.int 2) = AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))) from rfl]
    exact alien_ret61_of_bounds hsz_f
  have hen_get : h2dyntable_entries (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) = aOfH2Entries es := by
    unfold h2dyntable_entries; simp only [hbox_tbl, aGuardTy, ite_true]
    rw [show aVecRef (AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries es, AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))), AVal.int (Int.ofNat maxSize)]) (AVal.int 1) = aOfH2Entries es from by cases es <;> rfl, his_es]; rfl
  have hsn : aIsStr (aOfStr name) = true := rfl
  have hsv : aIsStr (aOfStr val) = true := rfl
  by_cases hov : OsNetHardeningSafety.hpackEntrySize name.size val.size > maxSize
  · have hmod_ov : (OsNetHardeningSafety.dynInsert ⟨hpackEntriesSizes es, maxSize⟩ (OsNetHardeningSafety.hpackEntrySize name.size val.size)).entries = [] := by
      unfold OsNetHardeningSafety.dynInsert; simp only [hov, ite_true]
    refine ⟨[], ?_, by rw [hmod_ov]; rfl, Nat.zero_le _, hms_le, fun _ => rfl⟩
    have hgt_t : aFxGt (AVal.int (Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size))) (AVal.int (Int.ofNat maxSize)) = aTrue := by
      have hgt : decide (Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size) > Int.ofNat maxSize) = true := by
        rw [decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      simp only [aFxGt, alien_isFix_of_bounds hesz_f, alien_isFix_of_bounds hms_f, Bool.and_self, ite_true, hgt, aBool]
    unfold os_net_h2_hpack_dyn_insert
    rw [htbl, hbox_tbl, hsn, hsv, alien_aGuardTy_true, alien_aGuardTy_true, alien_aGuardTy_true,
        hms_get, hesz_ex.2, aOfI64, hesz_ex.1]
    dsimp only
    rw [hgt_t, nh_ite_aTrue]
    have hmk0 : make_h2dyntable AVal.nil (AVal.int 0) (AVal.int (Int.ofNat maxSize)) =
        AVal.vec [AVal.sym "__struct_h2dyntable", AVal.nil, AVal.int 0, AVal.int (Int.ofNat maxSize)] := by
      unfold make_h2dyntable
      rw [show aIsList AVal.nil = true from rfl, alien_aGuardTy_true,
          alien_in61_of_bounds (by alien_bounds : alienInFix61 0), alien_in61_of_bounds hms_f,
          alien_aGuard_true, alien_aGuard_true]
    rw [show aOfH2Entries [] = AVal.nil from rfl,
        show Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes [])) = 0 from rfl,
        hmk0, show aIsBoxedStruct "__struct_h2dyntable" 3 _ = true from rfl, alien_aGuardTy_true]
  · have hb_f := nh_inFix61_ofNat (n := maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size) (by omega)
    have hev_ex : ∃ rem : List (Array UInt8 × Array UInt8),
        OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem) <= maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size /\
        hpackEntriesSizes rem = OsNetHardeningSafety.dynEvictOldest (hpackEntriesSizes es) (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size) /\
        dyn_evict fuel (aOfH2Entries es) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))))
          (AVal.int (Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size))) =
          AVal.pair (aOfH2Entries rem) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem)))) := by
      by_cases hszb : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es) <= maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size
      · refine ⟨es, hszb, by unfold OsNetHardeningSafety.dynEvictOldest; simp only [hszb, ite_true], ?_⟩
        have hle_t : aFxLe (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))))
            (AVal.int (Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size))) = aTrue := by
          have hd : decide (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)) <= Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size)) = true := by
            rw [decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [aFxLe, alien_isFix_of_bounds hsz_f, alien_isFix_of_bounds hb_f, Bool.and_self, ite_true, hd, aBool]
        unfold dyn_evict
        rw [his_es, alien_aGuardTy_true, alien_in61_of_bounds hsz_f, alien_in61_of_bounds hb_f,
            alien_aGuard_true, alien_aGuard_true]
        dsimp only
        rw [hle_t, nh_ite_aTrue, show aCons (aOfH2Entries es) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)))) =
            AVal.pair (aOfH2Entries es) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)))) from rfl,
            show aIsPair (AVal.pair (aOfH2Entries es) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))))) = true from rfl,
            alien_aGuardTy_true]
      · have hsz_r : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es.reverse) = OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es) := by
          simp only [hpackEntriesSizes, List.map_reverse, nh_dynTotalSize_rev]
        rcases nh_dyn_evict_rev_exact es.reverse (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size) fuel
          (by rw [hsz_r]; exact hsz4096) (by omega) (by simp; exact hf) with ⟨rem, hrl, hrm, hre⟩
        refine ⟨rem, hrl, by simpa [List.reverse_reverse] using hrm, ?_⟩
        have hle_f : aFxLe (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es))))
            (AVal.int (Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size))) = AVal.nil := by
          have hd : decide (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes es)) <= Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size)) = false := by
            rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [aFxLe, alien_isFix_of_bounds hsz_f, alien_isFix_of_bounds hb_f, Bool.and_self, ite_true, hd, aBool, Bool.false_eq_true, ite_false]
        unfold dyn_evict
        rw [his_es, alien_aGuardTy_true, alien_in61_of_bounds hsz_f, alien_in61_of_bounds hb_f,
            alien_aGuard_true, alien_aGuard_true]
        dsimp only
        rw [hle_f, nh_ite_aNil,
            show aReverse (aOfH2Entries es) = aOfH2Entries es.reverse from nh_aOfList_reverse _ _, <- hsz_r, hre,
            show aIsPair (AVal.pair (aOfH2Entries rem) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem))))) = true from rfl,
            alien_aGuardTy_true]
    rcases hev_ex with ⟨rem, hrl, hrm', hev⟩
    have hsz_new_le : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem)) <= maxSize := by
      have h1 : OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem)) =
          OsNetHardeningSafety.hpackEntrySize name.size val.size + OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem) := rfl
      omega
    have hsz_rem_f := nh_inFix61_ofNat (n := OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem)) (by omega)
    have hsz_new_f := nh_inFix61_ofNat (n := OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem))) (by omega)
    have hmod_ok : hpackEntriesSizes ((name, val) :: rem) = (OsNetHardeningSafety.dynInsert ⟨hpackEntriesSizes es, maxSize⟩ (OsNetHardeningSafety.hpackEntrySize name.size val.size)).entries := by
      unfold OsNetHardeningSafety.dynInsert; simp only [hov, ite_false]
      show OsNetHardeningSafety.hpackEntrySize name.size val.size :: hpackEntriesSizes rem = _
      rw [hrm']
    refine ⟨(name, val) :: rem, ?_, hmod_ok, hsz_new_le, hms_le, fun h => absurd h hov⟩
    have hgt_f : aFxGt (AVal.int (Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size))) (AVal.int (Int.ofNat maxSize)) = AVal.nil := by
      have hgt : decide (Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size) > Int.ofNat maxSize) = false := by
        rw [decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      simp only [aFxGt, alien_isFix_of_bounds hesz_f, alien_isFix_of_bounds hms_f, Bool.and_self, ite_true, hgt, aBool, Bool.false_eq_true, ite_false]
    have hsub : aFxSub (AVal.int (Int.ofNat maxSize)) (AVal.int (Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size))) =
        AVal.int (Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size)) := by
      simp only [aFxSub, alien_isFix_of_bounds hms_f, alien_isFix_of_bounds hesz_f, Bool.and_self, ite_true,
        aFxSubInt, aFxWrap_of_bounds hms_f.1 hms_f.2, aFxWrap_of_bounds hesz_f.1 hesz_f.2]
      rw [show Int.ofNat maxSize - Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size) =
          Int.ofNat (maxSize - OsNetHardeningSafety.hpackEntrySize name.size val.size) by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega, aFxWrap_of_bounds hb_f.1 hb_f.2]
    have hadd : aFxAdd (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem))))
        (AVal.int (Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size))) =
        AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem)))) := by
      simp only [aFxAdd, alien_isFix_of_bounds hsz_rem_f, alien_isFix_of_bounds hesz_f, Bool.and_self, ite_true,
        aFxAddInt, aFxWrap_of_bounds hsz_rem_f.1 hsz_rem_f.2, aFxWrap_of_bounds hesz_f.1 hesz_f.2]
      have hs : Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem)) + Int.ofNat (OsNetHardeningSafety.hpackEntrySize name.size val.size) =
          Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem))) := by
        simp only [hpackEntriesSizes, List.map_cons, OsNetHardeningSafety.dynTotalSize, hpackEntrySz, Int.ofNat_eq_natCast]; omega
      rw [hs, aFxWrap_of_bounds hsz_new_f.1 hsz_new_f.2]
    unfold os_net_h2_hpack_dyn_insert
    rw [htbl, hbox_tbl, hsn, hsv, alien_aGuardTy_true, alien_aGuardTy_true, alien_aGuardTy_true,
        hms_get, hen_get, hsz_get, hesz_ex.2, aOfI64, hesz_ex.1]
    dsimp only
    rw [hgt_f, nh_ite_aNil, hsub, hev]
    have hcar_ev : aCar (AVal.pair (aOfH2Entries rem) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem))))) = aOfH2Entries rem := rfl
    have hcdr_ev : aCdr (AVal.pair (aOfH2Entries rem) (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem))))) = AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes rem))) := rfl
    rw [hcar_ev, hcdr_ev, hadd]
    have hmk1 : make_h2dyntable (aCons (aCons (aOfStr name) (aOfStr val)) (aOfH2Entries rem))
        (AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem))))) (AVal.int (Int.ofNat maxSize)) =
        AVal.vec [AVal.sym "__struct_h2dyntable", aOfH2Entries ((name, val) :: rem),
          AVal.int (Int.ofNat (OsNetHardeningSafety.dynTotalSize (hpackEntriesSizes ((name, val) :: rem)))), AVal.int (Int.ofNat maxSize)] := by
      unfold make_h2dyntable
      rw [show aIsList (aCons (aCons (aOfStr name) (aOfStr val)) (aOfH2Entries rem)) = true from rfl, alien_aGuardTy_true,
          alien_in61_of_bounds hsz_new_f, alien_in61_of_bounds hms_f, alien_aGuard_true, alien_aGuard_true]; rfl
    have hcons_eq : aOfH2Entries ((name, val) :: rem) = aCons (aCons (aOfStr name) (aOfStr val)) (aOfH2Entries rem) := rfl
    rw [hcons_eq, hmk1, show aIsBoxedStruct "__struct_h2dyntable" 3 _ = true from rfl, alien_aGuardTy_true]

/-! ## Section 5: Wireless v3 RadioGate, BLE SecGen & WPAN Allowlist (NHT9-NHT11) -/

/-- NHT9: Extracted `wl_pub_word_exhausted_p` and `wl_radio_state_project` agree between
    `AlienNative` and `AVal`, give `DEAD` (3) strict precedence over `REQUALIFYING` (2) and
    `ACTIVE` (0), match `OsNetWlSmSafety.PUB_SEQ_MAX`, and bridge terminal gate states directly
    to `OsNetWlSmSafety.WSM2`. -/
theorem NHT9_extracted_wl_pub_exhausted_and_radio_state_project_bridge [AValModel]
    (c : AlienNative.Scanpubcommit) (g : AlienNative.Radiogateword)
    (hc : AlienNative.Scanpubcommit_valid c) (_hg : AlienNative.Radiogateword_valid g) :
    wl_pub_word_exhausted_p (AlienNative.aOf_Scanpubcommit c) = aOfBool (AlienNative.wl_pub_word_exhausted_p c) /\
    wl_radio_state_project (AlienNative.aOf_Scanpubcommit c) (AlienNative.aOf_Radiogateword g) = aOfI64 (AlienNative.wl_radio_state_project c g) /\
    (AlienNative.wl_pub_word_exhausted_p c = true <-> c.seq_exhausted = true \/ c.pub_seq.toInt >= Int.ofNat OsNetWlSmSafety.PUB_SEQ_MAX) /\
    ((c.term_latch = true \/ AlienNative.wl_pub_word_exhausted_p c = true \/ g.gate_dead = true) ->
      AlienNative.wl_radio_state_project c g = AlienNative.wl_radio_dead) /\
    (∀ rg : OsNetWlSmSafety.RadioGate, ∀ gAck : Nat, ∀ fwQual : Bool,
      let rg' := OsNetWlSmSafety.gateEnterTerminal rg
      let g' : AlienNative.Radiogateword := { g with gate_closed := rg'.closed, gate_dead := rg'.dead }
      AlienNative.wl_radio_state_project c g' = AlienNative.wl_radio_dead /\
      OsNetWlSmSafety.gateEnterCut rg' = none /\ OsNetWlSmSafety.gateReopen rg' gAck fwQual = none) := by
  have hmax_e : AlienNative.wl_pub_seq_max.toInt = 576460752303423487 := by decide
  have hmax_b : alienInFix61I64 AlienNative.wl_pub_seq_max := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hbox_c : aIsBoxedStruct "__struct_scanpubcommit" 6 (AlienNative.aOf_Scanpubcommit c) = true := rfl
  have hbox_g : aIsBoxedStruct "__struct_radiogateword" 5 (AlienNative.aOf_Radiogateword g) = true := rfl
  have hpub : wl_pub_word_exhausted_p (AlienNative.aOf_Scanpubcommit c) = aOfBool (AlienNative.wl_pub_word_exhausted_p c) := by
    unfold wl_pub_word_exhausted_p AlienNative.wl_pub_word_exhausted_p
    rw [AlienNative.wl_pub_seq_max_aval_bridge]
    have hf1 : scanpubcommit_seq_exhausted (AlienNative.aOf_Scanpubcommit c) = aOfBool c.seq_exhausted := by
      cases hc_s : c.seq_exhausted <;> simp [scanpubcommit_seq_exhausted, AlienNative.aOf_Scanpubcommit, hc_s, aOfBool, aBool, aTrue]
    have hf2 : scanpubcommit_pub_seq (AlienNative.aOf_Scanpubcommit c) = aOfI64 c.pub_seq := by
      unfold scanpubcommit_pub_seq AlienNative.aOf_Scanpubcommit
      simp only [show aIsBoxedStruct "__struct_scanpubcommit" 6 (AVal.vec (AVal.sym "__struct_scanpubcommit" ::
        [aOfBool c.quarantined, aOfBool c.term_latch, aOfBool c.rfkill_or_requal, aOfBool c.permit_invalid,
         aOfBool c.seq_exhausted, aOfI64 c.pub_seq])) = true from rfl, aGuardTy, ite_true]
      exact aRet61_aOfI64 hc
    simp only [hbox_c, aGuardTy, ite_true, hf1, hf2, aFxGe_aOfI64 _ _ hc hmax_b, aOfBool_or_let]
  have hproj : wl_radio_state_project (AlienNative.aOf_Scanpubcommit c) (AlienNative.aOf_Radiogateword g) = aOfI64 (AlienNative.wl_radio_state_project c g) := by
    unfold wl_radio_state_project AlienNative.wl_radio_state_project
    rw [hpub, AlienNative.wl_radio_dead_aval_bridge, AlienNative.wl_radio_requalifying_aval_bridge, AlienNative.wl_radio_active_aval_bridge]
    have htl : scanpubcommit_term_latch (AlienNative.aOf_Scanpubcommit c) = aOfBool c.term_latch := by
      cases h : c.term_latch <;> simp [scanpubcommit_term_latch, AlienNative.aOf_Scanpubcommit, h, aOfBool, aBool, aTrue]
    have hrq : scanpubcommit_rfkill_or_requal (AlienNative.aOf_Scanpubcommit c) = aOfBool c.rfkill_or_requal := by
      cases h : c.rfkill_or_requal <;> simp [scanpubcommit_rfkill_or_requal, AlienNative.aOf_Scanpubcommit, h, aOfBool, aBool, aTrue]
    have hgd : radiogateword_gate_dead (AlienNative.aOf_Radiogateword g) = aOfBool g.gate_dead := by
      cases h : g.gate_dead <;> simp [radiogateword_gate_dead, AlienNative.aOf_Radiogateword, h, aOfBool, aBool, aTrue]
    have hgc : radiogateword_gate_closed (AlienNative.aOf_Radiogateword g) = aOfBool g.gate_closed := by
      cases h : g.gate_closed <;> simp [radiogateword_gate_closed, AlienNative.aOf_Radiogateword, h, aOfBool, aBool, aTrue]
    have hd_b : alienInFix61I64 AlienNative.wl_radio_dead := by
      have : AlienNative.wl_radio_dead.toInt = 3 := by decide
      unfold alienInFix61I64 alienInFix61 aFxHalf; omega
    have hr_b : alienInFix61I64 AlienNative.wl_radio_requalifying := by
      have : AlienNative.wl_radio_requalifying.toInt = 2 := by decide
      unfold alienInFix61I64 alienInFix61 aFxHalf; omega
    have ha_b : alienInFix61I64 AlienNative.wl_radio_active := by
      have : AlienNative.wl_radio_active.toInt = 0 := by decide
      unfold alienInFix61I64 alienInFix61 aFxHalf; omega
    simp only [hbox_c, hbox_g, aGuardTy, ite_true, htl, hrq, hgd, hgc]
    cases c.term_latch <;> cases AlienNative.wl_pub_word_exhausted_p c <;> cases g.gate_dead <;>
      cases c.rfkill_or_requal <;> cases g.gate_closed <;>
      simp only [aOfBool, aBool, aTruth, Bool.or_true, Bool.or_false, Bool.false_eq_true, ite_true, ite_false,
        aRet61_aOfI64 hd_b, aRet61_aOfI64 hr_b, aRet61_aOfI64 ha_b]
  refine ⟨hpub, hproj, ?_, ?_, ?_⟩
  · have hm : AlienNative.wl_pub_seq_max.toInt = Int.ofNat OsNetWlSmSafety.PUB_SEQ_MAX := by decide
    simp only [AlienNative.wl_pub_word_exhausted_p, aFx61Ge, hm, Bool.or_eq_true, decide_eq_true_eq]
  · intro hdead; unfold AlienNative.wl_radio_state_project; rcases hdead with h | h | h <;> simp [h]
  · intro rg gAck fwQual
    have hwsm2 := OsNetWlSmSafety.WSM2_gate_terminal_blocks_all_cuts rg gAck fwQual
    exact ⟨by simp [AlienNative.wl_radio_state_project, OsNetWlSmSafety.gateEnterTerminal], hwsm2.2.2.1, hwsm2.2.2.2⟩

/-- NHT10: Extracted `wl_ble_handle_encrypted_p` (via auto-bridge) and `wl_ble_live_sec_gen`
    characterize encrypted BLE epochs (`ep > 0 /\ ep % 2 = 0`), zero `live_sec_gen` on fencing,
    exhaustion, or odd/non-positive epoch, and match `OsNetWlSmSafety.bleLiveSecGen` (`WSM8..WSM11`). -/
theorem NHT10_extracted_wl_ble_handle_encrypted_and_live_sec_gen_bridge [AValModel]
    (ep : Int64) (w : AlienNative.Blehandleword) (hep : alienInFix61I64 ep) (hw : AlienNative.Blehandleword_valid w) :
    (wl_ble_handle_encrypted_p (aOfI64 ep) = aOfBool (AlienNative.wl_ble_handle_encrypted_p ep) /\
     (AlienNative.wl_ble_handle_encrypted_p ep = true <-> (ep.toInt > 0 /\ ep.toInt % 2 = 0))) /\
    (wl_ble_live_sec_gen (AlienNative.aOf_Blehandleword w) = aOfI64 (AlienNative.wl_ble_live_sec_gen w) /\
     ((w.fencing = true \/ w.seq_exhausted = true \/ w.handle_epoch.toInt <= 0 \/ w.handle_epoch.toInt % 2 ≠ 0) ->
       (AlienNative.wl_ble_live_sec_gen w).toInt = 0)) /\
    (∀ h : OsNetWlSmSafety.BleHandle, h.handleEpoch < 1152921504606846976 ->
      let w0 : AlienNative.Blehandleword := ⟨h.fencing, h.seqExhausted, Int64.ofInt (Int.ofNat h.handleEpoch), Int64.ofInt 0⟩
      (AlienNative.wl_ble_live_sec_gen w0).toInt = Int.ofNat (OsNetWlSmSafety.bleLiveSecGen h) /\
      (AlienNative.wl_ble_live_sec_gen { w0 with fencing := true }).toInt = 0) := by
  have h0b : alienInFix61I64 (Int64.ofInt 0) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have henc_iff : ∀ x : Int64, AlienNative.wl_ble_handle_encrypted_p x = true <-> (x.toInt > 0 /\ x.toInt % 2 = 0) := by
    intro x
    have h0e : (Int64.ofInt 0).toInt = 0 := by decide
    have h1e : (Int64.ofInt 1).toInt = 1 := by decide
    simp only [AlienNative.wl_ble_handle_encrypted_p, aFx61Gt, aFx61Eq, aFx61And, aFx61OfInt_toInt, h0e, h1e, Bool.and_eq_true, decide_eq_true_eq]
    rw [show aFxWrap (aFxAndInt x.toInt 1) = aFxAndInt x.toInt 1 by simp only [aFxAndInt, alien_fxWrap_idemp], nh_fxAnd_1_even]
  have hlive : wl_ble_live_sec_gen (AlienNative.aOf_Blehandleword w) = aOfI64 (AlienNative.wl_ble_live_sec_gen w) := by
    have hbox : aIsBoxedStruct "__struct_blehandleword" 4 (AlienNative.aOf_Blehandleword w) = true := rfl
    have hf1 : blehandleword_fencing (AlienNative.aOf_Blehandleword w) = aOfBool w.fencing := by
      cases h : w.fencing <;> simp [blehandleword_fencing, AlienNative.aOf_Blehandleword, h, aOfBool, aBool, aTrue]
    have hf2 : blehandleword_seq_exhausted (AlienNative.aOf_Blehandleword w) = aOfBool w.seq_exhausted := by
      cases h : w.seq_exhausted <;> simp [blehandleword_seq_exhausted, AlienNative.aOf_Blehandleword, h, aOfBool, aBool, aTrue]
    have hf3 : blehandleword_handle_epoch (AlienNative.aOf_Blehandleword w) = aOfI64 w.handle_epoch := by
      unfold blehandleword_handle_epoch AlienNative.aOf_Blehandleword
      simp only [show aIsBoxedStruct "__struct_blehandleword" 4 (AVal.vec (AVal.sym "__struct_blehandleword" ::
        [aOfBool w.fencing, aOfBool w.seq_exhausted, aOfI64 w.handle_epoch, aOfI64 w.att_pub_seq])) = true from rfl, aGuardTy, ite_true]
      exact aRet61_aOfI64 hw.1
    unfold wl_ble_live_sec_gen AlienNative.wl_ble_live_sec_gen
    simp only [hbox, aGuardTy, ite_true, hf1, hf2, hf3, aNot_aOfBool,
      AlienNative.wl_ble_handle_encrypted_p_aval_bridge _ hw.1, aTruth_aOfBool]
    have h0l : AVal.int 0 = aOfI64 (Int64.ofInt 0) := rfl
    cases w.fencing <;> cases w.seq_exhausted <;> cases AlienNative.wl_ble_handle_encrypted_p w.handle_epoch <;>
      simp only [h0l, aOfBool, aBool, aTruth, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_true, ite_false, aRet61_aOfI64 hw.1, aRet61_aOfI64 h0b, Int64.ofInt_toInt]
  refine ⟨⟨AlienNative.wl_ble_handle_encrypted_p_aval_bridge ep hep, henc_iff ep⟩, ⟨hlive, ?_⟩, ?_⟩
  · intro hz; unfold AlienNative.wl_ble_live_sec_gen
    rcases hz with hf | hs | hle | hodd
    · simp [hf]
    · simp [hs]
    · have hnf : AlienNative.wl_ble_handle_encrypted_p w.handle_epoch = false := by
        cases hq : AlienNative.wl_ble_handle_encrypted_p w.handle_epoch
        · rfl
        · have := (henc_iff w.handle_epoch).mp hq; omega
      simp [hnf]
    · have hnf : AlienNative.wl_ble_handle_encrypted_p w.handle_epoch = false := by
        cases hq : AlienNative.wl_ble_handle_encrypted_p w.handle_epoch
        · rfl
        · exact absurd ((henc_iff w.handle_epoch).mp hq).2 hodd
      simp [hnf]
  · intro h hlt
    have hee := nh_i64_toInt (nh_inFix61_ofNat hlt).1 (nh_inFix61_ofNat hlt).2
    have henc_nat : AlienNative.wl_ble_handle_encrypted_p (Int64.ofInt (Int.ofNat h.handleEpoch)) =
        (decide (h.handleEpoch > 0) && (h.handleEpoch % 2 == 0)) := by
      have hiff := henc_iff (Int64.ofInt (Int.ofNat h.handleEpoch))
      rw [hee] at hiff
      cases hq : AlienNative.wl_ble_handle_encrypted_p (Int64.ofInt (Int.ofNat h.handleEpoch))
      · symm; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        by_cases h1 : h.handleEpoch > 0
        · right; intro h2
          have htr := hiff.mpr ⟨by rw [Int.ofNat_eq_natCast]; omega, by rw [Int.ofNat_eq_natCast]; omega⟩
          rw [hq] at htr; cases htr
        · left; exact h1
      · have ⟨h1, h2⟩ := hiff.mp hq
        rw [Int.ofNat_eq_natCast] at h1 h2
        symm; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
    refine ⟨?_, by simp [AlienNative.wl_ble_live_sec_gen]⟩
    unfold AlienNative.wl_ble_live_sec_gen OsNetWlSmSafety.bleLiveSecGen
    simp only [henc_nat, hee, Bool.and_assoc]
    cases (!h.fencing && (!h.seqExhausted && (decide (h.handleEpoch > 0) && (h.handleEpoch % 2 == 0))))
    · simp
    · simpa using hee

/-- NHT11: Extracted WPAN `wpan_requal_init_op_allowed_p` enforces the exact 4-op non-RF allowlist
    (strictly rejecting `WPAN_OP_TX_ENABLE = 10` and `WPAN_OP_RX_ENABLE = 11`), and
    `wpan_tag_len_for_sec_level` returns `8` for level 6, `16` for level 7, and `0` otherwise. -/
theorem NHT11_extracted_wpan_requal_allowlist_and_tag_len [AValModel] (op lvl : Int64)
    (hop : alienInFix61I64 op) (hlvl : alienInFix61I64 lvl) :
    (wpan_requal_init_op_allowed_p (aOfI64 op) = aOfBool (AlienNative.wpan_requal_init_op_allowed_p op) /\
     (AlienNative.wpan_requal_init_op_allowed_p op = true <-> (op.toInt = 1 \/ op.toInt = 2 \/ op.toInt = 3 \/ op.toInt = 4)) /\
     AlienNative.wpan_requal_init_op_allowed_p AlienNative.wpan_op_tx_enable = false /\
     AlienNative.wpan_requal_init_op_allowed_p AlienNative.wpan_op_rx_enable = false) /\
    (wpan_tag_len_for_sec_level (aOfI64 lvl) = aOfI64 (AlienNative.wpan_tag_len_for_sec_level lvl) /\
     (lvl.toInt = 6 -> (AlienNative.wpan_tag_len_for_sec_level lvl).toInt = 8) /\
     (lvl.toInt = 7 -> (AlienNative.wpan_tag_len_for_sec_level lvl).toInt = 16) /\
     (lvl.toInt ≠ 6 -> lvl.toInt ≠ 7 -> (AlienNative.wpan_tag_len_for_sec_level lvl).toInt = 0)) := by
  have e1 : AlienNative.wpan_op_trx_off_set.toInt = 1 := by decide
  have e2 : AlienNative.wpan_op_phy_config_read.toInt = 2 := by decide
  have e3 : AlienNative.wpan_op_rx_fifo_flush.toInt = 3 := by decide
  have e4 : AlienNative.wpan_op_key_ram_init.toInt = 4 := by decide
  have hb1 : alienInFix61I64 AlienNative.wpan_op_trx_off_set := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hb2 : alienInFix61I64 AlienNative.wpan_op_phy_config_read := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hb3 : alienInFix61I64 AlienNative.wpan_op_rx_fifo_flush := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hb4 : alienInFix61I64 AlienNative.wpan_op_key_ram_init := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have hall : wpan_requal_init_op_allowed_p (aOfI64 op) = aOfBool (AlienNative.wpan_requal_init_op_allowed_p op) := by
    unfold wpan_requal_init_op_allowed_p AlienNative.wpan_requal_init_op_allowed_p
    rw [AlienNative.wpan_op_trx_off_set_aval_bridge, AlienNative.wpan_op_phy_config_read_aval_bridge,
        AlienNative.wpan_op_rx_fifo_flush_aval_bridge, AlienNative.wpan_op_key_ram_init_aval_bridge]
    simp only [aIn61_aOfI64 hop, aGuard, ite_true, aFxEq_aOfI64 _ _ hop hb1, aFxEq_aOfI64 _ _ hop hb2,
      aFxEq_aOfI64 _ _ hop hb3, aFxEq_aOfI64 _ _ hop hb4, aOfBool_or_let]
  have h6 : (Int64.ofInt 6).toInt = 6 := by decide
  have h7 : (Int64.ofInt 7).toInt = 7 := by decide
  have h8 : (Int64.ofInt 8).toInt = 8 := by decide
  have h16 : (Int64.ofInt 16).toInt = 16 := by decide
  have h0 : (Int64.ofInt 0).toInt = 0 := by decide
  refine ⟨⟨hall, by simp only [AlienNative.wpan_requal_init_op_allowed_p, aFx61Eq, e1, e2, e3, e4, Bool.or_eq_true, decide_eq_true_eq], by decide, by decide⟩,
          ⟨AlienNative.wpan_tag_len_for_sec_level_aval_bridge lvl hlvl,
           fun h => by simp only [AlienNative.wpan_tag_len_for_sec_level, aFx61Eq, h6, h, decide_true, ite_true, h8],
           fun h => by simp only [AlienNative.wpan_tag_len_for_sec_level, aFx61Eq, h6, h7, h, decide_true, ite_true, ite_false, show decide ((7 : Int) = 6) = false by decide, Bool.false_eq_true, h16],
           fun hn6 hn7 => by simp only [AlienNative.wpan_tag_len_for_sec_level, aFx61Eq, h6, h7, decide_eq_false hn6, decide_eq_false hn7, Bool.false_eq_true, ite_false, h0]⟩⟩

/-! ## Section 6: Wireless v4 Failover Lifecycle, Active-ID & Unauth Bridge (NHT12-NHT14) -/

/-- NHT12: Extracted `valid_transition_p` agrees with `valid_transition_p_typed`, makes
    `FO_IFC_DEAD` (4) strictly absorbing, forbids direct `UP -> DOWN` without `FENCING`/`DEAD`,
    and allows any non-DEAD state to enter `DEAD`. -/
theorem NHT12_extracted_failover_valid_transition_fsm [AValModel] (oldSt newSt : Int)
    (ho : alienInFix61 oldSt) (hn : alienInFix61 newSt) :
    valid_transition_p (AVal.int oldSt) (AVal.int newSt) = aOfBool (valid_transition_p_typed oldSt newSt) /\
    valid_transition_p fo_ifc_dead (AVal.int newSt) = AVal.nil /\
    valid_transition_p fo_ifc_up fo_ifc_down = AVal.nil /\
    valid_transition_p fo_ifc_up fo_ifc_fencing = aTrue /\
    (oldSt ≠ 4 -> valid_transition_p (AVal.int oldSt) fo_ifc_dead = aTrue) := by
  have h0 : fo_ifc_up = AVal.int 0 := by rw [AlienNative.fo_ifc_up_aval_bridge]; rfl
  have h1 : fo_ifc_fencing = AVal.int 1 := by rw [AlienNative.fo_ifc_fencing_aval_bridge]; rfl
  have h2 : fo_ifc_down = AVal.int 2 := by rw [AlienNative.fo_ifc_down_aval_bridge]; rfl
  have h3 : fo_ifc_starting = AVal.int 3 := by rw [AlienNative.fo_ifc_starting_aval_bridge]; rfl
  have h4 : fo_ifc_dead = AVal.int 4 := by rw [AlienNative.fo_ifc_dead_aval_bridge]; rfl
  have h4b : alienInFix61 4 := by alien_bounds
  have heq_all : ∀ o n : Int, alienInFix61 o -> alienInFix61 n ->
      valid_transition_p (AVal.int o) (AVal.int n) = aOfBool (valid_transition_p_typed o n) := by
    intro o n ho' hn'
    unfold valid_transition_p valid_transition_p_typed; rw [h0, h1, h2, h3, h4]
    simp only [aGuard, alien_in61_of_bounds ho', alien_in61_of_bounds hn', ite_true,
      fo_ifc_up_typed, fo_ifc_fencing_typed, fo_ifc_down_typed, fo_ifc_starting_typed, fo_ifc_dead_typed,
      aFxWrap_of_bounds ho'.1 ho'.2, aFxWrap_of_bounds hn'.1 hn'.2,
      aFxWrap_of_bounds (by alien_bounds) (by alien_bounds : (0 : Int) < aFxHalf),
      aFxWrap_of_bounds (by alien_bounds) (by alien_bounds : (1 : Int) < aFxHalf),
      aFxWrap_of_bounds (by alien_bounds) (by alien_bounds : (2 : Int) < aFxHalf),
      aFxWrap_of_bounds (by alien_bounds) (by alien_bounds : (3 : Int) < aFxHalf),
      aFxWrap_of_bounds (by alien_bounds) (by alien_bounds : (4 : Int) < aFxHalf),
      aFxEq, alien_isFix_of_bounds ho', alien_isFix_of_bounds hn',
      alien_isFix_of_bounds (by alien_bounds : alienInFix61 0), alien_isFix_of_bounds (by alien_bounds : alienInFix61 1),
      alien_isFix_of_bounds (by alien_bounds : alienInFix61 2), alien_isFix_of_bounds (by alien_bounds : alienInFix61 3),
      alien_isFix_of_bounds h4b, Bool.and_self]
    by_cases ho4 : o = 4 <;> simp [ho4, aOfBool]
    by_cases hn4 : n = 4 <;> simp [hn4]
    by_cases ho3 : o = 3 <;> simp [ho3]
    · by_cases hn0 : n = 0 <;> simp [hn0]
    · by_cases ho0 : o = 0 <;> simp [ho0]
      by_cases ho1 : o = 1 <;> simp [ho1]
      by_cases ho2 : o = 2 <;> simp [ho2]
      by_cases hn3 : n = 3 <;> simp [hn3]
  refine ⟨heq_all oldSt newSt ho hn, ?_, by rw [h0, h2]; decide, by rw [h0, h1]; decide, ?_⟩
  · rw [h4, heq_all 4 newSt h4b hn]; unfold valid_transition_p_typed; simp [fo_ifc_dead_typed, aOfBool, aBool]
  · intro hne; rw [h4, heq_all oldSt 4 ho h4b]; unfold valid_transition_p_typed
    simp only [fo_ifc_dead_typed, aFxWrap_of_bounds ho.1 ho.2, aFxWrap_of_bounds h4b.1 h4b.2, hne,
      dite_false, dite_true, aOfBool, aBool, ite_true]

private def lifeToInt : OsNetWlV4SmSafety.IfcLifecycle -> Int
  | .up => 0 | .fencing => 1 | .down => 2 | .starting => 3 | .dead => 4

/-- NHT13: Extracted `compute_active_id` and `ctx_is_unauth_p` agree between `AlienNative` and
    `AVal`, prioritize UP primary then UP backup else `0`, flag WWAN (`link_kind = 2`) or OWE AP,
    and bridge directly to `OsNetWlV4SmSafety.computeActiveIfc` and `WSM4_8`. -/
theorem NHT13_extracted_failover_compute_active_id_and_unauth_bridge [AValModel]
    (p b : AlienNative.Dualstackifcctx) (hp : AlienNative.Dualstackifcctx_valid p) (hb : AlienNative.Dualstackifcctx_valid b) :
    (compute_active_id (AlienNative.aOf_Dualstackifcctx p) (AlienNative.aOf_Dualstackifcctx b) = aOfI64 (AlienNative.compute_active_id p b) /\
     ctx_is_unauth_p (AlienNative.aOf_Dualstackifcctx b) = aOfBool (AlienNative.ctx_is_unauth_p b) /\
     (AlienNative.ctx_is_unauth_p b = true <-> (b.link_kind.toInt = 2 \/ b.owe_unauth_ap = true))) /\
    (∀ br : OsNetWlV4SmSafety.FailoverBroker, br.primaryId < 1152921504606846976 -> br.backupId < 1152921504606846976 ->
      let p0 : AlienNative.Dualstackifcctx := { p with ifc_id := Int64.ofInt (Int.ofNat br.primaryId), state := Int64.ofInt (lifeToInt br.primaryState) }
      let b0 : AlienNative.Dualstackifcctx := { b with ifc_id := Int64.ofInt (Int.ofNat br.backupId), state := Int64.ofInt (lifeToInt br.backupState) }
      (AlienNative.compute_active_id p0 b0).toInt = Int.ofNat (OsNetWlV4SmSafety.computeActiveIfc br)) /\
    (∀ br : OsNetWlV4SmSafety.FailoverBroker, ∀ f : OsNetWlV4SmSafety.FailoverFlow,
      br.primaryId < 1152921504606846976 -> br.backupId < 1152921504606846976 ->
      br.primaryId != br.backupId -> br.primaryState = .up -> br.backupState = .up ->
      br.activeIfcId = br.primaryId -> f.failoverEpoch = br.failoverEpoch ->
      let br' := OsNetWlV4SmSafety.failoverSwitchPath br .fencing .up
      let p' : AlienNative.Dualstackifcctx := { p with ifc_id := Int64.ofInt (Int.ofNat br.primaryId), state := AlienNative.fo_ifc_fencing }
      let b' : AlienNative.Dualstackifcctx := { b with ifc_id := Int64.ofInt (Int.ofNat br.backupId), state := AlienNative.fo_ifc_up }
      (AlienNative.compute_active_id p' b').toInt = Int.ofNat br'.activeIfcId /\ OsNetWlV4SmSafety.failoverFlowValid br' f = false) := by
  have hup_e : AlienNative.fo_ifc_up.toInt = 0 := by decide
  have hup_b : alienInFix61I64 AlienNative.fo_ifc_up := by unfold alienInFix61I64 alienInFix61 aFxHalf; omega
  have h2b : alienInFix61I64 (Int64.ofInt 2) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h0b : alienInFix61I64 (Int64.ofInt 0) := nh_inFix61I64 (by alien_bounds) (by alien_bounds)
  have h2e : (Int64.ofInt 2).toInt = 2 := by decide
  have h2l : AVal.int 2 = aOfI64 (Int64.ofInt 2) := rfl; have h0l : AVal.int 0 = aOfI64 (Int64.ofInt 0) := rfl
  have hbox_p : aIsBoxedStruct "__struct_dualstackifcctx" 11 (AlienNative.aOf_Dualstackifcctx p) = true := rfl
  have hbox_b : aIsBoxedStruct "__struct_dualstackifcctx" 11 (AlienNative.aOf_Dualstackifcctx b) = true := rfl
  have hact : compute_active_id (AlienNative.aOf_Dualstackifcctx p) (AlienNative.aOf_Dualstackifcctx b) = aOfI64 (AlienNative.compute_active_id p b) := by
    have hps : dualstackifcctx_state (AlienNative.aOf_Dualstackifcctx p) = aOfI64 p.state := by
      unfold dualstackifcctx_state; simp only [hbox_p, aGuardTy, ite_true]; exact aRet61_aOfI64 hp.2.2.1
    have hpi : dualstackifcctx_ifc_id (AlienNative.aOf_Dualstackifcctx p) = aOfI64 p.ifc_id := by
      unfold dualstackifcctx_ifc_id; simp only [hbox_p, aGuardTy, ite_true]; exact aRet61_aOfI64 hp.1
    have hbs : dualstackifcctx_state (AlienNative.aOf_Dualstackifcctx b) = aOfI64 b.state := by
      unfold dualstackifcctx_state; simp only [hbox_b, aGuardTy, ite_true]; exact aRet61_aOfI64 hb.2.2.1
    have hbi : dualstackifcctx_ifc_id (AlienNative.aOf_Dualstackifcctx b) = aOfI64 b.ifc_id := by
      unfold dualstackifcctx_ifc_id; simp only [hbox_b, aGuardTy, ite_true]; exact aRet61_aOfI64 hb.1
    unfold compute_active_id AlienNative.compute_active_id
    rw [AlienNative.fo_ifc_up_aval_bridge]
    simp only [hbox_p, hbox_b, aGuardTy, ite_true, hps, hpi, hbs, hbi,
      aFxEq_aOfI64 _ _ hp.2.2.1 hup_b, aFxEq_aOfI64 _ _ hb.2.2.1 hup_b, aTruth_aOfBool, h0l]
    split
    · simp only [aRet61_aOfI64 hp.1, Int64.ofInt_toInt]
    · split
      · simp only [aRet61_aOfI64 hb.1, Int64.ofInt_toInt]
      · exact aRet61_aOfI64 h0b
  have hunauth : ctx_is_unauth_p (AlienNative.aOf_Dualstackifcctx b) = aOfBool (AlienNative.ctx_is_unauth_p b) := by
    have hlk : dualstackifcctx_link_kind (AlienNative.aOf_Dualstackifcctx b) = aOfI64 b.link_kind := by
      unfold dualstackifcctx_link_kind; simp only [hbox_b, aGuardTy, ite_true]; exact aRet61_aOfI64 hb.2.2.2.1
    have howe : dualstackifcctx_owe_unauth_ap (AlienNative.aOf_Dualstackifcctx b) = aOfBool b.owe_unauth_ap := by
      cases h : b.owe_unauth_ap <;> simp [dualstackifcctx_owe_unauth_ap, AlienNative.aOf_Dualstackifcctx, h, aOfBool, aBool, aTrue]
    unfold ctx_is_unauth_p AlienNative.ctx_is_unauth_p
    simp only [hbox_b, aGuardTy, ite_true, hlk, howe, h2l, aFxEq_aOfI64 _ _ hb.2.2.2.1 h2b, aOfBool_or_let]
  refine ⟨⟨hact, hunauth, by simp only [AlienNative.ctx_is_unauth_p, aFx61Eq, h2e, Bool.or_eq_true, decide_eq_true_eq]⟩, ?_, ?_⟩
  · intro br hp_lt hb_lt
    have hpe := nh_i64_toInt (nh_inFix61_ofNat hp_lt).1 (nh_inFix61_ofNat hp_lt).2
    have hbe := nh_i64_toInt (nh_inFix61_ofNat hb_lt).1 (nh_inFix61_ofNat hb_lt).2
    unfold AlienNative.compute_active_id OsNetWlV4SmSafety.computeActiveIfc
    cases br.primaryState <;> cases br.backupState <;>
      simp only [lifeToInt, aFx61Eq, hup_e, hpe, hbe, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true,
        show (OsNetWlV4SmSafety.IfcLifecycle.fencing == .up) = false from rfl,
        show (OsNetWlV4SmSafety.IfcLifecycle.down == .up) = false from rfl,
        show (OsNetWlV4SmSafety.IfcLifecycle.starting == .up) = false from rfl,
        show (OsNetWlV4SmSafety.IfcLifecycle.dead == .up) = false from rfl] <;>
      first | rfl | exact hpe | exact hbe | decide
  · intro br f _ hb_lt hdist hpup hbup hact_id hfe
    have hw8 := OsNetWlV4SmSafety.WSM4_8_caseA_switch_fences_departing_flows br f hdist hpup hbup hact_id hfe
    have hbe := nh_i64_toInt (nh_inFix61_ofNat hb_lt).1 (nh_inFix61_ofNat hb_lt).2
    refine ⟨?_, hw8.2.2⟩; rw [hw8.1]
    have hfn : aFx61Eq AlienNative.fo_ifc_fencing AlienNative.fo_ifc_up = false := by decide
    have huq : aFx61Eq AlienNative.fo_ifc_up AlienNative.fo_ifc_up = true := by decide
    simp only [AlienNative.compute_active_id, hfn, huq, Bool.false_eq_true, ite_false, ite_true, hbe]

/-- NHT14: Constructive kernel-checked witnesses exercising live extracted QUIC, HPACK,
    Wireless v3, WPAN, and v4 Failover functions end to end. -/
theorem NHT14_extracted_concrete_non_vacuity_witnesses [AValModel] :
    (AlienNative.os_net_quic_compute_pto_from_rtt (Int64.ofInt 50) (Int64.ofInt 10) (Int64.ofInt 2) (Int64.ofInt 60000)).toInt = 460 /\
    (AlienNative.os_net_quic_compute_pto_from_rtt (Int64.ofInt 50) (Int64.ofInt 10) (Int64.ofInt 2) (Int64.ofInt 0)).toInt = 1 /\
    os_net_quic_ct_eq_str 4 (AVal.str [1, 2, 3]) (AVal.str [1, 2, 3]) = aTrue /\
    os_net_quic_ct_eq_str 4 (AVal.str [1, 2, 3]) (AVal.str [1, 9, 3]) = AVal.nil /\
    (AlienNative.os_net_h2_hpack_dyn_new (Int64.ofInt 99999)).max_size.toInt = 4096 /\
    (AlienNative.wl_radio_state_project ⟨false, false, true, false, true, Int64.ofInt 0⟩ ⟨true, Int64.ofInt 0, false, Int64.ofInt 1, Int64.ofInt 0⟩).toInt = 3 /\
    (AlienNative.wl_ble_live_sec_gen ⟨false, false, Int64.ofInt 4, Int64.ofInt 0⟩).toInt = 4 /\
    (AlienNative.wl_ble_live_sec_gen ⟨true, false, Int64.ofInt 4, Int64.ofInt 0⟩).toInt = 0 /\
    AlienNative.wpan_requal_init_op_allowed_p (Int64.ofInt 4) = true /\
    AlienNative.wpan_requal_init_op_allowed_p (Int64.ofInt 10) = false /\
    (AlienNative.wpan_tag_len_for_sec_level (Int64.ofInt 7)).toInt = 16 /\
    valid_transition_p fo_ifc_fencing fo_ifc_down = aTrue /\
    valid_transition_p fo_ifc_dead fo_ifc_up = AVal.nil := by
  have hct_eq : os_net_quic_ct_eq_str 4 (AVal.str [1, 2, 3]) (AVal.str [1, 2, 3]) = aTrue :=
    (NHT4_extracted_quic_ct_eq_str_exact #[1, 2, 3] #[1, 2, 3] 4 (by decide) (by decide)).2.2 (by decide)
  have hct_ne : os_net_quic_ct_eq_str 4 (AVal.str [1, 2, 3]) (AVal.str [1, 9, 3]) = AVal.nil := by
    have h := ((NHT4_extracted_quic_ct_eq_str_exact #[1, 2, 3] #[1, 9, 3] 4 (by decide) (by decide)).2.1 rfl (by decide)).2.1
    simpa [aOfStr, aOfBool, aBool] using h
  refine ⟨by decide, by decide, hct_eq, hct_ne, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

end OsNetHardeningTypedProofs

#print axioms OsNetHardeningTypedProofs.NHT1_extracted_quic_h2_constants_match_model
#print axioms OsNetHardeningTypedProofs.NHT2_extracted_wl_wpan_failover_constants_match_model
#print axioms OsNetHardeningTypedProofs.NHT3_extracted_quic_compute_pto_clamped_and_nh6_bridge
#print axioms OsNetHardeningTypedProofs.NHT4_extracted_quic_ct_eq_str_exact
#print axioms OsNetHardeningTypedProofs.NHT5_extracted_quic_tx_pkt_sum_and_ack_credit_conservation
#print axioms OsNetHardeningTypedProofs.NHT6_extracted_quic_replay_mark_monotonic_and_bit0
#print axioms OsNetHardeningTypedProofs.NHT7_extracted_h2_hpack_dyn_new_clamped
#print axioms OsNetHardeningTypedProofs.NHT8_extracted_h2_hpack_dyn_insert_bounded_and_nh12_insert_bridge
#print axioms OsNetHardeningTypedProofs.NHT9_extracted_wl_pub_exhausted_and_radio_state_project_bridge
#print axioms OsNetHardeningTypedProofs.NHT10_extracted_wl_ble_handle_encrypted_and_live_sec_gen_bridge
#print axioms OsNetHardeningTypedProofs.NHT11_extracted_wpan_requal_allowlist_and_tag_len
#print axioms OsNetHardeningTypedProofs.NHT12_extracted_failover_valid_transition_fsm
#print axioms OsNetHardeningTypedProofs.NHT13_extracted_failover_compute_active_id_and_unauth_bridge
#print axioms OsNetHardeningTypedProofs.NHT14_extracted_concrete_non_vacuity_witnesses
