-- @alien-proof: extracted
/-
  OsNetTcpSafety: universal Lean 4 safety theorems NT1..NT8 (including NT4-Active, NT4-Tombstone,
  and NT4-Total) for the zero-import AlienNet v2 native client TCP scalar decision kernel
  (lib/os/net_tcp_access.aln -> bench/verify/os/OsNetTcpExtracted.lean).
  Specification: docs/ALIEN-OS-NETWORKING-V2-DESIGN.md Section 2.5.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetTcpExtracted

open AlienPrelude
open OsNetTcpExtracted

namespace OsNetTcpSafety

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

private theorem aFxWrap_of_inFix61 {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h
  unfold aFxWrap aFxModVal aFxHalf
  dsimp only
  by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega)
    rw [hmod]
    split <;> omega
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 =
          n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]
    split <;> omega

private theorem aFxAddInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a + b)) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxSubInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a - b)) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem aFxMulInt_of_inFix61 {a b : Int}
    (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a * b)) :
    aFxMulInt a b = a * b := by
  unfold aFxMulInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem dite_false_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then b else false) = true) <-> (P /\ b = true) := by
  by_cases h : P <;> simp [h]

private theorem dite_true_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then true else b) = true) <-> (P \/ b = true) := by
  by_cases h : P <;> simp [h]

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w6 : aFxWrap 6 = 6 := rfl
private theorem w7 : aFxWrap 7 = 7 := rfl
private theorem w8 : aFxWrap 8 = 8 := rfl
private theorem w40 : aFxWrap 40 = 40 := rfl
private theorem w60 : aFxWrap 60 = 60 := rfl
private theorem w200 : aFxWrap 200 = 200 := rfl
private theorem w256 : aFxWrap 256 = 256 := rfl
private theorem w536 : aFxWrap 536 = 536 := rfl
private theorem w576 : aFxWrap 576 = 576 := rfl
private theorem w1220 : aFxWrap 1220 = 1220 := rfl
private theorem w1280 : aFxWrap 1280 = 1280 := rfl
private theorem w1440 : aFxWrap 1440 = 1440 := rfl
private theorem w1460 : aFxWrap 1460 = 1460 := rfl
private theorem w1500 : aFxWrap 1500 = 1500 := rfl
private theorem w30000 : aFxWrap 30000 = 30000 := rfl
private theorem w32768 : aFxWrap 32768 = 32768 := rfl
private theorem w60000 : aFxWrap 60000 = 60000 := rfl
private theorem w65535 : aFxWrap 65535 = 65535 := rfl
private theorem w65536 : aFxWrap 65536 = 65536 := rfl
private theorem wmaxid : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem nat_and_u32_eq_mod (k : Nat) : k &&& 4294967295 = k % 4294967296 := by
  have h : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
  rw [h]
  exact Nat.and_two_pow_sub_one_eq_mod k 32

private theorem aFxAndInt_u32_eq_emod (a : Int) :
    aFxAndInt a 4294967295 = Int.emod a 4294967296 := by
  unfold aFxAndInt aFxModVal
  have hmask : (Int.emod (4294967295 : Int) 2305843009213693952).toNat = 4294967295 := rfl
  rw [hmask, nat_and_u32_eq_mod]
  have hnn : 0 <= Int.emod a 2305843009213693952 := Int.emod_nonneg a (by omega)
  have hlt : ((Int.emod a 2305843009213693952).toNat % 4294967296) < 4294967296 :=
    Nat.mod_lt _ (by omega)
  have hin : inFix61 (Int.ofNat ((Int.emod a 2305843009213693952).toNat % 4294967296)) := by
    unfold inFix61
    change -1152921504606846976 <= (((Int.emod a 2305843009213693952).toNat % 4294967296 : Nat) : Int) /\
           (((Int.emod a 2305843009213693952).toNat % 4294967296 : Nat) : Int) <= 1152921504606846975
    omega
  rw [aFxWrap_of_inFix61 hin]
  have hof : Int.ofNat ((Int.emod a 2305843009213693952).toNat % 4294967296) =
      Int.emod (((Int.emod a 2305843009213693952).toNat : Nat) : Int) 4294967296 := rfl
  rw [hof, Int.toNat_of_nonneg hnn]
  have hdvd : (4294967296 : Int) ∣ (2305843009213693952 : Int) := ⟨536870912, rfl⟩
  exact Int.emod_emod_of_dvd a hdvd

private theorem u32_eq_emod (a : Int) :
    os_net_tcp_access_os_net_tcp_u32_typed a = Int.emod a 4294967296 :=
  aFxAndInt_u32_eq_emod a

private theorem u32_inFix61 (a : Int) : inFix61 (os_net_tcp_access_os_net_tcp_u32_typed a) := by
  rw [u32_eq_emod]
  have ha : 0 <= Int.emod a 4294967296 := Int.emod_nonneg a (by omega)
  have hb : Int.emod a 4294967296 < 4294967296 := Int.emod_lt_of_pos a (by omega)
  unfold inFix61; omega

private theorem seq_diff_eq_emod {a b : Int} (ha : inFix61 a) (hb : inFix61 b)
    (hsub : inFix61 (b - a)) :
    os_net_tcp_access_os_net_tcp_seq_diff_typed a b = Int.emod (b - a) 4294967296 := by
  simp only [os_net_tcp_access_os_net_tcp_seq_diff_typed]
  rw [aFxSubInt_of_inFix61 hb ha hsub, aFxAndInt_u32_eq_emod]

private theorem seq_diff_range (a b : Int) :
    0 <= os_net_tcp_access_os_net_tcp_seq_diff_typed a b /\
    os_net_tcp_access_os_net_tcp_seq_diff_typed a b <= 4294967295 := by
  simp only [os_net_tcp_access_os_net_tcp_seq_diff_typed]
  rw [aFxAndInt_u32_eq_emod]
  have h1 : 0 <= Int.emod (aFxSubInt b a) 4294967296 := Int.emod_nonneg _ (by omega)
  have h2 : Int.emod (aFxSubInt b a) 4294967296 < 4294967296 := Int.emod_lt_of_pos _ (by omega)
  omega

private theorem seq_le_refl (a : Int) (ha : inFix61 a) :
    os_net_tcp_access_os_net_tcp_seq_le_typed a a = true := by
  simp only [os_net_tcp_access_os_net_tcp_seq_le_typed]
  rw [seq_diff_eq_emod ha ha (by unfold inFix61; omega)]
  have h0 : a - a = 0 := by omega
  rw [h0]
  decide

private theorem seq_lt_imp_le (a b : Int) :
    os_net_tcp_access_os_net_tcp_seq_lt_typed a b = true ->
    os_net_tcp_access_os_net_tcp_seq_le_typed a b = true := by
  intro h
  simp only [os_net_tcp_access_os_net_tcp_seq_lt_typed,
             os_net_tcp_access_os_net_tcp_seq_le_typed,
             Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact h.2

private theorem dite_bounds {P : Prop} [Decidable P] {a b lo hi : Int}
    (ha : lo <= a /\ a <= hi) (hb : lo <= b /\ b <= hi) :
    lo <= (if _ : P then a else b) /\ (if _ : P then a else b) <= hi := by
  by_cases h : P <;> simp [h, ha, hb]

private theorem state_step_bounds (state ev sub : Int) :
    0 <= os_net_tcp_access_os_net_tcp_state_step_typed state ev sub /\
    os_net_tcp_access_os_net_tcp_state_step_typed state ev sub <= 8 := by
  unfold os_net_tcp_access_os_net_tcp_state_step_typed
  repeat (first | apply dite_bounds | exact ⟨by omega, by omega⟩)

-- ---------------------------------------------------------------------------
-- NT1: Valid Client-Only Transitions & Generation Bump on Every Slot Release
-- ---------------------------------------------------------------------------

theorem NT1_valid_client_transitions_and_gen_bump (state ev sub : Int)
    (hstate : 0 <= state /\ state <= 8) :
    let next := os_net_tcp_access_os_net_tcp_state_step_typed state ev sub
    (0 <= next /\ next <= 8) /\
    (state = 0 -> next = 0 \/ (next = 1 /\ aFxWrap ev = 0 /\ aFxWrap sub = 1)) /\
    ((1 <= state /\ state <= 7 /\ (next = 0 \/ next = 8)) ->
      os_net_tcp_access_os_net_tcp_release_bump_gen_p_typed state next = true) /\
    (forall g : Int, inFix61 g ->
      (g >= 4503599627370495 -> os_net_tcp_access_os_net_tcp_gen_saturated_p_typed g = true /\
                                os_net_tcp_access_os_net_tcp_gen_next_typed g = 4503599627370495) /\
      (1 <= g /\ g < 4503599627370495 ->
        os_net_tcp_access_os_net_tcp_gen_saturated_p_typed g = false /\
        os_net_tcp_access_os_net_tcp_gen_next_typed g = g + 1)) := by
  have hs_in : inFix61 state := by unfold inFix61; omega
  have hs_w : aFxWrap state = state := aFxWrap_of_inFix61 hs_in
  have hrange := state_step_bounds state ev sub
  have hclosed : state = 0 ->
      os_net_tcp_access_os_net_tcp_state_step_typed state ev sub = 0 \/
      (os_net_tcp_access_os_net_tcp_state_step_typed state ev sub = 1 /\ aFxWrap ev = 0 /\ aFxWrap sub = 1) := by
    intro h0
    subst h0
    unfold os_net_tcp_access_os_net_tcp_state_step_typed
    rw [dite_eq_left (rfl : aFxWrap 0 = aFxWrap 0)]
    split
    . rename_i hc
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [w0, w1] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    . left; rfl
  have hbump : (1 <= state /\ state <= 7 /\
      (os_net_tcp_access_os_net_tcp_state_step_typed state ev sub = 0 \/
       os_net_tcp_access_os_net_tcp_state_step_typed state ev sub = 8)) ->
      os_net_tcp_access_os_net_tcp_release_bump_gen_p_typed state
        (os_net_tcp_access_os_net_tcp_state_step_typed state ev sub) = true := by
    intro ⟨hlo, hhi, hnext⟩
    rcases hnext with hn0 | hn8
    . rw [hn0]
      simp only [os_net_tcp_access_os_net_tcp_release_bump_gen_p_typed, hs_w, w0, w1, w7, w8,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left
      exact ⟨⟨hlo, hhi⟩, Or.inl trivial⟩
    . rw [hn8]
      simp only [os_net_tcp_access_os_net_tcp_release_bump_gen_p_typed, hs_w, w0, w1, w7, w8,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left
      exact ⟨⟨hlo, hhi⟩, Or.inr trivial⟩
  have hgen : forall g : Int, inFix61 g ->
      (g >= 4503599627370495 -> os_net_tcp_access_os_net_tcp_gen_saturated_p_typed g = true /\
                                os_net_tcp_access_os_net_tcp_gen_next_typed g = 4503599627370495) /\
      (1 <= g /\ g < 4503599627370495 ->
        os_net_tcp_access_os_net_tcp_gen_saturated_p_typed g = false /\
        os_net_tcp_access_os_net_tcp_gen_next_typed g = g + 1) := by
    intro g hg
    have hgw : aFxWrap g = g := aFxWrap_of_inFix61 hg
    constructor
    . intro hsat
      constructor
      . simp only [os_net_tcp_access_os_net_tcp_gen_saturated_p_typed, hgw, wmaxid, decide_eq_true_eq]
        exact hsat
      . unfold os_net_tcp_access_os_net_tcp_gen_next_typed
        rw [dite_eq_right (by rw [hgw, w1]; omega), dite_eq_left (by rw [hgw, wmaxid]; exact hsat)]
    . intro ⟨hg1, hglt⟩
      have hgp : inFix61 (g + 1) := by unfold inFix61; omega
      constructor
      . simp only [os_net_tcp_access_os_net_tcp_gen_saturated_p_typed, hgw, wmaxid, decide_eq_false_iff_not]
        omega
      . unfold os_net_tcp_access_os_net_tcp_gen_next_typed
        rw [dite_eq_right (by rw [hgw, w1]; omega), dite_eq_right (by rw [hgw, wmaxid]; omega)]
        exact aFxAddInt_of_inFix61 hg (by unfold inFix61; omega) hgp
  exact ⟨hrange, hclosed, hbump, hgen⟩

-- ---------------------------------------------------------------------------
-- NT2: ISN Entropy & Atomic Tombstone Reservation Prerequisite
-- ---------------------------------------------------------------------------

theorem NT2_isn_entropy_and_tombstone_reservation
    (ent_q isn_d conn_room tw_res tw_act max_tw quar retired : Int) :
    os_net_tcp_access_os_net_tcp_open_admit_typed ent_q isn_d conn_room tw_res tw_act max_tw quar retired = true ->
    aFxWrap ent_q = 1 /\ aFxWrap isn_d = 1 /\ aFxWrap conn_room >= 1 /\
    0 <= aFxWrap tw_res /\ 0 <= aFxWrap tw_act /\
    aFxWrap tw_res + 1 + aFxWrap tw_act <= aFxWrap max_tw /\
    aFxWrap quar = 0 /\ aFxWrap retired = 0 := by
  intro h
  unfold os_net_tcp_access_os_net_tcp_open_admit_typed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [w0, w1, wmaxid] at h
  have htwr_lo : 0 <= aFxWrap tw_res := h.1.1.1.1.1.1.1.1.2
  have htwa_lo : 0 <= aFxWrap tw_act := h.1.1.1.1.1.1.1.2
  have hmax_lo : 1 <= aFxWrap max_tw := h.1.1.1.1.1.1.2
  have hmax_hi : aFxWrap max_tw <= 4503599627370495 := h.1.1.1.1.1.2
  have htwr_hi : aFxWrap tw_res <= aFxWrap max_tw := h.1.1.1.1.2
  have htwa_hi : aFxWrap tw_act <= aFxWrap max_tw := h.1.1.1.2
  have hsum_in : inFix61 (aFxWrap tw_res + aFxWrap tw_act) := by unfold inFix61; omega
  have hlt := h.1.1.2
  unfold aFxAddInt at hlt
  rw [aFxWrap_of_inFix61 hsum_in, aFxWrap_of_inFix61 hsum_in] at hlt
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
         htwr_lo, htwa_lo, by omega, h.1.2, h.2⟩

-- ---------------------------------------------------------------------------
-- NT3: Conserved Byte-Credit Ledger & Single Authoritative Wire Window
-- ---------------------------------------------------------------------------

theorem NT3_conserved_ledger_and_single_window
    (tx_used tx_add tx_cap rx_used rx_add rx_cap rcv_edge rcv_nxt : Int)
    (htxu : 0 <= tx_used /\ tx_used <= tx_cap /\ tx_cap <= 65536)
    (hrxu : 0 <= rx_used /\ rx_used <= rx_cap /\ rx_cap <= 65536)
    (hedge : 0 <= rcv_edge /\ rcv_edge <= 4294967295)
    (hnxt : 0 <= rcv_nxt /\ rcv_nxt <= 4294967295)
    (hwnd_pre : os_net_tcp_access_os_net_tcp_rcv_wnd_typed rcv_edge rcv_nxt <= 65535) :
    (os_net_tcp_access_os_net_tcp_tx_admit_typed tx_used tx_add tx_cap = true ->
      1 <= aFxWrap tx_add /\ tx_used + aFxWrap tx_add <= tx_cap /\ tx_cap <= 65536) /\
    (os_net_tcp_access_os_net_tcp_rx_admit_typed rx_used rx_add rx_cap = true ->
      0 <= aFxWrap rx_add /\ rx_used + aFxWrap rx_add <= rx_cap /\ rx_cap <= 65536) /\
    (let next_edge := os_net_tcp_access_os_net_tcp_rcv_right_edge_next_typed rcv_edge rcv_nxt rx_used rx_cap
     os_net_tcp_access_os_net_tcp_seq_le_typed rcv_edge next_edge = true /\
     0 <= os_net_tcp_access_os_net_tcp_rcv_wnd_typed next_edge rcv_nxt /\
     os_net_tcp_access_os_net_tcp_rcv_wnd_typed next_edge rcv_nxt <= 65535) := by
  have htxu_in : inFix61 tx_used := by unfold inFix61; omega
  have htxc_in : inFix61 tx_cap := by unfold inFix61; omega
  have hrxu_in : inFix61 rx_used := by unfold inFix61; omega
  have hrxc_in : inFix61 rx_cap := by unfold inFix61; omega
  have he_in : inFix61 rcv_edge := by unfold inFix61; omega
  have hn_in : inFix61 rcv_nxt := by unfold inFix61; omega
  constructor
  . intro htx
    unfold os_net_tcp_access_os_net_tcp_tx_admit_typed at htx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htx
    rw [aFxWrap_of_inFix61 htxu_in, aFxWrap_of_inFix61 htxc_in, w0, w1, w65536] at htx
    have hadd_lo : 1 <= aFxWrap tx_add := htx.1.1.2
    have hadd_hi : aFxWrap tx_add <= tx_cap := htx.1.2
    have hsum_in : inFix61 (tx_used + aFxWrap tx_add) := by unfold inFix61; omega
    have hle := htx.2
    unfold aFxAddInt at hle
    rw [aFxWrap_of_inFix61 htxu_in, aFxWrap_of_inFix61 hsum_in, aFxWrap_of_inFix61 hsum_in] at hle
    exact ⟨hadd_lo, hle, htxu.2.2⟩
  . constructor
    . intro hrx
      unfold os_net_tcp_access_os_net_tcp_rx_admit_typed at hrx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrx
      rw [aFxWrap_of_inFix61 hrxu_in, aFxWrap_of_inFix61 hrxc_in, w0, w65536] at hrx
      have hadd_lo : 0 <= aFxWrap rx_add := hrx.1.1.2
      have hadd_hi : aFxWrap rx_add <= rx_cap := hrx.1.2
      have hsum_in : inFix61 (rx_used + aFxWrap rx_add) := by unfold inFix61; omega
      have hle := hrx.2
      unfold aFxAddInt at hle
      rw [aFxWrap_of_inFix61 hrxu_in, aFxWrap_of_inFix61 hsum_in, aFxWrap_of_inFix61 hsum_in] at hle
      exact ⟨hadd_lo, hle, hrxu.2.2⟩
    . dsimp only
      let next_edge := os_net_tcp_access_os_net_tcp_rcv_right_edge_next_typed rcv_edge rcv_nxt rx_used rx_cap
      let free := rx_cap - rx_used
      let win := if free > 65535 then (65535 : Int) else free
      have hwin_range : 0 <= win /\ win <= 65535 := by
        dsimp only [win, free]; split <;> omega
      have hwin_in : inFix61 win := by unfold inFix61; omega
      have hcand_sum_in : inFix61 (rcv_nxt + win) := by unfold inFix61; omega
      let cand := os_net_tcp_access_os_net_tcp_u32_typed (rcv_nxt + win)
      have hcand_eq : cand = Int.emod (rcv_nxt + win) 4294967296 := u32_eq_emod (rcv_nxt + win)
      have hcand_in : inFix61 cand := u32_inFix61 (rcv_nxt + win)
      have hne_eq : next_edge =
          (if os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_edge cand = true
           then cand else os_net_tcp_access_os_net_tcp_u32_typed rcv_edge) := by
        dsimp only [next_edge]
        unfold os_net_tcp_access_os_net_tcp_rcv_right_edge_next_typed
        dsimp only
        have hfr_cond : ((decide ((aFxWrap rx_used) >= (aFxWrap 0))) &&
                         (decide ((aFxWrap rx_used) <= (aFxWrap rx_cap)))) = true := by
          rw [aFxWrap_of_inFix61 hrxu_in, aFxWrap_of_inFix61 hrxc_in, w0]
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [dite_eq_left hfr_cond]
        have hsub_eq : aFxSubInt rx_cap rx_used = free :=
          aFxSubInt_of_inFix61 hrxc_in hrxu_in (by unfold inFix61; omega)
        rw [hsub_eq]
        have hfree_w : aFxWrap free = free := aFxWrap_of_inFix61 (by unfold inFix61; omega)
        have hwin_eq : (if _h : (aFxWrap free) > (aFxWrap 65535) then 65535 else free) = win := by
          dsimp only [win]
          by_cases hgt : free > 65535
          . rw [dite_eq_left (by rw [hfree_w, w65535]; exact hgt), ite_eq_left hgt]
          . rw [dite_eq_right (by rw [hfree_w, w65535]; exact hgt), ite_eq_right hgt]
        rw [hwin_eq, aFxAddInt_of_inFix61 hn_in hwin_in hcand_sum_in]
        by_cases hlt : os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_edge cand = true
        . rw [dite_eq_left hlt, ite_eq_left hlt]
        . rw [dite_eq_right hlt, ite_eq_right hlt]
      have hedge_u32 : os_net_tcp_access_os_net_tcp_u32_typed rcv_edge = rcv_edge := by
        rw [u32_eq_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hcand_range : 0 <= cand /\ cand <= 4294967295 := by
        rw [hcand_eq]
        have h1 : 0 <= Int.emod (rcv_nxt + win) 4294967296 := Int.emod_nonneg _ (by omega)
        have h2 : Int.emod (rcv_nxt + win) 4294967296 < 4294967296 := Int.emod_lt_of_pos _ (by omega)
        omega
      change os_net_tcp_access_os_net_tcp_seq_le_typed rcv_edge next_edge = true /\
        0 <= os_net_tcp_access_os_net_tcp_rcv_wnd_typed next_edge rcv_nxt /\
        os_net_tcp_access_os_net_tcp_rcv_wnd_typed next_edge rcv_nxt <= 65535
      rw [hne_eq, hedge_u32]
      by_cases hlt : os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_edge cand = true
      . rw [ite_eq_left hlt]
        refine ⟨seq_lt_imp_le rcv_edge cand hlt, ?_, ?_⟩
        . exact (seq_diff_range rcv_nxt cand).1
        . simp only [os_net_tcp_access_os_net_tcp_rcv_wnd_typed]
          rw [seq_diff_eq_emod hn_in hcand_in (by unfold inFix61; omega)]
          rw [hcand_eq]
          have hsub : Int.emod (Int.emod (rcv_nxt + win) 4294967296 - rcv_nxt) 4294967296 = win := by
            by_cases hwrap : rcv_nxt + win < 4294967296
            . have h1 : Int.emod (rcv_nxt + win) 4294967296 = rcv_nxt + win :=
                Int.emod_eq_of_lt (by omega) hwrap
              rw [h1]
              have h2 : rcv_nxt + win - rcv_nxt = win := by omega
              rw [h2]
              exact Int.emod_eq_of_lt (by omega) (by omega)
            . have h1 : Int.emod (rcv_nxt + win) 4294967296 = rcv_nxt + win - 4294967296 := by
                have hadd : Int.emod ((rcv_nxt + win - 4294967296) + 4294967296) 4294967296 =
                    Int.emod (rcv_nxt + win - 4294967296) 4294967296 :=
                  Int.add_emod_right (rcv_nxt + win - 4294967296) 4294967296
                have ha : (rcv_nxt + win - 4294967296) + 4294967296 = rcv_nxt + win := by omega
                rw [ha] at hadd
                exact hadd.trans (Int.emod_eq_of_lt (by omega) (by omega))
              rw [h1]
              have h2 : rcv_nxt + win - 4294967296 - rcv_nxt = win - 4294967296 := by omega
              rw [h2]
              have hadd2 : Int.emod ((win - 4294967296) + 4294967296) 4294967296 =
                  Int.emod (win - 4294967296) 4294967296 :=
                Int.add_emod_right (win - 4294967296) 4294967296
              have h3 : (win - 4294967296) + 4294967296 = win := by omega
              rw [h3] at hadd2
              exact hadd2.symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
          rw [hsub]
          exact hwin_range.2
      . rw [ite_eq_right hlt]
        exact ⟨seq_le_refl rcv_edge he_in, (seq_diff_range rcv_nxt rcv_edge).1, hwnd_pre⟩

-- ---------------------------------------------------------------------------
-- NT4-Active: Disjoint Active-Record Permits 1..4 & Shared Live-Authority Cut
-- ---------------------------------------------------------------------------

theorem NT4_Active_disjoint_permits
    (state conn_open pay_len ctrl_b chunk_len hs_used tx_cls seg_len is_retx retx_cnt
     dif snd_wnd cwnd sid lsid sep rlo rhi rep lrlo lrhi lrep hok
     k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw inv : Int) :
    (¬ (os_net_tcp_access_os_net_tcp_setup_ctrl_ok_typed state conn_open pay_len ctrl_b
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc = true /\
        os_net_tcp_access_os_net_tcp_ctrl_emit_ok_typed state conn_open pay_len ctrl_b
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw = true)) /\
    (os_net_tcp_access_os_net_tcp_setup_ctrl_ok_typed state conn_open pay_len ctrl_b
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc = true ->
      aFxWrap conn_open = 0 /\ (aFxWrap state = 1 \/ aFxWrap state = 2) /\
      aFxWrap pay_len = 0 /\ aFxWrap ctrl_b >= 1 /\
      os_net_tcp_access_os_net_tcp_live_auth_ok_typed k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true) /\
    (os_net_tcp_access_os_net_tcp_tls_hs_ok_typed state conn_open chunk_len hs_used
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc = true ->
      aFxWrap conn_open = 0 /\ aFxWrap state = 2 /\
      1 <= aFxWrap chunk_len /\ aFxWrap hs_used + aFxWrap chunk_len <= 32768 /\
      os_net_tcp_access_os_net_tcp_live_auth_ok_typed k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true) /\
    (os_net_tcp_access_os_net_tcp_claimed_tx_ok_typed state tx_cls seg_len is_retx retx_cnt
          dif snd_wnd cwnd sid lsid sep rlo rhi rep lrlo lrhi lrep hok
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw = true ->
      aFxWrap state ≠ 0 /\ aFxWrap state ≠ 8 /\
      1 <= aFxWrap tx_cls /\ aFxWrap tx_cls <= 3 /\
      aFxWrap sid = aFxWrap lsid /\
      aFxWrap rlo = aFxWrap lrlo /\ aFxWrap rhi = aFxWrap lrhi /\ aFxWrap rep = aFxWrap lrep /\
      aFxWrap hok = 1 /\
      (aFxWrap is_retx ≠ 0 ->
        aFxWrap is_retx = 1 /\ aFxWrap seg_len <= aFxWrap dif /\
        0 <= aFxWrap retx_cnt /\ aFxWrap retx_cnt <= 8) /\
      os_net_tcp_access_os_net_tcp_live_auth_ok_typed k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true) /\
    (os_net_tcp_access_os_net_tcp_ctrl_emit_ok_typed state conn_open pay_len ctrl_b
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw = true ->
      aFxWrap pay_len = 0 /\ aFxWrap ctrl_b >= 1 /\
      aFxWrap state ≠ 0 /\ aFxWrap state ≠ 1 /\ aFxWrap state ≠ 8 /\
      os_net_tcp_access_os_net_tcp_live_auth_ok_typed k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true) /\
    (os_net_tcp_access_os_net_tcp_session_ctl_ok_typed state conn_open pay_len inv
          k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw = true ->
      1 <= aFxWrap pay_len /\ aFxWrap pay_len <= 256 /\ aFxWrap inv = 0 /\
      os_net_tcp_access_os_net_tcp_live_auth_ok_typed k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true) /\
    (os_net_tcp_access_os_net_tcp_live_auth_ok_typed k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true ->
      aFxWrap k14 = 1 /\ aFxWrap anc = 1 /\ aFxWrap sse < 4503599627370495 /\ aFxWrap sse = aFxWrap lse /\
      aFxWrap ogen = 1 /\ aFxWrap quar = 0 /\ aFxWrap sne = aFxWrap lne /\
      aFxWrap sie = aFxWrap lie /\ aFxWrap iup = 1 /\ aFxWrap tgm = 1 /\
      os_net_tcp_access_os_net_tcp_lease_ok_typed now lexp = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  . intro ⟨h1, h4⟩
    unfold os_net_tcp_access_os_net_tcp_setup_ctrl_ok_typed at h1
    unfold os_net_tcp_access_os_net_tcp_ctrl_emit_ok_typed at h4
    simp only [dite_false_true, dite_true_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h4
    simp only [w0, w1, w2, w3, w4, w5, w6, w7] at h1 h4
    rcases h1 with ⟨hco0, hs12, _, _, _⟩
    rcases h4 with ⟨_, _, harm⟩
    rcases harm with ⟨hco1, _, _⟩ | ⟨hclos, _⟩
    . omega
    . rcases hs12 with hs1 | hs2 <;> rcases hclos with ((hs3 | hs4) | hs6) | hs7 <;> omega
  . intro h1
    unfold os_net_tcp_access_os_net_tcp_setup_ctrl_ok_typed at h1
    unfold os_net_tcp_access_os_net_tcp_normal_cut_ok_typed at h1
    simp only [dite_false_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    simp only [w0, w1, w2] at h1
    rcases h1 with ⟨hco0, hs12, hpl, hcb, _, _, hlive⟩
    exact ⟨hco0, hs12, hpl, hcb, hlive⟩
  . intro h2
    unfold os_net_tcp_access_os_net_tcp_tls_hs_ok_typed at h2
    unfold os_net_tcp_access_os_net_tcp_normal_cut_ok_typed at h2
    simp only [dite_false_true] at h2
    simp only [w0, w1, w2, w32768] at h2
    rcases h2 with ⟨hco0, hs2, hcl_lo, hcl_hi, hhs_lo, hhs_hi, hsum, _, _, hlive⟩
    have hsum_in : inFix61 (aFxWrap hs_used + aFxWrap chunk_len) := by unfold inFix61; omega
    unfold aFxAddInt at hsum
    rw [aFxWrap_of_inFix61 hsum_in, aFxWrap_of_inFix61 hsum_in] at hsum
    exact ⟨hco0, hs2, hcl_lo, hsum, hlive⟩
  . intro h3
    unfold os_net_tcp_access_os_net_tcp_claimed_tx_ok_typed at h3
    unfold os_net_tcp_access_os_net_tcp_normal_cut_ok_typed at h3
    unfold os_net_tcp_access_os_net_tcp_orderly_close_ok_typed at h3
    dsimp only at h3
    simp only [dite_false_true, Bool.or_eq_true, decide_eq_true_eq] at h3
    rcases h3 with ⟨hst, hcls_lo, hcls_hi, _, _, _, hsid_eq, _, _, hrlo, hrhi, hrep, hhok, hauth, hretx⟩
    simp only [w0, w1, w2, w3, w5, w6, w7] at hst hcls_lo hcls_hi hhok
    have hlive : os_net_tcp_access_os_net_tcp_live_auth_ok_typed
        k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true := by
      split at hauth
      . simp only [dite_false_true] at hauth; exact hauth.2.2
      . simp only [dite_false_true] at hauth; exact hauth.2
    have hrx : aFxWrap is_retx ≠ 0 ->
        aFxWrap is_retx = 1 /\ aFxWrap seg_len <= aFxWrap dif /\
        0 <= aFxWrap retx_cnt /\ aFxWrap retx_cnt <= 8 := by
      intro hne
      rw [dite_eq_right (by rw [w0]; exact hne)] at hretx
      simp only [Bool.and_eq_true, dite_false_true, decide_eq_true_eq] at hretx
      rw [w0, w1, w8] at hretx
      exact ⟨hretx.1.1.1.1, hretx.1.1.2, hretx.1.2, hretx.2⟩
    refine ⟨?_, ?_, hcls_lo, hcls_hi, hsid_eq, hrlo, hrhi, hrep, hhok, hrx, hlive⟩
    . rcases hst with (h | h) | ((h | h) | h) <;> omega
    . rcases hst with (h | h) | ((h | h) | h) <;> omega
  . intro h4
    unfold os_net_tcp_access_os_net_tcp_ctrl_emit_ok_typed at h4
    unfold os_net_tcp_access_os_net_tcp_normal_cut_ok_typed at h4
    unfold os_net_tcp_access_os_net_tcp_orderly_close_ok_typed at h4
    simp only [dite_false_true, dite_true_true, Bool.or_eq_true, decide_eq_true_eq] at h4
    simp only [w0, w1, w2, w3, w4, w5, w6, w7] at h4
    rcases h4 with ⟨hpl, hcb, harm⟩
    rcases harm with ⟨_, hs, _, _, hlive⟩ | ⟨hs, _, hlive⟩
    . refine ⟨hpl, hcb, ?_, ?_, ?_, hlive⟩ <;> (rcases hs with h | h <;> omega)
    . refine ⟨hpl, hcb, ?_, ?_, ?_, hlive⟩ <;> (rcases hs with ((h | h) | h) | h <;> omega)
  . intro h4b
    unfold os_net_tcp_access_os_net_tcp_session_ctl_ok_typed at h4b
    unfold os_net_tcp_access_os_net_tcp_normal_cut_ok_typed at h4b
    unfold os_net_tcp_access_os_net_tcp_orderly_close_ok_typed at h4b
    simp only [dite_false_true, dite_true_true, Bool.or_eq_true, decide_eq_true_eq] at h4b
    simp only [w0, w1, w2, w3, w5, w6, w7, w256] at h4b
    rcases h4b with ⟨hpl_lo, hpl_hi, hinv, harm⟩
    have hlive : os_net_tcp_access_os_net_tcp_live_auth_ok_typed
        k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp = true := by
      rcases harm with ⟨_, _, _, _, hl⟩ | ⟨_, _, hl⟩ <;> exact hl
    exact ⟨hpl_lo, hpl_hi, hinv, hlive⟩
  . intro hl
    unfold os_net_tcp_access_os_net_tcp_live_auth_ok_typed at hl
    simp only [dite_false_true] at hl
    simp only [w0, w1, wmaxid] at hl
    rcases hl with ⟨hk14, hanc, _, hsse_lt, hsse_eq, hogen, hquar, _, hsne_eq, _, hsie_eq, hiup, htgm, hlease⟩
    exact ⟨hk14, hanc, hsse_lt, hsse_eq, hogen, hquar, hsne_eq, hsie_eq, hiup, htgm, hlease⟩

-- ---------------------------------------------------------------------------
-- NT4-Tombstone: Permit 5 (TW-TOMBSTONE-ACK) With Live Lease Deadline
-- ---------------------------------------------------------------------------

theorem NT4_Tombstone_tw_ack
    (quar ifc_up ifc_ep live_ifc_ep now_ms tw_exp_ms slot_rev anc_alive eff_lease ctrl_b : Int) :
    os_net_tcp_access_os_net_tcp_tw_ack_ok_typed
      quar ifc_up ifc_ep live_ifc_ep now_ms tw_exp_ms slot_rev anc_alive eff_lease ctrl_b = true ->
    aFxWrap quar = 0 /\ aFxWrap ifc_up = 1 /\ aFxWrap ifc_ep = aFxWrap live_ifc_ep /\
    aFxWrap now_ms < aFxWrap tw_exp_ms /\ aFxWrap slot_rev = 0 /\ aFxWrap anc_alive = 1 /\
    (aFxWrap eff_lease = 0 \/ (1 <= aFxWrap now_ms /\ aFxWrap now_ms <= aFxWrap eff_lease)) /\
    aFxWrap ctrl_b >= 1 := by
  intro h
  unfold os_net_tcp_access_os_net_tcp_tw_ack_ok_typed at h
  simp only [dite_false_true, decide_eq_true_eq] at h
  simp only [w0, w1] at h
  rcases h with ⟨hq, hiup, _, hiep, _, _, hlt, hsrev, hanc, hlease, hcb⟩
  unfold os_net_tcp_access_os_net_tcp_lease_ok_typed at hlease
  simp only [dite_false_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlease
  simp only [w0, w1] at hlease
  exact ⟨hq, hiup, hiep, hlt, hsrev, hanc, hlease.2.2, hcb⟩

-- ---------------------------------------------------------------------------
-- NT4-Total: Total Reachable-State Permit Coverage & Exhausted-Budget no-output
-- ---------------------------------------------------------------------------

private theorem classify_permit_bounds (state conn_open is_tls out_kind ctrl_b : Int) :
    0 <= os_net_tcp_access_os_net_tcp_classify_permit_typed state conn_open is_tls out_kind ctrl_b /\
    os_net_tcp_access_os_net_tcp_classify_permit_typed state conn_open is_tls out_kind ctrl_b <= 7 := by
  unfold os_net_tcp_access_os_net_tcp_classify_permit_typed
  repeat (first | apply dite_bounds | exact ⟨by omega, by omega⟩)

theorem NT4_Total_reachable_permit_coverage
    (state conn_open is_tls out_kind ctrl_b : Int)
    (hreach : os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls = true) :
    let p := os_net_tcp_access_os_net_tcp_classify_permit_typed state conn_open is_tls out_kind ctrl_b
    (0 <= p /\ p <= 7) /\
    (aFxWrap state = 2 /\ aFxWrap is_tls = 0 -> aFxWrap conn_open = 1) /\
    (aFxWrap state = 5 -> aFxWrap conn_open = 1) /\
    ((aFxWrap state = 0 \/ aFxWrap out_kind = 0) -> p = 0) /\
    (((aFxWrap out_kind = 1 \/ aFxWrap out_kind = 6) /\ aFxWrap ctrl_b <= 0) -> p = 0) /\
    ((1 <= aFxWrap state /\ aFxWrap state <= 7 /\ aFxWrap out_kind = 1 /\ aFxWrap ctrl_b >= 1) ->
      p = 1 \/ p = 5) /\
    ((aFxWrap state = 8 /\ aFxWrap out_kind = 6 /\ aFxWrap ctrl_b >= 1) -> p = 7) := by
  have hr := hreach
  unfold os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed at hr
  simp only [os_net_tcp_access_os_net_tcp_flag_p_typed, dite_false_true,
             Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨hs_lo, hs_hi, hco, htl, hcond⟩
  simp only [w0, w1, w8] at hs_lo hs_hi hco htl
  have hplain : aFxWrap state = 2 /\ aFxWrap is_tls = 0 -> aFxWrap conn_open = 1 := by
    intro ⟨hs2, ht0⟩
    rw [dite_eq_right (by simp only [w0, w1, w3, w4, w6, w7, w8]; omega),
        dite_eq_left (by rw [w2]; exact hs2)] at hcond
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
    rw [w1, ht0] at hcond
    omega
  have hcw : aFxWrap state = 5 -> aFxWrap conn_open = 1 := by
    intro hs5
    rw [dite_eq_right (by simp only [w0, w1, w3, w4, w6, w7, w8]; omega),
        dite_eq_right (by rw [w2]; omega),
        dite_eq_left (by rw [w5]; exact hs5)] at hcond
    simp only [decide_eq_true_eq] at hcond
    rw [w1] at hcond
    exact hcond
  refine ⟨classify_permit_bounds state conn_open is_tls out_kind ctrl_b, hplain, hcw, ?_, ?_, ?_, ?_⟩
  . intro h0
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed
    rw [dite_eq_left (by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rw [w0]
      rcases h0 with hs0 | ho0
      . left; right; exact hs0
      . right; exact ho0)]
  . intro ⟨hok, hcb⟩
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed
    split
    . rfl
    . rcases hok with h1 | h6
      . rw [dite_eq_left (by rw [w1]; exact h1), dite_eq_left (by rw [w0]; exact hcb)]
      . rw [dite_eq_right (by rw [w1]; omega), dite_eq_right (by rw [w2]; omega),
            dite_eq_right (by rw [w3]; omega), dite_eq_right (by rw [w4]; omega),
            dite_eq_right (by rw [w5]; omega), dite_eq_left (by rw [w6]; exact h6),
            dite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [w1, w8]; omega)]
  . intro ⟨h1, h7, hok1, hcb1⟩
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed
    have hnot_guard : ¬ (((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                          decide (aFxWrap state = aFxWrap 0) ||
                          decide (aFxWrap out_kind = aFxWrap 0)) = true) := by
      rw [hreach]
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
      rw [w0]
      omega
    rw [dite_eq_right hnot_guard, dite_eq_left (by rw [w1]; exact hok1), dite_eq_right (by rw [w0]; omega)]
    rcases hco with hc0 | hc1
    . by_cases hs12 : aFxWrap state = 1 \/ aFxWrap state = 2
      . left
        rw [dite_eq_left (by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          rw [w0, w1, w2]
          exact ⟨hc0, hs12⟩)]
      . have h3467 : aFxWrap state = 3 \/ aFxWrap state = 4 \/ aFxWrap state = 6 \/ aFxWrap state = 7 := by
          by_cases hs5 : aFxWrap state = 5
          . have := hcw hs5; omega
          . omega
        right
        rw [dite_eq_right (by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; rw [w0, w1, w2]; omega)]
        rw [dite_eq_left (by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          rw [w1, w2, w3, w4, w5, w6, w7]
          omega)]
    . have hs25 : aFxWrap state = 2 \/ aFxWrap state = 5 := by
        by_cases h2 : aFxWrap state = 2
        . exact Or.inl h2
        . by_cases h5 : aFxWrap state = 5
          . exact Or.inr h5
          . exfalso
            have hcond_other :
                (((((aFxWrap state = aFxWrap 0 \/ aFxWrap state = aFxWrap 1) \/
                    aFxWrap state = aFxWrap 3) \/ aFxWrap state = aFxWrap 4) \/
                    aFxWrap state = aFxWrap 6) \/ aFxWrap state = aFxWrap 7) \/
                    aFxWrap state = aFxWrap 8 := by
              rw [w0, w1, w3, w4, w6, w7, w8]; omega
            rw [dite_eq_left hcond_other] at hcond
            simp only [decide_eq_true_eq] at hcond
            rw [w0] at hcond
            omega
      right
      rw [dite_eq_right (by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; rw [w0, w1, w2]; omega)]
      rw [dite_eq_left (by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rw [w1, w2, w3, w4, w5, w6, w7]
        omega)]
  . intro ⟨hs8, hok6, hcb1⟩
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed
    have hnot_guard : ¬ (((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                          decide (aFxWrap state = aFxWrap 0) ||
                          decide (aFxWrap out_kind = aFxWrap 0)) = true) := by
      rw [hreach]
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
      rw [w0]
      omega
    rw [dite_eq_right hnot_guard,
        dite_eq_right (by rw [w1]; omega), dite_eq_right (by rw [w2]; omega),
        dite_eq_right (by rw [w3]; omega), dite_eq_right (by rw [w4]; omega),
        dite_eq_right (by rw [w5]; omega), dite_eq_left (by rw [w6]; exact hok6),
        dite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [w1, w8]; exact ⟨hs8, hcb1⟩)]

-- NT4-Total Preservation: state_step + conn_open_step preserve reachable_tuple_p across ALL transitions.
theorem NT4_Total_step_preserves_reachable
    (state conn_open is_tls ev sub : Int)
    (hreach : os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls = true) :
    os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed
      (os_net_tcp_access_os_net_tcp_state_step_typed state ev sub)
      (os_net_tcp_access_os_net_tcp_conn_open_step_typed state conn_open is_tls ev sub)
      is_tls = true := by
  have hr := hreach
  unfold os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed at hr
  simp only [os_net_tcp_access_os_net_tcp_flag_p_typed, dite_false_true,
             Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨_, _, hco, htl, _⟩
  rw [w0, w1] at hco htl
  have hsb := state_step_bounds state ev sub
  let nxt := os_net_tcp_access_os_net_tcp_state_step_typed state ev sub
  have hnw : aFxWrap nxt = nxt := aFxWrap_of_inFix61 (by unfold inFix61; omega)
  have hstep_eq : os_net_tcp_access_os_net_tcp_conn_open_step_typed state conn_open is_tls ev sub =
      (if nxt = 2 then
         (if aFxWrap state = 1 then (if aFxWrap is_tls = 0 then 1 else 0)
          else (if aFxWrap is_tls = 0 then 1 else conn_open))
       else if nxt = 5 then 1 else 0) := by
    unfold os_net_tcp_access_os_net_tcp_conn_open_step_typed
    change (if _h : aFxWrap nxt = aFxWrap 2 then
              if _h : aFxWrap state = aFxWrap 1 then
                if _h : aFxWrap is_tls = aFxWrap 0 then 1 else 0
              else if _h : aFxWrap is_tls = aFxWrap 0 then 1 else conn_open
            else if _h : aFxWrap nxt = aFxWrap 5 then 1 else 0) = _
    rw [hnw, w0, w1, w2, w5]
    by_cases h2 : nxt = 2
    . rw [dite_eq_left h2, ite_eq_left h2]
      by_cases hs1 : aFxWrap state = 1
      . rw [dite_eq_left hs1, ite_eq_left hs1]
        by_cases ht0 : aFxWrap is_tls = 0
        . rw [dite_eq_left ht0, ite_eq_left ht0]
        . rw [dite_eq_right ht0, ite_eq_right ht0]
      . rw [dite_eq_right hs1, ite_eq_right hs1]
        by_cases ht0 : aFxWrap is_tls = 0
        . rw [dite_eq_left ht0, ite_eq_left ht0]
        . rw [dite_eq_right ht0, ite_eq_right ht0]
    . rw [dite_eq_right h2, ite_eq_right h2]
      by_cases h5 : nxt = 5
      . rw [dite_eq_left h5, ite_eq_left h5]
      . rw [dite_eq_right h5, ite_eq_right h5]
  change os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed nxt
    (os_net_tcp_access_os_net_tcp_conn_open_step_typed state conn_open is_tls ev sub) is_tls = true
  rw [hstep_eq]
  unfold os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed
  simp only [os_net_tcp_access_os_net_tcp_flag_p_typed, dite_false_true,
             Bool.or_eq_true, decide_eq_true_eq]
  rw [hnw, w0, w1, w8]
  refine ⟨hsb.1, hsb.2, ?_, htl, ?_⟩
  . by_cases h2 : nxt = 2
    . rw [ite_eq_left h2]
      by_cases hs1 : aFxWrap state = 1
      . rw [ite_eq_left hs1]
        by_cases ht0 : aFxWrap is_tls = 0
        . rw [ite_eq_left ht0, w1]; exact Or.inr rfl
        . rw [ite_eq_right ht0, w0]; exact Or.inl rfl
      . rw [ite_eq_right hs1]
        by_cases ht0 : aFxWrap is_tls = 0
        . rw [ite_eq_left ht0, w1]; exact Or.inr rfl
        . rw [ite_eq_right ht0]; exact hco
    . rw [ite_eq_right h2]
      by_cases h5 : nxt = 5
      . rw [ite_eq_left h5, w1]; exact Or.inr rfl
      . rw [ite_eq_right h5, w0]; exact Or.inl rfl
  . by_cases h2 : nxt = 2
    . rw [ite_eq_left h2,
          dite_eq_right (by simp only [w0, w1, w3, w4, w6, w7, w8]; omega),
          dite_eq_left (by rw [w2]; exact h2)]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases ht0 : aFxWrap is_tls = 0
      . by_cases hs1 : aFxWrap state = 1
        . rw [ite_eq_left hs1, ite_eq_left ht0, w1]; exact Or.inl rfl
        . rw [ite_eq_right hs1, ite_eq_left ht0, w1]; exact Or.inl rfl
      . exact Or.inr (by omega)
    . rw [ite_eq_right h2]
      by_cases h5 : nxt = 5
      . rw [ite_eq_left h5,
            dite_eq_right (by simp only [w0, w1, w3, w4, w6, w7, w8]; omega),
            dite_eq_right (by rw [w2]; omega),
            dite_eq_left (by rw [w5]; exact h5)]
        simp only [decide_eq_true_eq, w1]
      . rw [ite_eq_right h5,
            dite_eq_left (by simp only [w0, w1, w3, w4, w6, w7, w8]; omega)]
        simp only [decide_eq_true_eq, w0]

-- NT4-Total Bridge: classify_permit = k + authority/bounds implies the real permit predicate k holds.
theorem NT4_Total_classify_implies_permit
    (state conn_open is_tls out_kind ctrl_b
     k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw : Int)
    (hnorm : os_net_tcp_access_os_net_tcp_normal_cut_ok_typed
               k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc = true)
    (hord : os_net_tcp_access_os_net_tcp_orderly_close_ok_typed
              k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp ccw = true) :
    let p := os_net_tcp_access_os_net_tcp_classify_permit_typed state conn_open is_tls out_kind ctrl_b
    (p = 1 ->
      os_net_tcp_access_os_net_tcp_setup_ctrl_ok_typed state conn_open 0 ctrl_b
        k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc = true) /\
    (p = 5 ->
      os_net_tcp_access_os_net_tcp_ctrl_emit_ok_typed state conn_open 0 ctrl_b
        k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw = true) /\
    (forall chunk_len hs_used : Int,
      p = 2 -> 1 <= aFxWrap chunk_len -> aFxWrap chunk_len <= 32768 ->
      0 <= aFxWrap hs_used -> aFxWrap hs_used <= 32768 ->
      aFxWrap hs_used + aFxWrap chunk_len <= 32768 ->
      os_net_tcp_access_os_net_tcp_tls_hs_ok_typed state conn_open chunk_len hs_used
        k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc = true) /\
    (forall pay_len : Int,
      p = 6 -> 1 <= aFxWrap pay_len -> aFxWrap pay_len <= 256 ->
      os_net_tcp_access_os_net_tcp_session_ctl_ok_typed state conn_open pay_len 0
        k14 anc sse lse ogen quar sne lne sie lie iup tgm now lexp opnc cnc ccw = true) := by
  have h15 : forall k : Int, (k = 1 \/ k = 5) ->
      os_net_tcp_access_os_net_tcp_classify_permit_typed state conn_open is_tls out_kind ctrl_b = k ->
      aFxWrap out_kind = 1 /\ aFxWrap ctrl_b >= 1 := by
    intro k hk hp
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed at hp
    by_cases hg : ((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                   decide (aFxWrap state = aFxWrap 0) || decide (aFxWrap out_kind = aFxWrap 0)) = true
    . rw [dite_eq_left hg] at hp; omega
    . rw [dite_eq_right hg] at hp
      by_cases ho1 : aFxWrap out_kind = aFxWrap 1
      . rw [dite_eq_left ho1] at hp
        by_cases hcb : aFxWrap ctrl_b <= aFxWrap 0
        . rw [dite_eq_left hcb] at hp; omega
        . rw [w0] at hcb; rw [w1] at ho1; exact ⟨ho1, by omega⟩
      . rw [dite_eq_right ho1] at hp
        by_cases ho2 : aFxWrap out_kind = aFxWrap 2
        . rw [dite_eq_left ho2] at hp; split at hp <;> omega
        . rw [dite_eq_right ho2] at hp
          by_cases ho3 : aFxWrap out_kind = aFxWrap 3
          . rw [dite_eq_left ho3] at hp; split at hp <;> omega
          . rw [dite_eq_right ho3] at hp
            by_cases ho4 : aFxWrap out_kind = aFxWrap 4
            . rw [dite_eq_left ho4] at hp; split at hp <;> omega
            . rw [dite_eq_right ho4] at hp
              by_cases ho5 : aFxWrap out_kind = aFxWrap 5
              . rw [dite_eq_left ho5] at hp; split at hp <;> omega
              . rw [dite_eq_right ho5] at hp
                by_cases ho6 : aFxWrap out_kind = aFxWrap 6
                . rw [dite_eq_left ho6] at hp; split at hp <;> omega
                . rw [dite_eq_right ho6] at hp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  . intro hp1
    have ⟨ho1, hcb1⟩ := h15 1 (Or.inl rfl) hp1
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed at hp1
    by_cases hg : ((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                   decide (aFxWrap state = aFxWrap 0) || decide (aFxWrap out_kind = aFxWrap 0)) = true
    . rw [dite_eq_left hg] at hp1; omega
    . rw [dite_eq_right hg, dite_eq_left (by rw [w1]; exact ho1), dite_eq_right (by rw [w0]; omega)] at hp1
      by_cases hc1 : (decide (aFxWrap conn_open = aFxWrap 0) &&
                      (decide (aFxWrap state = aFxWrap 1) || decide (aFxWrap state = aFxWrap 2))) = true
      . unfold os_net_tcp_access_os_net_tcp_setup_ctrl_ok_typed
        simp only [dite_false_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc1 ⊢
        simp only [w0, w1, w2] at hc1 ⊢
        exact ⟨hc1.1, hc1.2, trivial, hcb1, hnorm⟩
      . rw [dite_eq_right hc1] at hp1; split at hp1 <;> omega
  . intro hp5
    have ⟨ho1, hcb1⟩ := h15 5 (Or.inr rfl) hp5
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed at hp5
    by_cases hg : ((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                   decide (aFxWrap state = aFxWrap 0) || decide (aFxWrap out_kind = aFxWrap 0)) = true
    . rw [dite_eq_left hg] at hp5; omega
    . rw [dite_eq_right hg, dite_eq_left (by rw [w1]; exact ho1), dite_eq_right (by rw [w0]; omega)] at hp5
      by_cases hc1 : (decide (aFxWrap conn_open = aFxWrap 0) &&
                      (decide (aFxWrap state = aFxWrap 1) || decide (aFxWrap state = aFxWrap 2))) = true
      . rw [dite_eq_left hc1] at hp5; omega
      . rw [dite_eq_right hc1] at hp5
        by_cases hc5 : (((((decide (aFxWrap conn_open = aFxWrap 1) &&
                            (decide (aFxWrap state = aFxWrap 2) || decide (aFxWrap state = aFxWrap 5))) ||
                           decide (aFxWrap state = aFxWrap 3)) ||
                          decide (aFxWrap state = aFxWrap 4)) ||
                         decide (aFxWrap state = aFxWrap 6)) ||
                        decide (aFxWrap state = aFxWrap 7)) = true
        . unfold os_net_tcp_access_os_net_tcp_ctrl_emit_ok_typed
          simp only [dite_false_true, dite_true_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc5 ⊢
          simp only [w1, w2, w3, w4, w5, w6, w7] at hc5 ⊢
          refine ⟨trivial, hcb1, ?_⟩
          rcases hc5 with (((⟨hco1, hs25⟩ | hs3) | hs4) | hs6) | hs7
          . exact Or.inl ⟨hco1, hs25, hnorm⟩
          . exact Or.inr ⟨Or.inl (Or.inl (Or.inl hs3)), hord⟩
          . exact Or.inr ⟨Or.inl (Or.inl (Or.inr hs4)), hord⟩
          . exact Or.inr ⟨Or.inl (Or.inr hs6), hord⟩
          . exact Or.inr ⟨Or.inr hs7, hord⟩
        . rw [dite_eq_right hc5] at hp5; omega
  . intro chunk_len hs_used hp2 hcl_lo hcl_hi hhs_lo hhs_hi hsum
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed at hp2
    by_cases hg : ((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                   decide (aFxWrap state = aFxWrap 0) || decide (aFxWrap out_kind = aFxWrap 0)) = true
    . rw [dite_eq_left hg] at hp2; omega
    . rw [dite_eq_right hg] at hp2
      by_cases ho1 : aFxWrap out_kind = aFxWrap 1
      . rw [dite_eq_left ho1] at hp2; split at hp2; omega; split at hp2; omega; split at hp2 <;> omega
      . rw [dite_eq_right ho1] at hp2
        by_cases ho2 : aFxWrap out_kind = aFxWrap 2
        . rw [dite_eq_left ho2] at hp2
          by_cases hc2 : ((decide (aFxWrap state = aFxWrap 2) && decide (aFxWrap conn_open = aFxWrap 0)) &&
                          decide (aFxWrap is_tls = aFxWrap 1)) = true
          . unfold os_net_tcp_access_os_net_tcp_tls_hs_ok_typed
            simp only [dite_false_true, Bool.and_eq_true, decide_eq_true_eq] at hc2 ⊢
            simp only [w0, w1, w2, w32768] at hc2 ⊢
            have hsin : inFix61 (aFxWrap hs_used + aFxWrap chunk_len) := by unfold inFix61; omega
            have hadd : aFxWrap (aFxAddInt hs_used chunk_len) = aFxWrap hs_used + aFxWrap chunk_len := by
              unfold aFxAddInt; rw [aFxWrap_of_inFix61 hsin, aFxWrap_of_inFix61 hsin]
            exact ⟨hc2.1.2, hc2.1.1, hcl_lo, hcl_hi, hhs_lo, hhs_hi, by rw [hadd]; exact hsum, hnorm⟩
          . rw [dite_eq_right hc2] at hp2; omega
        . rw [dite_eq_right ho2] at hp2
          by_cases ho3 : aFxWrap out_kind = aFxWrap 3
          . rw [dite_eq_left ho3] at hp2; split at hp2 <;> omega
          . rw [dite_eq_right ho3] at hp2
            by_cases ho4 : aFxWrap out_kind = aFxWrap 4
            . rw [dite_eq_left ho4] at hp2; split at hp2 <;> omega
            . rw [dite_eq_right ho4] at hp2
              by_cases ho5 : aFxWrap out_kind = aFxWrap 5
              . rw [dite_eq_left ho5] at hp2; split at hp2 <;> omega
              . rw [dite_eq_right ho5] at hp2
                by_cases ho6 : aFxWrap out_kind = aFxWrap 6
                . rw [dite_eq_left ho6] at hp2; split at hp2 <;> omega
                . rw [dite_eq_right ho6] at hp2; omega
  . intro pay_len hp6 hpl_lo hpl_hi
    unfold os_net_tcp_access_os_net_tcp_classify_permit_typed at hp6
    by_cases hg : ((!os_net_tcp_access_os_net_tcp_reachable_tuple_p_typed state conn_open is_tls) ||
                   decide (aFxWrap state = aFxWrap 0) || decide (aFxWrap out_kind = aFxWrap 0)) = true
    . rw [dite_eq_left hg] at hp6; omega
    . rw [dite_eq_right hg] at hp6
      by_cases ho1 : aFxWrap out_kind = aFxWrap 1
      . rw [dite_eq_left ho1] at hp6; split at hp6; omega; split at hp6; omega; split at hp6 <;> omega
      . rw [dite_eq_right ho1] at hp6
        by_cases ho2 : aFxWrap out_kind = aFxWrap 2
        . rw [dite_eq_left ho2] at hp6; split at hp6 <;> omega
        . rw [dite_eq_right ho2] at hp6
          by_cases ho3 : aFxWrap out_kind = aFxWrap 3
          . rw [dite_eq_left ho3] at hp6; split at hp6 <;> omega
          . rw [dite_eq_right ho3] at hp6
            by_cases ho4 : aFxWrap out_kind = aFxWrap 4
            . rw [dite_eq_left ho4] at hp6; split at hp6 <;> omega
            . rw [dite_eq_right ho4] at hp6
              by_cases ho5 : aFxWrap out_kind = aFxWrap 5
              . rw [dite_eq_left ho5] at hp6
                by_cases hc6 : (decide (aFxWrap is_tls = aFxWrap 1) &&
                                ((((decide (aFxWrap conn_open = aFxWrap 1) &&
                                    (decide (aFxWrap state = aFxWrap 2) || decide (aFxWrap state = aFxWrap 5))) ||
                                   decide (aFxWrap state = aFxWrap 3)) ||
                                  decide (aFxWrap state = aFxWrap 6)) ||
                                 decide (aFxWrap state = aFxWrap 7))) = true
                . unfold os_net_tcp_access_os_net_tcp_session_ctl_ok_typed
                  simp only [dite_false_true, dite_true_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc6 ⊢
                  simp only [w1, w2, w3, w5, w6, w7, w256] at hc6 ⊢
                  refine ⟨hpl_lo, hpl_hi, trivial, ?_⟩
                  rcases hc6.2 with ((⟨hco1, hs25⟩ | hs3) | hs6) | hs7
                  . exact Or.inl ⟨hco1, hs25, hnorm⟩
                  . exact Or.inr ⟨Or.inl (Or.inl hs3), hord⟩
                  . exact Or.inr ⟨Or.inl (Or.inr hs6), hord⟩
                  . exact Or.inr ⟨Or.inr hs7, hord⟩
                . rw [dite_eq_right hc6] at hp6; omega
              . rw [dite_eq_right ho5] at hp6
                by_cases ho6 : aFxWrap out_kind = aFxWrap 6
                . rw [dite_eq_left ho6] at hp6; split at hp6 <;> omega
                . rw [dite_eq_right ho6] at hp6; omega

-- ---------------------------------------------------------------------------
-- NT5: RFC 5961 Exact-Match RST Safety Across Synchronized States & RFC 1337 TW
-- ---------------------------------------------------------------------------

theorem NT5_rfc5961_exact_match_rst (state seg_seq rcv_nxt rcv_wnd : Int) :
    (aFxWrap state = 8 ->
      os_net_tcp_access_os_net_tcp_rst_action_typed state seg_seq rcv_nxt rcv_wnd = 0) /\
    (os_net_tcp_access_os_net_tcp_rst_action_typed state seg_seq rcv_nxt rcv_wnd = 2 ->
      2 <= aFxWrap state /\ aFxWrap state <= 7 /\
      os_net_tcp_access_os_net_tcp_u32_typed seg_seq = os_net_tcp_access_os_net_tcp_u32_typed rcv_nxt) /\
    (os_net_tcp_access_os_net_tcp_rst_action_typed state seg_seq rcv_nxt rcv_wnd = 1 ->
      2 <= aFxWrap state /\ aFxWrap state <= 7 /\ aFxWrap rcv_wnd > 0 /\
      os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_nxt seg_seq = true /\
      os_net_tcp_access_os_net_tcp_seq_lt_typed seg_seq
        (os_net_tcp_access_os_net_tcp_u32_typed (aFxAddInt rcv_nxt rcv_wnd)) = true) /\
    (¬ (2 <= aFxWrap state /\ aFxWrap state <= 7 /\ 0 <= aFxWrap rcv_wnd /\ aFxWrap rcv_wnd <= 65535 /\
        (os_net_tcp_access_os_net_tcp_u32_typed seg_seq = os_net_tcp_access_os_net_tcp_u32_typed rcv_nxt \/
         (aFxWrap rcv_wnd > 0 /\
          os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_nxt seg_seq = true /\
          os_net_tcp_access_os_net_tcp_seq_lt_typed seg_seq
            (os_net_tcp_access_os_net_tcp_u32_typed (aFxAddInt rcv_nxt rcv_wnd)) = true))) ->
      os_net_tcp_access_os_net_tcp_rst_action_typed state seg_seq rcv_nxt rcv_wnd = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  . intro h8
    unfold os_net_tcp_access_os_net_tcp_rst_action_typed
    rw [dite_eq_left (by rw [w8]; exact h8)]
  . intro h2
    unfold os_net_tcp_access_os_net_tcp_rst_action_typed at h2
    by_cases h8 : aFxWrap state = aFxWrap 8
    . rw [dite_eq_left h8] at h2; omega
    . rw [dite_eq_right h8] at h2
      by_cases hbad : ((decide (aFxWrap state < aFxWrap 2) || decide (aFxWrap state > aFxWrap 7)) ||
                       decide (aFxWrap rcv_wnd < aFxWrap 0) || decide (aFxWrap rcv_wnd > aFxWrap 65535)) = true
      . rw [dite_eq_left hbad] at h2; omega
      . rw [dite_eq_right hbad] at h2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rw [w0, w2, w7, w65535] at hbad
        by_cases heq : aFxWrap (os_net_tcp_access_os_net_tcp_u32_typed seg_seq) =
                       aFxWrap (os_net_tcp_access_os_net_tcp_u32_typed rcv_nxt)
        . rw [aFxWrap_of_inFix61 (u32_inFix61 seg_seq), aFxWrap_of_inFix61 (u32_inFix61 rcv_nxt)] at heq
          exact ⟨by omega, by omega, heq⟩
        . rw [dite_eq_right heq] at h2
          by_cases hchal : (if _h : aFxWrap rcv_wnd > aFxWrap 0 then
                              if _h : os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_nxt seg_seq = true then
                                os_net_tcp_access_os_net_tcp_seq_lt_typed seg_seq
                                  (os_net_tcp_access_os_net_tcp_u32_typed (aFxAddInt rcv_nxt rcv_wnd))
                              else false
                            else false) = true
          . rw [dite_eq_left hchal] at h2; omega
          . rw [dite_eq_right hchal] at h2; omega
  . intro h1
    unfold os_net_tcp_access_os_net_tcp_rst_action_typed at h1
    by_cases h8 : aFxWrap state = aFxWrap 8
    . rw [dite_eq_left h8] at h1; omega
    . rw [dite_eq_right h8] at h1
      by_cases hbad : ((decide (aFxWrap state < aFxWrap 2) || decide (aFxWrap state > aFxWrap 7)) ||
                       decide (aFxWrap rcv_wnd < aFxWrap 0) || decide (aFxWrap rcv_wnd > aFxWrap 65535)) = true
      . rw [dite_eq_left hbad] at h1; omega
      . rw [dite_eq_right hbad] at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rw [w0, w2, w7, w65535] at hbad
        by_cases heq : aFxWrap (os_net_tcp_access_os_net_tcp_u32_typed seg_seq) =
                       aFxWrap (os_net_tcp_access_os_net_tcp_u32_typed rcv_nxt)
        . rw [dite_eq_left heq] at h1; omega
        . rw [dite_eq_right heq] at h1
          by_cases hchal : (if _h : aFxWrap rcv_wnd > aFxWrap 0 then
                              if _h : os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_nxt seg_seq = true then
                                os_net_tcp_access_os_net_tcp_seq_lt_typed seg_seq
                                  (os_net_tcp_access_os_net_tcp_u32_typed (aFxAddInt rcv_nxt rcv_wnd))
                              else false
                            else false) = true
          . simp only [dite_false_true] at hchal
            rw [w0] at hchal
            exact ⟨by omega, by omega, hchal.1, hchal.2.1, hchal.2.2⟩
          . rw [dite_eq_right hchal] at h1; omega
  . intro hnot
    unfold os_net_tcp_access_os_net_tcp_rst_action_typed
    by_cases h8 : aFxWrap state = aFxWrap 8
    . rw [dite_eq_left h8]
    . rw [dite_eq_right h8]
      by_cases hbad : ((decide (aFxWrap state < aFxWrap 2) || decide (aFxWrap state > aFxWrap 7)) ||
                       decide (aFxWrap rcv_wnd < aFxWrap 0) || decide (aFxWrap rcv_wnd > aFxWrap 65535)) = true
      . rw [dite_eq_left hbad]
      . rw [dite_eq_right hbad]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rw [w0, w2, w7, w65535] at hbad
        by_cases heq : aFxWrap (os_net_tcp_access_os_net_tcp_u32_typed seg_seq) =
                       aFxWrap (os_net_tcp_access_os_net_tcp_u32_typed rcv_nxt)
        . exfalso
          rw [aFxWrap_of_inFix61 (u32_inFix61 seg_seq), aFxWrap_of_inFix61 (u32_inFix61 rcv_nxt)] at heq
          exact hnot ⟨by omega, by omega, by omega, by omega, Or.inl heq⟩
        . rw [dite_eq_right heq]
          by_cases hchal : (if _h : aFxWrap rcv_wnd > aFxWrap 0 then
                              if _h : os_net_tcp_access_os_net_tcp_seq_lt_typed rcv_nxt seg_seq = true then
                                os_net_tcp_access_os_net_tcp_seq_lt_typed seg_seq
                                  (os_net_tcp_access_os_net_tcp_u32_typed (aFxAddInt rcv_nxt rcv_wnd))
                              else false
                            else false) = true
          . exfalso
            simp only [dite_false_true] at hchal
            rw [w0] at hchal
            exact hnot ⟨by omega, by omega, by omega, by omega, Or.inr hchal⟩
          . rw [dite_eq_right hchal]

-- ---------------------------------------------------------------------------
-- NT6: Extracted OOO Reassembly Cap (<= 4 Segments & <= rx_cap - rx_credit_used)
-- ---------------------------------------------------------------------------

theorem NT6_ooo_reassembly_cap (ooo_count seg_len rx_used rx_cap overlaps : Int)
    (hrxu : 0 <= rx_used /\ rx_used <= rx_cap /\ rx_cap <= 65536) :
    os_net_tcp_access_os_net_tcp_ooo_admit_typed ooo_count seg_len rx_used rx_cap overlaps = true ->
    0 <= aFxWrap ooo_count /\ aFxWrap ooo_count + 1 <= 4 /\ aFxWrap overlaps = 0 /\
    1 <= aFxWrap seg_len /\ rx_used + aFxWrap seg_len <= rx_cap := by
  intro h
  have hrxu_in : inFix61 rx_used := by unfold inFix61; omega
  have hrxc_in : inFix61 rx_cap := by unfold inFix61; omega
  unfold os_net_tcp_access_os_net_tcp_ooo_admit_typed at h
  simp only [dite_false_true] at h
  rcases h with ⟨hc_lo, hc_hi, hov, hseg_lo, hrx⟩
  simp only [w0, w1, w4] at hc_lo hc_hi hov hseg_lo
  unfold os_net_tcp_access_os_net_tcp_rx_admit_typed at hrx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrx
  rw [aFxWrap_of_inFix61 hrxu_in, aFxWrap_of_inFix61 hrxc_in, w0, w65536] at hrx
  have hseg_hi : aFxWrap seg_len <= rx_cap := hrx.1.2
  have hsum_in : inFix61 (rx_used + aFxWrap seg_len) := by unfold inFix61; omega
  have hle := hrx.2
  unfold aFxAddInt at hle
  rw [aFxWrap_of_inFix61 hrxu_in, aFxWrap_of_inFix61 hsum_in, aFxWrap_of_inFix61 hsum_in] at hle
  exact ⟨hc_lo, by omega, hov, hseg_lo, hle⟩

-- ---------------------------------------------------------------------------
-- NT7: RTO Monotonic Bounded Backoff (200 <= rto' <= 60000 and rto' >= rto)
-- ---------------------------------------------------------------------------

theorem NT7_rto_monotonic_bounded_backoff (rto_ms : Int)
    (hrto : 200 <= rto_ms /\ rto_ms <= 60000) :
    let next := os_net_tcp_access_os_net_tcp_rto_backoff_typed rto_ms
    200 <= next /\ next <= 60000 /\ next >= rto_ms := by
  have hin : inFix61 rto_ms := by unfold inFix61; omega
  have hw : aFxWrap rto_ms = rto_ms := aFxWrap_of_inFix61 hin
  unfold os_net_tcp_access_os_net_tcp_rto_backoff_typed
  rw [dite_eq_right (by rw [hw, w200]; omega)]
  by_cases hge : rto_ms >= 30000
  . rw [dite_eq_left (by rw [hw, w30000]; exact hge)]; omega
  . rw [dite_eq_right (by rw [hw, w30000]; exact hge)]
    rw [aFxMulInt_of_inFix61 hin (by unfold inFix61; omega) (by unfold inFix61; omega)]
    omega

-- ---------------------------------------------------------------------------
-- NT8: MSS Clamping & Small-MSS Rejection Soundness (Incl. Off-Link IPv6)
-- ---------------------------------------------------------------------------

theorem NT8_mss_clamping_and_small_mss_rejection (family peer_mss eff_mtu : Int)
    (hpm : inFix61 peer_mss) (hmtu : inFix61 eff_mtu) :
    ((family = 4 /\ 576 <= eff_mtu /\ eff_mtu <= 65536) ->
      (peer_mss < 536 -> os_net_tcp_access_os_net_tcp_mss_clamp_typed 4 peer_mss eff_mtu = -1) /\
      (peer_mss >= 536 ->
        let m := os_net_tcp_access_os_net_tcp_mss_clamp_typed 4 peer_mss eff_mtu
        536 <= m /\ m <= peer_mss /\ m <= eff_mtu - 40 /\ m <= 1460)) /\
    ((family = 6 /\ 1280 <= eff_mtu /\ eff_mtu <= 65536) ->
      (peer_mss < 1220 -> os_net_tcp_access_os_net_tcp_mss_clamp_typed 6 peer_mss eff_mtu = -1) /\
      (peer_mss >= 1220 ->
        let m := os_net_tcp_access_os_net_tcp_mss_clamp_typed 6 peer_mss eff_mtu
        1220 <= m /\ m <= peer_mss /\ m <= eff_mtu - 60 /\ m <= 1440)) /\
    (forall ifc_mtu : Int, inFix61 ifc_mtu -> 1280 <= ifc_mtu ->
      os_net_tcp_access_os_net_tcp_eff_mtu_typed 6 ifc_mtu 1 = 1280 /\
      (peer_mss >= 1220 -> os_net_tcp_access_os_net_tcp_mss_clamp_typed 6 peer_mss 1280 = 1220)) := by
  have hpw := aFxWrap_of_inFix61 hpm
  have hmw := aFxWrap_of_inFix61 hmtu
  refine ⟨?_, ?_, ?_⟩
  . intro ⟨_, hlo, hhi⟩
    constructor
    . intro hlt
      unfold os_net_tcp_access_os_net_tcp_mss_clamp_typed
      rw [dite_eq_left (rfl : aFxWrap 4 = aFxWrap 4),
          dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq, hmw, hpw, w576, w536]; right; exact hlt)]
    . intro hge
      unfold os_net_tcp_access_os_net_tcp_mss_clamp_typed
      rw [dite_eq_left (rfl : aFxWrap 4 = aFxWrap 4),
          dite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, hmw, hpw, w576, w536]; omega)]
      dsimp only
      have hsub_in : inFix61 (eff_mtu - 40) := by unfold inFix61; omega
      have hsub_eq : aFxSubInt eff_mtu 40 = eff_mtu - 40 :=
        aFxSubInt_of_inFix61 hmtu (by unfold inFix61; omega) hsub_in
      rw [hsub_eq]
      have hsub_w : aFxWrap (eff_mtu - 40) = eff_mtu - 40 := aFxWrap_of_inFix61 hsub_in
      by_cases hgt : eff_mtu - 40 > 1460
      . have hcap : (if _h : aFxWrap (eff_mtu - 40) > aFxWrap 1460 then (1460 : Int) else eff_mtu - 40) = 1460 :=
          dite_eq_left (by rw [hsub_w, w1460]; exact hgt)
        rw [hcap]
        by_cases hlt : peer_mss < 1460
        . rw [dite_eq_left (by rw [hpw, w1460]; exact hlt)]; omega
        . rw [dite_eq_right (by rw [hpw, w1460]; exact hlt)]; omega
      . have hcap : (if _h : aFxWrap (eff_mtu - 40) > aFxWrap 1460 then (1460 : Int) else eff_mtu - 40) = eff_mtu - 40 :=
          dite_eq_right (by rw [hsub_w, w1460]; exact hgt)
        rw [hcap]
        by_cases hlt : peer_mss < eff_mtu - 40
        . rw [dite_eq_left (by rw [hpw, hsub_w]; exact hlt)]; omega
        . rw [dite_eq_right (by rw [hpw, hsub_w]; exact hlt)]; omega
  . intro ⟨_, hlo, hhi⟩
    constructor
    . intro hlt
      unfold os_net_tcp_access_os_net_tcp_mss_clamp_typed
      rw [dite_eq_right (by rw [w6, w4]; omega), dite_eq_left (rfl : aFxWrap 6 = aFxWrap 6),
          dite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; rw [hmw, hpw, w1280, w1220]; right; exact hlt)]
    . intro hge
      unfold os_net_tcp_access_os_net_tcp_mss_clamp_typed
      rw [dite_eq_right (by rw [w6, w4]; omega), dite_eq_left (rfl : aFxWrap 6 = aFxWrap 6),
          dite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; rw [hmw, hpw, w1280, w1220]; omega)]
      dsimp only
      have hsub_in : inFix61 (eff_mtu - 60) := by unfold inFix61; omega
      have hsub_eq : aFxSubInt eff_mtu 60 = eff_mtu - 60 :=
        aFxSubInt_of_inFix61 hmtu (by unfold inFix61; omega) hsub_in
      rw [hsub_eq]
      have hsub_w : aFxWrap (eff_mtu - 60) = eff_mtu - 60 := aFxWrap_of_inFix61 hsub_in
      by_cases hgt : eff_mtu - 60 > 1440
      . have hcap : (if _h : aFxWrap (eff_mtu - 60) > aFxWrap 1440 then (1440 : Int) else eff_mtu - 60) = 1440 :=
          dite_eq_left (by rw [hsub_w, w1440]; exact hgt)
        rw [hcap]
        by_cases hlt : peer_mss < 1440
        . rw [dite_eq_left (by rw [hpw, w1440]; exact hlt)]; omega
        . rw [dite_eq_right (by rw [hpw, w1440]; exact hlt)]; omega
      . have hcap : (if _h : aFxWrap (eff_mtu - 60) > aFxWrap 1440 then (1440 : Int) else eff_mtu - 60) = eff_mtu - 60 :=
          dite_eq_right (by rw [hsub_w, w1440]; exact hgt)
        rw [hcap]
        by_cases hlt : peer_mss < eff_mtu - 60
        . rw [dite_eq_left (by rw [hpw, hsub_w]; exact hlt)]; omega
        . rw [dite_eq_right (by rw [hpw, hsub_w]; exact hlt)]; omega
  . intro ifc_mtu him h1280
    have hiw := aFxWrap_of_inFix61 him
    constructor
    . unfold os_net_tcp_access_os_net_tcp_eff_mtu_typed
      rw [dite_eq_right (by rw [w6, w4]; omega), dite_eq_left (rfl : aFxWrap 6 = aFxWrap 6),
          dite_eq_right (by rw [hiw, w1280]; omega), dite_eq_left (rfl : aFxWrap 1 = aFxWrap 1)]
    . intro hge
      unfold os_net_tcp_access_os_net_tcp_mss_clamp_typed
      rw [dite_eq_right (by rw [w6, w4]; omega), dite_eq_left (rfl : aFxWrap 6 = aFxWrap 6),
          dite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; rw [hpw, w1280, w1220]; omega)]
      dsimp only
      have h1220 : aFxSubInt 1280 60 = 1220 := rfl
      rw [h1220]
      have hcap : (if _h : aFxWrap 1220 > aFxWrap 1440 then (1440 : Int) else 1220) = 1220 :=
        dite_eq_right (by rw [w1220, w1440]; omega)
      rw [hcap, dite_eq_right (by rw [hpw, w1220]; omega)]

-- ---------------------------------------------------------------------------
-- RFC 5681 Piecewise IW & Congestion Control Step Safety Witness
-- ---------------------------------------------------------------------------

theorem NT_cc_step_rfc5681_witness :
    os_net_tcp_access_os_net_tcp_iw_typed 1220 65536 = 3660 /\
    os_net_tcp_access_os_net_tcp_iw_typed 1095 65536 = 4380 /\
    os_net_tcp_access_os_net_tcp_iw_typed 1460 65536 = 4380 /\
    os_net_tcp_access_os_net_tcp_iw_typed 1460 2048 = 2048 /\
    os_net_tcp_access_os_net_tcp_cc_step_typed 2 4380 65536 0 4380 1460 65536 = 1460 /\
    os_net_tcp_access_os_net_tcp_cc_step_typed 1 8760 65536 0 8760 1460 65536 = 4380 := by
  decide

end OsNetTcpSafety

#print axioms OsNetTcpSafety.NT1_valid_client_transitions_and_gen_bump
#print axioms OsNetTcpSafety.NT2_isn_entropy_and_tombstone_reservation
#print axioms OsNetTcpSafety.NT3_conserved_ledger_and_single_window
#print axioms OsNetTcpSafety.NT4_Active_disjoint_permits
#print axioms OsNetTcpSafety.NT4_Tombstone_tw_ack
#print axioms OsNetTcpSafety.NT4_Total_reachable_permit_coverage
#print axioms OsNetTcpSafety.NT4_Total_step_preserves_reachable
#print axioms OsNetTcpSafety.NT4_Total_classify_implies_permit
#print axioms OsNetTcpSafety.NT5_rfc5961_exact_match_rst
#print axioms OsNetTcpSafety.NT6_ooo_reassembly_cap
#print axioms OsNetTcpSafety.NT7_rto_monotonic_bounded_backoff
#print axioms OsNetTcpSafety.NT8_mss_clamping_and_small_mss_rejection
#print axioms OsNetTcpSafety.NT_cc_step_rfc5681_witness
