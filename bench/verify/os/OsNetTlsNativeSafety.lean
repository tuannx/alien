-- @alien-proof: extracted
/-
  OsNetTlsNativeSafety: universal Lean 4 safety theorems TL1..TL8 for the zero-import
  AlienNet v3 scalar native TLS 1.3 decision kernel
  (lib/os/net_tls_access.aln -> bench/verify/os/OsNetTlsNativeExtracted.lean).
  Specification: docs/ALIEN-OS-NETWORKING-V3-DESIGN.md Sections 4.1, 4.4, 7.1.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetTlsNativeExtracted

open AlienPrelude
open OsNetTlsNativeExtracted

namespace OsNetTlsNativeSafety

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

private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w6 : aFxWrap 6 = 6 := rfl
private theorem wchacha : aFxWrap 281474976710655 = 281474976710655 := rfl
private theorem wmaxid : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem dite_false_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then b else false) = true) <-> (P /\ b = true) := by
  by_cases h : P <;> simp [h]

private theorem dite_true_eq_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then true else b) = true) <-> (P \/ b = true) := by
  by_cases h : P <;> simp [h]

private theorem flag_iff {x : Int} (hx : inFix61 x) :
    os_net_tls_access_os_net_tls_flag_p_typed x = true <-> (x = 0 \/ x = 1) := by
  simp only [os_net_tls_access_os_net_tls_flag_p_typed, aFxWrap_of_inFix61 hx, w0, w1,
             Bool.or_eq_true, decide_eq_true_eq]

private theorem state_ok_iff {s : Int} (hs : inFix61 s) :
    os_net_tls_access_os_net_tls_state_ok_typed s = true <-> (0 <= s /\ s <= 6) := by
  simp only [os_net_tls_access_os_net_tls_state_ok_typed, os_net_tls_access_tls_init_typed,
             os_net_tls_access_tls_scrubbed_abort_typed, aFxWrap_of_inFix61 hs, w0, w6,
             dite_false_true, decide_eq_true_eq]

private theorem terminal_iff {s : Int} (hs : inFix61 s) :
    os_net_tls_access_os_net_tls_terminal_p_typed s = true <-> (s = 5 \/ s = 6) := by
  simp only [os_net_tls_access_os_net_tls_terminal_p_typed, os_net_tls_access_tls_closed_typed,
             os_net_tls_access_tls_scrubbed_abort_typed, aFxWrap_of_inFix61 hs, w5, w6,
             dite_true_eq_true, decide_eq_true_eq]

-- ---------------------------------------------------------------------------
-- TL6: Monotonic TLS 1.3 Lifecycle & Zero Terminal Resurrection
-- ---------------------------------------------------------------------------

theorem TL6_state_step_monotonic_and_no_terminal_resurrection
    (cur_state next_state scrubbed : Int)
    (hc : inFix61 cur_state) (hn : inFix61 next_state) (hs : inFix61 scrubbed) :
    os_net_tls_access_os_net_tls_state_step_typed cur_state next_state scrubbed = true ->
    0 <= cur_state /\ cur_state <= next_state /\ next_state <= 6 /\
    (scrubbed = 0 \/ scrubbed = 1) /\
    ((cur_state = 5 \/ cur_state = 6) -> next_state = cur_state /\ scrubbed = 1) /\
    ((next_state = 5 \/ next_state = 6) -> scrubbed = 1) := by
  intro h
  unfold os_net_tls_access_os_net_tls_state_step_typed at h
  by_cases hdom : os_net_tls_access_os_net_tls_state_ok_typed cur_state = true /\
                  os_net_tls_access_os_net_tls_state_ok_typed next_state = true /\
                  os_net_tls_access_os_net_tls_flag_p_typed scrubbed = true
  . rcases hdom with ⟨hc_ok, hn_ok, hs_ok⟩
    have hc_b := (state_ok_iff hc).mp hc_ok
    have hn_b := (state_ok_iff hn).mp hn_ok
    have hs_b := (flag_iff hs).mp hs_ok
    simp only [hc_ok, hn_ok, hs_ok, ↓reduceDIte, Bool.not_true, Bool.false_eq_true] at h
    by_cases hct : os_net_tls_access_os_net_tls_terminal_p_typed cur_state = true
    . simp only [hct, ↓reduceDIte, aFxWrap_of_inFix61 hn, aFxWrap_of_inFix61 hc,
                 aFxWrap_of_inFix61 hs, w1, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h_eq, h_sc⟩
      have hct' := (terminal_iff hc).mp hct
      omega
    . have hct_f : os_net_tls_access_os_net_tls_terminal_p_typed cur_state = false :=
        Bool.eq_false_iff.mpr hct
      have hct_n : ¬(cur_state = 5 \/ cur_state = 6) := by
        intro h56; exact hct ((terminal_iff hc).mpr h56)
      simp only [hct_f, Bool.false_eq_true, ↓reduceDIte] at h
      by_cases hnt_bad : (os_net_tls_access_os_net_tls_terminal_p_typed next_state &&
                          !(decide (aFxWrap scrubbed = aFxWrap 1))) = true
      . simp only [hnt_bad, ↓reduceDIte, Bool.false_eq_true] at h
      . have hnt_bad_f : (os_net_tls_access_os_net_tls_terminal_p_typed next_state &&
                          !(decide (aFxWrap scrubbed = aFxWrap 1))) = false :=
          Bool.eq_false_iff.mpr hnt_bad
        have hnt_sc : (next_state = 5 \/ next_state = 6) -> scrubbed = 1 := by
          intro h56
          have ht := (terminal_iff hn).mpr h56
          rw [ht, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq,
              aFxWrap_of_inFix61 hs, w1] at hnt_bad_f
          exact hnt_bad_f
        simp only [hnt_bad_f, Bool.false_eq_true, ↓reduceDIte] at h
        simp only [os_net_tls_access_tls_init_typed, os_net_tls_access_tls_ch_sent_typed,
                   os_net_tls_access_tls_fin_queued_typed, os_net_tls_access_tls_app_ready_typed,
                   os_net_tls_access_tls_closing_typed, os_net_tls_access_tls_closed_typed,
                   os_net_tls_access_tls_scrubbed_abort_typed,
                   aFxWrap_of_inFix61 hc, aFxWrap_of_inFix61 hn,
                   w0, w1, w2, w3, w4, w5, w6] at h
        refine ⟨hc_b.1, ?_, hn_b.2, hs_b, ?_, hnt_sc⟩
        . by_cases h0 : cur_state = 0
          . simp only [h0, ↓reduceDIte, dite_true_eq_true, decide_eq_true_eq] at h; omega
          . simp only [h0, ↓reduceDIte] at h
            by_cases h1 : cur_state = 1
            . simp only [h1, ↓reduceDIte, dite_true_eq_true, decide_eq_true_eq] at h; omega
            . simp only [h1, ↓reduceDIte] at h
              by_cases h2 : cur_state = 2
              . simp only [h2, ↓reduceDIte, dite_true_eq_true, decide_eq_true_eq] at h; omega
              . simp only [h2, ↓reduceDIte] at h
                by_cases h3 : cur_state = 3
                . simp only [h3, ↓reduceDIte, dite_true_eq_true, decide_eq_true_eq] at h; omega
                . simp only [h3, ↓reduceDIte] at h
                  by_cases h4 : cur_state = 4
                  . simp only [h4, ↓reduceDIte, dite_true_eq_true, decide_eq_true_eq] at h; omega
                  . simp only [h4, ↓reduceDIte, Bool.false_eq_true] at h
        . intro h56; exfalso; exact hct_n h56
  . have hdom_f : (if _ : os_net_tls_access_os_net_tls_state_ok_typed cur_state = true then
                     if _ : os_net_tls_access_os_net_tls_state_ok_typed next_state = true then
                       os_net_tls_access_os_net_tls_flag_p_typed scrubbed
                     else false
                   else false) = false := by
      by_cases h1 : os_net_tls_access_os_net_tls_state_ok_typed cur_state = true
      . by_cases h2 : os_net_tls_access_os_net_tls_state_ok_typed next_state = true
        . by_cases h3 : os_net_tls_access_os_net_tls_flag_p_typed scrubbed = true
          . exfalso; exact hdom ⟨h1, h2, h3⟩
          . simp only [h1, h2, ↓reduceDIte]; exact Bool.eq_false_iff.mpr h3
        . simp only [h1, h2, Bool.false_eq_true, ↓reduceDIte]
      . simp only [h1, Bool.false_eq_true, ↓reduceDIte]
    simp only [hdom_f, Bool.not_false, ↓reduceDIte, Bool.false_eq_true] at h

-- ---------------------------------------------------------------------------
-- TL5: Pre-Drain Ready Cut, KeyUpdate Backpressure Ordering & Class-Homogeneous TX Drain
-- ---------------------------------------------------------------------------

theorem TL5a_ready_and_pre_drain_cut_soundness
    (state hs_pending hs_verified pin_or_ca_ok time_ok auth_eof : Int)
    (hs : inFix61 state) (hp : inFix61 hs_pending) (hv : inFix61 hs_verified)
    (hca : inFix61 pin_or_ca_ok) (ht : inFix61 time_ok) (he : inFix61 auth_eof) :
    (os_net_tls_access_os_net_tls_ready_ok_typed state hs_verified pin_or_ca_ok time_ok = true <->
      (state = 3 /\ hs_verified = 1 /\ pin_or_ca_ok = 1 /\ time_ok = 1)) /\
    (os_net_tls_access_os_net_tls_ready_cut_ok_typed
        state hs_pending hs_verified pin_or_ca_ok time_ok auth_eof = true <->
      (state = 2 /\ hs_pending = 0 /\ hs_verified = 1 /\ pin_or_ca_ok = 1 /\
       time_ok = 1 /\ auth_eof = 0)) := by
  simp only [os_net_tls_access_os_net_tls_ready_ok_typed,
             os_net_tls_access_os_net_tls_ready_cut_ok_typed,
             os_net_tls_access_tls_app_ready_typed, os_net_tls_access_tls_fin_queued_typed,
             aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hp, aFxWrap_of_inFix61 hv,
             aFxWrap_of_inFix61 hca, aFxWrap_of_inFix61 ht, aFxWrap_of_inFix61 he,
             w0, w1, w2, w3, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> constructor <;> intro h <;> omega

-- ---------------------------------------------------------------------------
-- TL1: Zero Plaintext TX/RX Before Ready or After Key Scrubbing
-- ---------------------------------------------------------------------------

theorem TL1_zero_plaintext_tx_rx_before_ready_or_after_scrub
    (state session_ok key_ok live_auth_ok key_scrubbed : Int)
    (hs : inFix61 state) (hso : inFix61 session_ok) (hko : inFix61 key_ok)
    (hla : inFix61 live_auth_ok) (hks : inFix61 key_scrubbed) :
    (os_net_tls_access_os_net_tls_app_tx_ok_typed
        state session_ok key_ok live_auth_ok key_scrubbed = true <->
      (state = 3 /\ session_ok = 1 /\ key_ok = 1 /\ live_auth_ok = 1 /\ key_scrubbed = 0)) /\
    (os_net_tls_access_os_net_tls_app_rx_ok_typed
        state session_ok key_ok live_auth_ok key_scrubbed = true <->
      (state = 3 /\ session_ok = 1 /\ key_ok = 1 /\ live_auth_ok = 1 /\ key_scrubbed = 0)) /\
    ((state < 3 \/ state > 3 \/ key_scrubbed = 1) ->
      os_net_tls_access_os_net_tls_app_tx_ok_typed
        state session_ok key_ok live_auth_ok key_scrubbed = false /\
      os_net_tls_access_os_net_tls_app_rx_ok_typed
        state session_ok key_ok live_auth_ok key_scrubbed = false) := by
  simp only [os_net_tls_access_os_net_tls_app_tx_ok_typed,
             os_net_tls_access_os_net_tls_app_rx_ok_typed,
             os_net_tls_access_tls_app_ready_typed,
             aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hso, aFxWrap_of_inFix61 hko,
             aFxWrap_of_inFix61 hla, aFxWrap_of_inFix61 hks,
             w0, w1, w3, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  intro hbad
  have hdisj : ¬(state = 3) \/ ¬(key_scrubbed = 0) := by omega
  rcases hdisj with hns | hks1
  . exact ⟨Or.inl (Or.inl (Or.inl (Or.inl hns))), Or.inl (Or.inl (Or.inl (Or.inl hns)))⟩
  . exact ⟨Or.inr hks1, Or.inr hks1⟩

-- ---------------------------------------------------------------------------
-- TL2: Authenticated close_notify vs Unauthenticated TCP FIN Truncation
-- ---------------------------------------------------------------------------

theorem TL2a_close_classify_auth_eof_vs_truncation
    (state auth_close_notify tcp_fin rem_ct_len : Int)
    (hs : inFix61 state) (ha : inFix61 auth_close_notify)
    (hf : inFix61 tcp_fin) (hr : inFix61 rem_ct_len) :
    (os_net_tls_access_os_net_tls_close_classify_typed state auth_close_notify tcp_fin rem_ct_len = 1 <->
      ((state = 3 \/ state = 4) /\ auth_close_notify = 1 /\ (tcp_fin = 0 \/ tcp_fin = 1) /\ rem_ct_len = 0)) /\
    ((auth_close_notify = 0 /\ tcp_fin = 1) ->
      os_net_tls_access_os_net_tls_close_classify_typed state auth_close_notify tcp_fin rem_ct_len = 2) /\
    ((state < 3 /\ (auth_close_notify = 1 \/ tcp_fin = 1)) ->
      os_net_tls_access_os_net_tls_close_classify_typed state auth_close_notify tcp_fin rem_ct_len = 2) := by
  have hdom_iff :
      ((if _ : os_net_tls_access_os_net_tls_state_ok_typed state = true then
          if _ : os_net_tls_access_os_net_tls_flag_p_typed auth_close_notify = true then
            if _ : os_net_tls_access_os_net_tls_flag_p_typed tcp_fin = true then
              decide (aFxWrap rem_ct_len >= aFxWrap 0)
            else false
          else false
        else false) = true) <->
      ((0 <= state /\ state <= 6) /\ (auth_close_notify = 0 \/ auth_close_notify = 1) /\
       (tcp_fin = 0 \/ tcp_fin = 1) /\ rem_ct_len >= 0) := by
    simp only [dite_false_true, state_ok_iff hs, flag_iff ha, flag_iff hf,
               aFxWrap_of_inFix61 hr, w0, decide_eq_true_eq]
  have hauth_iff :
      ((((if _ : aFxWrap state = aFxWrap os_net_tls_access_tls_app_ready_typed then true
          else decide (aFxWrap state = aFxWrap os_net_tls_access_tls_closing_typed)) &&
         decide (aFxWrap auth_close_notify = aFxWrap 1)) &&
        decide (aFxWrap rem_ct_len = aFxWrap 0)) = true) <->
      ((state = 3 \/ state = 4) /\ auth_close_notify = 1 /\ rem_ct_len = 0) := by
    simp only [os_net_tls_access_tls_app_ready_typed, os_net_tls_access_tls_closing_typed,
               aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hr,
               w0, w1, w3, w4, Bool.and_eq_true, dite_true_eq_true, decide_eq_true_eq]
    exact and_assoc
  have h00_iff :
      ((decide (aFxWrap auth_close_notify = aFxWrap 0) &&
        decide (aFxWrap tcp_fin = aFxWrap 0)) = true) <->
      (auth_close_notify = 0 /\ tcp_fin = 0) := by
    simp only [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hf, w0,
               Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  . constructor
    . intro h
      unfold os_net_tls_access_os_net_tls_close_classify_typed at h
      simp only [os_net_tls_access_tls_close_none_typed, os_net_tls_access_tls_close_auth_eof_typed,
                 os_net_tls_access_tls_close_truncated_typed] at h
      by_cases hd : (0 <= state /\ state <= 6) /\ (auth_close_notify = 0 \/ auth_close_notify = 1) /\
                    (tcp_fin = 0 \/ tcp_fin = 1) /\ rem_ct_len >= 0
      . have hdt := hdom_iff.mpr hd
        simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceDIte] at h
        by_cases h00 : auth_close_notify = 0 /\ tcp_fin = 0
        . have h00t := h00_iff.mpr h00
          simp only [h00t, ↓reduceDIte] at h; omega
        . have h00f : (decide (aFxWrap auth_close_notify = aFxWrap 0) &&
                       decide (aFxWrap tcp_fin = aFxWrap 0)) = false :=
            Bool.eq_false_iff.mpr (fun ht => h00 (h00_iff.mp ht))
          simp only [h00f, Bool.false_eq_true, ↓reduceDIte] at h
          by_cases hau : (state = 3 \/ state = 4) /\ auth_close_notify = 1 /\ rem_ct_len = 0
          . exact ⟨hau.1, hau.2.1, hd.2.2.1, hau.2.2⟩
          . have hauf : (((if _ : aFxWrap state = aFxWrap os_net_tls_access_tls_app_ready_typed then true
                           else decide (aFxWrap state = aFxWrap os_net_tls_access_tls_closing_typed)) &&
                          decide (aFxWrap auth_close_notify = aFxWrap 1)) &&
                         decide (aFxWrap rem_ct_len = aFxWrap 0)) = false :=
              Bool.eq_false_iff.mpr (fun ht => hau (hauth_iff.mp ht))
            simp only [hauf, Bool.false_eq_true, ↓reduceDIte] at h; omega
      . have hdf : (if _ : os_net_tls_access_os_net_tls_state_ok_typed state = true then
                      if _ : os_net_tls_access_os_net_tls_flag_p_typed auth_close_notify = true then
                        if _ : os_net_tls_access_os_net_tls_flag_p_typed tcp_fin = true then
                          decide (aFxWrap rem_ct_len >= aFxWrap 0)
                        else false
                      else false
                    else false) = false := Bool.eq_false_iff.mpr (fun ht => hd (hdom_iff.mp ht))
        simp only [hdf, Bool.not_false, ↓reduceDIte] at h; omega
    . rintro ⟨hs34, ha1, hf01, hr0⟩
      unfold os_net_tls_access_os_net_tls_close_classify_typed
      simp only [os_net_tls_access_tls_close_none_typed, os_net_tls_access_tls_close_auth_eof_typed,
                 os_net_tls_access_tls_close_truncated_typed]
      have hdt := hdom_iff.mpr ⟨by omega, Or.inr ha1, hf01, by omega⟩
      have h00f : (decide (aFxWrap auth_close_notify = aFxWrap 0) &&
                   decide (aFxWrap tcp_fin = aFxWrap 0)) = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := h00_iff.mp ht; omega)
      have haut := hauth_iff.mpr ⟨hs34, ha1, hr0⟩
      simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, h00f, haut]
  . rintro ⟨ha0, hf1⟩
    unfold os_net_tls_access_os_net_tls_close_classify_typed
    simp only [os_net_tls_access_tls_close_none_typed, os_net_tls_access_tls_close_auth_eof_typed,
               os_net_tls_access_tls_close_truncated_typed]
    by_cases hd : (0 <= state /\ state <= 6) /\ (auth_close_notify = 0 \/ auth_close_notify = 1) /\
                  (tcp_fin = 0 \/ tcp_fin = 1) /\ rem_ct_len >= 0
    . have hdt := hdom_iff.mpr hd
      have h00f : (decide (aFxWrap auth_close_notify = aFxWrap 0) &&
                   decide (aFxWrap tcp_fin = aFxWrap 0)) = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := h00_iff.mp ht; omega)
      have hauf : (((if _ : aFxWrap state = aFxWrap os_net_tls_access_tls_app_ready_typed then true
                     else decide (aFxWrap state = aFxWrap os_net_tls_access_tls_closing_typed)) &&
                    decide (aFxWrap auth_close_notify = aFxWrap 1)) &&
                   decide (aFxWrap rem_ct_len = aFxWrap 0)) = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := hauth_iff.mp ht; omega)
      simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, h00f, hauf]
    . have hdf : (if _ : os_net_tls_access_os_net_tls_state_ok_typed state = true then
                    if _ : os_net_tls_access_os_net_tls_flag_p_typed auth_close_notify = true then
                      if _ : os_net_tls_access_os_net_tls_flag_p_typed tcp_fin = true then
                        decide (aFxWrap rem_ct_len >= aFxWrap 0)
                      else false
                    else false
                  else false) = false := Bool.eq_false_iff.mpr (fun ht => hd (hdom_iff.mp ht))
      simp only [hdf, Bool.not_false, ↓reduceDIte]
  . rintro ⟨hlt, hev⟩
    unfold os_net_tls_access_os_net_tls_close_classify_typed
    simp only [os_net_tls_access_tls_close_none_typed, os_net_tls_access_tls_close_auth_eof_typed,
               os_net_tls_access_tls_close_truncated_typed]
    by_cases hd : (0 <= state /\ state <= 6) /\ (auth_close_notify = 0 \/ auth_close_notify = 1) /\
                  (tcp_fin = 0 \/ tcp_fin = 1) /\ rem_ct_len >= 0
    . have hdt := hdom_iff.mpr hd
      have h00f : (decide (aFxWrap auth_close_notify = aFxWrap 0) &&
                   decide (aFxWrap tcp_fin = aFxWrap 0)) = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := h00_iff.mp ht; omega)
      have hauf : (((if _ : aFxWrap state = aFxWrap os_net_tls_access_tls_app_ready_typed then true
                     else decide (aFxWrap state = aFxWrap os_net_tls_access_tls_closing_typed)) &&
                    decide (aFxWrap auth_close_notify = aFxWrap 1)) &&
                   decide (aFxWrap rem_ct_len = aFxWrap 0)) = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := hauth_iff.mp ht; omega)
      simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, h00f, hauf]
    . have hdf : (if _ : os_net_tls_access_os_net_tls_state_ok_typed state = true then
                    if _ : os_net_tls_access_os_net_tls_flag_p_typed auth_close_notify = true then
                      if _ : os_net_tls_access_os_net_tls_flag_p_typed tcp_fin = true then
                        decide (aFxWrap rem_ct_len >= aFxWrap 0)
                      else false
                    else false
                  else false) = false := Bool.eq_false_iff.mpr (fun ht => hd (hdom_iff.mp ht))
      simp only [hdf, Bool.not_false, ↓reduceDIte]

theorem TL2b_close_ok_requires_auth_close_notify_in_active_state
    (state auth_close_notify tcp_fin : Int)
    (hs : inFix61 state) (ha : inFix61 auth_close_notify) (hf : inFix61 tcp_fin) :
    os_net_tls_access_os_net_tls_close_ok_typed state auth_close_notify tcp_fin = true <->
    ((state = 3 \/ state = 4) /\ auth_close_notify = 1 /\ (tcp_fin = 0 \/ tcp_fin = 1)) := by
  simp only [os_net_tls_access_os_net_tls_close_ok_typed,
             os_net_tls_access_tls_app_ready_typed, os_net_tls_access_tls_closing_typed,
             dite_false_true, flag_iff ha, flag_iff hf, dite_true_eq_true,
             aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 ha, w1, w3, w4, decide_eq_true_eq]
  constructor <;> intro h <;> omega

-- ---------------------------------------------------------------------------
-- TL4: Whole-Interval Holdover-Checked Certificate Validity Gate (trust_ok == 3)
-- ---------------------------------------------------------------------------

theorem TL4a_chain_time_whole_interval_and_trust_quality
    (cert_nb cert_na lo_ms hi_ms time_q : Int)
    (hnb : inFix61 cert_nb) (hna : inFix61 cert_na)
    (hlo : inFix61 lo_ms) (hhi : inFix61 hi_ms) (hq : inFix61 time_q) :
    (os_net_tls_access_os_net_tls_chain_time_ok_typed cert_nb cert_na lo_ms hi_ms time_q = true <->
      (time_q = 3 /\ 0 <= cert_nb /\ cert_nb <= lo_ms /\ lo_ms <= hi_ms /\
       hi_ms <= cert_na /\ cert_na <= 4503599627370495)) /\
    (os_net_tls_access_os_net_tls_cert_interval_ok_typed cert_nb cert_na lo_ms hi_ms time_q =
      os_net_tls_access_os_net_tls_chain_time_ok_typed cert_nb cert_na lo_ms hi_ms time_q) := by
  constructor
  . unfold os_net_tls_access_os_net_tls_chain_time_ok_typed
    simp only [os_net_tls_access_tls_min_time_quality_typed, os_net_tls_access_tls_max_id_typed,
               aFxWrap_of_inFix61 hnb, aFxWrap_of_inFix61 hna,
               aFxWrap_of_inFix61 hlo, aFxWrap_of_inFix61 hhi, aFxWrap_of_inFix61 hq,
               w0, w3, wmaxid, dite_false_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  . rfl

theorem TL4b_cert_chain_all_intervals_sound
    (chain : List (Int × Int)) (lo_ms hi_ms time_q : Int)
    (hlo : inFix61 lo_ms) (hhi : inFix61 hi_ms) (hq : inFix61 time_q)
    (hchain_in : forall c, c ∈ chain -> inFix61 c.1 /\ inFix61 c.2)
    (hall : forall c, c ∈ chain ->
      os_net_tls_access_os_net_tls_chain_time_ok_typed c.1 c.2 lo_ms hi_ms time_q = true) :
    forall c, c ∈ chain ->
      time_q = 3 /\ 0 <= c.1 /\ c.1 <= lo_ms /\ lo_ms <= hi_ms /\
      hi_ms <= c.2 /\ c.2 <= 4503599627370495 := by
  intro c hc
  have hcin := hchain_in c hc
  exact ((TL4a_chain_time_whole_interval_and_trust_quality
    c.1 c.2 lo_ms hi_ms time_q hcin.1 hcin.2 hlo hhi hq).1).mp (hall c hc)

-- ---------------------------------------------------------------------------
-- TL3: Per-Suite Directional AEAD Record Sequence Limit Guard
-- ---------------------------------------------------------------------------

theorem TL3_aead_seq_limit_per_suite_bounds
    (seq aead_limit : Int) (hs : inFix61 seq) (hl : inFix61 aead_limit) :
    (os_net_tls_access_os_net_tls_seq_ok_typed seq aead_limit = true <->
      (0 <= seq /\ 1 <= aead_limit /\ aead_limit <= 281474976710655 /\ seq < aead_limit)) /\
    (os_net_tls_access_os_net_tls_seq_limit_ok_typed seq aead_limit =
      os_net_tls_access_os_net_tls_seq_ok_typed seq aead_limit) /\
    (os_net_tls_access_os_net_tls_seq_ok_typed aead_limit aead_limit = false) /\
    (os_net_tls_access_os_net_tls_seq_ok_typed 8388608 8388608 = false) := by
  have hiff : os_net_tls_access_os_net_tls_seq_ok_typed seq aead_limit = true <->
      (0 <= seq /\ 1 <= aead_limit /\ aead_limit <= 281474976710655 /\ seq < aead_limit) := by
    simp only [os_net_tls_access_os_net_tls_seq_ok_typed,
               os_net_tls_access_tls_aead_limit_chacha_typed,
               aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hl,
               w0, w1, wchacha, dite_false_true, decide_eq_true_eq]
  refine ⟨hiff, rfl, ?_, by decide⟩
  apply Bool.eq_false_iff.mpr
  intro heq
  simp only [os_net_tls_access_os_net_tls_seq_ok_typed,
             os_net_tls_access_tls_aead_limit_chacha_typed,
             aFxWrap_of_inFix61 hl, w0, w1, wchacha,
             dite_false_true, decide_eq_true_eq] at heq
  omega

-- ---------------------------------------------------------------------------
-- TL5 (cont.): KeyUpdate TCP Backpressure Ordering & Class-Homogeneous TX Drain
-- ---------------------------------------------------------------------------

theorem TL5b_key_update_backpressure_seal_commit_order
    (peer_ku_pending tx_uncommitted_cipher_len sealing_ku : Int)
    (hp : inFix61 peer_ku_pending) (hu : inFix61 tx_uncommitted_cipher_len)
    (hs : inFix61 sealing_ku) :
    os_net_tls_access_os_net_tls_ku_order_ok_typed
      peer_ku_pending tx_uncommitted_cipher_len sealing_ku = true <->
    ((peer_ku_pending = 0 \/ peer_ku_pending = 1) /\
     (sealing_ku = 0 \/ sealing_ku = 1) /\
     tx_uncommitted_cipher_len = 0 /\
     (peer_ku_pending = 1 -> sealing_ku = 1)) := by
  simp only [os_net_tls_access_os_net_tls_ku_order_ok_typed,
             dite_false_true, flag_iff hp, flag_iff hs,
             aFxWrap_of_inFix61 hp, aFxWrap_of_inFix61 hu, aFxWrap_of_inFix61 hs,
             w0, w1, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega

theorem TL5c_tx_drain_class_homogeneous_partition
    (tx_class conn_ready cls_a cls_b : Int)
    (htc : inFix61 tx_class) (hcr : inFix61 conn_ready)
    (ha : inFix61 cls_a) (hb : inFix61 cls_b) :
    (os_net_tls_access_os_net_tls_tx_drain_ok_typed tx_class conn_ready = true <->
      ((tx_class = 1 /\ conn_ready = 0) \/
       ((tx_class = 2 \/ tx_class = 3) /\ conn_ready = 1))) /\
    (os_net_tls_access_os_net_tls_tx_homogeneous_ok_typed cls_a cls_b = true <->
      (1 <= cls_a /\ cls_a <= 3 /\ cls_a = cls_b)) := by
  constructor
  . unfold os_net_tls_access_os_net_tls_tx_drain_ok_typed
    simp only [dite_false_true, flag_iff hcr,
               os_net_tls_access_tls_cls_hs_typed, os_net_tls_access_tls_cls_app_typed,
               os_net_tls_access_tls_cls_session_ctl_typed,
               aFxWrap_of_inFix61 htc, aFxWrap_of_inFix61 hcr, w0, w1, w2, w3]
    constructor
    . rintro ⟨hcr01, hbody⟩
      by_cases h1 : tx_class = 1
      . simp only [h1, ↓reduceDIte, decide_eq_true_eq] at hbody
        left; exact ⟨h1, hbody⟩
      . simp only [h1, ↓reduceDIte] at hbody
        by_cases h23 : (if _ : tx_class = 2 then true else decide (tx_class = 3)) = true
        . simp only [h23, ↓reduceDIte, decide_eq_true_eq] at hbody
          rw [dite_true_eq_true, decide_eq_true_eq] at h23
          right; exact ⟨h23, hbody⟩
        . simp only [h23, ↓reduceDIte, Bool.false_eq_true] at hbody
    . rintro (⟨rfl, rfl⟩ | ⟨h23, rfl⟩)
      . exact ⟨Or.inl rfl, by decide⟩
      . refine ⟨Or.inr rfl, ?_⟩
        rcases h23 with rfl | rfl <;> decide
  . simp only [os_net_tls_access_os_net_tls_tx_homogeneous_ok_typed,
               os_net_tls_access_tls_cls_hs_typed, os_net_tls_access_tls_cls_session_ctl_typed,
               aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, w1, w3,
               dite_false_true, decide_eq_true_eq]

-- ---------------------------------------------------------------------------
-- TL7: Mandatory Key Scrubbing & Zero Wire close_notify on Abort/Invalidation
-- ---------------------------------------------------------------------------

theorem TL7_mandatory_key_scrub_and_zero_wire_alert_on_abort
    (invalidated fatal_err next_state scrubbed wire_alert_bytes : Int)
    (hi : inFix61 invalidated) (hf : inFix61 fatal_err)
    (hn : inFix61 next_state) (hs : inFix61 scrubbed) (hw : inFix61 wire_alert_bytes) :
    (os_net_tls_access_os_net_tls_scrub_ok_typed next_state scrubbed = true <->
      (0 <= next_state /\ next_state <= 6 /\ (scrubbed = 0 \/ scrubbed = 1) /\
       ((next_state = 5 \/ next_state = 6) -> scrubbed = 1))) /\
    (os_net_tls_access_os_net_tls_abort_scrub_ok_typed
        invalidated fatal_err next_state scrubbed wire_alert_bytes = true ->
      ((invalidated = 1 \/ fatal_err = 1) ->
        next_state = 6 /\ scrubbed = 1 /\ wire_alert_bytes = 0) /\
      ((next_state = 5 \/ next_state = 6) -> scrubbed = 1)) := by
  have hscrub : os_net_tls_access_os_net_tls_scrub_ok_typed next_state scrubbed = true <->
      (0 <= next_state /\ next_state <= 6 /\ (scrubbed = 0 \/ scrubbed = 1) /\
       ((next_state = 5 \/ next_state = 6) -> scrubbed = 1)) := by
    simp only [os_net_tls_access_os_net_tls_scrub_ok_typed, dite_false_true,
               state_ok_iff hn, flag_iff hs, Bool.or_eq_true, Bool.not_eq_true',
               decide_eq_true_eq, aFxWrap_of_inFix61 hs, w1]
    constructor
    . rintro ⟨⟨hlo, hhi⟩, hsc, hterm⟩
      refine ⟨hlo, hhi, hsc, ?_⟩
      intro h56
      rcases hterm with hnt | h1
      . exfalso
        have ht := (terminal_iff hn).mpr h56
        rw [ht] at hnt; exact Bool.noConfusion hnt
      . exact h1
    . rintro ⟨hlo, hhi, hsc, hterm⟩
      refine ⟨⟨hlo, hhi⟩, hsc, ?_⟩
      by_cases h56 : next_state = 5 \/ next_state = 6
      . right; exact hterm h56
      . left
        apply Bool.eq_false_iff.mpr
        intro ht; exact h56 ((terminal_iff hn).mp ht)
  refine ⟨hscrub, ?_⟩
  intro h
  unfold os_net_tls_access_os_net_tls_abort_scrub_ok_typed at h
  simp only [dite_false_true, flag_iff hi, flag_iff hf, state_ok_iff hn, flag_iff hs,
             aFxWrap_of_inFix61 hi, aFxWrap_of_inFix61 hf, aFxWrap_of_inFix61 hn,
             aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hw,
             os_net_tls_access_tls_scrubbed_abort_typed, w0, w1, w6] at h
  rcases h with ⟨hi01, hf01, hn06, hs01, hw0, hbody⟩
  by_cases hab : ((decide (invalidated = 1) || decide (fatal_err = 1)) = true)
  . simp only [hab, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hbody
    rcases hbody with ⟨⟨h6, hs1⟩, hwz⟩
    exact ⟨fun _ => ⟨h6, hs1, hwz⟩, fun _ => hs1⟩
  . simp only [hab, ↓reduceDIte] at hbody
    have hnot : ¬(invalidated = 1 \/ fatal_err = 1) := by
      intro h1; apply hab; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h1
    have hsc := hscrub.mp hbody
    exact ⟨fun h1 => False.elim (hnot h1), hsc.2.2.2⟩

-- ---------------------------------------------------------------------------
-- TL8: Final OrderlyCloseAuth Alert Post Cut
-- ---------------------------------------------------------------------------

theorem TL8_alert_post_requires_orderly_close_auth_cut
    (orderly_close_auth cap_live lease_ok quarantined ifc_epoch_match alert_queued : Int)
    (ho : inFix61 orderly_close_auth) (hc : inFix61 cap_live) (hl : inFix61 lease_ok)
    (hq : inFix61 quarantined) (he : inFix61 ifc_epoch_match) (ha : inFix61 alert_queued) :
    os_net_tls_access_os_net_tls_alert_post_ok_typed
      orderly_close_auth cap_live lease_ok quarantined ifc_epoch_match alert_queued = true <->
    (orderly_close_auth = 1 /\ cap_live = 1 /\ lease_ok = 1 /\
     quarantined = 0 /\ ifc_epoch_match = 1 /\ alert_queued = 1) := by
  unfold os_net_tls_access_os_net_tls_alert_post_ok_typed
  simp only [dite_false_true, flag_iff ho, flag_iff hc, flag_iff hl,
             flag_iff hq, flag_iff he, flag_iff ha,
             aFxWrap_of_inFix61 ho, aFxWrap_of_inFix61 hc, aFxWrap_of_inFix61 hl,
             aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 he, aFxWrap_of_inFix61 ha,
             w0, w1, decide_eq_true_eq]
  constructor <;> intro h <;> omega

end OsNetTlsNativeSafety
