-- @alien-proof: extracted
/-
  OsNetQuicSafety: universal Lean 4 safety theorems Q1..Q8 for the zero-import
  AlienNet v3 scalar QUIC v1 client decision kernel
  (lib/os/net_quic_access.aln -> bench/verify/os/OsNetQuicExtracted.lean).
  Specification: docs/ALIEN-OS-NETWORKING-V3-DESIGN.md Sections 5.1-5.3, 7.1.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetQuicExtracted

open AlienPrelude
open OsNetQuicExtracted

namespace OsNetQuicSafety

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

private theorem wneg1 : aFxWrap (-1) = -1 := rfl
private theorem w0 : aFxWrap 0 = 0 := rfl
private theorem w1 : aFxWrap 1 = 1 := rfl
private theorem w2 : aFxWrap 2 = 2 := rfl
private theorem w3 : aFxWrap 3 = 3 := rfl
private theorem w4 : aFxWrap 4 = 4 := rfl
private theorem w5 : aFxWrap 5 = 5 := rfl
private theorem w6 : aFxWrap 6 = 6 := rfl
private theorem w8 : aFxWrap 8 = 8 := rfl
private theorem w16 : aFxWrap 16 = 16 := rfl
private theorem w21 : aFxWrap 21 = 21 := rfl
private theorem w24 : aFxWrap 24 = 24 := rfl
private theorem w32 : aFxWrap 32 = 32 := rfl
private theorem w60 : aFxWrap 60 = 60 := rfl
private theorem w64 : aFxWrap 64 = 64 := rfl
private theorem w1024 : aFxWrap 1024 = 1024 := rfl
private theorem w1200 : aFxWrap 1200 = 1200 := rfl
private theorem w8192 : aFxWrap 8192 = 8192 := rfl
private theorem w16384 : aFxWrap 16384 = 16384 := rfl
private theorem w60000 : aFxWrap 60000 = 60000 := rfl
private theorem w65535 : aFxWrap 65535 = 65535 := rfl
private theorem w262144 : aFxWrap 262144 = 262144 := rfl
private theorem w2097152 : aFxWrap 2097152 = 2097152 := rfl
private theorem wlo32 : aFxWrap 4294967295 = 4294967295 := rfl
private theorem wchacha : aFxWrap 281474976710655 = 281474976710655 := rfl
private theorem wmaxpn : aFxWrap 4503599627370495 = 4503599627370495 := rfl

private theorem dite_false_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then b else false) = true) <-> (P /\ b = true) := by
  by_cases h : P <;> simp [h]

private theorem dite_true_eq_true {P : Prop} [Decidable P] {b : Bool} :
    ((if _ : P then true else b) = true) <-> (P \/ b = true) := by
  by_cases h : P <;> simp [h]

private theorem flag_iff {x : Int} (hx : inFix61 x) :
    os_net_quic_access_os_net_quic_flag_p_typed x = true <-> (x = 0 \/ x = 1) := by
  simp only [os_net_quic_access_os_net_quic_flag_p_typed, aFxWrap_of_inFix61 hx, w0, w1,
             Bool.or_eq_true, decide_eq_true_eq]

private theorem pn_valid_iff {pn : Int} (hpn : inFix61 pn) :
    os_net_quic_access_os_net_quic_pn_valid_p_typed pn = true <->
      (0 <= pn /\ pn < 4503599627370495) := by
  simp only [os_net_quic_access_os_net_quic_pn_valid_p_typed, os_net_quic_access_quic_max_pn_typed,
             aFxWrap_of_inFix61 hpn, w0, wmaxpn, dite_false_true, decide_eq_true_eq]

private theorem add_inFix61 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a + b)) :
    aFxAddInt a b = a + b := by
  unfold aFxAddInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

private theorem sub_inFix61 {a b : Int} (ha : inFix61 a) (hb : inFix61 b) (hab : inFix61 (a - b)) :
    aFxSubInt a b = a - b := by
  unfold aFxSubInt
  rw [aFxWrap_of_inFix61 ha, aFxWrap_of_inFix61 hb, aFxWrap_of_inFix61 hab]

-- ---------------------------------------------------------------------------
-- Q1: RFC 9000 Appendix A.3 PN Reconstruction & 64-Packet Replay Window
-- ---------------------------------------------------------------------------

theorem Q1a_pn_reconstruct_bounds_and_exhaustion
    (largest_pn trunc_pn pn_bits : Int)
    (hl : inFix61 largest_pn) (ht : inFix61 trunc_pn) (hb : inFix61 pn_bits) :
    (let r := os_net_quic_access_os_net_quic_pn_reconstruct_typed largest_pn trunc_pn pn_bits
     r = -1 \/ (0 <= r /\ r < 4503599627370495)) /\
    ((pn_bits ≠ 8 /\ pn_bits ≠ 16 /\ pn_bits ≠ 24 /\ pn_bits ≠ 32) ->
      os_net_quic_access_os_net_quic_pn_reconstruct_typed largest_pn trunc_pn pn_bits = -1) /\
    ((largest_pn < -1 \/ largest_pn >= 4503599627370495) ->
      os_net_quic_access_os_net_quic_pn_reconstruct_typed largest_pn trunc_pn pn_bits = -1) := by
  have hwin_val :
      os_net_quic_access_pn_window_size_typed pn_bits = -1 \/
      os_net_quic_access_pn_window_size_typed pn_bits = 256 \/
      os_net_quic_access_pn_window_size_typed pn_bits = 65536 \/
      os_net_quic_access_pn_window_size_typed pn_bits = 16777216 \/
      os_net_quic_access_pn_window_size_typed pn_bits = 4294967296 := by
    unfold os_net_quic_access_pn_window_size_typed
    rw [aFxWrap_of_inFix61 hb, w8, w16, w24, w32]
    by_cases h8 : pn_bits = 8
    . simp only [h8, ↓reduceDIte]; exact Or.inr (Or.inl trivial)
    . simp only [h8, ↓reduceDIte]
      by_cases h16 : pn_bits = 16
      . simp only [h16, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inl trivial))
      . simp only [h16, ↓reduceDIte]
        by_cases h24 : pn_bits = 24
        . simp only [h24, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))
        . simp only [h24, ↓reduceDIte]
          by_cases h32 : pn_bits = 32
          . simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr (Or.inr trivial)))
          . simp only [h32, ↓reduceDIte]; exact Or.inl trivial
  have hwin_in : inFix61 (os_net_quic_access_pn_window_size_typed pn_bits) := by
    rcases hwin_val with h | h | h | h | h <;> rw [h] <;> unfold inFix61 <;> omega
  have hwrap_in : ∀ x : Int, inFix61 (aFxWrap x) := by
    intro x; unfold inFix61 aFxWrap aFxModVal aFxHalf
    have hlt : Int.emod x 2305843009213693952 < 2305843009213693952 :=
      Int.emod_lt_of_pos x (by omega)
    have hge : 0 <= Int.emod x 2305843009213693952 :=
      Int.emod_nonneg x (by omega)
    dsimp only; split <;> omega
  have hbounds :
      let r := os_net_quic_access_os_net_quic_pn_reconstruct_typed largest_pn trunc_pn pn_bits
      r = -1 \/ (0 <= r /\ r < 4503599627370495) := by
    dsimp only
    unfold os_net_quic_access_os_net_quic_pn_reconstruct_typed
    dsimp only
    by_cases hw_neg : aFxWrap (os_net_quic_access_pn_window_size_typed pn_bits) < aFxWrap 0
    . simp only [hw_neg, ↓reduceDIte]; exact Or.inl trivial
    . simp only [hw_neg, ↓reduceDIte]
      by_cases hl_bad : (if _h : aFxWrap largest_pn < aFxWrap (-1) then true
                         else decide (aFxWrap largest_pn >= aFxWrap os_net_quic_access_quic_max_pn_typed)) = true
      . simp only [hl_bad, ↓reduceDIte]; exact Or.inl trivial
      . simp only [hl_bad, Bool.false_eq_true, ↓reduceDIte]
        by_cases ht_bad : (decide (aFxWrap trunc_pn < aFxWrap 0) ||
                           decide (aFxWrap trunc_pn >= aFxWrap (os_net_quic_access_pn_window_size_typed pn_bits))) = true
        . simp only [ht_bad, ↓reduceDIte]; exact Or.inl trivial
        . have ht_rng : 0 <= trunc_pn /\ trunc_pn < os_net_quic_access_pn_window_size_typed pn_bits := by
            simp only [aFxWrap_of_inFix61 ht, aFxWrap_of_inFix61 hwin_in, w0,
                       Bool.or_eq_true, decide_eq_true_eq] at ht_bad
            omega
          simp only [ht_bad, Bool.false_eq_true, ↓reduceDIte]
          by_cases hl_m1 : aFxWrap largest_pn = aFxWrap (-1)
          . simp only [hl_m1, ↓reduceDIte]
            rcases hwin_val with h | h | h | h | h <;> rw [h] at ht_rng <;> omega
          . simp only [hl_m1, ↓reduceDIte]
            generalize hcand : (if _h : (if _h : aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) <= aFxWrap (aFxSubInt (aFxAddInt largest_pn 1) (aFxShrInt (os_net_quic_access_pn_window_size_typed pn_bits) 1)) then decide (aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) < aFxWrap (aFxSubInt os_net_quic_access_quic_max_pn_typed (os_net_quic_access_pn_window_size_typed pn_bits))) else false) = true then aFxAddInt (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) (os_net_quic_access_pn_window_size_typed pn_bits) else if _h : (decide (aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) > aFxWrap (aFxAddInt (aFxAddInt largest_pn 1) (aFxShrInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) && decide (aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) >= aFxWrap (os_net_quic_access_pn_window_size_typed pn_bits))) = true then aFxSubInt (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) (os_net_quic_access_pn_window_size_typed pn_bits) else aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) = cand1
            have hc_in : inFix61 cand1 := by
              rw [<- hcand]
              by_cases h1 : (if _h : aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) <= aFxWrap (aFxSubInt (aFxAddInt largest_pn 1) (aFxShrInt (os_net_quic_access_pn_window_size_typed pn_bits) 1)) then decide (aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) < aFxWrap (aFxSubInt os_net_quic_access_quic_max_pn_typed (os_net_quic_access_pn_window_size_typed pn_bits))) else false) = true
              . simp only [h1, ↓reduceDIte]; exact hwrap_in _
              . simp only [h1, ↓reduceDIte]
                by_cases h2 : (decide (aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) > aFxWrap (aFxAddInt (aFxAddInt largest_pn 1) (aFxShrInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) && decide (aFxWrap (aFxAddInt (aFxSubInt (aFxAddInt largest_pn 1) (aFxAndInt (aFxAddInt largest_pn 1) (aFxSubInt (os_net_quic_access_pn_window_size_typed pn_bits) 1))) trunc_pn) >= aFxWrap (os_net_quic_access_pn_window_size_typed pn_bits))) = true
                . simp only [h2, ↓reduceDIte]; exact hwrap_in _
                . simp only [h2, ↓reduceDIte]; exact hwrap_in _
            by_cases hv : os_net_quic_access_os_net_quic_pn_valid_p_typed cand1 = true
            . simp only [hv, ↓reduceDIte]; exact Or.inr ((pn_valid_iff hc_in).mp hv)
            . simp only [hv, ↓reduceDIte]; exact Or.inl rfl
  have hbad_bits :
      (pn_bits ≠ 8 /\ pn_bits ≠ 16 /\ pn_bits ≠ 24 /\ pn_bits ≠ 32) ->
      os_net_quic_access_os_net_quic_pn_reconstruct_typed largest_pn trunc_pn pn_bits = -1 := by
    rintro ⟨h8, h16, h24, h32⟩
    have hw : os_net_quic_access_pn_window_size_typed pn_bits = -1 := by
      unfold os_net_quic_access_pn_window_size_typed
      simp only [aFxWrap_of_inFix61 hb, w8, w16, w24, w32, h8, h16, h24, h32, ↓reduceDIte]
    unfold os_net_quic_access_os_net_quic_pn_reconstruct_typed
    rw [hw]
    simp only [wneg1, w0, show (-1 : Int) < 0 by omega, ↓reduceDIte]
  have hbad_lpn :
      (largest_pn < -1 \/ largest_pn >= 4503599627370495) ->
      os_net_quic_access_os_net_quic_pn_reconstruct_typed largest_pn trunc_pn pn_bits = -1 := by
    intro hbad
    unfold os_net_quic_access_os_net_quic_pn_reconstruct_typed
    dsimp only
    split
    . rfl
    . have hlbad : (if _h : aFxWrap largest_pn < aFxWrap (-1) then true
                    else decide (aFxWrap largest_pn >= aFxWrap os_net_quic_access_quic_max_pn_typed)) = true := by
        simp only [os_net_quic_access_quic_max_pn_typed, aFxWrap_of_inFix61 hl, wneg1, wmaxpn,
                   dite_true_eq_true, decide_eq_true_eq]
        exact hbad
      simp only [hlbad, ↓reduceDIte]
  exact ⟨hbounds, hbad_bits, hbad_lpn⟩

theorem Q1b_replay_window_rejects_exhausted_duplicate_and_stale
    (largest_pn window_mask win_lo win_hi pn : Int)
    (hl : inFix61 largest_pn) (hm : inFix61 window_mask)
    (hlo : inFix61 win_lo) (hhi : inFix61 win_hi) (hpn : inFix61 pn) :
    ((pn < 0 \/ pn >= 4503599627370495) ->
      os_net_quic_access_os_net_quic_replay_ok_typed largest_pn window_mask pn = false /\
      os_net_quic_access_os_net_quic_pn_replay_ok_typed largest_pn win_lo win_hi pn = false) /\
    ((largest_pn >= 0 /\ pn = largest_pn) ->
      os_net_quic_access_os_net_quic_replay_ok_typed largest_pn window_mask pn = false /\
      os_net_quic_access_os_net_quic_pn_replay_ok_typed largest_pn win_lo win_hi pn = false) /\
    ((0 <= pn /\ pn <= largest_pn /\ largest_pn < 4503599627370495 /\ largest_pn - pn >= 64) ->
      os_net_quic_access_os_net_quic_replay_ok_typed largest_pn window_mask pn = false /\
      os_net_quic_access_os_net_quic_pn_replay_ok_typed largest_pn win_lo win_hi pn = false) := by
  have hexh :
      (pn < 0 \/ pn >= 4503599627370495) ->
      os_net_quic_access_os_net_quic_replay_ok_typed largest_pn window_mask pn = false /\
      os_net_quic_access_os_net_quic_pn_replay_ok_typed largest_pn win_lo win_hi pn = false := by
    intro hbad
    have hinv : os_net_quic_access_os_net_quic_pn_valid_p_typed pn = false := by
      apply Bool.eq_false_iff.mpr; intro ht; have := (pn_valid_iff hpn).mp ht; omega
    constructor
    . unfold os_net_quic_access_os_net_quic_replay_ok_typed
      simp only [hinv, Bool.not_false, ↓reduceDIte]
    . unfold os_net_quic_access_os_net_quic_pn_replay_ok_typed
      simp only [hinv, Bool.not_false, ↓reduceDIte]
  have hdup :
      (largest_pn >= 0 /\ pn = largest_pn) ->
      os_net_quic_access_os_net_quic_replay_ok_typed largest_pn window_mask pn = false /\
      os_net_quic_access_os_net_quic_pn_replay_ok_typed largest_pn win_lo win_hi pn = false := by
    rintro ⟨hge, heq⟩
    subst heq
    have hsub0 : aFxSubInt pn pn = 0 := by
      rw [sub_inFix61 hpn hpn (by unfold inFix61; omega)]; omega
    constructor
    . unfold os_net_quic_access_os_net_quic_replay_ok_typed
      simp only [aFxWrap_of_inFix61 hpn, wneg1, w0, show ¬(pn = -1) by omega,
                 show ¬(pn > pn) by omega, hsub0, show (0 : Int) <= 0 by omega,
                 decide_true, Bool.true_or, ↓reduceDIte]
      split
      . rfl
      . split
        . rfl
        . split <;> simp
    . unfold os_net_quic_access_os_net_quic_pn_replay_ok_typed
      simp only [aFxWrap_of_inFix61 hpn, wneg1, w0, show ¬(pn = -1) by omega,
                 show ¬(pn > pn) by omega, hsub0, show (0 : Int) <= 0 by omega, ↓reduceDIte]
      split
      . rfl
      . split
        . rfl
        . split
          . rfl
          . split <;> simp
  have hstale :
      (0 <= pn /\ pn <= largest_pn /\ largest_pn < 4503599627370495 /\ largest_pn - pn >= 64) ->
      os_net_quic_access_os_net_quic_replay_ok_typed largest_pn window_mask pn = false /\
      os_net_quic_access_os_net_quic_pn_replay_ok_typed largest_pn win_lo win_hi pn = false := by
    rintro ⟨hpn0, hle, hlmax, hdiff⟩
    have hsub : aFxSubInt largest_pn pn = largest_pn - pn :=
      sub_inFix61 hl hpn (by unfold inFix61; omega)
    have hsub_in : inFix61 (largest_pn - pn) := by unfold inFix61; omega
    constructor
    . unfold os_net_quic_access_os_net_quic_replay_ok_typed
      have hge60 : decide (largest_pn - pn >= 60) = true := decide_eq_true (by omega)
      simp only [aFxWrap_of_inFix61 hl, aFxWrap_of_inFix61 hpn, wneg1,
                 show ¬(largest_pn = -1) by omega, show ¬(pn > largest_pn) by omega,
                 hsub, aFxWrap_of_inFix61 hsub_in, w60, hge60, Bool.or_true, ↓reduceDIte]
      split
      . rfl
      . split
        . rfl
        . split <;> simp
    . unfold os_net_quic_access_os_net_quic_pn_replay_ok_typed
      have hge64 : (if _h : largest_pn - pn <= aFxWrap 0 then true else decide (largest_pn - pn >= 64)) = true := by
        rw [dite_true_eq_true, decide_eq_true_eq]; right; omega
      simp only [os_net_quic_access_quic_replay_window_typed,
                 aFxWrap_of_inFix61 hl, aFxWrap_of_inFix61 hpn, wneg1, w64,
                 show ¬(largest_pn = -1) by omega, show ¬(pn > largest_pn) by omega,
                 hsub, aFxWrap_of_inFix61 hsub_in, hge64, ↓reduceDIte]
      split
      . rfl
      . split
        . rfl
        . split
          . rfl
          . split <;> simp
  exact ⟨hexh, hdup, hstale⟩

-- ---------------------------------------------------------------------------
-- Q2: Client Initial Padding, Pre-Verified TX Budget, PTO Probes & Spin Bit = 0
-- ---------------------------------------------------------------------------

theorem Q2_client_initial_padding_pre_verified_budget_and_spin_zero
    (verified_id_fin dgram_len pre_ver_sent pto_probes is_initial spin_bit : Int)
    (hv : inFix61 verified_id_fin) (hd : inFix61 dgram_len) (hp : inFix61 pre_ver_sent)
    (hpr : inFix61 pto_probes) (hi : inFix61 is_initial) (hs : inFix61 spin_bit) :
    os_net_quic_access_os_net_quic_client_tx_budget_ok_typed
        verified_id_fin dgram_len pre_ver_sent pto_probes is_initial spin_bit = true ->
    (spin_bit = 0 /\
     (verified_id_fin = 0 \/ verified_id_fin = 1) /\
     (is_initial = 0 \/ is_initial = 1) /\
     1 <= dgram_len /\ dgram_len <= 65535 /\
     0 <= pto_probes /\ pto_probes <= 6 /\
     (is_initial = 1 -> 1200 <= dgram_len) /\
     ((verified_id_fin = 0 /\ is_initial = 1) ->
       0 <= pre_ver_sent /\ pre_ver_sent + dgram_len <= 16384) /\
     ((verified_id_fin = 0 /\ is_initial = 0) ->
       0 <= pre_ver_sent /\ pre_ver_sent + dgram_len <= 8192)) := by
  intro h
  unfold os_net_quic_access_os_net_quic_client_tx_budget_ok_typed at h
  rw [dite_false_true] at h
  rcases h with ⟨hspin, hpre⟩
  simp only [os_net_quic_access_os_net_quic_spin_zero_ok_typed, aFxWrap_of_inFix61 hs, w0,
             decide_eq_true_eq] at hspin
  unfold os_net_quic_access_os_net_quic_pre_verified_ok_typed at hpre
  by_cases hflags : os_net_quic_access_os_net_quic_flag_p_typed verified_id_fin = true /\
                    os_net_quic_access_os_net_quic_flag_p_typed is_initial = true
  . rcases hflags with ⟨hfv, hfi⟩
    have hv01 := (flag_iff hv).mp hfv
    have hi01 := (flag_iff hi).mp hfi
    have hfl_t : (if _h : os_net_quic_access_os_net_quic_flag_p_typed verified_id_fin = true then
                    os_net_quic_access_os_net_quic_flag_p_typed is_initial
                  else false) = true := by
      simp only [hfv, hfi, ↓reduceDIte]
    simp only [hfl_t, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
               os_net_quic_access_quic_max_pto_probes_typed,
               os_net_quic_access_quic_initial_min_dgram_typed,
               os_net_quic_access_quic_pre_ver_hs_budget_typed,
               aFxWrap_of_inFix61 hv, aFxWrap_of_inFix61 hd, aFxWrap_of_inFix61 hp,
               aFxWrap_of_inFix61 hpr, aFxWrap_of_inFix61 hi,
               w0, w1, w6, w1200, w8192, w65535] at hpre
    by_cases hdbad : (decide (dgram_len <= 0) || decide (dgram_len > 65535)) = true
    . simp only [hdbad, ↓reduceDIte, Bool.false_eq_true] at hpre
    . have hd_rng : 1 <= dgram_len /\ dgram_len <= 65535 := by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hdbad; omega
      simp only [hdbad, ↓reduceDIte] at hpre
      by_cases hpbad : (if _h : pto_probes < 0 then true else decide (pto_probes > 6)) = true
      . simp only [hpbad, ↓reduceDIte, Bool.false_eq_true] at hpre
      . have hp_rng : 0 <= pto_probes /\ pto_probes <= 6 := by
          rw [dite_true_eq_true, decide_eq_true_eq] at hpbad; omega
        simp only [hpbad, ↓reduceDIte] at hpre
        refine ⟨hspin, hv01, hi01, hd_rng.1, hd_rng.2, hp_rng.1, hp_rng.2, ?_, ?_, ?_⟩
        . intro hi1
          rcases hv01 with hv0 | hv1
          . subst hv0; subst hi1
            simp only [w0, w1, show ¬((0 : Int) = 1) by omega, Bool.false_eq_true, ↓reduceDIte] at hpre
            unfold os_net_quic_access_os_net_quic_initial_tx_ok_typed at hpre
            simp only [os_net_quic_access_quic_initial_min_dgram_typed, aFxWrap_of_inFix61 hd,
                       w1200, dite_false_true] at hpre
            exact hpre.1
          . subst hv1; subst hi1
            simp only [w1, Bool.false_eq_true, ↓reduceDIte, decide_eq_true_eq] at hpre; omega
        . rintro ⟨hv0, hi1⟩
          subst hv0; subst hi1
          simp only [w0, w1, show ¬((0 : Int) = 1) by omega, Bool.false_eq_true, ↓reduceDIte] at hpre
          unfold os_net_quic_access_os_net_quic_initial_tx_ok_typed at hpre
          simp only [dite_false_true] at hpre
          rcases hpre with ⟨_, hd_le, hp0, hp_le, hsum, _⟩
          simp only [os_net_quic_access_quic_pre_ver_initial_budget_typed,
                     aFxWrap_of_inFix61 hd, aFxWrap_of_inFix61 hp, w0, w16384] at hd_le hp0 hp_le hsum
          have hadd : aFxAddInt pre_ver_sent dgram_len = pre_ver_sent + dgram_len :=
            add_inFix61 hp hd (by unfold inFix61; omega)
          rw [hadd, aFxWrap_of_inFix61 (by unfold inFix61; omega)] at hsum
          omega
        . rintro ⟨hv0, hi0⟩
          subst hv0; subst hi0
          simp only [w0, w1, show ¬((0 : Int) = 1) by omega, Bool.false_eq_true, ↓reduceDIte] at hpre
          by_cases hp0 : aFxWrap pre_ver_sent >= 0
          . simp only [hp0, ↓reduceDIte] at hpre
            by_cases hp_le : aFxWrap pre_ver_sent <= 8192
            . simp only [hp_le, ↓reduceDIte, decide_eq_true_eq] at hpre
              rw [aFxWrap_of_inFix61 hp] at hp0 hp_le
              have hadd_in : inFix61 (pre_ver_sent + dgram_len) := by unfold inFix61; omega
              have hadd : aFxAddInt pre_ver_sent dgram_len = pre_ver_sent + dgram_len :=
                add_inFix61 hp hd hadd_in
              rw [hadd, aFxWrap_of_inFix61 hadd_in] at hpre
              exact ⟨hp0, decide_eq_true_eq.mp hpre⟩
            . simp only [hp_le, ↓reduceDIte, Bool.false_eq_true] at hpre
          . simp only [hp0, ↓reduceDIte, Bool.false_eq_true] at hpre
  . have hfl_f : (if _h : os_net_quic_access_os_net_quic_flag_p_typed verified_id_fin = true then
                    os_net_quic_access_os_net_quic_flag_p_typed is_initial
                  else false) = false := by
      apply Bool.eq_false_iff.mpr; intro ht; rw [dite_false_true] at ht; exact hflags ht
    simp only [hfl_f, Bool.not_false, ↓reduceDIte, Bool.false_eq_true] at hpre

-- ---------------------------------------------------------------------------
-- Q3: Flow-Control, Cumulative MAX_STREAMS & Final-Size Consistency
-- ---------------------------------------------------------------------------

theorem Q3_flow_control_max_streams_and_final_size
    (sent peer_max recvd local_max prev_max next_max cum_opened active_cnt active_cap
     has_final prev_final next_final max_recvd : Int)
    (h1 : inFix61 sent) (h2 : inFix61 peer_max) (h3 : inFix61 recvd) (h4 : inFix61 local_max)
    (h5 : inFix61 prev_max) (h6 : inFix61 next_max) (h7 : inFix61 cum_opened)
    (h8 : inFix61 active_cnt) (h9 : inFix61 active_cap)
    (h10 : inFix61 has_final) (h11 : inFix61 prev_final) (h12 : inFix61 next_final)
    (h13 : inFix61 max_recvd) :
    (os_net_quic_access_os_net_quic_flow_ok_typed sent peer_max recvd local_max = true <->
      (0 <= sent /\ sent <= peer_max /\ peer_max <= 4503599627370495 /\
       0 <= recvd /\ recvd <= local_max /\ local_max <= 2097152)) /\
    (os_net_quic_access_os_net_quic_max_streams_ok_typed
        prev_max next_max cum_opened active_cnt active_cap = true <->
      (0 <= prev_max /\ prev_max <= next_max /\ next_max <= 4503599627370495 /\
       0 <= cum_opened /\ cum_opened <= next_max /\
       0 <= active_cnt /\ active_cnt <= active_cap)) /\
    (os_net_quic_access_os_net_quic_final_size_ok_typed
        has_final prev_final next_final max_recvd = true ->
      (0 <= max_recvd /\ max_recvd <= next_final /\ next_final <= 262144 /\
       (has_final = 1 -> next_final = prev_final))) := by
  have hflow :
      os_net_quic_access_os_net_quic_flow_ok_typed sent peer_max recvd local_max = true <->
      (0 <= sent /\ sent <= peer_max /\ peer_max <= 4503599627370495 /\
       0 <= recvd /\ recvd <= local_max /\ local_max <= 2097152) := by
    simp only [os_net_quic_access_os_net_quic_flow_ok_typed,
               os_net_quic_access_quic_max_pn_typed, os_net_quic_access_quic_local_max_data_typed,
               aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2,
               aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
               w0, wmaxpn, w2097152, dite_false_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hms :
      os_net_quic_access_os_net_quic_max_streams_ok_typed
        prev_max next_max cum_opened active_cnt active_cap = true <->
      (0 <= prev_max /\ prev_max <= next_max /\ next_max <= 4503599627370495 /\
       0 <= cum_opened /\ cum_opened <= next_max /\
       0 <= active_cnt /\ active_cnt <= active_cap) := by
    simp only [os_net_quic_access_os_net_quic_max_streams_ok_typed,
               os_net_quic_access_quic_max_pn_typed,
               aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7,
               aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
               w0, wmaxpn, dite_false_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hfin :
      os_net_quic_access_os_net_quic_final_size_ok_typed
        has_final prev_final next_final max_recvd = true ->
      (0 <= max_recvd /\ max_recvd <= next_final /\ next_final <= 262144 /\
       (has_final = 1 -> next_final = prev_final)) := by
    intro h
    simp only [os_net_quic_access_os_net_quic_final_size_ok_typed,
               os_net_quic_access_quic_local_stream_max_data_typed,
               aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11,
               aFxWrap_of_inFix61 h12, aFxWrap_of_inFix61 h13,
               w0, w1, w262144, dite_false_true] at h
    rcases h with ⟨_, _, hle_cap, hmr0, hmr_le, hif⟩
    refine ⟨hmr0, hmr_le, hle_cap, ?_⟩
    intro hf1
    simp only [hf1, ↓reduceDIte, decide_eq_true_eq] at hif
    exact hif
  exact ⟨hflow, hms, hfin⟩

-- ---------------------------------------------------------------------------
-- Q4 & Q5: RFC 9002 PTO Ceiling & K4 Exact-Peer Path Lock
-- ---------------------------------------------------------------------------

theorem Q4_rfc9002_pto_ceiling_and_probe_cap
    (pto_ms probes : Int) (hp : inFix61 pto_ms) (hpr : inFix61 probes) :
    os_net_quic_access_os_net_quic_pto_ok_typed pto_ms probes = true <->
      (1 <= pto_ms /\ pto_ms <= 60000 /\ 0 <= probes /\ probes <= 6) := by
  simp only [os_net_quic_access_os_net_quic_pto_ok_typed,
             os_net_quic_access_quic_pto_max_ms_typed, os_net_quic_access_quic_max_pto_probes_typed,
             aFxWrap_of_inFix61 hp, aFxWrap_of_inFix61 hpr, w0, w1, w6, w60000,
             dite_false_true, decide_eq_true_eq]

theorem Q5_k4_exact_peer_path_lock
    (src_ip_match src_port_match : Int) (hi : inFix61 src_ip_match) (hp : inFix61 src_port_match) :
    os_net_quic_access_os_net_quic_path_ok_typed src_ip_match src_port_match = true <->
      (src_ip_match = 1 /\ src_port_match = 1) := by
  simp only [os_net_quic_access_os_net_quic_path_ok_typed,
             aFxWrap_of_inFix61 hi, aFxWrap_of_inFix61 hp, w1,
             Bool.and_eq_true, decide_eq_true_eq]

-- ---------------------------------------------------------------------------
-- Q6: Zero Post-Revocation / Post-Close Emission & OrderlyCloseAuth
-- ---------------------------------------------------------------------------

theorem Q6_zero_post_revocation_emission_and_orderly_close_auth
    (state slot_live lease_ok net_ep_match quarantined tls_mode_is_pin
     orderly_close_auth close_already_sent : Int)
    (hs : inFix61 state) (hsl : inFix61 slot_live) (hl : inFix61 lease_ok)
    (hne : inFix61 net_ep_match) (hq : inFix61 quarantined) (htls : inFix61 tls_mode_is_pin)
    (ho : inFix61 orderly_close_auth) (hc : inFix61 close_already_sent) :
    (os_net_quic_access_os_net_quic_tx_auth_ok_typed
        state slot_live lease_ok net_ep_match quarantined = true <->
      (1 <= state /\ state <= 3 /\ slot_live = 1 /\ lease_ok = 1 /\
       net_ep_match = 1 /\ quarantined = 0)) /\
    (os_net_quic_access_os_net_quic_close_emit_ok_typed
        state slot_live lease_ok net_ep_match quarantined orderly_close_auth close_already_sent = true <->
      (1 <= state /\ state <= 4 /\ slot_live = 1 /\ lease_ok = 1 /\
       net_ep_match = 1 /\ quarantined = 0 /\ orderly_close_auth = 1 /\ close_already_sent = 0)) /\
    (os_net_quic_access_os_net_quic_post_ok_typed
        slot_live lease_ok net_ep_match quarantined tls_mode_is_pin orderly_close_auth = true <->
      (slot_live = 1 /\ lease_ok = 1 /\ net_ep_match = 1 /\ quarantined = 0 /\
       tls_mode_is_pin = 1 /\ (orderly_close_auth = 0 \/ orderly_close_auth = 1))) := by
  refine ⟨?_, ?_, ?_⟩
  . simp only [os_net_quic_access_os_net_quic_tx_auth_ok_typed,
               os_net_quic_access_quic_state_initial_sent_typed,
               os_net_quic_access_quic_state_established_typed,
               aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hsl, aFxWrap_of_inFix61 hl,
               aFxWrap_of_inFix61 hne, aFxWrap_of_inFix61 hq, w0, w1, w3,
               dite_false_true, decide_eq_true_eq]
  . simp only [os_net_quic_access_os_net_quic_close_emit_ok_typed,
               os_net_quic_access_quic_state_initial_sent_typed,
               os_net_quic_access_quic_state_closing_typed,
               aFxWrap_of_inFix61 hs, aFxWrap_of_inFix61 hsl, aFxWrap_of_inFix61 hl,
               aFxWrap_of_inFix61 hne, aFxWrap_of_inFix61 hq,
               aFxWrap_of_inFix61 ho, aFxWrap_of_inFix61 hc, w0, w1, w4,
               dite_false_true, decide_eq_true_eq]
  . unfold os_net_quic_access_os_net_quic_post_ok_typed
    rw [aFxWrap_of_inFix61 hsl, aFxWrap_of_inFix61 hl, aFxWrap_of_inFix61 hne,
        aFxWrap_of_inFix61 hq, aFxWrap_of_inFix61 htls, w0, w1]
    simp only [dite_false_true, flag_iff ho]

-- ---------------------------------------------------------------------------
-- Q7: Bounded Stream Concurrency, Retry, Version Negotiation & Stateless Reset
-- ---------------------------------------------------------------------------

theorem Q7a_bounded_stream_concurrency_and_uni_caps
    (active_bidi cum_bidi peer_max_bidi k7_slots max_conns
     is_critical crit_cnt unknown_cnt : Int)
    (h1 : inFix61 active_bidi) (h2 : inFix61 cum_bidi) (h3 : inFix61 peer_max_bidi)
    (h4 : inFix61 k7_slots) (h5 : inFix61 max_conns)
    (h6 : inFix61 is_critical) (h7 : inFix61 crit_cnt) (h8 : inFix61 unknown_cnt) :
    (os_net_quic_access_os_net_quic_stream_admit_ok_typed
        active_bidi cum_bidi peer_max_bidi k7_slots max_conns = true <->
      (0 <= active_bidi /\ active_bidi < 8 /\
       0 <= cum_bidi /\ cum_bidi < peer_max_bidi /\ peer_max_bidi <= 4503599627370495 /\
       1 <= k7_slots /\ k7_slots < max_conns /\ max_conns <= 4503599627370495)) /\
    (os_net_quic_access_os_net_quic_uni_admit_ok_typed is_critical crit_cnt unknown_cnt = true ->
      ((is_critical = 1 -> 0 <= crit_cnt /\ crit_cnt < 3) /\
       (is_critical = 0 -> 0 <= unknown_cnt /\ unknown_cnt < 4))) := by
  constructor
  . simp only [os_net_quic_access_os_net_quic_stream_admit_ok_typed,
               os_net_quic_access_quic_max_bidi_streams_typed, os_net_quic_access_quic_max_pn_typed,
               aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
               aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, w0, w1, w8, wmaxpn,
               dite_false_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  . intro h
    unfold os_net_quic_access_os_net_quic_uni_admit_ok_typed at h
    by_cases hfl : os_net_quic_access_os_net_quic_flag_p_typed is_critical = true
    . have hic := (flag_iff h6).mp hfl
      simp only [hfl, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                 os_net_quic_access_quic_max_crit_uni_streams_typed,
                 os_net_quic_access_quic_max_unknown_uni_streams_typed,
                 aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8,
                 w0, w1, w3, w4] at h
      constructor
      . intro h1'; subst h1'
        simp only [↓reduceDIte, dite_false_true, decide_eq_true_eq] at h; omega
      . intro h0'; subst h0'
        simp only [show ¬((0 : Int) = 1) by omega, ↓reduceDIte, dite_false_true,
                   decide_eq_true_eq] at h; omega
    . have hfl_f : os_net_quic_access_os_net_quic_flag_p_typed is_critical = false :=
        Bool.eq_false_iff.mpr hfl
      simp only [hfl_f, Bool.not_false, ↓reduceDIte, Bool.false_eq_true] at h

theorem Q7b_retry_vn_and_stateless_reset_guards
    (state server_initial_seen retry_count token_len dcid_eq scid_neq tag_valid
     retry_used init_scid_match orig_dcid_match retry_scid_match
     dcid_echo scid_echo has_v1
     peer_path is_short fixed_bit dgram_len pkt_proc tok_match : Int)
    (h1 : inFix61 state) (h2 : inFix61 server_initial_seen) (h3 : inFix61 retry_count)
    (h4 : inFix61 token_len) (h5 : inFix61 dcid_eq) (h6 : inFix61 scid_neq) (h7 : inFix61 tag_valid)
    (h8 : inFix61 retry_used) (h9 : inFix61 init_scid_match) (h10 : inFix61 orig_dcid_match)
    (h11 : inFix61 retry_scid_match)
    (h12 : inFix61 dcid_echo) (h13 : inFix61 scid_echo) (h14 : inFix61 has_v1)
    (h15 : inFix61 peer_path) (h16 : inFix61 is_short) (h17 : inFix61 fixed_bit)
    (h18 : inFix61 dgram_len) (h19 : inFix61 pkt_proc) (h20 : inFix61 tok_match) :
    (os_net_quic_access_os_net_quic_retry_ok_typed
        state server_initial_seen retry_count token_len dcid_eq scid_neq tag_valid = true <->
      (state = 1 /\ server_initial_seen = 0 /\ retry_count = 0 /\
       1 <= token_len /\ token_len <= 1024 /\
       dcid_eq = 1 /\ scid_neq = 1 /\ tag_valid = 1)) /\
    (os_net_quic_access_os_net_quic_retry_tp_ok_typed
        retry_used init_scid_match orig_dcid_match retry_scid_match = true ->
      (init_scid_match = 1 /\ orig_dcid_match = 1 /\
       (retry_used = 1 -> retry_scid_match = 1))) /\
    (os_net_quic_access_os_net_quic_vn_ok_typed
        state server_initial_seen dcid_echo scid_echo has_v1 = true <->
      (state = 1 /\ server_initial_seen = 0 /\ dcid_echo = 1 /\ scid_echo = 1 /\ has_v1 = 0)) /\
    (os_net_quic_access_os_net_quic_stateless_reset_ok_typed
        peer_path is_short fixed_bit dgram_len pkt_proc tok_match = true <->
      (peer_path = 1 /\ is_short = 1 /\ fixed_bit = 1 /\
       21 <= dgram_len /\ pkt_proc = 0 /\ tok_match = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  . simp only [os_net_quic_access_os_net_quic_retry_ok_typed,
               os_net_quic_access_quic_state_initial_sent_typed,
               aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h3,
               aFxWrap_of_inFix61 h4, aFxWrap_of_inFix61 h5, aFxWrap_of_inFix61 h6,
               aFxWrap_of_inFix61 h7, w0, w1, w1024, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  . intro h
    simp only [os_net_quic_access_os_net_quic_retry_tp_ok_typed,
               aFxWrap_of_inFix61 h8, aFxWrap_of_inFix61 h9,
               aFxWrap_of_inFix61 h10, aFxWrap_of_inFix61 h11,
               w1, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, hi⟩, ho⟩, hif⟩
    refine ⟨hi, ho, ?_⟩
    intro hr1
    simp only [hr1, ↓reduceDIte, decide_eq_true_eq] at hif
    exact hif
  . simp only [os_net_quic_access_os_net_quic_vn_ok_typed,
               os_net_quic_access_quic_state_initial_sent_typed,
               aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2,
               aFxWrap_of_inFix61 h12, aFxWrap_of_inFix61 h13, aFxWrap_of_inFix61 h14,
               w0, w1, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  . simp only [os_net_quic_access_os_net_quic_stateless_reset_ok_typed,
               os_net_quic_access_quic_stateless_reset_min_len_typed,
               aFxWrap_of_inFix61 h15, aFxWrap_of_inFix61 h16, aFxWrap_of_inFix61 h17,
               aFxWrap_of_inFix61 h18, aFxWrap_of_inFix61 h19, aFxWrap_of_inFix61 h20,
               w0, w1, w21, dite_false_true, decide_eq_true_eq]

-- ---------------------------------------------------------------------------
-- Q8: ALL THREE Ordering Guards, Moving [cur_min, cur_max] Dispatch,
--     Peer/Local TX Key Update & All-Level Saturating AEAD Failure Ledger
-- ---------------------------------------------------------------------------

theorem Q8a_three_ordering_guards_and_prev_cur_separation
    (pn prev_max cur_min cur_max prev_key_live token_valid rx_epoch cand_epoch cand_pn : Int)
    (hpn : inFix61 pn) (hpm : inFix61 prev_max) (hcmn : inFix61 cur_min) (hcmx : inFix61 cur_max)
    (hpkl : inFix61 prev_key_live) (htv : inFix61 token_valid)
    (hre : inFix61 rx_epoch) (hce : inFix61 cand_epoch) (hcpn : inFix61 cand_pn) :
    (os_net_quic_access_os_net_quic_cur_commit_ok_typed pn prev_max cur_min cur_max = true ->
      (0 <= pn /\ pn < 4503599627370495 /\ prev_max < pn /\
       ((cur_min = -1 /\ cur_max = -1 /\ prev_max = -1) \/
        (prev_max < cur_min /\ cur_min <= cur_max)))) /\
    (os_net_quic_access_os_net_quic_prev_commit_ok_typed pn prev_max cur_min prev_key_live = true <->
      (prev_key_live = 1 /\ 0 <= pn /\ pn < 4503599627370495 /\
       0 <= prev_max /\ prev_max < cur_min /\ cur_min < 4503599627370495 /\ pn < cur_min)) /\
    (os_net_quic_access_os_net_quic_ku_commit_ok_typed
        token_valid rx_epoch cand_epoch cand_pn prev_max cur_min cur_max = true ->
      (token_valid = 1 /\ 0 <= rx_epoch /\ rx_epoch < 4503599627370495 /\
       cand_epoch = rx_epoch + 1 /\
       0 <= cand_pn /\ cand_pn < 4503599627370495 /\
       prev_max < cur_min /\ cur_min <= cur_max /\ cur_max < cand_pn)) := by
  have hcur :
      os_net_quic_access_os_net_quic_cur_commit_ok_typed pn prev_max cur_min cur_max = true ->
      (0 <= pn /\ pn < 4503599627370495 /\ prev_max < pn /\
       ((cur_min = -1 /\ cur_max = -1 /\ prev_max = -1) \/
        (prev_max < cur_min /\ cur_min <= cur_max))) := by
    intro h
    unfold os_net_quic_access_os_net_quic_cur_commit_ok_typed at h
    by_cases hpv : os_net_quic_access_os_net_quic_pn_valid_p_typed pn = true
    . have hpn_b := (pn_valid_iff hpn).mp hpv
      simp only [hpv, Bool.not_true, Bool.false_eq_true, ↓reduceDIte,
                 os_net_quic_access_quic_max_pn_typed,
                 aFxWrap_of_inFix61 hpn, aFxWrap_of_inFix61 hpm,
                 aFxWrap_of_inFix61 hcmn, aFxWrap_of_inFix61 hcmx,
                 wneg1, wmaxpn] at h
      by_cases hpm_bad : (if _h : prev_max < -1 then true else decide (prev_max >= 4503599627370495)) = true
      . simp only [hpm_bad, ↓reduceDIte, Bool.false_eq_true] at h
      . simp only [hpm_bad, ↓reduceDIte] at h
        by_cases he0 : (decide (cur_min = -1) && decide (cur_max = -1)) = true
        . simp only [he0, Bool.false_eq_true, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he0
          exact ⟨hpn_b.1, hpn_b.2, h.2, Or.inl ⟨he0.1, he0.2, h.1⟩⟩
        . simp only [he0, Bool.false_eq_true, ↓reduceDIte, dite_false_true, decide_eq_true_eq] at h
          rcases h with ⟨_, _, hle, hlt, hgt⟩
          exact ⟨hpn_b.1, hpn_b.2, hgt, Or.inr ⟨hlt, hle⟩⟩
    . have hpv_f : os_net_quic_access_os_net_quic_pn_valid_p_typed pn = false :=
        Bool.eq_false_iff.mpr hpv
      simp only [hpv_f, Bool.not_false, ↓reduceDIte, Bool.false_eq_true] at h
  have hprev :
      os_net_quic_access_os_net_quic_prev_commit_ok_typed pn prev_max cur_min prev_key_live = true <->
      (prev_key_live = 1 /\ 0 <= pn /\ pn < 4503599627370495 /\
       0 <= prev_max /\ prev_max < cur_min /\ cur_min < 4503599627370495 /\ pn < cur_min) := by
    simp only [os_net_quic_access_os_net_quic_prev_commit_ok_typed,
               dite_false_true, pn_valid_iff hpn, pn_valid_iff hpm, pn_valid_iff hcmn,
               aFxWrap_of_inFix61 hpn, aFxWrap_of_inFix61 hpm,
               aFxWrap_of_inFix61 hcmn, aFxWrap_of_inFix61 hpkl, w1, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hku :
      os_net_quic_access_os_net_quic_ku_commit_ok_typed
        token_valid rx_epoch cand_epoch cand_pn prev_max cur_min cur_max = true ->
      (token_valid = 1 /\ 0 <= rx_epoch /\ rx_epoch < 4503599627370495 /\
       cand_epoch = rx_epoch + 1 /\
       0 <= cand_pn /\ cand_pn < 4503599627370495 /\
       prev_max < cur_min /\ cur_min <= cur_max /\ cur_max < cand_pn) := by
    intro h
    simp only [os_net_quic_access_os_net_quic_ku_commit_ok_typed,
               os_net_quic_access_quic_max_pn_typed,
               dite_false_true, pn_valid_iff hcpn, pn_valid_iff hcmn, pn_valid_iff hcmx,
               aFxWrap_of_inFix61 htv, aFxWrap_of_inFix61 hre, aFxWrap_of_inFix61 hce,
               aFxWrap_of_inFix61 hcpn, aFxWrap_of_inFix61 hpm,
               aFxWrap_of_inFix61 hcmn, aFxWrap_of_inFix61 hcmx,
               wneg1, w0, w1, wmaxpn, decide_eq_true_eq] at h
    rcases h with ⟨ht1, hre0, hre_lt, hce_eq, hcpn_b, _, _, _, _, hpm_lt, hcm_le, hcand_gt⟩
    have hadd : aFxAddInt rx_epoch 1 = rx_epoch + 1 :=
      add_inFix61 hre (by unfold inFix61; omega) (by unfold inFix61; omega)
    rw [hadd, aFxWrap_of_inFix61 (by unfold inFix61; omega)] at hce_eq
    exact ⟨ht1, hre0, hre_lt, hce_eq, hcpn_b.1, hcpn_b.2, hpm_lt, hcm_le, hcand_gt⟩
  exact ⟨hcur, hprev, hku⟩

theorem Q8b_moving_window_rx_ku_dispatch_and_opposite_phase_interior_reject
    (pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live : Int)
    (hpp : inFix61 pkt_phase) (hcp : inFix61 cur_rx_phase) (hpn : inFix61 pn)
    (hpm : inFix61 prev_max) (hcmn : inFix61 cur_min) (hcmx : inFix61 cur_max)
    (hpkl : inFix61 prev_key_live) :
    ((pkt_phase ≠ cur_rx_phase /\ cur_min <= pn /\ pn <= cur_max) ->
      os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
        pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live = 0) /\
    (os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
        pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live = 2 ->
      (pkt_phase ≠ cur_rx_phase /\ pn < cur_min /\ prev_key_live = 1)) /\
    (os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
        pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live = 3 ->
      (pkt_phase ≠ cur_rx_phase /\ pn > cur_max /\ prev_max < cur_min /\ cur_min <= cur_max)) := by
  have hinterior :
      (pkt_phase ≠ cur_rx_phase /\ cur_min <= pn /\ pn <= cur_max) ->
      os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
        pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live = 0 := by
    rintro ⟨hneq, hge, hle⟩
    unfold os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
    simp only [os_net_quic_access_quic_rx_disp_reject_typed,
               aFxWrap_of_inFix61 hpp, aFxWrap_of_inFix61 hcp, aFxWrap_of_inFix61 hpn,
               aFxWrap_of_inFix61 hcmn, aFxWrap_of_inFix61 hcmx,
               hneq, show ¬(pn < cur_min) by omega, show ¬(pn > cur_max) by omega, ↓reduceDIte]
    by_cases c1 : (!(if _h : os_net_quic_access_os_net_quic_flag_p_typed pkt_phase = true then if _h : os_net_quic_access_os_net_quic_flag_p_typed cur_rx_phase = true then os_net_quic_access_os_net_quic_flag_p_typed prev_key_live else false else false)) = true
    . simp only [c1, ↓reduceDIte]
    . simp only [c1, Bool.false_eq_true, ↓reduceDIte]
      by_cases c2 : (!os_net_quic_access_os_net_quic_pn_valid_p_typed pn) = true
      . simp only [c2, ↓reduceDIte]
      . simp only [c2, Bool.false_eq_true, ↓reduceDIte]
        by_cases c3 : (decide (cur_min < aFxWrap 0) || decide (cur_max < aFxWrap 0)) = true <;>
          simp only [c3, Bool.false_eq_true, ↓reduceDIte]
  have hdisp2 :
      os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
        pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live = 2 ->
      (pkt_phase ≠ cur_rx_phase /\ pn < cur_min /\ prev_key_live = 1) := by
    intro h
    unfold os_net_quic_access_os_net_quic_rx_ku_dispatch_typed at h
    simp only [os_net_quic_access_quic_rx_disp_reject_typed,
               os_net_quic_access_quic_rx_disp_cur_typed,
               os_net_quic_access_quic_rx_disp_prev_typed,
               os_net_quic_access_quic_rx_disp_cand_typed,
               aFxWrap_of_inFix61 hpp, aFxWrap_of_inFix61 hcp, aFxWrap_of_inFix61 hpn,
               aFxWrap_of_inFix61 hcmn, aFxWrap_of_inFix61 hcmx] at h
    by_cases c1 : (!(if _h : os_net_quic_access_os_net_quic_flag_p_typed pkt_phase = true then if _h : os_net_quic_access_os_net_quic_flag_p_typed cur_rx_phase = true then os_net_quic_access_os_net_quic_flag_p_typed prev_key_live else false else false)) = true
    . simp only [c1, ↓reduceDIte] at h; omega
    . simp only [c1, Bool.false_eq_true, ↓reduceDIte] at h
      by_cases c2 : (!os_net_quic_access_os_net_quic_pn_valid_p_typed pn) = true
      . simp only [c2, ↓reduceDIte] at h; omega
      . simp only [c2, Bool.false_eq_true, ↓reduceDIte] at h
        by_cases c3 : pkt_phase = cur_rx_phase
        . simp only [c3, ↓reduceDIte] at h
          by_cases c3a : os_net_quic_access_os_net_quic_cur_commit_ok_typed pn prev_max cur_min cur_max = true <;>
            simp only [c3a, Bool.false_eq_true, ↓reduceDIte] at h <;> omega
        . simp only [c3, ↓reduceDIte] at h
          by_cases c4 : (decide (cur_min < aFxWrap 0) || decide (cur_max < aFxWrap 0)) = true
          . simp only [c4, ↓reduceDIte] at h; omega
          . simp only [c4, Bool.false_eq_true, ↓reduceDIte] at h
            by_cases c5 : pn < cur_min
            . simp only [c5, ↓reduceDIte] at h
              by_cases c5a : os_net_quic_access_os_net_quic_prev_commit_ok_typed pn prev_max cur_min prev_key_live = true
              . have hpkl1 : prev_key_live = 1 := by
                  have h' := (Q8a_three_ordering_guards_and_prev_cur_separation
                    pn prev_max cur_min cur_max prev_key_live 0 0 0 0
                    hpn hpm hcmn hcmx hpkl (by unfold inFix61; omega)
                    (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)).2.1
                  exact (h'.mp c5a).1
                exact ⟨c3, c5, hpkl1⟩
              . simp only [c5a, Bool.false_eq_true, ↓reduceDIte] at h; omega
            . simp only [c5, ↓reduceDIte] at h
              by_cases c6 : pn > cur_max
              . simp only [c6, ↓reduceDIte] at h
                by_cases c6a : (if _h : aFxWrap prev_max >= aFxWrap (-1) then if _h : os_net_quic_access_os_net_quic_pn_valid_p_typed cur_min = true then if _h : os_net_quic_access_os_net_quic_pn_valid_p_typed cur_max = true then if _h : aFxWrap prev_max < cur_min then decide (cur_min <= cur_max) else false else false else false else false) = true <;>
                  simp only [c6a, Bool.false_eq_true, ↓reduceDIte] at h <;> omega
              . simp only [c6, ↓reduceDIte] at h; omega
  have hdisp3 :
      os_net_quic_access_os_net_quic_rx_ku_dispatch_typed
        pkt_phase cur_rx_phase pn prev_max cur_min cur_max prev_key_live = 3 ->
      (pkt_phase ≠ cur_rx_phase /\ pn > cur_max /\ prev_max < cur_min /\ cur_min <= cur_max) := by
    intro h
    unfold os_net_quic_access_os_net_quic_rx_ku_dispatch_typed at h
    simp only [os_net_quic_access_quic_rx_disp_reject_typed,
               os_net_quic_access_quic_rx_disp_cur_typed,
               os_net_quic_access_quic_rx_disp_prev_typed,
               os_net_quic_access_quic_rx_disp_cand_typed,
               aFxWrap_of_inFix61 hpp, aFxWrap_of_inFix61 hcp, aFxWrap_of_inFix61 hpn,
               aFxWrap_of_inFix61 hpm, aFxWrap_of_inFix61 hcmn, aFxWrap_of_inFix61 hcmx] at h
    by_cases c1 : (!(if _h : os_net_quic_access_os_net_quic_flag_p_typed pkt_phase = true then if _h : os_net_quic_access_os_net_quic_flag_p_typed cur_rx_phase = true then os_net_quic_access_os_net_quic_flag_p_typed prev_key_live else false else false)) = true
    . simp only [c1, ↓reduceDIte] at h; omega
    . simp only [c1, Bool.false_eq_true, ↓reduceDIte] at h
      by_cases c2 : (!os_net_quic_access_os_net_quic_pn_valid_p_typed pn) = true
      . simp only [c2, ↓reduceDIte] at h; omega
      . simp only [c2, Bool.false_eq_true, ↓reduceDIte] at h
        by_cases c3 : pkt_phase = cur_rx_phase
        . simp only [c3, ↓reduceDIte] at h
          by_cases c3a : os_net_quic_access_os_net_quic_cur_commit_ok_typed pn prev_max cur_min cur_max = true <;>
            simp only [c3a, Bool.false_eq_true, ↓reduceDIte] at h <;> omega
        . simp only [c3, ↓reduceDIte] at h
          by_cases c4 : (decide (cur_min < aFxWrap 0) || decide (cur_max < aFxWrap 0)) = true
          . simp only [c4, ↓reduceDIte] at h; omega
          . simp only [c4, Bool.false_eq_true, ↓reduceDIte] at h
            by_cases c5 : pn < cur_min
            . simp only [c5, ↓reduceDIte] at h
              by_cases c5a : os_net_quic_access_os_net_quic_prev_commit_ok_typed pn prev_max cur_min prev_key_live = true <;>
                simp only [c5a, Bool.false_eq_true, ↓reduceDIte] at h <;> omega
            . simp only [c5, ↓reduceDIte] at h
              by_cases c6 : pn > cur_max
              . simp only [c6, ↓reduceDIte] at h
                by_cases c6a : (if _h : prev_max >= aFxWrap (-1) then if _h : os_net_quic_access_os_net_quic_pn_valid_p_typed cur_min = true then if _h : os_net_quic_access_os_net_quic_pn_valid_p_typed cur_max = true then if _h : prev_max < cur_min then decide (cur_min <= cur_max) else false else false else false else false) = true
                . simp only [dite_false_true, decide_eq_true_eq] at c6a
                  rcases c6a with ⟨_, _, _, hpm_lt, hcm_le⟩
                  exact ⟨c3, c6, hpm_lt, hcm_le⟩
                . simp only [c6a, Bool.false_eq_true, ↓reduceDIte] at h; omega
              . simp only [c6, ↓reduceDIte] at h; omega
  exact ⟨hinterior, hdisp2, hdisp3⟩

theorem Q8c_peer_tx_ku_local_tx_ku_prev_retain_and_aead_lifetime_ledger
    (rx_ku_next tx_ku hs_conf tx_acked rx_ku elapsed_ms pto_ms prev_pkts
     pkts_sealed aead_limit fail_cnt fail_limit : Int)
    (h1 : inFix61 rx_ku_next) (h2 : inFix61 tx_ku) (h3 : inFix61 hs_conf) (h4 : inFix61 tx_acked)
    (h5 : inFix61 rx_ku) (h6 : inFix61 elapsed_ms) (h7 : inFix61 pto_ms) (h8 : inFix61 prev_pkts)
    (h9 : inFix61 pkts_sealed) (h10 : inFix61 aead_limit)
    (h11 : inFix61 fail_cnt) (h12 : inFix61 fail_limit) :
    (os_net_quic_access_os_net_quic_peer_tx_ku_required_p_typed rx_ku_next tx_ku = true <->
      (1 <= rx_ku_next /\ rx_ku_next <= 4503599627370495 /\ 0 <= tx_ku /\ tx_ku < rx_ku_next)) /\
    (os_net_quic_access_os_net_quic_local_tx_ku_ok_typed hs_conf tx_acked tx_ku rx_ku = true <->
      (hs_conf = 1 /\ tx_acked = 1 /\ 0 <= tx_ku /\ tx_ku < 4503599627370495 /\
       0 <= rx_ku /\ tx_ku <= rx_ku)) /\
    (os_net_quic_access_os_net_quic_prev_key_retain_ok_typed elapsed_ms pto_ms prev_pkts = true ->
      (0 <= elapsed_ms /\ 1 <= pto_ms /\ pto_ms <= 60000 /\ elapsed_ms <= 3 * pto_ms /\
       0 <= prev_pkts /\ prev_pkts < 64)) /\
    (os_net_quic_access_os_net_quic_aead_limit_ok_typed pkts_sealed aead_limit = true <->
      (0 <= pkts_sealed /\ 1 <= aead_limit /\ aead_limit <= 281474976710655 /\
       pkts_sealed < aead_limit)) /\
    (os_net_quic_access_os_net_quic_aead_fail_ok_typed fail_cnt fail_limit = true <->
      (0 <= fail_cnt /\ 1 <= fail_limit /\ fail_limit <= 1024 /\ fail_cnt < fail_limit)) /\
    ((0 <= fail_cnt /\ fail_cnt <= fail_limit /\ 1 <= fail_limit /\ fail_limit <= 1024) ->
      (let next_cnt := os_net_quic_access_os_net_quic_aead_fail_inc_typed fail_cnt fail_limit
       next_cnt >= fail_cnt /\ next_cnt >= 1 /\
       (fail_cnt < fail_limit -> next_cnt = fail_cnt + 1) /\
       (fail_cnt >= fail_limit -> next_cnt = fail_limit))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  . simp only [os_net_quic_access_os_net_quic_peer_tx_ku_required_p_typed,
               os_net_quic_access_quic_max_pn_typed,
               aFxWrap_of_inFix61 h1, aFxWrap_of_inFix61 h2, w0, w1, wmaxpn,
               dite_false_true, decide_eq_true_eq]
  . simp only [os_net_quic_access_os_net_quic_local_tx_ku_ok_typed,
               os_net_quic_access_quic_max_pn_typed,
               aFxWrap_of_inFix61 h3, aFxWrap_of_inFix61 h4,
               aFxWrap_of_inFix61 h2, aFxWrap_of_inFix61 h5, w0, w1, wmaxpn,
               dite_false_true, decide_eq_true_eq]
  . intro h
    simp only [os_net_quic_access_os_net_quic_prev_key_retain_ok_typed,
               os_net_quic_access_quic_pto_max_ms_typed, os_net_quic_access_quic_prev_key_max_pkts_typed,
               aFxWrap_of_inFix61 h6, aFxWrap_of_inFix61 h7, aFxWrap_of_inFix61 h8,
               w0, w1, w64, w60000, dite_false_true, decide_eq_true_eq] at h
    rcases h with ⟨he0, hp1, hp60, hle3, hpp0, hpp64⟩
    have h2p : aFxAddInt pto_ms pto_ms = pto_ms + pto_ms :=
      add_inFix61 h7 h7 (by unfold inFix61; omega)
    have h3p : aFxAddInt pto_ms (pto_ms + pto_ms) = pto_ms + (pto_ms + pto_ms) :=
      add_inFix61 h7 (by unfold inFix61; omega) (by unfold inFix61; omega)
    rw [h2p, h3p, aFxWrap_of_inFix61 (by unfold inFix61; omega)] at hle3
    omega
  . simp only [os_net_quic_access_os_net_quic_aead_limit_ok_typed,
               os_net_quic_access_quic_aead_limit_chacha_typed,
               aFxWrap_of_inFix61 h9, aFxWrap_of_inFix61 h10, w0, w1, wchacha,
               dite_false_true, decide_eq_true_eq]
  . simp only [os_net_quic_access_os_net_quic_aead_fail_ok_typed,
               os_net_quic_access_quic_aead_fail_limit_typed,
               aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12, w0, w1, w1024,
               dite_false_true, decide_eq_true_eq]
  . rintro ⟨hfc0, hfc_le, hfl1, hfl1024⟩
    dsimp only
    have hval :
        os_net_quic_access_os_net_quic_aead_fail_inc_typed fail_cnt fail_limit =
        (if fail_cnt >= fail_limit then fail_limit else fail_cnt + 1) := by
      unfold os_net_quic_access_os_net_quic_aead_fail_inc_typed
      simp only [os_net_quic_access_quic_aead_fail_limit_typed,
                 aFxWrap_of_inFix61 h11, aFxWrap_of_inFix61 h12, w0, w1, w1024,
                 show ¬(fail_limit < 1) by omega, show ¬(fail_cnt < 0) by omega, ↓reduceDIte]
      have hgt : decide (fail_limit > 1024) = false := decide_eq_false (by omega)
      simp only [hgt, Bool.false_eq_true, ↓reduceDIte]
      by_cases hsat : fail_cnt >= fail_limit
      . simp only [hsat, ↓reduceDIte, ↓reduceIte]
      . simp only [hsat, ↓reduceDIte, ↓reduceIte]
        exact add_inFix61 h11 (by unfold inFix61; omega) (by unfold inFix61; omega)
    rw [hval]
    split <;> omega

end OsNetQuicSafety
