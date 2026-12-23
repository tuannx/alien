-- @alien-proof: extracted
/-
  PcapCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/pcap_checked.aln` (Classic libpcap 2.4
  LE/BE us/ns + PCAPNG 1.0 SHB/IDB/EPB/SPB/ISB + TLV Options anti-CVE checked validator
  and canonical classic libpcap 2.4 LE single-packet encoder), extracted mechanically
  into `PcapCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import PcapCheckedExtracted

namespace PcapCheckedProof
open AlienPrelude PcapCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector, Arithmetic, Bitwise & Witness Buffer Helpers -/

private theorem u8Len_nonneg (xs : List Int) : 0 ≤ aU8VecLenTyped xs := by
  unfold aU8VecLenTyped; rw [Int.ofNat_eq_natCast]; exact Int.natCast_nonneg _

private theorem i64Len_nonneg (xs : List Int) : 0 ≤ aI64VecLenTyped xs := by
  unfold aI64VecLenTyped; rw [Int.ofNat_eq_natCast]; exact Int.natCast_nonneg _

private theorem i64Len_set (xs : List Int) (i v : Int) :
    aI64VecLenTyped (aI64VecSetTyped xs i v) = aI64VecLenTyped xs := by
  unfold aI64VecLenTyped aI64VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem i64Ref_set_same (xs : List Int) (i v : Int) (hi0 : 0 ≤ i)
    (hi1 : i < aI64VecLenTyped xs) :
    aI64VecRefTyped (aI64VecSetTyped xs i v) i = v := by
  rw [show aI64VecLenTyped xs = (xs.length : Int) from Int.ofNat_eq_natCast _] at hi1
  unfold aI64VecRefTyped aI64VecSetTyped
  have hlt : i.toNat < xs.length := by omega
  simp only [show ¬ (i < 0) by omega, ↓reduceIte, List.getElem?_set_self hlt, Option.getD_some]

private theorem i64Ref_set_ne (xs : List Int) (i j v : Int) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hne : j ≠ i) :
    aI64VecRefTyped (aI64VecSetTyped xs i v) j = aI64VecRefTyped xs j := by
  unfold aI64VecRefTyped aI64VecSetTyped
  simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
             List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem put_i64_len (mt : List Int) (i v : Int) :
    aI64VecLenTyped (pcap_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold pcap_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (pcap_checked_put_i64_typed mt i v) i = v := by
  unfold pcap_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (pcap_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold pcap_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    pcap_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold pcap_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem meta_rc_in_bounds (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    pcap_checked_pcap_meta_rc_typed mt = aI64VecRefTyped mt 0 := by
  unfold pcap_checked_pcap_meta_rc_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  exact get_i64_in_bounds mt 0 (by omega) (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (pcap_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold pcap_checked_meta_write_typed; split
  · rfl
  · repeat rw [put_i64_len]

private theorem meta_fail_len (mt : List Int) (e : Int) :
    aI64VecLenTyped (pcap_checked_meta_fail_typed mt e) = aI64VecLenTyped mt := by
  unfold pcap_checked_meta_fail_typed
  exact meta_write_len mt e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)

private theorem meta_write_ref (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    aI64VecRefTyped (pcap_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold pcap_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have hcases : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    rfl

private theorem meta_fail_rc (mt : List Int) (e : Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    pcap_checked_pcap_meta_rc_typed (pcap_checked_meta_fail_typed mt e) = e := by
  rw [meta_rc_in_bounds _ (by rw [meta_fail_len]; exact hm)]
  unfold pcap_checked_meta_fail_typed
  rw [meta_write_ref mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) 0 (by omega) (by omega)]
  rfl

private theorem meta_fail_ref_hi (mt : List Int) (e j : Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (hj1 : 1 ≤ j) (hj10 : j < 10) :
    aI64VecRefTyped (pcap_checked_meta_fail_typed mt e) j = -1 := by
  unfold pcap_checked_meta_fail_typed
  rw [meta_write_ref mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) j (by omega) hj10]
  simp only [show j ≠ 0 by omega, ↓reduceIte, ite_self]

private theorem clear_short_meta_loop_len (mt : List Int) (rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (pcap_checked_clear_short_meta_loop_typed mt rem hrem) = aI64VecLenTyped mt := by
  fun_induction pcap_checked_clear_short_meta_loop_typed mt rem hrem
  · rfl
  · rename_i ih; rw [ih, put_i64_len]

private theorem clear_short_meta_loop_ref_ge (mt : List Int) (rem j : Int) (hrem : rem ≥ 0)
    (hj0 : 0 ≤ j) (hge : rem ≤ j) :
    aI64VecRefTyped (pcap_checked_clear_short_meta_loop_typed mt rem hrem) j =
      aI64VecRefTyped mt j := by
  fun_induction pcap_checked_clear_short_meta_loop_typed mt rem hrem
  · rfl
  · rename_i ih; rw [ih (by omega), put_i64_ref_ne _ _ _ _ hj0 (by omega)]

private theorem clear_short_meta_loop_ref_lt (mt : List Int) (rem j : Int) (hrem : rem ≥ 0)
    (hj0 : 0 ≤ j) (hj1 : j < rem) (hrlen : rem ≤ aI64VecLenTyped mt) :
    aI64VecRefTyped (pcap_checked_clear_short_meta_loop_typed mt rem hrem) j = -1 := by
  fun_induction pcap_checked_clear_short_meta_loop_typed mt rem hrem
  · omega
  · rename_i mt1 rem1 hrem1 hgt ih
    by_cases hjeq : j = rem1 - 1
    · subst hjeq
      rw [clear_short_meta_loop_ref_ge _ _ _ _ hj0 (by omega)]
      exact put_i64_ref_same mt1 (rem1 - 1) (-1) (by omega) (by omega)
    · exact ih (by omega) (by rw [put_i64_len]; omega)

private theorem clear_short_meta_len (mt : List Int) :
    aI64VecLenTyped (pcap_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt := by
  unfold pcap_checked_clear_short_meta_typed; dsimp only; split
  · rfl
  · exact clear_short_meta_loop_len mt (aI64VecLenTyped mt) (i64Len_nonneg mt)

private theorem clear_short_meta_ref_all (mt : List Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < aI64VecLenTyped mt) :
    aI64VecRefTyped (pcap_checked_clear_short_meta_typed mt) j = -1 := by
  unfold pcap_checked_clear_short_meta_typed; dsimp only; split
  · omega
  · exact clear_short_meta_loop_ref_lt mt (aI64VecLenTyped mt) j (i64Len_nonneg mt) hj0 hj1 (by omega)

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem u8Ref_set_same (xs : List Int) (i v : Int) (hi0 : 0 ≤ i)
    (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v < 256) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) i = v := by
  rw [show aU8VecLenTyped xs = (xs.length : Int) from Int.ofNat_eq_natCast _] at hi1
  unfold aU8VecRefTyped aU8VecSetTyped aU8Wrap
  have hlt : i.toNat < xs.length := by omega
  simp only [show ¬ (i < 0) by omega, ↓reduceIte, List.getElem?_set_self hlt, Option.getD_some]
  omega

private theorem u8Ref_set_ne (xs : List Int) (i j v : Int) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hne : j ≠ i) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) j = aU8VecRefTyped xs j := by
  unfold aU8VecRefTyped aU8VecSetTyped
  simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
             List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem put_u8_len (dst : List Int) (wp b : Int) :
    aU8VecLenTyped (pcap_checked_put_u8_typed dst wp b) = aU8VecLenTyped dst := by
  unfold pcap_checked_put_u8_typed; split
  · exact u8Len_set dst wp b
  · rfl

private theorem get_u8_put_u8_same (dst : List Int) (wp b : Int)
    (h0 : 0 ≤ wp) (h1 : wp < aU8VecLenTyped dst) (hb0 : 0 ≤ b) (hb1 : b ≤ 255) :
    pcap_checked_get_u8_typed (pcap_checked_put_u8_typed dst wp b) wp = b := by
  unfold pcap_checked_get_u8_typed pcap_checked_put_u8_typed
  have hc1 : ((((decide (wp ≥ 0)) && (decide (wp < aU8VecLenTyped dst))) &&
               (decide (b ≥ 0))) && (decide (b ≤ 255))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc1, ↓reduceDIte, u8Len_set]
  have hc2 : ((decide (wp ≥ 0)) && (decide (wp < aU8VecLenTyped dst))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc2, ↓reduceDIte]
  exact u8Ref_set_same dst wp b h0 h1 hb0 (by omega)

private theorem get_u8_put_u8_ne (dst : List Int) (wp j b : Int) (hne : j ≠ wp) :
    pcap_checked_get_u8_typed (pcap_checked_put_u8_typed dst wp b) j =
      pcap_checked_get_u8_typed dst j := by
  unfold pcap_checked_get_u8_typed pcap_checked_put_u8_typed; split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [u8Len_set]; split
    · rename_i hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact u8Ref_set_ne dst wp j b (by omega) (by omega) hne
    · rfl
  · rfl

private theorem get_u8_range (buf : List Int) (i : Int) :
    0 ≤ pcap_checked_get_u8_typed buf i ∧ pcap_checked_get_u8_typed buf i < 256 := by
  unfold pcap_checked_get_u8_typed; split
  · unfold aU8VecRefTyped aU8Wrap; dsimp only; split <;> omega
  · omega

private theorem check_span_iff (n off slen : Int) :
    pcap_checked_check_span_typed n off slen = true ↔
      0 ≤ n ∧ 0 ≤ off ∧ off ≤ n ∧ 0 ≤ slen ∧ slen ≤ n - off := by
  unfold pcap_checked_check_span_typed
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem sparseBuf_exists (n : Nat) (f : Nat → Int) :
    ∃ xs : List Int, xs.length = n ∧ ∀ k : Nat, k < n → xs[k]? = some (f k) :=
  ⟨List.ofFn (fun i : Fin n => f i.val), by simp, fun k hk => by simp [hk]⟩

private noncomputable def sparseBuf (n : Nat) (f : Nat → Int) : List Int :=
  Classical.choose (sparseBuf_exists n f)

private theorem sparseBuf_len (n : Nat) (f : Nat → Int) :
    aU8VecLenTyped (sparseBuf n f) = (n : Int) := by
  unfold aU8VecLenTyped sparseBuf
  rw [(Classical.choose_spec (sparseBuf_exists n f)).1]; rfl

private theorem sparseBuf_get (n : Nat) (f : Nat → Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < (n : Int)) (hf0 : 0 ≤ f j.toNat) (hf1 : f j.toNat < 256) :
    pcap_checked_get_u8_typed (sparseBuf n f) j = f j.toNat := by
  unfold pcap_checked_get_u8_typed sparseBuf aU8VecLenTyped aU8VecRefTyped aU8Wrap
  have hspec := Classical.choose_spec (sparseBuf_exists n f)
  rw [hspec.1]
  have hcond : ((decide (j ≥ 0)) && (decide (j < Int.ofNat n))) = true := by
    rw [Int.ofNat_eq_natCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond, ↓reduceDIte, show ¬ (j < 0) by omega, ↓reduceIte,
             hspec.2 j.toNat (by omega), Option.getD_some]
  omega

private theorem dirtyMeta_exists :
    ∃ xs : List Int, xs.length = 10 := ⟨List.replicate 10 99, by simp⟩

private noncomputable def dirtyMeta : List Int :=
  Classical.choose dirtyMeta_exists

private theorem dirtyMeta_len : aI64VecLenTyped dirtyMeta = 10 := by
  unfold aI64VecLenTyped dirtyMeta
  rw [Classical.choose_spec dirtyMeta_exists]; rfl

/-! ## Section 2: Public Theorems -/

/-- 1. Flag constants (`1, 2, 4, 8`), `pcap-flags-valid?` iff `0 <= flags <= 15`,
    exhaustive `flag-set?` decoding across `0..15`, unknown bit rejection, and
    `pad4` 4-byte alignment properties. -/
theorem pcap_flags_and_constants_universal (flags bit n : Int) :
    pcap_checked_pcap_flag_allow_pcapng_typed = 1 ∧
    pcap_checked_pcap_flag_require_ethernet_typed = 2 ∧
    pcap_checked_pcap_flag_require_monotonic_ts_typed = 4 ∧
    pcap_checked_pcap_flag_forbid_truncated_typed = 8 ∧
    pcap_checked_max_fixnum_typed = 1152921504606846975 ∧
    (pcap_checked_pcap_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 15) ∧
    (bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 → pcap_checked_flag_set_p_typed flags bit = false) ∧
    (∀ f : Fin 16,
      pcap_checked_flag_set_p_typed (Int.ofNat f.val) 1 = decide (f.val % 2 = 1) ∧
      pcap_checked_flag_set_p_typed (Int.ofNat f.val) 2 = decide ((f.val / 2) % 2 = 1) ∧
      pcap_checked_flag_set_p_typed (Int.ofNat f.val) 4 = decide ((f.val / 4) % 2 = 1) ∧
      pcap_checked_flag_set_p_typed (Int.ofNat f.val) 8 = decide ((f.val / 8) % 2 = 1)) ∧
    (0 ≤ n → n ≤ pcap_checked_pad4_typed n ∧ pcap_checked_pad4_typed n < n + 4 ∧
             Int.fmod (pcap_checked_pad4_typed n) 4 = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold pcap_checked_pcap_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · intro h1 h2 h4 h8
    unfold pcap_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, ↓reduceDIte]
  · intro f; revert f; decide
  · intro hn
    unfold pcap_checked_pad4_typed
    simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega

/-- 2. `pcap-err-msg` maps every error code `-1..-12` to a non-empty, pairwise-distinct
    diagnostic message, and any other code to the fallback `"pcap: malformed"`. -/
theorem pcap_err_msg_complete_universal (r : Int) :
    (∀ k : Fin 12,
      (pcap_checked_pcap_err_msg_typed (-(Int.ofNat k.val + 1))).length > 0 ∧
      pcap_checked_pcap_err_msg_typed (-(Int.ofNat k.val + 1)) ≠
        pcap_checked_pcap_err_msg_typed 0) ∧
    (∀ a b : Fin 12, a ≠ b →
      pcap_checked_pcap_err_msg_typed (-(Int.ofNat a.val + 1)) ≠
        pcap_checked_pcap_err_msg_typed (-(Int.ofNat b.val + 1))) ∧
    ((r < -12 ∨ r > -1) →
      pcap_checked_pcap_err_msg_typed r = pcap_checked_pcap_err_msg_typed 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; revert k; decide
  · intro a b; revert a b; decide
  · intro hr
    unfold pcap_checked_pcap_err_msg_typed
    have hne : ∀ c : Int, -12 ≤ c → c ≤ -1 → r ≠ c := by omega
    simp only [hne (-1) (by omega) (by omega), hne (-2) (by omega) (by omega),
               hne (-3) (by omega) (by omega), hne (-4) (by omega) (by omega),
               hne (-5) (by omega) (by omega), hne (-6) (by omega) (by omega),
               hne (-7) (by omega) (by omega), hne (-8) (by omega) (by omega),
               hne (-9) (by omega) (by omega), hne (-10) (by omega) (by omega),
               hne (-11) (by omega) (by omega), hne (-12) (by omega) (by omega),
               ↓reduceDIte]
    decide

/-- 3. Undersized metadata (`len mt < 10`): `pcap-validate-into` clears every existing
    slot `0 <= j < len mt` to `-1` via `clear-short-meta`, preserves `len mt`, and
    `pcap-meta-rc` returns `-1`. -/
theorem pcap_validate_short_meta_cleared_universal
    (buf mt : List Int) (off slen flags max_pkts max_snap : Int)
    (hshort : aI64VecLenTyped mt < 10) :
    let res := pcap_checked_pcap_validate_into_typed buf off slen flags max_pkts max_snap mt
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    pcap_checked_pcap_meta_rc_typed res = -1 ∧
    (∀ j : Int, 0 ≤ j → j < aI64VecLenTyped mt → aI64VecRefTyped res j = -1) := by
  dsimp only
  have hres : pcap_checked_pcap_validate_into_typed buf off slen flags max_pkts max_snap mt =
      pcap_checked_clear_short_meta_typed mt := by
    unfold pcap_checked_pcap_validate_into_typed
    simp only [hshort, ↓reduceDIte]
  rw [hres]
  refine ⟨clear_short_meta_len mt, ?_, fun j hj0 hj1 => clear_short_meta_ref_all mt j hj0 hj1⟩
  unfold pcap_checked_pcap_meta_rc_typed
  rw [clear_short_meta_len]
  simp only [hshort, ↓reduceDIte]

/-- 4. Invalid arguments, span bounds, flags (`< 0` or `> 15`), or caps (`< 1` or
    `> MAX_FIXNUM = 1152921504606846975`) return `-1` in `meta[0]` and clear all
    slots `1..9` to `-1` (preserving `len mt`). -/
theorem pcap_validate_bad_args_and_caps_universal
    (buf mt : List Int) (off slen flags max_pkts max_snap : Int)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (hbad : ¬ (0 ≤ off ∧ off ≤ aU8VecLenTyped buf ∧ 0 ≤ slen ∧ slen ≤ aU8VecLenTyped buf - off) ∨
            flags < 0 ∨ flags > 15 ∨
            max_pkts < 1 ∨ max_pkts > 1152921504606846975 ∨
            max_snap < 1 ∨ max_snap > 1152921504606846975) :
    let res := pcap_checked_pcap_validate_into_typed buf off slen flags max_pkts max_snap mt
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    pcap_checked_pcap_meta_rc_typed res = -1 ∧
    (∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) := by
  dsimp only
  have hn := u8Len_nonneg buf
  have hcond :
      (if _h : (!(pcap_checked_check_span_typed (aU8VecLenTyped buf) off slen)) then true
       else if _h : (!(pcap_checked_pcap_flags_valid_p_typed flags)) then true
       else if _h : max_pkts < 1 then true
       else if _h : max_pkts > pcap_checked_max_fixnum_typed then true
       else if _h : max_snap < 1 then true
       else decide (max_snap > pcap_checked_max_fixnum_typed)) = true := by
    unfold pcap_checked_check_span_typed pcap_checked_pcap_flags_valid_p_typed
           pcap_checked_max_fixnum_typed
    repeat (first | split | (simp only [Bool.and_eq_true, Bool.not_eq_true',
                                        Bool.and_eq_false_iff, decide_eq_true_eq,
                                        decide_eq_false_iff_not] at * <;> omega))
  have hres : pcap_checked_pcap_validate_into_typed buf off slen flags max_pkts max_snap mt =
      pcap_checked_meta_fail_typed mt (-1) := by
    unfold pcap_checked_pcap_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hcond, ↓reduceDIte]
  rw [hres]
  exact ⟨meta_fail_len mt (-1), meta_fail_rc mt (-1) hm,
         fun j hj1 hj10 => meta_fail_ref_hi mt (-1) j hm hj1 hj10⟩

/-- 5. With valid args and `len mt >= 10`, either `slen < 24` or an unknown 4-byte
    magic (not classic LE/BE us/ns or PCAPNG `0x0A0D0D0A`) returns `-2` across `meta[0..9]`. -/
theorem pcap_validate_short_or_bad_magic_universal
    (buf mt : List Int) (off slen flags max_pkts max_snap : Int)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (hoff : 0 ≤ off ∧ off ≤ aU8VecLenTyped buf)
    (hslen : 0 ≤ slen ∧ slen ≤ aU8VecLenTyped buf - off)
    (hflags : 0 ≤ flags ∧ flags ≤ 15)
    (hpkts : 1 ≤ max_pkts ∧ max_pkts ≤ 1152921504606846975)
    (hsnap : 1 ≤ max_snap ∧ max_snap ≤ 1152921504606846975)
    (hbad : slen < 24 ∨
      (let m := pcap_checked_get_be32_typed buf off
       m ≠ 3569595041 ∧ m ≠ 2712847316 ∧ m ≠ 1295823521 ∧ m ≠ 2712812621 ∧ m ≠ 168627466)) :
    let res := pcap_checked_pcap_validate_into_typed buf off slen flags max_pkts max_snap mt
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    pcap_checked_pcap_meta_rc_typed res = -2 ∧
    (∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) := by
  dsimp only
  have hn := u8Len_nonneg buf
  have hspan : pcap_checked_check_span_typed (aU8VecLenTyped buf) off slen = true :=
    (check_span_iff _ _ _).mpr ⟨hn, hoff.1, hoff.2, hslen.1, hslen.2⟩
  have hfv : pcap_checked_pcap_flags_valid_p_typed flags = true := by
    unfold pcap_checked_pcap_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hres : pcap_checked_pcap_validate_into_typed buf off slen flags max_pkts max_snap mt =
      pcap_checked_meta_fail_typed mt (-2) := by
    unfold pcap_checked_pcap_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hspan, hfv,
               pcap_checked_max_fixnum_typed,
               show ¬ (max_pkts < 1) by omega,
               show ¬ (max_pkts > 1152921504606846975) by omega,
               show ¬ (max_snap < 1) by omega,
               decide_eq_true_eq,
               show ¬ (max_snap > 1152921504606846975) by omega,
               Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    rcases hbad with hlt | hmag
    · simp only [hlt, ↓reduceDIte]
    · by_cases hlt2 : slen < 24
      · simp only [hlt2, ↓reduceDIte]
      · simp only [hlt2, ↓reduceDIte]
        dsimp only at hmag
        rcases hmag with ⟨h1, h2, h3, h4, h5⟩
        simp only [h1, h2, h3, h4, h5, ↓reduceDIte]
  rw [hres]
  exact ⟨meta_fail_len mt (-2), meta_fail_rc mt (-2) hm,
         fun j hj1 hj10 => meta_fail_ref_hi mt (-2) j hm hj1 hj10⟩

/-- 6. Classic libpcap 2.4 header guards (`validate-classic`): `slen < 24` returns `-2`,
    `version != (2, 4)` returns `-3`, `snaplen = 0` or `snaplen > max_snap` returns `-4`,
    and `REQUIRE-ETHERNET` (bit 2) with `linktype != 1` returns `-4` (for LE/BE and us/ns). -/
theorem pcap_classic_header_version_and_snaplen_guards_universal
    (buf mt : List Int) (off slen : Int) (be : Bool) (fmt flags max_pkts max_snap : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    let vmaj := pcap_checked_get_u16_typed buf (off + 4) be
    let vmin := pcap_checked_get_u16_typed buf (off + 6) be
    let snap := pcap_checked_get_u32_typed buf (off + 16) be
    let ltype := pcap_checked_get_u32_typed buf (off + 20) be
    let res := pcap_checked_validate_classic_typed buf off slen be fmt flags max_pkts max_snap mt
    (slen < 24 → pcap_checked_pcap_meta_rc_typed res = -2) ∧
    (24 ≤ slen → (vmaj ≠ 2 ∨ vmin ≠ 4) →
      pcap_checked_pcap_meta_rc_typed res = -3 ∧
      ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) ∧
    (24 ≤ slen → vmaj = 2 → vmin = 4 →
      (snap = 0 ∨ snap > max_snap ∨ (pcap_checked_flag_set_p_typed flags 2 = true ∧ ltype ≠ 1)) →
      pcap_checked_pcap_meta_rc_typed res = -4 ∧
      ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hres : pcap_checked_validate_classic_typed buf off slen be fmt flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-2) := by
      unfold pcap_checked_validate_classic_typed; simp only [hlt, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-2) hm
  · intro hge hver
    have hcond : ((!(decide (pcap_checked_get_u16_typed buf (off + 4) be = 2))) ||
                  (!(decide (pcap_checked_get_u16_typed buf (off + 6) be = 4)))) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact hver
    have hres : pcap_checked_validate_classic_typed buf off slen be fmt flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-3) := by
      unfold pcap_checked_validate_classic_typed
      simp only [show ¬ (slen < 24) by omega, hcond, ↓reduceDIte]
    rw [hres]
    exact ⟨meta_fail_rc mt (-3) hm, fun j hj1 hj10 => meta_fail_ref_hi mt (-3) j hm hj1 hj10⟩
  · intro hge hmaj hmin hbad
    have hres : pcap_checked_validate_classic_typed buf off slen be fmt flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-4) := by
      unfold pcap_checked_validate_classic_typed
      simp only [show ¬ (slen < 24) by omega, hmaj, hmin, decide_true, Bool.not_true,
                 Bool.or_self, Bool.false_eq_true, ↓reduceDIte]
      rcases hbad with hs0 | hso | ⟨heth, hlt⟩
      · have hc : ((decide (pcap_checked_get_u32_typed buf (off + 16) be = 0)) ||
                   (decide (pcap_checked_get_u32_typed buf (off + 16) be > max_snap))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; left; exact hs0
        simp only [hc, ↓reduceDIte]
      · have hc : ((decide (pcap_checked_get_u32_typed buf (off + 16) be = 0)) ||
                   (decide (pcap_checked_get_u32_typed buf (off + 16) be > max_snap))) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact hso
        simp only [hc, ↓reduceDIte]
      · by_cases hs : ((decide (pcap_checked_get_u32_typed buf (off + 16) be = 0)) ||
                       (decide (pcap_checked_get_u32_typed buf (off + 16) be > max_snap))) = true
        · simp only [hs, ↓reduceDIte]
        · simp only [hs, ↓reduceDIte, heth, Bool.true_and, Bool.not_eq_true',
                     decide_eq_false_iff_not, hlt, Bool.false_eq_true, not_false_eq_true]
    rw [hres]
    exact ⟨meta_fail_rc mt (-4) hm, fun j hj1 hj10 => meta_fail_ref_hi mt (-4) j hm hj1 hj10⟩

/-- 7. Classic packet step bounds & cap guards (`step-classic-pkt`): truncated packet
    header (`end - cur < 16`) or payload (`incl > end - cur - 16`) returns `-5`;
    `pkts >= max_pkts`, `incl > snaplen`, `incl > orig`, or (`incl < orig` under
    `FORBID-TRUNCATED` bit 8) returns `-6`. -/
theorem pcap_step_classic_pkt_bounds_and_caps_universal
    (buf mt : List Int) (cur end_v : Int) (be : Bool)
    (fmt flags max_pkts snaplen prev_sec prev_sub : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    let incl := pcap_checked_get_u32_typed buf (cur + 8) be
    let orig := pcap_checked_get_u32_typed buf (cur + 12) be
    let pkts := pcap_checked_get_i64_typed mt 5
    let res := pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                 snaplen prev_sec prev_sub mt
    (end_v - cur < 16 ∨ incl > (end_v - cur) - 16 →
      pcap_checked_pcap_meta_rc_typed res = -5) ∧
    (16 ≤ end_v - cur → incl ≤ (end_v - cur) - 16 →
      (pkts ≥ max_pkts ∨ incl > snaplen ∨ incl > orig ∨
       (incl < orig ∧ pcap_checked_flag_set_p_typed flags 8 = true)) →
      pcap_checked_pcap_meta_rc_typed res = -6) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h5
    have hres : pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                  snaplen prev_sec prev_sub mt = pcap_checked_meta_fail_typed mt (-5) := by
      unfold pcap_checked_step_classic_pkt_typed
      rcases h5 with h16 | hinc
      · simp only [h16, ↓reduceDIte]
      · by_cases h16 : end_v - cur < 16
        · simp only [h16, ↓reduceDIte]
        · simp only [h16, hinc, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-5) hm
  · intro h16 hinc h6
    have hcond :
        (if _h : pcap_checked_get_i64_typed mt 5 ≥ max_pkts then true
         else if _h : pcap_checked_get_u32_typed buf (cur + 8) be > snaplen then true
         else if _h : pcap_checked_get_u32_typed buf (cur + 8) be >
                      pcap_checked_get_u32_typed buf (cur + 12) be then true
         else if _h : decide (pcap_checked_get_u32_typed buf (cur + 8) be <
                              pcap_checked_get_u32_typed buf (cur + 12) be) = true
              then pcap_checked_flag_set_p_typed flags 8 else false) = true := by
      rcases h6 with hp | hs | ho | ⟨htr, hf8⟩
      · simp only [hp, ↓reduceDIte]
      · by_cases hp : pcap_checked_get_i64_typed mt 5 ≥ max_pkts <;> simp only [hp, hs, ↓reduceDIte]
      · by_cases hp : pcap_checked_get_i64_typed mt 5 ≥ max_pkts
        · simp only [hp, ↓reduceDIte]
        · by_cases hs : pcap_checked_get_u32_typed buf (cur + 8) be > snaplen <;>
            simp only [hp, hs, ho, ↓reduceDIte]
      · repeat (first | (split; try rfl) | (simp only [decide_eq_true_eq] at *; omega) | exact hf8)
    have hres : pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                  snaplen prev_sec prev_sub mt = pcap_checked_meta_fail_typed mt (-6) := by
      unfold pcap_checked_step_classic_pkt_typed
      simp only [show ¬ (end_v - cur < 16) by omega,
                 show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be > (end_v - cur) - 16) by omega,
                 hcond, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-6) hm

/-- 8. Classic packet timestamp guards (`step-classic-pkt`): out-of-range sub-second
    timestamp (`>= 10^6` us when `fmt = 1`, `>= 10^9` ns otherwise) returns `-7`;
    timestamp regression under `REQUIRE-MONOTONIC-TS` (bit 4) with `pkts > 0` returns `-8`. -/
theorem pcap_step_classic_pkt_timestamp_guards_universal
    (buf mt : List Int) (cur end_v : Int) (be : Bool)
    (fmt flags max_pkts snaplen prev_sec prev_sub : Int)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (h16 : 16 ≤ end_v - cur)
    (hinc : pcap_checked_get_u32_typed buf (cur + 8) be ≤ (end_v - cur) - 16)
    (hpkt : pcap_checked_get_i64_typed mt 5 < max_pkts)
    (hsnap : pcap_checked_get_u32_typed buf (cur + 8) be ≤ snaplen)
    (horig : pcap_checked_get_u32_typed buf (cur + 8) be ≤ pcap_checked_get_u32_typed buf (cur + 12) be)
    (htrunc : pcap_checked_get_u32_typed buf (cur + 8) be < pcap_checked_get_u32_typed buf (cur + 12) be →
              pcap_checked_flag_set_p_typed flags 8 = false) :
    let ts_sec := pcap_checked_get_u32_typed buf cur be
    let ts_sub := pcap_checked_get_u32_typed buf (cur + 4) be
    let sub_lim := if fmt = 1 then 1000000 else 1000000000
    let res := pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                 snaplen prev_sec prev_sub mt
    (ts_sub ≥ sub_lim → pcap_checked_pcap_meta_rc_typed res = -7) ∧
    (ts_sub < sub_lim →
     pcap_checked_flag_set_p_typed flags 4 = true →
     pcap_checked_get_i64_typed mt 5 > 0 →
     (ts_sec < prev_sec ∨ (ts_sec = prev_sec ∧ ts_sub < prev_sub)) →
     pcap_checked_pcap_meta_rc_typed res = -8) := by
  dsimp only
  have hno6 :
      (if _h : pcap_checked_get_i64_typed mt 5 ≥ max_pkts then true
       else if _h : pcap_checked_get_u32_typed buf (cur + 8) be > snaplen then true
       else if _h : pcap_checked_get_u32_typed buf (cur + 8) be >
                    pcap_checked_get_u32_typed buf (cur + 12) be then true
       else if _h : decide (pcap_checked_get_u32_typed buf (cur + 8) be <
                            pcap_checked_get_u32_typed buf (cur + 12) be) = true
            then pcap_checked_flag_set_p_typed flags 8 else false) = false := by
    simp only [show ¬ (pcap_checked_get_i64_typed mt 5 ≥ max_pkts) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be > snaplen) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be >
                       pcap_checked_get_u32_typed buf (cur + 12) be) by omega,
               ↓reduceDIte]
    split
    · rename_i hlt; simp only [decide_eq_true_eq] at hlt; exact htrunc hlt
    · rfl
  refine ⟨?_, ?_⟩
  · intro hsub
    have hres : pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                  snaplen prev_sec prev_sub mt = pcap_checked_meta_fail_typed mt (-7) := by
      unfold pcap_checked_step_classic_pkt_typed
      simp only [show ¬ (end_v - cur < 16) by omega,
                 show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be > (end_v - cur) - 16) by omega,
                 hno6, Bool.false_eq_true, ↓reduceDIte]
      have hsub' : pcap_checked_get_u32_typed buf (cur + 4) be ≥
          (if _h : fmt = 1 then 1000000 else 1000000000) := by
        split <;> (rename_i hf; simp only [hf, ↓reduceIte] at hsub; exact hsub)
      simp only [hsub', ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-7) hm
  · intro hsub hf4 hpos hreg
    have hsub' : ¬ (pcap_checked_get_u32_typed buf (cur + 4) be ≥
        (if _h : fmt = 1 then 1000000 else 1000000000)) := by
      split <;> (rename_i hf; simp only [hf, ↓reduceIte] at hsub; omega)
    have hmono :
        (((pcap_checked_flag_set_p_typed flags 4) &&
          (decide (pcap_checked_get_i64_typed mt 5 > 0))) &&
         ((decide (pcap_checked_get_u32_typed buf cur be < prev_sec)) ||
          ((decide (pcap_checked_get_u32_typed buf cur be = prev_sec)) &&
           (decide (pcap_checked_get_u32_typed buf (cur + 4) be < prev_sub))))) = true := by
      simp only [hf4, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hpos, hreg⟩
    have hres : pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                  snaplen prev_sec prev_sub mt = pcap_checked_meta_fail_typed mt (-8) := by
      unfold pcap_checked_step_classic_pkt_typed
      simp only [show ¬ (end_v - cur < 16) by omega,
                 show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be > (end_v - cur) - 16) by omega,
                 hno6, Bool.false_eq_true, hsub', hmono, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-8) hm

/-- 9. Classic packet step acceptance (`step-classic-pkt`): when all guards pass,
    advances `meta[0] = cur + 16 + incl`, increments `meta[5]`, adds `incl` to
    `meta[6]`, updates `meta[8]` and `meta[9]` for truncation, and preserves
    `len mt` and slots `1, 2, 3, 4, 7`. -/
theorem pcap_step_classic_pkt_accept_slots_universal
    (buf mt : List Int) (cur end_v : Int) (be : Bool)
    (fmt flags max_pkts snaplen prev_sec prev_sub : Int)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (h16 : 16 ≤ end_v - cur)
    (hinc : pcap_checked_get_u32_typed buf (cur + 8) be ≤ (end_v - cur) - 16)
    (hpkt : pcap_checked_get_i64_typed mt 5 < max_pkts)
    (hsnap : pcap_checked_get_u32_typed buf (cur + 8) be ≤ snaplen)
    (horig : pcap_checked_get_u32_typed buf (cur + 8) be ≤ pcap_checked_get_u32_typed buf (cur + 12) be)
    (htrunc : pcap_checked_get_u32_typed buf (cur + 8) be < pcap_checked_get_u32_typed buf (cur + 12) be →
              pcap_checked_flag_set_p_typed flags 8 = false)
    (hsub : pcap_checked_get_u32_typed buf (cur + 4) be <
            (if fmt = 1 then 1000000 else 1000000000))
    (hmono : pcap_checked_flag_set_p_typed flags 4 = true →
             pcap_checked_get_i64_typed mt 5 > 0 →
             pcap_checked_get_u32_typed buf cur be > prev_sec ∨
             (pcap_checked_get_u32_typed buf cur be = prev_sec ∧
              pcap_checked_get_u32_typed buf (cur + 4) be ≥ prev_sub)) :
    let incl := pcap_checked_get_u32_typed buf (cur + 8) be
    let orig := pcap_checked_get_u32_typed buf (cur + 12) be
    let tr := decide (incl < orig)
    let res := pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
                 snaplen prev_sec prev_sub mt
    aI64VecLenTyped res = aI64VecLenTyped mt ∧
    aI64VecRefTyped res 0 = cur + 16 + incl ∧
    aI64VecRefTyped res 5 = aI64VecRefTyped mt 5 + 1 ∧
    aI64VecRefTyped res 6 = aI64VecRefTyped mt 6 + incl ∧
    aI64VecRefTyped res 8 = (if tr then aI64VecRefTyped mt 8 + 1 else aI64VecRefTyped mt 8) ∧
    aI64VecRefTyped res 9 = (if tr then aFxOrInt (aI64VecRefTyped mt 9) 1 else aI64VecRefTyped mt 9) ∧
    (∀ j : Int, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 7) →
      aI64VecRefTyped res j = aI64VecRefTyped mt j) := by
  dsimp only
  have hno6 :
      (if _h : pcap_checked_get_i64_typed mt 5 ≥ max_pkts then true
       else if _h : pcap_checked_get_u32_typed buf (cur + 8) be > snaplen then true
       else if _h : pcap_checked_get_u32_typed buf (cur + 8) be >
                    pcap_checked_get_u32_typed buf (cur + 12) be then true
       else if _h : decide (pcap_checked_get_u32_typed buf (cur + 8) be <
                            pcap_checked_get_u32_typed buf (cur + 12) be) = true
            then pcap_checked_flag_set_p_typed flags 8 else false) = false := by
    simp only [show ¬ (pcap_checked_get_i64_typed mt 5 ≥ max_pkts) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be > snaplen) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be >
                       pcap_checked_get_u32_typed buf (cur + 12) be) by omega,
               ↓reduceDIte]
    split
    · rename_i hlt; simp only [decide_eq_true_eq] at hlt; exact htrunc hlt
    · rfl
  have hsub' : ¬ (pcap_checked_get_u32_typed buf (cur + 4) be ≥
      (if _h : fmt = 1 then 1000000 else 1000000000)) := by
    split <;> (rename_i hf; simp only [hf, ↓reduceIte] at hsub; omega)
  have hno8 :
      ¬ ((((pcap_checked_flag_set_p_typed flags 4) &&
           (decide (pcap_checked_get_i64_typed mt 5 > 0))) &&
          ((decide (pcap_checked_get_u32_typed buf cur be < prev_sec)) ||
           ((decide (pcap_checked_get_u32_typed buf cur be = prev_sec)) &&
            (decide (pcap_checked_get_u32_typed buf (cur + 4) be < prev_sub))))) = true) := by
    intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hm' := hmono h.1.1 h.1.2
    omega
  have hstep :
      pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags max_pkts
        snaplen prev_sec prev_sub mt =
      pcap_checked_put_i64_typed
        (pcap_checked_put_i64_typed
          (pcap_checked_put_i64_typed
            (pcap_checked_put_i64_typed
              (pcap_checked_put_i64_typed mt 0
                ((cur + 16) + pcap_checked_get_u32_typed buf (cur + 8) be))
              5 (pcap_checked_get_i64_typed mt 5 + 1))
            6 (pcap_checked_get_i64_typed mt 6 + pcap_checked_get_u32_typed buf (cur + 8) be))
          8 (if _h : decide (pcap_checked_get_u32_typed buf (cur + 8) be <
                             pcap_checked_get_u32_typed buf (cur + 12) be) = true
             then pcap_checked_get_i64_typed mt 8 + 1 else pcap_checked_get_i64_typed mt 8))
        9 (if _h : decide (pcap_checked_get_u32_typed buf (cur + 8) be <
                           pcap_checked_get_u32_typed buf (cur + 12) be) = true
           then aFxOrInt (pcap_checked_get_i64_typed mt 9) 1 else pcap_checked_get_i64_typed mt 9) := by
    unfold pcap_checked_step_classic_pkt_typed
    simp only [show ¬ (end_v - cur < 16) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be > (end_v - cur) - 16) by omega,
               hno6, Bool.false_eq_true, hsub', hno8, ↓reduceDIte]
  rw [hstep]
  have hg5 := get_i64_in_bounds mt 5 (by omega) (by omega)
  have hg6 := get_i64_in_bounds mt 6 (by omega) (by omega)
  have hg8 := get_i64_in_bounds mt 8 (by omega) (by omega)
  have hg9 := get_i64_in_bounds mt 9 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [put_i64_len]
  · repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by omega)]
  · repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega), hg5]
  · repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega), hg6]
  · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
        put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega), hg8]
    rfl
  · rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega), hg9]
    rfl
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      (repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)]))

private theorem step_classic_pkt_len
    (buf mt : List Int) (cur end_v : Int) (be : Bool)
    (fmt flags max_pkts snaplen prev_sec prev_sub : Int) :
    aI64VecLenTyped (pcap_checked_step_classic_pkt_typed buf cur end_v be fmt flags
      max_pkts snaplen prev_sec prev_sub mt) = aI64VecLenTyped mt := by
  unfold pcap_checked_step_classic_pkt_typed
  by_cases h1 : end_v - cur < 16
  · simp only [h1, ↓reduceDIte]; exact meta_fail_len _ _
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : pcap_checked_get_u32_typed buf (cur + 8) be > (end_v - cur) - 16
    · simp only [h2, ↓reduceDIte]; exact meta_fail_len _ _
    · simp only [h2, ↓reduceDIte]
      by_cases h3 :
          (if _h : pcap_checked_get_i64_typed mt 5 ≥ max_pkts then true
           else if _h : pcap_checked_get_u32_typed buf (cur + 8) be > snaplen then true
           else if _h : pcap_checked_get_u32_typed buf (cur + 8) be >
                        pcap_checked_get_u32_typed buf (cur + 12) be then true
           else if _h : decide (pcap_checked_get_u32_typed buf (cur + 8) be <
                                pcap_checked_get_u32_typed buf (cur + 12) be) = true
                then pcap_checked_flag_set_p_typed flags 8 else false) = true
      · simp only [h3, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [h3, ↓reduceDIte]
        by_cases h4 : pcap_checked_get_u32_typed buf (cur + 4) be ≥
            (if _h : fmt = 1 then 1000000 else 1000000000)
        · simp only [h4, ↓reduceDIte]; exact meta_fail_len _ _
        · simp only [h4, ↓reduceDIte]
          by_cases h5 :
              (((pcap_checked_flag_set_p_typed flags 4) &&
                (decide (pcap_checked_get_i64_typed mt 5 > 0))) &&
               ((decide (pcap_checked_get_u32_typed buf cur be < prev_sec)) ||
                ((decide (pcap_checked_get_u32_typed buf cur be = prev_sec)) &&
                 (decide (pcap_checked_get_u32_typed buf (cur + 4) be < prev_sub))))) = true
          · simp only [h5, Bool.false_eq_true, ↓reduceDIte]; exact meta_fail_len _ _
          · simp only [h5, Bool.false_eq_true, ↓reduceDIte]; repeat rw [put_i64_len]

/-- 10. `scan-classic-loop` preserves `len mt`, writes `end_v` to `meta[0]` when
    `cur >= end_v` (preserving slots `1..9`), and `pcap-valid?` holds iff
    `pcap-validate > 0`. -/
theorem pcap_scan_classic_loop_and_valid_iff_universal
    (buf mt : List Int) (cur end_v : Int) (be : Bool)
    (fmt flags max_pkts snaplen prev_sec prev_sub rem : Int) (hrem : rem ≥ 0)
    (off slen : Int) :
    (aI64VecLenTyped (pcap_checked_scan_classic_loop_typed buf cur end_v be fmt flags
        max_pkts snaplen prev_sec prev_sub mt rem hrem) = aI64VecLenTyped mt) ∧
    (cur ≥ end_v → 10 ≤ aI64VecLenTyped mt →
      let res := pcap_checked_scan_classic_loop_typed buf cur end_v be fmt flags
                   max_pkts snaplen prev_sec prev_sub mt rem hrem
      aI64VecRefTyped res 0 = end_v ∧
      ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = aI64VecRefTyped mt j) ∧
    (pcap_checked_pcap_valid_p_typed buf off slen flags max_pkts snaplen = true ↔
      pcap_checked_pcap_validate_typed buf off slen flags max_pkts snaplen > 0) := by
  refine ⟨?_, ?_, ?_⟩
  · fun_induction pcap_checked_scan_classic_loop_typed buf cur end_v be fmt flags
      max_pkts snaplen prev_sec prev_sub mt rem hrem
    · exact put_i64_len _ _ _
    · exact meta_fail_len _ _
    · exact step_classic_pkt_len _ _ _ _ _ _ _ _ _ _ _
    · rename_i ih; rw [ih]; exact step_classic_pkt_len _ _ _ _ _ _ _ _ _ _ _
  · intro hge hm
    dsimp only
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [hge, ↓reduceDIte]
    exact ⟨put_i64_ref_same mt 0 end_v (by omega) (by omega),
           fun j hj1 _ => put_i64_ref_ne mt 0 j end_v (by omega) (by omega)⟩
  · unfold pcap_checked_pcap_valid_p_typed
    simp only [decide_eq_true_eq]

/-- 11. PCAPNG Options TLV validator (`step-option` / `check-options` / `check-options-loop`):
    `p > opt_end` returns `-10`; `p = opt_end` returns `0`; `< 4` remaining bytes
    returns `-10`; terminator `(code = 0)` succeeds iff `olen = 0 ∧ p + 4 = opt_end`
    (otherwise `-10`); non-zero `code` rejects `4 + pad4(olen) > opt_end - p` or
    nonzero 4-byte alignment padding (`zero-pad4-ok? = false`) with `-10`. -/
theorem pcapng_check_options_tlv_universal
    (buf : List Int) (p opt_end : Int) (be : Bool) :
    (p > opt_end → pcap_checked_check_options_typed buf p opt_end be = -10) ∧
    (p = opt_end → pcap_checked_check_options_typed buf p opt_end be = 0) ∧
    (p < opt_end → opt_end - p < 4 → pcap_checked_check_options_typed buf p opt_end be = -10) ∧
    (0 ≤ p → p < opt_end → 4 ≤ opt_end - p → pcap_checked_get_u16_typed buf p be = 0 →
      pcap_checked_check_options_typed buf p opt_end be =
        if pcap_checked_get_u16_typed buf (p + 2) be = 0 ∧ p + 4 = opt_end then 0 else -10) ∧
    (p < opt_end → 4 ≤ opt_end - p → pcap_checked_get_u16_typed buf p be ≠ 0 →
      (4 + pcap_checked_pad4_typed (pcap_checked_get_u16_typed buf (p + 2) be) > opt_end - p ∨
       pcap_checked_zero_pad4_ok_p_typed buf (p + 4) (pcap_checked_get_u16_typed buf (p + 2) be) = false) →
      pcap_checked_check_options_typed buf p opt_end be = -10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hgt; unfold pcap_checked_check_options_typed; simp only [hgt, ↓reduceDIte]
  · intro heq; subst heq; unfold pcap_checked_check_options_typed
    simp only [show ¬ (p > p) by omega, ↓reduceDIte]
  · intro hlt h4
    unfold pcap_checked_check_options_typed
    simp only [show ¬ (p > opt_end) by omega, show ¬ (p = opt_end) by omega, ↓reduceDIte]
    rw [pcap_checked_check_options_loop_typed]
    have hst : pcap_checked_step_option_typed buf p opt_end be = -10 := by
      unfold pcap_checked_step_option_typed; simp only [h4, ↓reduceDIte]
    simp only [show ¬ (p ≥ opt_end) by omega, show ¬ (opt_end - p ≤ 0) by omega,
               hst, show ((-10 : Int) < 0) by omega, ↓reduceDIte]
  · intro hp0 hlt h4 hc0
    unfold pcap_checked_check_options_typed
    simp only [show ¬ (p > opt_end) by omega, show ¬ (p = opt_end) by omega, ↓reduceDIte]
    rw [pcap_checked_check_options_loop_typed]
    simp only [show ¬ (p ≥ opt_end) by omega, show ¬ (opt_end - p ≤ 0) by omega, ↓reduceDIte]
    by_cases hok : pcap_checked_get_u16_typed buf (p + 2) be = 0 ∧ p + 4 = opt_end
    · have hst : pcap_checked_step_option_typed buf p opt_end be = opt_end := by
        unfold pcap_checked_step_option_typed
        simp only [show ¬ (opt_end - p < 4) by omega, hc0, hok.1, hok.2,
                   decide_true, Bool.and_self, ↓reduceDIte]
      rw [hst]
      simp only [show ¬ (opt_end < 0) by omega, show opt_end ≥ opt_end by omega,
                 hok, and_self, ↓reduceDIte, ↓reduceIte]
    · have hf : ¬ (((decide (pcap_checked_get_u16_typed buf (p + 2) be = 0)) &&
                    (decide (p + 4 = opt_end))) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hok
      have hst : pcap_checked_step_option_typed buf p opt_end be = -10 := by
        unfold pcap_checked_step_option_typed
        simp only [show ¬ (opt_end - p < 4) by omega, hc0, hf, Bool.false_eq_true, ↓reduceDIte]
      simp only [hst, show ((-10 : Int) < 0) by omega, hok, ↓reduceDIte, ↓reduceIte]
  · intro hlt h4 hcn0 hbad
    unfold pcap_checked_check_options_typed
    simp only [show ¬ (p > opt_end) by omega, show ¬ (p = opt_end) by omega, ↓reduceDIte]
    rw [pcap_checked_check_options_loop_typed]
    have hst : pcap_checked_step_option_typed buf p opt_end be = -10 := by
      unfold pcap_checked_step_option_typed
      simp only [show ¬ (opt_end - p < 4) by omega, hcn0, ↓reduceDIte]
      rcases hbad with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · by_cases h1 : 4 + pcap_checked_pad4_typed (pcap_checked_get_u16_typed buf (p + 2) be) > opt_end - p
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, h2, Bool.not_false, ↓reduceDIte]
    simp only [show ¬ (p ≥ opt_end) by omega, show ¬ (opt_end - p ≤ 0) by omega,
               hst, show ((-10 : Int) < 0) by omega, ↓reduceDIte]

/-- 12. PCAPNG generic block framing (`check-block-framing`): returns `-5` whenever
    `limit - cur < 12`, `blen < 12`, `blen` is not 4-byte aligned (`fxand blen 3 != 0`),
    `blen > limit - cur`, or trailing `block_total_len` mismatches `blen`; otherwise
    returns exact `blen`. -/
theorem pcapng_check_block_framing_universal
    (buf : List Int) (cur limit : Int) (be : Bool) :
    let blen := pcap_checked_get_u32_typed buf (cur + 4) be
    let res := pcap_checked_check_block_framing_typed buf cur limit be
    (limit - cur < 12 → res = -5) ∧
    (12 ≤ limit - cur →
      (blen < 12 ∨ aFxAndInt blen 3 ≠ 0 ∨ blen > limit - cur ∨
       pcap_checked_get_u32_typed buf (cur + (blen - 4)) be ≠ blen) →
      res = -5) ∧
    (12 ≤ limit - cur → 12 ≤ blen → aFxAndInt blen 3 = 0 → blen ≤ limit - cur →
      pcap_checked_get_u32_typed buf (cur + (blen - 4)) be = blen →
      res = blen) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h12; unfold pcap_checked_check_block_framing_typed; simp only [h12, ↓reduceDIte]
  · intro h12 hbad
    unfold pcap_checked_check_block_framing_typed
    simp only [show ¬ (limit - cur < 12) by omega, ↓reduceDIte]
    have hc :
        (if _h : pcap_checked_get_u32_typed buf (cur + 4) be < 12 then true
         else if _h : (!(decide (aFxAndInt (pcap_checked_get_u32_typed buf (cur + 4) be) 3 = 0))) = true then true
         else if _h : pcap_checked_get_u32_typed buf (cur + 4) be > limit - cur then true
         else !(decide (pcap_checked_get_u32_typed buf (cur + (pcap_checked_get_u32_typed buf (cur + 4) be - 4)) be =
                        pcap_checked_get_u32_typed buf (cur + 4) be))) = true := by
      rcases hbad with h1 | h2 | h3 | h4
      · simp only [h1, ↓reduceDIte]
      · by_cases h1 : pcap_checked_get_u32_typed buf (cur + 4) be < 12
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, Bool.not_eq_true', decide_eq_false_iff_not, h2, not_false_eq_true, ↓reduceDIte]
      · by_cases h1 : pcap_checked_get_u32_typed buf (cur + 4) be < 12
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : (!(decide (aFxAndInt (pcap_checked_get_u32_typed buf (cur + 4) be) 3 = 0))) = true
          · simp only [h1, h2, ↓reduceDIte]
          · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceDIte]
      · by_cases h1 : pcap_checked_get_u32_typed buf (cur + 4) be < 12
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : (!(decide (aFxAndInt (pcap_checked_get_u32_typed buf (cur + 4) be) 3 = 0))) = true
          · simp only [h1, h2, ↓reduceDIte]
          · by_cases h3 : pcap_checked_get_u32_typed buf (cur + 4) be > limit - cur
            · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceDIte]
            · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceDIte,
                         Bool.not_eq_true', decide_eq_false_iff_not, h4, not_false_eq_true]
    simp only [hc, ↓reduceDIte]
  · intro h12 hbl ha hle htr
    unfold pcap_checked_check_block_framing_typed
    simp only [show ¬ (limit - cur < 12) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 4) be < 12) by omega,
               ha, decide_true, Bool.not_true, Bool.false_eq_true,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 4) be > limit - cur) by omega,
               htr, ↓reduceDIte]

/-- 13. PCAPNG SHB 64-bit `section_length` parser (`parse-shb-sec-len`, LE & BE):
    returns `-1` for unspecified `0xFFFFFFFF_FFFFFFFF`, `-7` for negative/overflow
    (`hi >= 2^31 ∨ hi > 268435455`), `-7` for unaligned (`seclen % 4 != 0`) or OOB
    (`seclen > avail_after`), and exact `seclen` otherwise. -/
theorem pcapng_parse_shb_sec_len_universal
    (buf : List Int) (off : Int) (be : Bool) (avail_after : Int) :
    let lo := pcap_checked_get_u32_typed buf (if be then off + 20 else off + 16) be
    let hi := pcap_checked_get_u32_typed buf (if be then off + 16 else off + 20) be
    let seclen := hi * 4294967296 + lo
    let res := pcap_checked_parse_shb_sec_len_typed buf off be avail_after
    (hi = 4294967295 ∧ lo = 4294967295 → res = -1) ∧
    (¬ (hi = 4294967295 ∧ lo = 4294967295) →
      (hi ≥ 2147483648 ∨ hi > 268435455 ∨ Int.fmod seclen 4 ≠ 0 ∨ seclen > avail_after) →
      res = -7) ∧
    (¬ (hi = 4294967295 ∧ lo = 4294967295) →
      hi ≤ 268435455 → Int.fmod seclen 4 = 0 → seclen ≤ avail_after →
      res = seclen) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hff
    unfold pcap_checked_parse_shb_sec_len_typed
    have heq : ((decide (pcap_checked_get_u32_typed buf (if _h : be = true then off + 16 else off + 20) be = 4294967295)) &&
                (decide (pcap_checked_get_u32_typed buf (if _h : be = true then off + 20 else off + 16) be = 4294967295))) = true := by
      cases be
      · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] at hff ⊢
        simp only [hff.1, hff.2, decide_true, Bool.and_self]
      · simp only [↓reduceDIte, ↓reduceIte] at hff ⊢
        simp only [hff.1, hff.2, decide_true, Bool.and_self]
    simp only [heq, ↓reduceDIte]
  · intro hne hbad
    unfold pcap_checked_parse_shb_sec_len_typed
    cases be
    · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] at hne hbad ⊢
      have h1 : ¬ (((decide (pcap_checked_get_u32_typed buf (off + 20) false = 4294967295)) &&
                    (decide (pcap_checked_get_u32_typed buf (off + 16) false = 4294967295))) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hne
      simp only [h1, Bool.false_eq_true, ↓reduceDIte]
      rcases hbad with hhi1 | hhi2 | hmod | hoob
      · simp only [show ((decide (pcap_checked_get_u32_typed buf (off + 20) false ≥ 2147483648)) ||
                         (decide (pcap_checked_get_u32_typed buf (off + 20) false > 268435455))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; left; exact hhi1, ↓reduceDIte]
      · simp only [show ((decide (pcap_checked_get_u32_typed buf (off + 20) false ≥ 2147483648)) ||
                         (decide (pcap_checked_get_u32_typed buf (off + 20) false > 268435455))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact hhi2, ↓reduceDIte]
      · split
        · rfl
        · simp only [show ((!(decide (Int.fmod (pcap_checked_get_u32_typed buf (off + 20) false * 4294967296 +
                                                pcap_checked_get_u32_typed buf (off + 16) false) 4 = 0))) ||
                           (decide (pcap_checked_get_u32_typed buf (off + 20) false * 4294967296 +
                                    pcap_checked_get_u32_typed buf (off + 16) false > avail_after))) = true by
                       simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; left; exact hmod,
                     ↓reduceDIte]
      · split
        · rfl
        · simp only [show ((!(decide (Int.fmod (pcap_checked_get_u32_typed buf (off + 20) false * 4294967296 +
                                                pcap_checked_get_u32_typed buf (off + 16) false) 4 = 0))) ||
                           (decide (pcap_checked_get_u32_typed buf (off + 20) false * 4294967296 +
                                    pcap_checked_get_u32_typed buf (off + 16) false > avail_after))) = true by
                       simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact hoob,
                     ↓reduceDIte]
    · simp only [↓reduceDIte, ↓reduceIte] at hne hbad ⊢
      have h1 : ¬ (((decide (pcap_checked_get_u32_typed buf (off + 16) true = 4294967295)) &&
                    (decide (pcap_checked_get_u32_typed buf (off + 20) true = 4294967295))) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hne
      simp only [h1, Bool.false_eq_true, ↓reduceDIte]
      rcases hbad with hhi1 | hhi2 | hmod | hoob
      · simp only [show ((decide (pcap_checked_get_u32_typed buf (off + 16) true ≥ 2147483648)) ||
                         (decide (pcap_checked_get_u32_typed buf (off + 16) true > 268435455))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; left; exact hhi1, ↓reduceDIte]
      · simp only [show ((decide (pcap_checked_get_u32_typed buf (off + 16) true ≥ 2147483648)) ||
                         (decide (pcap_checked_get_u32_typed buf (off + 16) true > 268435455))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact hhi2, ↓reduceDIte]
      · split
        · rfl
        · simp only [show ((!(decide (Int.fmod (pcap_checked_get_u32_typed buf (off + 16) true * 4294967296 +
                                                pcap_checked_get_u32_typed buf (off + 20) true) 4 = 0))) ||
                           (decide (pcap_checked_get_u32_typed buf (off + 16) true * 4294967296 +
                                    pcap_checked_get_u32_typed buf (off + 20) true > avail_after))) = true by
                       simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; left; exact hmod,
                     ↓reduceDIte]
      · split
        · rfl
        · simp only [show ((!(decide (Int.fmod (pcap_checked_get_u32_typed buf (off + 16) true * 4294967296 +
                                                pcap_checked_get_u32_typed buf (off + 20) true) 4 = 0))) ||
                           (decide (pcap_checked_get_u32_typed buf (off + 16) true * 4294967296 +
                                    pcap_checked_get_u32_typed buf (off + 20) true > avail_after))) = true by
                       simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact hoob,
                     ↓reduceDIte]
  · intro hne hhi hmod hle
    unfold pcap_checked_parse_shb_sec_len_typed
    cases be
    · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] at hne hhi hmod hle ⊢
      have h1 : ¬ (((decide (pcap_checked_get_u32_typed buf (off + 20) false = 4294967295)) &&
                    (decide (pcap_checked_get_u32_typed buf (off + 16) false = 4294967295))) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hne
      have h2 : ¬ (((decide (pcap_checked_get_u32_typed buf (off + 20) false ≥ 2147483648)) ||
                    (decide (pcap_checked_get_u32_typed buf (off + 20) false > 268435455))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have h3 : ¬ (((!(decide (Int.fmod (pcap_checked_get_u32_typed buf (off + 20) false * 4294967296 +
                                         pcap_checked_get_u32_typed buf (off + 16) false) 4 = 0))) ||
                    (decide (pcap_checked_get_u32_typed buf (off + 20) false * 4294967296 +
                             pcap_checked_get_u32_typed buf (off + 16) false > avail_after))) = true) := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        omega
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceDIte]
    · simp only [↓reduceDIte, ↓reduceIte] at hne hhi hmod hle ⊢
      have h1 : ¬ (((decide (pcap_checked_get_u32_typed buf (off + 16) true = 4294967295)) &&
                    (decide (pcap_checked_get_u32_typed buf (off + 20) true = 4294967295))) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hne
      have h2 : ¬ (((decide (pcap_checked_get_u32_typed buf (off + 16) true ≥ 2147483648)) ||
                    (decide (pcap_checked_get_u32_typed buf (off + 16) true > 268435455))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have h3 : ¬ (((!(decide (Int.fmod (pcap_checked_get_u32_typed buf (off + 16) true * 4294967296 +
                                         pcap_checked_get_u32_typed buf (off + 20) true) 4 = 0))) ||
                    (decide (pcap_checked_get_u32_typed buf (off + 16) true * 4294967296 +
                             pcap_checked_get_u32_typed buf (off + 20) true > avail_after))) = true) := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        omega
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceDIte]

/-- 14. PCAPNG SHB entry guards (`validate-pcapng`): rejects missing `ALLOW-PCAPNG`
    (bit 1), `slen < 28`, or invalid BOM (`!= 0x1A2B3C4D` LE/BE) with `-2`; rejects
    bad SHB framing or `shb_len < 28` with `-5`; rejects `version != (1, 0)` with `-3`;
    rejects invalid `section_length` with `-7`; rejects bad SHB options with `-10`. -/
theorem pcapng_shb_entry_guards_universal
    (buf mt : List Int) (off slen flags max_pkts max_snap : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    let bom := pcap_checked_get_be32_typed buf (off + 8)
    let be := decide (bom = 439041101)
    let shb_len := pcap_checked_check_block_framing_typed buf off (off + slen) be
    let res := pcap_checked_validate_pcapng_typed buf off slen flags max_pkts max_snap mt
    ((pcap_checked_flag_set_p_typed flags 1 = false ∨ slen < 28 ∨
      (bom ≠ 1295788826 ∧ bom ≠ 439041101)) →
      pcap_checked_pcap_meta_rc_typed res = -2) ∧
    (pcap_checked_flag_set_p_typed flags 1 = true → 28 ≤ slen →
      (bom = 1295788826 ∨ bom = 439041101) →
      (shb_len < 0 ∨ shb_len < 28) →
      pcap_checked_pcap_meta_rc_typed res = -5) ∧
    (pcap_checked_flag_set_p_typed flags 1 = true → 28 ≤ slen →
      (bom = 1295788826 ∨ bom = 439041101) → 28 ≤ shb_len →
      (pcap_checked_get_u16_typed buf (off + 12) be ≠ 1 ∨
       pcap_checked_get_u16_typed buf (off + 14) be ≠ 0) →
      pcap_checked_pcap_meta_rc_typed res = -3) ∧
    (pcap_checked_flag_set_p_typed flags 1 = true → 28 ≤ slen →
      (bom = 1295788826 ∨ bom = 439041101) → 28 ≤ shb_len →
      pcap_checked_get_u16_typed buf (off + 12) be = 1 →
      pcap_checked_get_u16_typed buf (off + 14) be = 0 →
      pcap_checked_parse_shb_sec_len_typed buf off be (slen - shb_len) = -7 →
      pcap_checked_pcap_meta_rc_typed res = -7) ∧
    (pcap_checked_flag_set_p_typed flags 1 = true → 28 ≤ slen →
      (bom = 1295788826 ∨ bom = 439041101) → 28 ≤ shb_len →
      pcap_checked_get_u16_typed buf (off + 12) be = 1 →
      pcap_checked_get_u16_typed buf (off + 14) be = 0 →
      pcap_checked_parse_shb_sec_len_typed buf off be (slen - shb_len) ≠ -7 →
      pcap_checked_check_options_typed buf (off + 24) (off + (shb_len - 4)) be = -10 →
      pcap_checked_pcap_meta_rc_typed res = -10) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h2
    have hres : pcap_checked_validate_pcapng_typed buf off slen flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-2) := by
      unfold pcap_checked_validate_pcapng_typed
      rcases h2 with hf1 | hlt | ⟨hb1, hb2⟩
      · simp only [hf1, Bool.not_false, ↓reduceDIte]
      · by_cases hf1 : (!pcap_checked_flag_set_p_typed flags 1) = true <;>
          simp only [hf1, hlt, Bool.false_eq_true, ↓reduceDIte]
      · by_cases hf1 : (!pcap_checked_flag_set_p_typed flags 1) = true
        · simp only [hf1, ↓reduceDIte]
        · by_cases hlt : slen < 28
          · simp only [hf1, hlt, Bool.false_eq_true, ↓reduceDIte]
          · have hbom : (!((decide (pcap_checked_get_be32_typed buf (off + 8) = 1295788826)) ||
                           (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)))) = true := by
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
              exact ⟨hb1, hb2⟩
            simp only [hf1, hlt, hbom, Bool.false_eq_true, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-2) hm
  · intro hf1 h28 hbom hshb
    have hbom' : ¬ ((!((decide (pcap_checked_get_be32_typed buf (off + 8) = 1295788826)) ||
                       (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)))) = true) := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hshb' : ((decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                             (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 0)) ||
                  (decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                             (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 28))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hshb
    have hres : pcap_checked_validate_pcapng_typed buf off slen flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-5) := by
      unfold pcap_checked_validate_pcapng_typed
      simp only [hf1, Bool.not_true, Bool.false_eq_true, show ¬ (slen < 28) by omega,
                 hbom', hshb', ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-5) hm
  · intro hf1 h28 hbom hshb hver
    have hbom' : ¬ ((!((decide (pcap_checked_get_be32_typed buf (off + 8) = 1295788826)) ||
                       (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)))) = true) := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hshb' : ¬ (((decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 0)) ||
                     (decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 28))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hver' :
        (if _h : (!(decide (pcap_checked_get_u16_typed buf (off + 12)
                             (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) = 1))) = true
         then true
         else !(decide (pcap_checked_get_u16_typed buf (off + 14)
                         (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) = 0))) = true := by
      rcases hver with h1 | h0
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not, h1, not_false_eq_true, ↓reduceDIte]
      · split
        · rfl
        · simp only [Bool.not_eq_true', decide_eq_false_iff_not, h0, not_false_eq_true]
    have hres : pcap_checked_validate_pcapng_typed buf off slen flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-3) := by
      unfold pcap_checked_validate_pcapng_typed
      simp only [hf1, Bool.not_true, Bool.false_eq_true, show ¬ (slen < 28) by omega,
                 hbom', hshb', hver', ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-3) hm
  · intro hf1 h28 hbom hshb hv1 hv0 hsec
    have hbom' : ¬ ((!((decide (pcap_checked_get_be32_typed buf (off + 8) = 1295788826)) ||
                       (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)))) = true) := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hshb' : ¬ (((decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 0)) ||
                     (decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 28))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hres : pcap_checked_validate_pcapng_typed buf off slen flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-7) := by
      unfold pcap_checked_validate_pcapng_typed
      simp only [hf1, Bool.not_true, Bool.false_eq_true, show ¬ (slen < 28) by omega,
                 hbom', hshb', hv1, hv0, decide_true, hsec, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-7) hm
  · intro hf1 h28 hbom hshb hv1 hv0 hsec horc
    have hbom' : ¬ ((!((decide (pcap_checked_get_be32_typed buf (off + 8) = 1295788826)) ||
                       (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)))) = true) := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hshb' : ¬ (((decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 0)) ||
                     (decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 28))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hres : pcap_checked_validate_pcapng_typed buf off slen flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-10) := by
      unfold pcap_checked_validate_pcapng_typed
      simp only [hf1, Bool.not_true, Bool.false_eq_true, show ¬ (slen < 28) by omega,
                 hbom', hshb', hv1, hv0, decide_true, hsec, horc,
                 show ((-10 : Int) < 0) by omega, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-10) hm

/-- 15. PCAPNG trailing bytes past bounded `section_length` (`scan-pcapng-loop`) return
    `-11`, and nested SHB (`bt = 0x0A0D0D0A`) inside a section (`step-pcapng-block`)
    returns `-10`, and obsolete PCAPNG Packet Block (`bt = 0x00000002`) returns `-10`. -/
theorem pcapng_trailing_bytes_and_nested_shb_universal
    (buf mt : List Int) (cur sec_end end_v : Int) (be : Bool)
    (flags max_pkts max_snap rem : Int) (hrem : rem ≥ 0)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    (cur ≥ sec_end → sec_end < end_v →
      let res := pcap_checked_scan_pcapng_loop_typed buf cur sec_end end_v be true flags
                   max_pkts max_snap mt rem hrem
      pcap_checked_pcap_meta_rc_typed res = -11 ∧
      ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) ∧
    (pcap_checked_check_block_framing_typed buf cur sec_end be ≥ 0 →
      pcap_checked_get_u32_typed buf cur be = 168627466 →
      let res := pcap_checked_step_pcapng_block_typed buf cur sec_end be flags
                   max_pkts max_snap mt
      pcap_checked_pcap_meta_rc_typed res = -10 ∧
      ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) ∧
    (pcap_checked_check_block_framing_typed buf cur sec_end be ≥ 0 →
      pcap_checked_get_u32_typed buf cur be = 2 →
      let res := pcap_checked_step_pcapng_block_typed buf cur sec_end be flags
                   max_pkts max_snap mt
      pcap_checked_pcap_meta_rc_typed res = -10 ∧
      ∀ j : Int, 1 ≤ j → j < 10 → aI64VecRefTyped res j = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hge hlt
    dsimp only
    have hres : pcap_checked_scan_pcapng_loop_typed buf cur sec_end end_v be true flags
                  max_pkts max_snap mt rem hrem = pcap_checked_meta_fail_typed mt (-11) := by
      rw [pcap_checked_scan_pcapng_loop_typed]
      simp only [hge, Bool.true_and, decide_eq_true_eq, hlt, ↓reduceDIte]
    rw [hres]
    exact ⟨meta_fail_rc mt (-11) hm, fun j hj1 hj10 => meta_fail_ref_hi mt (-11) j hm hj1 hj10⟩
  · intro hfr hbt
    dsimp only
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags
                  max_pkts max_snap mt = pcap_checked_meta_fail_typed mt (-10) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hbt, ↓reduceDIte]
    rw [hres]
    exact ⟨meta_fail_rc mt (-10) hm, fun j hj1 hj10 => meta_fail_ref_hi mt (-10) j hm hj1 hj10⟩
  · intro hfr hbt
    dsimp only
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags
                  max_pkts max_snap mt = pcap_checked_meta_fail_typed mt (-10) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hbt, show ¬ ((2 : Int) = 168627466) by omega, ↓reduceDIte]
    rw [hres]
    exact ⟨meta_fail_rc mt (-10) hm, fun j hj1 hj10 => meta_fail_ref_hi mt (-10) j hm hj1 hj10⟩

/-- 16. PCAPNG Interface Description Block (`check-idb`) guards: rejects `blen < 20`,
    `reserved != 0`, or `snap > max_snap` with `-9` (accepting `snap = 0` as
    spec-unlimited per PCAPNG 1.0 s4.2); rejects non-Ethernet `linktype != 1` under
    `REQUIRE-ETHERNET` (bit 2) with `-4`; otherwise delegates options
    `[cur + 16 .. cur + blen - 4)` to `check-options`. -/
theorem pcapng_check_idb_guards_universal
    (buf : List Int) (cur blen : Int) (be : Bool) (flags max_snap : Int) :
    let ltype := pcap_checked_get_u16_typed buf (cur + 8) be
    let resv := pcap_checked_get_u16_typed buf (cur + 10) be
    let snap := pcap_checked_get_u32_typed buf (cur + 12) be
    let res := pcap_checked_check_idb_typed buf cur blen be flags max_snap
    ((blen < 20 ∨ resv ≠ 0 ∨ snap > max_snap) → res = -9) ∧
    (20 ≤ blen → resv = 0 → snap ≤ max_snap →
      pcap_checked_flag_set_p_typed flags 2 = true → ltype ≠ 1 → res = -4) ∧
    (20 ≤ blen → resv = 0 → snap ≤ max_snap →
      (pcap_checked_flag_set_p_typed flags 2 = false ∨ ltype = 1) →
      res = pcap_checked_check_options_typed buf (cur + 16) (cur + (blen - 4)) be) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h9
    unfold pcap_checked_check_idb_typed
    by_cases h20 : blen < 20
    · simp only [h20, ↓reduceDIte]
    · simp only [h20, ↓reduceDIte]
      by_cases hrv : (!(decide (pcap_checked_get_u16_typed buf (cur + 10) be = 0))) = true
      · simp only [hrv, ↓reduceDIte]
      · simp only [hrv, Bool.false_eq_true, ↓reduceDIte]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hrv
        have hgt : pcap_checked_get_u32_typed buf (cur + 12) be > max_snap := by omega
        simp only [hgt, ↓reduceDIte]
  · intro h20 hrv hs2 hf2 hlt
    unfold pcap_checked_check_idb_typed
    have heth : ((pcap_checked_flag_set_p_typed flags 2) &&
                 (!(decide (pcap_checked_get_u16_typed buf (cur + 8) be = 1)))) = true := by
      simp only [hf2, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]; exact hlt
    simp only [show ¬ (blen < 20) by omega, hrv, decide_true, Bool.not_true,
               Bool.false_eq_true, show ¬ (pcap_checked_get_u32_typed buf (cur + 12) be > max_snap) by omega,
               heth, ↓reduceDIte]
  · intro h20 hrv hs2 hok
    unfold pcap_checked_check_idb_typed
    have heth : ¬ (((pcap_checked_flag_set_p_typed flags 2) &&
                    (!(decide (pcap_checked_get_u16_typed buf (cur + 8) be = 1)))) = true) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      rcases hok with hf | hl
      · rw [hf]; intro h; cases h.1
      · intro h; exact h.2 hl
    simp only [show ¬ (blen < 20) by omega, hrv, decide_true, Bool.not_true,
               Bool.false_eq_true, show ¬ (pcap_checked_get_u32_typed buf (cur + 12) be > max_snap) by omega,
               heth, ↓reduceDIte]

/-- 17. PCAPNG Enhanced Packet Block (`check-epb`) guards: rejects `blen < 32`,
    `iid >= idb_cnt`, `idb_snap < 0`, `cap > orig`, (`idb_snap > 0 ∧ cap > idb_snap`),
    `cap > max_snap`, or `32 + pad4(cap) > blen` with `-9`; rejects `pkts >= max_pkts`
    or (`cap < orig` under `FORBID-TRUNCATED`) with `-6`; rejects nonzero 4-byte packet
    alignment padding (`zero-pad4-ok? = false`) with `-5`; returns `cap` on valid options. -/
theorem pcapng_check_epb_guards_universal
    (buf : List Int) (cur blen : Int) (be : Bool)
    (flags max_pkts max_snap idb_cnt idb_snap pkts : Int) :
    let iid := pcap_checked_get_u32_typed buf (cur + 8) be
    let cap := pcap_checked_get_u32_typed buf (cur + 20) be
    let orig := pcap_checked_get_u32_typed buf (cur + 24) be
    let pcap := pcap_checked_pad4_typed cap
    let res := pcap_checked_check_epb_typed buf cur blen be flags max_pkts max_snap
                 idb_cnt idb_snap pkts
    ((blen < 32 ∨ iid ≥ idb_cnt) → res = -9) ∧
    (32 ≤ blen → iid < idb_cnt → pkts ≥ max_pkts → res = -6) ∧
    (32 ≤ blen → iid < idb_cnt → pkts < max_pkts →
      (idb_snap < 0 ∨ cap > orig ∨ (idb_snap > 0 ∧ cap > idb_snap) ∨
       cap > max_snap ∨ 32 + pcap > blen) → res = -9) ∧
    (32 ≤ blen → iid < idb_cnt → pkts < max_pkts →
      0 ≤ idb_snap → cap ≤ orig → (idb_snap > 0 → cap ≤ idb_snap) →
      cap ≤ max_snap → 32 + pcap ≤ blen →
      cap < orig → pcap_checked_flag_set_p_typed flags 8 = true → res = -6) ∧
    (32 ≤ blen → iid < idb_cnt → pkts < max_pkts →
      0 ≤ idb_snap → cap ≤ orig → (idb_snap > 0 → cap ≤ idb_snap) →
      cap ≤ max_snap → 32 + pcap ≤ blen →
      (cap < orig → pcap_checked_flag_set_p_typed flags 8 = false) →
      pcap_checked_zero_pad4_ok_p_typed buf (cur + 28) cap = false → res = -5) ∧
    (32 ≤ blen → iid < idb_cnt → pkts < max_pkts →
      0 ≤ idb_snap → cap ≤ orig → (idb_snap > 0 → cap ≤ idb_snap) →
      cap ≤ max_snap → 32 + pcap ≤ blen →
      (cap < orig → pcap_checked_flag_set_p_typed flags 8 = false) →
      pcap_checked_zero_pad4_ok_p_typed buf (cur + 28) cap = true →
      pcap_checked_check_options_typed buf ((cur + 28) + pcap) (cur + (blen - 4)) be = 0 →
      res = cap) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h9
    unfold pcap_checked_check_epb_typed
    by_cases h32 : blen < 32
    · simp only [h32, ↓reduceDIte]
    · simp only [h32, ↓reduceDIte]
      have hiid : pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt := by omega
      simp only [hiid, ↓reduceDIte]
  · intro h32 hiid hpkts
    unfold pcap_checked_check_epb_typed
    simp only [show ¬ (blen < 32) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt) by omega,
               hpkts, ↓reduceDIte]
  · intro h32 hiid hpkts hbad
    unfold pcap_checked_check_epb_typed
    have hc :
        (((((decide (idb_snap < 0)) ||
            (decide (pcap_checked_get_u32_typed buf (cur + 20) be > pcap_checked_get_u32_typed buf (cur + 24) be))) ||
           ((decide (idb_snap > 0)) && (decide (pcap_checked_get_u32_typed buf (cur + 20) be > idb_snap)))) ||
          (decide (pcap_checked_get_u32_typed buf (cur + 20) be > max_snap))) ||
         (decide (32 + pcap_checked_pad4_typed (pcap_checked_get_u32_typed buf (cur + 20) be) > blen))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [show ¬ (blen < 32) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt) by omega,
               show ¬ (pkts ≥ max_pkts) by omega, hc, ↓reduceDIte]
  · intro h32 hiid hpkts hs0 h1 h2 h3 h4 htr hf8
    unfold pcap_checked_check_epb_typed
    have hc :
        ¬ ((((((decide (idb_snap < 0)) ||
               (decide (pcap_checked_get_u32_typed buf (cur + 20) be > pcap_checked_get_u32_typed buf (cur + 24) be))) ||
              ((decide (idb_snap > 0)) && (decide (pcap_checked_get_u32_typed buf (cur + 20) be > idb_snap)))) ||
             (decide (pcap_checked_get_u32_typed buf (cur + 20) be > max_snap))) ||
            (decide (32 + pcap_checked_pad4_typed (pcap_checked_get_u32_typed buf (cur + 20) be) > blen))) = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [show ¬ (blen < 32) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt) by omega,
               show ¬ (pkts ≥ max_pkts) by omega, hc, Bool.false_eq_true, htr, hf8, ↓reduceDIte]
  · intro h32 hiid hpkts hs0 h1 h2 h3 h4 htr hpad
    unfold pcap_checked_check_epb_typed
    have hc :
        ¬ ((((((decide (idb_snap < 0)) ||
               (decide (pcap_checked_get_u32_typed buf (cur + 20) be > pcap_checked_get_u32_typed buf (cur + 24) be))) ||
              ((decide (idb_snap > 0)) && (decide (pcap_checked_get_u32_typed buf (cur + 20) be > idb_snap)))) ||
             (decide (pcap_checked_get_u32_typed buf (cur + 20) be > max_snap))) ||
            (decide (32 + pcap_checked_pad4_typed (pcap_checked_get_u32_typed buf (cur + 20) be) > blen))) = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    have hnotr :
        ¬ ((if _h : pcap_checked_get_u32_typed buf (cur + 20) be < pcap_checked_get_u32_typed buf (cur + 24) be
            then pcap_checked_flag_set_p_typed flags 8 else false) = true) := by
      split
      · rename_i hlt; rw [htr hlt]; exact Bool.false_ne_true
      · exact Bool.false_ne_true
    simp only [show ¬ (blen < 32) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt) by omega,
               show ¬ (pkts ≥ max_pkts) by omega, hc, hnotr, Bool.false_eq_true, hpad,
               Bool.not_false, ↓reduceDIte]
  · intro h32 hiid hpkts hs0 h1 h2 h3 h4 htr hpad horc
    unfold pcap_checked_check_epb_typed
    have hc :
        ¬ ((((((decide (idb_snap < 0)) ||
               (decide (pcap_checked_get_u32_typed buf (cur + 20) be > pcap_checked_get_u32_typed buf (cur + 24) be))) ||
              ((decide (idb_snap > 0)) && (decide (pcap_checked_get_u32_typed buf (cur + 20) be > idb_snap)))) ||
             (decide (pcap_checked_get_u32_typed buf (cur + 20) be > max_snap))) ||
            (decide (32 + pcap_checked_pad4_typed (pcap_checked_get_u32_typed buf (cur + 20) be) > blen))) = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    have hnotr :
        ¬ ((if _h : pcap_checked_get_u32_typed buf (cur + 20) be < pcap_checked_get_u32_typed buf (cur + 24) be
            then pcap_checked_flag_set_p_typed flags 8 else false) = true) := by
      split
      · rename_i hlt; rw [htr hlt]; exact Bool.false_ne_true
      · exact Bool.false_ne_true
    simp only [show ¬ (blen < 32) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt) by omega,
               show ¬ (pkts ≥ max_pkts) by omega, hc, hnotr, Bool.false_eq_true, hpad,
               Bool.not_true, horc, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]

/-- 18. PCAPNG Simple Packet Block (`check-spb`) guards against IDB 0's snaplen:
    rejects `blen < 16`, `idb_cnt < 1`, `idb0_snap < 0`, `cap > max_snap`, or
    `16 + pad4(cap) != blen` with `-9` (where `cap = orig` if `idb0_snap = 0` else
    `min(orig, idb0_snap)`); rejects `pkts >= max_pkts` or (`cap < orig` under
    `FORBID-TRUNCATED`) with `-6`; rejects nonzero 4-byte packet padding with `-5`;
    returns `cap` otherwise. -/
theorem pcapng_check_spb_guards_universal
    (buf : List Int) (cur blen : Int) (be : Bool)
    (flags max_pkts max_snap idb_cnt idb0_snap pkts : Int) :
    let orig := pcap_checked_get_u32_typed buf (cur + 8) be
    let cap := if idb0_snap = 0 then orig else if orig < idb0_snap then orig else idb0_snap
    let res := pcap_checked_check_spb_typed buf cur blen be flags max_pkts max_snap idb_cnt idb0_snap pkts
    ((blen < 16 ∨ idb_cnt < 1 ∨ idb0_snap < 0) → res = -9) ∧
    (16 ≤ blen → 1 ≤ idb_cnt → 0 ≤ idb0_snap →
      (cap > max_snap ∨ 16 + pcap_checked_pad4_typed cap ≠ blen) → res = -9) ∧
    (16 ≤ blen → 1 ≤ idb_cnt → 0 ≤ idb0_snap → cap ≤ max_snap →
      16 + pcap_checked_pad4_typed cap = blen →
      (pkts ≥ max_pkts ∨ (cap < orig ∧ pcap_checked_flag_set_p_typed flags 8 = true)) → res = -6) ∧
    (16 ≤ blen → 1 ≤ idb_cnt → 0 ≤ idb0_snap → cap ≤ max_snap →
      16 + pcap_checked_pad4_typed cap = blen →
      pkts < max_pkts → (cap < orig → pcap_checked_flag_set_p_typed flags 8 = false) →
      pcap_checked_zero_pad4_ok_p_typed buf (cur + 12) cap = false → res = -5) ∧
    (16 ≤ blen → 1 ≤ idb_cnt → 0 ≤ idb0_snap → cap ≤ max_snap →
      16 + pcap_checked_pad4_typed cap = blen →
      pkts < max_pkts → (cap < orig → pcap_checked_flag_set_p_typed flags 8 = false) →
      pcap_checked_zero_pad4_ok_p_typed buf (cur + 12) cap = true → res = cap) := by
  dsimp only
  have hcap_eq :
      (if _h : idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
       else if _h : pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
            then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) =
      (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
       else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
            then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) := by
    by_cases h0 : idb0_snap = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
    · by_cases hlt : pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap <;>
        simp only [h0, hlt, ↓reduceDIte, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h9
    unfold pcap_checked_check_spb_typed
    have hc : (((decide (blen < 16)) || (decide (idb_cnt < 1))) || (decide (idb0_snap < 0))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc, ↓reduceDIte]
  · intro h16 hidb hs0 hbad
    unfold pcap_checked_check_spb_typed
    have hc1 : ¬ ((((decide (blen < 16)) || (decide (idb_cnt < 1))) || (decide (idb0_snap < 0))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceDIte]
    rw [hcap_eq]
    have hc2 : ((decide ((if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                          else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                               then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) > max_snap)) ||
                (!(decide (16 + pcap_checked_pad4_typed
                  (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                   else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                        then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) = blen)))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; exact hbad
    simp only [hc2, ↓reduceDIte]
  · intro h16 hidb hs0 hcm hlen h6
    unfold pcap_checked_check_spb_typed
    have hc1 : ¬ ((((decide (blen < 16)) || (decide (idb_cnt < 1))) || (decide (idb0_snap < 0))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceDIte]
    rw [hcap_eq]
    have hc2 : ¬ (((decide ((if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                             else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                                  then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) > max_snap)) ||
                   (!(decide (16 + pcap_checked_pad4_typed
                     (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                      else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                           then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) = blen)))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    simp only [hc2, Bool.false_eq_true, ↓reduceDIte]
    rcases h6 with hp | ⟨htr, hf8⟩
    · simp only [hp, ↓reduceDIte]
    · by_cases hp : pkts ≥ max_pkts
      · simp only [hp, ↓reduceDIte]
      · simp only [hp, htr, hf8, ↓reduceDIte]
  · intro h16 hidb hs0 hcm hlen hpkts htr hpad
    unfold pcap_checked_check_spb_typed
    have hc1 : ¬ ((((decide (blen < 16)) || (decide (idb_cnt < 1))) || (decide (idb0_snap < 0))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceDIte]
    rw [hcap_eq]
    have hc2 : ¬ (((decide ((if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                             else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                                  then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) > max_snap)) ||
                   (!(decide (16 + pcap_checked_pad4_typed
                     (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                      else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                           then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) = blen)))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hnotr :
        ¬ ((if _h : (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                     else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                          then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) <
                    pcap_checked_get_u32_typed buf (cur + 8) be
            then pcap_checked_flag_set_p_typed flags 8 else false) = true) := by
      by_cases hlt :
          (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
           else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) <
          pcap_checked_get_u32_typed buf (cur + 8) be
      · simp only [hlt, ↓reduceDIte, htr hlt]; exact Bool.false_ne_true
      · simp only [hlt, ↓reduceDIte]; exact Bool.false_ne_true
    simp only [hc2, hnotr, Bool.false_eq_true, show ¬ (pkts ≥ max_pkts) by omega, hpad,
               Bool.not_false, ↓reduceDIte]
  · intro h16 hidb hs0 hcm hlen hpkts htr hpad
    unfold pcap_checked_check_spb_typed
    have hc1 : ¬ ((((decide (blen < 16)) || (decide (idb_cnt < 1))) || (decide (idb0_snap < 0))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceDIte]
    rw [hcap_eq]
    have hc2 : ¬ (((decide ((if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                             else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                                  then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) > max_snap)) ||
                   (!(decide (16 + pcap_checked_pad4_typed
                     (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                      else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                           then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) = blen)))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    have hnotr :
        ¬ ((if _h : (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
                     else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                          then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) <
                    pcap_checked_get_u32_typed buf (cur + 8) be
            then pcap_checked_flag_set_p_typed flags 8 else false) = true) := by
      by_cases hlt :
          (if idb0_snap = 0 then pcap_checked_get_u32_typed buf (cur + 8) be
           else if pcap_checked_get_u32_typed buf (cur + 8) be < idb0_snap
                then pcap_checked_get_u32_typed buf (cur + 8) be else idb0_snap) <
          pcap_checked_get_u32_typed buf (cur + 8) be
      · simp only [hlt, ↓reduceDIte, htr hlt]; exact Bool.false_ne_true
      · simp only [hlt, ↓reduceDIte]; exact Bool.false_ne_true
    simp only [hc2, hnotr, Bool.false_eq_true, show ¬ (pkts ≥ max_pkts) by omega, hpad,
               Bool.not_true, ↓reduceDIte]

/-- 18b. PCAPNG Interface Statistics Block (`check-isb`, `0x00000005`) and 4-byte
    zero-padding checker (`zero-pad4-ok?`) universal guards:
    `check-isb` rejects `blen < 24` with `-5`, rejects `idb_cnt < 1 ∨ iid >= idb_cnt`
    with `-10`, and otherwise delegates options `[cur + 20 .. cur + blen - 4)` to
    `check-options`; `zero-pad4-ok?` is exact for all `n % 4 ∈ {0, 1, 2, 3}`. -/
theorem pcapng_check_isb_and_zero_pad4_universal
    (buf : List Int) (cur blen : Int) (be : Bool) (idb_cnt start n : Int) :
    let iid := pcap_checked_get_u32_typed buf (cur + 8) be
    let res := pcap_checked_check_isb_typed buf cur blen be idb_cnt
    (blen < 24 → res = -5) ∧
    (24 ≤ blen → (idb_cnt < 1 ∨ iid ≥ idb_cnt) → res = -10) ∧
    (24 ≤ blen → 1 ≤ idb_cnt → iid < idb_cnt →
      res = pcap_checked_check_options_typed buf (cur + 20) (cur + (blen - 4)) be) ∧
    (Int.fmod n 4 = 0 → pcap_checked_zero_pad4_ok_p_typed buf start n = true) ∧
    (Int.fmod n 4 = 1 →
      pcap_checked_zero_pad4_ok_p_typed buf start n =
        (decide (pcap_checked_get_u8_typed buf (start + n) = 0) &&
         decide (pcap_checked_get_u8_typed buf (start + n + 1) = 0) &&
         decide (pcap_checked_get_u8_typed buf (start + n + 2) = 0))) ∧
    (Int.fmod n 4 = 2 →
      pcap_checked_zero_pad4_ok_p_typed buf start n =
        (decide (pcap_checked_get_u8_typed buf (start + n) = 0) &&
         decide (pcap_checked_get_u8_typed buf (start + n + 1) = 0))) ∧
    (Int.fmod n 4 = 3 →
      pcap_checked_zero_pad4_ok_p_typed buf start n =
        decide (pcap_checked_get_u8_typed buf (start + n) = 0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h24; unfold pcap_checked_check_isb_typed; simp only [h24, ↓reduceDIte]
  · intro h24 hbad
    unfold pcap_checked_check_isb_typed
    simp only [show ¬ (blen < 24) by omega, ↓reduceDIte]
    by_cases hid : idb_cnt < 1
    · simp only [hid, ↓reduceDIte]
    · simp only [hid, ↓reduceDIte]
      have hiid : pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt := by omega
      simp only [hiid, decide_true, ↓reduceDIte]
  · intro h24 hid hiid
    unfold pcap_checked_check_isb_typed
    simp only [show ¬ (blen < 24) by omega, show ¬ (idb_cnt < 1) by omega,
               show ¬ (pcap_checked_get_u32_typed buf (cur + 8) be ≥ idb_cnt) by omega,
               decide_false, Bool.false_eq_true, ↓reduceDIte]
  · intro hm0; unfold pcap_checked_zero_pad4_ok_p_typed; simp only [hm0, ↓reduceDIte]
  · intro hm1
    unfold pcap_checked_zero_pad4_ok_p_typed
    simp only [hm1, show ¬ ((1 : Int) = 0) by omega, ↓reduceDIte]
    by_cases h0 : pcap_checked_get_u8_typed buf (start + n) = 0
    · by_cases h1 : pcap_checked_get_u8_typed buf (start + n + 1) = 0
      · simp only [h0, h1, decide_true, Bool.true_and, ↓reduceDIte]
      · simp only [h0, h1, decide_true, decide_false, Bool.true_and, Bool.false_and, ↓reduceDIte]
    · simp only [h0, decide_false, Bool.false_and, ↓reduceDIte]
  · intro hm2
    unfold pcap_checked_zero_pad4_ok_p_typed
    simp only [hm2, show ¬ ((2 : Int) = 0) by omega, show ¬ ((2 : Int) = 1) by omega, ↓reduceDIte]
    by_cases h0 : pcap_checked_get_u8_typed buf (start + n) = 0
    · simp only [h0, decide_true, Bool.true_and, ↓reduceDIte]
    · simp only [h0, decide_false, Bool.false_and, ↓reduceDIte]
  · intro hm3
    unfold pcap_checked_zero_pad4_ok_p_typed
    simp only [hm3, show ¬ ((3 : Int) = 0) by omega, show ¬ ((3 : Int) = 1) by omega,
               show ¬ ((3 : Int) = 2) by omega, ↓reduceDIte]

/-- 19. PCAPNG `step-pcapng-block` dispatch, O(1) per-interface IDB snaplen table,
    ISB (`bt = 5`), and auxiliary blocks:
    bad framing propagates `-5`; IDB (`bt = 1`) rejects table overflow (`10 + idb_cnt >= len(mt)`)
    with `-10` and otherwise stores `isnap` into `meta[10 + idb_cnt]` in O(1), updates
    `linktype`, `eff_snap`, `idb_cnt`, and sets flag bit 2; ISB (`bt = 5`) propagates
    `check-isb` errors or advances `meta[0] = cur + blen` with bit 16; valid auxiliary block
    (`bt ≠ SHB, PB, IDB, EPB, SPB, ISB`) advances `meta[0] = cur + blen` and sets flag bit 16
    while preserving slots `1..8`. -/
theorem pcapng_step_block_dispatch_and_aux_universal
    (buf mt : List Int) (cur sec_end : Int) (be : Bool)
    (flags max_pkts max_snap : Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    let blen := pcap_checked_check_block_framing_typed buf cur sec_end be
    let bt := pcap_checked_get_u32_typed buf cur be
    let idb_cnt := aI64VecRefTyped mt 7
    let res := pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt
    (blen < 0 → pcap_checked_pcap_meta_rc_typed res = blen) ∧
    (0 ≤ blen → bt = 1 → 10 + idb_cnt ≥ aI64VecLenTyped mt →
      pcap_checked_pcap_meta_rc_typed res = -10) ∧
    (0 ≤ blen → bt = 1 → 0 ≤ idb_cnt → 10 + idb_cnt < aI64VecLenTyped mt →
      pcap_checked_check_idb_typed buf cur blen be flags max_snap = 0 →
      aI64VecRefTyped res 0 = cur + blen ∧
      aI64VecRefTyped res 7 = idb_cnt + 1 ∧
      aI64VecRefTyped res 9 = aFxOrInt (aI64VecRefTyped mt 9) 2 ∧
      aI64VecRefTyped res (10 + idb_cnt) = pcap_checked_get_u32_typed buf (cur + 12) be) ∧
    (0 ≤ blen → bt = 5 →
      pcap_checked_check_isb_typed buf cur blen be idb_cnt < 0 →
      pcap_checked_pcap_meta_rc_typed res = pcap_checked_check_isb_typed buf cur blen be idb_cnt) ∧
    (0 ≤ blen → bt = 5 →
      pcap_checked_check_isb_typed buf cur blen be idb_cnt = 0 →
      aI64VecRefTyped res 0 = cur + blen ∧
      aI64VecRefTyped res 9 = aFxOrInt (aI64VecRefTyped mt 9) 16) ∧
    (0 ≤ blen → bt ≠ 168627466 → bt ≠ 2 → bt ≠ 1 → bt ≠ 6 → bt ≠ 3 → bt ≠ 5 →
      aI64VecRefTyped res 0 = cur + blen ∧
      aI64VecRefTyped res 9 = aFxOrInt (aI64VecRefTyped mt 9) 16 ∧
      ∀ j : Int, 1 ≤ j → j ≤ 8 → aI64VecRefTyped res j = aI64VecRefTyped mt j) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbl
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (pcap_checked_check_block_framing_typed buf cur sec_end be) := by
      unfold pcap_checked_step_pcapng_block_typed; simp only [hbl, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt _ hm
  · intro hbl hbt hov
    have hg7 := get_i64_in_bounds mt 7 (by omega) (by omega)
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt (-10) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hbt, show ¬ ((1 : Int) = 168627466) by omega, show ¬ ((1 : Int) = 2) by omega,
                 hg7, hov, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt (-10) hm
  · intro hbl hbt hid0 hcap hidb
    have hg7 := get_i64_in_bounds mt 7 (by omega) (by omega)
    have hg9 := get_i64_in_bounds mt 9 (by omega) (by omega)
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt =
        pcap_checked_put_i64_typed
          (pcap_checked_put_i64_typed
            (pcap_checked_put_i64_typed
              (pcap_checked_put_i64_typed
                (pcap_checked_put_i64_typed
                  (pcap_checked_put_i64_typed mt (10 + aI64VecRefTyped mt 7)
                    (pcap_checked_get_u32_typed buf (cur + 12) be))
                  0 (cur + pcap_checked_check_block_framing_typed buf cur sec_end be))
                3 (if _h : aI64VecRefTyped mt 7 = 0
                   then pcap_checked_get_u16_typed buf (cur + 8) be
                   else pcap_checked_get_i64_typed mt 3))
              4 (if _h : (if _h : pcap_checked_get_u32_typed buf (cur + 12) be = 0
                          then max_snap else pcap_checked_get_u32_typed buf (cur + 12) be) >
                         pcap_checked_get_i64_typed mt 4
                 then (if _h : pcap_checked_get_u32_typed buf (cur + 12) be = 0
                       then max_snap else pcap_checked_get_u32_typed buf (cur + 12) be)
                 else pcap_checked_get_i64_typed mt 4))
            7 (aI64VecRefTyped mt 7 + 1))
          9 (aFxOrInt (aI64VecRefTyped mt 9) 2) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hbt, show ¬ ((1 : Int) = 168627466) by omega, show ¬ ((1 : Int) = 2) by omega,
                 hg7, hg9, show ¬ (10 + aI64VecRefTyped mt 7 ≥ aI64VecLenTyped mt) by omega,
                 hidb, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
    rw [hres]
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
      rw [put_i64_ref_same _ _ _ (by omega) (by rw [put_i64_len]; omega)]
    · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
          put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    · rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    · repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
      rw [put_i64_ref_same _ _ _ (by omega) (by omega)]
  · intro hbl hbt hrc
    have hg7 := get_i64_in_bounds mt 7 (by omega) (by omega)
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt =
        pcap_checked_meta_fail_typed mt
          (pcap_checked_check_isb_typed buf cur
            (pcap_checked_check_block_framing_typed buf cur sec_end be) be (aI64VecRefTyped mt 7)) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hbt, show ¬ ((5 : Int) = 168627466) by omega, show ¬ ((5 : Int) = 2) by omega,
                 show ¬ ((5 : Int) = 1) by omega, show ¬ ((5 : Int) = 6) by omega,
                 show ¬ ((5 : Int) = 3) by omega, hg7, hrc, ↓reduceDIte]
    rw [hres]; exact meta_fail_rc mt _ hm
  · intro hbl hbt hrc
    have hg7 := get_i64_in_bounds mt 7 (by omega) (by omega)
    have hg9 := get_i64_in_bounds mt 9 (by omega) (by omega)
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt =
        pcap_checked_put_i64_typed
          (pcap_checked_put_i64_typed mt 0
            (cur + pcap_checked_check_block_framing_typed buf cur sec_end be))
          9 (aFxOrInt (aI64VecRefTyped mt 9) 16) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hbt, show ¬ ((5 : Int) = 168627466) by omega, show ¬ ((5 : Int) = 2) by omega,
                 show ¬ ((5 : Int) = 1) by omega, show ¬ ((5 : Int) = 6) by omega,
                 show ¬ ((5 : Int) = 3) by omega, hg7, hg9, hrc,
                 show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
    rw [hres]
    refine ⟨?_, ?_⟩
    · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
          put_i64_ref_same _ _ _ (by omega) (by omega)]
    · rw [put_i64_ref_same _ _ _ (by omega) (by rw [put_i64_len]; omega)]
  · intro hbl hshb h2 h1 h6 h3 h5
    have hres : pcap_checked_step_pcapng_block_typed buf cur sec_end be flags max_pkts max_snap mt =
        pcap_checked_put_i64_typed
          (pcap_checked_put_i64_typed mt 0
            (cur + pcap_checked_check_block_framing_typed buf cur sec_end be))
          9 (aFxOrInt (pcap_checked_get_i64_typed mt 9) 16) := by
      unfold pcap_checked_step_pcapng_block_typed
      simp only [show ¬ (pcap_checked_check_block_framing_typed buf cur sec_end be < 0) by omega,
                 hshb, h2, h1, h6, h3, h5, ↓reduceDIte]
    rw [hres]
    have hg9 := get_i64_in_bounds mt 9 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
          put_i64_ref_same _ _ _ (by omega) (by omega)]
    · rw [put_i64_ref_same _ _ _ (by omega) (by rw [put_i64_len]; omega), hg9]
    · intro j hj1 hj8
      rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega),
          put_i64_ref_ne _ _ _ _ (by omega) (by omega)]

private theorem step_pcapng_block_len
    (buf mt : List Int) (cur sec_end : Int) (be : Bool)
    (flags max_pkts max_snap : Int) :
    aI64VecLenTyped (pcap_checked_step_pcapng_block_typed buf cur sec_end be flags
      max_pkts max_snap mt) = aI64VecLenTyped mt := by
  unfold pcap_checked_step_pcapng_block_typed
  by_cases hbl : pcap_checked_check_block_framing_typed buf cur sec_end be < 0
  · simp only [hbl, ↓reduceDIte]; exact meta_fail_len _ _
  · simp only [hbl, ↓reduceDIte]
    by_cases hshb : pcap_checked_get_u32_typed buf cur be = 168627466
    · simp only [hshb, ↓reduceDIte]; exact meta_fail_len _ _
    · simp only [hshb, ↓reduceDIte]
      by_cases h2 : pcap_checked_get_u32_typed buf cur be = 2
      · simp only [h2, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [h2, ↓reduceDIte]
        by_cases h1 : pcap_checked_get_u32_typed buf cur be = 1
        · simp only [h1, ↓reduceDIte]
          by_cases hov : 10 + pcap_checked_get_i64_typed mt 7 ≥ aI64VecLenTyped mt
          · simp only [hov, ↓reduceDIte]; exact meta_fail_len _ _
          · simp only [hov, ↓reduceDIte]
            by_cases hrc : pcap_checked_check_idb_typed buf cur
                (pcap_checked_check_block_framing_typed buf cur sec_end be) be flags max_snap < 0
            · simp only [hrc, ↓reduceDIte]; exact meta_fail_len _ _
            · simp only [hrc, ↓reduceDIte]; repeat rw [put_i64_len]
        · simp only [h1, ↓reduceDIte]
          by_cases h6 : pcap_checked_get_u32_typed buf cur be = 6
          · simp only [h6, ↓reduceDIte]
            by_cases hcap : pcap_checked_check_epb_typed buf cur
                (pcap_checked_check_block_framing_typed buf cur sec_end be) be flags max_pkts
                max_snap (pcap_checked_get_i64_typed mt 7)
                (if _h : pcap_checked_get_u32_typed buf (cur + 8) be < pcap_checked_get_i64_typed mt 7
                 then pcap_checked_get_i64_typed mt (10 + pcap_checked_get_u32_typed buf (cur + 8) be)
                 else -1)
                (pcap_checked_get_i64_typed mt 5) < 0
            · simp only [hcap, ↓reduceDIte]; exact meta_fail_len _ _
            · simp only [hcap, ↓reduceDIte]; repeat rw [put_i64_len]
          · simp only [h6, ↓reduceDIte]
            by_cases h3 : pcap_checked_get_u32_typed buf cur be = 3
            · simp only [h3, ↓reduceDIte]
              by_cases hcap : pcap_checked_check_spb_typed buf cur
                  (pcap_checked_check_block_framing_typed buf cur sec_end be) be flags max_pkts
                  max_snap (pcap_checked_get_i64_typed mt 7)
                  (if _h : pcap_checked_get_i64_typed mt 7 ≥ 1
                   then pcap_checked_get_i64_typed mt 10 else -1)
                  (pcap_checked_get_i64_typed mt 5) < 0
              · simp only [hcap, ↓reduceDIte]; exact meta_fail_len _ _
              · simp only [hcap, ↓reduceDIte]; repeat rw [put_i64_len]
            · simp only [h3, ↓reduceDIte]
              by_cases h5 : pcap_checked_get_u32_typed buf cur be = 5
              · simp only [h5, ↓reduceDIte]
                by_cases hrc : pcap_checked_check_isb_typed buf cur
                    (pcap_checked_check_block_framing_typed buf cur sec_end be) be
                    (pcap_checked_get_i64_typed mt 7) < 0
                · simp only [hrc, ↓reduceDIte]; exact meta_fail_len _ _
                · simp only [hrc, ↓reduceDIte]; repeat rw [put_i64_len]
              · simp only [h5, ↓reduceDIte]; repeat rw [put_i64_len]

private theorem scan_pcapng_loop_len
    (buf mt : List Int) (cur sec_end end_v : Int) (be bounded : Bool)
    (flags max_pkts max_snap rem : Int) (hrem : rem ≥ 0) :
    aI64VecLenTyped (pcap_checked_scan_pcapng_loop_typed buf cur sec_end end_v be bounded
      flags max_pkts max_snap mt rem hrem) = aI64VecLenTyped mt := by
  fun_induction pcap_checked_scan_pcapng_loop_typed buf cur sec_end end_v be bounded
    flags max_pkts max_snap mt rem hrem
  · exact meta_fail_len _ _
  · exact put_i64_len _ _ _
  · exact meta_fail_len _ _
  · exact step_pcapng_block_len _ _ _ _ _ _ _ _
  · rename_i ih; rw [ih]; exact step_pcapng_block_len _ _ _ _ _ _ _ _

private theorem validate_classic_len
    (buf mt : List Int) (off slen : Int) (be : Bool) (fmt flags max_pkts max_snap : Int) :
    aI64VecLenTyped (pcap_checked_validate_classic_typed buf off slen be fmt flags
      max_pkts max_snap mt) = aI64VecLenTyped mt := by
  unfold pcap_checked_validate_classic_typed
  by_cases h24 : slen < 24
  · simp only [h24, ↓reduceDIte]; exact meta_fail_len _ _
  · simp only [h24, ↓reduceDIte]
    split
    · exact meta_fail_len _ _
    · split
      · exact meta_fail_len _ _
      · split
        · exact meta_fail_len _ _
        · rw [(pcap_scan_classic_loop_and_valid_iff_universal _ _ _ _ _ _ _ _ _ _ _ _ _ off slen).1]
          exact meta_write_len _ _ _ _ _ _ _ _ _ _ _

private theorem validate_pcapng_len
    (buf mt : List Int) (off slen flags max_pkts max_snap : Int) :
    aI64VecLenTyped (pcap_checked_validate_pcapng_typed buf off slen flags
      max_pkts max_snap mt) = aI64VecLenTyped mt := by
  unfold pcap_checked_validate_pcapng_typed
  by_cases h1 : (!pcap_checked_flag_set_p_typed flags 1) = true
  · simp only [h1, ↓reduceDIte]; exact meta_fail_len _ _
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : slen < 28
    · simp only [h2, ↓reduceDIte]; exact meta_fail_len _ _
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : (!((decide (pcap_checked_get_be32_typed buf (off + 8) = 1295788826)) ||
                       (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)))) = true
      · simp only [h3, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [h3, ↓reduceDIte]
        by_cases h4 :
            ((decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                        (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 0)) ||
             (decide (pcap_checked_check_block_framing_typed buf off (off + slen)
                        (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 28))) = true
        · simp only [h4, ↓reduceDIte]; exact meta_fail_len _ _
        · simp only [h4, ↓reduceDIte]
          by_cases h5 :
              (if _h : (!(decide (pcap_checked_get_u16_typed buf (off + 12)
                                   (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) = 1))) = true
               then true
               else !(decide (pcap_checked_get_u16_typed buf (off + 14)
                               (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) = 0))) = true
          · simp only [h5, ↓reduceDIte]; exact meta_fail_len _ _
          · simp only [h5, ↓reduceDIte]
            by_cases h6 : pcap_checked_parse_shb_sec_len_typed buf off
                (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101))
                (slen - pcap_checked_check_block_framing_typed buf off (off + slen)
                  (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101))) = -7
            · simp only [h6, ↓reduceDIte]; exact meta_fail_len _ _
            · simp only [h6, ↓reduceDIte]
              by_cases h7 : pcap_checked_check_options_typed buf (off + 24)
                  (off + (pcap_checked_check_block_framing_typed buf off (off + slen)
                    (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) - 4))
                  (decide (pcap_checked_get_be32_typed buf (off + 8) = 439041101)) < 0
              · simp only [h7, ↓reduceDIte]; exact meta_fail_len _ _
              · simp only [h7, Bool.false_eq_true, ↓reduceDIte]
                unfold pcap_checked_validate_pcapng_body_typed
                dsimp only
                split <;> split
                · exact meta_fail_len _ _
                · rw [scan_pcapng_loop_len]; exact meta_write_len _ _ _ _ _ _ _ _ _ _ _
                · exact meta_fail_len _ _
                · rw [scan_pcapng_loop_len]; exact meta_write_len _ _ _ _ _ _ _ _ _ _ _

/-- 20. `pcap-validate-into` preserves `aI64VecLenTyped mt` across all execution paths
    (short meta, bad args, classic LE/BE us/ns, PCAPNG LE/BE, and unknown magic). -/
theorem pcap_validate_into_meta_len_preserved_universal
    (buf mt : List Int) (off slen flags max_pkts max_snap : Int) :
    aI64VecLenTyped (pcap_checked_pcap_validate_into_typed buf off slen flags
      max_pkts max_snap mt) = aI64VecLenTyped mt := by
  unfold pcap_checked_pcap_validate_into_typed
  by_cases h0 : aI64VecLenTyped mt < 10
  · simp only [h0, ↓reduceDIte]; exact clear_short_meta_len mt
  · simp only [h0, ↓reduceDIte]
    by_cases h1 :
        (if _h : (!(pcap_checked_check_span_typed (aU8VecLenTyped buf) off slen)) then true
         else if _h : (!(pcap_checked_pcap_flags_valid_p_typed flags)) then true
         else if _h : max_pkts < 1 then true
         else if _h : max_pkts > pcap_checked_max_fixnum_typed then true
         else if _h : max_snap < 1 then true
         else decide (max_snap > pcap_checked_max_fixnum_typed)) = true
    · simp only [h1, ↓reduceDIte]; exact meta_fail_len _ _
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : slen < 24
      · simp only [h2, ↓reduceDIte]; exact meta_fail_len _ _
      · simp only [h2, ↓reduceDIte]
        by_cases m1 : pcap_checked_get_be32_typed buf off = 3569595041
        · simp only [m1, ↓reduceDIte]; exact validate_classic_len _ _ _ _ _ _ _ _ _
        · simp only [m1, ↓reduceDIte]
          by_cases m2 : pcap_checked_get_be32_typed buf off = 2712847316
          · simp only [m2, ↓reduceDIte]; exact validate_classic_len _ _ _ _ _ _ _ _ _
          · simp only [m2, ↓reduceDIte]
            by_cases m3 : pcap_checked_get_be32_typed buf off = 1295823521
            · simp only [m3, ↓reduceDIte]; exact validate_classic_len _ _ _ _ _ _ _ _ _
            · simp only [m3, ↓reduceDIte]
              by_cases m4 : pcap_checked_get_be32_typed buf off = 2712812621
              · simp only [m4, ↓reduceDIte]; exact validate_classic_len _ _ _ _ _ _ _ _ _
              · simp only [m4, ↓reduceDIte]
                by_cases m5 : pcap_checked_get_be32_typed buf off = 168627466
                · simp only [m5, ↓reduceDIte]; exact validate_pcapng_len _ _ _ _ _ _ _
                · simp only [m5, ↓reduceDIte]; exact meta_fail_len _ _

/-! ## Section 3: Encoder Helpers, Canary Preservation & Canonical Round-Trip -/

private theorem fxAnd_255_eq_emod (v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ 4294967295) :
    aFxAndInt v 255 = v % 256 := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf
  have he1 : Int.emod v 2305843009213693952 = v := Int.emod_eq_of_lt hv0 (by omega)
  have he2 : Int.emod 255 2305843009213693952 = 255 := by decide
  rw [he1, he2]
  have hand : v.toNat &&& (255 : Int).toNat = v.toNat % 256 := by
    change v.toNat &&& (2 ^ 8 - 1) = v.toNat % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 8
  rw [hand]
  have hm : Int.ofNat (v.toNat % 256) = v % 256 := by
    rw [Int.ofNat_eq_natCast]; omega
  rw [hm]
  have hlt : Int.emod (v % 256) 2305843009213693952 = v % 256 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  dsimp only
  rw [hlt]
  split <;> omega

private theorem fxShr_eq_ediv (v k : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ 4294967295)
    (hk : k = 8 ∨ k = 16 ∨ k = 24) :
    aFxShrInt v k = v / ((2 : Int) ^ k.toNat) := by
  unfold aFxShrInt aFxWrap aFxModVal aFxHalf
  have hve : Int.emod v 2305843009213693952 = v := Int.emod_eq_of_lt hv0 (by omega)
  rcases hk with rfl | rfl | rfl
  · dsimp only; rw [hve]
    simp only [show Int.emod 8 2305843009213693952 = 8 by decide,
               show ¬ ((8 : Int) ≥ 1152921504606846976) by omega,
               show (Int.emod 8 64).toNat = 8 by decide,
               show (Int.toNat 8) = 8 by decide,
               show ((2 : Int) ^ 8) = 256 by decide,
               show ¬ (v ≥ 1152921504606846976) by omega, ↓reduceIte,
               Int.fdiv_eq_ediv, show (0 : Int) ≤ 256 by omega, true_or, Int.sub_zero]
    have hdiv_lt : Int.emod (v / 256) 2305843009213693952 = v / 256 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdiv_lt]; split <;> omega
  · dsimp only; rw [hve]
    simp only [show Int.emod 16 2305843009213693952 = 16 by decide,
               show ¬ ((16 : Int) ≥ 1152921504606846976) by omega,
               show (Int.emod 16 64).toNat = 16 by decide,
               show (Int.toNat 16) = 16 by decide,
               show ((2 : Int) ^ 16) = 65536 by decide,
               show ¬ (v ≥ 1152921504606846976) by omega, ↓reduceIte,
               Int.fdiv_eq_ediv, show (0 : Int) ≤ 65536 by omega, true_or, Int.sub_zero]
    have hdiv_lt : Int.emod (v / 65536) 2305843009213693952 = v / 65536 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdiv_lt]; split <;> omega
  · dsimp only; rw [hve]
    simp only [show Int.emod 24 2305843009213693952 = 24 by decide,
               show ¬ ((24 : Int) ≥ 1152921504606846976) by omega,
               show (Int.emod 24 64).toNat = 24 by decide,
               show (Int.toNat 24) = 24 by decide,
               show ((2 : Int) ^ 24) = 16777216 by decide,
               show ¬ (v ≥ 1152921504606846976) by omega, ↓reduceIte,
               Int.fdiv_eq_ediv, show (0 : Int) ≤ 16777216 by omega, true_or, Int.sub_zero]
    have hdiv_lt : Int.emod (v / 16777216) 2305843009213693952 = v / 16777216 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdiv_lt]; split <;> omega

private theorem put_le16_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (pcap_checked_put_le16_typed dst p v) = aU8VecLenTyped dst := by
  unfold pcap_checked_put_le16_typed; rw [put_u8_len, put_u8_len]

private theorem put_le32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (pcap_checked_put_le32_typed dst p v) = aU8VecLenTyped dst := by
  unfold pcap_checked_put_le32_typed; repeat rw [put_u8_len]

private theorem copy_span_loop_len (dst src : List Int) (dp sp i rem : Int) (hrem : rem ≥ 0) :
    aU8VecLenTyped (pcap_checked_copy_span_loop_typed dst dp src sp i rem hrem) =
      aU8VecLenTyped dst := by
  fun_induction pcap_checked_copy_span_loop_typed dst dp src sp i rem hrem
  · rfl
  · rename_i ih; rw [ih, put_u8_len]

private theorem get_u8_put_le16_out (dst : List Int) (p j v : Int) (hout : j < p ∨ j ≥ p + 2) :
    pcap_checked_get_u8_typed (pcap_checked_put_le16_typed dst p v) j =
      pcap_checked_get_u8_typed dst j := by
  unfold pcap_checked_put_le16_typed
  rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_put_le32_out (dst : List Int) (p j v : Int) (hout : j < p ∨ j ≥ p + 4) :
    pcap_checked_get_u8_typed (pcap_checked_put_le32_typed dst p v) j =
      pcap_checked_get_u8_typed dst j := by
  unfold pcap_checked_put_le32_typed
  repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_copy_span_out (dst src : List Int) (dp sp i rem j : Int) (hrem : rem ≥ 0)
    (hout : j < dp + i ∨ j ≥ dp + i + rem) :
    pcap_checked_get_u8_typed (pcap_checked_copy_span_loop_typed dst dp src sp i rem hrem) j =
      pcap_checked_get_u8_typed dst j := by
  fun_induction pcap_checked_copy_span_loop_typed dst dp src sp i rem hrem
  · rfl
  · rename_i ih
    rw [ih (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]

private theorem get_u8_copy_span_in (dst src : List Int) (dp sp i rem k : Int) (hrem : rem ≥ 0)
    (hk0 : 0 ≤ k) (hk1 : k < rem)
    (hdp0 : 0 ≤ dp + i + k) (hdp1 : dp + i + k < aU8VecLenTyped dst) :
    pcap_checked_get_u8_typed (pcap_checked_copy_span_loop_typed dst dp src sp i rem hrem)
      (dp + i + k) = pcap_checked_get_u8_typed src (sp + i + k) := by
  fun_induction pcap_checked_copy_span_loop_typed dst dp src sp i rem hrem generalizing k
  · omega
  · rename_i dst1 i1 rem1 hrem1 hpos ih
    by_cases hkzero : k = 0
    · subst hkzero
      rw [show dp + i1 + 0 = dp + i1 by omega, show sp + i1 + 0 = sp + i1 by omega]
      rw [get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega)]
      have hr := get_u8_range src (sp + i1)
      exact get_u8_put_u8_same dst1 (dp + i1) _ (by omega) (by omega) hr.1 (by omega)
    · have hih := ih (k - 1) (by omega) (by omega) (by omega) (by rw [put_u8_len]; omega)
      simpa only [show dp + (i1 + 1) + (k - 1) = dp + i1 + k by omega,
                  show sp + (i1 + 1) + (k - 1) = sp + i1 + k by omega] using hih

private theorem get_u8_put_le16_bytes (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 2 ≤ aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 65535) :
    pcap_checked_get_u8_typed (pcap_checked_put_le16_typed dst p v) p = v % 256 ∧
    pcap_checked_get_u8_typed (pcap_checked_put_le16_typed dst p v) (p + 1) = (v / 256) % 256 := by
  unfold pcap_checked_put_le16_typed
  have hb0 := fxAnd_255_eq_emod v hv0 (by omega)
  have hs8 := fxShr_eq_ediv v 8 hv0 (by omega) (Or.inl rfl)
  have hb1 : aFxAndInt (aFxShrInt v 8) 255 = (v / 256) % 256 := by
    rw [hs8]; exact fxAnd_255_eq_emod (v / 256) (by omega) (by omega)
  rw [hb0, hb1]
  refine ⟨?_, ?_⟩
  · rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same dst p (v % 256) hp0 (by omega) (by omega) (by omega)
  · exact get_u8_put_u8_same _ (p + 1) ((v / 256) % 256) (by omega)
      (by rw [put_u8_len]; omega) (by omega) (by omega)

private theorem get_u8_put_le32_bytes (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 4 ≤ aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 4294967295) :
    pcap_checked_get_u8_typed (pcap_checked_put_le32_typed dst p v) p = v % 256 ∧
    pcap_checked_get_u8_typed (pcap_checked_put_le32_typed dst p v) (p + 1) = (v / 256) % 256 ∧
    pcap_checked_get_u8_typed (pcap_checked_put_le32_typed dst p v) (p + 2) = (v / 65536) % 256 ∧
    pcap_checked_get_u8_typed (pcap_checked_put_le32_typed dst p v) (p + 3) = (v / 16777216) % 256 := by
  unfold pcap_checked_put_le32_typed
  have hb0 := fxAnd_255_eq_emod v hv0 hv1
  have hs8 := fxShr_eq_ediv v 8 hv0 hv1 (Or.inl rfl)
  have hs16 := fxShr_eq_ediv v 16 hv0 hv1 (Or.inr (Or.inl rfl))
  have hs24 := fxShr_eq_ediv v 24 hv0 hv1 (Or.inr (Or.inr rfl))
  have hb1 : aFxAndInt (aFxShrInt v 8) 255 = (v / 256) % 256 := by
    rw [hs8]; exact fxAnd_255_eq_emod (v / 256) (by omega) (by omega)
  have hb2 : aFxAndInt (aFxShrInt v 16) 255 = (v / 65536) % 256 := by
    rw [hs16]; exact fxAnd_255_eq_emod (v / 65536) (by omega) (by omega)
  have hb3 : aFxAndInt (aFxShrInt v 24) 255 = (v / 16777216) % 256 := by
    rw [hs24]; exact fxAnd_255_eq_emod (v / 16777216) (by omega) (by omega)
  rw [hb0, hb1, hb2, hb3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same dst p _ hp0 (by omega) (by omega) (by omega)
  · rw [get_u8_put_u8_ne _ _ _ _ (by omega), get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ (p + 1) _ (by omega) (by rw [put_u8_len]; omega) (by omega) (by omega)
  · rw [get_u8_put_u8_ne _ _ _ _ (by omega)]
    exact get_u8_put_u8_same _ (p + 2) _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)
  · exact get_u8_put_u8_same _ (p + 3) _ (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)

private theorem u32_bytes_reconstruct (v : Int) (hv0 : 0 ≤ v) (hv1 : v ≤ 4294967295) :
    ((v % 256) + ((v / 256 % 256) * 256)) +
      (((v / 65536 % 256) * 65536) + ((v / 16777216 % 256) * 16777216)) = v := by
  omega

/-- 21. Canonical encoder sizing & preflight checks (`pcap-encode-classic-size` and
    `pcap-encode-classic-check`): exact `-1` on out-of-range args/span, exact `-12`
    on invalid `pay_len` or insufficient destination capacity, and `40 + pay_len`
    when valid. -/
theorem pcap_encode_classic_size_and_check_universal
    (linktype snaplen ts_sec ts_usec : Int) (payload : List Int)
    (pay_off pay_len dst_len wp : Int) :
    (pcap_checked_pcap_encode_classic_size_typed pay_len =
      if pay_len < 0 ∨ pay_len > 1152921504606846975 - 40 then -12 else 40 + pay_len) ∧
    ((linktype < 0 ∨ linktype > 4294967295 ∨ snaplen < 1 ∨ snaplen > 4294967295 ∨
      ts_sec < 0 ∨ ts_sec > 4294967295 ∨ ts_usec < 0 ∨ ts_usec ≥ 1000000 ∨
      dst_len < 0 ∨ wp < 0 ∨ wp > dst_len) →
      pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
        payload pay_off pay_len dst_len wp = -1) ∧
    (0 ≤ linktype → linktype ≤ 4294967295 → 1 ≤ snaplen → snaplen ≤ 4294967295 →
      0 ≤ ts_sec → ts_sec ≤ 4294967295 → 0 ≤ ts_usec → ts_usec < 1000000 →
      0 ≤ dst_len → 0 ≤ wp → wp ≤ dst_len →
      ((pay_len < 0 ∨ pay_len > snaplen) →
        pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
          payload pay_off pay_len dst_len wp = -12) ∧
      (0 ≤ pay_len → pay_len ≤ snaplen →
        0 ≤ pay_off → pay_off ≤ aU8VecLenTyped payload →
        pay_len ≤ aU8VecLenTyped payload - pay_off →
        (dst_len - wp < 40 + pay_len →
          pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
            payload pay_off pay_len dst_len wp = -12) ∧
        (40 + pay_len ≤ dst_len - wp →
          pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
            payload pay_off pay_len dst_len wp = 40 + pay_len))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pcap_checked_pcap_encode_classic_size_typed pcap_checked_max_fixnum_typed
    by_cases h1 : pay_len < 0
    · simp only [h1, true_or, ↓reduceDIte, ↓reduceIte]
    · by_cases h2 : pay_len > 1152921504606846975 - 40
      · simp only [h1, h2, or_true, decide_true, ↓reduceDIte, ↓reduceIte]
      · simp only [h1, h2, or_self, decide_eq_true_eq, ↓reduceDIte, ↓reduceIte]
  · intro hbad
    unfold pcap_checked_pcap_encode_classic_check_typed
    have hc :
        (((((((((((decide (linktype < 0)) || (decide (linktype > 4294967295))) ||
                 (decide (snaplen < 1))) || (decide (snaplen > 4294967295))) ||
               (decide (ts_sec < 0))) || (decide (ts_sec > 4294967295))) ||
             (decide (ts_usec < 0))) || (decide (ts_usec ≥ 1000000))) ||
           (decide (dst_len < 0))) || (decide (wp < 0))) || (decide (wp > dst_len))) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hc, ↓reduceDIte]
  · intro hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 hd0 hw0 hw1
    have hok1 :
        ¬ ((decide (linktype < 0) || decide (linktype > 4294967295) ||
            decide (snaplen < 1) || decide (snaplen > 4294967295) ||
            decide (ts_sec < 0) || decide (ts_sec > 4294967295) ||
            decide (ts_usec < 0) || decide (ts_usec ≥ 1000000) ||
            decide (dst_len < 0) || decide (wp < 0) || decide (wp > dst_len)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    refine ⟨?_, ?_⟩
    · intro hplen
      unfold pcap_checked_pcap_encode_classic_check_typed
      have hc2 : ((decide (pay_len < 0)) || (decide (pay_len > snaplen))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hplen
      simp only [hok1, Bool.false_eq_true, hc2, ↓reduceDIte]
    · intro hp0 hp1 hpo0 hpo1 hplen
      have hok2 : ¬ (((decide (pay_len < 0)) || (decide (pay_len > snaplen))) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      have hspan : pcap_checked_check_span_typed (aU8VecLenTyped payload) pay_off pay_len = true :=
        (check_span_iff _ _ _).mpr ⟨u8Len_nonneg payload, hpo0, hpo1, hp0, hplen⟩
      refine ⟨?_, ?_⟩
      · intro hcap
        unfold pcap_checked_pcap_encode_classic_check_typed
        simp only [hok1, hok2, hspan, Bool.not_true, Bool.false_eq_true, hcap, ↓reduceDIte]
      · intro hcap
        unfold pcap_checked_pcap_encode_classic_check_typed
        simp only [hok1, hok2, hspan, Bool.not_true, Bool.false_eq_true,
                   show ¬ (dst_len - wp < 40 + pay_len) by omega, ↓reduceDIte]

/-- 22. Canonical encoder fail-closed & `0xAA` canary preservation (`pcap-encode-classic-into`):
    leaves `dst` untouched on any invalid check (`pay_len < 0` or `check < 40`), and on
    valid inputs preserves `aU8VecLenTyped dst`, preserves EVERY byte outside
    `[wp .. wp + 40 + pay_len)` (including `0xAA` canaries), and copies all payload
    bytes into `[wp + 40 .. wp + 40 + pay_len)`. -/
theorem pcap_encode_classic_into_fail_and_canary_universal
    (linktype snaplen ts_sec ts_usec : Int) (payload dst : List Int)
    (pay_off pay_len wp : Int) :
    ((pay_len < 0 ∨
      pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
        payload pay_off pay_len (aU8VecLenTyped dst) wp < 40) →
      pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
        payload pay_off pay_len dst wp = dst) ∧
    (0 ≤ linktype → linktype ≤ 4294967295 → 1 ≤ snaplen → snaplen ≤ 4294967295 →
      0 ≤ ts_sec → ts_sec ≤ 4294967295 → 0 ≤ ts_usec → ts_usec < 1000000 →
      0 ≤ pay_len → pay_len ≤ snaplen →
      0 ≤ pay_off → pay_off ≤ aU8VecLenTyped payload →
      pay_len ≤ aU8VecLenTyped payload - pay_off →
      0 ≤ wp → 40 + pay_len ≤ aU8VecLenTyped dst - wp →
      let out := pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
                   payload pay_off pay_len dst wp
      aU8VecLenTyped out = aU8VecLenTyped dst ∧
      (∀ j : Int, (j < wp ∨ j ≥ wp + 40 + pay_len) →
        pcap_checked_get_u8_typed out j = pcap_checked_get_u8_typed dst j) ∧
      (∀ k : Int, 0 ≤ k → k < pay_len →
        pcap_checked_get_u8_typed out (wp + 40 + k) =
          pcap_checked_get_u8_typed payload (pay_off + k))) := by
  refine ⟨?_, ?_⟩
  · intro hfail
    unfold pcap_checked_pcap_encode_classic_into_typed
    have hc :
        (if _h : pay_len < 0 then true
         else decide (pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
                        payload pay_off pay_len (aU8VecLenTyped dst) wp < 40)) = true := by
      rcases hfail with h1 | h2
      · simp only [h1, ↓reduceDIte]
      · by_cases h1 : pay_len < 0
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, decide_eq_true_eq, h2, ↓reduceDIte]
    simp only [hc, ↓reduceDIte]
  · intro hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 hp0 hp1 hpo0 hpo1 hplen hwp0 hcap
    dsimp only
    have hchk : pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
        payload pay_off pay_len (aU8VecLenTyped dst) wp = 40 + pay_len :=
      ((((pcap_encode_classic_size_and_check_universal linktype snaplen ts_sec ts_usec
            payload pay_off pay_len (aU8VecLenTyped dst) wp).2.2
          hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 (u8Len_nonneg dst) hwp0 (by omega)).2
        hp0 hp1 hpo0 hpo1 hplen).2 hcap)
    have hunfold :
        pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
          payload pay_off pay_len dst wp =
        pcap_checked_copy_span_loop_typed
          (pcap_checked_put_le32_typed
            (pcap_checked_put_le32_typed
              (pcap_checked_put_le32_typed
                (pcap_checked_put_le32_typed
                  (pcap_checked_put_le32_typed
                    (pcap_checked_put_le32_typed
                      (pcap_checked_put_le32_typed
                        (pcap_checked_put_le32_typed
                          (pcap_checked_put_le16_typed
                            (pcap_checked_put_le16_typed
                              (pcap_checked_put_le32_typed dst wp 2712847316)
                              (wp + 4) 2)
                            (wp + 6) 4)
                          (wp + 8) 0)
                        (wp + 12) 0)
                      (wp + 16) snaplen)
                    (wp + 20) linktype)
                  (wp + 24) ts_sec)
                (wp + 28) ts_usec)
              (wp + 32) pay_len)
            (wp + 36) pay_len)
          (wp + 40) payload pay_off 0 pay_len hp0 := by
      unfold pcap_checked_pcap_encode_classic_into_typed
      simp only [show ¬ (pay_len < 0) by omega, hchk, decide_eq_true_eq,
                 show ¬ (40 + pay_len < 40) by omega, ↓reduceDIte]
    rw [hunfold]
    refine ⟨?_, ?_, ?_⟩
    · rw [copy_span_loop_len]; repeat (first | rw [put_le32_len] | rw [put_le16_len])
    · intro j hj
      rw [get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega)]
      repeat (first | rw [get_u8_put_le32_out _ _ _ _ (by omega)]
                    | rw [get_u8_put_le16_out _ _ _ _ (by omega)])
    · intro k hk0 hk1
      have hlen_d5 :
          aU8VecLenTyped
            (pcap_checked_put_le32_typed
              (pcap_checked_put_le32_typed
                (pcap_checked_put_le32_typed
                  (pcap_checked_put_le32_typed
                    (pcap_checked_put_le32_typed
                      (pcap_checked_put_le32_typed
                        (pcap_checked_put_le32_typed
                          (pcap_checked_put_le32_typed
                            (pcap_checked_put_le16_typed
                              (pcap_checked_put_le16_typed
                                (pcap_checked_put_le32_typed dst wp 2712847316)
                                (wp + 4) 2)
                              (wp + 6) 4)
                            (wp + 8) 0)
                          (wp + 12) 0)
                        (wp + 16) snaplen)
                      (wp + 20) linktype)
                    (wp + 24) ts_sec)
                  (wp + 28) ts_usec)
                (wp + 32) pay_len)
              (wp + 36) pay_len) = aU8VecLenTyped dst := by
        repeat (first | rw [put_le32_len] | rw [put_le16_len])
      have hin := get_u8_copy_span_in _ payload (wp + 40) pay_off 0 pay_len k hp0 hk0 hk1
        (by omega) (by rw [hlen_d5]; omega)
      simpa only [show wp + 40 + 0 + k = wp + 40 + k by omega,
                  show pay_off + 0 + k = pay_off + k by omega] using hin

private theorem encode_classic_fields_1
    (linktype snaplen ts_sec ts_usec : Int) (payload dst : List Int)
    (pay_off pay_len wp : Int)
    (hl0 : 0 ≤ linktype) (hl1 : linktype ≤ 4294967295)
    (hs0 : 1 ≤ snaplen) (hs1 : snaplen ≤ 4294967295)
    (ht0 : 0 ≤ ts_sec) (ht1 : ts_sec ≤ 4294967295)
    (hu0 : 0 ≤ ts_usec) (hu1 : ts_usec < 1000000)
    (hp0 : 0 ≤ pay_len) (hp1 : pay_len ≤ snaplen)
    (hpo0 : 0 ≤ pay_off) (hpo1 : pay_off ≤ aU8VecLenTyped payload)
    (hplen : pay_len ≤ aU8VecLenTyped payload - pay_off)
    (hwp0 : 0 ≤ wp) (hcap : 40 + pay_len ≤ aU8VecLenTyped dst - wp) :
    let out := pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
                 payload pay_off pay_len dst wp
    aU8VecLenTyped out = aU8VecLenTyped dst ∧
    pcap_checked_get_be32_typed out wp = 3569595041 ∧
    pcap_checked_get_u16_typed out (wp + 4) false = 2 ∧
    pcap_checked_get_u16_typed out (wp + 6) false = 4 ∧
    pcap_checked_get_u32_typed out (wp + 16) false = snaplen := by
  dsimp only
  have hchk : pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
      payload pay_off pay_len (aU8VecLenTyped dst) wp = 40 + pay_len :=
    ((((pcap_encode_classic_size_and_check_universal linktype snaplen ts_sec ts_usec
          payload pay_off pay_len (aU8VecLenTyped dst) wp).2.2
        hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 (u8Len_nonneg dst) hwp0 (by omega)).2
      hp0 hp1 hpo0 hpo1 hplen).2 hcap)
  rcases (⟨_, rfl⟩ : ∃ d0, d0 = pcap_checked_put_le32_typed dst wp 2712847316) with ⟨d0, hd0⟩
  rcases (⟨_, rfl⟩ : ∃ d1a, d1a = pcap_checked_put_le16_typed d0 (wp + 4) 2) with ⟨d1a, hd1a⟩
  rcases (⟨_, rfl⟩ : ∃ d1, d1 = pcap_checked_put_le16_typed d1a (wp + 6) 4) with ⟨d1, hd1⟩
  rcases (⟨_, rfl⟩ : ∃ d2a, d2a = pcap_checked_put_le32_typed d1 (wp + 8) 0) with ⟨d2a, hd2a⟩
  rcases (⟨_, rfl⟩ : ∃ d2, d2 = pcap_checked_put_le32_typed d2a (wp + 12) 0) with ⟨d2, hd2⟩
  rcases (⟨_, rfl⟩ : ∃ d3a, d3a = pcap_checked_put_le32_typed d2 (wp + 16) snaplen) with ⟨d3a, hd3a⟩
  rcases (⟨_, rfl⟩ : ∃ d3, d3 = pcap_checked_put_le32_typed d3a (wp + 20) linktype) with ⟨d3, hd3⟩
  rcases (⟨_, rfl⟩ : ∃ d4a, d4a = pcap_checked_put_le32_typed d3 (wp + 24) ts_sec) with ⟨d4a, hd4a⟩
  rcases (⟨_, rfl⟩ : ∃ d4, d4 = pcap_checked_put_le32_typed d4a (wp + 28) ts_usec) with ⟨d4, hd4⟩
  rcases (⟨_, rfl⟩ : ∃ d5a, d5a = pcap_checked_put_le32_typed d4 (wp + 32) pay_len) with ⟨d5a, hd5a⟩
  rcases (⟨_, rfl⟩ : ∃ d5, d5 = pcap_checked_put_le32_typed d5a (wp + 36) pay_len) with ⟨d5, hd5⟩
  rcases (⟨_, rfl⟩ : ∃ buf, buf = pcap_checked_copy_span_loop_typed d5 (wp + 40) payload pay_off 0 pay_len hp0) with ⟨buf, hbuf⟩
  have hout_eq : pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
      payload pay_off pay_len dst wp = buf := by
    unfold pcap_checked_pcap_encode_classic_into_typed
    simp only [show ¬ (pay_len < 0) by omega, hchk, decide_eq_true_eq,
               show ¬ (40 + pay_len < 40) by omega, ↓reduceDIte]
    rw [hbuf, hd5, hd5a, hd4, hd4a, hd3, hd3a, hd2, hd2a, hd1, hd1a, hd0]
  rw [hout_eq]
  have hlen_d0 : aU8VecLenTyped d0 = aU8VecLenTyped dst := by rw [hd0]; exact put_le32_len _ _ _
  have hlen_d1a : aU8VecLenTyped d1a = aU8VecLenTyped dst := by rw [hd1a, put_le16_len, hlen_d0]
  have hlen_d1 : aU8VecLenTyped d1 = aU8VecLenTyped dst := by rw [hd1, put_le16_len, hlen_d1a]
  have hlen_d2a : aU8VecLenTyped d2a = aU8VecLenTyped dst := by rw [hd2a, put_le32_len, hlen_d1]
  have hlen_d2 : aU8VecLenTyped d2 = aU8VecLenTyped dst := by rw [hd2, put_le32_len, hlen_d2a]
  have hlen_d3a : aU8VecLenTyped d3a = aU8VecLenTyped dst := by rw [hd3a, put_le32_len, hlen_d2]
  have hlen_d3 : aU8VecLenTyped d3 = aU8VecLenTyped dst := by rw [hd3, put_le32_len, hlen_d3a]
  have hlen_d4a : aU8VecLenTyped d4a = aU8VecLenTyped dst := by rw [hd4a, put_le32_len, hlen_d3]
  have hlen_d4 : aU8VecLenTyped d4 = aU8VecLenTyped dst := by rw [hd4, put_le32_len, hlen_d4a]
  have hlen_d5a : aU8VecLenTyped d5a = aU8VecLenTyped dst := by rw [hd5a, put_le32_len, hlen_d4]
  have hlen_d5 : aU8VecLenTyped d5 = aU8VecLenTyped dst := by rw [hd5, put_le32_len, hlen_d5a]
  refine ⟨by rw [hbuf, copy_span_loop_len, hlen_d5], ?_, ?_, ?_, ?_⟩
  · unfold pcap_checked_get_be32_typed
    have hb := get_u8_put_le32_bytes dst wp 2712847316 hwp0 (by omega) (by omega) (by omega)
    have hr : ∀ k : Int, 0 ≤ k → k < 4 →
        pcap_checked_get_u8_typed buf (wp + k) = pcap_checked_get_u8_typed d0 (wp + k) := by
      intro k hk0 hk4
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega), hd5a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd4, get_u8_put_le32_out _ _ _ _ (by omega), hd4a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd3, get_u8_put_le32_out _ _ _ _ (by omega), hd3a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd2, get_u8_put_le32_out _ _ _ _ (by omega), hd2a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd1, get_u8_put_le16_out _ _ _ _ (by omega), hd1a, get_u8_put_le16_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    rw [h0, hr 1 (by omega) (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) (by omega),
        hd0, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; decide
  · unfold pcap_checked_get_u16_typed pcap_checked_get_le16_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le16_bytes d0 (wp + 4) 2 (by omega) (by rw [hlen_d0]; omega) (by omega) (by omega)
    have hr : ∀ k : Int, 0 ≤ k → k < 2 →
        pcap_checked_get_u8_typed buf (wp + 4 + k) = pcap_checked_get_u8_typed d1a (wp + 4 + k) := by
      intro k hk0 hk2
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega), hd5a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd4, get_u8_put_le32_out _ _ _ _ (by omega), hd4a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd3, get_u8_put_le32_out _ _ _ _ (by omega), hd3a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd2, get_u8_put_le32_out _ _ _ _ (by omega), hd2a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd1, get_u8_put_le16_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    rw [h0, hr 1 (by omega) (by omega), hd1a, hb.1, hb.2]; decide
  · unfold pcap_checked_get_u16_typed pcap_checked_get_le16_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le16_bytes d1a (wp + 6) 4 (by omega) (by rw [hlen_d1a]; omega) (by omega) (by omega)
    have hr : ∀ k : Int, 0 ≤ k → k < 2 →
        pcap_checked_get_u8_typed buf (wp + 6 + k) = pcap_checked_get_u8_typed d1 (wp + 6 + k) := by
      intro k hk0 hk2
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega), hd5a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd4, get_u8_put_le32_out _ _ _ _ (by omega), hd4a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd3, get_u8_put_le32_out _ _ _ _ (by omega), hd3a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd2, get_u8_put_le32_out _ _ _ _ (by omega), hd2a, get_u8_put_le32_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    rw [h0, hr 1 (by omega) (by omega), hd1, hb.1, hb.2]; decide
  · unfold pcap_checked_get_u32_typed pcap_checked_get_le32_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le32_bytes d2 (wp + 16) snaplen (by omega) (by rw [hlen_d2]; omega) (by omega) hs1
    have hr : ∀ k : Int, 0 ≤ k → k < 4 →
        pcap_checked_get_u8_typed buf (wp + 16 + k) = pcap_checked_get_u8_typed d3a (wp + 16 + k) := by
      intro k hk0 hk4
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega), hd5a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd4, get_u8_put_le32_out _ _ _ _ (by omega), hd4a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd3, get_u8_put_le32_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    rw [h0, hr 1 (by omega) (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) (by omega),
        hd3a, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact u32_bytes_reconstruct snaplen (by omega) hs1

private theorem encode_classic_fields_2
    (linktype snaplen ts_sec ts_usec : Int) (payload dst : List Int)
    (pay_off pay_len wp : Int)
    (hl0 : 0 ≤ linktype) (hl1 : linktype ≤ 4294967295)
    (hs0 : 1 ≤ snaplen) (hs1 : snaplen ≤ 4294967295)
    (ht0 : 0 ≤ ts_sec) (ht1 : ts_sec ≤ 4294967295)
    (hu0 : 0 ≤ ts_usec) (hu1 : ts_usec < 1000000)
    (hp0 : 0 ≤ pay_len) (hp1 : pay_len ≤ snaplen)
    (hpo0 : 0 ≤ pay_off) (hpo1 : pay_off ≤ aU8VecLenTyped payload)
    (hplen : pay_len ≤ aU8VecLenTyped payload - pay_off)
    (hwp0 : 0 ≤ wp) (hcap : 40 + pay_len ≤ aU8VecLenTyped dst - wp) :
    let out := pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
                 payload pay_off pay_len dst wp
    pcap_checked_get_u32_typed out (wp + 20) false = linktype ∧
    pcap_checked_get_u32_typed out (wp + 24 + 4) false = ts_usec ∧
    pcap_checked_get_u32_typed out (wp + 24 + 8) false = pay_len ∧
    pcap_checked_get_u32_typed out (wp + 24 + 12) false = pay_len := by
  dsimp only
  have hchk : pcap_checked_pcap_encode_classic_check_typed linktype snaplen ts_sec ts_usec
      payload pay_off pay_len (aU8VecLenTyped dst) wp = 40 + pay_len :=
    ((((pcap_encode_classic_size_and_check_universal linktype snaplen ts_sec ts_usec
          payload pay_off pay_len (aU8VecLenTyped dst) wp).2.2
        hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 (u8Len_nonneg dst) hwp0 (by omega)).2
      hp0 hp1 hpo0 hpo1 hplen).2 hcap)
  rcases (⟨_, rfl⟩ : ∃ d0, d0 = pcap_checked_put_le32_typed dst wp 2712847316) with ⟨d0, hd0⟩
  rcases (⟨_, rfl⟩ : ∃ d1a, d1a = pcap_checked_put_le16_typed d0 (wp + 4) 2) with ⟨d1a, hd1a⟩
  rcases (⟨_, rfl⟩ : ∃ d1, d1 = pcap_checked_put_le16_typed d1a (wp + 6) 4) with ⟨d1, hd1⟩
  rcases (⟨_, rfl⟩ : ∃ d2a, d2a = pcap_checked_put_le32_typed d1 (wp + 8) 0) with ⟨d2a, hd2a⟩
  rcases (⟨_, rfl⟩ : ∃ d2, d2 = pcap_checked_put_le32_typed d2a (wp + 12) 0) with ⟨d2, hd2⟩
  rcases (⟨_, rfl⟩ : ∃ d3a, d3a = pcap_checked_put_le32_typed d2 (wp + 16) snaplen) with ⟨d3a, hd3a⟩
  rcases (⟨_, rfl⟩ : ∃ d3, d3 = pcap_checked_put_le32_typed d3a (wp + 20) linktype) with ⟨d3, hd3⟩
  rcases (⟨_, rfl⟩ : ∃ d4a, d4a = pcap_checked_put_le32_typed d3 (wp + 24) ts_sec) with ⟨d4a, hd4a⟩
  rcases (⟨_, rfl⟩ : ∃ d4, d4 = pcap_checked_put_le32_typed d4a (wp + 28) ts_usec) with ⟨d4, hd4⟩
  rcases (⟨_, rfl⟩ : ∃ d5a, d5a = pcap_checked_put_le32_typed d4 (wp + 32) pay_len) with ⟨d5a, hd5a⟩
  rcases (⟨_, rfl⟩ : ∃ d5, d5 = pcap_checked_put_le32_typed d5a (wp + 36) pay_len) with ⟨d5, hd5⟩
  rcases (⟨_, rfl⟩ : ∃ buf, buf = pcap_checked_copy_span_loop_typed d5 (wp + 40) payload pay_off 0 pay_len hp0) with ⟨buf, hbuf⟩
  have hout_eq : pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
      payload pay_off pay_len dst wp = buf := by
    unfold pcap_checked_pcap_encode_classic_into_typed
    simp only [show ¬ (pay_len < 0) by omega, hchk, decide_eq_true_eq,
               show ¬ (40 + pay_len < 40) by omega, ↓reduceDIte]
    rw [hbuf, hd5, hd5a, hd4, hd4a, hd3, hd3a, hd2, hd2a, hd1, hd1a, hd0]
  rw [hout_eq]
  have hlen_d0 : aU8VecLenTyped d0 = aU8VecLenTyped dst := by rw [hd0]; exact put_le32_len _ _ _
  have hlen_d1a : aU8VecLenTyped d1a = aU8VecLenTyped dst := by rw [hd1a, put_le16_len, hlen_d0]
  have hlen_d1 : aU8VecLenTyped d1 = aU8VecLenTyped dst := by rw [hd1, put_le16_len, hlen_d1a]
  have hlen_d2a : aU8VecLenTyped d2a = aU8VecLenTyped dst := by rw [hd2a, put_le32_len, hlen_d1]
  have hlen_d2 : aU8VecLenTyped d2 = aU8VecLenTyped dst := by rw [hd2, put_le32_len, hlen_d2a]
  have hlen_d3a : aU8VecLenTyped d3a = aU8VecLenTyped dst := by rw [hd3a, put_le32_len, hlen_d2]
  have hlen_d3 : aU8VecLenTyped d3 = aU8VecLenTyped dst := by rw [hd3, put_le32_len, hlen_d3a]
  have hlen_d4a : aU8VecLenTyped d4a = aU8VecLenTyped dst := by rw [hd4a, put_le32_len, hlen_d3]
  have hlen_d4 : aU8VecLenTyped d4 = aU8VecLenTyped dst := by rw [hd4, put_le32_len, hlen_d4a]
  have hlen_d5a : aU8VecLenTyped d5a = aU8VecLenTyped dst := by rw [hd5a, put_le32_len, hlen_d4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pcap_checked_get_u32_typed pcap_checked_get_le32_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le32_bytes d3a (wp + 20) linktype (by omega) (by rw [hlen_d3a]; omega) hl0 hl1
    have hr : ∀ k : Int, 0 ≤ k → k < 4 →
        pcap_checked_get_u8_typed buf (wp + 20 + k) = pcap_checked_get_u8_typed d3 (wp + 20 + k) := by
      intro k hk0 hk4
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega), hd5a, get_u8_put_le32_out _ _ _ _ (by omega),
          hd4, get_u8_put_le32_out _ _ _ _ (by omega), hd4a, get_u8_put_le32_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    rw [h0, hr 1 (by omega) (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) (by omega),
        hd3, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact u32_bytes_reconstruct linktype hl0 hl1
  · unfold pcap_checked_get_u32_typed pcap_checked_get_le32_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le32_bytes d4a (wp + 28) ts_usec (by omega) (by rw [hlen_d4a]; omega) hu0 (by omega)
    have hr : ∀ k : Int, 0 ≤ k → k < 4 →
        pcap_checked_get_u8_typed buf (wp + 28 + k) = pcap_checked_get_u8_typed d4 (wp + 28 + k) := by
      intro k hk0 hk4
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega), hd5a, get_u8_put_le32_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    simp only [show wp + 24 + 4 = wp + 28 by omega]
    rw [h0, hr 1 (by omega) (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) (by omega),
        hd4, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact u32_bytes_reconstruct ts_usec hu0 (by omega)
  · unfold pcap_checked_get_u32_typed pcap_checked_get_le32_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le32_bytes d4 (wp + 32) pay_len (by omega) (by rw [hlen_d4]; omega) hp0 (by omega)
    have hr : ∀ k : Int, 0 ≤ k → k < 4 →
        pcap_checked_get_u8_typed buf (wp + 32 + k) = pcap_checked_get_u8_typed d5a (wp + 32 + k) := by
      intro k hk0 hk4
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega),
          hd5, get_u8_put_le32_out _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    simp only [show wp + 24 + 8 = wp + 32 by omega]
    rw [h0, hr 1 (by omega) (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) (by omega),
        hd5a, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact u32_bytes_reconstruct pay_len hp0 (by omega)
  · unfold pcap_checked_get_u32_typed pcap_checked_get_le32_typed
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have hb := get_u8_put_le32_bytes d5a (wp + 36) pay_len (by omega) (by rw [hlen_d5a]; omega) hp0 (by omega)
    have hr : ∀ k : Int, 0 ≤ k → k < 4 →
        pcap_checked_get_u8_typed buf (wp + 36 + k) = pcap_checked_get_u8_typed d5 (wp + 36 + k) := by
      intro k hk0 hk4
      rw [hbuf, get_u8_copy_span_out _ _ _ _ _ _ _ _ (by omega)]
    have h0 := hr 0 (by omega) (by omega); simp only [Int.add_zero] at h0
    simp only [show wp + 24 + 12 = wp + 36 by omega]
    rw [h0, hr 1 (by omega) (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) (by omega),
        hd5, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact u32_bytes_reconstruct pay_len hp0 (by omega)

/-- 23. Canonical classic libpcap 2.4 LE encoder -> validator round-trip: for ANY valid
    parameters, payload, destination buffer `dst` at offset `wp`, and metadata vector
    `mt` (`len >= 10`), validating the encoded slice `[wp .. wp + 40 + pay_len)` with
    `pcap-validate-into` SUCCEEDS and writes exact values into ALL 10 metadata slots:
    `[0]=wp+40+pay_len`, `[1]=1` (classic-us), `[2]=0` (LE), `[3]=linktype`,
    `[4]=snaplen`, `[5]=1`, `[6]=pay_len`, `[7]=0`, `[8]=0`, `[9]=0`. -/
theorem pcap_encode_classic_roundtrip_universal
    (linktype snaplen ts_sec ts_usec : Int) (payload dst mt : List Int)
    (pay_off pay_len wp max_pkts max_snap : Int)
    (hm : 10 ≤ aI64VecLenTyped mt)
    (hl0 : 0 ≤ linktype) (hl1 : linktype ≤ 4294967295)
    (hs0 : 1 ≤ snaplen) (hs1 : snaplen ≤ 4294967295)
    (ht0 : 0 ≤ ts_sec) (ht1 : ts_sec ≤ 4294967295)
    (hu0 : 0 ≤ ts_usec) (hu1 : ts_usec < 1000000)
    (hp0 : 0 ≤ pay_len) (hp1 : pay_len ≤ snaplen)
    (hpo0 : 0 ≤ pay_off) (hpo1 : pay_off ≤ aU8VecLenTyped payload)
    (hplen : pay_len ≤ aU8VecLenTyped payload - pay_off)
    (hwp0 : 0 ≤ wp) (hcap : 40 + pay_len ≤ aU8VecLenTyped dst - wp)
    (hmp0 : 1 ≤ max_pkts) (hmp1 : max_pkts ≤ 1152921504606846975)
    (hms0 : snaplen ≤ max_snap) (hms1 : max_snap ≤ 1152921504606846975) :
    let out := pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
                 payload pay_off pay_len dst wp
    let res := pcap_checked_pcap_validate_into_typed out wp (40 + pay_len) 0 max_pkts max_snap mt
    pcap_checked_pcap_meta_rc_typed res = wp + 40 + pay_len ∧
    aI64VecRefTyped res 0 = wp + 40 + pay_len ∧
    aI64VecRefTyped res 1 = 1 ∧
    aI64VecRefTyped res 2 = 0 ∧
    aI64VecRefTyped res 3 = linktype ∧
    aI64VecRefTyped res 4 = snaplen ∧
    aI64VecRefTyped res 5 = 1 ∧
    aI64VecRefTyped res 6 = pay_len ∧
    aI64VecRefTyped res 7 = 0 ∧
    aI64VecRefTyped res 8 = 0 ∧
    aI64VecRefTyped res 9 = 0 := by
  dsimp only
  have hf1 := encode_classic_fields_1 linktype snaplen ts_sec ts_usec payload dst
    pay_off pay_len wp hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 hp0 hp1 hpo0 hpo1 hplen hwp0 hcap
  have hf2 := encode_classic_fields_2 linktype snaplen ts_sec ts_usec payload dst
    pay_off pay_len wp hl0 hl1 hs0 hs1 ht0 ht1 hu0 hu1 hp0 hp1 hpo0 hpo1 hplen hwp0 hcap
  rcases hf1 with ⟨hlen_out, h_magic, h_vmaj, h_vmin, h_snap⟩
  rcases hf2 with ⟨h_ltype, h_sub, h_incl, h_orig⟩
  generalize hbuf_eq : pcap_checked_pcap_encode_classic_into_typed linktype snaplen ts_sec ts_usec
    payload pay_off pay_len dst wp = buf at hlen_out h_magic h_vmaj h_vmin h_snap h_ltype h_sub h_incl h_orig ⊢
  clear hbuf_eq
  -- Evaluate pcap_validate_into -> validate_classic -> scan_classic_loop (1 step)
  have hspan : pcap_checked_check_span_typed (aU8VecLenTyped buf) wp (40 + pay_len) = true :=
    (check_span_iff _ _ _).mpr ⟨u8Len_nonneg buf, hwp0, by rw [hlen_out]; omega, by omega,
                                by rw [hlen_out]; omega⟩
  have hval_eq :
      pcap_checked_pcap_validate_into_typed buf wp (40 + pay_len) 0 max_pkts max_snap mt =
      pcap_checked_scan_classic_loop_typed buf (wp + 24) (wp + (40 + pay_len)) false 1 0 max_pkts
        snaplen 0 0
        (pcap_checked_meta_write_typed mt (wp + 24) 1 0 linktype snaplen 0 0 0 0 0)
        ((40 + pay_len) - 24) (by omega) := by
    unfold pcap_checked_pcap_validate_into_typed
    simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hspan,
               pcap_checked_pcap_flags_valid_p_typed, pcap_checked_max_fixnum_typed,
               show ¬ (max_pkts < 1) by omega, show ¬ (max_pkts > 1152921504606846975) by omega,
               show ¬ (max_snap < 1) by omega, decide_eq_true_eq,
               show ¬ (max_snap > 1152921504606846975) by omega,
               show ¬ (40 + pay_len < 24) by omega, h_magic,
               Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    unfold pcap_checked_validate_classic_typed
    simp only [show ¬ (40 + pay_len < 24) by omega, h_vmaj, h_vmin, h_snap, h_ltype,
               pcap_checked_flag_set_p_typed,
               show ¬ (snaplen = 0) by omega, show ¬ (snaplen > max_snap) by omega,
               Bool.false_eq_true, Bool.not_true, Bool.or_self, Bool.false_and,
               decide_true, decide_false, ↓reduceDIte]
    rfl
  rw [hval_eq]
  generalize hm0_eq : pcap_checked_meta_write_typed mt (wp + 24) 1 0 linktype snaplen 0 0 0 0 0 = m0
  have hm0_len : aI64VecLenTyped m0 = aI64VecLenTyped mt := by
    rw [← hm0_eq]; exact meta_write_len _ _ _ _ _ _ _ _ _ _ _
  have hm0_ge : 10 ≤ aI64VecLenTyped m0 := by rw [hm0_len]; exact hm
  have hm0_ref : ∀ i : Int, 0 ≤ i → i < 10 →
      aI64VecRefTyped m0 i =
      if i = 0 then wp + 24 else if i = 1 then 1 else if i = 2 then 0 else if i = 3 then linktype
      else if i = 4 then snaplen else if i = 5 then 0 else if i = 6 then 0 else if i = 7 then 0
      else if i = 8 then 0 else 0 :=
    fun i hi0 hi1 => by rw [← hm0_eq]; exact meta_write_ref mt hm _ _ _ _ _ _ _ _ _ _ i hi0 hi1
  have hg5 : pcap_checked_get_i64_typed m0 5 = 0 := by
    rw [get_i64_in_bounds m0 5 (by omega) (by omega), hm0_ref 5 (by omega) (by omega)]; rfl
  have hstep := pcap_step_classic_pkt_accept_slots_universal buf m0 (wp + 24) (wp + (40 + pay_len))
    false 1 0 max_pkts snaplen 0 0 hm0_ge (by omega) (by rw [h_incl]; omega)
    (by rw [hg5]; omega) (by rw [h_incl]; exact hp1) (by rw [h_incl, h_orig]; omega)
    (by rw [h_incl, h_orig]; omega) (by rw [h_sub]; simp only [↓reduceIte]; exact hu1)
    (by intro hf4; simp only [pcap_checked_flag_set_p_typed] at hf4; cases hf4)
  have hloop_eq :
      pcap_checked_scan_classic_loop_typed buf (wp + 24) (wp + (40 + pay_len)) false 1 0 max_pkts
        snaplen 0 0 m0 ((40 + pay_len) - 24) (by omega) =
      pcap_checked_put_i64_typed
        (pcap_checked_step_classic_pkt_typed buf (wp + 24) (wp + (40 + pay_len))
          false 1 0 max_pkts snaplen 0 0 m0)
        0 (wp + (40 + pay_len)) := by
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [show ¬ (wp + 24 ≥ wp + (40 + pay_len)) by omega,
               show ¬ ((40 + pay_len) - 24 ≤ 0) by omega, ↓reduceDIte]
    have hg0 : pcap_checked_get_i64_typed
        (pcap_checked_step_classic_pkt_typed buf (wp + 24) (wp + (40 + pay_len))
          false 1 0 max_pkts snaplen 0 0 m0) 0 = wp + 40 + pay_len := by
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [hstep.1, hm0_len]; omega), hstep.2.1, h_incl]
      omega
    simp only [hg0, show ¬ (wp + 40 + pay_len < 0) by omega, ↓reduceDIte]
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [show wp + 40 + pay_len ≥ wp + (40 + pay_len) by omega, ↓reduceDIte]
  rw [hloop_eq]
  clear hloop_eq
  generalize hm1_eq : pcap_checked_step_classic_pkt_typed buf (wp + 24) (wp + (40 + pay_len))
    false 1 0 max_pkts snaplen 0 0 m0 = m1 at hstep ⊢
  have hm1_len : aI64VecLenTyped m1 = aI64VecLenTyped mt := by rw [hstep.1, hm0_len]
  have hres_len : aI64VecLenTyped (pcap_checked_put_i64_typed m1 0 (wp + (40 + pay_len))) =
      aI64VecLenTyped mt := by rw [put_i64_len, hm1_len]
  have hres_0 : aI64VecRefTyped (pcap_checked_put_i64_typed m1 0 (wp + (40 + pay_len))) 0 =
      wp + 40 + pay_len := by
    rw [put_i64_ref_same m1 0 _ (by omega) (by rw [hm1_len]; omega)]; omega
  have hres_hi : ∀ j : Int, 1 ≤ j → j < 10 →
      aI64VecRefTyped (pcap_checked_put_i64_typed m1 0 (wp + (40 + pay_len))) j =
      aI64VecRefTyped m1 j :=
    fun j hj1 _ => put_i64_ref_ne m1 0 j _ (by omega) (by omega)
  refine ⟨?_, hres_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [meta_rc_in_bounds _ (by rw [hres_len]; exact hm), hres_0]
  · rw [hres_hi 1 (by omega) (by omega), hstep.2.2.2.2.2.2 1 (by omega), hm0_ref 1 (by omega) (by omega)]; rfl
  · rw [hres_hi 2 (by omega) (by omega), hstep.2.2.2.2.2.2 2 (by omega), hm0_ref 2 (by omega) (by omega)]; rfl
  · rw [hres_hi 3 (by omega) (by omega), hstep.2.2.2.2.2.2 3 (by omega), hm0_ref 3 (by omega) (by omega)]; rfl
  · rw [hres_hi 4 (by omega) (by omega), hstep.2.2.2.2.2.2 4 (by omega), hm0_ref 4 (by omega) (by omega)]; rfl
  · rw [hres_hi 5 (by omega) (by omega), hstep.2.2.1, hm0_ref 5 (by omega) (by omega)]; rfl
  · rw [hres_hi 6 (by omega) (by omega), hstep.2.2.2.1, h_incl, hm0_ref 6 (by omega) (by omega)]; omega
  · rw [hres_hi 7 (by omega) (by omega), hstep.2.2.2.2.2.2 7 (by omega), hm0_ref 7 (by omega) (by omega)]; rfl
  · rw [hres_hi 8 (by omega) (by omega), hstep.2.2.2.2.1, h_incl, h_orig, hm0_ref 8 (by omega) (by omega)]
    simp only [show ¬ (pay_len < pay_len) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · rw [hres_hi 9 (by omega) (by omega), hstep.2.2.2.2.2.1, h_incl, h_orig, hm0_ref 9 (by omega) (by omega)]
    simp only [show ¬ (pay_len < pay_len) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ## Section 4: Concrete End-to-End Witness Theorems (`Classical.choose` Buffers) -/

private def classicBeNsByte (k : Nat) : Int :=
  match k with
  -- Classic BE nanosecond header (24 bytes): magic 0xA1B23C4D, v2.4, snap=64, linktype=1
  | 0 => 0xA1 | 1 => 0xB2 | 2 => 0x3C | 3 => 0x4D
  | 4 => 0 | 5 => 2 | 6 => 0 | 7 => 4
  | 19 => 64 | 23 => 1
  -- Packet 1 [24..44): ts_sec=10, ts_nsec=500 (0x01F4), incl=4, orig=4, payload [0xDE,0xAD,0xBE,0xEF]
  | 27 => 10 | 30 => 1 | 31 => 244 | 35 => 4 | 39 => 4
  | 40 => 0xDE | 41 => 0xAD | 42 => 0xBE | 43 => 0xEF
  -- Packet 2 [44..64): ts_sec=10, ts_nsec=900 (0x0384), incl=4, orig=4, payload [0xCA,0xFE,0xBA,0xBE]
  | 47 => 10 | 50 => 3 | 51 => 132 | 55 => 4 | 59 => 4
  | 60 => 0xCA | 61 => 0xFE | 62 => 0xBA | 63 => 0xBE
  | _ => 0

private def classicBeNsRegressByte (k : Nat) : Int :=
  if k = 50 then 1 else if k = 51 then 144 else classicBeNsByte k

private noncomputable def witnessClassicBeNsBuf : List Int :=
  sparseBuf 64 classicBeNsByte

private noncomputable def witnessClassicBeNsRegressBuf : List Int :=
  sparseBuf 64 classicBeNsRegressByte

private theorem classicBeNsByte_range (k : Nat) :
    0 ≤ classicBeNsByte k ∧ classicBeNsByte k < 256 := by
  unfold classicBeNsByte; split <;> omega

private theorem classicBeNsRegressByte_range (k : Nat) :
    0 ≤ classicBeNsRegressByte k ∧ classicBeNsRegressByte k < 256 := by
  unfold classicBeNsRegressByte
  have h := classicBeNsByte_range k
  split
  · omega
  · split <;> omega

private theorem witnessClassic_get (j : Int) (hj0 : 0 ≤ j) (hj1 : j < 64) :
    pcap_checked_get_u8_typed witnessClassicBeNsBuf j = classicBeNsByte j.toNat :=
  sparseBuf_get 64 classicBeNsByte j hj0 hj1
    (classicBeNsByte_range j.toNat).1 (classicBeNsByte_range j.toNat).2

private theorem witnessClassic_be16 (p : Int) (hp0 : 0 ≤ p) (hp1 : p + 1 < 64) :
    pcap_checked_get_u16_typed witnessClassicBeNsBuf p true =
      classicBeNsByte p.toNat * 256 + classicBeNsByte (p + 1).toNat := by
  unfold pcap_checked_get_u16_typed pcap_checked_get_be16_typed
  simp only [↓reduceDIte, witnessClassic_get p hp0 (by omega),
             witnessClassic_get (p + 1) (by omega) (by omega)]

private theorem witnessClassic_be32 (p : Int) (hp0 : 0 ≤ p) (hp1 : p + 3 < 64) :
    pcap_checked_get_u32_typed witnessClassicBeNsBuf p true =
      (classicBeNsByte p.toNat * 16777216 + classicBeNsByte (p + 1).toNat * 65536) +
      (classicBeNsByte (p + 2).toNat * 256 + classicBeNsByte (p + 3).toNat) := by
  unfold pcap_checked_get_u32_typed pcap_checked_get_be32_typed
  simp only [↓reduceDIte, witnessClassic_get p hp0 (by omega),
             witnessClassic_get (p + 1) (by omega) (by omega),
             witnessClassic_get (p + 2) (by omega) (by omega),
             witnessClassic_get (p + 3) (by omega) (by omega)]

private theorem witnessClassicRegress_get (j : Int) (hj0 : 0 ≤ j) (hj1 : j < 64) :
    pcap_checked_get_u8_typed witnessClassicBeNsRegressBuf j = classicBeNsRegressByte j.toNat :=
  sparseBuf_get 64 classicBeNsRegressByte j hj0 hj1
    (classicBeNsRegressByte_range j.toNat).1 (classicBeNsRegressByte_range j.toNat).2

private theorem witnessClassicRegress_be32 (p : Int) (hp0 : 0 ≤ p) (hp1 : p + 3 < 64) :
    pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf p true =
      (classicBeNsRegressByte p.toNat * 16777216 + classicBeNsRegressByte (p + 1).toNat * 65536) +
      (classicBeNsRegressByte (p + 2).toNat * 256 + classicBeNsRegressByte (p + 3).toNat) := by
  unfold pcap_checked_get_u32_typed pcap_checked_get_be32_typed
  simp only [↓reduceDIte, witnessClassicRegress_get p hp0 (by omega),
             witnessClassicRegress_get (p + 1) (by omega) (by omega),
             witnessClassicRegress_get (p + 2) (by omega) (by omega),
             witnessClassicRegress_get (p + 3) (by omega) (by omega)]

/-- 24. End-to-end concrete witness (Classic libpcap 2.4 Big-Endian nanosecond, 2 packets,
    `Classical.choose` buffer + `dirtyMeta`): verifies ALL 10 metadata slots under
    `REQUIRE-ETHERNET | REQUIRE-MONOTONIC-TS | FORBID-TRUNCATED` (`flags = 14`),
    and verifies timestamp regression in packet 2 returns exact `-8`. -/
theorem pcap_classic_witness_be_ns_and_monotonic_end_to_end :
    let res := pcap_checked_pcap_validate_into_typed witnessClassicBeNsBuf 0 64 14 10 1024 dirtyMeta
    let reg := pcap_checked_pcap_validate_into_typed witnessClassicBeNsRegressBuf 0 64 14 10 1024 dirtyMeta
    pcap_checked_pcap_meta_rc_typed res = 64 ∧
    aI64VecRefTyped res 0 = 64 ∧
    aI64VecRefTyped res 1 = 2 ∧
    aI64VecRefTyped res 2 = 1 ∧
    aI64VecRefTyped res 3 = 1 ∧
    aI64VecRefTyped res 4 = 64 ∧
    aI64VecRefTyped res 5 = 2 ∧
    aI64VecRefTyped res 6 = 8 ∧
    aI64VecRefTyped res 7 = 0 ∧
    aI64VecRefTyped res 8 = 0 ∧
    aI64VecRefTyped res 9 = 192 ∧
    pcap_checked_pcap_meta_rc_typed reg = -8 := by
  dsimp only
  have hlen1 : aU8VecLenTyped witnessClassicBeNsBuf = 64 := sparseBuf_len 64 classicBeNsByte
  have hlen2 : aU8VecLenTyped witnessClassicBeNsRegressBuf = 64 := sparseBuf_len 64 classicBeNsRegressByte
  have hm : 10 ≤ aI64VecLenTyped dirtyMeta := by rw [dirtyMeta_len]; omega
  -- Helper field reads on witnessClassicBeNsBuf
  have hmag : pcap_checked_get_be32_typed witnessClassicBeNsBuf 0 = 2712812621 := by
    have h := witnessClassic_be32 0 (by omega) (by omega)
    unfold pcap_checked_get_u32_typed at h; simp only [↓reduceDIte] at h; rw [h]; decide
  have hvmaj : pcap_checked_get_u16_typed witnessClassicBeNsBuf (0 + 4) true = 2 := by
    rw [witnessClassic_be16 (0 + 4) (by omega) (by omega)]; decide
  have hvmin : pcap_checked_get_u16_typed witnessClassicBeNsBuf (0 + 6) true = 4 := by
    rw [witnessClassic_be16 (0 + 6) (by omega) (by omega)]; decide
  have hsnap : pcap_checked_get_u32_typed witnessClassicBeNsBuf (0 + 16) true = 64 := by
    rw [witnessClassic_be32 (0 + 16) (by omega) (by omega)]; decide
  have hltype : pcap_checked_get_u32_typed witnessClassicBeNsBuf (0 + 20) true = 1 := by
    rw [witnessClassic_be32 (0 + 20) (by omega) (by omega)]; decide
  have hp1_sec : pcap_checked_get_u32_typed witnessClassicBeNsBuf 24 true = 10 := by
    rw [witnessClassic_be32 24 (by omega) (by omega)]; decide
  have hp1_sub : pcap_checked_get_u32_typed witnessClassicBeNsBuf (24 + 4) true = 500 := by
    rw [witnessClassic_be32 (24 + 4) (by omega) (by omega)]; decide
  have hp1_inc : pcap_checked_get_u32_typed witnessClassicBeNsBuf (24 + 8) true = 4 := by
    rw [witnessClassic_be32 (24 + 8) (by omega) (by omega)]; decide
  have hp1_orig : pcap_checked_get_u32_typed witnessClassicBeNsBuf (24 + 12) true = 4 := by
    rw [witnessClassic_be32 (24 + 12) (by omega) (by omega)]; decide
  have hp2_sec : pcap_checked_get_u32_typed witnessClassicBeNsBuf 44 true = 10 := by
    rw [witnessClassic_be32 44 (by omega) (by omega)]; decide
  have hp2_sub : pcap_checked_get_u32_typed witnessClassicBeNsBuf (44 + 4) true = 900 := by
    rw [witnessClassic_be32 (44 + 4) (by omega) (by omega)]; decide
  have hp2_inc : pcap_checked_get_u32_typed witnessClassicBeNsBuf (44 + 8) true = 4 := by
    rw [witnessClassic_be32 (44 + 8) (by omega) (by omega)]; decide
  have hp2_orig : pcap_checked_get_u32_typed witnessClassicBeNsBuf (44 + 12) true = 4 := by
    rw [witnessClassic_be32 (44 + 12) (by omega) (by omega)]; decide
  -- Evaluate valid 2-packet classic BE ns stream
  have hval1 :
      pcap_checked_pcap_validate_into_typed witnessClassicBeNsBuf 0 64 14 10 1024 dirtyMeta =
      pcap_checked_scan_classic_loop_typed witnessClassicBeNsBuf 24 64 true 2 14 10 64 0 0
        (pcap_checked_meta_write_typed dirtyMeta 24 2 1 1 64 0 0 0 0 192) 40 (by omega) := by
    unfold pcap_checked_pcap_validate_into_typed pcap_checked_validate_classic_typed
    rw [dirtyMeta_len, hlen1]
    have hsp : pcap_checked_check_span_typed 64 0 64 = true := by decide
    have hfv : pcap_checked_pcap_flags_valid_p_typed 14 = true := by decide
    have hf2 : pcap_checked_flag_set_p_typed 14 2 = true := by decide
    simp only [hsp, hfv, hf2, pcap_checked_max_fixnum_typed,
               hmag, hvmaj, hvmin, hsnap, hltype,
               show aFxOrInt 64 128 = 192 by decide,
               show ¬ ((10 : Int) < 10) by omega, show ¬ ((10 : Int) < 1) by omega,
               show ¬ ((10 : Int) > 1152921504606846975) by omega,
               show ¬ ((1024 : Int) < 1) by omega, show ¬ ((1024 : Int) > 1152921504606846975) by omega,
               show ¬ ((64 : Int) < 24) by omega,
               show ¬ ((2712812621 : Int) = 3569595041) by omega,
               show ¬ ((2712812621 : Int) = 2712847316) by omega,
               show ¬ ((2712812621 : Int) = 1295823521) by omega,
               show ¬ ((64 : Int) = 0) by omega, show ¬ ((64 : Int) > 1024) by omega,
               decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.and_false,
               Bool.false_eq_true, ↓reduceDIte]
    rfl
  have hm0_ref : ∀ i : Int, 0 ≤ i → i < 10 →
      aI64VecRefTyped (pcap_checked_meta_write_typed dirtyMeta 24 2 1 1 64 0 0 0 0 192) i =
      if i = 0 then 24 else if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 1
      else if i = 4 then 64 else if i = 5 then 0 else if i = 6 then 0 else if i = 7 then 0
      else if i = 8 then 0 else 192 :=
    fun i hi0 hi1 => meta_write_ref dirtyMeta hm _ _ _ _ _ _ _ _ _ _ i hi0 hi1
  generalize hm0_eq : pcap_checked_meta_write_typed dirtyMeta 24 2 1 1 64 0 0 0 0 192 = m0 at hval1 hm0_ref
  have hm0_len : aI64VecLenTyped m0 = 10 := by
    rw [← hm0_eq, meta_write_len, dirtyMeta_len]
  have hs1 := pcap_step_classic_pkt_accept_slots_universal witnessClassicBeNsBuf m0 24 64 true 2 14 10 64 0 0
    (by rw [hm0_len]; omega) (by omega) (by rw [hp1_inc]; omega)
    (by rw [get_i64_in_bounds m0 5 (by omega) (by rw [hm0_len]; omega), hm0_ref 5 (by omega) (by omega)]; omega)
    (by rw [hp1_inc]; omega) (by rw [hp1_inc, hp1_orig]; omega) (by rw [hp1_inc, hp1_orig]; omega)
    (by rw [hp1_sub]; simp only [show ¬ ((2 : Int) = 1) by omega, ↓reduceIte]; omega)
    (by intro _ hp; rw [get_i64_in_bounds m0 5 (by omega) (by rw [hm0_len]; omega),
                        hm0_ref 5 (by omega) (by omega)] at hp; omega)
  generalize hm1_eq : pcap_checked_step_classic_pkt_typed witnessClassicBeNsBuf 24 64 true 2 14 10 64 0 0 m0 = m1 at hs1
  have hm1_len : aI64VecLenTyped m1 = 10 := by rw [hs1.1, hm0_len]
  have hm1_0 : aI64VecRefTyped m1 0 = 44 := by rw [hs1.2.1, hp1_inc]; omega
  have hm1_5 : aI64VecRefTyped m1 5 = 1 := by rw [hs1.2.2.1, hm0_ref 5 (by omega) (by omega)]; rfl
  have hm1_6 : aI64VecRefTyped m1 6 = 4 := by rw [hs1.2.2.2.1, hp1_inc, hm0_ref 6 (by omega) (by omega)]; rfl
  have hm1_8 : aI64VecRefTyped m1 8 = 0 := by
    rw [hs1.2.2.2.2.1, hp1_inc, hp1_orig, hm0_ref 8 (by omega) (by omega)]; rfl
  have hm1_9 : aI64VecRefTyped m1 9 = 192 := by
    rw [hs1.2.2.2.2.2.1, hp1_inc, hp1_orig, hm0_ref 9 (by omega) (by omega)]; rfl
  have hs2 := pcap_step_classic_pkt_accept_slots_universal witnessClassicBeNsBuf m1 44 64 true 2 14 10 64 10 500
    (by rw [hm1_len]; omega) (by omega) (by rw [hp2_inc]; omega)
    (by rw [get_i64_in_bounds m1 5 (by omega) (by rw [hm1_len]; omega), hm1_5]; omega)
    (by rw [hp2_inc]; omega) (by rw [hp2_inc, hp2_orig]; omega) (by rw [hp2_inc, hp2_orig]; omega)
    (by rw [hp2_sub]; simp only [show ¬ ((2 : Int) = 1) by omega, ↓reduceIte]; omega)
    (by intro _ _; rw [hp2_sec, hp2_sub]; right; omega)
  generalize hm2_eq : pcap_checked_step_classic_pkt_typed witnessClassicBeNsBuf 44 64 true 2 14 10 64 10 500 m1 = m2 at hs2
  have hm2_len : aI64VecLenTyped m2 = 10 := by rw [hs2.1, hm1_len]
  have hm2_0 : aI64VecRefTyped m2 0 = 64 := by rw [hs2.2.1, hp2_inc]; omega
  have hloop1 :
      pcap_checked_scan_classic_loop_typed witnessClassicBeNsBuf 24 64 true 2 14 10 64 0 0 m0 40 (by omega) =
      pcap_checked_put_i64_typed m2 0 64 := by
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [show ¬ ((24 : Int) ≥ 64) by omega, show ¬ ((40 : Int) ≤ 0) by omega, ↓reduceDIte]
    rw [hm1_eq, get_i64_in_bounds m1 0 (by omega) (by rw [hm1_len]; omega), hm1_0]
    simp only [show ¬ ((44 : Int) < 0) by omega, hp1_sec, hp1_sub, ↓reduceDIte]
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [show ¬ ((44 : Int) ≥ 64) by omega, show ¬ ((40 - 1 : Int) ≤ 0) by omega, ↓reduceDIte]
    rw [hm2_eq, get_i64_in_bounds m2 0 (by omega) (by rw [hm2_len]; omega), hm2_0]
    simp only [show ¬ ((64 : Int) < 0) by omega, ↓reduceDIte]
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [show (64 : Int) ≥ 64 by omega, ↓reduceDIte]
  -- Evaluate timestamp-regression witness (-8)
  have hreg_eq : ∀ j : Int, 0 ≤ j → j < 48 →
      pcap_checked_get_u8_typed witnessClassicBeNsRegressBuf j =
      pcap_checked_get_u8_typed witnessClassicBeNsBuf j := by
    intro j hj0 hj1
    rw [witnessClassicRegress_get j hj0 (by omega), witnessClassic_get j hj0 (by omega)]
    unfold classicBeNsRegressByte
    simp only [show j.toNat ≠ 50 by omega, show j.toNat ≠ 51 by omega, ↓reduceIte]
  have hreg_val :
      pcap_checked_pcap_meta_rc_typed
        (pcap_checked_pcap_validate_into_typed witnessClassicBeNsRegressBuf 0 64 14 10 1024 dirtyMeta) = -8 := by
    have hrmag : pcap_checked_get_be32_typed witnessClassicBeNsRegressBuf 0 = 2712812621 := by
      have h := witnessClassicRegress_be32 0 (by omega) (by omega)
      unfold pcap_checked_get_u32_typed at h; simp only [↓reduceDIte] at h; rw [h]; decide
    have hrvmaj : pcap_checked_get_u16_typed witnessClassicBeNsRegressBuf (0 + 4) true = 2 := by
      unfold pcap_checked_get_u16_typed pcap_checked_get_be16_typed
      simp only [↓reduceDIte, hreg_eq (0 + 4) (by omega) (by omega), hreg_eq (0 + 4 + 1) (by omega) (by omega)]
      exact hvmaj
    have hrvmin : pcap_checked_get_u16_typed witnessClassicBeNsRegressBuf (0 + 6) true = 4 := by
      unfold pcap_checked_get_u16_typed pcap_checked_get_be16_typed
      simp only [↓reduceDIte, hreg_eq (0 + 6) (by omega) (by omega), hreg_eq (0 + 6 + 1) (by omega) (by omega)]
      exact hvmin
    have hrsnap : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (0 + 16) true = 64 := by
      rw [witnessClassicRegress_be32 (0 + 16) (by omega) (by omega)]; decide
    have hrltype : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (0 + 20) true = 1 := by
      rw [witnessClassicRegress_be32 (0 + 20) (by omega) (by omega)]; decide
    have hrp1_sec : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf 24 true = 10 := by
      rw [witnessClassicRegress_be32 24 (by omega) (by omega)]; decide
    have hrp1_sub : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (24 + 4) true = 500 := by
      rw [witnessClassicRegress_be32 (24 + 4) (by omega) (by omega)]; decide
    have hrp1_inc : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (24 + 8) true = 4 := by
      rw [witnessClassicRegress_be32 (24 + 8) (by omega) (by omega)]; decide
    have hrp1_orig : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (24 + 12) true = 4 := by
      rw [witnessClassicRegress_be32 (24 + 12) (by omega) (by omega)]; decide
    have hrp2_sec : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf 44 true = 10 := by
      rw [witnessClassicRegress_be32 44 (by omega) (by omega)]; decide
    have hrp2_sub : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (44 + 4) true = 400 := by
      rw [witnessClassicRegress_be32 (44 + 4) (by omega) (by omega)]; decide
    have hrp2_inc : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (44 + 8) true = 4 := by
      rw [witnessClassicRegress_be32 (44 + 8) (by omega) (by omega)]; decide
    have hrp2_orig : pcap_checked_get_u32_typed witnessClassicBeNsRegressBuf (44 + 12) true = 4 := by
      rw [witnessClassicRegress_be32 (44 + 12) (by omega) (by omega)]; decide
    have hv :
        pcap_checked_pcap_validate_into_typed witnessClassicBeNsRegressBuf 0 64 14 10 1024 dirtyMeta =
        pcap_checked_scan_classic_loop_typed witnessClassicBeNsRegressBuf 24 64 true 2 14 10 64 0 0 m0 40 (by omega) := by
      unfold pcap_checked_pcap_validate_into_typed pcap_checked_validate_classic_typed
      rw [dirtyMeta_len, hlen2, ← hm0_eq]
      have hsp : pcap_checked_check_span_typed 64 0 64 = true := by decide
      have hfv : pcap_checked_pcap_flags_valid_p_typed 14 = true := by decide
      have hf2 : pcap_checked_flag_set_p_typed 14 2 = true := by decide
      simp only [hsp, hfv, hf2, pcap_checked_max_fixnum_typed,
                 hrmag, hrvmaj, hrvmin, hrsnap, hrltype, show aFxOrInt 64 128 = 192 by decide,
                 show ¬ ((10 : Int) < 10) by omega, show ¬ ((10 : Int) < 1) by omega,
                 show ¬ ((10 : Int) > 1152921504606846975) by omega,
                 show ¬ ((1024 : Int) < 1) by omega, show ¬ ((1024 : Int) > 1152921504606846975) by omega,
                 show ¬ ((64 : Int) < 24) by omega,
                 show ¬ ((2712812621 : Int) = 3569595041) by omega,
                 show ¬ ((2712812621 : Int) = 2712847316) by omega,
                 show ¬ ((2712812621 : Int) = 1295823521) by omega,
                 show ¬ ((64 : Int) = 0) by omega, show ¬ ((64 : Int) > 1024) by omega,
                 decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.and_false,
                 Bool.false_eq_true, ↓reduceDIte]
      rfl
    rw [hv, pcap_checked_scan_classic_loop_typed]
    simp only [show ¬ ((24 : Int) ≥ 64) by omega, show ¬ ((40 : Int) ≤ 0) by omega, ↓reduceDIte]
    have hrm1 : pcap_checked_step_classic_pkt_typed witnessClassicBeNsRegressBuf 24 64 true 2 14 10 64 0 0 m0 = m1 := by
      rw [← hm1_eq]
      unfold pcap_checked_step_classic_pkt_typed
      simp only [hp1_sec, hp1_sub, hp1_inc, hp1_orig, hrp1_sec, hrp1_sub, hrp1_inc, hrp1_orig]
    rw [hrm1, get_i64_in_bounds m1 0 (by omega) (by rw [hm1_len]; omega), hm1_0]
    simp only [show ¬ ((44 : Int) < 0) by omega, hrp1_sec, hrp1_sub, ↓reduceDIte]
    rw [pcap_checked_scan_classic_loop_typed]
    simp only [show ¬ ((44 : Int) ≥ 64) by omega, show ¬ ((40 - 1 : Int) ≤ 0) by omega, ↓reduceDIte]
    have hrm2_rc := (pcap_step_classic_pkt_timestamp_guards_universal witnessClassicBeNsRegressBuf m1
      44 64 true 2 14 10 64 10 500 (by rw [hm1_len]; omega) (by omega)
      (by rw [hrp2_inc]; omega)
      (by rw [get_i64_in_bounds m1 5 (by omega) (by rw [hm1_len]; omega), hm1_5]; omega)
      (by rw [hrp2_inc]; omega) (by rw [hrp2_inc, hrp2_orig]; omega)
      (by rw [hrp2_inc, hrp2_orig]; omega)).2
      (by rw [hrp2_sub]; simp only [show ¬ ((2 : Int) = 1) by omega, ↓reduceIte]; omega)
      (by decide)
      (by rw [get_i64_in_bounds m1 5 (by omega) (by rw [hm1_len]; omega), hm1_5]; omega)
      (by rw [hrp2_sec, hrp2_sub]; right; omega)
    have hrm2_len : aI64VecLenTyped
        (pcap_checked_step_classic_pkt_typed witnessClassicBeNsRegressBuf 44 64 true 2 14 10 64 10 500 m1) = 10 := by
      rw [step_classic_pkt_len, hm1_len]
    have hrm2_0 : pcap_checked_get_i64_typed
        (pcap_checked_step_classic_pkt_typed witnessClassicBeNsRegressBuf 44 64 true 2 14 10 64 10 500 m1) 0 = -8 := by
      rw [get_i64_in_bounds _ 0 (by omega) (by rw [hrm2_len]; omega)]
      rw [meta_rc_in_bounds _ (by rw [hrm2_len]; omega)] at hrm2_rc
      exact hrm2_rc
    simp only [hrm2_0, show ((-8 : Int) < 0) by omega, ↓reduceDIte]
    exact hrm2_rc
  -- Assemble all 12 conjuncts
  rw [hval1, hloop1]
  have hres_len : aI64VecLenTyped (pcap_checked_put_i64_typed m2 0 64) = 10 := by
    rw [put_i64_len, hm2_len]
  have hres_0 : aI64VecRefTyped (pcap_checked_put_i64_typed m2 0 64) 0 = 64 :=
    put_i64_ref_same m2 0 64 (by omega) (by rw [hm2_len]; omega)
  have hres_hi : ∀ j : Int, 1 ≤ j → j < 10 →
      aI64VecRefTyped (pcap_checked_put_i64_typed m2 0 64) j = aI64VecRefTyped m2 j :=
    fun j hj1 _ => put_i64_ref_ne m2 0 j 64 (by omega) (by omega)
  refine ⟨?_, hres_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreg_val⟩
  · rw [meta_rc_in_bounds _ (by rw [hres_len]; omega), hres_0]
  · rw [hres_hi 1 (by omega) (by omega), hs2.2.2.2.2.2.2 1 (by omega),
        hs1.2.2.2.2.2.2 1 (by omega), hm0_ref 1 (by omega) (by omega)]; rfl
  · rw [hres_hi 2 (by omega) (by omega), hs2.2.2.2.2.2.2 2 (by omega),
        hs1.2.2.2.2.2.2 2 (by omega), hm0_ref 2 (by omega) (by omega)]; rfl
  · rw [hres_hi 3 (by omega) (by omega), hs2.2.2.2.2.2.2 3 (by omega),
        hs1.2.2.2.2.2.2 3 (by omega), hm0_ref 3 (by omega) (by omega)]; rfl
  · rw [hres_hi 4 (by omega) (by omega), hs2.2.2.2.2.2.2 4 (by omega),
        hs1.2.2.2.2.2.2 4 (by omega), hm0_ref 4 (by omega) (by omega)]; rfl
  · rw [hres_hi 5 (by omega) (by omega), hs2.2.2.1, hm1_5]; rfl
  · rw [hres_hi 6 (by omega) (by omega), hs2.2.2.2.1, hm1_6, hp2_inc]; rfl
  · rw [hres_hi 7 (by omega) (by omega), hs2.2.2.2.2.2.2 7 (by omega),
        hs1.2.2.2.2.2.2 7 (by omega), hm0_ref 7 (by omega) (by omega)]; rfl
  · rw [hres_hi 8 (by omega) (by omega), hs2.2.2.2.2.1, hp2_inc, hp2_orig, hm1_8]; rfl
  · rw [hres_hi 9 (by omega) (by omega), hs2.2.2.2.2.2.1, hp2_inc, hp2_orig, hm1_9]; rfl

private def pcapngLeStreamByte (k : Nat) : Int :=
  match k with
  -- SHB [0..32): bt=0x0A0D0D0A, blen=32, bom=0x1A2B3C4D (LE), v1.0, seclen=100, opt=(0,0), trail=32
  | 0 => 0x0A | 1 => 0x0D | 2 => 0x0D | 3 => 0x0A
  | 4 => 32 | 8 => 0x4D | 9 => 0x3C | 10 => 0x2B | 11 => 0x1A
  | 12 => 1 | 16 => 100 | 28 => 32
  -- IDB [32..52): bt=1, blen=20, linktype=1, resv=0, snap=64, trail=20
  | 32 => 1 | 36 => 20 | 40 => 1 | 44 => 64 | 48 => 20
  -- EPB [52..88): bt=6, blen=36, iid=0, ts=0, cap=4, orig=4, data=0, trail=36
  | 52 => 6 | 56 => 36 | 72 => 4 | 76 => 4 | 84 => 36
  -- SPB [88..108): bt=3, blen=20, orig=4, data=0, trail=20
  | 88 => 3 | 92 => 20 | 96 => 4 | 104 => 20
  -- ISB [108..132): bt=5, blen=24, iid=0, ts=0, trail=24
  | 108 => 5 | 112 => 24 | 128 => 24
  | _ => 0

private noncomputable def witnessPcapngLeBuf : List Int :=
  sparseBuf 136 pcapngLeStreamByte

private noncomputable def dirtyMetaNg : List Int :=
  sparseBuf 12 (fun _ => 777)

private theorem dirtyMetaNg_len : aI64VecLenTyped dirtyMetaNg = 12 := by
  unfold dirtyMetaNg aI64VecLenTyped
  have h := sparseBuf_len 12 (fun _ => 777)
  unfold aU8VecLenTyped at h; exact h

private theorem pcapngLeStreamByte_range (k : Nat) :
    0 ≤ pcapngLeStreamByte k ∧ pcapngLeStreamByte k < 256 := by
  unfold pcapngLeStreamByte; split <;> omega

private theorem witnessPcapng_get (j : Int) (hj0 : 0 ≤ j) (hj1 : j < 136) :
    pcap_checked_get_u8_typed witnessPcapngLeBuf j = pcapngLeStreamByte j.toNat :=
  sparseBuf_get 136 pcapngLeStreamByte j hj0 hj1
    (pcapngLeStreamByte_range j.toNat).1 (pcapngLeStreamByte_range j.toNat).2

private theorem witnessPcapng_u32 (p : Int) (hp0 : 0 ≤ p) (hp1 : p + 3 < 136) :
    pcap_checked_get_u32_typed witnessPcapngLeBuf p false =
      (pcapngLeStreamByte p.toNat + pcapngLeStreamByte (p + 1).toNat * 256) +
      (pcapngLeStreamByte (p + 2).toNat * 65536 + pcapngLeStreamByte (p + 3).toNat * 16777216) := by
  unfold pcap_checked_get_u32_typed pcap_checked_get_le32_typed
  simp only [Bool.false_eq_true, ↓reduceDIte,
             witnessPcapng_get p hp0 (by omega), witnessPcapng_get (p + 1) (by omega) (by omega),
             witnessPcapng_get (p + 2) (by omega) (by omega), witnessPcapng_get (p + 3) (by omega) (by omega)]

private theorem witnessPcapng_u16 (p : Int) (hp0 : 0 ≤ p) (hp1 : p + 1 < 136) :
    pcap_checked_get_u16_typed witnessPcapngLeBuf p false =
      pcapngLeStreamByte p.toNat + pcapngLeStreamByte (p + 1).toNat * 256 := by
  unfold pcap_checked_get_u16_typed pcap_checked_get_le16_typed
  simp only [Bool.false_eq_true, ↓reduceDIte,
             witnessPcapng_get p hp0 (by omega), witnessPcapng_get (p + 1) (by omega) (by omega)]

private theorem witnessPcapng_block_frames :
    (∀ lim : Int, 132 ≤ lim →
      pcap_checked_check_block_framing_typed witnessPcapngLeBuf 0 lim false = 32) ∧
    (∀ avail : Int, 100 ≤ avail →
      pcap_checked_parse_shb_sec_len_typed witnessPcapngLeBuf 0 false avail = 100) ∧
    pcap_checked_check_options_typed witnessPcapngLeBuf (0 + 24) (0 + (32 - 4)) false = 0 ∧
    pcap_checked_check_block_framing_typed witnessPcapngLeBuf 32 132 false = 20 ∧
    pcap_checked_check_idb_typed witnessPcapngLeBuf 32 20 false 11 1024 = 0 ∧
    pcap_checked_check_block_framing_typed witnessPcapngLeBuf 52 132 false = 36 ∧
    pcap_checked_check_epb_typed witnessPcapngLeBuf 52 36 false 11 10 1024 1 64 0 = 4 ∧
    pcap_checked_check_block_framing_typed witnessPcapngLeBuf 88 132 false = 20 ∧
    pcap_checked_check_spb_typed witnessPcapngLeBuf 88 20 false 11 10 1024 1 64 1 = 4 ∧
    pcap_checked_check_block_framing_typed witnessPcapngLeBuf 108 132 false = 24 ∧
    pcap_checked_check_isb_typed witnessPcapngLeBuf 108 24 false 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lim hlim
    rw [(pcapng_check_block_framing_universal witnessPcapngLeBuf 0 lim false).2.2 (by omega)
      (by rw [witnessPcapng_u32 (0 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (0 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (0 + 4) (by omega) (by omega)]; change (32 : Int) ≤ lim - 0; omega)
      (by rw [witnessPcapng_u32 (0 + 4) (by omega) (by omega)]
          change pcap_checked_get_u32_typed witnessPcapngLeBuf (0 + (32 - 4)) false = 32
          rw [witnessPcapng_u32 (0 + (32 - 4)) (by omega) (by omega)]; decide),
      witnessPcapng_u32 (0 + 4) (by omega) (by omega)]; decide
  · intro avail hav
    have hlo : pcap_checked_get_u32_typed witnessPcapngLeBuf (0 + 16) false = 100 := by
      rw [witnessPcapng_u32 (0 + 16) (by omega) (by omega)]; decide
    have hhi : pcap_checked_get_u32_typed witnessPcapngLeBuf (0 + 20) false = 0 := by
      rw [witnessPcapng_u32 (0 + 20) (by omega) (by omega)]; decide
    rw [(pcapng_parse_shb_sec_len_universal witnessPcapngLeBuf 0 false avail).2.2
      (by simp only [Bool.false_eq_true, ↓reduceIte, hhi, hlo]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte, hhi]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte, hhi, hlo]; decide)
      (by simp only [Bool.false_eq_true, ↓reduceIte, hhi, hlo]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, hhi, hlo]; rfl
  · have h := (pcapng_check_options_tlv_universal witnessPcapngLeBuf (0 + 24) (0 + (32 - 4)) false).2.2.2.1
      (by omega) (by omega) (by omega) (by rw [witnessPcapng_u16 (0 + 24) (by omega) (by omega)]; decide)
    rw [h, witnessPcapng_u16 (0 + 24 + 2) (by omega) (by omega)]; decide
  · rw [(pcapng_check_block_framing_universal witnessPcapngLeBuf 32 132 false).2.2 (by omega)
      (by rw [witnessPcapng_u32 (32 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (32 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (32 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (32 + 4) (by omega) (by omega)]
          change pcap_checked_get_u32_typed witnessPcapngLeBuf (32 + (20 - 4)) false = 20
          rw [witnessPcapng_u32 (32 + (20 - 4)) (by omega) (by omega)]; decide),
      witnessPcapng_u32 (32 + 4) (by omega) (by omega)]; decide
  · rw [(pcapng_check_idb_guards_universal witnessPcapngLeBuf 32 20 false 11 1024).2.2 (by omega)
      (by rw [witnessPcapng_u16 (32 + 10) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (32 + 12) (by omega) (by omega)]; decide)
      (Or.inr (by rw [witnessPcapng_u16 (32 + 8) (by omega) (by omega)]; decide))]
    exact (pcapng_check_options_tlv_universal witnessPcapngLeBuf (32 + 16) (32 + (20 - 4)) false).2.1 (by omega)
  · rw [(pcapng_check_block_framing_universal witnessPcapngLeBuf 52 132 false).2.2 (by omega)
      (by rw [witnessPcapng_u32 (52 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (52 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (52 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (52 + 4) (by omega) (by omega)]
          change pcap_checked_get_u32_typed witnessPcapngLeBuf (52 + (36 - 4)) false = 36
          rw [witnessPcapng_u32 (52 + (36 - 4)) (by omega) (by omega)]; decide),
      witnessPcapng_u32 (52 + 4) (by omega) (by omega)]; decide
  · have hiid : pcap_checked_get_u32_typed witnessPcapngLeBuf (52 + 8) false = 0 := by
      rw [witnessPcapng_u32 (52 + 8) (by omega) (by omega)]; decide
    have hcap : pcap_checked_get_u32_typed witnessPcapngLeBuf (52 + 20) false = 4 := by
      rw [witnessPcapng_u32 (52 + 20) (by omega) (by omega)]; decide
    have horig : pcap_checked_get_u32_typed witnessPcapngLeBuf (52 + 24) false = 4 := by
      rw [witnessPcapng_u32 (52 + 24) (by omega) (by omega)]; decide
    have h := (pcapng_check_epb_guards_universal witnessPcapngLeBuf 52 36 false 11 10 1024 1 64 0).2.2.2.2.2
      (by omega) (by rw [hiid]; omega) (by omega) (by omega) (by rw [hcap, horig]; omega)
      (by intro _; rw [hcap]; omega) (by rw [hcap]; omega) (by rw [hcap]; decide)
      (by rw [hcap, horig]; omega)
      (by rw [hcap]; exact (pcapng_check_isb_and_zero_pad4_universal witnessPcapngLeBuf 0 0 false 0 (52 + 28) 4).2.2.2.1 (by decide))
      (by rw [hcap]; change pcap_checked_check_options_typed witnessPcapngLeBuf (52 + 28 + 4) (52 + (36 - 4)) false = 0
          exact (pcapng_check_options_tlv_universal witnessPcapngLeBuf (52 + 28 + 4) (52 + (36 - 4)) false).2.1 (by omega))
    rw [h, hcap]
  · rw [(pcapng_check_block_framing_universal witnessPcapngLeBuf 88 132 false).2.2 (by omega)
      (by rw [witnessPcapng_u32 (88 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (88 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (88 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (88 + 4) (by omega) (by omega)]
          change pcap_checked_get_u32_typed witnessPcapngLeBuf (88 + (20 - 4)) false = 20
          rw [witnessPcapng_u32 (88 + (20 - 4)) (by omega) (by omega)]; decide),
      witnessPcapng_u32 (88 + 4) (by omega) (by omega)]; decide
  · have horig : pcap_checked_get_u32_typed witnessPcapngLeBuf (88 + 8) false = 4 := by
      rw [witnessPcapng_u32 (88 + 8) (by omega) (by omega)]; decide
    have h := (pcapng_check_spb_guards_universal witnessPcapngLeBuf 88 20 false 11 10 1024 1 64 1).2.2.2.2
      (by omega) (by omega) (by omega) (by rw [horig]; decide) (by rw [horig]; decide) (by omega)
      (by rw [horig]; omega)
      (by rw [horig]; change pcap_checked_zero_pad4_ok_p_typed witnessPcapngLeBuf (88 + 12) 4 = true
          exact (pcapng_check_isb_and_zero_pad4_universal witnessPcapngLeBuf 0 0 false 0 (88 + 12) 4).2.2.2.1 (by decide))
    rw [h, horig]; rfl
  · rw [(pcapng_check_block_framing_universal witnessPcapngLeBuf 108 132 false).2.2 (by omega)
      (by rw [witnessPcapng_u32 (108 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (108 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (108 + 4) (by omega) (by omega)]; decide)
      (by rw [witnessPcapng_u32 (108 + 4) (by omega) (by omega)]
          change pcap_checked_get_u32_typed witnessPcapngLeBuf (108 + (24 - 4)) false = 24
          rw [witnessPcapng_u32 (108 + (24 - 4)) (by omega) (by omega)]; decide),
      witnessPcapng_u32 (108 + 4) (by omega) (by omega)]; decide
  · have hiid : pcap_checked_get_u32_typed witnessPcapngLeBuf (108 + 8) false = 0 := by
      rw [witnessPcapng_u32 (108 + 8) (by omega) (by omega)]; decide
    rw [(pcapng_check_isb_and_zero_pad4_universal witnessPcapngLeBuf 108 24 false 1 0 0).2.2.1
      (by omega) (by omega) (by rw [hiid]; omega)]
    exact (pcapng_check_options_tlv_universal witnessPcapngLeBuf (108 + 20) (108 + (24 - 4)) false).2.1 (by omega)

/-- 25. End-to-end concrete PCAPNG 1.0 witness (`Classical.choose` buffer + `dirtyMetaNg`):
    validates SHB (bounded `section_length = 100` + end-of-options TLV), IDB (Ethernet,
    snap 64), EPB, SPB, and valid 24-byte ISB (`bt = 5`, `iid = 0`) under `flags = 11`
    (`ALLOW-PCAPNG | REQUIRE-ETHERNET | FORBID-TRUNCATED`), checking ALL 10 metadata slots
    (`[0]=132`, `[1]=3`, `[2]=0`, `[3]=1`, `[4]=64`, `[5]=2`, `[6]=8`, `[7]=1`, `[8]=0`, `[9]=62`),
    AND proves 4 trailing bytes (`slen = 136`) past bounded `section_length` returns `-11`. -/
theorem pcapng_witness_le_shb_idb_epb_spb_isb_end_to_end :
    let res := pcap_checked_pcap_validate_into_typed witnessPcapngLeBuf 0 132 11 10 1024 dirtyMetaNg
    let trail := pcap_checked_pcap_validate_into_typed witnessPcapngLeBuf 0 136 11 10 1024 dirtyMetaNg
    pcap_checked_pcap_meta_rc_typed res = 132 ∧
    aI64VecRefTyped res 0 = 132 ∧
    aI64VecRefTyped res 1 = 3 ∧
    aI64VecRefTyped res 2 = 0 ∧
    aI64VecRefTyped res 3 = 1 ∧
    aI64VecRefTyped res 4 = 64 ∧
    aI64VecRefTyped res 5 = 2 ∧
    aI64VecRefTyped res 6 = 8 ∧
    aI64VecRefTyped res 7 = 1 ∧
    aI64VecRefTyped res 8 = 0 ∧
    aI64VecRefTyped res 9 = 62 ∧
    pcap_checked_pcap_meta_rc_typed trail = -11 := by
  dsimp only
  have hlen : aU8VecLenTyped witnessPcapngLeBuf = 136 := sparseBuf_len 136 pcapngLeStreamByte
  have hm : 10 ≤ aI64VecLenTyped dirtyMetaNg := by rw [dirtyMetaNg_len]; omega
  rcases witnessPcapng_block_frames with
    ⟨hshb_fr, hshb_sec, hshb_opt, hidb_fr, hidb_ok, hepb_fr, hepb_ok, hspb_fr, hspb_ok, hisb_fr, hisb_ok⟩
  have hmag : pcap_checked_get_be32_typed witnessPcapngLeBuf 0 = 168627466 := by
    unfold pcap_checked_get_be32_typed
    simp only [witnessPcapng_get 0 (by omega) (by omega), witnessPcapng_get (0 + 1) (by omega) (by omega),
               witnessPcapng_get (0 + 2) (by omega) (by omega), witnessPcapng_get (0 + 3) (by omega) (by omega)]; decide
  have hbom : pcap_checked_get_be32_typed witnessPcapngLeBuf (0 + 8) = 1295788826 := by
    unfold pcap_checked_get_be32_typed
    simp only [witnessPcapng_get (0 + 8) (by omega) (by omega), witnessPcapng_get (0 + 8 + 1) (by omega) (by omega),
               witnessPcapng_get (0 + 8 + 2) (by omega) (by omega), witnessPcapng_get (0 + 8 + 3) (by omega) (by omega)]; decide
  have hv1 : pcap_checked_get_u16_typed witnessPcapngLeBuf (0 + 12) false = 1 := by
    rw [witnessPcapng_u16 (0 + 12) (by omega) (by omega)]; decide
  have hv0 : pcap_checked_get_u16_typed witnessPcapngLeBuf (0 + 14) false = 0 := by
    rw [witnessPcapng_u16 (0 + 14) (by omega) (by omega)]; decide
  -- Evaluate outer validate_into -> scan_pcapng_loop for both slen=132 and slen=136
  have hval_gen : ∀ slen : Int, (slen = 132 ∨ slen = 136) →
      pcap_checked_pcap_validate_into_typed witnessPcapngLeBuf 0 slen 11 10 1024 dirtyMetaNg =
      pcap_checked_scan_pcapng_loop_typed witnessPcapngLeBuf 32 132 slen false true 11 10 1024
        (pcap_checked_meta_write_typed dirtyMetaNg 32 3 0 0 0 0 0 0 0 32) 100 (by omega) := by
    intro slen hslen
    unfold pcap_checked_pcap_validate_into_typed pcap_checked_validate_pcapng_typed
           pcap_checked_validate_pcapng_body_typed
    rw [dirtyMetaNg_len, hlen]
    have hfv : pcap_checked_pcap_flags_valid_p_typed 11 = true := by decide
    have hf1 : pcap_checked_flag_set_p_typed 11 1 = true := by decide
    rcases hslen with rfl | rfl
    · have hsp : pcap_checked_check_span_typed 136 0 132 = true := by decide
      simp only [hsp, hfv, hf1, pcap_checked_max_fixnum_typed, hmag, hbom,
                 show decide ((1295788826 : Int) = 439041101) = false by decide,
                 hshb_fr (0 + 132) (by omega), hshb_sec (132 - 32) (by omega), hshb_opt, hv1, hv0,
                 show ¬ ((12 : Int) < 10) by omega, show ¬ ((10 : Int) < 1) by omega,
                 show ¬ ((10 : Int) > 1152921504606846975) by omega,
                 show ¬ ((1024 : Int) < 1) by omega, show ¬ ((1024 : Int) > 1152921504606846975) by omega,
                 show ¬ ((132 : Int) < 24) by omega, show ¬ ((132 : Int) < 28) by omega,
                 show ¬ ((168627466 : Int) = 3569595041) by omega,
                 show ¬ ((168627466 : Int) = 2712847316) by omega,
                 show ¬ ((168627466 : Int) = 1295823521) by omega,
                 show ¬ ((168627466 : Int) = 2712812621) by omega,
                 show ¬ ((32 : Int) < 0) by omega, show ¬ ((32 : Int) < 28) by omega,
                 show ¬ ((100 : Int) = -7) by omega, show ¬ ((0 : Int) < 0) by omega,
                 show ((100 : Int) ≥ 0) by omega, show ¬ ((0 + 32 + 100 - (0 + 32) : Int) < 0) by omega,
                 decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.true_or,
                 Bool.false_eq_true, ↓reduceDIte]
      rfl
    · have hsp : pcap_checked_check_span_typed 136 0 136 = true := by decide
      simp only [hsp, hfv, hf1, pcap_checked_max_fixnum_typed, hmag, hbom,
                 show decide ((1295788826 : Int) = 439041101) = false by decide,
                 hshb_fr (0 + 136) (by omega), hshb_sec (136 - 32) (by omega), hshb_opt, hv1, hv0,
                 show ¬ ((12 : Int) < 10) by omega, show ¬ ((10 : Int) < 1) by omega,
                 show ¬ ((10 : Int) > 1152921504606846975) by omega,
                 show ¬ ((1024 : Int) < 1) by omega, show ¬ ((1024 : Int) > 1152921504606846975) by omega,
                 show ¬ ((136 : Int) < 24) by omega, show ¬ ((136 : Int) < 28) by omega,
                 show ¬ ((168627466 : Int) = 3569595041) by omega,
                 show ¬ ((168627466 : Int) = 2712847316) by omega,
                 show ¬ ((168627466 : Int) = 1295823521) by omega,
                 show ¬ ((168627466 : Int) = 2712812621) by omega,
                 show ¬ ((32 : Int) < 0) by omega, show ¬ ((32 : Int) < 28) by omega,
                 show ¬ ((100 : Int) = -7) by omega, show ¬ ((0 : Int) < 0) by omega,
                 show ((100 : Int) ≥ 0) by omega, show ¬ ((0 + 32 + 100 - (0 + 32) : Int) < 0) by omega,
                 decide_true, decide_false, Bool.not_true, Bool.or_self, Bool.true_or,
                 Bool.false_eq_true, ↓reduceDIte]
      rfl
  -- Step through the 4 blocks in [32..132): IDB [32..52), EPB [52..88), SPB [88..108), ISB [108..132)
  have hm0_ref : ∀ i : Int, 0 ≤ i → i < 10 →
      aI64VecRefTyped (pcap_checked_meta_write_typed dirtyMetaNg 32 3 0 0 0 0 0 0 0 32) i =
      if i = 0 then 32 else if i = 1 then 3 else if i = 2 then 0 else if i = 3 then 0
      else if i = 4 then 0 else if i = 5 then 0 else if i = 6 then 0 else if i = 7 then 0
      else if i = 8 then 0 else 32 :=
    fun i hi0 hi1 => meta_write_ref dirtyMetaNg hm _ _ _ _ _ _ _ _ _ _ i hi0 hi1
  generalize hm0_eq : pcap_checked_meta_write_typed dirtyMetaNg 32 3 0 0 0 0 0 0 0 32 = m0 at hval_gen hm0_ref
  have hm0_len : aI64VecLenTyped m0 = 12 := by rw [← hm0_eq, meta_write_len, dirtyMetaNg_len]
  -- Block 1: IDB at 32 (blen = 20, stores snap 64 at slot 10)
  have hm1_eq :
      pcap_checked_step_pcapng_block_typed witnessPcapngLeBuf 32 132 false 11 10 1024 m0 =
      pcap_checked_put_i64_typed (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
        (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
          (pcap_checked_put_i64_typed m0 10 64) 0 52) 3 1) 4 64) 7 1) 9 34 := by
    unfold pcap_checked_step_pcapng_block_typed
    have hbt : pcap_checked_get_u32_typed witnessPcapngLeBuf 32 false = 1 := by
      rw [witnessPcapng_u32 32 (by omega) (by omega)]; decide
    have hlt : pcap_checked_get_u16_typed witnessPcapngLeBuf (32 + 8) false = 1 := by
      rw [witnessPcapng_u16 (32 + 8) (by omega) (by omega)]; decide
    have hsn : pcap_checked_get_u32_typed witnessPcapngLeBuf (32 + 12) false = 64 := by
      rw [witnessPcapng_u32 (32 + 12) (by omega) (by omega)]; decide
    have hr3 : aI64VecRefTyped m0 3 = 0 := by rw [hm0_ref 3 (by omega) (by omega)]; rfl
    have hr4 : aI64VecRefTyped m0 4 = 0 := by rw [hm0_ref 4 (by omega) (by omega)]; rfl
    have hr7 : aI64VecRefTyped m0 7 = 0 := by rw [hm0_ref 7 (by omega) (by omega)]; rfl
    have hr9 : aI64VecRefTyped m0 9 = 32 := by rw [hm0_ref 9 (by omega) (by omega)]; rfl
    simp only [hidb_fr, hbt, hidb_ok, hlt, hsn, hm0_len,
               get_i64_in_bounds m0 3 (by omega) (by rw [hm0_len]; omega),
               get_i64_in_bounds m0 4 (by omega) (by rw [hm0_len]; omega),
               get_i64_in_bounds m0 7 (by omega) (by rw [hm0_len]; omega),
               get_i64_in_bounds m0 9 (by omega) (by rw [hm0_len]; omega),
               hr3, hr4, hr7, hr9,
               show aFxOrInt 32 2 = 34 by decide,
               show ¬ ((20 : Int) < 0) by omega, show ¬ ((1 : Int) = 168627466) by omega,
               show ¬ ((1 : Int) = 2) by omega, show ¬ ((10 : Int) ≥ 12) by omega,
               show (10 + 0 : Int) = 10 by omega, show (32 + 20 : Int) = 52 by omega,
               show (0 + 1 : Int) = 1 by omega,
               show ¬ ((0 : Int) < 0) by omega, show ¬ ((64 : Int) = 0) by omega,
               show ((64 : Int) > 0) by omega, ↓reduceDIte]
  generalize hm1_def : pcap_checked_put_i64_typed (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
    (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
      (pcap_checked_put_i64_typed m0 10 64) 0 52) 3 1) 4 64) 7 1) 9 34 = m1 at hm1_eq
  have hm1_len : aI64VecLenTyped m1 = 12 := by rw [← hm1_def]; simp only [put_i64_len]; exact hm0_len
  have hm1_ref : ∀ i : Int, 0 ≤ i → i ≤ 10 →
      aI64VecRefTyped m1 i =
      if i = 0 then 52 else if i = 1 then 3 else if i = 2 then 0 else if i = 3 then 1
      else if i = 4 then 64 else if i = 5 then 0 else if i = 6 then 0 else if i = 7 then 1
      else if i = 8 then 0 else if i = 9 then 34 else 64 := by
    intro i hi0 hi1; rw [← hm1_def]
    have hc : i = 10 ∨ i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat (first | rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)]
                    | rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); rw [hm0_len]; omega)])
      (try rw [hm0_ref _ (by omega) (by omega)]); rfl
  -- Block 2: EPB at 52 (blen = 36, cap = 4, orig = 4, reads idb_snap = m1[10] = 64)
  have hm2_eq :
      pcap_checked_step_pcapng_block_typed witnessPcapngLeBuf 52 132 false 11 10 1024 m1 =
      pcap_checked_put_i64_typed (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
        (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed m1 0 88) 5 1) 6 4) 8 0) 9 38 := by
    unfold pcap_checked_step_pcapng_block_typed
    have hbt : pcap_checked_get_u32_typed witnessPcapngLeBuf 52 false = 6 := by
      rw [witnessPcapng_u32 52 (by omega) (by omega)]; decide
    have hiid : pcap_checked_get_u32_typed witnessPcapngLeBuf (52 + 8) false = 0 := by
      rw [witnessPcapng_u32 (52 + 8) (by omega) (by omega)]; decide
    have hor : pcap_checked_get_u32_typed witnessPcapngLeBuf (52 + 24) false = 4 := by
      rw [witnessPcapng_u32 (52 + 24) (by omega) (by omega)]; decide
    have hr5 : aI64VecRefTyped m1 5 = 0 := by rw [hm1_ref 5 (by omega) (by omega)]; rfl
    have hr6 : aI64VecRefTyped m1 6 = 0 := by rw [hm1_ref 6 (by omega) (by omega)]; rfl
    have hr7 : aI64VecRefTyped m1 7 = 1 := by rw [hm1_ref 7 (by omega) (by omega)]; rfl
    have hr8 : aI64VecRefTyped m1 8 = 0 := by rw [hm1_ref 8 (by omega) (by omega)]; rfl
    have hr9 : aI64VecRefTyped m1 9 = 34 := by rw [hm1_ref 9 (by omega) (by omega)]; rfl
    have hr10 : aI64VecRefTyped m1 10 = 64 := by rw [hm1_ref 10 (by omega) (by omega)]; rfl
    simp only [hepb_fr, hbt, hiid, hor,
               get_i64_in_bounds m1 5 (by omega) (by rw [hm1_len]; omega),
               get_i64_in_bounds m1 6 (by omega) (by rw [hm1_len]; omega),
               get_i64_in_bounds m1 7 (by omega) (by rw [hm1_len]; omega),
               get_i64_in_bounds m1 8 (by omega) (by rw [hm1_len]; omega),
               get_i64_in_bounds m1 9 (by omega) (by rw [hm1_len]; omega),
               get_i64_in_bounds m1 10 (by omega) (by rw [hm1_len]; omega),
               hr5, hr6, hr7, hr8, hr9, show (10 + 0 : Int) = 10 by omega, hr10,
               hepb_ok, show aFxOrInt 34 4 = 38 by decide,
               show ¬ ((36 : Int) < 0) by omega, show ¬ ((6 : Int) = 168627466) by omega,
               show ¬ ((6 : Int) = 2) by omega, show ¬ ((6 : Int) = 1) by omega,
               show ((0 : Int) < 1) by omega, show ¬ ((4 : Int) < 0) by omega,
               show ¬ ((4 : Int) < 4) by omega, decide_false, Bool.false_eq_true, ↓reduceDIte]
    rfl
  generalize hm2_def : pcap_checked_put_i64_typed (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
    (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed m1 0 88) 5 1) 6 4) 8 0) 9 38 = m2 at hm2_eq
  have hm2_len : aI64VecLenTyped m2 = 12 := by rw [← hm2_def]; simp only [put_i64_len]; exact hm1_len
  have hm2_ref : ∀ i : Int, 0 ≤ i → i ≤ 10 →
      aI64VecRefTyped m2 i =
      if i = 0 then 88 else if i = 1 then 3 else if i = 2 then 0 else if i = 3 then 1
      else if i = 4 then 64 else if i = 5 then 1 else if i = 6 then 4 else if i = 7 then 1
      else if i = 8 then 0 else if i = 9 then 38 else 64 := by
    intro i hi0 hi1; rw [← hm2_def]
    have hc : i = 10 ∨ i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat (first | rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)]
                    | rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); rw [hm1_len]; omega)])
      (try rw [hm1_ref _ (by omega) (by omega)]); rfl
  -- Block 3: SPB at 88 (blen = 20, orig = 4, reads idb0_snap = m2[10] = 64)
  have hm3_eq :
      pcap_checked_step_pcapng_block_typed witnessPcapngLeBuf 88 132 false 11 10 1024 m2 =
      pcap_checked_put_i64_typed (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
        (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed m2 0 108) 5 2) 6 8) 8 0) 9 46 := by
    unfold pcap_checked_step_pcapng_block_typed
    have hbt : pcap_checked_get_u32_typed witnessPcapngLeBuf 88 false = 3 := by
      rw [witnessPcapng_u32 88 (by omega) (by omega)]; decide
    have hor : pcap_checked_get_u32_typed witnessPcapngLeBuf (88 + 8) false = 4 := by
      rw [witnessPcapng_u32 (88 + 8) (by omega) (by omega)]; decide
    have hr5 : aI64VecRefTyped m2 5 = 1 := by rw [hm2_ref 5 (by omega) (by omega)]; rfl
    have hr6 : aI64VecRefTyped m2 6 = 4 := by rw [hm2_ref 6 (by omega) (by omega)]; rfl
    have hr7 : aI64VecRefTyped m2 7 = 1 := by rw [hm2_ref 7 (by omega) (by omega)]; rfl
    have hr8 : aI64VecRefTyped m2 8 = 0 := by rw [hm2_ref 8 (by omega) (by omega)]; rfl
    have hr9 : aI64VecRefTyped m2 9 = 38 := by rw [hm2_ref 9 (by omega) (by omega)]; rfl
    have hr10 : aI64VecRefTyped m2 10 = 64 := by rw [hm2_ref 10 (by omega) (by omega)]; rfl
    simp only [hspb_fr, hbt, hor,
               get_i64_in_bounds m2 5 (by omega) (by rw [hm2_len]; omega),
               get_i64_in_bounds m2 6 (by omega) (by rw [hm2_len]; omega),
               get_i64_in_bounds m2 7 (by omega) (by rw [hm2_len]; omega),
               get_i64_in_bounds m2 8 (by omega) (by rw [hm2_len]; omega),
               get_i64_in_bounds m2 9 (by omega) (by rw [hm2_len]; omega),
               get_i64_in_bounds m2 10 (by omega) (by rw [hm2_len]; omega),
               hr5, hr6, hr7, hr8, hr9, hr10,
               hspb_ok, show aFxOrInt 38 8 = 46 by decide,
               show ¬ ((20 : Int) < 0) by omega, show ¬ ((3 : Int) = 168627466) by omega,
               show ¬ ((3 : Int) = 2) by omega, show ¬ ((3 : Int) = 1) by omega,
               show ¬ ((3 : Int) = 6) by omega, show ((1 : Int) ≥ 1) by omega,
               show ¬ ((4 : Int) < 0) by omega, show ¬ ((4 : Int) < 4) by omega,
               decide_false, Bool.false_eq_true, ↓reduceDIte]
    rfl
  generalize hm3_def : pcap_checked_put_i64_typed (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed
    (pcap_checked_put_i64_typed (pcap_checked_put_i64_typed m2 0 108) 5 2) 6 8) 8 0) 9 46 = m3 at hm3_eq
  have hm3_len : aI64VecLenTyped m3 = 12 := by rw [← hm3_def]; simp only [put_i64_len]; exact hm2_len
  have hm3_ref : ∀ i : Int, 0 ≤ i → i ≤ 10 →
      aI64VecRefTyped m3 i =
      if i = 0 then 108 else if i = 1 then 3 else if i = 2 then 0 else if i = 3 then 1
      else if i = 4 then 64 else if i = 5 then 2 else if i = 6 then 8 else if i = 7 then 1
      else if i = 8 then 0 else if i = 9 then 46 else 64 := by
    intro i hi0 hi1; rw [← hm3_def]
    have hc : i = 10 ∨ i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat (first | rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)]
                    | rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); rw [hm2_len]; omega)])
      (try rw [hm2_ref _ (by omega) (by omega)]); rfl
  -- Block 4: ISB at 108 (bt = 5, blen = 24, iid = 0)
  have hm4_eq :
      pcap_checked_step_pcapng_block_typed witnessPcapngLeBuf 108 132 false 11 10 1024 m3 =
      pcap_checked_put_i64_typed (pcap_checked_put_i64_typed m3 0 132) 9 62 := by
    unfold pcap_checked_step_pcapng_block_typed
    have hbt : pcap_checked_get_u32_typed witnessPcapngLeBuf 108 false = 5 := by
      rw [witnessPcapng_u32 108 (by omega) (by omega)]; decide
    have hr7 : aI64VecRefTyped m3 7 = 1 := by rw [hm3_ref 7 (by omega) (by omega)]; rfl
    have hr9 : aI64VecRefTyped m3 9 = 46 := by rw [hm3_ref 9 (by omega) (by omega)]; rfl
    simp only [hisb_fr, hbt,
               get_i64_in_bounds m3 7 (by omega) (by rw [hm3_len]; omega),
               get_i64_in_bounds m3 9 (by omega) (by rw [hm3_len]; omega),
               hr7, hr9, hisb_ok,
               show aFxOrInt 46 16 = 62 by decide,
               show ¬ ((24 : Int) < 0) by omega, show ¬ ((5 : Int) = 168627466) by omega,
               show ¬ ((5 : Int) = 2) by omega, show ¬ ((5 : Int) = 1) by omega,
               show ¬ ((5 : Int) = 6) by omega, show ¬ ((5 : Int) = 3) by omega,
               show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]
    rfl
  generalize hm4_def : pcap_checked_put_i64_typed (pcap_checked_put_i64_typed m3 0 132) 9 62 = m4 at hm4_eq
  have hm4_len : aI64VecLenTyped m4 = 12 := by rw [← hm4_def]; simp only [put_i64_len]; exact hm3_len
  have hm4_ref : ∀ i : Int, 0 ≤ i → i < 10 →
      aI64VecRefTyped m4 i =
      if i = 0 then 132 else if i = 1 then 3 else if i = 2 then 0 else if i = 3 then 1
      else if i = 4 then 64 else if i = 5 then 2 else if i = 6 then 8 else if i = 7 then 1
      else if i = 8 then 0 else 62 := by
    intro i hi0 hi1; rw [← hm4_def]
    have hc : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat (first | rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)]
                    | rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); rw [hm3_len]; omega)])
      (try rw [hm3_ref _ (by omega) (by omega)]); rfl
  -- Unroll the 4 loop iterations once for any `end_v` (handles both 132 and 136!)
  have hloop_gen : ∀ end_v : Int,
      pcap_checked_scan_pcapng_loop_typed witnessPcapngLeBuf 32 132 end_v false true 11 10 1024 m0 100 (by omega) =
      pcap_checked_scan_pcapng_loop_typed witnessPcapngLeBuf 132 132 end_v false true 11 10 1024 m4 96 (by omega) := by
    intro end_v
    have hm1_0 : aI64VecRefTyped m1 0 = 52 := by rw [hm1_ref 0 (by omega) (by omega)]; rfl
    have hm2_0 : aI64VecRefTyped m2 0 = 88 := by rw [hm2_ref 0 (by omega) (by omega)]; rfl
    have hm3_0 : aI64VecRefTyped m3 0 = 108 := by rw [hm3_ref 0 (by omega) (by omega)]; rfl
    have hm4_0 : aI64VecRefTyped m4 0 = 132 := by rw [hm4_ref 0 (by omega) (by omega)]; rfl
    rw [pcap_checked_scan_pcapng_loop_typed]
    simp only [show ¬ ((32 : Int) ≥ 132) by omega, show ¬ ((100 : Int) ≤ 0) by omega, ↓reduceDIte,
               hm1_eq, get_i64_in_bounds m1 0 (by omega) (by rw [hm1_len]; omega),
               hm1_0, show ¬ ((52 : Int) < 0) by omega]
    rw [pcap_checked_scan_pcapng_loop_typed]
    simp only [show ¬ ((52 : Int) ≥ 132) by omega, show ¬ ((100 - 1 : Int) ≤ 0) by omega, ↓reduceDIte,
               hm2_eq, get_i64_in_bounds m2 0 (by omega) (by rw [hm2_len]; omega),
               hm2_0, show ¬ ((88 : Int) < 0) by omega]
    rw [pcap_checked_scan_pcapng_loop_typed]
    simp only [show ¬ ((88 : Int) ≥ 132) by omega, show ¬ ((100 - 1 - 1 : Int) ≤ 0) by omega, ↓reduceDIte,
               hm3_eq, get_i64_in_bounds m3 0 (by omega) (by rw [hm3_len]; omega),
               hm3_0, show ¬ ((108 : Int) < 0) by omega]
    rw [pcap_checked_scan_pcapng_loop_typed]
    simp only [show ¬ ((108 : Int) ≥ 132) by omega, show ¬ ((100 - 1 - 1 - 1 : Int) ≤ 0) by omega, ↓reduceDIte,
               hm4_eq, get_i64_in_bounds m4 0 (by omega) (by rw [hm4_len]; omega),
               hm4_0, show ¬ ((132 : Int) < 0) by omega]
    rfl
  -- Finish both slen = 132 (OK) and slen = 136 (-11 trailing bytes)
  rw [hval_gen 132 (Or.inl rfl), hval_gen 136 (Or.inr rfl), hloop_gen 132, hloop_gen 136]
  have h132 :
      pcap_checked_scan_pcapng_loop_typed witnessPcapngLeBuf 132 132 132 false true 11 10 1024 m4 96 (by omega) =
      pcap_checked_put_i64_typed m4 0 132 := by
    rw [pcap_checked_scan_pcapng_loop_typed]
    simp only [show (132 : Int) ≥ 132 by omega, Bool.true_and, decide_eq_true_eq,
               show ¬ ((132 : Int) < 132) by omega, ↓reduceDIte]
  have h136 :
      pcap_checked_pcap_meta_rc_typed
        (pcap_checked_scan_pcapng_loop_typed witnessPcapngLeBuf 132 132 136 false true 11 10 1024 m4 96 (by omega)) = -11 :=
    (pcapng_trailing_bytes_and_nested_shb_universal witnessPcapngLeBuf m4 132 132 136 false 11 10 1024 96
      (by omega) (by rw [hm4_len]; omega)).1 (by omega) (by omega) |>.1
  rw [h132]
  have hf_len : aI64VecLenTyped (pcap_checked_put_i64_typed m4 0 132) = 12 := by
    rw [put_i64_len, hm4_len]
  have hf_0 : aI64VecRefTyped (pcap_checked_put_i64_typed m4 0 132) 0 = 132 :=
    put_i64_ref_same m4 0 132 (by omega) (by rw [hm4_len]; omega)
  have hf_hi : ∀ j : Int, 1 ≤ j → j < 10 →
      aI64VecRefTyped (pcap_checked_put_i64_typed m4 0 132) j = aI64VecRefTyped m4 j :=
    fun j hj1 _ => put_i64_ref_ne m4 0 j 132 (by omega) (by omega)
  refine ⟨?_, hf_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h136⟩
  · rw [meta_rc_in_bounds _ (by rw [hf_len]; omega), hf_0]
  · rw [hf_hi 1 (by omega) (by omega), hm4_ref 1 (by omega) (by omega)]; rfl
  · rw [hf_hi 2 (by omega) (by omega), hm4_ref 2 (by omega) (by omega)]; rfl
  · rw [hf_hi 3 (by omega) (by omega), hm4_ref 3 (by omega) (by omega)]; rfl
  · rw [hf_hi 4 (by omega) (by omega), hm4_ref 4 (by omega) (by omega)]; rfl
  · rw [hf_hi 5 (by omega) (by omega), hm4_ref 5 (by omega) (by omega)]; rfl
  · rw [hf_hi 6 (by omega) (by omega), hm4_ref 6 (by omega) (by omega)]; rfl
  · rw [hf_hi 7 (by omega) (by omega), hm4_ref 7 (by omega) (by omega)]; rfl
  · rw [hf_hi 8 (by omega) (by omega), hm4_ref 8 (by omega) (by omega)]; rfl
  · rw [hf_hi 9 (by omega) (by omega), hm4_ref 9 (by omega) (by omega)]; rfl

#print axioms pcap_flags_and_constants_universal
#print axioms pcap_err_msg_complete_universal
#print axioms pcap_validate_short_meta_cleared_universal
#print axioms pcap_validate_bad_args_and_caps_universal
#print axioms pcap_validate_short_or_bad_magic_universal
#print axioms pcap_classic_header_version_and_snaplen_guards_universal
#print axioms pcap_step_classic_pkt_bounds_and_caps_universal
#print axioms pcap_step_classic_pkt_timestamp_guards_universal
#print axioms pcap_step_classic_pkt_accept_slots_universal
#print axioms pcap_scan_classic_loop_and_valid_iff_universal
#print axioms pcapng_check_options_tlv_universal
#print axioms pcapng_check_block_framing_universal
#print axioms pcapng_parse_shb_sec_len_universal
#print axioms pcapng_shb_entry_guards_universal
#print axioms pcapng_trailing_bytes_and_nested_shb_universal
#print axioms pcapng_check_idb_guards_universal
#print axioms pcapng_check_epb_guards_universal
#print axioms pcapng_check_spb_guards_universal
#print axioms pcapng_check_isb_and_zero_pad4_universal
#print axioms pcapng_step_block_dispatch_and_aux_universal
#print axioms pcap_validate_into_meta_len_preserved_universal
#print axioms pcap_encode_classic_size_and_check_universal
#print axioms pcap_encode_classic_into_fail_and_canary_universal
#print axioms pcap_encode_classic_roundtrip_universal
#print axioms pcap_classic_witness_be_ns_and_monotonic_end_to_end
#print axioms pcapng_witness_le_shb_idb_epb_spb_isb_end_to_end

end PcapCheckedProof
