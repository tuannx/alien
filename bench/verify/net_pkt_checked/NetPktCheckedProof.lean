-- @alien-proof: extracted
/-
  NetPktCheckedProof: Mechanically checked Lean 4.36.0 (Init-only, zero custom axioms,
  pure typed extraction) formal proofs for `lib/net_pkt_checked.aln` (Ethernet II +
  802.1Q/802.1ad VLAN + IPv4 RFC 791 + IPv6 RFC 8200 + TCP RFC 9293 / UDP RFC 768 /
  ICMPv4 / ICMPv6 anti-CVE wire packet validator and canonical Ethernet II + IPv4 +
  UDP encoder), extracted mechanically into `NetPktCheckedExtracted.lean`.
  Attribution: Clean-room checked-wire pattern inspired by `anthropics/rattle`
  (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0).
-/
import NetPktCheckedExtracted

namespace NetPktCheckedProof
open AlienPrelude NetPktCheckedExtracted
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Private Vector, Byte, Bitfield, Metadata & Sparse Witness Helpers -/

private theorem u8Wrap_of_bounds {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ 255) :
    aU8Wrap x = x := by
  unfold aU8Wrap
  have : Int.emod x 256 = x := Int.emod_eq_of_lt h0 (by omega)
  omega

private theorem u8Wrap_bounds (x : Int) : 0 ≤ aU8Wrap x ∧ aU8Wrap x ≤ 255 := by
  unfold aU8Wrap
  have h0 : 0 ≤ Int.emod x 256 := Int.emod_nonneg x (by omega)
  have h1 : Int.emod x 256 < 256 := Int.emod_lt_of_pos x (by omega)
  omega

private theorem u8Len_set (xs : List Int) (i v : Int) :
    aU8VecLenTyped (aU8VecSetTyped xs i v) = aU8VecLenTyped xs := by
  unfold aU8VecLenTyped aU8VecSetTyped; dsimp only; repeat (first | rfl | split | simp)

private theorem u8Ref_bounds (xs : List Int) (i : Int) :
    0 ≤ aU8VecRefTyped xs i ∧ aU8VecRefTyped xs i ≤ 255 := by
  unfold aU8VecRefTyped; dsimp only
  by_cases hr : (if i < 0 then i + Int.ofNat xs.length else i) < 0
  · simp only [hr, ↓reduceIte]; omega
  · simp only [hr, ↓reduceIte]; exact u8Wrap_bounds _

private theorem u8Ref_set_same (xs : List Int) (i v : Int)
    (hi0 : 0 ≤ i) (hi1 : i < aU8VecLenTyped xs) (hv0 : 0 ≤ v) (hv1 : v ≤ 255) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) i = v := by
  rw [show aU8VecLenTyped xs = (xs.length : Int) from Int.ofNat_eq_natCast _] at hi1
  unfold aU8VecRefTyped aU8VecSetTyped
  have hlt : i.toNat < xs.length := by omega
  simp only [show ¬ (i < 0) by omega, ↓reduceIte, List.getElem?_set_self hlt, Option.getD_some,
             u8Wrap_of_bounds hv0 hv1]

private theorem u8Ref_set_ne (xs : List Int) (i j v : Int)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hne : j ≠ i) :
    aU8VecRefTyped (aU8VecSetTyped xs i v) j = aU8VecRefTyped xs j := by
  unfold aU8VecRefTyped aU8VecSetTyped
  simp only [show ¬ (i < 0) by omega, show ¬ (j < 0) by omega, ↓reduceIte,
             List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]

private theorem get_u8_bounds (buf : List Int) (i : Int) :
    0 ≤ net_pkt_checked_get_u8_typed buf i ∧ net_pkt_checked_get_u8_typed buf i ≤ 255 := by
  unfold net_pkt_checked_get_u8_typed; split
  · exact u8Ref_bounds buf i
  · omega

private theorem get_u8_in_bounds (buf : List Int) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < aU8VecLenTyped buf) :
    net_pkt_checked_get_u8_typed buf i = aU8VecRefTyped buf i := by
  unfold net_pkt_checked_get_u8_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aU8VecLenTyped buf))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem get_u8_oob (buf : List Int) (i : Int)
    (h : i < 0 ∨ aU8VecLenTyped buf ≤ i) :
    net_pkt_checked_get_u8_typed buf i = 0 := by
  unfold net_pkt_checked_get_u8_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aU8VecLenTyped buf))) = false by
               cases h <;> simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] <;> omega,
             Bool.false_eq_true, ↓reduceDIte]

private theorem put_u8_len (dst : List Int) (wp b : Int) :
    aU8VecLenTyped (net_pkt_checked_put_u8_typed dst wp b) = aU8VecLenTyped dst := by
  unfold net_pkt_checked_put_u8_typed; split
  · exact u8Len_set dst wp b
  · rfl

private theorem put_u8_get_same (dst : List Int) (wp b : Int)
    (h0 : 0 ≤ wp) (h1 : wp < aU8VecLenTyped dst) (hb0 : 0 ≤ b) (hb1 : b ≤ 255) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_put_u8_typed dst wp b) wp = b := by
  rw [get_u8_in_bounds _ wp h0 (by rw [put_u8_len]; exact h1)]
  unfold net_pkt_checked_put_u8_typed
  simp only [show ((((decide (wp ≥ 0)) && (decide (wp < aU8VecLenTyped dst))) &&
                    (decide (b ≥ 0))) && (decide (b ≤ 255))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact u8Ref_set_same dst wp b h0 h1 hb0 hb1

private theorem put_u8_get_ne (dst : List Int) (wp j b : Int) (hne : j ≠ wp) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_put_u8_typed dst wp b) j =
      net_pkt_checked_get_u8_typed dst j := by
  by_cases hj : 0 ≤ j ∧ j < aU8VecLenTyped dst
  · rw [get_u8_in_bounds _ j hj.1 (by rw [put_u8_len]; exact hj.2),
        get_u8_in_bounds _ j hj.1 hj.2]
    unfold net_pkt_checked_put_u8_typed; split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact u8Ref_set_ne dst wp j b (by omega) hj.1 hne
    · rfl
  · rw [get_u8_oob _ j (by rw [put_u8_len]; omega), get_u8_oob _ j (by omega)]

private theorem get_be16_bounds (buf : List Int) (p : Int) :
    0 ≤ net_pkt_checked_get_be16_typed buf p ∧ net_pkt_checked_get_be16_typed buf p ≤ 65535 := by
  unfold net_pkt_checked_get_be16_typed
  have h0 := get_u8_bounds buf p
  have h1 := get_u8_bounds buf (p + 1)
  omega

private theorem fxWrap_of_nonneg {x : Int} (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxWrap x = x := by
  unfold aFxWrap aFxHalf aFxModVal at *
  have hmod : Int.emod x 2305843009213693952 = x := Int.emod_eq_of_lt h0 (by omega)
  simp only [hmod]
  split <;> omega

private theorem two_pow_nat_eq (k : Nat) : (2 : Int) ^ k = Int.ofNat (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl

private theorem two_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  rw [two_pow_nat_eq]
  have h : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [Int.ofNat_eq_natCast]; omega

private theorem fxShr_nonneg {x : Int} {k : Nat} (h0 : 0 ≤ x) (h1 : x < aFxHalf) (hk : k < 64) :
    aFxShrInt x (Int.ofNat k) = x / ((2 : Int) ^ k) := by
  unfold aFxShrInt
  have hk_cast : Int.ofNat k = (k : Int) := Int.ofNat_eq_natCast k
  have hkw : aFxWrap (Int.ofNat k) = Int.ofNat k :=
    fxWrap_of_nonneg (by rw [hk_cast]; omega) (by unfold aFxHalf; rw [hk_cast]; omega)
  have hmod : (Int.emod (Int.ofNat k) 64).toNat = k := by
    have : Int.emod (Int.ofNat k) 64 = Int.ofNat k :=
      Int.emod_eq_of_lt (by rw [hk_cast]; omega) (by rw [hk_cast]; omega)
    rw [this]; rfl
  simp only [hkw, hmod, fxWrap_of_nonneg h0 h1]
  have hpos : (0 : Int) < (2 : Int) ^ k := two_pow_pos k
  have hfdiv : Int.fdiv x ((2 : Int) ^ k) = x / ((2 : Int) ^ k) := by
    rw [Int.fdiv_eq_ediv]; simp only [show (0 : Int) ≤ (2 : Int) ^ k by omega, true_or, ↓reduceIte]; omega
  rw [hfdiv]
  have hdiv0 : 0 ≤ x / ((2 : Int) ^ k) := Int.ediv_nonneg h0 (by omega)
  have hdiv1 : x / ((2 : Int) ^ k) ≤ x := Int.ediv_le_self ((2 : Int) ^ k) h0
  exact fxWrap_of_nonneg hdiv0 (by omega)

private theorem fxAnd_pow2_sub1 {x : Int} {k : Nat}
    (h0 : 0 ≤ x) (h1 : x < aFxHalf) (hk : k ≤ 32) :
    aFxAndInt x ((2 : Int) ^ k - 1) = x % ((2 : Int) ^ k) := by
  unfold aFxAndInt
  have hpow_le : (2 : Nat) ^ k ≤ (2 : Nat) ^ 32 := Nat.pow_le_pow_right (by omega) hk
  have hpow_eq : (2 : Int) ^ k = Int.ofNat (2 ^ k) := two_pow_nat_eq k
  have hpow_pos : (0 : Int) < (2 : Int) ^ k := two_pow_pos k
  have hpow_lt_half : (2 : Int) ^ k < aFxHalf := by
    unfold aFxHalf; rw [hpow_eq, Int.ofNat_eq_natCast]; omega
  have hm : (2 : Int) ^ k - 1 < aFxModVal := by
    unfold aFxModVal aFxHalf at *; omega
  have hxmod : Int.emod x aFxModVal = x :=
    Int.emod_eq_of_lt h0 (by unfold aFxModVal aFxHalf at *; omega)
  have hbmod : Int.emod ((2 : Int) ^ k - 1) aFxModVal = (2 : Int) ^ k - 1 :=
    Int.emod_eq_of_lt (by omega) hm
  rw [hxmod, hbmod]
  have hpow_nat : ((2 : Int) ^ k - 1).toNat = 2 ^ k - 1 := by
    rw [hpow_eq, Int.ofNat_eq_natCast]; omega
  rw [hpow_nat, Nat.and_two_pow_sub_one_eq_mod]
  have hnat_mod : Int.ofNat (x.toNat % 2 ^ k) = x % ((2 : Int) ^ k) := by
    have hx : Int.ofNat x.toNat = x := by rw [Int.ofNat_eq_natCast]; omega
    rw [← hx, hpow_eq]; rfl
  rw [hnat_mod]
  have hrem0 : 0 ≤ x % ((2 : Int) ^ k) := Int.emod_nonneg x (by omega)
  have hrem1 : x % ((2 : Int) ^ k) < (2 : Int) ^ k := Int.emod_lt_of_pos x hpow_pos
  exact fxWrap_of_nonneg hrem0 (by omega)

private theorem fxAnd_255 {x : Int} (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxAndInt x 255 = x % 256 := fxAnd_pow2_sub1 (k := 8) h0 h1 (by omega)

private theorem fxAnd_65535 {x : Int} (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxAndInt x 65535 = x % 65536 := fxAnd_pow2_sub1 (k := 16) h0 h1 (by omega)

private theorem fxAnd_15 {x : Int} (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxAndInt x 15 = x % 16 := fxAnd_pow2_sub1 (k := 4) h0 h1 (by omega)

private theorem fxAnd_1 {x : Int} (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxAndInt x 1 = x % 2 := fxAnd_pow2_sub1 (k := 1) h0 h1 (by omega)

private theorem fxAnd_8191 {x : Int} (h0 : 0 ≤ x) (h1 : x < aFxHalf) :
    aFxAndInt x 8191 = x % 8192 := fxAnd_pow2_sub1 (k := 13) h0 h1 (by omega)

private theorem put_be16_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (net_pkt_checked_put_be16_typed dst p v) = aU8VecLenTyped dst := by
  unfold net_pkt_checked_put_be16_typed; rw [put_u8_len, put_u8_len]

private theorem put_be16_get_ne (dst : List Int) (p j v : Int) (hne0 : j ≠ p) (hne1 : j ≠ p + 1) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_put_be16_typed dst p v) j =
      net_pkt_checked_get_u8_typed dst j := by
  unfold net_pkt_checked_put_be16_typed
  rw [put_u8_get_ne _ _ j _ hne1, put_u8_get_ne _ _ j _ hne0]

private theorem put_be16_get_hi (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 1 < aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 65535) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_put_be16_typed dst p v) p = v / 256 := by
  unfold net_pkt_checked_put_be16_typed
  rw [put_u8_get_ne _ _ p _ (by omega)]
  have hshr : aFxShrInt v 8 = v / 256 := fxShr_nonneg (k := 8) hv0 (by unfold aFxHalf; omega) (by omega)
  have hand : aFxAndInt (v / 256) 255 = v / 256 := by
    rw [fxAnd_255 (by omega) (by unfold aFxHalf; omega)]; omega
  rw [hshr, hand]
  exact put_u8_get_same dst p (v / 256) hp0 (by omega) (by omega) (by omega)

private theorem put_be16_get_lo (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 1 < aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 65535) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_put_be16_typed dst p v) (p + 1) = v % 256 := by
  unfold net_pkt_checked_put_be16_typed
  have hand : aFxAndInt v 255 = v % 256 := fxAnd_255 hv0 (by unfold aFxHalf; omega)
  rw [hand]
  exact put_u8_get_same _ (p + 1) (v % 256) (by omega) (by rw [put_u8_len]; omega) (by omega) (by omega)

private theorem put_be16_get_be16 (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 1 < aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 65535) :
    net_pkt_checked_get_be16_typed (net_pkt_checked_put_be16_typed dst p v) p = v := by
  unfold net_pkt_checked_get_be16_typed
  rw [put_be16_get_hi dst p v hp0 hp1 hv0 hv1, put_be16_get_lo dst p v hp0 hp1 hv0 hv1]; omega

private theorem put_be32_len (dst : List Int) (p v : Int) :
    aU8VecLenTyped (net_pkt_checked_put_be32_typed dst p v) = aU8VecLenTyped dst := by
  unfold net_pkt_checked_put_be32_typed; repeat rw [put_u8_len]

private theorem put_be32_get_ne (dst : List Int) (p j v : Int)
    (h0 : j ≠ p) (h1 : j ≠ p + 1) (h2 : j ≠ p + 2) (h3 : j ≠ p + 3) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_put_be32_typed dst p v) j =
      net_pkt_checked_get_u8_typed dst j := by
  unfold net_pkt_checked_put_be32_typed
  rw [put_u8_get_ne _ _ j _ h3, put_u8_get_ne _ _ j _ h2,
      put_u8_get_ne _ _ j _ h1, put_u8_get_ne _ _ j _ h0]

private theorem put_be32_get_be16_hi (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 3 < aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 4294967295) :
    net_pkt_checked_get_be16_typed (net_pkt_checked_put_be32_typed dst p v) p = v / 65536 := by
  unfold net_pkt_checked_get_be16_typed net_pkt_checked_put_be32_typed
  have h24 : aFxShrInt v 24 = v / 16777216 :=
    fxShr_nonneg (k := 24) hv0 (by unfold aFxHalf; omega) (by omega)
  have h16 : aFxShrInt v 16 = v / 65536 :=
    fxShr_nonneg (k := 16) hv0 (by unfold aFxHalf; omega) (by omega)
  have ha24 : aFxAndInt (v / 16777216) 255 = v / 16777216 := by
    rw [fxAnd_255 (by omega) (by unfold aFxHalf; omega)]; omega
  have ha16 : aFxAndInt (v / 65536) 255 = (v / 65536) % 256 :=
    fxAnd_255 (by omega) (by unfold aFxHalf; omega)
  rw [put_u8_get_ne _ _ p _ (by omega), put_u8_get_ne _ _ p _ (by omega),
      put_u8_get_ne _ _ p _ (by omega),
      put_u8_get_ne _ _ (p + 1) _ (by omega), put_u8_get_ne _ _ (p + 1) _ (by omega),
      h24, h16, ha24, ha16]
  rw [put_u8_get_same dst p (v / 16777216) hp0 (by omega) (by omega) (by omega),
      put_u8_get_same _ (p + 1) ((v / 65536) % 256) (by omega) (by rw [put_u8_len]; omega)
        (by omega) (by omega)]
  omega

private theorem put_be32_get_be16_lo (dst : List Int) (p v : Int)
    (hp0 : 0 ≤ p) (hp1 : p + 3 < aU8VecLenTyped dst) (hv0 : 0 ≤ v) (hv1 : v ≤ 4294967295) :
    net_pkt_checked_get_be16_typed (net_pkt_checked_put_be32_typed dst p v) (p + 2) = v % 65536 := by
  unfold net_pkt_checked_get_be16_typed net_pkt_checked_put_be32_typed
  have h8 : aFxShrInt v 8 = v / 256 :=
    fxShr_nonneg (k := 8) hv0 (by unfold aFxHalf; omega) (by omega)
  have ha8 : aFxAndInt (v / 256) 255 = (v / 256) % 256 :=
    fxAnd_255 (by omega) (by unfold aFxHalf; omega)
  have ha0 : aFxAndInt v 255 = v % 256 :=
    fxAnd_255 hv0 (by unfold aFxHalf; omega)
  rw [put_u8_get_ne _ _ (p + 2) _ (by omega), show (p + 2) + 1 = p + 3 by omega, h8, ha8, ha0]
  rw [put_u8_get_same _ (p + 2) ((v / 256) % 256) (by omega)
        (by rw [put_u8_len, put_u8_len]; omega) (by omega) (by omega),
      put_u8_get_same _ (p + 3) (v % 256) (by omega)
        (by rw [put_u8_len, put_u8_len, put_u8_len]; omega) (by omega) (by omega)]
  omega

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
    aI64VecLenTyped (net_pkt_checked_put_i64_typed mt i v) = aI64VecLenTyped mt := by
  unfold net_pkt_checked_put_i64_typed; split
  · exact i64Len_set mt i v
  · rfl

private theorem put_i64_ref_same (mt : List Int) (i v : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    aI64VecRefTyped (net_pkt_checked_put_i64_typed mt i v) i = v := by
  unfold net_pkt_checked_put_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact i64Ref_set_same mt i v h0 h1

private theorem put_i64_ref_ne (mt : List Int) (i j v : Int) (hj : 0 ≤ j) (hne : j ≠ i) :
    aI64VecRefTyped (net_pkt_checked_put_i64_typed mt i v) j = aI64VecRefTyped mt j := by
  unfold net_pkt_checked_put_i64_typed; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact i64Ref_set_ne mt i j v (by omega) hj hne
  · rfl

private theorem get_i64_in_bounds (mt : List Int) (i : Int) (h0 : 0 ≤ i)
    (h1 : i < aI64VecLenTyped mt) :
    net_pkt_checked_get_i64_typed mt i = aI64VecRefTyped mt i := by
  unfold net_pkt_checked_get_i64_typed
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]

private theorem meta_rc_in_bounds (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    net_pkt_checked_net_pkt_meta_rc_typed mt = aI64VecRefTyped mt 0 := by
  unfold net_pkt_checked_net_pkt_meta_rc_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  exact get_i64_in_bounds mt 0 (by omega) (by omega)

private theorem meta_write_len (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    aI64VecLenTyped (net_pkt_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
      aI64VecLenTyped mt := by
  unfold net_pkt_checked_meta_write_typed; split
  · rfl
  · repeat rw [put_i64_len]

private theorem meta_fail_len (mt : List Int) (e : Int) :
    aI64VecLenTyped (net_pkt_checked_meta_fail_typed mt e) = aI64VecLenTyped mt :=
  meta_write_len mt e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)

private theorem meta_write_ref (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    aI64VecRefTyped (net_pkt_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold net_pkt_checked_meta_write_typed
  simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte]
  have hcases : i = 9 ∨ i = 8 ∨ i = 7 ∨ i = 6 ∨ i = 5 ∨ i = 4 ∨ i = 3 ∨ i = 2 ∨ i = 1 ∨ i = 0 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat (rw [put_i64_ref_ne _ _ _ _ (by omega) (by omega)])
    rw [put_i64_ref_same _ _ _ (by omega) (by (try simp only [put_i64_len]); omega)]
    rfl

private theorem meta_write_rc (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Int) :
    net_pkt_checked_net_pkt_meta_rc_typed
      (net_pkt_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 := by
  rw [meta_rc_in_bounds _ (by rw [meta_write_len]; omega)]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 0 (by omega) (by omega)

private theorem meta_fail_rc_typed (mt : List Int) (e : Int) (hm : 10 ≤ aI64VecLenTyped mt) :
    net_pkt_checked_net_pkt_meta_rc_typed (net_pkt_checked_meta_fail_typed mt e) = e :=
  meta_write_rc mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1)

private theorem meta_fail_ref_tail (mt : List Int) (e : Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (j : Int) (hj1 : 1 ≤ j) (hj10 : j < 10) :
    aI64VecRefTyped (net_pkt_checked_meta_fail_typed mt e) j = -1 := by
  unfold net_pkt_checked_meta_fail_typed
  rw [meta_write_ref mt hm e (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) (-1) j (by omega) hj10]
  have hcases : j = 9 ∨ j = 8 ∨ j = 7 ∨ j = 6 ∨ j = 5 ∨ j = 4 ∨ j = 3 ∨ j = 2 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

-- Opaque sparse witness buffer constructor to avoid WHNF blowup on concrete packets
private theorem sparseBuf_exists (n : Nat) (f : Nat → Int) :
    ∃ xs : List Int, aU8VecLenTyped xs = Int.ofNat n ∧
      ∀ (j : Int), 0 ≤ j → j < Int.ofNat n → 0 ≤ f j.toNat → f j.toNat ≤ 255 →
        net_pkt_checked_get_u8_typed xs j = f j.toNat := by
  refine ⟨List.ofFn (fun i : Fin n => f i.1), ?_, ?_⟩
  · simp only [aU8VecLenTyped, List.length_ofFn]
  · intro j hj0 hj1 hf0 hf1
    rw [get_u8_in_bounds _ j hj0 (by simp only [aU8VecLenTyped, List.length_ofFn]; exact hj1)]
    unfold aU8VecRefTyped
    have hlt : j.toNat < n := by rw [Int.ofNat_eq_natCast] at hj1; omega
    have hget : (List.ofFn (fun i : Fin n => f i.1))[j.toNat]? = some (f j.toNat) := by
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    simp only [show ¬ (j < 0) by omega, ↓reduceIte, hget, Option.getD_some, u8Wrap_of_bounds hf0 hf1]

private noncomputable def sparseBuf (n : Nat) (f : Nat → Int) : List Int :=
  Classical.choose (sparseBuf_exists n f)

private theorem sparseBuf_len (n : Nat) (f : Nat → Int) :
    aU8VecLenTyped (sparseBuf n f) = Int.ofNat n :=
  (Classical.choose_spec (sparseBuf_exists n f)).1

private theorem sparseBuf_get (n : Nat) (f : Nat → Int) (j : Int)
    (hj0 : 0 ≤ j) (hj1 : j < Int.ofNat n) (hf0 : 0 ≤ f j.toNat) (hf1 : f j.toNat ≤ 255) :
    net_pkt_checked_get_u8_typed (sparseBuf n f) j = f j.toNat :=
  (Classical.choose_spec (sparseBuf_exists n f)).2 j hj0 hj1 hf0 hf1

private theorem dirtyMeta_exists : ∃ mt : List Int, aI64VecLenTyped mt = 10 :=
  ⟨List.replicate 10 99, by simp only [aI64VecLenTyped, List.length_replicate]; rfl⟩

private noncomputable def dirtyMeta : List Int := Classical.choose dirtyMeta_exists

private theorem dirtyMeta_len : aI64VecLenTyped dirtyMeta = 10 :=
  Classical.choose_spec dirtyMeta_exists

/-! ## Section 2: Constants, Policy Flags, Span, Accessors & Metadata -/

theorem net_pkt_flags_and_constants_universal (flags bit : Int) :
    net_pkt_checked_net_flag_has_eth_typed = 1 ∧
    net_pkt_checked_net_flag_verify_ipv4_csum_typed = 2 ∧
    net_pkt_checked_net_flag_forbid_fragments_typed = 4 ∧
    net_pkt_checked_net_flag_forbid_l3_options_typed = 8 ∧
    net_pkt_checked_net_flag_strict_tcp_flags_typed = 16 ∧
    net_pkt_checked_net_flag_forbid_trailing_typed = 32 ∧
    (net_pkt_checked_net_pkt_flags_valid_p_typed flags = true ↔ 0 ≤ flags ∧ flags ≤ 63) ∧
    (net_pkt_checked_flag_set_p_typed flags 1 = true ↔ Int.fmod flags 2 = 1) ∧
    (net_pkt_checked_flag_set_p_typed flags 2 = true ↔ Int.fmod (Int.fdiv flags 2) 2 = 1) ∧
    (net_pkt_checked_flag_set_p_typed flags 4 = true ↔ Int.fmod (Int.fdiv flags 4) 2 = 1) ∧
    (net_pkt_checked_flag_set_p_typed flags 8 = true ↔ Int.fmod (Int.fdiv flags 8) 2 = 1) ∧
    (net_pkt_checked_flag_set_p_typed flags 16 = true ↔ Int.fmod (Int.fdiv flags 16) 2 = 1) ∧
    (net_pkt_checked_flag_set_p_typed flags 32 = true ↔ Int.fmod (Int.fdiv flags 32) 2 = 1) ∧
    (bit ≠ 1 → bit ≠ 2 → bit ≠ 4 → bit ≠ 8 → bit ≠ 16 → bit ≠ 32 →
      net_pkt_checked_flag_set_p_typed flags bit = false) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold net_pkt_checked_net_pkt_flags_valid_p_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · unfold net_pkt_checked_flag_set_p_typed; simp only [↓reduceDIte, decide_eq_true_eq]
  · unfold net_pkt_checked_flag_set_p_typed
    simp only [show (2 : Int) ≠ 1 by omega, ↓reduceDIte, decide_eq_true_eq]
  · unfold net_pkt_checked_flag_set_p_typed
    simp only [show (4 : Int) ≠ 1 by omega, show (4 : Int) ≠ 2 by omega, ↓reduceDIte, decide_eq_true_eq]
  · unfold net_pkt_checked_flag_set_p_typed
    simp only [show (8 : Int) ≠ 1 by omega, show (8 : Int) ≠ 2 by omega,
               show (8 : Int) ≠ 4 by omega, ↓reduceDIte, decide_eq_true_eq]
  · unfold net_pkt_checked_flag_set_p_typed
    simp only [show (16 : Int) ≠ 1 by omega, show (16 : Int) ≠ 2 by omega,
               show (16 : Int) ≠ 4 by omega, show (16 : Int) ≠ 8 by omega,
               ↓reduceDIte, decide_eq_true_eq]
  · unfold net_pkt_checked_flag_set_p_typed
    simp only [show (32 : Int) ≠ 1 by omega, show (32 : Int) ≠ 2 by omega,
               show (32 : Int) ≠ 4 by omega, show (32 : Int) ≠ 8 by omega,
               show (32 : Int) ≠ 16 by omega, ↓reduceDIte, decide_eq_true_eq]
  · intro h1 h2 h4 h8 h16 h32
    unfold net_pkt_checked_flag_set_p_typed
    simp only [h1, h2, h4, h8, h16, h32, ↓reduceDIte]

theorem net_pkt_check_span_and_accessors_universal
    (buf dst mt : List Int) (n off slen p j v : Int) :
    (net_pkt_checked_check_span_typed n off slen = true ↔
      0 ≤ n ∧ 0 ≤ off ∧ off ≤ n ∧ 0 ≤ slen ∧ slen ≤ n - off) ∧
    (0 ≤ net_pkt_checked_get_u8_typed buf p ∧ net_pkt_checked_get_u8_typed buf p ≤ 255) ∧
    ((p < 0 ∨ aU8VecLenTyped buf ≤ p) → net_pkt_checked_get_u8_typed buf p = 0) ∧
    aU8VecLenTyped (net_pkt_checked_put_u8_typed dst p v) = aU8VecLenTyped dst ∧
    (0 ≤ p → p < aU8VecLenTyped dst → 0 ≤ v → v ≤ 255 →
      net_pkt_checked_get_u8_typed (net_pkt_checked_put_u8_typed dst p v) p = v) ∧
    (j ≠ p → net_pkt_checked_get_u8_typed (net_pkt_checked_put_u8_typed dst p v) j =
      net_pkt_checked_get_u8_typed dst j) ∧
    (0 ≤ p → p + 1 < aU8VecLenTyped dst → 0 ≤ v → v ≤ 65535 →
      net_pkt_checked_get_be16_typed (net_pkt_checked_put_be16_typed dst p v) p = v) ∧
    (0 ≤ p → p + 3 < aU8VecLenTyped dst → 0 ≤ v → v ≤ 4294967295 →
      net_pkt_checked_get_be16_typed (net_pkt_checked_put_be32_typed dst p v) p = v / 65536 ∧
      net_pkt_checked_get_be16_typed (net_pkt_checked_put_be32_typed dst p v) (p + 2) = v % 65536) ∧
    aI64VecLenTyped (net_pkt_checked_put_i64_typed mt p v) = aI64VecLenTyped mt ∧
    (0 ≤ p → p < aI64VecLenTyped mt →
      net_pkt_checked_get_i64_typed (net_pkt_checked_put_i64_typed mt p v) p = v) := by
  refine ⟨?_, get_u8_bounds buf p, get_u8_oob buf p, put_u8_len dst p v,
          put_u8_get_same dst p v, put_u8_get_ne dst p j v,
          put_be16_get_be16 dst p v, ?_, put_i64_len mt p v, ?_⟩
  · unfold net_pkt_checked_check_span_typed
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · intro hp0 hp1 hv0 hv1
    exact ⟨put_be32_get_be16_hi dst p v hp0 hp1 hv0 hv1,
           put_be32_get_be16_lo dst p v hp0 hp1 hv0 hv1⟩
  · intro hp0 hp1
    rw [get_i64_in_bounds _ p hp0 (by rw [put_i64_len]; exact hp1)]
    exact put_i64_ref_same mt p v hp0 hp1

theorem net_pkt_meta_new_rc_write_fail_universal
    (mt : List Int) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 err : Int) :
    aI64VecLenTyped net_pkt_checked_net_pkt_meta_new_typed = 10 ∧
    net_pkt_checked_net_pkt_meta_rc_typed net_pkt_checked_net_pkt_meta_new_typed = -1 ∧
    (aI64VecLenTyped mt < 10 → net_pkt_checked_net_pkt_meta_rc_typed mt = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      aI64VecLenTyped (net_pkt_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) =
        aI64VecLenTyped mt ∧
      net_pkt_checked_net_pkt_meta_rc_typed
        (net_pkt_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) = s0 ∧
      aI64VecLenTyped (net_pkt_checked_meta_fail_typed mt err) = aI64VecLenTyped mt ∧
      net_pkt_checked_net_pkt_meta_rc_typed (net_pkt_checked_meta_fail_typed mt err) = err ∧
      ∀ (j : Int), 1 ≤ j → j < 10 →
        aI64VecRefTyped (net_pkt_checked_meta_fail_typed mt err) j = -1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hlt; unfold net_pkt_checked_net_pkt_meta_rc_typed
    simp only [hlt, ↓reduceDIte]
  · intro hm
    exact ⟨meta_write_len mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9,
           meta_write_rc mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9,
           meta_fail_len mt err,
           meta_fail_rc_typed mt err hm,
           meta_fail_ref_tail mt err hm⟩

private theorem clear_short_meta_loop_spec_aux (mt : List Int) (rem : Int) (hrem : rem ≥ 0)
    (hle : rem ≤ aI64VecLenTyped mt) :
    aI64VecLenTyped (net_pkt_checked_clear_short_meta_loop_typed mt rem hrem) = aI64VecLenTyped mt ∧
    (∀ (j : Int), 0 ≤ j → j < rem →
      aI64VecRefTyped (net_pkt_checked_clear_short_meta_loop_typed mt rem hrem) j = -1) ∧
    (∀ (j : Int), rem ≤ j → j < aI64VecLenTyped mt →
      aI64VecRefTyped (net_pkt_checked_clear_short_meta_loop_typed mt rem hrem) j =
        aI64VecRefTyped mt j) := by
  induction hn : rem.toNat generalizing mt rem with
  | zero =>
    have hrem0 : rem ≤ 0 := by omega
    rw [net_pkt_checked_clear_short_meta_loop_typed]
    simp only [hrem0, ↓reduceDIte]
    exact ⟨trivial, fun j hj0 hj1 => by omega, fun _ _ _ => trivial⟩
  | succ k ih =>
    have hgt : ¬ (rem ≤ 0) := by omega
    rw [net_pkt_checked_clear_short_meta_loop_typed]
    simp only [hgt, ↓reduceDIte]
    have ih' := ih (net_pkt_checked_put_i64_typed mt (rem - 1) (-1)) (rem - 1) (by omega)
      (by rw [put_i64_len]; omega) (by omega)
    refine ⟨by rw [ih'.1, put_i64_len], ?_, ?_⟩
    · intro j hj0 hj1
      by_cases hlt : j < rem - 1
      · exact ih'.2.1 j hj0 hlt
      · have heq : j = rem - 1 := by omega
        subst heq
        rw [ih'.2.2 (rem - 1) (by omega) (by rw [put_i64_len]; omega)]
        exact put_i64_ref_same mt (rem - 1) (-1) (by omega) (by omega)
    · intro j hj0 hj1
      rw [ih'.2.2 j (by omega) (by rw [put_i64_len]; exact hj1)]
      exact put_i64_ref_ne mt (rem - 1) j (-1) (by omega) (by omega)

theorem net_pkt_clear_short_meta_universal (mt : List Int) :
    aI64VecLenTyped (net_pkt_checked_clear_short_meta_typed mt) = aI64VecLenTyped mt ∧
    ∀ (j : Int), 0 ≤ j → j < aI64VecLenTyped mt →
      aI64VecRefTyped (net_pkt_checked_clear_short_meta_typed mt) j = -1 := by
  unfold net_pkt_checked_clear_short_meta_typed; dsimp only; split
  · rename_i hle
    exact ⟨rfl, fun j hj0 hj1 => by omega⟩
  · rename_i hgt
    have hspec := clear_short_meta_loop_spec_aux mt (aI64VecLenTyped mt) (by omega) (by omega)
    exact ⟨hspec.1, hspec.2.1⟩

theorem net_pkt_validate_bad_args_and_short_meta_universal
    (buf mt : List Int) (off slen flags max_ext max_tcp_opts max_pay : Int) :
    (aI64VecLenTyped mt < 10 →
      net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_clear_short_meta_typed mt ∧
      net_pkt_checked_net_pkt_meta_rc_typed
        (net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt) = -1) ∧
    (10 ≤ aI64VecLenTyped mt →
      (flags < 0 ∨ flags > 63 ∨ max_ext ≤ 0 ∨ max_tcp_opts ≤ 0 ∨ max_pay ≤ 0 ∨
        off < 0 ∨ off > aU8VecLenTyped buf ∨ slen < 0 ∨ slen > aU8VecLenTyped buf - off) →
      net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_meta_fail_typed mt (-1) ∧
      net_pkt_checked_net_pkt_meta_rc_typed
        (net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt) = -1) := by
  constructor
  · intro hlt
    have heq : net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_clear_short_meta_typed mt := by
      unfold net_pkt_checked_net_pkt_validate_into_typed
      simp only [hlt, ↓reduceDIte]
    refine ⟨heq, ?_⟩
    rw [heq]
    unfold net_pkt_checked_net_pkt_meta_rc_typed
    rw [(net_pkt_clear_short_meta_universal mt).1]
    simp only [hlt, ↓reduceDIte]
  · intro hm hbad
    have hcond : (if _h : (!(net_pkt_checked_net_pkt_flags_valid_p_typed flags)) then true
      else (if _h : max_ext <= 0 then true
        else (if _h : max_tcp_opts <= 0 then true
          else (if _h : max_pay <= 0 then true
            else (!(net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off slen)))))) = true := by
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      rename_i hnf hne hnt hnp
      have hfok : 0 ≤ flags ∧ flags ≤ 63 := by
        unfold net_pkt_checked_net_pkt_flags_valid_p_typed at hnf
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnf
        omega
      have hsp : net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off slen = false := by
        unfold net_pkt_checked_check_span_typed
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hsp, Bool.not_false]
    have heq : net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_meta_fail_typed mt (-1) := by
      unfold net_pkt_checked_net_pkt_validate_into_typed
      simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, ↓reduceDIte, hcond]
    exact ⟨heq, by rw [heq]; exact meta_fail_rc_typed mt (-1) hm⟩

/-! ## Section 3: RFC 1071 IPv4 Header Checksum -/

private theorem csum_step_nonneg {x : Int} (h0 : 0 ≤ x) :
    Int.fmod x 65536 + Int.fdiv x 65536 = x % 65536 + x / 65536 := by
  simp only [Int.fmod_eq_emod, Int.fdiv_eq_ediv, show (0 : Int) ≤ 65536 by omega, true_or, ↓reduceIte]
  omega

private theorem fmod_65536_nonneg (x : Int) : Int.fmod x 65536 = x % 65536 := by
  simp only [Int.fmod_eq_emod, show (0 : Int) ≤ 65536 by omega, true_or, ↓reduceIte]; omega

private theorem csum_fold_bounds (acc : Int) (h0 : 0 ≤ acc) :
    0 ≤ net_pkt_checked_csum_fold_typed acc ∧ net_pkt_checked_csum_fold_typed acc ≤ 65535 := by
  unfold net_pkt_checked_csum_fold_typed; dsimp only
  rw [fmod_65536_nonneg]; omega

private theorem csum_fold_eq_small (base : Int) (hlo : 1 ≤ base) (hhi : base ≤ 65535 * 101) :
    let s1 := base % 65536 + base / 65536
    let s2 := s1 % 65536 + s1 / 65536
    net_pkt_checked_csum_fold_typed base = 65535 - s2 ∧ 1 ≤ s2 ∧ s2 ≤ 65535 ∧
      (base - s2) % 65535 = 0 := by
  dsimp only
  let s1 := base % 65536 + base / 65536
  let s2 := s1 % 65536 + s1 / 65536
  have hs1_b : 1 ≤ s1 ∧ s1 ≤ 65636 := by omega
  have hs2_b : 1 ≤ s2 ∧ s2 ≤ 65535 := by omega
  have hmod : (base - s2) % 65535 = 0 := by omega
  have heq : net_pkt_checked_csum_fold_typed base = 65535 - s2 := by
    unfold net_pkt_checked_csum_fold_typed; dsimp only
    have hstep : ∀ x : Int, Int.fmod x 65536 + Int.fdiv x 65536 = x % 65536 + x / 65536 := by
      intro x
      simp only [Int.fmod_eq_emod, Int.fdiv_eq_ediv, show (0 : Int) ≤ 65536 by omega, true_or, ↓reduceIte]
      omega
    rw [hstep, hstep, hstep, hstep, fmod_65536_nonneg]
    change 65535 - (((s2 % 65536 + s2 / 65536) % 65536 + (s2 % 65536 + s2 / 65536) / 65536) % 65536) =
      65535 - s2
    omega
  exact ⟨heq, hs2_b.1, hs2_b.2, hmod⟩

private theorem csum_fold_self_cancel (base : Int) (hlo : 1 ≤ base) (hhi : base ≤ 65535 * 100) :
    net_pkt_checked_csum_fold_typed (base + net_pkt_checked_csum_fold_typed base) = 0 := by
  have hb := csum_fold_eq_small base hlo (by omega)
  dsimp only at hb
  rw [hb.1]
  have htot := csum_fold_eq_small (base + (65535 - ((base % 65536 + base / 65536) % 65536 +
    (base % 65536 + base / 65536) / 65536))) (by omega) (by omega)
  dsimp only at htot
  rw [htot.1]; omega

private theorem csum_loop_bounds (buf : List Int) (cur end_v acc rem : Int)
    (hrem : rem ≥ 0) (hacc : 0 ≤ acc) :
    0 ≤ net_pkt_checked_csum_loop_typed buf cur end_v acc rem hrem ∧
      net_pkt_checked_csum_loop_typed buf cur end_v acc rem hrem ≤ 65535 := by
  induction hn : rem.toNat generalizing cur acc rem with
  | zero =>
    unfold net_pkt_checked_csum_loop_typed
    split
    · exact csum_fold_bounds acc hacc
    · simp only [show rem ≤ 0 by omega, ↓reduceDIte]; exact csum_fold_bounds acc hacc
  | succ k ih =>
    unfold net_pkt_checked_csum_loop_typed
    split
    · exact csum_fold_bounds acc hacc
    · split
      · exact csum_fold_bounds acc hacc
      · split
        · have hu := get_u8_bounds buf cur
          exact csum_fold_bounds _ (by omega)
        · dsimp only
          have hw := get_be16_bounds buf cur
          exact ih (cur + 2) (acc + net_pkt_checked_get_be16_typed buf cur) (rem - 1)
            (by omega) (by omega) (by omega)

private theorem csum_loop_20 (buf : List Int) (p : Int) :
    net_pkt_checked_csum_loop_typed buf p (p + 20) 0 11 (by omega) =
    net_pkt_checked_csum_fold_typed (
      net_pkt_checked_get_be16_typed buf p +
      net_pkt_checked_get_be16_typed buf (p + 2) +
      net_pkt_checked_get_be16_typed buf (p + 4) +
      net_pkt_checked_get_be16_typed buf (p + 6) +
      net_pkt_checked_get_be16_typed buf (p + 8) +
      net_pkt_checked_get_be16_typed buf (p + 10) +
      net_pkt_checked_get_be16_typed buf (p + 12) +
      net_pkt_checked_get_be16_typed buf (p + 14) +
      net_pkt_checked_get_be16_typed buf (p + 16) +
      net_pkt_checked_get_be16_typed buf (p + 18)) := by
  have step : ∀ (k k' acc rem rem' : Int) (hrem : rem ≥ 0) (hrem' : rem' ≥ 0)
      (_ : 0 ≤ k) (_ : k ≤ 18) (_ : 1 ≤ rem) (_ : k' = k + 2) (_ : rem' = rem - 1),
      net_pkt_checked_csum_loop_typed buf (p + k) (p + 20) acc rem hrem =
      net_pkt_checked_csum_loop_typed buf (p + k') (p + 20)
        (acc + net_pkt_checked_get_be16_typed buf (p + k)) rem' hrem' := by
    intro k k' acc rem rem' hrem hrem' hk0 hk1 hr1 hk' hr'
    subst hk'; subst hr'
    conv => lhs; rw [net_pkt_checked_csum_loop_typed]
    simp only [show ¬ (p + k ≥ p + 20) by omega, show ¬ (rem ≤ 0) by omega,
               show (p + 20) - (p + k) ≠ 1 by omega, ↓reduceDIte,
               show (p + k) + 2 = p + (k + 2) by omega]
  have h0 : net_pkt_checked_csum_loop_typed buf p (p + 20) 0 11 (by omega) =
      net_pkt_checked_csum_loop_typed buf (p + 0) (p + 20) 0 11 (by omega) := by
    simp only [Int.add_zero]
  rw [h0,
      step 0 2 0 11 10 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 2 4 _ 10 9 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 4 6 _ 9 8 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 6 8 _ 8 7 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 8 10 _ 7 6 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 10 12 _ 6 5 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 12 14 _ 5 4 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 14 16 _ 4 3 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 16 18 _ 3 2 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl,
      step 18 20 _ 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl]
  rw [net_pkt_checked_csum_loop_typed]
  simp only [show p + 20 ≥ p + 20 by omega, ↓reduceDIte, Int.zero_add, Int.add_zero]

theorem net_pkt_csum_fold_and_loop_universal (buf : List Int) (off slen base : Int) :
    (0 ≤ base → 0 ≤ net_pkt_checked_csum_fold_typed base ∧
      net_pkt_checked_csum_fold_typed base ≤ 65535) ∧
    (1 ≤ base → base ≤ 65535 * 100 →
      net_pkt_checked_csum_fold_typed (base + net_pkt_checked_csum_fold_typed base) = 0) ∧
    (net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off slen = false →
      net_pkt_checked_net_ipv4_checksum_typed buf off slen = -1) ∧
    (net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off slen = true →
      0 ≤ net_pkt_checked_net_ipv4_checksum_typed buf off slen ∧
      net_pkt_checked_net_ipv4_checksum_typed buf off slen ≤ 65535) ∧
    (0 ≤ off → off + 20 ≤ aU8VecLenTyped buf →
      net_pkt_checked_net_ipv4_checksum_typed buf off 20 =
        net_pkt_checked_csum_loop_typed buf off (off + 20) 0 11 (by omega)) ∧
    (∀ (cur acc rem : Int) (hrem : 1 ≤ rem),
      net_pkt_checked_csum_loop_typed buf cur (cur + 1) acc rem (by omega) =
        net_pkt_checked_csum_fold_typed (acc + net_pkt_checked_get_u8_typed buf cur * 256)) ∧
    (0 ≤ off → off + 1 ≤ aU8VecLenTyped buf →
      net_pkt_checked_net_ipv4_checksum_typed buf off 1 =
        net_pkt_checked_csum_fold_typed (net_pkt_checked_get_u8_typed buf off * 256)) := by
  refine ⟨csum_fold_bounds base, csum_fold_self_cancel base, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsp; unfold net_pkt_checked_net_ipv4_checksum_typed
    simp only [hsp, Bool.not_false, ↓reduceDIte]
  · intro hsp; unfold net_pkt_checked_net_ipv4_checksum_typed
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    exact csum_loop_bounds buf off (off + slen) 0 (Int.fdiv slen 2 + 1)
      (by
        unfold net_pkt_checked_check_span_typed at hsp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
        simp only [Int.fdiv_eq_ediv, show ¬ (slen < 0) by omega, false_and, ↓reduceIte]; omega)
      (by omega)
  · intro ho0 ho1
    have hsp : net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off 20 = true := by
      unfold net_pkt_checked_check_span_typed
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    unfold net_pkt_checked_net_ipv4_checksum_typed
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    rfl
  · intro cur acc rem hrem
    rw [net_pkt_checked_csum_loop_typed]
    simp only [show ¬ (cur ≥ cur + 1) by omega, show ¬ (rem ≤ 0) by omega,
               show (cur + 1) - cur = 1 by omega, ↓reduceDIte]
  · intro ho0 ho1
    have hsp : net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off 1 = true := by
      unfold net_pkt_checked_check_span_typed
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    unfold net_pkt_checked_net_ipv4_checksum_typed
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    rw [net_pkt_checked_csum_loop_typed]
    simp only [show ¬ (off ≥ off + 1) by omega,
               show ¬ (Int.fdiv 1 2 + 1 ≤ 0) by decide,
               show (off + 1) - off = 1 by omega, Int.zero_add, ↓reduceDIte]

/-! ## Section 4: L2 Ethernet II & 802.1Q / 802.1ad VLAN Tag Parsing -/

theorem net_pkt_vlan_and_dispatch_eth_l3_universal
    (buf mt : List Int) (off slen l3_off vlans etype flags max_ext max_tcp_opts max_pay : Int) :
    (net_pkt_checked_vlan_etype_p_typed etype = true ↔ etype = 33024 ∨ etype = 34984) ∧
    (etype = 2048 →
      net_pkt_checked_dispatch_eth_l3_typed buf off slen l3_off vlans etype flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_validate_ipv4_typed buf off l3_off (slen - l3_off) vlans flags max_tcp_opts max_pay mt) ∧
    (etype = 34525 →
      net_pkt_checked_dispatch_eth_l3_typed buf off slen l3_off vlans etype flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_validate_ipv6_typed buf off l3_off (slen - l3_off) vlans flags max_ext max_tcp_opts max_pay mt) ∧
    (etype ≠ 2048 → etype ≠ 34525 →
      net_pkt_checked_dispatch_eth_l3_typed buf off slen l3_off vlans etype flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_meta_fail_typed mt (-2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold net_pkt_checked_vlan_etype_p_typed
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  · intro he; subst he; unfold net_pkt_checked_dispatch_eth_l3_typed; simp only [↓reduceDIte]
  · intro he; subst he; unfold net_pkt_checked_dispatch_eth_l3_typed
    simp only [show (34525 : Int) ≠ 2048 by omega, ↓reduceDIte]
  · intro h1 h2; unfold net_pkt_checked_dispatch_eth_l3_typed
    simp only [h1, h2, ↓reduceDIte]

theorem net_pkt_validate_eth_universal
    (buf mt : List Int) (off slen flags max_ext max_tcp_opts max_pay : Int) :
    (slen < 14 →
      net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_meta_fail_typed mt (-2)) ∧
    (14 ≤ slen →
      let et0 := net_pkt_checked_get_be16_typed buf (off + 12)
      let et1 := net_pkt_checked_get_be16_typed buf (off + 16)
      let et2 := net_pkt_checked_get_be16_typed buf (off + 20)
      (net_pkt_checked_vlan_etype_p_typed et0 = false →
        net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_dispatch_eth_l3_typed buf off slen 14 0 et0 flags max_ext max_tcp_opts max_pay mt) ∧
      (net_pkt_checked_vlan_etype_p_typed et0 = true → slen < 18 →
        net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-2)) ∧
      (net_pkt_checked_vlan_etype_p_typed et0 = true → 18 ≤ slen →
        net_pkt_checked_vlan_etype_p_typed et1 = false →
        net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_dispatch_eth_l3_typed buf off slen 18 1 et1 flags max_ext max_tcp_opts max_pay mt) ∧
      (net_pkt_checked_vlan_etype_p_typed et0 = true → 18 ≤ slen →
        net_pkt_checked_vlan_etype_p_typed et1 = true → slen < 22 →
        net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-2)) ∧
      (net_pkt_checked_vlan_etype_p_typed et0 = true → 22 ≤ slen →
        net_pkt_checked_vlan_etype_p_typed et1 = true →
        net_pkt_checked_vlan_etype_p_typed et2 = true →
        net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-2)) ∧
      (net_pkt_checked_vlan_etype_p_typed et0 = true → 22 ≤ slen →
        net_pkt_checked_vlan_etype_p_typed et1 = true →
        net_pkt_checked_vlan_etype_p_typed et2 = false →
        net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_dispatch_eth_l3_typed buf off slen 22 2 et2 flags max_ext max_tcp_opts max_pay mt)) ∧
    (10 ≤ aI64VecLenTyped mt → 0 ≤ flags → flags ≤ 63 →
      0 < max_ext → 0 < max_tcp_opts → 0 < max_pay →
      net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off slen = true →
      (net_pkt_checked_flag_set_p_typed flags 1 = true →
        net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt) ∧
      (net_pkt_checked_flag_set_p_typed flags 1 = false →
        (slen < 1 →
          net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
            net_pkt_checked_meta_fail_typed mt (-2)) ∧
        (1 ≤ slen → aFxShrInt (net_pkt_checked_get_u8_typed buf off) 4 = 4 →
          net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
            net_pkt_checked_validate_ipv4_typed buf off 0 slen 0 flags max_tcp_opts max_pay mt) ∧
        (1 ≤ slen → aFxShrInt (net_pkt_checked_get_u8_typed buf off) 4 = 6 →
          net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
            net_pkt_checked_validate_ipv6_typed buf off 0 slen 0 flags max_ext max_tcp_opts max_pay mt) ∧
        (1 ≤ slen → aFxShrInt (net_pkt_checked_get_u8_typed buf off) 4 ≠ 4 →
          aFxShrInt (net_pkt_checked_get_u8_typed buf off) 4 ≠ 6 →
          net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt =
            net_pkt_checked_meta_fail_typed mt (-3)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; unfold net_pkt_checked_validate_eth_typed; simp only [hlt, ↓reduceDIte]
  · intro h14; dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; unfold net_pkt_checked_validate_eth_typed
      simp only [show ¬ (slen < 14) by omega, h0, Bool.not_false, ↓reduceDIte]
    · intro h0 h18; unfold net_pkt_checked_validate_eth_typed
      simp only [show ¬ (slen < 14) by omega, h0, Bool.not_true, Bool.false_eq_true,
                 show slen - 14 < 4 by omega, ↓reduceDIte]
    · intro h0 h18 h1; unfold net_pkt_checked_validate_eth_typed
      simp only [show ¬ (slen < 14) by omega, h0, Bool.not_true, Bool.false_eq_true,
                 show ¬ (slen - 14 < 4) by omega, h1, Bool.not_false, ↓reduceDIte]
    · intro h0 h18 h1 h22; unfold net_pkt_checked_validate_eth_typed
      simp only [show ¬ (slen < 14) by omega, h0, Bool.not_true, Bool.false_eq_true,
                 show ¬ (slen - 14 < 4) by omega, h1, show slen - 18 < 4 by omega, ↓reduceDIte]
    · intro h0 h22 h1 h2; unfold net_pkt_checked_validate_eth_typed
      simp only [show ¬ (slen < 14) by omega, h0, Bool.not_true, Bool.false_eq_true,
                 show ¬ (slen - 14 < 4) by omega, h1, show ¬ (slen - 18 < 4) by omega, h2, ↓reduceDIte]
    · intro h0 h22 h1 h2; unfold net_pkt_checked_validate_eth_typed
      simp only [show ¬ (slen < 14) by omega, h0, Bool.not_true, Bool.false_eq_true,
                 show ¬ (slen - 14 < 4) by omega, h1, show ¬ (slen - 18 < 4) by omega, h2, ↓reduceDIte]
  · intro hm hf0 hf1 he ht hp hsp
    have hfv : net_pkt_checked_net_pkt_flags_valid_p_typed flags = true := by
      unfold net_pkt_checked_net_pkt_flags_valid_p_typed
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    constructor
    · intro hbit
      unfold net_pkt_checked_net_pkt_validate_into_typed
      simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hfv, Bool.not_true, Bool.false_eq_true,
                 show ¬ (max_ext ≤ 0) by omega, show ¬ (max_tcp_opts ≤ 0) by omega,
                 show ¬ (max_pay ≤ 0) by omega, hsp, hbit, ↓reduceDIte]
    · intro hbit
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h1; unfold net_pkt_checked_net_pkt_validate_into_typed
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hfv, Bool.not_true, Bool.false_eq_true,
                   show ¬ (max_ext ≤ 0) by omega, show ¬ (max_tcp_opts ≤ 0) by omega,
                   show ¬ (max_pay ≤ 0) by omega, hsp, hbit, h1, ↓reduceDIte]
      · intro h1 hv4; unfold net_pkt_checked_net_pkt_validate_into_typed
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hfv, Bool.not_true, Bool.false_eq_true,
                   show ¬ (max_ext ≤ 0) by omega, show ¬ (max_tcp_opts ≤ 0) by omega,
                   show ¬ (max_pay ≤ 0) by omega, hsp, hbit, show ¬ (slen < 1) by omega, hv4, ↓reduceDIte]
      · intro h1 hv6; unfold net_pkt_checked_net_pkt_validate_into_typed
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hfv, Bool.not_true, Bool.false_eq_true,
                   show ¬ (max_ext ≤ 0) by omega, show ¬ (max_tcp_opts ≤ 0) by omega,
                   show ¬ (max_pay ≤ 0) by omega, hsp, hbit, show ¬ (slen < 1) by omega,
                   hv6, show (6 : Int) ≠ 4 by omega, ↓reduceDIte]
      · intro h1 hv4 hv6; unfold net_pkt_checked_net_pkt_validate_into_typed
        simp only [show ¬ (aI64VecLenTyped mt < 10) by omega, hfv, Bool.not_true, Bool.false_eq_true,
                   show ¬ (max_ext ≤ 0) by omega, show ¬ (max_tcp_opts ≤ 0) by omega,
                   show ¬ (max_pay ≤ 0) by omega, hsp, hbit, show ¬ (slen < 1) by omega,
                   hv4, hv6, ↓reduceDIte]

/-! ## Section 5: L3 IPv4 (RFC 791) Framing, Options TLV & Fragmentation -/

theorem net_pkt_ipv4_opts_loop_universal (buf : List Int) (cur opt_end rem : Int) (hrem : rem ≥ 0) :
    (cur ≥ opt_end → net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = 0) ∧
    (cur < opt_end → rem = 0 →
      net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = -5) ∧
    (cur < opt_end → ∀ (hrpos : 0 < rem),
      let kind := net_pkt_checked_get_u8_typed buf cur
      (kind = 0 → net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = 0) ∧
      (kind = 1 → net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem =
        net_pkt_checked_check_ipv4_opts_loop_typed buf (cur + 1) opt_end (rem - 1) (by omega)) ∧
      (kind ≠ 0 → kind ≠ 1 → opt_end - cur < 2 →
        net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = -5) ∧
      (kind ≠ 0 → kind ≠ 1 → 2 ≤ opt_end - cur →
        let olen := net_pkt_checked_get_u8_typed buf (cur + 1)
        ((olen < 2 ∨ olen > opt_end - cur) →
          net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = -5) ∧
        (2 ≤ olen → olen ≤ opt_end - cur →
          net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem =
            net_pkt_checked_check_ipv4_opts_loop_typed buf (cur + olen) opt_end (rem - 1) (by omega)))) ∧
    (net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = 0 ∨
      net_pkt_checked_check_ipv4_opts_loop_typed buf cur opt_end rem hrem = -5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hge; rw [net_pkt_checked_check_ipv4_opts_loop_typed]; simp only [hge, ↓reduceDIte]
  · intro hlt hr0; rw [net_pkt_checked_check_ipv4_opts_loop_typed]
    simp only [show ¬ (cur ≥ opt_end) by omega, show rem ≤ 0 by omega, ↓reduceDIte]
  · intro hlt hrpos; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk0; rw [net_pkt_checked_check_ipv4_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega, hk0, ↓reduceDIte]
    · intro hk1; rw [net_pkt_checked_check_ipv4_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                 hk1, show (1 : Int) ≠ 0 by omega, ↓reduceDIte]
    · intro hk0 hk1 hshort; rw [net_pkt_checked_check_ipv4_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                 hk0, hk1, hshort, ↓reduceDIte]
    · intro hk0 hk1 h2
      constructor
      · intro hbad; rw [net_pkt_checked_check_ipv4_opts_loop_typed]
        simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                   hk0, hk1, show ¬ (opt_end - cur < 2) by omega, ↓reduceDIte]
        simp only [show ((decide (net_pkt_checked_get_u8_typed buf (cur + 1) < 2)) ||
                         (decide (net_pkt_checked_get_u8_typed buf (cur + 1) > opt_end - cur))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad, ↓reduceDIte]
      · intro hlo hhi; rw [net_pkt_checked_check_ipv4_opts_loop_typed]
        simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                   hk0, hk1, show ¬ (opt_end - cur < 2) by omega, ↓reduceDIte]
        simp only [show ((decide (net_pkt_checked_get_u8_typed buf (cur + 1) < 2)) ||
                         (decide (net_pkt_checked_get_u8_typed buf (cur + 1) > opt_end - cur))) = false by
                     simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
                   Bool.false_eq_true, ↓reduceDIte]
  · induction hn : rem.toNat generalizing cur rem with
    | zero =>
      rw [net_pkt_checked_check_ipv4_opts_loop_typed]
      split; · exact Or.inl rfl
      simp only [show rem ≤ 0 by omega, ↓reduceDIte]; exact Or.inr trivial
    | succ k ih =>
      rw [net_pkt_checked_check_ipv4_opts_loop_typed]
      split; · exact Or.inl rfl
      split; · exact Or.inr rfl
      dsimp only
      split; · exact Or.inl rfl
      split; · exact ih (cur + 1) (rem - 1) (by omega) (by omega)
      split; · exact Or.inr rfl
      split; · exact Or.inr rfl
      exact ih (cur + net_pkt_checked_get_u8_typed buf (cur + 1)) (rem - 1) (by omega) (by omega)

theorem net_pkt_validate_ipv4_errors_universal
    (buf mt : List Int) (off l3_off avail vlans flags max_tcp_opts max_pay : Int) :
    (avail < 20 →
      net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
        net_pkt_checked_meta_fail_typed mt (-2)) ∧
    (20 ≤ avail →
      let p3 := off + l3_off
      let vihl := net_pkt_checked_get_u8_typed buf p3
      let ver := aFxShrInt vihl 4
      let ihl := aFxAndInt vihl 15
      let ihl_bytes := ihl * 4
      let tot_len := net_pkt_checked_get_be16_typed buf (p3 + 2)
      let ff := net_pkt_checked_get_be16_typed buf (p3 + 6)
      let mf := aFxAndInt (aFxShrInt ff 13) 1
      let frag_off := aFxAndInt ff 8191
      let is_frag := decide (mf = 1) || !(decide (frag_off = 0))
      (ver ≠ 4 →
        net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-3)) ∧
      (ver = 4 → (ihl < 5 ∨ ihl_bytes > avail ∨ tot_len < ihl_bytes ∨ tot_len > avail) →
        net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-4)) ∧
      (ver = 4 → ∀ (hi5 : 5 ≤ ihl), ihl_bytes ≤ avail → ihl_bytes ≤ tot_len → tot_len ≤ avail →
        (net_pkt_checked_flag_set_p_typed flags 2 = true →
          net_pkt_checked_net_ipv4_checksum_typed buf p3 ihl_bytes ≠ 0 →
          net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
            net_pkt_checked_meta_fail_typed mt (-5)) ∧
        ((net_pkt_checked_flag_set_p_typed flags 2 = false ∨
            net_pkt_checked_net_ipv4_checksum_typed buf p3 ihl_bytes = 0) →
          (ihl > 5 → net_pkt_checked_flag_set_p_typed flags 8 = true →
            net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
              net_pkt_checked_meta_fail_typed mt (-7)) ∧
          (ihl > 5 → net_pkt_checked_flag_set_p_typed flags 8 = false →
            net_pkt_checked_check_ipv4_opts_loop_typed buf (p3 + 20) (p3 + ihl_bytes) (ihl_bytes - 20) (by omega) < 0 →
            net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
              net_pkt_checked_meta_fail_typed mt (-5)) ∧
          ((ihl ≤ 5 ∨ (net_pkt_checked_flag_set_p_typed flags 8 = false ∧
              net_pkt_checked_check_ipv4_opts_loop_typed buf (p3 + 20) (p3 + ihl_bytes) (ihl_bytes - 20) (by omega) ≥ 0)) →
            (is_frag = true → net_pkt_checked_flag_set_p_typed flags 4 = true →
              net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
                net_pkt_checked_meta_fail_typed mt (-6)) ∧
            ((is_frag = false ∨ net_pkt_checked_flag_set_p_typed flags 4 = false) →
              (mf = 1 → Int.fmod (tot_len - ihl_bytes) 8 ≠ 0 →
                net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
                  net_pkt_checked_meta_fail_typed mt (-6)) ∧
              ((mf ≠ 1 ∨ Int.fmod (tot_len - ihl_bytes) 8 = 0) →
                (is_frag = true → frag_off * 8 + ihl_bytes + (tot_len - ihl_bytes) > 65535 →
                  net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
                    net_pkt_checked_meta_fail_typed mt (-6)) ∧
                ((is_frag = false ∨ frag_off * 8 + ihl_bytes + (tot_len - ihl_bytes) ≤ 65535) →
                  net_pkt_checked_get_u8_typed buf (p3 + 9) = 6 → frag_off = 1 →
                  net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
                    net_pkt_checked_meta_fail_typed mt (-6)))))))) := by
  constructor
  · intro hlt; unfold net_pkt_checked_validate_ipv4_typed; simp only [hlt, ↓reduceDIte]
  · intro h20; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro hv; unfold net_pkt_checked_validate_ipv4_typed
      simp only [show ¬ (avail < 20) by omega, hv, decide_false, Bool.not_false, ↓reduceDIte]
    · intro hv hlen; unfold net_pkt_checked_validate_ipv4_typed
      simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
      simp only [show ((((decide (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 < 5)) ||
                         (decide (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 > avail))) ||
                        (decide (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) <
                          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4))) ||
                       (decide (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) > avail))) = true by
                   simp only [Bool.or_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
    · intro hv hi5 hia hti hta
      have hlen_ok : ((((decide (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 < 5)) ||
                         (decide (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 > avail))) ||
                        (decide (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) <
                          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4))) ||
                       (decide (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) > avail))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      constructor
      · intro hf2 hcs
        unfold net_pkt_checked_validate_ipv4_typed
        simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                   hlen_ok, hf2, hcs, decide_false, Bool.not_false, ↓reduceDIte]
      · intro hcsok
        have hcs_false : (if _h : net_pkt_checked_flag_set_p_typed flags 2 = true then
            !(decide (net_pkt_checked_net_ipv4_checksum_typed buf (off + l3_off)
              (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) = 0))
            else false) = false := by
          rcases hcsok with h | h
          · simp only [h, Bool.false_eq_true, ↓reduceDIte]
          · simp only [h, decide_true, Bool.not_true]; split <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · intro hi8 hf8
          unfold net_pkt_checked_validate_ipv4_typed
          simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                     hlen_ok, hcs_false, hi8, hf8, ↓reduceDIte]
        · intro hi8 hf8 hopt
          unfold net_pkt_checked_validate_ipv4_typed
          simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                     hlen_ok, hcs_false, hi8, hf8, hopt, decide_true, ↓reduceDIte]
        · intro hoptok
          have hopt8 : (if _h : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5 then
              net_pkt_checked_flag_set_p_typed flags 8 else false) = false := by
            rcases hoptok with h | ⟨h8, _⟩
            · simp only [show ¬ (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5) by omega, ↓reduceDIte]
            · split <;> simp only [h8]
          have hopt5 : (if _h : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5 then
              decide (net_pkt_checked_check_ipv4_opts_loop_typed buf (off + l3_off + 20)
                (off + l3_off + aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4)
                (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 - 20) < 0)
              else false) = false := by
            rcases hoptok with h | ⟨_, ho⟩
            · simp only [show ¬ (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5) by omega, ↓reduceDIte]
            · split
              · simp only [decide_eq_false_iff_not]; omega
              · rfl
          constructor
          · intro hfrag hf4
            unfold net_pkt_checked_validate_ipv4_typed
            simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                       hlen_ok, hcs_false, hopt8, hopt5, hfrag, hf4, ↓reduceDIte]
          · intro hf4ok
            have hf4_false : (if _h : (decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) ||
                !(decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 0))) = true then
                net_pkt_checked_flag_set_p_typed flags 4 else false) = false := by
              rcases hf4ok with h | h
              · simp only [h, Bool.false_eq_true, ↓reduceDIte]
              · split <;> simp only [h]
            constructor
            · intro hmf hmod
              unfold net_pkt_checked_validate_ipv4_typed
              simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                         hlen_ok, hcs_false, hopt8, hopt5, hf4_false, hmf, hmod, decide_false,
                         Bool.not_false, Bool.and_self, ↓reduceDIte]
              repeat (first | rfl | split)
            · intro hmfok
              have hmf_false : (decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) &&
                  !(decide (Int.fmod (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                    aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) 8 = 0))) = false := by
                rcases hmfok with h | h
                · simp only [h, decide_false, Bool.false_and]
                · simp only [h, decide_true, Bool.not_true, Bool.and_false]
              constructor
              · intro hfrag hov
                unfold net_pkt_checked_validate_ipv4_typed
                simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                           hlen_ok, hcs_false, hopt8, hopt5, hf4_false, hmf_false, hfrag, Bool.true_and,
                           show decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 * 8 +
                             aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 +
                             (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                               aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) > 65535) = true by
                             simp only [decide_eq_true_eq]; exact hov, ↓reduceDIte]
                split <;> rfl
              · intro hovok hp6 hfo1
                have hov_false : ((decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) ||
                    !(decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 0))) &&
                    decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 * 8 +
                      aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 +
                      (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                        aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) > 65535)) = false := by
                  rcases hovok with h | h
                  · simp only [h, Bool.false_and]
                  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
                unfold net_pkt_checked_validate_ipv4_typed
                simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                           hlen_ok, hcs_false, hopt8, hopt5, hf4_false, hmf_false, hov_false,
                           hp6, hfo1, Bool.and_self, ↓reduceDIte]
                repeat (first | rfl | split)

theorem net_pkt_validate_ipv4_dispatch_universal
    (buf mt : List Int) (off l3_off avail vlans flags max_tcp_opts max_pay : Int)
    (h20 : 20 ≤ avail)
    (hv : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 4 = 4)
    (hi5 : 5 ≤ aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15)
    (hia : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 ≤ avail)
    (hti : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 ≤
      net_pkt_checked_get_be16_typed buf (off + l3_off + 2))
    (hta : net_pkt_checked_get_be16_typed buf (off + l3_off + 2) ≤ avail)
    (hcs : net_pkt_checked_flag_set_p_typed flags 2 = false ∨
      net_pkt_checked_net_ipv4_checksum_typed buf (off + l3_off)
        (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) = 0)
    (hopt : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 ≤ 5 ∨
      (net_pkt_checked_flag_set_p_typed flags 8 = false ∧
        net_pkt_checked_check_ipv4_opts_loop_typed buf (off + l3_off + 20)
          (off + l3_off + aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4)
          (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 - 20) (by omega) ≥ 0))
    (hfrag : (decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) ||
        !(decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 0))) = false ∨
      (net_pkt_checked_flag_set_p_typed flags 4 = false ∧
        (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 ≠ 1 ∨
          Int.fmod (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
            aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) 8 = 0) ∧
        aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 * 8 +
          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 +
          (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
            aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) ≤ 65535 ∧
        (net_pkt_checked_get_u8_typed buf (off + l3_off + 9) ≠ 6 ∨
          aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 ≠ 1))) :
    let ihl_bytes := aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4
    let tot_len := net_pkt_checked_get_be16_typed buf (off + l3_off + 2)
    let proto := net_pkt_checked_get_u8_typed buf (off + l3_off + 9)
    let mf := aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1
    let frag_off := aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191
    net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt =
      net_pkt_checked_validate_l4_typed buf off 4 proto vlans l3_off (l3_off + ihl_bytes)
        (tot_len - ihl_bytes) tot_len avail (!(decide (frag_off = 0)))
        (decide (frag_off = 0) && decide (mf = 1)) flags max_tcp_opts max_pay mt := by
  dsimp only
  have hlen_ok : ((((decide (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 < 5)) ||
                     (decide (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 > avail))) ||
                    (decide (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) <
                      aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4))) ||
                   (decide (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) > avail))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hcs_false : (if _h : net_pkt_checked_flag_set_p_typed flags 2 = true then
      !(decide (net_pkt_checked_net_ipv4_checksum_typed buf (off + l3_off)
        (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) = 0))
      else false) = false := by
    rcases hcs with h | h
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]
    · simp only [h, decide_true, Bool.not_true]; split <;> rfl
  have hopt8 : (if _h : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5 then
      net_pkt_checked_flag_set_p_typed flags 8 else false) = false := by
    rcases hopt with h | ⟨h8, _⟩
    · simp only [show ¬ (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5) by omega, ↓reduceDIte]
    · split <;> simp only [h8]
  have hopt5 : (if _h : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5 then
      decide (net_pkt_checked_check_ipv4_opts_loop_typed buf (off + l3_off + 20)
        (off + l3_off + aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4)
        (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 - 20) < 0)
      else false) = false := by
    rcases hopt with h | ⟨_, ho⟩
    · simp only [show ¬ (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5) by omega, ↓reduceDIte]
    · split
      · simp only [decide_eq_false_iff_not]; omega
      · rfl
  have hf4 : (if _h : (decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) ||
      !(decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 0))) = true then
      net_pkt_checked_flag_set_p_typed flags 4 else false) = false := by
    rcases hfrag with h | ⟨h4, _⟩
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]
    · split <;> simp only [h4]
  have hmf : (decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) &&
      !(decide (Int.fmod (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
        aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) 8 = 0))) = false := by
    rcases hfrag with h | ⟨_, hmf_ok, _, _⟩
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at h
      simp only [h.1, decide_false, Bool.false_and]
    · rcases hmf_ok with h | h
      · simp only [h, decide_false, Bool.false_and]
      · simp only [h, decide_true, Bool.not_true, Bool.and_false]
  have hfov : ((decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) ||
      !(decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 0))) &&
      decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 * 8 +
        aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 +
        (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) > 65535)) = false := by
    rcases hfrag with h | ⟨_, _, hle, _⟩
    · simp only [h, Bool.false_and]
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
  have h1858 : (decide (net_pkt_checked_get_u8_typed buf (off + l3_off + 9) = 6) &&
      decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 1)) = false := by
    rcases hfrag with h | ⟨_, _, _, hok⟩
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at h
      simp only [h.2, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.and_false]
    · rcases hok with h | h
      · simp only [h, decide_false, Bool.false_and]
      · simp only [h, decide_false, Bool.and_false]
  unfold net_pkt_checked_validate_ipv4_typed
  simp only [show ¬ (avail < 20) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
             hlen_ok, hcs_false, hopt8, hopt5, hf4, hmf, hfov, h1858, ↓reduceDIte]

/-! ## Section 6: L3 IPv6 (RFC 8200) Framing & Bounded Extension-Header Chain -/

theorem net_pkt_ipv6_ext_hdr_pred_and_validate_ipv6_universal
    (buf mt : List Int) (off l3_off avail vlans flags max_ext max_tcp_opts max_pay nh : Int) :
    (net_pkt_checked_ipv6_ext_hdr_p_typed nh = true ↔ nh = 0 ∨ nh = 43 ∨ nh = 44 ∨ nh = 60) ∧
    (avail < 40 →
      net_pkt_checked_validate_ipv6_typed buf off l3_off avail vlans flags max_ext max_tcp_opts max_pay mt =
        net_pkt_checked_meta_fail_typed mt (-2)) ∧
    (40 ≤ avail →
      let p3 := off + l3_off
      let ver := aFxShrInt (net_pkt_checked_get_u8_typed buf p3) 4
      let plen := net_pkt_checked_get_be16_typed buf (p3 + 4)
      let nh0 := net_pkt_checked_get_u8_typed buf (p3 + 6)
      (ver ≠ 6 →
        net_pkt_checked_validate_ipv6_typed buf off l3_off avail vlans flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-3)) ∧
      (ver = 6 → plen > avail - 40 →
        net_pkt_checked_validate_ipv6_typed buf off l3_off avail vlans flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_meta_fail_typed mt (-4)) ∧
      (ver = 6 → plen ≤ avail - 40 →
        net_pkt_checked_validate_ipv6_typed buf off l3_off avail vlans flags max_ext max_tcp_opts max_pay mt =
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off (p3 + 40) ((p3 + 40) + plen)
            nh0 0 0 vlans (40 + plen) avail flags max_ext max_tcp_opts max_pay (plen + 1)
            mt (by have := get_be16_bounds buf (p3 + 4); omega))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold net_pkt_checked_ipv6_ext_hdr_p_typed
    simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  · intro hlt; unfold net_pkt_checked_validate_ipv6_typed; simp only [hlt, ↓reduceDIte]
  · intro h40; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro hv; unfold net_pkt_checked_validate_ipv6_typed
      simp only [show ¬ (avail < 40) by omega, hv, decide_false, Bool.not_false, ↓reduceDIte]
    · intro hv hp; unfold net_pkt_checked_validate_ipv6_typed
      simp only [show ¬ (avail < 40) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                 hp, ↓reduceDIte]
    · intro hv hp; unfold net_pkt_checked_validate_ipv6_typed
      simp only [show ¬ (avail < 40) by omega, hv, decide_true, Bool.not_true, Bool.false_eq_true,
                 show ¬ (net_pkt_checked_get_be16_typed buf (off + l3_off + 4) > avail - 40) by omega,
                 ↓reduceDIte]

theorem net_pkt_walk_ipv6_ext_errors_universal
    (buf mt : List Int) (off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail flags max_ext max_tcp_opts max_pay rem : Int)
    (hrem : rem ≥ 0) :
    (net_pkt_checked_ipv6_ext_hdr_p_typed nh = false →
      net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
        flags max_ext max_tcp_opts max_pay rem mt hrem =
      net_pkt_checked_validate_l4_typed buf off 6 nh vlans l3_off (cur - off) (l3_end - cur)
        l3_tot avail false (decide (Int.fmod (Int.fdiv seen 16) 2 = 1)) flags max_tcp_opts max_pay mt) ∧
    (net_pkt_checked_ipv6_ext_hdr_p_typed nh = true →
      (rem = 0 →
        net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
          flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-7)) ∧
      (0 < rem → nh = 44 →
        let ffield := net_pkt_checked_get_be16_typed buf (cur + 2)
        let foff := aFxShrInt ffield 3
        let mflag := Int.fmod ffield 2
        let unfrag := cur - (off + l3_off + 40)
        (aFxAndInt seen 2 ≠ 0 →
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
            flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-6)) ∧
        (aFxAndInt seen 2 = 0 → net_pkt_checked_flag_set_p_typed flags 4 = true →
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
            flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-6)) ∧
        (aFxAndInt seen 2 = 0 → net_pkt_checked_flag_set_p_typed flags 4 = false → l3_end - cur < 8 →
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
            flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-6)) ∧
        (aFxAndInt seen 2 = 0 → net_pkt_checked_flag_set_p_typed flags 4 = false → 8 ≤ l3_end - cur →
          (net_pkt_checked_flag_set_p_typed flags 8 = true ∨ ext_cnt ≥ max_ext) →
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
            flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-7)) ∧
        (aFxAndInt seen 2 = 0 → net_pkt_checked_flag_set_p_typed flags 4 = false → 8 ≤ l3_end - cur →
          net_pkt_checked_flag_set_p_typed flags 8 = false → ext_cnt < max_ext →
          ((mflag = 1 ∧ Int.fmod (l3_end - cur - 8) 8 ≠ 0) ∨ foff * 8 + unfrag + (l3_end - cur - 8) > 65535) →
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
            flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-6))) ∧
      (0 < rem → nh ≠ 44 →
        ((net_pkt_checked_flag_set_p_typed flags 8 = true ∨ ext_cnt ≥ max_ext ∨
          (nh = 0 ∧ ext_cnt ≠ 0) ∨ (nh = 43 ∧ aFxAndInt seen 1 ≠ 0) ∨ (nh = 60 ∧ aFxAndInt seen 8 ≠ 0) ∨
          l3_end - cur < 8 ∨ (net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8 > l3_end - cur ∨
          (nh = 43 ∧ net_pkt_checked_get_u8_typed buf (cur + 2) = 0)) →
          net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
            flags max_ext max_tcp_opts max_pay rem mt hrem = net_pkt_checked_meta_fail_typed mt (-7)))) := by
  constructor
  · intro hne; rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
    simp only [hne, Bool.not_false, ↓reduceDIte]
  · intro hext
    refine ⟨?_, ?_, ?_⟩
    · intro hr0; rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
      simp only [hext, Bool.not_true, Bool.false_eq_true, show rem ≤ 0 by omega, ↓reduceDIte]
    · intro hrpos h44; dsimp only
      have h44_ext : net_pkt_checked_ipv6_ext_hdr_p_typed 44 = true := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hdup
        have hferr : net_pkt_checked_ipv6_frag_check_err_typed seen flags ext_cnt max_ext (l3_end - cur)
            (cur - (off + l3_off + 40)) (net_pkt_checked_get_be16_typed buf (cur + 2)) = -6 := by
          unfold net_pkt_checked_ipv6_frag_check_err_typed
          simp only [hdup, decide_false, Bool.not_false, ↓reduceDIte]
        rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
        simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                   hferr, show (-6 : Int) < 0 by omega, ↓reduceDIte]
      · intro hdup hf4
        have hferr : net_pkt_checked_ipv6_frag_check_err_typed seen flags ext_cnt max_ext (l3_end - cur)
            (cur - (off + l3_off + 40)) (net_pkt_checked_get_be16_typed buf (cur + 2)) = -6 := by
          unfold net_pkt_checked_ipv6_frag_check_err_typed
          simp only [hdup, decide_true, Bool.not_true, Bool.false_eq_true, hf4, ↓reduceDIte]
        rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
        simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                   hferr, show (-6 : Int) < 0 by omega, ↓reduceDIte]
      · intro hdup hf4 h8
        have hferr : net_pkt_checked_ipv6_frag_check_err_typed seen flags ext_cnt max_ext (l3_end - cur)
            (cur - (off + l3_off + 40)) (net_pkt_checked_get_be16_typed buf (cur + 2)) = -6 := by
          unfold net_pkt_checked_ipv6_frag_check_err_typed
          simp only [hdup, decide_true, Bool.not_true, Bool.false_eq_true, hf4, h8, ↓reduceDIte]
        rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
        simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                   hferr, show (-6 : Int) < 0 by omega, ↓reduceDIte]
      · intro hdup hf4 h8 h7
        have hferr : net_pkt_checked_ipv6_frag_check_err_typed seen flags ext_cnt max_ext (l3_end - cur)
            (cur - (off + l3_off + 40)) (net_pkt_checked_get_be16_typed buf (cur + 2)) = -7 := by
          unfold net_pkt_checked_ipv6_frag_check_err_typed
          simp only [hdup, decide_true, Bool.not_true, Bool.false_eq_true, hf4,
                     show ¬ (l3_end - cur < 8) by omega, ↓reduceDIte]
          rcases h7 with hf8 | hcnt
          · simp only [hf8, ↓reduceDIte]
          · split; · rfl
            simp only [hcnt, ↓reduceDIte]
        rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
        simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                   hferr, show (-7 : Int) < 0 by omega, ↓reduceDIte]
      · intro hdup hf4 h8 hf8 hcnt hbad
        have hferr : net_pkt_checked_ipv6_frag_check_err_typed seen flags ext_cnt max_ext (l3_end - cur)
            (cur - (off + l3_off + 40)) (net_pkt_checked_get_be16_typed buf (cur + 2)) = -6 := by
          unfold net_pkt_checked_ipv6_frag_check_err_typed
          simp only [hdup, decide_true, Bool.not_true, Bool.false_eq_true, hf4,
                     show ¬ (l3_end - cur < 8) by omega, hf8, show ¬ (ext_cnt ≥ max_ext) by omega, ↓reduceDIte]
          rcases hbad with ⟨hm1, hmod⟩ | hov
          · simp only [hm1, hmod, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceDIte]
          · split; · rfl
            simp only [hov, ↓reduceDIte]
        rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
        simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                   hferr, show (-6 : Int) < 0 by omega, ↓reduceDIte]
    · intro hrpos hne44 hbad
      have heerr : net_pkt_checked_ipv6_ext_check_err_typed nh ext_cnt max_ext seen flags (l3_end - cur)
          ((net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8)
          (net_pkt_checked_get_u8_typed buf (cur + 2)) = -7 := by
        unfold net_pkt_checked_ipv6_ext_check_err_typed
        rcases hbad with hf8 | hcnt | ⟨h0, hne0⟩ | ⟨h43, hs1⟩ | ⟨h60, hs8⟩ | h8 | hlen | ⟨h43, hrh0⟩
        · simp only [hf8, ↓reduceDIte]
        · split; · rfl
          simp only [hcnt, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          simp only [h0, hne0, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          simp only [h43, hs1, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [h60, hs8, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [h8, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [hlen, ↓reduceDIte]
        · split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          split; · rfl
          simp only [h43, hrh0, decide_true, Bool.and_self, ↓reduceDIte]
      rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
      simp only [hext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega, hne44,
                 heerr, show (-7 : Int) < 0 by omega, ↓reduceDIte]

theorem net_pkt_walk_ipv6_ext_step_universal
    (buf mt : List Int) (off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail flags max_ext max_tcp_opts max_pay rem : Int)
    (hrem : rem ≥ 0)
    (hext : net_pkt_checked_ipv6_ext_hdr_p_typed nh = true) (hrpos : 0 < rem)
    (hf8 : net_pkt_checked_flag_set_p_typed flags 8 = false) (hcnt : ext_cnt < max_ext)
    (h8 : 8 ≤ l3_end - cur) :
    (nh = 44 → aFxAndInt seen 2 = 0 → net_pkt_checked_flag_set_p_typed flags 4 = false →
      let ffield := net_pkt_checked_get_be16_typed buf (cur + 2)
      let foff := aFxShrInt ffield 3
      let mflag := Int.fmod ffield 2
      let unfrag := cur - (off + l3_off + 40)
      (mflag ≠ 1 ∨ Int.fmod (l3_end - cur - 8) 8 = 0) →
      foff * 8 + unfrag + (l3_end - cur - 8) ≤ 65535 →
      (foff ≠ 0 →
        net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
          flags max_ext max_tcp_opts max_pay rem mt hrem =
        net_pkt_checked_finish_pkt_typed 6 (net_pkt_checked_get_u8_typed buf cur) vlans l3_off
          (cur + 8 - off) (cur + 8 - off) (l3_end - cur - 8) 0 0 l3_tot avail flags max_pay mt) ∧
      (foff = 0 →
        net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
          flags max_ext max_tcp_opts max_pay rem mt hrem =
        net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off (cur + 8) l3_end
          (net_pkt_checked_get_u8_typed buf cur) (ext_cnt + 1)
          (net_pkt_checked_ipv6_ext_mark_seen_typed 44 seen mflag)
          vlans l3_tot avail flags max_ext max_tcp_opts max_pay (rem - 1) mt (by omega))) ∧
    (nh ≠ 44 →
      (nh ≠ 0 ∨ ext_cnt = 0) →
      (nh ≠ 43 ∨ aFxAndInt seen 1 = 0) →
      (nh ≠ 60 ∨ aFxAndInt seen 8 = 0) →
      let hlen := (net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8
      hlen ≤ l3_end - cur →
      (nh ≠ 43 ∨ net_pkt_checked_get_u8_typed buf (cur + 2) ≠ 0) →
      net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen vlans l3_tot avail
        flags max_ext max_tcp_opts max_pay rem mt hrem =
      net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off (cur + hlen) l3_end
        (net_pkt_checked_get_u8_typed buf cur) (ext_cnt + 1)
        (net_pkt_checked_ipv6_ext_mark_seen_typed nh seen 0)
        vlans l3_tot avail flags max_ext max_tcp_opts max_pay (rem - 1) mt (by omega)) := by
  constructor
  · intro h44 hs2 hf4; dsimp only; intro hmod hov
    have h44_ext : net_pkt_checked_ipv6_ext_hdr_p_typed 44 = true := by decide
    have hferr : net_pkt_checked_ipv6_frag_check_err_typed seen flags ext_cnt max_ext (l3_end - cur)
        (cur - (off + l3_off + 40)) (net_pkt_checked_get_be16_typed buf (cur + 2)) = 0 := by
      unfold net_pkt_checked_ipv6_frag_check_err_typed
      have hm_f : (decide (Int.fmod (net_pkt_checked_get_be16_typed buf (cur + 2)) 2 = 1) &&
          !(decide (Int.fmod (l3_end - cur - 8) 8 = 0))) = false := by
        rcases hmod with h | h
        · simp only [h, decide_false, Bool.false_and]
        · simp only [h, decide_true, Bool.not_true, Bool.and_false]
      simp only [hs2, decide_true, Bool.not_true, Bool.false_eq_true, hf4,
                 show ¬ (l3_end - cur < 8) by omega, hf8, show ¬ (ext_cnt ≥ max_ext) by omega,
                 hm_f, show ¬ (aFxShrInt (net_pkt_checked_get_be16_typed buf (cur + 2)) 3 * 8 + (cur - (off + l3_off + 40)) + (l3_end - cur - 8) > 65535) by omega,
                 ↓reduceDIte]
    constructor
    · intro hnz
      rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
      simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                 hferr, show ¬ ((0 : Int) < 0) by omega, hnz, decide_false, Bool.not_false, ↓reduceDIte]
    · intro hz
      rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
      simp only [h44, h44_ext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega,
                 hferr, show ¬ ((0 : Int) < 0) by omega, hz, decide_true, Bool.not_true, ↓reduceDIte]
  · intro hne44 hhbh hrt hdo; dsimp only; intro hlen hnot_rh0
    have heerr : net_pkt_checked_ipv6_ext_check_err_typed nh ext_cnt max_ext seen flags (l3_end - cur)
        ((net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8)
        (net_pkt_checked_get_u8_typed buf (cur + 2)) = 0 := by
      unfold net_pkt_checked_ipv6_ext_check_err_typed
      have h0_f : (decide (nh = 0) && !(decide (ext_cnt = 0))) = false := by
        rcases hhbh with h | h <;> simp only [h, decide_false, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
      have h43_f : (decide (nh = 43) && !(decide (aFxAndInt seen 1 = 0))) = false := by
        rcases hrt with h | h <;> simp only [h, decide_false, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
      have h60_f : (decide (nh = 60) && !(decide (aFxAndInt seen 8 = 0))) = false := by
        rcases hdo with h | h <;> simp only [h, decide_false, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
      have hrh_f : (decide (nh = 43) && decide (net_pkt_checked_get_u8_typed buf (cur + 2) = 0)) = false := by
        rcases hnot_rh0 with h | h <;> simp only [h, decide_false, Bool.false_and, Bool.and_false]
      simp only [hf8, show ¬ (ext_cnt ≥ max_ext) by omega, h0_f, h43_f, h60_f,
                 show ¬ (l3_end - cur < 8) by omega,
                 show ¬ ((net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8 > l3_end - cur) by omega,
                 hrh_f, Bool.false_eq_true, ↓reduceDIte]
    rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
    simp only [hext, Bool.not_true, Bool.false_eq_true, show ¬ (rem ≤ 0) by omega, hne44,
               heerr, show ¬ ((0 : Int) < 0) by omega, ↓reduceDIte]

/-! ## Section 7: L4 TCP, UDP, ICMPv4/ICMPv6, Finalizer & Diagnostics -/

theorem net_pkt_tcp_flags_illegal_universal (tflags uptr : Int) :
    (net_pkt_checked_tcp_flags_illegal_p_typed tflags uptr = true ↔
      aFxAndInt tflags 3 = 3 ∨
      aFxAndInt tflags 6 = 6 ∨
      aFxAndInt tflags 5 = 5 ∨
      aFxAndInt tflags 63 = 0 ∨
      (aFxAndInt tflags 41 = 41 ∧ aFxAndInt tflags 16 = 0) ∨
      (aFxAndInt tflags 32 ≠ 0 ∧ uptr = 0)) ∧
    net_pkt_checked_tcp_flags_illegal_p_typed 2 uptr = false ∧
    net_pkt_checked_tcp_flags_illegal_p_typed 16 uptr = false ∧
    net_pkt_checked_tcp_flags_illegal_p_typed 18 uptr = false ∧
    net_pkt_checked_tcp_flags_illegal_p_typed 24 uptr = false ∧
    net_pkt_checked_tcp_flags_illegal_p_typed 17 uptr = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold net_pkt_checked_tcp_flags_illegal_p_typed
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
               decide_eq_true_eq, decide_eq_false_iff_not, or_assoc]
  all_goals
    unfold net_pkt_checked_tcp_flags_illegal_p_typed
    have h1 : ∀ (a b : Int), 0 ≤ a → a ≤ 63 → 0 ≤ b → b ≤ 63 → aFxAndInt a b = Int.ofNat (a.toNat &&& b.toNat) := by
      intro a b ha0 ha1 hb0 hb1
      unfold aFxAndInt
      have hma : Int.emod a aFxModVal = a := Int.emod_eq_of_lt ha0 (by unfold aFxModVal; omega)
      have hmb : Int.emod b aFxModVal = b := Int.emod_eq_of_lt hb0 (by unfold aFxModVal; omega)
      rw [hma, hmb]
      have hle : a.toNat &&& b.toNat ≤ 63 := by
        have : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
        omega
      exact fxWrap_of_nonneg (by rw [Int.ofNat_eq_natCast]; omega)
        (by unfold aFxHalf; rw [Int.ofNat_eq_natCast]; omega)
    rw [h1 _ 3 (by omega) (by omega) (by omega) (by omega),
        h1 _ 6 (by omega) (by omega) (by omega) (by omega),
        h1 _ 5 (by omega) (by omega) (by omega) (by omega),
        h1 _ 63 (by omega) (by omega) (by omega) (by omega),
        h1 _ 41 (by omega) (by omega) (by omega) (by omega),
        h1 _ 16 (by omega) (by omega) (by omega) (by omega),
        h1 _ 32 (by omega) (by omega) (by omega) (by omega)]
    rfl

theorem net_pkt_tcp_opts_loop_universal (buf : List Int) (cur opt_end cnt max_opts rem : Int)
    (hrem : rem ≥ 0) :
    (cur ≥ opt_end → net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = 0) ∧
    (cur < opt_end → rem = 0 →
      net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = -9) ∧
    (cur < opt_end → ∀ (hrpos : 0 < rem),
      let kind := net_pkt_checked_get_u8_typed buf cur
      (kind = 0 → net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = 0) ∧
      (kind ≠ 0 → cnt ≥ max_opts →
        net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = -9) ∧
      (kind = 1 → cnt < max_opts →
        net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem =
          net_pkt_checked_check_tcp_opts_loop_typed buf (cur + 1) opt_end (cnt + 1) max_opts (rem - 1) (by omega)) ∧
      (kind ≠ 0 → kind ≠ 1 → cnt < max_opts → opt_end - cur < 2 →
        net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = -9) ∧
      (kind ≠ 0 → kind ≠ 1 → cnt < max_opts → 2 ≤ opt_end - cur →
        let olen := net_pkt_checked_get_u8_typed buf (cur + 1)
        ((olen < 2 ∨ olen > opt_end - cur) →
          net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = -9) ∧
        (2 ≤ olen → olen ≤ opt_end - cur →
          net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem =
            net_pkt_checked_check_tcp_opts_loop_typed buf (cur + olen) opt_end (cnt + 1) max_opts (rem - 1) (by omega)))) ∧
    (net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = 0 ∨
      net_pkt_checked_check_tcp_opts_loop_typed buf cur opt_end cnt max_opts rem hrem = -9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hge; rw [net_pkt_checked_check_tcp_opts_loop_typed]; simp only [hge, ↓reduceDIte]
  · intro hlt hr0; rw [net_pkt_checked_check_tcp_opts_loop_typed]
    simp only [show ¬ (cur ≥ opt_end) by omega, show rem ≤ 0 by omega, ↓reduceDIte]
  · intro hlt hrpos; dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hk0; rw [net_pkt_checked_check_tcp_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega, hk0, ↓reduceDIte]
    · intro hk0 hcnt; rw [net_pkt_checked_check_tcp_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega, hk0, hcnt, ↓reduceDIte]
    · intro hk1 hcnt; rw [net_pkt_checked_check_tcp_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                 hk1, show (1 : Int) ≠ 0 by omega, show ¬ (cnt ≥ max_opts) by omega, ↓reduceDIte]
    · intro hk0 hk1 hcnt hshort; rw [net_pkt_checked_check_tcp_opts_loop_typed]
      simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                 hk0, hk1, show ¬ (cnt ≥ max_opts) by omega, hshort, ↓reduceDIte]
    · intro hk0 hk1 hcnt h2
      constructor
      · intro hbad; rw [net_pkt_checked_check_tcp_opts_loop_typed]
        simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                   hk0, hk1, show ¬ (cnt ≥ max_opts) by omega, show ¬ (opt_end - cur < 2) by omega, ↓reduceDIte]
        simp only [show ((decide (net_pkt_checked_get_u8_typed buf (cur + 1) < 2)) ||
                         (decide (net_pkt_checked_get_u8_typed buf (cur + 1) > opt_end - cur))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad, ↓reduceDIte]
      · intro hlo hhi; rw [net_pkt_checked_check_tcp_opts_loop_typed]
        simp only [show ¬ (cur ≥ opt_end) by omega, show ¬ (rem ≤ 0) by omega,
                   hk0, hk1, show ¬ (cnt ≥ max_opts) by omega, show ¬ (opt_end - cur < 2) by omega, ↓reduceDIte]
        simp only [show ((decide (net_pkt_checked_get_u8_typed buf (cur + 1) < 2)) ||
                         (decide (net_pkt_checked_get_u8_typed buf (cur + 1) > opt_end - cur))) = false by
                     simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
                   Bool.false_eq_true, ↓reduceDIte]
  · induction hn : rem.toNat generalizing cur cnt rem with
    | zero =>
      rw [net_pkt_checked_check_tcp_opts_loop_typed]
      split; · exact Or.inl rfl
      simp only [show rem ≤ 0 by omega, ↓reduceDIte]; exact Or.inr trivial
    | succ k ih =>
      rw [net_pkt_checked_check_tcp_opts_loop_typed]
      split; · exact Or.inl rfl
      split; · exact Or.inr rfl
      dsimp only
      split; · exact Or.inl rfl
      split; · exact Or.inr rfl
      split; · exact ih (cur + 1) (cnt + 1) (rem - 1) (by omega) (by omega)
      split; · exact Or.inr rfl
      split; · exact Or.inr rfl
      exact ih (cur + net_pkt_checked_get_u8_typed buf (cur + 1)) (cnt + 1) (rem - 1) (by omega) (by omega)

theorem net_pkt_finish_pkt_universal
    (ip_ver proto vlans l3_off l4_off pay_off pay_len sport dport l3_tot avail flags max_pay : Int)
    (mt : List Int) :
    (net_pkt_checked_flag_set_p_typed flags 32 = true → l3_tot ≠ avail →
      net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off pay_off pay_len sport dport
        l3_tot avail flags max_pay mt = net_pkt_checked_meta_fail_typed mt (-10)) ∧
    ((net_pkt_checked_flag_set_p_typed flags 32 = false ∨ l3_tot = avail) →
      (pay_len > max_pay →
        net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off pay_off pay_len sport dport
          l3_tot avail flags max_pay mt = net_pkt_checked_meta_fail_typed mt (-11)) ∧
      (pay_len ≤ max_pay →
        net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off pay_off pay_len sport dport
          l3_tot avail flags max_pay mt =
        net_pkt_checked_meta_write_typed mt 0 ip_ver proto vlans l3_off l4_off pay_off pay_len sport dport)) := by
  constructor
  · intro hf32 hne; unfold net_pkt_checked_finish_pkt_typed
    simp only [hf32, hne, decide_false, Bool.not_false, Bool.and_self, ↓reduceDIte]
  · intro htr
    have htr_f : ((net_pkt_checked_flag_set_p_typed flags 32) && (!(decide (l3_tot = avail)))) = false := by
      rcases htr with h | h <;> simp only [h, Bool.false_and, decide_true, Bool.not_true, Bool.and_false]
    constructor
    · intro hgt; unfold net_pkt_checked_finish_pkt_typed
      simp only [htr_f, Bool.false_eq_true, hgt, ↓reduceDIte]
    · intro hle; unfold net_pkt_checked_finish_pkt_typed
      simp only [htr_f, Bool.false_eq_true, show ¬ (pay_len > max_pay) by omega, ↓reduceDIte]

theorem net_pkt_validate_l4_universal
    (buf mt : List Int) (off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail flags max_tcp_opts max_pay : Int)
    (ff : Bool) :
    (net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail true ff
        flags max_tcp_opts max_pay mt =
      net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off l4_off l4_len 0 0
        l3_tot avail flags max_pay mt) ∧
    (ip_ver = 6 → proto = 59 →
      (net_pkt_checked_flag_set_p_typed flags 32 = true → l4_len > 0 →
        net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
          flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-10)) ∧
      ((net_pkt_checked_flag_set_p_typed flags 32 = false ∨ l4_len ≤ 0) →
        net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
          flags max_tcp_opts max_pay mt =
        net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off l4_off 0 0 0
          l3_tot avail flags max_pay mt)) ∧
    (proto = 17 →
      (l4_len < 8 →
        net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
          flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-8)) ∧
      (8 ≤ l4_len →
        let p4 := off + l4_off
        let sport := net_pkt_checked_get_be16_typed buf p4
        let dport := net_pkt_checked_get_be16_typed buf (p4 + 2)
        let ulen := net_pkt_checked_get_be16_typed buf (p4 + 4)
        (ff = true →
          ((ulen < 8 ∨ ulen < l4_len) →
            net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
              flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-8)) ∧
          (8 ≤ ulen → l4_len ≤ ulen →
            net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
              flags max_tcp_opts max_pay mt =
            net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off (l4_off + 8) (l4_len - 8)
              sport dport l3_tot avail flags max_pay mt)) ∧
        (ff = false →
          ((ulen < 8 ∨ ulen > l4_len ∨ (net_pkt_checked_flag_set_p_typed flags 32 = true ∧ ulen ≠ l4_len)) →
            net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
              flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-8)) ∧
          (8 ≤ ulen → ulen ≤ l4_len →
            (net_pkt_checked_flag_set_p_typed flags 32 = false ∨ ulen = l4_len) →
            net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
              flags max_tcp_opts max_pay mt =
            net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off (l4_off + 8) (ulen - 8)
              sport dport l3_tot avail flags max_pay mt)))) ∧
    (proto = 6 →
      (l4_len < 20 →
        net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
          flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-9)) ∧
      (20 ≤ l4_len →
        let p4 := off + l4_off
        let sport := net_pkt_checked_get_be16_typed buf p4
        let dport := net_pkt_checked_get_be16_typed buf (p4 + 2)
        let doff := aFxShrInt (net_pkt_checked_get_u8_typed buf (p4 + 12)) 4
        let doff_bytes := doff * 4
        let tflags := net_pkt_checked_get_u8_typed buf (p4 + 13)
        let uptr := net_pkt_checked_get_be16_typed buf (p4 + 18)
        ((doff < 5 ∨ doff_bytes > l4_len) →
          net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
            flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-9)) ∧
        (5 ≤ doff → doff_bytes ≤ l4_len →
          net_pkt_checked_flag_set_p_typed flags 16 = true →
          net_pkt_checked_tcp_flags_illegal_p_typed tflags uptr = true →
          net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
            flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-9)) ∧
        (∀ (hd5 : 5 ≤ doff), doff_bytes ≤ l4_len →
          (net_pkt_checked_flag_set_p_typed flags 16 = false ∨
            net_pkt_checked_tcp_flags_illegal_p_typed tflags uptr = false) →
          (doff > 5 →
            net_pkt_checked_check_tcp_opts_loop_typed buf (p4 + 20) (p4 + doff_bytes) 0 max_tcp_opts (doff_bytes - 20) (by omega) < 0 →
            net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
              flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-9)) ∧
          ((doff ≤ 5 ∨
              net_pkt_checked_check_tcp_opts_loop_typed buf (p4 + 20) (p4 + doff_bytes) 0 max_tcp_opts (doff_bytes - 20) (by omega) ≥ 0) →
            net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
              flags max_tcp_opts max_pay mt =
            net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off (l4_off + doff_bytes)
              (l4_len - doff_bytes) sport dport l3_tot avail flags max_pay mt)))) ∧
    (((ip_ver = 4 ∧ proto = 1) ∨ (ip_ver = 6 ∧ proto = 58)) →
      (l4_len < 8 →
        net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
          flags max_tcp_opts max_pay mt = net_pkt_checked_meta_fail_typed mt (-8)) ∧
      (8 ≤ l4_len →
        net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
          flags max_tcp_opts max_pay mt =
        net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off (l4_off + 8) (l4_len - 8)
          (net_pkt_checked_get_u8_typed buf (off + l4_off))
          (net_pkt_checked_get_u8_typed buf (off + l4_off + 1))
          l3_tot avail flags max_pay mt)) ∧
    ((ip_ver ≠ 6 ∨ proto ≠ 59) → proto ≠ 17 → proto ≠ 6 →
      (ip_ver ≠ 4 ∨ proto ≠ 1) → (ip_ver ≠ 6 ∨ proto ≠ 58) →
      net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail false ff
        flags max_tcp_opts max_pay mt =
      net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off l4_off l4_len 0 0
        l3_tot avail flags max_pay mt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold net_pkt_checked_validate_l4_typed; simp only [↓reduceDIte]
  · intro hv6 hp59; subst hv6; subst hp59
    constructor
    · intro hf32 hgt; unfold net_pkt_checked_validate_l4_typed
      simp only [Bool.false_eq_true, decide_true, Bool.and_self, hf32, hgt, ↓reduceDIte]
    · intro hok; unfold net_pkt_checked_validate_l4_typed
      have htr : ((net_pkt_checked_flag_set_p_typed flags 32) && decide (l4_len > 0)) = false := by
        rcases hok with h | h
        · simp only [h, Bool.false_and]
        · simp only [show ¬ (l4_len > 0) by omega, decide_false, Bool.and_false]
      simp only [Bool.false_eq_true, decide_true, Bool.and_self, htr, ↓reduceDIte]
  · intro hp; subst hp
    have hnn : (decide (ip_ver = 6) && decide ((17 : Int) = 59)) = false := by
      simp only [show ¬ ((17 : Int) = 59) by omega, decide_false, Bool.and_false]
    constructor
    · intro h8; unfold net_pkt_checked_validate_l4_typed
      simp only [Bool.false_eq_true, hnn, h8, ↓reduceDIte]
    · intro h8; dsimp only
      constructor
      · intro hff; subst hff
        constructor
        · intro hbad; unfold net_pkt_checked_validate_l4_typed
          simp only [Bool.false_eq_true, hnn, show ¬ (l4_len < 8) by omega,
                     show (decide (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < 8) ||
                           decide (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < l4_len)) = true by
                       simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad, ↓reduceDIte]
        · intro hu8 hul; unfold net_pkt_checked_validate_l4_typed
          simp only [Bool.false_eq_true, hnn, show ¬ (l4_len < 8) by omega,
                     show (decide (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < 8) ||
                           decide (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < l4_len)) = false by
                       simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega, ↓reduceDIte]
      · intro hff; subst hff
        constructor
        · intro hbad; unfold net_pkt_checked_validate_l4_typed
          simp only [Bool.false_eq_true, hnn, show ¬ (l4_len < 8) by omega, ↓reduceDIte]
          have hcond : (if _h : net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < 8 then true
            else (if _h : net_pkt_checked_get_be16_typed buf (off + l4_off + 4) > l4_len then true
              else ((net_pkt_checked_flag_set_p_typed flags 32) &&
                !(decide (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) = l4_len))))) = true := by
            split; · rfl
            split; · rfl
            rcases hbad with h | h | ⟨hf32, hne⟩
            · omega
            · omega
            · simp only [hf32, hne, decide_false, Bool.not_false, Bool.and_self]
          simp only [hcond, ↓reduceDIte]
        · intro hu8 hul htr; unfold net_pkt_checked_validate_l4_typed
          simp only [Bool.false_eq_true, hnn, show ¬ (l4_len < 8) by omega,
                     show ¬ (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < 8) by omega,
                     show ¬ (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) > l4_len) by omega,
                     ↓reduceDIte]
          have htr_f : ((net_pkt_checked_flag_set_p_typed flags 32) &&
              !(decide (net_pkt_checked_get_be16_typed buf (off + l4_off + 4) = l4_len))) = false := by
            rcases htr with h | h <;> simp only [h, Bool.false_and, decide_true, Bool.not_true, Bool.and_false]
          simp only [htr_f, Bool.false_eq_true, ↓reduceDIte]
  · intro hp; subst hp
    have hnn : (decide (ip_ver = 6) && decide ((6 : Int) = 59)) = false := by
      simp only [show ¬ ((6 : Int) = 59) by omega, decide_false, Bool.and_false]
    constructor
    · intro h20; unfold net_pkt_checked_validate_l4_typed
      simp only [Bool.false_eq_true, hnn, show (6 : Int) ≠ 17 by omega, h20, ↓reduceDIte]
    · intro h20; dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro hbad; unfold net_pkt_checked_validate_l4_typed
        simp only [Bool.false_eq_true, hnn, show (6 : Int) ≠ 17 by omega, show ¬ (l4_len < 20) by omega, ↓reduceDIte]
        simp only [show ((decide (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 < 5)) ||
                         (decide (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 > l4_len))) = true by
                     simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad, ↓reduceDIte]
      · intro hd5 hdl hf16 hill; unfold net_pkt_checked_validate_l4_typed
        simp only [Bool.false_eq_true, hnn, show (6 : Int) ≠ 17 by omega, show ¬ (l4_len < 20) by omega, ↓reduceDIte]
        simp only [show ((decide (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 < 5)) ||
                         (decide (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 > l4_len))) = false by
                     simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
                   Bool.false_eq_true, hf16, hill, ↓reduceDIte]
      · intro hd5 hdl hfok
        have hdoff_ok : ((decide (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 < 5)) ||
            (decide (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 > l4_len))) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        have hflg_ok : (if _h : net_pkt_checked_flag_set_p_typed flags 16 = true then
            net_pkt_checked_tcp_flags_illegal_p_typed
              (net_pkt_checked_get_u8_typed buf (off + l4_off + 13))
              (net_pkt_checked_get_be16_typed buf (off + l4_off + 18))
            else false) = false := by
          rcases hfok with h | h <;> simp only [h, Bool.false_eq_true, ↓reduceDIte]
          split <;> simp only [h]
        constructor
        · intro hdgt hopt; unfold net_pkt_checked_validate_l4_typed
          simp only [Bool.false_eq_true, hnn, show (6 : Int) ≠ 17 by omega, show ¬ (l4_len < 20) by omega,
                     hdoff_ok, hflg_ok, hdgt, hopt, ↓reduceDIte]
        · intro hoptok; unfold net_pkt_checked_validate_l4_typed
          simp only [Bool.false_eq_true, hnn, show (6 : Int) ≠ 17 by omega, show ¬ (l4_len < 20) by omega,
                     hdoff_ok, hflg_ok, ↓reduceDIte]
          have hge0 : ¬ ((if _h : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 > 5 then
              net_pkt_checked_check_tcp_opts_loop_typed buf (off + l4_off + 20)
                (off + l4_off + aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4)
                0 max_tcp_opts (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 - 20)
              else 0) < 0) := by
            rcases hoptok with h | h
            · simp only [show ¬ (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 > 5) by omega, ↓reduceDIte]; omega
            · split <;> omega
          simp only [hge0, ↓reduceDIte]
  · intro hp
    have hnn : (decide (ip_ver = 6) && decide (proto = 59)) = false := by
      rcases hp with ⟨h4, h1⟩ | ⟨h6, h58⟩ <;> subst_vars <;> decide
    have h17 : proto ≠ 17 := by rcases hp with ⟨_, h1⟩ | ⟨_, h58⟩ <;> omega
    have h6 : proto ≠ 6 := by rcases hp with ⟨_, h1⟩ | ⟨_, h58⟩ <;> omega
    have hicmp : ((decide (ip_ver = 4) && decide (proto = 1)) ||
                  (decide (ip_ver = 6) && decide (proto = 58))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hp
    constructor
    · intro h8; unfold net_pkt_checked_validate_l4_typed
      simp only [Bool.false_eq_true, hnn, h17, h6, hicmp, h8, ↓reduceDIte]
    · intro h8; unfold net_pkt_checked_validate_l4_typed
      simp only [Bool.false_eq_true, hnn, h17, h6, hicmp, show ¬ (l4_len < 8) by omega, ↓reduceDIte]
  · intro hnn0 h17 h6 hi4 hi6
    have hnn : (decide (ip_ver = 6) && decide (proto = 59)) = false := by
      rcases hnn0 with h | h <;> simp only [h, decide_false, Bool.false_and, Bool.and_false]
    have hicmp : ((decide (ip_ver = 4) && decide (proto = 1)) ||
                  (decide (ip_ver = 6) && decide (proto = 58))) = false := by
      have ha : (decide (ip_ver = 4) && decide (proto = 1)) = false := by
        rcases hi4 with h | h <;> simp only [h, decide_false, Bool.false_and, Bool.and_false]
      have hb : (decide (ip_ver = 6) && decide (proto = 58)) = false := by
        rcases hi6 with h | h <;> simp only [h, decide_false, Bool.false_and, Bool.and_false]
      simp only [ha, hb, Bool.or_self]
    unfold net_pkt_checked_validate_l4_typed
    simp only [Bool.false_eq_true, hnn, h17, h6, hicmp, ↓reduceDIte]

private def metaBoundsOk (res : List Int) (slen : Int) : Prop :=
  0 ≤ net_pkt_checked_get_i64_typed res 4 ∧
  net_pkt_checked_get_i64_typed res 4 ≤ net_pkt_checked_get_i64_typed res 5 ∧
  net_pkt_checked_get_i64_typed res 5 ≤ net_pkt_checked_get_i64_typed res 6 ∧
  0 ≤ net_pkt_checked_get_i64_typed res 7 ∧
  net_pkt_checked_get_i64_typed res 6 + net_pkt_checked_get_i64_typed res 7 ≤ slen

private theorem meta_fail_rc_ne_zero (mt : List Int) (err : Int) (herr : err ≠ 0) :
    net_pkt_checked_net_pkt_meta_rc_typed (net_pkt_checked_meta_fail_typed mt err) ≠ 0 := by
  by_cases hm : 10 ≤ aI64VecLenTyped mt
  · rw [meta_fail_rc_typed mt err hm]; exact herr
  · unfold net_pkt_checked_meta_fail_typed net_pkt_checked_meta_write_typed net_pkt_checked_net_pkt_meta_rc_typed
    simp only [show aI64VecLenTyped mt < 10 by omega, ↓reduceDIte]; omega

private theorem meta_write_get_i64 (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i : Int) (hi0 : 0 ≤ i) (hi1 : i < 10) :
    net_pkt_checked_get_i64_typed
      (net_pkt_checked_meta_write_typed mt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9) i =
    if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else if i = 3 then s3
    else if i = 4 then s4 else if i = 5 then s5 else if i = 6 then s6 else if i = 7 then s7
    else if i = 8 then s8 else s9 := by
  unfold net_pkt_checked_get_i64_typed
  rw [meta_write_len]
  simp only [show ((decide (i ≥ 0)) && (decide (i < aI64VecLenTyped mt))) = true by
               simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  exact meta_write_ref mt hm s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 i hi0 hi1

private theorem finish_pkt_payload_bounds
    (ip_ver proto vlans l3_off l4_off pay_off pay_len sport dport l3_tot avail flags max_pay slen : Int)
    (mt : List Int) (hm : 10 ≤ aI64VecLenTyped mt)
    (h0 : 0 ≤ l3_off) (h1 : l3_off ≤ l4_off) (h2 : l4_off ≤ pay_off)
    (h3 : 0 ≤ pay_len) (h4 : pay_off + pay_len ≤ slen) :
    let res := net_pkt_checked_finish_pkt_typed ip_ver proto vlans l3_off l4_off pay_off pay_len
      sport dport l3_tot avail flags max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  dsimp only; unfold net_pkt_checked_finish_pkt_typed
  split
  · intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-10) (by omega))
  · split
    · intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-11) (by omega))
    · intro _
      unfold metaBoundsOk
      rw [meta_write_get_i64 mt hm _ _ _ _ _ _ _ _ _ _ 4 (by omega) (by omega),
          meta_write_get_i64 mt hm _ _ _ _ _ _ _ _ _ _ 5 (by omega) (by omega),
          meta_write_get_i64 mt hm _ _ _ _ _ _ _ _ _ _ 6 (by omega) (by omega),
          meta_write_get_i64 mt hm _ _ _ _ _ _ _ _ _ _ 7 (by omega) (by omega)]
      simp only [show (4 : Int) ≠ 0 by omega, show (4 : Int) ≠ 1 by omega, show (4 : Int) ≠ 2 by omega,
                 show (4 : Int) ≠ 3 by omega, show (5 : Int) ≠ 0 by omega, show (5 : Int) ≠ 1 by omega,
                 show (5 : Int) ≠ 2 by omega, show (5 : Int) ≠ 3 by omega, show (5 : Int) ≠ 4 by omega,
                 show (6 : Int) ≠ 0 by omega, show (6 : Int) ≠ 1 by omega, show (6 : Int) ≠ 2 by omega,
                 show (6 : Int) ≠ 3 by omega, show (6 : Int) ≠ 4 by omega, show (6 : Int) ≠ 5 by omega,
                 show (7 : Int) ≠ 0 by omega, show (7 : Int) ≠ 1 by omega, show (7 : Int) ≠ 2 by omega,
                 show (7 : Int) ≠ 3 by omega, show (7 : Int) ≠ 4 by omega, show (7 : Int) ≠ 5 by omega,
                 show (7 : Int) ≠ 6 by omega, ↓reduceIte]
      exact ⟨h0, h1, h2, h3, h4⟩

private theorem validate_l4_payload_bounds
    (buf mt : List Int) (off ip_ver proto vlans l3_off l4_off l4_len l3_tot avail flags max_tcp_opts max_pay slen : Int)
    (nf ff : Bool) (hm : 10 ≤ aI64VecLenTyped mt)
    (h0 : 0 ≤ l3_off) (h1 : l3_off ≤ l4_off) (h2 : 0 ≤ l4_len) (h3 : l4_off + l4_len ≤ slen) :
    let res := net_pkt_checked_validate_l4_typed buf off ip_ver proto vlans l3_off l4_off l4_len
      l3_tot avail nf ff flags max_tcp_opts max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  dsimp only
  have hl4 := net_pkt_validate_l4_universal buf mt off ip_ver proto vlans l3_off l4_off l4_len
    l3_tot avail flags max_tcp_opts max_pay ff
  cases nf
  · by_cases hnn : ip_ver = 6 ∧ proto = 59
    · rcases hnn with ⟨hv6, hp59⟩
      by_cases htr : net_pkt_checked_flag_set_p_typed flags 32 = true ∧ l4_len > 0
      · rw [(hl4.2.1 hv6 hp59).1 htr.1 htr.2]
        intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-10) (by omega))
      · have hok : net_pkt_checked_flag_set_p_typed flags 32 = false ∨ l4_len ≤ 0 := by
          cases hf : net_pkt_checked_flag_set_p_typed flags 32
          · exact Or.inl rfl
          · right; exact Classical.byContradiction (fun hgt => htr ⟨hf, by omega⟩)
        rw [(hl4.2.1 hv6 hp59).2 hok]
        exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) (by omega) (by omega)
    · by_cases hp17 : proto = 17
      · by_cases h8 : l4_len < 8
        · rw [(hl4.2.2.1 hp17).1 h8]
          intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-8) (by omega))
        · have h8' : 8 ≤ l4_len := by omega
          have hu := (hl4.2.2.1 hp17).2 h8'; dsimp only at hu
          cases ff
          · by_cases hbad : net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < 8 ∨
                net_pkt_checked_get_be16_typed buf (off + l4_off + 4) > l4_len ∨
                (net_pkt_checked_flag_set_p_typed flags 32 = true ∧
                  net_pkt_checked_get_be16_typed buf (off + l4_off + 4) ≠ l4_len)
            · rw [(hu.2 rfl).1 hbad]
              intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-8) (by omega))
            · have htr : net_pkt_checked_flag_set_p_typed flags 32 = false ∨
                  net_pkt_checked_get_be16_typed buf (off + l4_off + 4) = l4_len := by
                cases hf : net_pkt_checked_flag_set_p_typed flags 32
                · exact Or.inl rfl
                · right; exact Classical.byContradiction (fun hne => hbad (Or.inr (Or.inr ⟨hf, hne⟩)))
              rw [(hu.2 rfl).2 (by omega) (by omega) htr]
              exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) (by omega) (by omega)
          · by_cases hbad : net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < 8 ∨
                net_pkt_checked_get_be16_typed buf (off + l4_off + 4) < l4_len
            · rw [(hu.1 rfl).1 hbad]
              intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-8) (by omega))
            · rw [(hu.1 rfl).2 (by omega) (by omega)]
              exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) (by omega) (by omega)
      · by_cases hp6 : proto = 6
        · by_cases h20 : l4_len < 20
          · rw [(hl4.2.2.2.1 hp6).1 h20]
            intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-9) (by omega))
          · have h20' : 20 ≤ l4_len := by omega
            have ht := (hl4.2.2.2.1 hp6).2 h20'; dsimp only at ht
            by_cases hdoff : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 < 5 ∨
                aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 > l4_len
            · rw [ht.1 hdoff]
              intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-9) (by omega))
            · have hd5 : 5 ≤ aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 := by omega
              have hdl : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 ≤ l4_len := by omega
              by_cases hflg : net_pkt_checked_flag_set_p_typed flags 16 = true ∧
                  net_pkt_checked_tcp_flags_illegal_p_typed
                    (net_pkt_checked_get_u8_typed buf (off + l4_off + 13))
                    (net_pkt_checked_get_be16_typed buf (off + l4_off + 18)) = true
              · rw [ht.2.1 hd5 hdl hflg.1 hflg.2]
                intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-9) (by omega))
              · have hfok : net_pkt_checked_flag_set_p_typed flags 16 = false ∨
                    net_pkt_checked_tcp_flags_illegal_p_typed
                      (net_pkt_checked_get_u8_typed buf (off + l4_off + 13))
                      (net_pkt_checked_get_be16_typed buf (off + l4_off + 18)) = false := by
                  cases hf : net_pkt_checked_flag_set_p_typed flags 16
                  · exact Or.inl rfl
                  · cases hi : net_pkt_checked_tcp_flags_illegal_p_typed
                        (net_pkt_checked_get_u8_typed buf (off + l4_off + 13))
                        (net_pkt_checked_get_be16_typed buf (off + l4_off + 18))
                    · exact Or.inr rfl
                    · exact absurd ⟨hf, hi⟩ hflg
                by_cases hopt : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 > 5 ∧
                    net_pkt_checked_check_tcp_opts_loop_typed buf (off + l4_off + 20)
                      (off + l4_off + aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4)
                      0 max_tcp_opts
                      (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 - 20) (by omega) < 0
                · rw [(ht.2.2 hd5 hdl hfok).1 hopt.1 hopt.2]
                  intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-9) (by omega))
                · have hoptok : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 ≤ 5 ∨
                      net_pkt_checked_check_tcp_opts_loop_typed buf (off + l4_off + 20)
                        (off + l4_off + aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4)
                        0 max_tcp_opts
                        (aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 * 4 - 20) (by omega) ≥ 0 := by
                    by_cases hgt : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l4_off + 12)) 4 > 5
                    · right; exact Classical.byContradiction (fun hlt => hopt ⟨hgt, by omega⟩)
                    · exact Or.inl (by omega)
                  rw [(ht.2.2 hd5 hdl hfok).2 hoptok]
                  exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) (by omega) (by omega)
        · by_cases hicmp : (ip_ver = 4 ∧ proto = 1) ∨ (ip_ver = 6 ∧ proto = 58)
          · by_cases h8 : l4_len < 8
            · rw [(hl4.2.2.2.2.1 hicmp).1 h8]
              intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-8) (by omega))
            · rw [(hl4.2.2.2.2.1 hicmp).2 (by omega)]
              exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) (by omega) (by omega)
          · have hnn' : ip_ver ≠ 6 ∨ proto ≠ 59 := by
              by_cases h : ip_ver = 6
              · exact Or.inr (fun hp => hnn ⟨h, hp⟩)
              · exact Or.inl h
            have hi4 : ip_ver ≠ 4 ∨ proto ≠ 1 := by
              by_cases h : ip_ver = 4
              · exact Or.inr (fun hp => hicmp (Or.inl ⟨h, hp⟩))
              · exact Or.inl h
            have hi6 : ip_ver ≠ 6 ∨ proto ≠ 58 := by
              by_cases h : ip_ver = 6
              · exact Or.inr (fun hp => hicmp (Or.inr ⟨h, hp⟩))
              · exact Or.inl h
            rw [hl4.2.2.2.2.2 hnn' hp17 hp6 hi4 hi6]
            exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) h2 h3
  · rw [hl4.1]
    exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm h0 h1 (by omega) h2 h3

private theorem walk_ipv6_ext_loop_payload_bounds
    (buf mt : List Int) (off l3_off l3_end vlans l3_tot avail flags max_ext max_tcp_opts max_pay slen : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) (h0 : 0 ≤ l3_off) (hl3end : l3_end ≤ off + slen) :
    ∀ (k : Nat) (cur nh ext_cnt seen rem : Int) (hrem : rem ≥ 0),
      rem.toNat = k → off + l3_off ≤ cur → cur ≤ l3_end →
      let res := net_pkt_checked_walk_ipv6_ext_loop_typed buf off l3_off cur l3_end nh ext_cnt seen
        vlans l3_tot avail flags max_ext max_tcp_opts max_pay rem mt hrem
      net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  intro k
  induction k with
  | zero =>
    intro cur nh ext_cnt seen rem hrem hk hc0 hc1; dsimp only
    rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
    split
    · exact validate_l4_payload_bounds buf mt off 6 nh vlans l3_off (cur - off) (l3_end - cur)
        l3_tot avail flags max_tcp_opts max_pay slen false _ hm h0 (by omega) (by omega) (by omega)
    · simp only [show rem ≤ 0 by omega, ↓reduceDIte]
      intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-7) (by omega))
  | succ k ih =>
    intro cur nh ext_cnt seen rem hrem hk hc0 hc1; dsimp only
    rw [net_pkt_checked_walk_ipv6_ext_loop_typed]
    split
    · exact validate_l4_payload_bounds buf mt off 6 nh vlans l3_off (cur - off) (l3_end - cur)
        l3_tot avail flags max_tcp_opts max_pay slen false _ hm h0 (by omega) (by omega) (by omega)
    · simp only [show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
      split
      · split
        · rename_i herr; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt _ (by omega))
        · rename_i hok
          have h8 : 8 ≤ l3_end - cur := by
            unfold net_pkt_checked_ipv6_frag_check_err_typed at hok
            dsimp only at hok
            split at hok; · omega
            split at hok; · omega
            split at hok; · omega
            omega
          split
          · exact finish_pkt_payload_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ slen mt hm
              h0 (by omega) (by omega) (by omega) (by omega)
          · exact ih (cur + 8) (net_pkt_checked_get_u8_typed buf cur) (ext_cnt + 1)
              (net_pkt_checked_ipv6_ext_mark_seen_typed 44 seen (Int.fmod (net_pkt_checked_get_be16_typed buf (cur + 2)) 2))
              (rem - 1) (by omega) (by omega) (by omega) (by omega)
      · split
        · rename_i herr; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt _ (by omega))
        · rename_i hok
          have hhlen_pos : 8 ≤ (net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8 := by
            have := get_u8_bounds buf (cur + 1); omega
          have hhlen_le : (net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8 ≤ l3_end - cur := by
            unfold net_pkt_checked_ipv6_ext_check_err_typed at hok
            split at hok; · omega
            split at hok; · omega
            split at hok; · omega
            split at hok; · omega
            split at hok; · omega
            split at hok; · omega
            split at hok; · omega
            omega
          exact ih (cur + (net_pkt_checked_get_u8_typed buf (cur + 1) + 1) * 8)
            (net_pkt_checked_get_u8_typed buf cur) (ext_cnt + 1)
            (net_pkt_checked_ipv6_ext_mark_seen_typed nh seen 0)
            (rem - 1) (by omega) (by omega) (by omega) (by omega)

private theorem validate_ipv4_payload_bounds
    (buf mt : List Int) (off l3_off avail vlans flags max_tcp_opts max_pay slen : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) (h0 : 0 ≤ l3_off) (hav : l3_off + avail ≤ slen) :
    let res := net_pkt_checked_validate_ipv4_typed buf off l3_off avail vlans flags max_tcp_opts max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  dsimp only
  have hv4 := net_pkt_validate_ipv4_errors_universal buf mt off l3_off avail vlans flags max_tcp_opts max_pay
  by_cases h20 : avail < 20
  · rw [hv4.1 h20]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))
  · have h20' : 20 ≤ avail := by omega
    have hv4' := hv4.2 h20'; dsimp only at hv4'
    by_cases hv : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 4 ≠ 4
    · rw [hv4'.1 hv]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-3) (by omega))
    · have hv' : aFxShrInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 4 = 4 := by omega
      by_cases hlen : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 < 5 ∨
          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 > avail ∨
          net_pkt_checked_get_be16_typed buf (off + l3_off + 2) <
            aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 ∨
          net_pkt_checked_get_be16_typed buf (off + l3_off + 2) > avail
      · rw [hv4'.2.1 hv' hlen]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-4) (by omega))
      · have hi5 : 5 ≤ aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 := by omega
        have hia : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 ≤ avail := by omega
        have hti : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 ≤
            net_pkt_checked_get_be16_typed buf (off + l3_off + 2) := by omega
        have hta : net_pkt_checked_get_be16_typed buf (off + l3_off + 2) ≤ avail := by omega
        have hv4'' := hv4'.2.2 hv' hi5 hia hti hta
        by_cases hcs : net_pkt_checked_flag_set_p_typed flags 2 = true ∧
            net_pkt_checked_net_ipv4_checksum_typed buf (off + l3_off)
              (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) ≠ 0
        · rw [hv4''.1 hcs.1 hcs.2]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-5) (by omega))
        · have hcsok : net_pkt_checked_flag_set_p_typed flags 2 = false ∨
              net_pkt_checked_net_ipv4_checksum_typed buf (off + l3_off)
                (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) = 0 := by
            cases hf : net_pkt_checked_flag_set_p_typed flags 2
            · exact Or.inl rfl
            · right; exact Classical.byContradiction (fun hne => hcs ⟨hf, hne⟩)
          have hv4o := hv4''.2 hcsok
          by_cases ho8 : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5 ∧
              net_pkt_checked_flag_set_p_typed flags 8 = true
          · rw [hv4o.1 ho8.1 ho8.2]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-7) (by omega))
          · by_cases ho5 : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5 ∧
                net_pkt_checked_flag_set_p_typed flags 8 = false ∧
                net_pkt_checked_check_ipv4_opts_loop_typed buf (off + l3_off + 20)
                  (off + l3_off + aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4)
                  (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 - 20) (by omega) < 0
            · rw [hv4o.2.1 ho5.1 ho5.2.1 ho5.2.2]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-5) (by omega))
            · have hoptok : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 ≤ 5 ∨
                  (net_pkt_checked_flag_set_p_typed flags 8 = false ∧
                    net_pkt_checked_check_ipv4_opts_loop_typed buf (off + l3_off + 20)
                      (off + l3_off + aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4)
                      (aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 - 20) (by omega) ≥ 0) := by
                by_cases hgt : aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 > 5
                · cases hf8 : net_pkt_checked_flag_set_p_typed flags 8
                  · right; exact ⟨rfl, Classical.byContradiction (fun hlt => ho5 ⟨hgt, hf8, by omega⟩)⟩
                  · exact absurd ⟨hgt, hf8⟩ ho8
                · exact Or.inl (by omega)
              have hv4f := hv4o.2.2 hoptok
              cases hisf : (decide (aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1) ||
                  !(decide (aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 0)))
              · rw [net_pkt_validate_ipv4_dispatch_universal buf mt off l3_off avail vlans flags max_tcp_opts max_pay
                      h20' hv' hi5 hia hti hta hcsok hoptok (Or.inl hisf)]
                exact validate_l4_payload_bounds buf mt off 4 _ vlans l3_off _ _ _ avail flags
                  max_tcp_opts max_pay slen _ _ hm h0 (by omega) (by omega) (by omega)
              · cases hf4 : net_pkt_checked_flag_set_p_typed flags 4
                · by_cases hmf : aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1 ∧
                      Int.fmod (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                        aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) 8 ≠ 0
                  · rw [(hv4f.2 (Or.inr hf4)).1 hmf.1 hmf.2]
                    intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-6) (by omega))
                  · have hmfok : aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 ≠ 1 ∨
                        Int.fmod (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) 8 = 0 := by
                      by_cases hm1 : aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 13) 1 = 1
                      · right; exact Classical.byContradiction (fun hne => hmf ⟨hm1, hne⟩)
                      · exact Or.inl hm1
                    by_cases hov : aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 * 8 +
                        aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 +
                        (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) > 65535
                    · rw [((hv4f.2 (Or.inr hf4)).2 hmfok).1 hisf hov]
                      intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-6) (by omega))
                    · have hovok : aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 * 8 +
                          aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4 +
                          (net_pkt_checked_get_be16_typed buf (off + l3_off + 2) -
                            aFxAndInt (net_pkt_checked_get_u8_typed buf (off + l3_off)) 15 * 4) ≤ 65535 := by omega
                      by_cases h18 : net_pkt_checked_get_u8_typed buf (off + l3_off + 9) = 6 ∧
                          aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 = 1
                      · rw [((hv4f.2 (Or.inr hf4)).2 hmfok).2 (Or.inr hovok) h18.1 h18.2]
                        intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-6) (by omega))
                      · have h18ok : net_pkt_checked_get_u8_typed buf (off + l3_off + 9) ≠ 6 ∨
                            aFxAndInt (net_pkt_checked_get_be16_typed buf (off + l3_off + 6)) 8191 ≠ 1 := by
                          by_cases hp6 : net_pkt_checked_get_u8_typed buf (off + l3_off + 9) = 6
                          · exact Or.inr (fun h1 => h18 ⟨hp6, h1⟩)
                          · exact Or.inl hp6
                        rw [net_pkt_validate_ipv4_dispatch_universal buf mt off l3_off avail vlans flags max_tcp_opts max_pay
                              h20' hv' hi5 hia hti hta hcsok hoptok (Or.inr ⟨hf4, hmfok, hovok, h18ok⟩)]
                        exact validate_l4_payload_bounds buf mt off 4 _ vlans l3_off _ _ _ avail flags
                          max_tcp_opts max_pay slen _ _ hm h0 (by omega) (by omega) (by omega)
                · rw [hv4f.1 hisf hf4]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-6) (by omega))

private theorem validate_ipv6_payload_bounds
    (buf mt : List Int) (off l3_off avail vlans flags max_ext max_tcp_opts max_pay slen : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) (h0 : 0 ≤ l3_off) (hav : l3_off + avail ≤ slen) :
    let res := net_pkt_checked_validate_ipv6_typed buf off l3_off avail vlans flags max_ext max_tcp_opts max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  dsimp only; unfold net_pkt_checked_validate_ipv6_typed
  split
  · intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))
  · dsimp only
    split
    · intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-3) (by omega))
    · split
      · intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-4) (by omega))
      · rename_i hp
        have hpb := get_be16_bounds buf (off + l3_off + 4)
        exact walk_ipv6_ext_loop_payload_bounds buf mt off l3_off
          (off + l3_off + 40 + net_pkt_checked_get_be16_typed buf (off + l3_off + 4))
          vlans (40 + net_pkt_checked_get_be16_typed buf (off + l3_off + 4)) avail
          flags max_ext max_tcp_opts max_pay slen hm h0 (by omega)
          (net_pkt_checked_get_be16_typed buf (off + l3_off + 4) + 1).toNat
          (off + l3_off + 40) (net_pkt_checked_get_u8_typed buf (off + l3_off + 6)) 0 0
          (net_pkt_checked_get_be16_typed buf (off + l3_off + 4) + 1) (by omega) rfl
          (by omega) (by omega)

private theorem dispatch_eth_l3_payload_bounds
    (buf mt : List Int) (off slen l3_off vlans etype flags max_ext max_tcp_opts max_pay : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) (h0 : 0 ≤ l3_off) :
    let res := net_pkt_checked_dispatch_eth_l3_typed buf off slen l3_off vlans etype flags max_ext max_tcp_opts max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  dsimp only; unfold net_pkt_checked_dispatch_eth_l3_typed; dsimp only
  split
  · exact validate_ipv4_payload_bounds buf mt off l3_off (slen - l3_off) vlans flags max_tcp_opts max_pay slen
      hm h0 (by omega)
  · split
    · exact validate_ipv6_payload_bounds buf mt off l3_off (slen - l3_off) vlans flags max_ext max_tcp_opts max_pay slen
        hm h0 (by omega)
    · intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))

private theorem validate_eth_payload_bounds
    (buf mt : List Int) (off slen flags max_ext max_tcp_opts max_pay : Int)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    let res := net_pkt_checked_validate_eth_typed buf off slen flags max_ext max_tcp_opts max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 → metaBoundsOk res slen := by
  dsimp only
  have he := net_pkt_validate_eth_universal buf mt off slen flags max_ext max_tcp_opts max_pay
  by_cases h14 : slen < 14
  · rw [he.1 h14]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))
  · have h14' : 14 ≤ slen := by omega
    have he' := he.2.1 h14'; dsimp only at he'
    cases hv0 : net_pkt_checked_vlan_etype_p_typed (net_pkt_checked_get_be16_typed buf (off + 12))
    · rw [he'.1 hv0]
      exact dispatch_eth_l3_payload_bounds buf mt off slen 14 0 _ flags max_ext max_tcp_opts max_pay hm (by omega)
    · by_cases h18 : slen < 18
      · rw [he'.2.1 hv0 h18]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))
      · cases hv1 : net_pkt_checked_vlan_etype_p_typed (net_pkt_checked_get_be16_typed buf (off + 16))
        · rw [he'.2.2.1 hv0 (by omega) hv1]
          exact dispatch_eth_l3_payload_bounds buf mt off slen 18 1 _ flags max_ext max_tcp_opts max_pay hm (by omega)
        · by_cases h22 : slen < 22
          · rw [he'.2.2.2.1 hv0 (by omega) hv1 h22]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))
          · cases hv2 : net_pkt_checked_vlan_etype_p_typed (net_pkt_checked_get_be16_typed buf (off + 20))
            · rw [he'.2.2.2.2.2 hv0 (by omega) hv1 hv2]
              exact dispatch_eth_l3_payload_bounds buf mt off slen 22 2 _ flags max_ext max_tcp_opts max_pay hm (by omega)
            · rw [he'.2.2.2.2.1 hv0 (by omega) hv1 hv2]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))

theorem net_pkt_validate_into_payload_in_bounds_universal
    (buf mt : List Int) (off slen flags max_ext max_tcp_opts max_pay : Int) :
    let res := net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay mt
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 →
      let l3_off := net_pkt_checked_get_i64_typed res 4
      let l4_off := net_pkt_checked_get_i64_typed res 5
      let pay_off := net_pkt_checked_get_i64_typed res 6
      let pay_len := net_pkt_checked_get_i64_typed res 7
      0 ≤ off ∧ 0 ≤ slen ∧ off + slen ≤ aU8VecLenTyped buf ∧
      0 ≤ l3_off ∧ l3_off ≤ l4_off ∧ l4_off ≤ pay_off ∧
      0 ≤ pay_len ∧ pay_off + pay_len ≤ slen ∧
      off ≤ off + pay_off ∧ (off + pay_off) + pay_len ≤ off + slen := by
  dsimp only
  have hbad := net_pkt_validate_bad_args_and_short_meta_universal buf mt off slen flags max_ext max_tcp_opts max_pay
  by_cases hm : aI64VecLenTyped mt < 10
  · intro hrc; rw [(hbad.1 hm).2] at hrc; omega
  · have hm10 : 10 ≤ aI64VecLenTyped mt := by omega
    by_cases hargs : flags < 0 ∨ flags > 63 ∨ max_ext ≤ 0 ∨ max_tcp_opts ≤ 0 ∨ max_pay ≤ 0 ∨
        off < 0 ∨ off > aU8VecLenTyped buf ∨ slen < 0 ∨ slen > aU8VecLenTyped buf - off
    · intro hrc; rw [(hbad.2 hm10 hargs).2] at hrc; omega
    · have hf0 : 0 ≤ flags := by omega
      have hf1 : flags ≤ 63 := by omega
      have hme : 0 < max_ext := by omega
      have hmto : 0 < max_tcp_opts := by omega
      have hmp : 0 < max_pay := by omega
      have hsp_b : 0 ≤ off ∧ 0 ≤ slen ∧ off + slen ≤ aU8VecLenTyped buf := by omega
      have hspan : net_pkt_checked_check_span_typed (aU8VecLenTyped buf) off slen = true := by
        unfold net_pkt_checked_check_span_typed
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hlen0 : 0 ≤ aU8VecLenTyped buf := by
          unfold aU8VecLenTyped; rw [Int.ofNat_eq_natCast]; exact Int.natCast_nonneg _
        omega
      have hclose : ∀ (r : List Int), metaBoundsOk r slen →
          0 ≤ off ∧ 0 ≤ slen ∧ off + slen ≤ aU8VecLenTyped buf ∧
          0 ≤ net_pkt_checked_get_i64_typed r 4 ∧
          net_pkt_checked_get_i64_typed r 4 ≤ net_pkt_checked_get_i64_typed r 5 ∧
          net_pkt_checked_get_i64_typed r 5 ≤ net_pkt_checked_get_i64_typed r 6 ∧
          0 ≤ net_pkt_checked_get_i64_typed r 7 ∧
          net_pkt_checked_get_i64_typed r 6 + net_pkt_checked_get_i64_typed r 7 ≤ slen ∧
          off ≤ off + net_pkt_checked_get_i64_typed r 6 ∧
          off + net_pkt_checked_get_i64_typed r 6 + net_pkt_checked_get_i64_typed r 7 ≤ off + slen := by
        intro r hr; unfold metaBoundsOk at hr
        exact ⟨hsp_b.1, hsp_b.2.1, hsp_b.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2,
               by omega, by omega⟩
      have hdisp := (net_pkt_validate_eth_universal buf mt off slen flags max_ext max_tcp_opts max_pay).2.2
        hm10 hf0 hf1 hme hmto hmp hspan
      cases hf1b : net_pkt_checked_flag_set_p_typed flags 1
      · by_cases hs1 : slen < 1
        · rw [(hdisp.2 hf1b).1 hs1]; intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-2) (by omega))
        · by_cases hv4 : aFxShrInt (net_pkt_checked_get_u8_typed buf off) 4 = 4
          · rw [(hdisp.2 hf1b).2.1 (by omega) hv4]
            intro hrc; exact hclose _ (validate_ipv4_payload_bounds buf mt off 0 slen 0 flags max_tcp_opts max_pay slen hm10 (by omega) (by omega) hrc)
          · by_cases hv6 : aFxShrInt (net_pkt_checked_get_u8_typed buf off) 4 = 6
            · rw [(hdisp.2 hf1b).2.2.1 (by omega) hv6]
              intro hrc; exact hclose _ (validate_ipv6_payload_bounds buf mt off 0 slen 0 flags max_ext max_tcp_opts max_pay slen hm10 (by omega) (by omega) hrc)
            · rw [(hdisp.2 hf1b).2.2.2 (by omega) hv4 hv6]
              intro hrc; exact absurd hrc (meta_fail_rc_ne_zero mt (-3) (by omega))
      · rw [hdisp.1 hf1b]
        intro hrc; exact hclose _ (validate_eth_payload_bounds buf mt off slen flags max_ext max_tcp_opts max_pay hm10 hrc)

theorem net_pkt_validate_convenience_and_err_msg_universal
    (buf : List Int) (off slen flags max_ext max_tcp_opts max_pay rc : Int) :
    net_pkt_checked_net_pkt_validate_typed buf off slen flags max_ext max_tcp_opts max_pay =
      net_pkt_checked_net_pkt_meta_rc_typed
        (net_pkt_checked_net_pkt_validate_into_typed buf off slen flags max_ext max_tcp_opts max_pay
          net_pkt_checked_net_pkt_meta_new_typed) ∧
    (net_pkt_checked_net_pkt_valid_p_typed buf off slen flags max_ext max_tcp_opts max_pay = true ↔
      net_pkt_checked_net_pkt_validate_typed buf off slen flags max_ext max_tcp_opts max_pay = 0) ∧
    net_pkt_checked_net_pkt_err_msg_typed 0 = [111, 107] ∧
    (net_pkt_checked_net_pkt_err_msg_typed rc).length > 0 ∧
    (rc < -12 ∨ rc > 0 →
      net_pkt_checked_net_pkt_err_msg_typed rc =
        [117, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114]) ∧
    net_pkt_checked_net_pkt_err_msg_typed (-1) ≠ net_pkt_checked_net_pkt_err_msg_typed (-2) ∧
    net_pkt_checked_net_pkt_err_msg_typed (-3) ≠ net_pkt_checked_net_pkt_err_msg_typed (-4) ∧
    net_pkt_checked_net_pkt_err_msg_typed (-5) ≠ net_pkt_checked_net_pkt_err_msg_typed (-6) ∧
    net_pkt_checked_net_pkt_err_msg_typed (-7) ≠ net_pkt_checked_net_pkt_err_msg_typed (-8) ∧
    net_pkt_checked_net_pkt_err_msg_typed (-9) ≠ net_pkt_checked_net_pkt_err_msg_typed (-10) ∧
    net_pkt_checked_net_pkt_err_msg_typed (-11) ≠ net_pkt_checked_net_pkt_err_msg_typed (-12) := by
  refine ⟨rfl, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · unfold net_pkt_checked_net_pkt_valid_p_typed; simp only [decide_eq_true_eq]
  · unfold net_pkt_checked_net_pkt_err_msg_typed
    by_cases h0 : rc = 0; · simp only [h0, ↓reduceDIte]; decide
    simp only [h0, ↓reduceDIte]
    by_cases h1 : rc = -1; · simp only [h1, ↓reduceDIte]; decide
    simp only [h1, ↓reduceDIte]
    by_cases h2 : rc = -2; · simp only [h2, ↓reduceDIte]; decide
    simp only [h2, ↓reduceDIte]
    by_cases h3 : rc = -3; · simp only [h3, ↓reduceDIte]; decide
    simp only [h3, ↓reduceDIte]
    by_cases h4 : rc = -4; · simp only [h4, ↓reduceDIte]; decide
    simp only [h4, ↓reduceDIte]
    by_cases h5 : rc = -5; · simp only [h5, ↓reduceDIte]; decide
    simp only [h5, ↓reduceDIte]
    by_cases h6 : rc = -6; · simp only [h6, ↓reduceDIte]; decide
    simp only [h6, ↓reduceDIte]
    by_cases h7 : rc = -7; · simp only [h7, ↓reduceDIte]; decide
    simp only [h7, ↓reduceDIte]
    by_cases h8 : rc = -8; · simp only [h8, ↓reduceDIte]; decide
    simp only [h8, ↓reduceDIte]
    by_cases h9 : rc = -9; · simp only [h9, ↓reduceDIte]; decide
    simp only [h9, ↓reduceDIte]
    by_cases h10 : rc = -10; · simp only [h10, ↓reduceDIte]; decide
    simp only [h10, ↓reduceDIte]
    by_cases h11 : rc = -11; · simp only [h11, ↓reduceDIte]; decide
    simp only [h11, ↓reduceDIte]
    by_cases h12 : rc = -12; · simp only [h12, ↓reduceDIte]; decide
    simp only [h12, ↓reduceDIte]; decide
  · intro hout; unfold net_pkt_checked_net_pkt_err_msg_typed
    simp only [show rc ≠ 0 by omega, show rc ≠ -1 by omega, show rc ≠ -2 by omega,
               show rc ≠ -3 by omega, show rc ≠ -4 by omega, show rc ≠ -5 by omega,
               show rc ≠ -6 by omega, show rc ≠ -7 by omega, show rc ≠ -8 by omega,
               show rc ≠ -9 by omega, show rc ≠ -10 by omega, show rc ≠ -11 by omega,
               show rc ≠ -12 by omega, ↓reduceDIte]

/-! ## Section 8: Canonical Ethernet II + IPv4 + UDP Encoder & Roundtrip -/

private theorem copy_span_loop_spec_aux (dst src : List Int) (wp sp i n rem : Int)
    (hrem : rem ≥ 0) (hi0 : 0 ≤ i) (hin : i ≤ n) (hrem_ge : n - i ≤ rem)
    (hwp0 : 0 ≤ wp) (hwp1 : wp + n ≤ aU8VecLenTyped dst) :
    aU8VecLenTyped (net_pkt_checked_copy_span_loop_typed dst wp src sp i n rem hrem) =
      aU8VecLenTyped dst ∧
    (∀ (k : Int), (k < wp + i ∨ wp + n ≤ k) →
      net_pkt_checked_get_u8_typed (net_pkt_checked_copy_span_loop_typed dst wp src sp i n rem hrem) k =
        net_pkt_checked_get_u8_typed dst k) ∧
    (∀ (j : Int), i ≤ j → j < n →
      net_pkt_checked_get_u8_typed (net_pkt_checked_copy_span_loop_typed dst wp src sp i n rem hrem) (wp + j) =
        net_pkt_checked_get_u8_typed src (sp + j)) := by
  induction hn : rem.toNat generalizing dst i rem with
  | zero =>
    have hge : i ≥ n := by omega
    rw [net_pkt_checked_copy_span_loop_typed]
    simp only [hge, ↓reduceDIte]
    exact ⟨trivial, fun _ _ => trivial, fun j hj0 hj1 => by omega⟩
  | succ k ih =>
    by_cases hge : i ≥ n
    · rw [net_pkt_checked_copy_span_loop_typed]
      simp only [hge, ↓reduceDIte]
      exact ⟨trivial, fun _ _ => trivial, fun j hj0 hj1 => by omega⟩
    · rw [net_pkt_checked_copy_span_loop_typed]
      simp only [hge, show ¬ (rem ≤ 0) by omega, ↓reduceDIte]
      let dst' := net_pkt_checked_put_u8_typed dst (wp + i) (net_pkt_checked_get_u8_typed src (sp + i))
      have ih' := ih dst' (i + 1) (rem - 1) (by omega) (by omega) (by omega) (by omega)
        (by rw [put_u8_len]; exact hwp1) (by omega)
      refine ⟨by rw [ih'.1, put_u8_len], ?_, ?_⟩
      · intro m hm
        rw [ih'.2.1 m (by omega), put_u8_get_ne dst (wp + i) m _ (by omega)]
      · intro j hj0 hj1
        by_cases hje : j = i
        · subst hje
          rw [ih'.2.1 (wp + j) (by omega)]
          have hb := get_u8_bounds src (sp + j)
          exact put_u8_get_same dst (wp + j) _ (by omega) (by omega) hb.1 hb.2
        · exact ih'.2.2 j (by omega) hj1

private theorem write_eth_hdr_len (dst : List Int) (wp : Int) :
    aU8VecLenTyped (net_pkt_checked_write_eth_hdr_typed dst wp) = aU8VecLenTyped dst := by
  unfold net_pkt_checked_write_eth_hdr_typed; dsimp only
  rw [put_be16_len]; repeat rw [put_u8_len]

private theorem write_eth_hdr_get_outside (dst : List Int) (wp k : Int)
    (hk : k < wp ∨ wp + 14 ≤ k) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_write_eth_hdr_typed dst wp) k =
      net_pkt_checked_get_u8_typed dst k := by
  unfold net_pkt_checked_write_eth_hdr_typed; dsimp only
  rw [put_be16_get_ne _ _ k _ (by omega) (by omega)]
  repeat (rw [put_u8_get_ne _ _ k _ (by omega)])

private theorem write_eth_hdr_etype (dst : List Int) (wp : Int)
    (hwp0 : 0 ≤ wp) (hwp1 : wp + 14 ≤ aU8VecLenTyped dst) :
    net_pkt_checked_get_be16_typed (net_pkt_checked_write_eth_hdr_typed dst wp) (wp + 12) = 2048 := by
  unfold net_pkt_checked_write_eth_hdr_typed; dsimp only
  exact put_be16_get_be16 _ (wp + 12) 2048 (by omega) (by simp only [put_u8_len]; omega) (by omega) (by omega)

private theorem write_ipv4_hdr_len (dst : List Int) (p3 tot_len src_ip dst_ip : Int) :
    aU8VecLenTyped (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) =
      aU8VecLenTyped dst := by
  unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
  rw [put_be32_len, put_be32_len, put_be16_len, put_u8_len, put_u8_len,
      put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]

private theorem write_ipv4_hdr_get_outside (dst : List Int) (p3 tot_len src_ip dst_ip k : Int)
    (hk : k < p3 ∨ p3 + 20 ≤ k) :
    net_pkt_checked_get_u8_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) k =
      net_pkt_checked_get_u8_typed dst k := by
  unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
  rw [put_be32_get_ne _ _ k _ (by omega) (by omega) (by omega) (by omega),
      put_be32_get_ne _ _ k _ (by omega) (by omega) (by omega) (by omega),
      put_be16_get_ne _ _ k _ (by omega) (by omega),
      put_u8_get_ne _ _ k _ (by omega), put_u8_get_ne _ _ k _ (by omega),
      put_be16_get_ne _ _ k _ (by omega) (by omega),
      put_be16_get_ne _ _ k _ (by omega) (by omega),
      put_be16_get_ne _ _ k _ (by omega) (by omega),
      put_u8_get_ne _ _ k _ (by omega), put_u8_get_ne _ _ k _ (by omega)]

private theorem write_ipv4_hdr_fields (dst : List Int) (p3 tot_len src_ip dst_ip : Int)
    (hp0 : 0 ≤ p3) (hp1 : p3 + 20 ≤ aU8VecLenTyped dst)
    (ht0 : 28 ≤ tot_len) (ht1 : tot_len ≤ 65535)
    (hs0 : 0 ≤ src_ip) (hs1 : src_ip ≤ 4294967295)
    (hd0 : 0 ≤ dst_ip) (hd1 : dst_ip ≤ 4294967295) :
    let out := net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip
    let base := 50449 + tot_len + (src_ip / 65536 + src_ip % 65536) + (dst_ip / 65536 + dst_ip % 65536)
    net_pkt_checked_get_u8_typed out p3 = 69 ∧
    net_pkt_checked_get_u8_typed out (p3 + 1) = 0 ∧
    net_pkt_checked_get_be16_typed out p3 = 17664 ∧
    net_pkt_checked_get_be16_typed out (p3 + 2) = tot_len ∧
    net_pkt_checked_get_be16_typed out (p3 + 4) = 0 ∧
    net_pkt_checked_get_be16_typed out (p3 + 6) = 16384 ∧
    net_pkt_checked_get_u8_typed out (p3 + 8) = 64 ∧
    net_pkt_checked_get_u8_typed out (p3 + 9) = 17 ∧
    net_pkt_checked_get_be16_typed out (p3 + 8) = 16401 ∧
    net_pkt_checked_get_be16_typed out (p3 + 10) = net_pkt_checked_csum_fold_typed base ∧
    net_pkt_checked_get_be16_typed out (p3 + 12) = src_ip / 65536 ∧
    net_pkt_checked_get_be16_typed out (p3 + 14) = src_ip % 65536 ∧
    net_pkt_checked_get_be16_typed out (p3 + 16) = dst_ip / 65536 ∧
    net_pkt_checked_get_be16_typed out (p3 + 18) = dst_ip % 65536 ∧
    net_pkt_checked_net_ipv4_checksum_typed out p3 20 = 0 := by
  dsimp only
  have hsh_s : aFxShrInt src_ip 16 = src_ip / 65536 :=
    fxShr_nonneg (k := 16) hs0 (by unfold aFxHalf; omega) (by omega)
  have han_s : aFxAndInt src_ip 65535 = src_ip % 65536 :=
    fxAnd_65535 hs0 (by unfold aFxHalf; omega)
  have hsh_d : aFxShrInt dst_ip 16 = dst_ip / 65536 :=
    fxShr_nonneg (k := 16) hd0 (by unfold aFxHalf; omega) (by omega)
  have han_d : aFxAndInt dst_ip 65535 = dst_ip % 65536 :=
    fxAnd_65535 hd0 (by unfold aFxHalf; omega)
  let base := 50449 + tot_len + (src_ip / 65536 + src_ip % 65536) + (dst_ip / 65536 + dst_ip % 65536)
  have hbase_b : 1 ≤ base ∧ base ≤ 65535 * 100 := by omega
  have hcs_b := csum_fold_bounds base (by omega)
  have h0 : net_pkt_checked_get_u8_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) p3 = 69 := by
    unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ p3 _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ p3 _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ p3 _ (by omega) (by omega),
        put_u8_get_ne _ _ p3 _ (by omega), put_u8_get_ne _ _ p3 _ (by omega),
        put_be16_get_ne _ _ p3 _ (by omega) (by omega),
        put_be16_get_ne _ _ p3 _ (by omega) (by omega),
        put_be16_get_ne _ _ p3 _ (by omega) (by omega),
        put_u8_get_ne _ _ p3 _ (by omega)]
    exact put_u8_get_same dst p3 69 hp0 (by omega) (by omega) (by omega)
  have h1 : net_pkt_checked_get_u8_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 1) = 0 := by
    unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 1) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 1) _ (by omega), put_u8_get_ne _ _ (p3 + 1) _ (by omega),
        put_be16_get_ne _ _ (p3 + 1) _ (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 1) _ (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 1) _ (by omega) (by omega)]
    exact put_u8_get_same _ (p3 + 1) 0 (by omega) (by rw [put_u8_len]; omega) (by omega) (by omega)
  have hw0 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) p3 = 17664 := by
    unfold net_pkt_checked_get_be16_typed; rw [h0, h1]; decide
  have hw1 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 2) = tot_len := by
    unfold net_pkt_checked_get_be16_typed net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 2) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 2) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 2) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 2) _ (by omega), put_u8_get_ne _ _ (p3 + 2) _ (by omega),
        put_be16_get_ne _ _ (p3 + 2) _ (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 2) _ (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 2 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 2 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 2 + 1) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 2 + 1) _ (by omega), put_u8_get_ne _ _ (p3 + 2 + 1) _ (by omega),
        put_be16_get_ne _ _ (p3 + 2 + 1) _ (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 2 + 1) _ (by omega) (by omega)]
    exact put_be16_get_be16 _ (p3 + 2) tot_len (by omega) (by rw [put_u8_len, put_u8_len]; omega) (by omega) ht1
  have hw2 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 4) = 0 := by
    unfold net_pkt_checked_get_be16_typed net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 4) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 4) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 4) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 4) _ (by omega), put_u8_get_ne _ _ (p3 + 4) _ (by omega),
        put_be16_get_ne _ _ (p3 + 4) _ (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 4 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 4 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 4 + 1) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 4 + 1) _ (by omega), put_u8_get_ne _ _ (p3 + 4 + 1) _ (by omega),
        put_be16_get_ne _ _ (p3 + 4 + 1) _ (by omega) (by omega)]
    exact put_be16_get_be16 _ (p3 + 4) 0 (by omega) (by rw [put_be16_len, put_u8_len, put_u8_len]; omega) (by omega) (by omega)
  have hw3 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 6) = 16384 := by
    unfold net_pkt_checked_get_be16_typed net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 6) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 6) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 6) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 6) _ (by omega), put_u8_get_ne _ _ (p3 + 6) _ (by omega),
        put_be32_get_ne _ _ (p3 + 6 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 6 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 6 + 1) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 6 + 1) _ (by omega), put_u8_get_ne _ _ (p3 + 6 + 1) _ (by omega)]
    exact put_be16_get_be16 _ (p3 + 6) 16384 (by omega)
      (by rw [put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega) (by omega) (by omega)
  have h8 : net_pkt_checked_get_u8_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 8) = 64 := by
    unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 8) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 8) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 8) _ (by omega) (by omega),
        put_u8_get_ne _ _ (p3 + 8) _ (by omega)]
    exact put_u8_get_same _ (p3 + 8) 64 (by omega)
      (by rw [put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega) (by omega) (by omega)
  have h9 : net_pkt_checked_get_u8_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 9) = 17 := by
    unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 9) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 9) _ (by omega) (by omega) (by omega) (by omega),
        put_be16_get_ne _ _ (p3 + 9) _ (by omega) (by omega)]
    exact put_u8_get_same _ (p3 + 9) 17 (by omega)
      (by rw [put_u8_len, put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega) (by omega) (by omega)
  have hw4 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 8) = 16401 := by
    unfold net_pkt_checked_get_be16_typed; rw [h8, show (p3 + 8) + 1 = p3 + 9 by omega, h9]; decide
  have hw5 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 10) =
      net_pkt_checked_csum_fold_typed base := by
    unfold net_pkt_checked_get_be16_typed net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [hsh_s, han_s, hsh_d, han_d,
        put_be32_get_ne _ _ (p3 + 10) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 10) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 10 + 1) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 10 + 1) _ (by omega) (by omega) (by omega) (by omega)]
    exact put_be16_get_be16 _ (p3 + 10) (net_pkt_checked_csum_fold_typed base) (by omega)
      (by rw [put_u8_len, put_u8_len, put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega)
      hcs_b.1 hcs_b.2
  have hw6 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 12) =
      src_ip / 65536 := by
    unfold net_pkt_checked_get_be16_typed net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 12) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 12 + 1) _ (by omega) (by omega) (by omega) (by omega)]
    exact put_be32_get_be16_hi _ (p3 + 12) src_ip (by omega)
      (by rw [put_be16_len, put_u8_len, put_u8_len, put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega)
      hs0 hs1
  have hw7 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 14) =
      src_ip % 65536 := by
    unfold net_pkt_checked_get_be16_typed net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [put_be32_get_ne _ _ (p3 + 14) _ (by omega) (by omega) (by omega) (by omega),
        put_be32_get_ne _ _ (p3 + 14 + 1) _ (by omega) (by omega) (by omega) (by omega),
        show p3 + 14 = (p3 + 12) + 2 by omega]
    exact put_be32_get_be16_lo _ (p3 + 12) src_ip (by omega)
      (by rw [put_be16_len, put_u8_len, put_u8_len, put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega)
      hs0 hs1
  have hw8 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 16) =
      dst_ip / 65536 := by
    unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    exact put_be32_get_be16_hi _ (p3 + 16) dst_ip (by omega)
      (by rw [put_be32_len, put_be16_len, put_u8_len, put_u8_len, put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega)
      hd0 hd1
  have hw9 : net_pkt_checked_get_be16_typed (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) (p3 + 18) =
      dst_ip % 65536 := by
    unfold net_pkt_checked_write_ipv4_hdr_typed; dsimp only
    rw [show p3 + 18 = (p3 + 16) + 2 by omega]
    exact put_be32_get_be16_lo _ (p3 + 16) dst_ip (by omega)
      (by rw [put_be32_len, put_be16_len, put_u8_len, put_u8_len, put_be16_len, put_be16_len, put_be16_len, put_u8_len, put_u8_len]; omega)
      hd0 hd1
  have hcsum0 : net_pkt_checked_net_ipv4_checksum_typed
      (net_pkt_checked_write_ipv4_hdr_typed dst p3 tot_len src_ip dst_ip) p3 20 = 0 := by
    rw [(net_pkt_csum_fold_and_loop_universal _ p3 20 0).2.2.2.2.1 hp0
          (by rw [write_ipv4_hdr_len]; exact hp1),
        csum_loop_20, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9]
    have hsum : 17664 + tot_len + 0 + 16384 + 16401 + net_pkt_checked_csum_fold_typed base +
        src_ip / 65536 + src_ip % 65536 + dst_ip / 65536 + dst_ip % 65536 =
        base + net_pkt_checked_csum_fold_typed base := by omega
    rw [hsum]
    exact csum_fold_self_cancel base hbase_b.1 hbase_b.2
  exact ⟨h0, h1, hw0, hw1, hw2, hw3, h8, h9, hw4, hw5, hw6, hw7, hw8, hw9, hcsum0⟩

theorem net_pkt_encode_size_and_check_universal
    (src_ip dst_ip src_port dst_port pay_off pay_len dst_len wp : Int) (pay : List Int) :
    ((0 ≤ pay_len ∧ pay_len ≤ 65507) →
      net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed pay_len = 42 + pay_len) ∧
    ((pay_len < 0 ∨ pay_len > 65507) →
      net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed pay_len = -12) ∧
    ((0 ≤ pay_len ∧ pay_len ≤ 65507 ∧
      0 ≤ src_ip ∧ src_ip ≤ 4294967295 ∧
      0 ≤ dst_ip ∧ dst_ip ≤ 4294967295 ∧
      0 ≤ src_port ∧ src_port ≤ 65535 ∧
      0 ≤ dst_port ∧ dst_port ≤ 65535 ∧
      net_pkt_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true ∧
      net_pkt_checked_check_span_typed dst_len wp (42 + pay_len) = true) →
      net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len dst_len wp = 42 + pay_len) ∧
    ((pay_len < 0 ∨ pay_len > 65507 ∨
      src_ip < 0 ∨ src_ip > 4294967295 ∨
      dst_ip < 0 ∨ dst_ip > 4294967295 ∨
      src_port < 0 ∨ src_port > 65535 ∨
      dst_port < 0 ∨ dst_port > 65535 ∨
      net_pkt_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = false ∨
      net_pkt_checked_check_span_typed dst_len wp (42 + pay_len) = false) →
      net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len dst_len wp = -12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨h0, h1⟩; unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed
    simp only [show ((decide (pay_len ≥ 0)) && (decide (pay_len ≤ 65507))) = true by
                 simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
  · intro hbad; unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed
    simp only [show ((decide (pay_len ≥ 0)) && (decide (pay_len ≤ 65507))) = false by
                 simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
               Bool.false_eq_true, ↓reduceDIte]
  · intro ⟨hp0, hp1, hs0, hs1, hd0, hd1, hsp0, hsp1, hdp0, hdp1, hps, hds⟩
    have hsz : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed pay_len = 42 + pay_len := by
      unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed
      simp only [show ((decide (pay_len ≥ 0)) && (decide (pay_len ≤ 65507))) = true by
                   simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
    unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed; dsimp only
    simp only [hsz, show ¬ (42 + pay_len < 0) by omega,
               show ¬ (src_ip < 0) by omega, show ¬ (src_ip > 4294967295) by omega,
               show ¬ (dst_ip < 0) by omega, show ¬ (dst_ip > 4294967295) by omega,
               show ¬ (src_port < 0) by omega, show ¬ (src_port > 65535) by omega,
               show ¬ (dst_port < 0) by omega, show ¬ (dst_port > 65535) by omega,
               hps, hds, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
  · intro hbad
    unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed; dsimp only
    by_cases hpl : pay_len < 0 ∨ pay_len > 65507
    · have hsz : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed pay_len = -12 := by
        unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed
        simp only [show ((decide (pay_len ≥ 0)) && (decide (pay_len ≤ 65507))) = false by
                     simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
                   Bool.false_eq_true, ↓reduceDIte]
      simp only [hsz, show (-12 : Int) < 0 by omega, ↓reduceDIte]
    · have hsz : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed pay_len = 42 + pay_len := by
        unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed
        simp only [show ((decide (pay_len ≥ 0)) && (decide (pay_len ≤ 65507))) = true by
                     simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ↓reduceDIte]
      simp only [hsz]
      have hcond : (if _h : 42 + pay_len < 0 then true
        else if _h : src_ip < 0 then true
        else if _h : src_ip > 4294967295 then true
        else if _h : dst_ip < 0 then true
        else if _h : dst_ip > 4294967295 then true
        else if _h : src_port < 0 then true
        else if _h : src_port > 65535 then true
        else if _h : dst_port < 0 then true
        else if _h : dst_port > 65535 then true
        else if _h : !(net_pkt_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len) then true
        else !(net_pkt_checked_check_span_typed dst_len wp (42 + pay_len))) = true := by
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        rename_i _ _ _ _ _ _ _ _ _ hps
        rcases hbad with h | h | h | h | h | h | h | h | h | h | h | h
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · simp only [h, Bool.not_false] at hps; contradiction
        · simp only [h, Bool.not_false]
      simp only [hcond, ↓reduceDIte]

theorem net_pkt_encode_into_error_untouched_and_canary_universal
    (src_ip dst_ip src_port dst_port pay_off pay_len wp : Int) (pay dst : List Int) :
    ((pay_len < 0 ∨
      net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len (aU8VecLenTyped dst) wp < 0) →
      net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len dst wp = dst) ∧
    (0 ≤ pay_len → pay_len ≤ 65507 →
      0 ≤ src_ip → src_ip ≤ 4294967295 →
      0 ≤ dst_ip → dst_ip ≤ 4294967295 →
      0 ≤ src_port → src_port ≤ 65535 →
      0 ≤ dst_port → dst_port ≤ 65535 →
      net_pkt_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true →
      net_pkt_checked_check_span_typed (aU8VecLenTyped dst) wp (42 + pay_len) = true →
      let out := net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len dst wp
      aU8VecLenTyped out = aU8VecLenTyped dst ∧
      ∀ (k : Int), (k < wp ∨ wp + 42 + pay_len ≤ k) →
        net_pkt_checked_get_u8_typed out k = net_pkt_checked_get_u8_typed dst k) := by
  constructor
  · intro hbad; unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
    have hcond : (if _h : pay_len < 0 then true
      else decide (net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len (aU8VecLenTyped dst) wp < 0)) = true := by
      rcases hbad with h | h
      · simp only [h, ↓reduceDIte]
      · split; · rfl
        simp only [decide_eq_true_eq]; exact h
    simp only [hcond, ↓reduceDIte]
  · intro hp0 hp1 hs0 hs1 hd0 hd1 hsp0 hsp1 hdp0 hdp1 hps hds
    dsimp only
    have hchk := (net_pkt_encode_size_and_check_universal src_ip dst_ip src_port dst_port
      pay_off pay_len (aU8VecLenTyped dst) wp pay).2.2.1
      ⟨hp0, hp1, hs0, hs1, hd0, hd1, hsp0, hsp1, hdp0, hdp1, hps, hds⟩
    have hds_b := (net_pkt_check_span_and_accessors_universal dst dst [] (aU8VecLenTyped dst) wp (42 + pay_len) 0 0 0).1.mp hds
    unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
    simp only [show ¬ (pay_len < 0) by omega, hchk, show ¬ (42 + pay_len < 0) by omega,
               decide_false, Bool.false_eq_true, ↓reduceDIte]
    have hlen4 : aU8VecLenTyped (net_pkt_checked_put_be16_typed (net_pkt_checked_put_be16_typed
      (net_pkt_checked_put_be16_typed (net_pkt_checked_put_be16_typed
        (net_pkt_checked_write_ipv4_hdr_typed (net_pkt_checked_write_eth_hdr_typed dst wp)
          (wp + 14) (28 + pay_len) src_ip dst_ip)
        (wp + 34) src_port) (wp + 36) dst_port) (wp + 38) (8 + pay_len)) (wp + 40) 0) =
      aU8VecLenTyped dst := by
      rw [put_be16_len, put_be16_len, put_be16_len, put_be16_len, write_ipv4_hdr_len, write_eth_hdr_len]
    have hcp := copy_span_loop_spec_aux _ pay (wp + 42) pay_off 0 pay_len pay_len
      (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hlen4]; omega)
    refine ⟨by rw [hcp.1, hlen4], ?_⟩
    intro k hk
    rw [hcp.2.1 k (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega),
        write_ipv4_hdr_get_outside _ _ _ _ _ k (by omega),
        write_eth_hdr_get_outside _ _ k (by omega)]

theorem net_pkt_encode_into_payload_identity_and_headers_universal
    (src_ip dst_ip src_port dst_port pay_off pay_len wp : Int) (pay dst : List Int)
    (hp0 : 0 ≤ pay_len) (hp1 : pay_len ≤ 65507)
    (hs0 : 0 ≤ src_ip) (hs1 : src_ip ≤ 4294967295)
    (hd0 : 0 ≤ dst_ip) (hd1 : dst_ip ≤ 4294967295)
    (hsp0 : 0 ≤ src_port) (hsp1 : src_port ≤ 65535)
    (hdp0 : 0 ≤ dst_port) (hdp1 : dst_port ≤ 65535)
    (hps : net_pkt_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true)
    (hds : net_pkt_checked_check_span_typed (aU8VecLenTyped dst) wp (42 + pay_len) = true) :
    let out := net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len dst wp
    (∀ (i : Int), 0 ≤ i → i < pay_len →
      net_pkt_checked_get_u8_typed out (wp + 42 + i) = net_pkt_checked_get_u8_typed pay (pay_off + i)) ∧
    net_pkt_checked_get_be16_typed out (wp + 12) = 2048 ∧
    net_pkt_checked_get_u8_typed out (wp + 14) = 69 ∧
    net_pkt_checked_get_be16_typed out (wp + 16) = 28 + pay_len ∧
    net_pkt_checked_get_be16_typed out (wp + 20) = 16384 ∧
    net_pkt_checked_get_u8_typed out (wp + 23) = 17 ∧
    net_pkt_checked_get_be16_typed out (wp + 34) = src_port ∧
    net_pkt_checked_get_be16_typed out (wp + 36) = dst_port ∧
    net_pkt_checked_get_be16_typed out (wp + 38) = 8 + pay_len ∧
    net_pkt_checked_net_ipv4_checksum_typed out (wp + 14) 20 = 0 := by
  dsimp only
  have hchk := (net_pkt_encode_size_and_check_universal src_ip dst_ip src_port dst_port
    pay_off pay_len (aU8VecLenTyped dst) wp pay).2.2.1
    ⟨hp0, hp1, hs0, hs1, hd0, hd1, hsp0, hsp1, hdp0, hdp1, hps, hds⟩
  have hds_b := (net_pkt_check_span_and_accessors_universal dst dst [] (aU8VecLenTyped dst) wp (42 + pay_len) 0 0 0).1.mp hds
  have hout_eq : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len dst wp =
    net_pkt_checked_copy_span_loop_typed
      (net_pkt_checked_put_be16_typed (net_pkt_checked_put_be16_typed
        (net_pkt_checked_put_be16_typed (net_pkt_checked_put_be16_typed
          (net_pkt_checked_write_ipv4_hdr_typed (net_pkt_checked_write_eth_hdr_typed dst wp)
            (wp + 14) (28 + pay_len) src_ip dst_ip)
          (wp + 34) src_port) (wp + 36) dst_port) (wp + 38) (8 + pay_len)) (wp + 40) 0)
      (wp + 42) pay pay_off 0 pay_len pay_len (by omega) := by
    unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
    simp only [show ¬ (pay_len < 0) by omega, hchk, show ¬ (42 + pay_len < 0) by omega,
               decide_false, Bool.false_eq_true, ↓reduceDIte]
  rw [hout_eq]
  let d1 := net_pkt_checked_write_eth_hdr_typed dst wp
  let d2 := net_pkt_checked_write_ipv4_hdr_typed d1 (wp + 14) (28 + pay_len) src_ip dst_ip
  let d3 := net_pkt_checked_put_be16_typed (net_pkt_checked_put_be16_typed d2 (wp + 34) src_port) (wp + 36) dst_port
  let d4 := net_pkt_checked_put_be16_typed (net_pkt_checked_put_be16_typed d3 (wp + 38) (8 + pay_len)) (wp + 40) 0
  have hd1_len : aU8VecLenTyped d1 = aU8VecLenTyped dst := write_eth_hdr_len dst wp
  have hd2_len : aU8VecLenTyped d2 = aU8VecLenTyped dst := by
    rw [write_ipv4_hdr_len, hd1_len]
  have hd4_len : aU8VecLenTyped d4 = aU8VecLenTyped dst := by
    simp only [d4, d3, put_be16_len, hd2_len]
  have hcp := copy_span_loop_spec_aux d4 pay (wp + 42) pay_off 0 pay_len pay_len
    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hd4_len]; omega)
  have hlt42 : ∀ (k : Int), k < wp + 42 →
      net_pkt_checked_get_u8_typed (net_pkt_checked_copy_span_loop_typed d4 (wp + 42) pay pay_off 0 pay_len pay_len (by omega)) k =
      net_pkt_checked_get_u8_typed d4 k :=
    fun k hk => hcp.2.1 k (by omega)
  have hlt34 : ∀ (k : Int), k < wp + 34 →
      net_pkt_checked_get_u8_typed (net_pkt_checked_copy_span_loop_typed d4 (wp + 42) pay pay_off 0 pay_len pay_len (by omega)) k =
      net_pkt_checked_get_u8_typed d2 k := by
    intro k hk
    rw [hlt42 k (by omega)]
    simp only [d4, d3]
    rw [put_be16_get_ne _ _ k _ (by omega) (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega),
        put_be16_get_ne _ _ k _ (by omega) (by omega)]
  have hbe_lt34 : ∀ (k : Int), k + 1 < wp + 34 →
      net_pkt_checked_get_be16_typed (net_pkt_checked_copy_span_loop_typed d4 (wp + 42) pay pay_off 0 pay_len pay_len (by omega)) k =
      net_pkt_checked_get_be16_typed d2 k := by
    intro k hk; unfold net_pkt_checked_get_be16_typed
    rw [hlt34 k (by omega), hlt34 (k + 1) (by omega)]
  have hv4 := write_ipv4_hdr_fields d1 (wp + 14) (28 + pay_len) src_ip dst_ip
    (by omega) (by rw [hd1_len]; omega) (by omega) (by omega) hs0 hs1 hd0 hd1
  dsimp only at hv4
  refine ⟨fun i hi0 hi1 => hcp.2.2 i hi0 hi1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbe_lt34 (wp + 12) (by omega)]
    unfold net_pkt_checked_get_be16_typed
    rw [write_ipv4_hdr_get_outside d1 (wp + 14) _ _ _ (wp + 12) (by omega),
        write_ipv4_hdr_get_outside d1 (wp + 14) _ _ _ (wp + 12 + 1) (by omega)]
    exact write_eth_hdr_etype dst wp (by omega) (by omega)
  · rw [hlt34 (wp + 14) (by omega)]; exact hv4.1
  · rw [hbe_lt34 (wp + 16) (by omega), show wp + 16 = (wp + 14) + 2 by omega]; exact hv4.2.2.2.1
  · rw [hbe_lt34 (wp + 20) (by omega), show wp + 20 = (wp + 14) + 6 by omega]; exact hv4.2.2.2.2.2.1
  · rw [hlt34 (wp + 23) (by omega), show wp + 23 = (wp + 14) + 9 by omega]; exact hv4.2.2.2.2.2.2.2.1
  · unfold net_pkt_checked_get_be16_typed
    rw [hlt42 (wp + 34) (by omega), hlt42 (wp + 34 + 1) (by omega)]
    simp only [d4, d3]
    rw [put_be16_get_ne _ _ (wp + 34) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 34) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 34) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 34 + 1) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 34 + 1) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 34 + 1) _ (by omega) (by omega)]
    exact put_be16_get_be16 d2 (wp + 34) src_port (by omega) (by rw [hd2_len]; omega) hsp0 hsp1
  · unfold net_pkt_checked_get_be16_typed
    rw [hlt42 (wp + 36) (by omega), hlt42 (wp + 36 + 1) (by omega)]
    simp only [d4, d3]
    rw [put_be16_get_ne _ _ (wp + 36) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 36) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 36 + 1) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 36 + 1) _ (by omega) (by omega)]
    exact put_be16_get_be16 _ (wp + 36) dst_port (by omega) (by rw [put_be16_len, hd2_len]; omega) hdp0 hdp1
  · unfold net_pkt_checked_get_be16_typed
    rw [hlt42 (wp + 38) (by omega), hlt42 (wp + 38 + 1) (by omega)]
    simp only [d4]
    rw [put_be16_get_ne _ _ (wp + 38) _ (by omega) (by omega),
        put_be16_get_ne _ _ (wp + 38 + 1) _ (by omega) (by omega)]
    exact put_be16_get_be16 d3 (wp + 38) (8 + pay_len) (by omega)
      (by simp only [d3, put_be16_len, hd2_len]; omega) (by omega) (by omega)
  · rw [(net_pkt_csum_fold_and_loop_universal _ (wp + 14) 20 0).2.2.2.2.1 (by omega) (by rw [hcp.1, hd4_len]; omega),
        csum_loop_20]
    rw [hbe_lt34 (wp + 14) (by omega), hbe_lt34 (wp + 14 + 2) (by omega),
        hbe_lt34 (wp + 14 + 4) (by omega), hbe_lt34 (wp + 14 + 6) (by omega),
        hbe_lt34 (wp + 14 + 8) (by omega), hbe_lt34 (wp + 14 + 10) (by omega),
        hbe_lt34 (wp + 14 + 12) (by omega), hbe_lt34 (wp + 14 + 14) (by omega),
        hbe_lt34 (wp + 14 + 16) (by omega), hbe_lt34 (wp + 14 + 18) (by omega),
        ← csum_loop_20 d2 (wp + 14),
        ← (net_pkt_csum_fold_and_loop_universal d2 (wp + 14) 20 0).2.2.2.2.1 (by omega) (by rw [hd2_len]; omega)]
    exact hv4.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem net_pkt_encode_roundtrip_validate_universal
    (src_ip dst_ip src_port dst_port pay_off pay_len wp flags max_ext max_tcp_opts max_pay : Int)
    (pay dst mt : List Int)
    (hp0 : 0 ≤ pay_len) (hp1 : pay_len ≤ 65507)
    (hs0 : 0 ≤ src_ip) (hs1 : src_ip ≤ 4294967295)
    (hd0 : 0 ≤ dst_ip) (hd1 : dst_ip ≤ 4294967295)
    (hsp0 : 0 ≤ src_port) (hsp1 : src_port ≤ 65535)
    (hdp0 : 0 ≤ dst_port) (hdp1 : dst_port ≤ 65535)
    (hps : net_pkt_checked_check_span_typed (aU8VecLenTyped pay) pay_off pay_len = true)
    (hds : net_pkt_checked_check_span_typed (aU8VecLenTyped dst) wp (42 + pay_len) = true)
    (hf0 : 0 ≤ flags) (hf1 : flags ≤ 63) (hfeth : net_pkt_checked_flag_set_p_typed flags 1 = true)
    (he : 0 < max_ext) (ht : 0 < max_tcp_opts) (hmp : pay_len ≤ max_pay) (hmp0 : 0 < max_pay)
    (hm : 10 ≤ aI64VecLenTyped mt) :
    let out := net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len dst wp
    let res := net_pkt_checked_net_pkt_validate_into_typed
      out wp (42 + pay_len) flags max_ext max_tcp_opts max_pay mt
    res = net_pkt_checked_meta_write_typed mt 0 4 17 0 14 34 42 pay_len src_port dst_port ∧
    net_pkt_checked_net_pkt_meta_rc_typed res = 0 ∧
    (aU8VecLenTyped (net_pkt_checked_net_pkt_encode_eth_ipv4_udp_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len) = 42 + pay_len ∧
      net_pkt_checked_net_pkt_validate_typed
        (net_pkt_checked_net_pkt_encode_eth_ipv4_udp_typed
          src_ip dst_ip src_port dst_port pay pay_off pay_len)
        0 (42 + pay_len) 63 8 8 65507 = 0) := by
  dsimp only
  have hmain : ∀ (d : List Int) (w fl me mto mp : Int) (m : List Int),
      net_pkt_checked_check_span_typed (aU8VecLenTyped d) w (42 + pay_len) = true →
      0 ≤ fl → fl ≤ 63 → net_pkt_checked_flag_set_p_typed fl 1 = true →
      0 < me → 0 < mto → pay_len ≤ mp → 0 < mp → 10 ≤ aI64VecLenTyped m →
      net_pkt_checked_net_pkt_validate_into_typed
        (net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
          src_ip dst_ip src_port dst_port pay pay_off pay_len d w)
        w (42 + pay_len) fl me mto mp m =
      net_pkt_checked_meta_write_typed m 0 4 17 0 14 34 42 pay_len src_port dst_port := by
    intro d w fl me mto mp m hdsp hfl0 hfl1 hfle hme hmto hmp1 hmp0' hm'
    let out := net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len d w
    have hlen : aU8VecLenTyped out = aU8VecLenTyped d :=
      ((net_pkt_encode_into_error_untouched_and_canary_universal
        src_ip dst_ip src_port dst_port pay_off pay_len w pay d).2
        hp0 hp1 hs0 hs1 hd0 hd1 hsp0 hsp1 hdp0 hdp1 hps hdsp).1
    have hflds := net_pkt_encode_into_payload_identity_and_headers_universal
      src_ip dst_ip src_port dst_port pay_off pay_len w pay d
      hp0 hp1 hs0 hs1 hd0 hd1 hsp0 hsp1 hdp0 hdp1 hps hdsp
    dsimp only at hflds
    have hsp_out : net_pkt_checked_check_span_typed (aU8VecLenTyped out) w (42 + pay_len) = true := by
      rw [hlen]; exact hdsp
    rw [((net_pkt_validate_eth_universal out m w (42 + pay_len) fl me mto mp).2.2
          hm' hfl0 hfl1 hme hmto hmp0' hsp_out).1 hfle]
    have het : net_pkt_checked_get_be16_typed out (w + 12) = 2048 := hflds.2.1
    rw [((net_pkt_validate_eth_universal out m w (42 + pay_len) fl me mto mp).2.1 (by omega)).1
          (by rw [het]; decide),
        het,
        (net_pkt_vlan_and_dispatch_eth_l3_universal out m w (42 + pay_len) 14 0 2048 fl me mto mp).2.1 rfl]
    have h69 : net_pkt_checked_get_u8_typed out (w + 14) = 69 := hflds.2.2.1
    have hv4 : aFxShrInt (net_pkt_checked_get_u8_typed out (w + 14)) 4 = 4 := by
      rw [h69]; decide
    have hihl : aFxAndInt (net_pkt_checked_get_u8_typed out (w + 14)) 15 = 5 := by
      rw [h69]; decide
    have htot : net_pkt_checked_get_be16_typed out (w + 14 + 2) = 28 + pay_len := by
      rw [show w + 14 + 2 = w + 16 by omega]; exact hflds.2.2.2.1
    have hff : net_pkt_checked_get_be16_typed out (w + 14 + 6) = 16384 := by
      rw [show w + 14 + 6 = w + 20 by omega]; exact hflds.2.2.2.2.1
    have hmf : aFxAndInt (aFxShrInt (net_pkt_checked_get_be16_typed out (w + 14 + 6)) 13) 1 = 0 := by
      rw [hff]; decide
    have hfo : aFxAndInt (net_pkt_checked_get_be16_typed out (w + 14 + 6)) 8191 = 0 := by
      rw [hff]; decide
    have hpr : net_pkt_checked_get_u8_typed out (w + 14 + 9) = 17 := by
      rw [show w + 14 + 9 = w + 23 by omega]; exact hflds.2.2.2.2.2.1
    have hcs : net_pkt_checked_net_ipv4_checksum_typed out (w + 14) 20 = 0 :=
      hflds.2.2.2.2.2.2.2.2.2
    rw [net_pkt_validate_ipv4_dispatch_universal out m w 14 (42 + pay_len - 14) 0 fl mto mp
          (by omega) hv4 (by rw [hihl]; omega) (by rw [hihl]; omega)
          (by rw [hihl, htot]; omega) (by rw [htot]; omega)
          (Or.inr (by rw [hihl]; exact hcs))
          (Or.inl (by rw [hihl]; omega))
          (Or.inl (by rw [hmf, hfo]; decide))]
    rw [hihl, htot, hpr, hfo, hmf]
    simp only [decide_true, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.not_true, Bool.and_false,
               show (14 : Int) + 5 * 4 = 34 by omega,
               show (28 + pay_len) - 5 * 4 = 8 + pay_len by omega,
               show (42 + pay_len) - 14 = 28 + pay_len by omega]
    have hsp : net_pkt_checked_get_be16_typed out (w + 34) = src_port := hflds.2.2.2.2.2.2.1
    have hdp : net_pkt_checked_get_be16_typed out (w + 34 + 2) = dst_port := by
      rw [show w + 34 + 2 = w + 36 by omega]; exact hflds.2.2.2.2.2.2.2.1
    have hul : net_pkt_checked_get_be16_typed out (w + 34 + 4) = 8 + pay_len := by
      rw [show w + 34 + 4 = w + 38 by omega]; exact hflds.2.2.2.2.2.2.2.2.1
    rw [((((net_pkt_validate_l4_universal out m w 4 17 0 14 34 (8 + pay_len) (28 + pay_len)
          (28 + pay_len) fl mto mp false).2.2.1 rfl).2 (by omega)).2 rfl).2
          (by rw [hul]; omega) (by rw [hul]; omega) (Or.inr hul)]
    rw [hsp, hdp, hul, show (34 : Int) + 8 = 42 by omega, show (8 + pay_len) - 8 = pay_len by omega]
    exact ((net_pkt_finish_pkt_universal 4 17 0 14 34 42 pay_len src_port dst_port
          (28 + pay_len) (28 + pay_len) fl mp m).2 (Or.inr rfl)).2 hmp1
  have h1 := hmain dst wp flags max_ext max_tcp_opts max_pay mt hds hf0 hf1 hfeth he ht hmp hmp0 hm
  have hsz : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_size_typed pay_len = 42 + pay_len :=
    (net_pkt_encode_size_and_check_universal src_ip dst_ip src_port dst_port pay_off pay_len (42 + pay_len) 0 pay).1 ⟨hp0, hp1⟩
  have hsp_alloc : net_pkt_checked_check_span_typed (42 + pay_len) 0 (42 + pay_len) = true := by
    unfold net_pkt_checked_check_span_typed; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hchk_alloc := (net_pkt_encode_size_and_check_universal src_ip dst_ip src_port dst_port
    pay_off pay_len (42 + pay_len) 0 pay).2.2.1
    ⟨hp0, hp1, hs0, hs1, hd0, hd1, hsp0, hsp1, hdp0, hdp1, hps, hsp_alloc⟩
  have halloc_eq : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len =
    net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len (aU8VecMakeTyped (42 + pay_len) 0) 0 := by
    unfold net_pkt_checked_net_pkt_encode_eth_ipv4_udp_typed; dsimp only
    simp only [hsz, show ¬ (42 + pay_len < 0) by omega, show ¬ (42 + pay_len > 65549) by omega,
               hchk_alloc, decide_false, Bool.false_eq_true, ↓reduceDIte]
  have hmk_len : aU8VecLenTyped (aU8VecMakeTyped (42 + pay_len) 0) = 42 + pay_len := by
    unfold aU8VecLenTyped aU8VecMakeTyped
    simp only [show ¬ (42 + pay_len < 0) by omega, ↓reduceIte, List.length_replicate,
               Int.ofNat_eq_natCast]; omega
  have halloc_len : aU8VecLenTyped (net_pkt_checked_net_pkt_encode_eth_ipv4_udp_typed
      src_ip dst_ip src_port dst_port pay pay_off pay_len) = 42 + pay_len := by
    rw [halloc_eq, ((net_pkt_encode_into_error_untouched_and_canary_universal
      src_ip dst_ip src_port dst_port pay_off pay_len 0 pay (aU8VecMakeTyped (42 + pay_len) 0)).2
      hp0 hp1 hs0 hs1 hd0 hd1 hsp0 hsp1 hdp0 hdp1 hps (by rw [hmk_len]; exact hsp_alloc)).1, hmk_len]
  have halloc_val : net_pkt_checked_net_pkt_validate_typed
      (net_pkt_checked_net_pkt_encode_eth_ipv4_udp_typed
        src_ip dst_ip src_port dst_port pay pay_off pay_len)
      0 (42 + pay_len) 63 8 8 65507 = 0 := by
    unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    rw [halloc_eq, hmain (aU8VecMakeTyped (42 + pay_len) 0) 0 63 8 8 65507
          net_pkt_checked_net_pkt_meta_new_typed
          (by rw [hmk_len]; exact hsp_alloc) (by omega) (by omega) (by decide)
          (by omega) (by omega) (by omega) (by omega) (by decide)]
    exact meta_write_rc _ (by decide) 0 4 17 0 14 34 42 pay_len src_port dst_port
  exact ⟨h1, by rw [h1]; exact meta_write_rc mt hm 0 4 17 0 14 34 42 pay_len src_port dst_port,
         halloc_len, halloc_val⟩

/-! ## Section 9: End-to-End Concrete Witness Theorems (Eth+VLAN+IPv4+UDP, IPv6+Ext+TCP, Encoder Canary & All 12 Error Codes) -/

theorem witness_eth_vlan_ipv4_udp_and_encoder_roundtrip :
    -- 1. Concrete Eth + 1 802.1Q VLAN + IPv4 (exact RFC 1071 csum) + UDP (50B) validated under all 63 flags
    (let pkt := sparseBuf 50 (fun i =>
      if i = 12 then 129 else if i = 13 then 0
      else if i = 16 then 8 else if i = 17 then 0
      else if i = 18 then 69 else if i = 21 then 32
      else if i = 24 then 64 else if i = 26 then 64 else if i = 27 then 17
      else if i = 28 then 38 else if i = 29 then 203
      else if i = 30 then 10 else if i = 33 then 1
      else if i = 34 then 10 else if i = 37 then 2
      else if i = 38 then 20 else if i = 39 then 233
      else if i = 40 then 0 else if i = 41 then 53
      else if i = 42 then 0 else if i = 43 then 12 else 0)
     net_pkt_checked_net_pkt_validate_into_typed pkt 0 50 63 4 8 1500 dirtyMeta =
       net_pkt_checked_meta_write_typed dirtyMeta 0 4 17 1 18 38 46 4 5353 53) ∧
    -- 2. Concrete Encoder roundtrip at non-zero pay_off=3 and non-zero wp=5 with 0xAA canary preservation
    (let pay := sparseBuf 10 (fun i => if i = 3 then 11 else if i = 4 then 22 else if i = 5 then 33 else if i = 6 then 44 else 0)
     let dst := sparseBuf 60 (fun _ => 170)
     let out := net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed 167772161 167772162 12345 53 pay 3 4 dst 5
     net_pkt_checked_get_u8_typed out 0 = 170 ∧
     net_pkt_checked_get_u8_typed out 4 = 170 ∧
     net_pkt_checked_get_u8_typed out 51 = 170 ∧
     net_pkt_checked_get_u8_typed out 59 = 170 ∧
     net_pkt_checked_get_u8_typed out 47 = 11 ∧
     net_pkt_checked_get_u8_typed out 48 = 22 ∧
     net_pkt_checked_get_u8_typed out 49 = 33 ∧
     net_pkt_checked_get_u8_typed out 50 = 44 ∧
     net_pkt_checked_net_ipv4_checksum_typed out 19 20 = 0 ∧
     net_pkt_checked_net_pkt_validate_into_typed out 5 46 63 8 8 1500 dirtyMeta =
       net_pkt_checked_meta_write_typed dirtyMeta 0 4 17 0 14 34 42 4 12345 53) := by
  constructor
  · dsimp only
    let f : Nat → Int := fun i =>
      if i = 12 then 129 else if i = 13 then 0
      else if i = 16 then 8 else if i = 17 then 0
      else if i = 18 then 69 else if i = 21 then 32
      else if i = 24 then 64 else if i = 26 then 64 else if i = 27 then 17
      else if i = 28 then 38 else if i = 29 then 203
      else if i = 30 then 10 else if i = 33 then 1
      else if i = 34 then 10 else if i = 37 then 2
      else if i = 38 then 20 else if i = 39 then 233
      else if i = 40 then 0 else if i = 41 then 53
      else if i = 42 then 0 else if i = 43 then 12 else 0
    let pkt := sparseBuf 50 f
    have hlen : aU8VecLenTyped pkt = 50 := sparseBuf_len 50 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 50 → net_pkt_checked_get_u8_typed pkt j = f j.toNat := by
      intro j hj0 hj1
      exact sparseBuf_get 50 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split))
        (by simp only [f]; repeat (first | omega | split))
    have hbe : ∀ (j : Int), 0 ≤ j → j + 1 < 50 →
        net_pkt_checked_get_be16_typed pkt j = f j.toNat * 256 + f (j + 1).toNat := by
      intro j hj0 hj1; unfold net_pkt_checked_get_be16_typed
      rw [hget j hj0 (by omega), hget (j + 1) (by omega) hj1]
    have hsp : net_pkt_checked_check_span_typed (aU8VecLenTyped pkt) 0 50 = true := by
      rw [hlen]; decide
    rw [((net_pkt_validate_eth_universal pkt dirtyMeta 0 50 63 4 8 1500).2.2
          (by rw [dirtyMeta_len]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsp).1
          (by decide)]
    have het0 : net_pkt_checked_get_be16_typed pkt (0 + 12) = 33024 := by
      rw [hbe (0 + 12) (by omega) (by omega)]; decide
    have het1 : net_pkt_checked_get_be16_typed pkt (0 + 16) = 2048 := by
      rw [hbe (0 + 16) (by omega) (by omega)]; decide
    rw [((net_pkt_validate_eth_universal pkt dirtyMeta 0 50 63 4 8 1500).2.1 (by omega)).2.2.1
          (by rw [het0]; decide) (by omega) (by rw [het1]; decide),
        het1,
        (net_pkt_vlan_and_dispatch_eth_l3_universal pkt dirtyMeta 0 50 18 1 2048 63 4 8 1500).2.1 rfl]
    have h69 : net_pkt_checked_get_u8_typed pkt (0 + 18) = 69 := by
      rw [hget (0 + 18) (by omega) (by omega)]; decide
    have htot : net_pkt_checked_get_be16_typed pkt (0 + 18 + 2) = 32 := by
      rw [hbe (0 + 18 + 2) (by omega) (by omega)]; decide
    have hff : net_pkt_checked_get_be16_typed pkt (0 + 18 + 6) = 16384 := by
      rw [hbe (0 + 18 + 6) (by omega) (by omega)]; decide
    have hpr : net_pkt_checked_get_u8_typed pkt (0 + 18 + 9) = 17 := by
      rw [hget (0 + 18 + 9) (by omega) (by omega)]; decide
    have hcs : net_pkt_checked_net_ipv4_checksum_typed pkt (0 + 18) 20 = 0 := by
      rw [(net_pkt_csum_fold_and_loop_universal pkt (0 + 18) 20 0).2.2.2.2.1 (by omega) (by rw [hlen]; omega),
          csum_loop_20]
      rw [hbe (0 + 18) (by omega) (by omega), hbe (0 + 18 + 2) (by omega) (by omega),
          hbe (0 + 18 + 4) (by omega) (by omega), hbe (0 + 18 + 6) (by omega) (by omega),
          hbe (0 + 18 + 8) (by omega) (by omega), hbe (0 + 18 + 10) (by omega) (by omega),
          hbe (0 + 18 + 12) (by omega) (by omega), hbe (0 + 18 + 14) (by omega) (by omega),
          hbe (0 + 18 + 16) (by omega) (by omega), hbe (0 + 18 + 18) (by omega) (by omega)]
      decide
    rw [net_pkt_validate_ipv4_dispatch_universal pkt dirtyMeta 0 18 (50 - 18) 1 63 8 1500
          (by omega) (by rw [h69]; decide) (by rw [h69]; decide) (by rw [h69]; decide)
          (by rw [h69, htot]; decide) (by rw [htot]; omega)
          (Or.inr (by rw [h69]; exact hcs)) (Or.inl (by rw [h69]; decide))
          (Or.inl (by rw [hff]; decide))]
    rw [h69, htot, hpr, hff]
    simp only [show aFxAndInt 69 15 = 5 by decide, show aFxAndInt 16384 8191 = 0 by decide,
               show aFxAndInt (aFxShrInt 16384 13) 1 = 0 by decide,
               decide_true, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.not_true, Bool.and_false,
               show (18 : Int) + 5 * 4 = 38 by omega, show (32 : Int) - 5 * 4 = 12 by omega,
               show (50 : Int) - 18 = 32 by omega]
    have hsp4 : net_pkt_checked_get_be16_typed pkt (0 + 38) = 5353 := by
      rw [hbe (0 + 38) (by omega) (by omega)]; decide
    have hdp4 : net_pkt_checked_get_be16_typed pkt (0 + 38 + 2) = 53 := by
      rw [hbe (0 + 38 + 2) (by omega) (by omega)]; decide
    have hul4 : net_pkt_checked_get_be16_typed pkt (0 + 38 + 4) = 12 := by
      rw [hbe (0 + 38 + 4) (by omega) (by omega)]; decide
    rw [((((net_pkt_validate_l4_universal pkt dirtyMeta 0 4 17 1 18 38 12 32 32 63 8 1500 false).2.2.1 rfl).2
          (by omega)).2 rfl).2 (by rw [hul4]; omega) (by rw [hul4]; omega) (Or.inr hul4)]
    rw [hsp4, hdp4, hul4]
    exact ((net_pkt_finish_pkt_universal 4 17 1 18 38 46 4 5353 53 32 32 63 1500 dirtyMeta).2
          (Or.inr rfl)).2 (by omega)
  · dsimp only
    let fp : Nat → Int := fun i =>
      if i = 3 then 11 else if i = 4 then 22 else if i = 5 then 33 else if i = 6 then 44 else 0
    let pay := sparseBuf 10 fp
    let dst := sparseBuf 60 (fun _ => 170)
    have hps : net_pkt_checked_check_span_typed (aU8VecLenTyped pay) 3 4 = true := by
      rw [sparseBuf_len]; decide
    have hds : net_pkt_checked_check_span_typed (aU8VecLenTyped dst) 5 (42 + 4) = true := by
      rw [sparseBuf_len]; decide
    have hcan := ((net_pkt_encode_into_error_untouched_and_canary_universal
      167772161 167772162 12345 53 3 4 5 pay dst).2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hps hds).2
    have hpay := net_pkt_encode_into_payload_identity_and_headers_universal
      167772161 167772162 12345 53 3 4 5 pay dst
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hps hds
    have hrt := (net_pkt_encode_roundtrip_validate_universal
      167772161 167772162 12345 53 3 4 5 63 8 8 1500 pay dst dirtyMeta
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hps hds
      (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
      (by rw [dirtyMeta_len]; omega)).1
    have hdp_get : ∀ (j : Int), 0 ≤ j → j < 60 → net_pkt_checked_get_u8_typed dst j = 170 :=
      fun j hj0 hj1 => sparseBuf_get 60 (fun _ => 170) j hj0 hj1 (by omega) (by omega)
    have hpp_get : ∀ (j : Int), 0 ≤ j → j < 10 → net_pkt_checked_get_u8_typed pay j = fp j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 10 fp j hj0 hj1
        (by simp only [fp]; repeat (first | omega | split))
        (by simp only [fp]; repeat (first | omega | split))
    refine ⟨by rw [hcan 0 (by omega)]; exact hdp_get 0 (by omega) (by omega),
            by rw [hcan 4 (by omega)]; exact hdp_get 4 (by omega) (by omega),
            by rw [hcan 51 (by omega)]; exact hdp_get 51 (by omega) (by omega),
            by rw [hcan 59 (by omega)]; exact hdp_get 59 (by omega) (by omega),
            by rw [show (47 : Int) = 5 + 42 + 0 by omega, hpay.1 0 (by omega) (by omega), hpp_get (3 + 0) (by omega) (by omega)]; rfl,
            by rw [show (48 : Int) = 5 + 42 + 1 by omega, hpay.1 1 (by omega) (by omega), hpp_get (3 + 1) (by omega) (by omega)]; rfl,
            by rw [show (49 : Int) = 5 + 42 + 2 by omega, hpay.1 2 (by omega) (by omega), hpp_get (3 + 2) (by omega) (by omega)]; rfl,
            by rw [show (50 : Int) = 5 + 42 + 3 by omega, hpay.1 3 (by omega) (by omega), hpp_get (3 + 3) (by omega) (by omega)]; rfl,
            hpay.2.2.2.2.2.2.2.2.2, hrt⟩

theorem witness_ipv6_ext_hdr_tcp_end_to_end :
    let pkt := sparseBuf 89 (fun i =>
      if i = 12 then 134 else if i = 13 then 221
      else if i = 14 then 96 else if i = 19 then 35 else if i = 20 then 0
      else if i = 54 then 6 else if i = 55 then 0
      else if i = 62 then 1 else if i = 63 then 187
      else if i = 64 then 200 else if i = 65 then 34
      else if i = 74 then 96 else if i = 75 then 18
      else if i = 82 then 2 else if i = 83 then 4 else if i = 84 then 5 else if i = 85 then 180
      else 0)
    net_pkt_checked_net_pkt_validate_into_typed pkt 0 89 53 4 8 1500 dirtyMeta =
      net_pkt_checked_meta_write_typed dirtyMeta 0 6 6 0 14 62 86 3 443 51234 := by
  dsimp only
  let f : Nat → Int := fun i =>
    if i = 12 then 134 else if i = 13 then 221
    else if i = 14 then 96 else if i = 19 then 35 else if i = 20 then 0
    else if i = 54 then 6 else if i = 55 then 0
    else if i = 62 then 1 else if i = 63 then 187
    else if i = 64 then 200 else if i = 65 then 34
    else if i = 74 then 96 else if i = 75 then 18
    else if i = 82 then 2 else if i = 83 then 4 else if i = 84 then 5 else if i = 85 then 180
    else 0
  let pkt := sparseBuf 89 f
  have hlen : aU8VecLenTyped pkt = 89 := sparseBuf_len 89 f
  have hget : ∀ (j : Int), 0 ≤ j → j < 89 → net_pkt_checked_get_u8_typed pkt j = f j.toNat :=
    fun j hj0 hj1 => sparseBuf_get 89 f j hj0 hj1
      (by simp only [f]; repeat (first | omega | split))
      (by simp only [f]; repeat (first | omega | split))
  have hbe : ∀ (j : Int), 0 ≤ j → j + 1 < 89 →
      net_pkt_checked_get_be16_typed pkt j = f j.toNat * 256 + f (j + 1).toNat := by
    intro j hj0 hj1; unfold net_pkt_checked_get_be16_typed
    rw [hget j hj0 (by omega), hget (j + 1) (by omega) hj1]
  have hsp : net_pkt_checked_check_span_typed (aU8VecLenTyped pkt) 0 89 = true := by
    rw [hlen]; decide
  rw [((net_pkt_validate_eth_universal pkt dirtyMeta 0 89 53 4 8 1500).2.2
        (by rw [dirtyMeta_len]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsp).1
        (by decide)]
  have het0 : net_pkt_checked_get_be16_typed pkt (0 + 12) = 34525 := by
    rw [hbe (0 + 12) (by omega) (by omega)]; decide
  rw [((net_pkt_validate_eth_universal pkt dirtyMeta 0 89 53 4 8 1500).2.1 (by omega)).1
        (by rw [het0]; decide),
      het0,
      (net_pkt_vlan_and_dispatch_eth_l3_universal pkt dirtyMeta 0 89 14 0 34525 53 4 8 1500).2.2.1 rfl]
  have hv6 : net_pkt_checked_get_u8_typed pkt (0 + 14) = 96 := by
    rw [hget (0 + 14) (by omega) (by omega)]; decide
  have hpl : net_pkt_checked_get_be16_typed pkt (0 + 14 + 4) = 35 := by
    rw [hbe (0 + 14 + 4) (by omega) (by omega)]; decide
  have hnh0 : net_pkt_checked_get_u8_typed pkt (0 + 14 + 6) = 0 := by
    rw [hget (0 + 14 + 6) (by omega) (by omega)]; decide
  rw [((net_pkt_ipv6_ext_hdr_pred_and_validate_ipv6_universal pkt dirtyMeta 0 14 (89 - 14) 0 53 4 8 1500 0).2.2
        (by omega)).2.2 (by rw [hv6]; decide) (by rw [hpl]; omega)]
  simp only [hpl, hnh0, show (0 : Int) + 14 + 40 = 54 by omega, show (54 : Int) + 35 = 89 by omega,
             show (40 : Int) + 35 = 75 by omega, show (89 : Int) - 14 = 75 by omega,
             show (35 : Int) + 1 = 36 by omega]
  have hnh1 : net_pkt_checked_get_u8_typed pkt 54 = 6 := by
    rw [hget 54 (by omega) (by omega)]; decide
  have hhl1 : net_pkt_checked_get_u8_typed pkt (54 + 1) = 0 := by
    rw [hget (54 + 1) (by omega) (by omega)]; decide
  rw [(net_pkt_walk_ipv6_ext_step_universal pkt dirtyMeta 0 14 54 89 0 0 0 0 75 75 53 4 8 1500 36
        (by omega) (by decide) (by omega) (by decide) (by omega) (by omega)).2
        (by omega) (Or.inr rfl) (Or.inl (by omega)) (Or.inl (by omega)) (by rw [hhl1]; omega) (Or.inl (by omega))]
  simp only [hnh1, hhl1, show (0 : Int) + 1 = 1 by omega, show (1 : Int) * 8 = 8 by omega,
             show (54 : Int) + 8 = 62 by omega, show (36 : Int) - 1 = 35 by omega,
             show net_pkt_checked_ipv6_ext_mark_seen_typed 0 0 0 = 0 by decide]
  rw [(net_pkt_walk_ipv6_ext_errors_universal pkt dirtyMeta 0 14 62 89 6 1 0 0 75 75 53 4 8 1500 35 (by omega)).1
        (by decide)]
  simp only [show (62 : Int) - 0 = 62 by omega, show (89 : Int) - 62 = 27 by omega,
             show decide (Int.fmod (Int.fdiv (0 : Int) 16) 2 = 1) = false by decide]
  have hsp6 : net_pkt_checked_get_be16_typed pkt (0 + 62) = 443 := by
    rw [hbe (0 + 62) (by omega) (by omega)]; decide
  have hdp6 : net_pkt_checked_get_be16_typed pkt (0 + 62 + 2) = 51234 := by
    rw [hbe (0 + 62 + 2) (by omega) (by omega)]; decide
  have hdoff : net_pkt_checked_get_u8_typed pkt (0 + 62 + 12) = 96 := by
    rw [hget (0 + 62 + 12) (by omega) (by omega)]; decide
  have htfl : net_pkt_checked_get_u8_typed pkt (0 + 62 + 13) = 18 := by
    rw [hget (0 + 62 + 13) (by omega) (by omega)]; decide
  have hopt_ok : net_pkt_checked_check_tcp_opts_loop_typed pkt (0 + 62 + 20) (0 + 62 + 6 * 4) 0 8 (6 * 4 - 20) (by omega) = 0 := by
    have hk : net_pkt_checked_get_u8_typed pkt (0 + 62 + 20) = 2 := by rw [hget (0 + 62 + 20) (by omega) (by omega)]; decide
    have hl : net_pkt_checked_get_u8_typed pkt (0 + 62 + 20 + 1) = 4 := by rw [hget (0 + 62 + 20 + 1) (by omega) (by omega)]; decide
    rw [((net_pkt_tcp_opts_loop_universal pkt (0 + 62 + 20) (0 + 62 + 6 * 4) 0 8 (6 * 4 - 20) (by omega)).2.2.1 (by omega) (by omega)).2.2.2.2
          (by rw [hk]; omega) (by rw [hk]; omega) (by omega) (by omega) |>.2
          (by rw [hl]; omega) (by rw [hl]; omega)]
    rw [hl]
    exact (net_pkt_tcp_opts_loop_universal pkt (0 + 62 + 20 + 4) (0 + 62 + 6 * 4) 1 8 (6 * 4 - 20 - 1) (by omega)).1 (by omega)
  rw [(((net_pkt_validate_l4_universal pkt dirtyMeta 0 6 6 0 14 62 27 75 75 53 8 1500 false).2.2.2.1 rfl).2
        (by omega)).2.2 (by rw [hdoff]; decide) (by rw [hdoff]; decide)
        (Or.inr (by rw [htfl]; exact (net_pkt_tcp_flags_illegal_universal 18 _).2.2.2.1)) |>.2
        (Or.inr (by simp only [hdoff, show aFxShrInt 96 4 = 6 by decide, hopt_ok]; omega))]
  rw [hsp6, hdp6, hdoff]
  simp only [show aFxShrInt 96 4 = 6 by decide, show (6 : Int) * 4 = 24 by omega,
             show (62 : Int) + 24 = 86 by omega, show (27 : Int) - 24 = 3 by omega]
  exact ((net_pkt_finish_pkt_universal 6 6 0 14 62 86 3 443 51234 75 75 53 1500 dirtyMeta).2
        (Or.inr rfl)).2 (by omega)

theorem witness_all_twelve_error_codes :
    -- -1: invalid flags (64)
    net_pkt_checked_net_pkt_validate_typed (sparseBuf 20 (fun _ => 0)) 0 20 64 4 8 1500 = -1 ∧
    -- -2: 3 stacked VLAN tags (> 2 depth)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 26 (fun i => if i = 12 ∨ i = 16 ∨ i = 20 then 129 else 0)) 0 26 1 4 8 1500 = -2 ∧
    -- -3: Eth 0x0800 with IPv6 version nibble (0x60)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 34 (fun i => if i = 12 then 8 else if i = 14 then 96 else 0)) 0 34 1 4 8 1500 = -3 ∧
    -- -4: IPv4 IHL=4 (< 5)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 20 (fun i => if i = 0 then 68 else 0)) 0 20 0 4 8 1500 = -4 ∧
    -- -5: IPv4 bad RFC 1071 checksum under VERIFY_IPV4_CSUM (2)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 20 (fun i => if i = 0 then 69 else if i = 3 then 20 else 0)) 0 20 2 4 8 1500 = -5 ∧
    -- -6: IPv4 fragment (MF=1) under FORBID_FRAGMENTS (4)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 20 (fun i => if i = 0 then 69 else if i = 3 then 20 else if i = 6 then 32 else 0))
      0 20 4 4 8 1500 = -6 ∧
    -- -7: IPv6 Routing Header Type 0 rejected unconditionally (even flags=0!)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 48 (fun i => if i = 0 then 96 else if i = 5 then 8 else if i = 6 then 43 else if i = 40 then 17 else 0))
      0 48 0 4 8 1500 = -7 ∧
    -- -8: truncated UDP (l4_len=4 < 8)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 24 (fun i => if i = 0 then 69 else if i = 3 then 24 else if i = 9 then 17 else 0))
      0 24 0 4 8 1500 = -8 ∧
    -- -9: TCP XMAS flags (0x29=41) under STRICT_TCP_FLAGS (16)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 40 (fun i => if i = 0 then 69 else if i = 3 then 40 else if i = 9 then 6
                              else if i = 32 then 80 else if i = 33 then 41 else 0))
      0 40 16 4 8 1500 = -9 ∧
    -- -10: trailing byte beyond IPv4 total_len under FORBID_TRAILING (32)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 29 (fun i => if i = 0 then 69 else if i = 3 then 28 else if i = 9 then 17 else if i = 25 then 8 else 0))
      0 29 32 4 8 1500 = -10 ∧
    -- -11: UDP payload (4B) exceeds max_payload (2B)
    net_pkt_checked_net_pkt_validate_typed
      (sparseBuf 32 (fun i => if i = 0 then 69 else if i = 3 then 32 else if i = 9 then 17 else if i = 25 then 12 else 0))
      0 32 0 4 8 2 = -11 ∧
    -- -12: encoder dst too small (41 < 42) returns -12 & leaves dst untouched
    (let d := sparseBuf 41 (fun _ => 170)
     net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed 0 0 0 0 (sparseBuf 0 (fun _ => 0)) 0 0 41 0 = -12 ∧
     net_pkt_checked_net_pkt_encode_eth_ipv4_udp_into_typed 0 0 0 0 (sparseBuf 0 (fun _ => 0)) 0 0 d 0 = d) := by
  have hm_new : 10 ≤ aI64VecLenTyped net_pkt_checked_net_pkt_meta_new_typed := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    exact ((net_pkt_validate_bad_args_and_short_meta_universal _ _ 0 20 64 4 8 1500).2 hm_new (Or.inr (Or.inl (by omega)))).2
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 12 ∨ i = 16 ∨ i = 20 then 129 else 0
    let b := sparseBuf 26 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 26 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 26 f j hj0 hj1 (by simp only [f]; split <;> omega) (by simp only [f]; split <;> omega)
    have hbe : ∀ (j : Int), 0 ≤ j → j + 1 < 26 → net_pkt_checked_get_be16_typed b j = f j.toNat * 256 + f (j + 1).toNat := by
      intro j hj0 hj1; unfold net_pkt_checked_get_be16_typed; rw [hget j hj0 (by omega), hget (j + 1) (by omega) hj1]
    rw [((net_pkt_validate_eth_universal b _ 0 26 1 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).1 (by decide),
        ((net_pkt_validate_eth_universal b _ 0 26 1 4 8 1500).2.1 (by omega)).2.2.2.2.1
          (by rw [hbe (0 + 12) (by omega) (by omega)]; decide) (by omega)
          (by rw [hbe (0 + 16) (by omega) (by omega)]; decide)
          (by rw [hbe (0 + 20) (by omega) (by omega)]; decide)]
    exact meta_fail_rc_typed _ (-2) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 12 then 8 else if i = 14 then 96 else 0
    let b := sparseBuf 34 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 34 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 34 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have het : net_pkt_checked_get_be16_typed b (0 + 12) = 2048 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 12) (by omega) (by omega), hget (0 + 12 + 1) (by omega) (by omega)]; decide
    rw [((net_pkt_validate_eth_universal b _ 0 34 1 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).1 (by decide),
        ((net_pkt_validate_eth_universal b _ 0 34 1 4 8 1500).2.1 (by omega)).1 (by rw [het]; decide),
        het, (net_pkt_vlan_and_dispatch_eth_l3_universal b _ 0 34 14 0 2048 1 4 8 1500).2.1 rfl,
        ((net_pkt_validate_ipv4_errors_universal b _ 0 14 (34 - 14) 0 1 8 1500).2 (by omega)).1
          (by rw [hget (0 + 14) (by omega) (by omega)]; decide)]
    exact meta_fail_rc_typed _ (-3) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 68 else 0
    let b := sparseBuf 20 f
    have h0 : net_pkt_checked_get_u8_typed b 0 = 68 :=
      sparseBuf_get 20 f 0 (by omega) (by decide) (by decide) (by decide)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 68 := h0
    rw [((net_pkt_validate_eth_universal b _ 0 20 0 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        ((net_pkt_validate_ipv4_errors_universal b _ 0 0 20 0 0 8 1500).2 (by omega)).2.1
          (by rw [h00]; decide) (Or.inl (by rw [h00]; decide))]
    exact meta_fail_rc_typed _ (-4) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 69 else if i = 3 then 20 else 0
    let b := sparseBuf 20 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 20 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 20 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have hbe : ∀ (j : Int), 0 ≤ j → j + 1 < 20 → net_pkt_checked_get_be16_typed b j = f j.toNat * 256 + f (j + 1).toNat := by
      intro j hj0 hj1; unfold net_pkt_checked_get_be16_typed; rw [hget j hj0 (by omega), hget (j + 1) (by omega) hj1]
    have h0 : net_pkt_checked_get_u8_typed b 0 = 69 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 69 := h0
    have htot : net_pkt_checked_get_be16_typed b (0 + 0 + 2) = 20 := by rw [hbe (0 + 0 + 2) (by omega) (by omega)]; decide
    have hcs_ne : net_pkt_checked_net_ipv4_checksum_typed b (0 + 0) 20 ≠ 0 := by
      rw [(net_pkt_csum_fold_and_loop_universal b (0 + 0) 20 0).2.2.2.2.1 (by omega) (by rw [sparseBuf_len]; decide),
          csum_loop_20]
      rw [hbe (0 + 0) (by omega) (by omega), hbe (0 + 0 + 2) (by omega) (by omega), hbe (0 + 0 + 4) (by omega) (by omega),
          hbe (0 + 0 + 6) (by omega) (by omega), hbe (0 + 0 + 8) (by omega) (by omega), hbe (0 + 0 + 10) (by omega) (by omega),
          hbe (0 + 0 + 12) (by omega) (by omega), hbe (0 + 0 + 14) (by omega) (by omega), hbe (0 + 0 + 16) (by omega) (by omega),
          hbe (0 + 0 + 18) (by omega) (by omega)]
      decide
    rw [((net_pkt_validate_eth_universal b _ 0 20 2 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        ((net_pkt_validate_ipv4_errors_universal b _ 0 0 20 0 2 8 1500).2 (by omega)).2.2
          (by rw [h00]; decide) (by rw [h00]; decide) (by rw [h00]; decide)
          (by rw [h00, htot]; decide) (by rw [htot]; omega) |>.1 (by decide) (by rw [h00]; exact hcs_ne)]
    exact meta_fail_rc_typed _ (-5) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 69 else if i = 3 then 20 else if i = 6 then 32 else 0
    let b := sparseBuf 20 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 20 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 20 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have h0 : net_pkt_checked_get_u8_typed b 0 = 69 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 69 := h0
    have htot : net_pkt_checked_get_be16_typed b (0 + 0 + 2) = 20 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 2) (by omega) (by omega), hget (0 + 0 + 2 + 1) (by omega) (by omega)]; decide
    have hff : net_pkt_checked_get_be16_typed b (0 + 0 + 6) = 8192 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 6) (by omega) (by omega), hget (0 + 0 + 6 + 1) (by omega) (by omega)]; decide
    rw [((net_pkt_validate_eth_universal b _ 0 20 4 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        ((net_pkt_validate_ipv4_errors_universal b _ 0 0 20 0 4 8 1500).2 (by omega)).2.2
          (by rw [h00]; decide) (by rw [h00]; decide) (by rw [h00]; decide)
          (by rw [h00, htot]; decide) (by rw [htot]; omega) |>.2 (Or.inl (by decide)) |>.2.2
          (Or.inl (by rw [h00]; decide)) |>.1 (by rw [hff]; decide) (by decide)]
    exact meta_fail_rc_typed _ (-6) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 96 else if i = 5 then 8 else if i = 6 then 43 else if i = 40 then 17 else 0
    let b := sparseBuf 48 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 48 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 48 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have h0 : net_pkt_checked_get_u8_typed b 0 = 96 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 96 := h0
    have hpl : net_pkt_checked_get_be16_typed b (0 + 0 + 4) = 8 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 4) (by omega) (by omega), hget (0 + 0 + 4 + 1) (by omega) (by omega)]; decide
    have hnh : net_pkt_checked_get_u8_typed b (0 + 0 + 6) = 43 := hget (0 + 0 + 6) (by omega) (by omega)
    rw [((net_pkt_validate_eth_universal b _ 0 48 0 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.2.1
          (by omega) (by rw [h0]; decide),
        ((net_pkt_ipv6_ext_hdr_pred_and_validate_ipv6_universal b _ 0 0 48 0 0 4 8 1500 0).2.2 (by omega)).2.2
          (by rw [h00]; decide) (by rw [hpl]; omega)]
    simp only [hpl, hnh, show (0 : Int) + 0 + 40 = 40 by omega, show (40 : Int) + 8 = 48 by omega,
               show (8 : Int) + 1 = 9 by omega]
    rw [((net_pkt_walk_ipv6_ext_errors_universal b _ 0 0 40 48 43 0 0 0 48 48 0 4 8 1500 9 (by omega)).2
          (by decide)).2.2 (by omega) (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hget (40 + 2) (by omega) (by omega)⟩)))))))]
    exact meta_fail_rc_typed _ (-7) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 69 else if i = 3 then 24 else if i = 9 then 17 else 0
    let b := sparseBuf 24 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 24 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 24 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have h0 : net_pkt_checked_get_u8_typed b 0 = 69 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 69 := h0
    have htot : net_pkt_checked_get_be16_typed b (0 + 0 + 2) = 24 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 2) (by omega) (by omega), hget (0 + 0 + 2 + 1) (by omega) (by omega)]; decide
    have hff : net_pkt_checked_get_be16_typed b (0 + 0 + 6) = 0 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 6) (by omega) (by omega), hget (0 + 0 + 6 + 1) (by omega) (by omega)]; decide
    have hpr : net_pkt_checked_get_u8_typed b (0 + 0 + 9) = 17 := hget (0 + 0 + 9) (by omega) (by omega)
    rw [((net_pkt_validate_eth_universal b _ 0 24 0 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        net_pkt_validate_ipv4_dispatch_universal b _ 0 0 24 0 0 8 1500 (by omega) (by rw [h00]; decide)
          (by rw [h00]; decide) (by rw [h00]; decide) (by rw [h00, htot]; decide) (by rw [htot]; omega)
          (Or.inl (by decide)) (Or.inl (by rw [h00]; decide)) (Or.inl (by rw [hff]; decide))]
    rw [h00, htot, hff, hpr]
    simp only [show aFxAndInt 69 15 = 5 by decide, show aFxAndInt 0 8191 = 0 by decide,
               show aFxAndInt (aFxShrInt 0 13) 1 = 0 by decide,
               decide_true, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.not_true, Bool.and_false,
               show (0 : Int) + 5 * 4 = 20 by omega,
               show (24 : Int) - 5 * 4 = 4 by omega]
    rw [((net_pkt_validate_l4_universal b _ 0 4 17 0 0 20 4 24 24 0 8 1500 false).2.2.1 rfl).1 (by omega)]
    exact meta_fail_rc_typed _ (-8) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 69 else if i = 3 then 40 else if i = 9 then 6
      else if i = 32 then 80 else if i = 33 then 41 else 0
    let b := sparseBuf 40 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 40 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 40 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have h0 : net_pkt_checked_get_u8_typed b 0 = 69 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 69 := h0
    have htot : net_pkt_checked_get_be16_typed b (0 + 0 + 2) = 40 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 2) (by omega) (by omega), hget (0 + 0 + 2 + 1) (by omega) (by omega)]; decide
    have hff : net_pkt_checked_get_be16_typed b (0 + 0 + 6) = 0 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 6) (by omega) (by omega), hget (0 + 0 + 6 + 1) (by omega) (by omega)]; decide
    have hpr : net_pkt_checked_get_u8_typed b (0 + 0 + 9) = 6 := hget (0 + 0 + 9) (by omega) (by omega)
    have hdoff : net_pkt_checked_get_u8_typed b (0 + 20 + 12) = 80 := hget (0 + 20 + 12) (by omega) (by omega)
    have htfl : net_pkt_checked_get_u8_typed b (0 + 20 + 13) = 41 := hget (0 + 20 + 13) (by omega) (by omega)
    rw [((net_pkt_validate_eth_universal b _ 0 40 16 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        net_pkt_validate_ipv4_dispatch_universal b _ 0 0 40 0 16 8 1500 (by omega) (by rw [h00]; decide)
          (by rw [h00]; decide) (by rw [h00]; decide) (by rw [h00, htot]; decide) (by rw [htot]; omega)
          (Or.inl (by decide)) (Or.inl (by rw [h00]; decide)) (Or.inl (by rw [hff]; decide))]
    rw [h00, htot, hff, hpr]
    simp only [show aFxAndInt 69 15 = 5 by decide, show aFxAndInt 0 8191 = 0 by decide,
               show aFxAndInt (aFxShrInt 0 13) 1 = 0 by decide,
               decide_true, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.not_true, Bool.and_false,
               show (0 : Int) + 5 * 4 = 20 by omega,
               show (40 : Int) - 5 * 4 = 20 by omega]
    rw [(((net_pkt_validate_l4_universal b _ 0 4 6 0 0 20 20 40 40 16 8 1500 false).2.2.2.1 rfl).2 (by omega)).2.1
          (by rw [hdoff]; decide) (by rw [hdoff]; decide) (by decide)
          (by rw [htfl]; exact (net_pkt_tcp_flags_illegal_universal 41 _).1.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))))]
    exact meta_fail_rc_typed _ (-9) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 69 else if i = 3 then 28 else if i = 9 then 17 else if i = 25 then 8 else 0
    let b := sparseBuf 29 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 29 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 29 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have h0 : net_pkt_checked_get_u8_typed b 0 = 69 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 69 := h0
    have htot : net_pkt_checked_get_be16_typed b (0 + 0 + 2) = 28 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 2) (by omega) (by omega), hget (0 + 0 + 2 + 1) (by omega) (by omega)]; decide
    have hff : net_pkt_checked_get_be16_typed b (0 + 0 + 6) = 0 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 6) (by omega) (by omega), hget (0 + 0 + 6 + 1) (by omega) (by omega)]; decide
    have hpr : net_pkt_checked_get_u8_typed b (0 + 0 + 9) = 17 := hget (0 + 0 + 9) (by omega) (by omega)
    have hul : net_pkt_checked_get_be16_typed b (0 + 20 + 4) = 8 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 20 + 4) (by omega) (by omega), hget (0 + 20 + 4 + 1) (by omega) (by omega)]; decide
    rw [((net_pkt_validate_eth_universal b _ 0 29 32 4 8 1500).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        net_pkt_validate_ipv4_dispatch_universal b _ 0 0 29 0 32 8 1500 (by omega) (by rw [h00]; decide)
          (by rw [h00]; decide) (by rw [h00]; decide) (by rw [h00, htot]; decide) (by rw [htot]; omega)
          (Or.inl (by decide)) (Or.inl (by rw [h00]; decide)) (Or.inl (by rw [hff]; decide))]
    rw [h00, htot, hff, hpr]
    simp only [show aFxAndInt 69 15 = 5 by decide, show aFxAndInt 0 8191 = 0 by decide,
               show aFxAndInt (aFxShrInt 0 13) 1 = 0 by decide,
               decide_true, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.not_true, Bool.and_false,
               show (0 : Int) + 5 * 4 = 20 by omega,
               show (28 : Int) - 5 * 4 = 8 by omega]
    rw [((((net_pkt_validate_l4_universal b _ 0 4 17 0 0 20 8 28 29 32 8 1500 false).2.2.1 rfl).2 (by omega)).2 rfl).2
          (by rw [hul]; omega) (by rw [hul]; omega) (Or.inr hul),
        (net_pkt_finish_pkt_universal 4 17 0 0 20 (20 + 8) _ _ _ 28 29 32 1500 _).1 (by decide) (by omega)]
    exact meta_fail_rc_typed _ (-10) hm_new
  · unfold net_pkt_checked_net_pkt_validate_typed; dsimp only
    let f : Nat → Int := fun i => if i = 0 then 69 else if i = 3 then 32 else if i = 9 then 17 else if i = 25 then 12 else 0
    let b := sparseBuf 32 f
    have hget : ∀ (j : Int), 0 ≤ j → j < 32 → net_pkt_checked_get_u8_typed b j = f j.toNat :=
      fun j hj0 hj1 => sparseBuf_get 32 f j hj0 hj1 (by simp only [f]; repeat (first | omega | split)) (by simp only [f]; repeat (first | omega | split))
    have h0 : net_pkt_checked_get_u8_typed b 0 = 69 := hget 0 (by omega) (by omega)
    have h00 : net_pkt_checked_get_u8_typed b (0 + 0) = 69 := h0
    have htot : net_pkt_checked_get_be16_typed b (0 + 0 + 2) = 32 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 2) (by omega) (by omega), hget (0 + 0 + 2 + 1) (by omega) (by omega)]; decide
    have hff : net_pkt_checked_get_be16_typed b (0 + 0 + 6) = 0 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 0 + 6) (by omega) (by omega), hget (0 + 0 + 6 + 1) (by omega) (by omega)]; decide
    have hpr : net_pkt_checked_get_u8_typed b (0 + 0 + 9) = 17 := hget (0 + 0 + 9) (by omega) (by omega)
    have hul : net_pkt_checked_get_be16_typed b (0 + 20 + 4) = 12 := by
      unfold net_pkt_checked_get_be16_typed; rw [hget (0 + 20 + 4) (by omega) (by omega), hget (0 + 20 + 4 + 1) (by omega) (by omega)]; decide
    rw [((net_pkt_validate_eth_universal b _ 0 32 0 4 8 2).2.2 hm_new (by omega) (by omega)
          (by omega) (by omega) (by omega) (by rw [sparseBuf_len]; decide)).2 (by decide) |>.2.1
          (by omega) (by rw [h0]; decide),
        net_pkt_validate_ipv4_dispatch_universal b _ 0 0 32 0 0 8 2 (by omega) (by rw [h00]; decide)
          (by rw [h00]; decide) (by rw [h00]; decide) (by rw [h00, htot]; decide) (by rw [htot]; omega)
          (Or.inl (by decide)) (Or.inl (by rw [h00]; decide)) (Or.inl (by rw [hff]; decide))]
    rw [h00, htot, hff, hpr]
    simp only [show aFxAndInt 69 15 = 5 by decide, show aFxAndInt 0 8191 = 0 by decide,
               show aFxAndInt (aFxShrInt 0 13) 1 = 0 by decide,
               decide_true, show ¬ ((0 : Int) = 1) by omega, decide_false, Bool.not_true, Bool.and_false,
               show (0 : Int) + 5 * 4 = 20 by omega,
               show (32 : Int) - 5 * 4 = 12 by omega]
    rw [((((net_pkt_validate_l4_universal b _ 0 4 17 0 0 20 12 32 32 0 8 2 false).2.2.1 rfl).2 (by omega)).2 rfl).2
          (by rw [hul]; omega) (by rw [hul]; omega) (Or.inr hul),
        hul,
        ((net_pkt_finish_pkt_universal 4 17 0 0 20 (20 + 8) (12 - 8) _ _ 32 32 0 2 _).2 (Or.inr rfl)).1 (by omega)]
    exact meta_fail_rc_typed _ (-11) hm_new
  · dsimp only
    let d := sparseBuf 41 (fun _ => 170)
    have hchk : net_pkt_checked_net_pkt_encode_eth_ipv4_udp_check_typed
        0 0 0 0 (sparseBuf 0 (fun _ => 0)) 0 0 41 0 = -12 :=
      (net_pkt_encode_size_and_check_universal 0 0 0 0 0 0 41 0 (sparseBuf 0 (fun _ => 0))).2.2.2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))))))))
    exact ⟨hchk, (net_pkt_encode_into_error_untouched_and_canary_universal
      0 0 0 0 0 0 0 (sparseBuf 0 (fun _ => 0)) d).1 (Or.inr (by rw [sparseBuf_len, show Int.ofNat 41 = 41 from rfl, hchk]; omega))⟩

end NetPktCheckedProof

#print axioms NetPktCheckedProof.net_pkt_flags_and_constants_universal
#print axioms NetPktCheckedProof.net_pkt_check_span_and_accessors_universal
#print axioms NetPktCheckedProof.net_pkt_meta_new_rc_write_fail_universal
#print axioms NetPktCheckedProof.net_pkt_clear_short_meta_universal
#print axioms NetPktCheckedProof.net_pkt_validate_bad_args_and_short_meta_universal
#print axioms NetPktCheckedProof.net_pkt_csum_fold_and_loop_universal
#print axioms NetPktCheckedProof.net_pkt_vlan_and_dispatch_eth_l3_universal
#print axioms NetPktCheckedProof.net_pkt_validate_eth_universal
#print axioms NetPktCheckedProof.net_pkt_ipv4_opts_loop_universal
#print axioms NetPktCheckedProof.net_pkt_validate_ipv4_errors_universal
#print axioms NetPktCheckedProof.net_pkt_validate_ipv4_dispatch_universal
#print axioms NetPktCheckedProof.net_pkt_ipv6_ext_hdr_pred_and_validate_ipv6_universal
#print axioms NetPktCheckedProof.net_pkt_walk_ipv6_ext_errors_universal
#print axioms NetPktCheckedProof.net_pkt_walk_ipv6_ext_step_universal
#print axioms NetPktCheckedProof.net_pkt_tcp_flags_illegal_universal
#print axioms NetPktCheckedProof.net_pkt_tcp_opts_loop_universal
#print axioms NetPktCheckedProof.net_pkt_finish_pkt_universal
#print axioms NetPktCheckedProof.net_pkt_validate_l4_universal
#print axioms NetPktCheckedProof.net_pkt_validate_into_payload_in_bounds_universal
#print axioms NetPktCheckedProof.net_pkt_validate_convenience_and_err_msg_universal
#print axioms NetPktCheckedProof.net_pkt_encode_size_and_check_universal
#print axioms NetPktCheckedProof.net_pkt_encode_into_error_untouched_and_canary_universal
#print axioms NetPktCheckedProof.net_pkt_encode_into_payload_identity_and_headers_universal
#print axioms NetPktCheckedProof.net_pkt_encode_roundtrip_validate_universal
#print axioms NetPktCheckedProof.witness_eth_vlan_ipv4_udp_and_encoder_roundtrip
#print axioms NetPktCheckedProof.witness_ipv6_ext_hdr_tcp_end_to_end
#print axioms NetPktCheckedProof.witness_all_twelve_error_codes
