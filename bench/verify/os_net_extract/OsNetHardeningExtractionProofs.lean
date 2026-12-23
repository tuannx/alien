-- @alien-proof: extracted
-- Mechanically extracted constant and behavioral refinement proofs connecting
-- OsNetHardeningExtracted (from lib/os/net_{quic_reasm,h2,tcp_srv,tcp_srv_access}.aln)
-- to the protocol model definitions in OsNetHardeningSafety.lean.
import AlienPrelude
import OsNetHardeningExtracted
import OsNetHardeningSafety

namespace OsNetHardeningExtractionProofs

open AlienPrelude
open OsNetHardeningExtracted
open OsNetHardeningSafety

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

/-- NHE1: All six mechanically extracted AlienNet hardening constants match their exact
    protocol model definitions in `OsNetHardeningSafety`. -/
theorem NHE1_extracted_constants_match_model :
    quic_reasm_max_segs_int = Int.ofNat QUIC_REASM_MAX_SEGS ∧
    h2_max_headers_int = Int.ofNat H2_MAX_HEADERS ∧
    h2_max_header_list_size_int = Int.ofNat H2_MAX_HEADER_LIST_SIZE ∧
    h2_max_header_table_size_int = Int.ofNat H2_MAX_HEADER_TABLE_SIZE ∧
    srv_cookie_rotate_ms_int = Int.ofNat SRV_COOKIE_ROTATE_MS ∧
    srv_max_consumed_cookies_int = Int.ofNat SRV_MAX_CONSUMED_COOKIES := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- NHE2: Extracted `hpack_entry_size` from `lib/os/net_h2.aln` exactly refines
    `OsNetHardeningSafety.hpackEntrySize` for all byte strings within 61-bit fixnum range. -/
theorem NHE2_extracted_hpack_entry_size_refines_model [AValModel]
    (nm val : List UInt8)
    (hbound : nm.length + val.length + 32 <= 1152921504606846975) :
    hpack_entry_size (AVal.str nm) (AVal.str val) =
      AVal.int (Int.ofNat (hpackEntrySize nm.length val.length)) := by
  have h1 : (nm.length : Int) <= 1152921504606846975 := by omega
  have h2 : (val.length : Int) <= 1152921504606846975 := by omega
  have h12 : (nm.length : Int) + (val.length : Int) <= 1152921504606846975 := by omega
  have h123 : (nm.length : Int) + (val.length : Int) + 32 <= 1152921504606846975 := by omega
  have hfix1 : aIsFix (nm.length : Int) = true := aIsFix_true (by omega) h1
  have hfix2 : aIsFix (val.length : Int) = true := aIsFix_true (by omega) h2
  have hfix12 : aIsFix ((nm.length : Int) + (val.length : Int)) = true := aIsFix_true (by omega) h12
  have hfix32 : aIsFix 32 = true := aIsFix_true (by omega) (by omega)
  have hadd1 : aFxAdd (AVal.int (nm.length : Int)) (AVal.int (val.length : Int)) =
      AVal.int ((nm.length : Int) + (val.length : Int)) := by
    simp only [aFxAdd, hfix1, hfix2, Bool.and_self, ↓reduceIte, aFxAddInt]
    rw [aFxWrap_id (by omega) h1, aFxWrap_id (by omega) h2, aFxWrap_id (by omega) h12]
  have hadd2 : aFxAdd (AVal.int ((nm.length : Int) + (val.length : Int))) (AVal.int 32) =
      AVal.int ((nm.length : Int) + (val.length : Int) + 32) := by
    simp only [aFxAdd, hfix12, hfix32, Bool.and_self, ↓reduceIte, aFxAddInt]
    rw [aFxWrap_id (by omega) h12, aFxWrap_id (x := 32) (by omega) (by omega), aFxWrap_id (by omega) h123]
  have hlenN : aLen (AVal.str nm) = AVal.int (nm.length : Int) := by
    simp [aLen]
  have hlenV : aLen (AVal.str val) = AVal.int (val.length : Int) := by
    simp [aLen]
  unfold hpack_entry_size hpackEntrySize
  simp only [aGuardTy, aIsStr, ↓reduceIte]
  rw [hlenN, hlenV, hadd1, hadd2, aRet61_eq (by omega) h123]
  have heq : (nm.length : Int) + (val.length : Int) + 32 =
      Int.ofNat (nm.length + val.length + 32) := by
    rw [Int.ofNat_eq_natCast]; omega
  exact congrArg AVal.int heq

/-- NHE3: Extracted `os_net_h2_hpack_dyn_new` from `lib/os/net_h2.aln` constructs an empty
    HPACK dynamic table (`entries = nil`, `size = 0`) whose `max_size` is clamped to
    `[0, H2_MAX_HEADER_TABLE_SIZE]`. -/
theorem NHE3_extracted_hpack_dyn_new_well_formed [AValModel]
    (maxSz : Int)
    (hlo : -1152921504606846976 <= maxSz) (hhi : maxSz <= 1152921504606846975) :
    let clamped : Int :=
      if maxSz < 0 then 0
      else if maxSz > Int.ofNat H2_MAX_HEADER_TABLE_SIZE then Int.ofNat H2_MAX_HEADER_TABLE_SIZE
      else maxSz
    os_net_h2_hpack_dyn_new (AVal.int maxSz) =
      AVal.vec [AVal.sym "__struct_h2dyntable", AVal.nil, AVal.int 0, AVal.int clamped] := by
  dsimp only
  unfold os_net_h2_hpack_dyn_new H2_MAX_HEADER_TABLE_SIZE
  have hfix : aIsFix maxSz = true := aIsFix_true hlo hhi
  have hfix0 : aIsFix 0 = true := rfl
  have hfix4096 : aIsFix 4096 = true := rfl
  have hin : aIn61 (AVal.int maxSz) = true := aIn61_true hlo hhi
  have hms :
      (if aTruth (aFxLt (AVal.int maxSz) (AVal.int 0)) = true then AVal.int 0
       else if aTruth (aFxGt (AVal.int maxSz) (AVal.int 4096)) = true then AVal.int 4096
       else AVal.int maxSz) =
      AVal.int (if maxSz < 0 then 0 else if maxSz > 4096 then 4096 else maxSz) := by
    simp only [aFxLt, aFxGt, hfix, hfix0, hfix4096, Bool.and_self, ↓reduceIte, aTruth_aBool]
    by_cases h1 : maxSz < 0
    · simp [h1]
    · by_cases h2 : maxSz > 4096 <;> simp [h1, h2]
  simp only [aGuard, hin, ↓reduceIte, hms]
  have hcl_in : aIn61 (AVal.int (if maxSz < 0 then 0 else if maxSz > 4096 then 4096 else maxSz)) = true := by
    by_cases h1 : maxSz < 0
    · simp [h1, aIn61]
    · by_cases h2 : maxSz > 4096
      · simp [h1, h2, aIn61]
      · simp [h1, h2, aIn61, hlo, hhi]
  simp only [make_h2dyntable, aGuardTy, aIsList, aGuard, show aIn61 (AVal.int 0) = true from rfl,
    hcl_in, ↓reduceIte, aIsBoxedStruct, List.length_cons, List.length_nil]
  rfl

private theorem aFxShr_nonneg_pow (m : Int) (sh : Nat)
    (hm0 : 0 <= m) (hmHi : m <= 1125899906842624) (hsh : sh <= 6) :
    aFxShr (AVal.int m) (AVal.int (sh : Int)) = AVal.int (m / ((2 ^ sh : Nat) : Int)) := by
  have hm61 : m <= 1152921504606846975 := by omega
  have hfixM : aIsFix m = true := aIsFix_true (by omega) hm61
  have hfixSh : aIsFix (sh : Int) = true := aIsFix_true (by omega) (by omega)
  have hwrapM : aFxWrap m = m := aFxWrap_id (by omega) hm61
  have hwrapSh : aFxWrap (sh : Int) = (sh : Int) := aFxWrap_id (by omega) (by omega)
  have hmodSh : (Int.emod (sh : Int) 64).toNat = sh := by
    have h1 : Int.emod (sh : Int) 64 = (sh : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; exact Int.toNat_natCast sh
  have hpow : ((2 : Int) ^ sh) = ((2 ^ sh : Nat) : Int) := by
    rw [Int.natCast_pow]; rfl
  have hpowPos : (0 : Int) < ((2 ^ sh : Nat) : Int) := by
    have h1 : 0 < 2 ^ sh := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hdivLo : (-1152921504606846976 : Int) <= m / ((2 ^ sh : Nat) : Int) := by
    have h0 : 0 <= m / ((2 ^ sh : Nat) : Int) := Int.ediv_nonneg hm0 (by omega)
    omega
  have hdivHi : m / ((2 ^ sh : Nat) : Int) <= 1152921504606846975 := by
    have hle : m / ((2 ^ sh : Nat) : Int) <= m := @Int.ediv_le_self m ((2 ^ sh : Nat) : Int) hm0
    omega
  unfold aFxShr aFxShrInt
  simp only [hfixM, hfixSh, Bool.and_self, ↓reduceIte, hwrapSh, hmodSh, hwrapM, hpow]
  have hf : Int.fdiv m ((2 ^ sh : Nat) : Int) = m / ((2 ^ sh : Nat) : Int) :=
    Int.fdiv_eq_ediv_of_nonneg (a := m) (b := ((2 ^ sh : Nat) : Int)) (by omega)
  rw [hf, aFxWrap_id hdivLo hdivHi]

private theorem aFxShl_nonneg_pow (bc : Int) (sh : Nat)
    (hbc0 : 0 <= bc) (hprodHi : bc * ((2 ^ sh : Nat) : Int) <= 1125899906842624) (hsh : sh <= 6) :
    aFxShl (AVal.int bc) (AVal.int (sh : Int)) = AVal.int (bc * ((2 ^ sh : Nat) : Int)) := by
  have hpowPos : (1 : Int) <= ((2 ^ sh : Nat) : Int) := by
    have h1 : 0 < 2 ^ sh := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hbcHi : bc <= 1125899906842624 := by
    have hle : bc * 1 <= bc * ((2 ^ sh : Nat) : Int) := Int.mul_le_mul_of_nonneg_left hpowPos hbc0
    omega
  have hfixBc : aIsFix bc = true := aIsFix_true (by omega) (by omega)
  have hfixSh : aIsFix (sh : Int) = true := aIsFix_true (by omega) (by omega)
  have hwrapSh : aFxWrap (sh : Int) = (sh : Int) := aFxWrap_id (by omega) (by omega)
  have hmodSh : (Int.emod (sh : Int) 64).toNat = sh := by
    have h1 : Int.emod (sh : Int) 64 = (sh : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; exact Int.toNat_natCast sh
  have hmodBc : Int.emod bc aFxModVal = bc := by
    unfold aFxModVal; exact Int.emod_eq_of_lt hbc0 (by omega)
  unfold aFxShl aFxShlInt
  simp only [hfixBc, hfixSh, Bool.and_self, ↓reduceIte, hwrapSh, hmodSh, hmodBc]
  rw [Nat.shiftLeft_eq, Int.ofNat_eq_natCast, Int.natCast_mul, Int.toNat_of_nonneg hbc0]
  have hprodLo : (-1152921504606846976 : Int) <= bc * ((2 ^ sh : Nat) : Int) := by
    have h0 : 0 <= bc * ((2 ^ sh : Nat) : Int) := Int.mul_nonneg hbc0 (by omega)
    omega
  exact congrArg AVal.int (aFxWrap_id hprodLo (by omega))

/-- NHE4: Extracted `os_net_quic_compute_pto_from_rtt` from `lib/os/net_quic_reasm.aln`
    refines `OsNetHardeningSafety.computePtoFromRtt` identically for ALL 61-bit `srtt`,
    `rvar`, `probes` (including the full `sh ∈ [0..6]` exponential backoff shift path),
    and `maxPtoMs <= 2^50` (including the `maxPtoMs < 1 -> 1` floor), inheriting
    `NH6_pto_clamped_positive` on the live extracted implementation. -/
theorem NHE4_extracted_quic_pto_refines_model [AValModel]
    (srtt rvar probes maxPtoMs : Int)
    (hsLo : -1152921504606846976 <= srtt) (hsHi : srtt <= 1152921504606846975)
    (hrLo : -1152921504606846976 <= rvar) (hrHi : rvar <= 1152921504606846975)
    (hpLo : -1152921504606846976 <= probes) (hpHi : probes <= 1152921504606846975)
    (hmLo : -1152921504606846976 <= maxPtoMs) (hmHi : maxPtoMs <= 1125899906842624) :
    os_net_quic_compute_pto_from_rtt (AVal.int srtt) (AVal.int rvar) (AVal.int probes) (AVal.int maxPtoMs) =
      AVal.int (computePtoFromRtt srtt rvar probes maxPtoMs) := by
  have hmHi61 : maxPtoMs <= 1152921504606846975 := by omega
  have hfixS : aIsFix srtt = true := aIsFix_true hsLo hsHi
  have hfixR : aIsFix rvar = true := aIsFix_true hrLo hrHi
  have hfixP : aIsFix probes = true := aIsFix_true hpLo hpHi
  have hfixM : aIsFix maxPtoMs = true := aIsFix_true hmLo hmHi61
  have hfix0 : aIsFix 0 = true := rfl
  have hfix1 : aIsFix 1 = true := rfl
  have hfix4 : aIsFix 4 = true := rfl
  have hfix6 : aIsFix 6 = true := rfl
  have hfix25 : aIsFix 25 = true := rfl
  have hmLt : aFxLt (AVal.int maxPtoMs) (AVal.int 1) = aBool (decide (maxPtoMs < 1)) := by
    simp only [aFxLt, hfixM, hfix1, Bool.and_self, ↓reduceIte]
  unfold os_net_quic_compute_pto_from_rtt computePtoFromRtt
  simp only [aGuard, aIn61_true hsLo hsHi, aIn61_true hrLo hrHi,
    aIn61_true hpLo hpHi, aIn61_true hmLo hmHi61, ↓reduceIte]
  rw [hmLt, aTruth_aBool]
  by_cases hm1 : maxPtoMs < 1
  · simp [hm1, aRet61, aIn61]
  · simp only [hm1, decide_false, Bool.false_eq_true, ↓reduceIte]
    let s : Int := if srtt < 0 then 0 else if srtt > maxPtoMs then maxPtoMs else srtt
    let rv : Int := if rvar < 0 then 0 else if rvar > maxPtoMs then maxPtoMs else rvar
    have hsB : 0 <= s ∧ s <= maxPtoMs := by
      dsimp only [s]
      by_cases h1 : srtt < 0
      · simp [h1]; omega
      · by_cases h2 : srtt > maxPtoMs <;> simp [h1, h2] <;> omega
    have hrB : 0 <= rv ∧ rv <= maxPtoMs := by
      dsimp only [rv]
      by_cases h1 : rvar < 0
      · simp [h1]; omega
      · by_cases h2 : rvar > maxPtoMs <;> simp [h1, h2] <;> omega
    have hcE : forall x : Int, aIsFix x = true ->
        (if aTruth (aFxLt (AVal.int x) (AVal.int 0)) = true then AVal.int 0
         else if aTruth (aFxGt (AVal.int x) (AVal.int maxPtoMs)) = true then AVal.int maxPtoMs
         else AVal.int x) = AVal.int (if x < 0 then 0 else if x > maxPtoMs then maxPtoMs else x) := by
      intro x hx
      simp only [aFxLt, aFxGt, hx, hfix0, hfixM, Bool.and_self, reduceIte, aTruth_aBool]
      by_cases h1 : x < 0
      . simp [h1]
      . by_cases h2 : x > maxPtoMs <;> simp [h1, h2]
    have hfixRv : aIsFix rv = true := aIsFix_true (by omega) (by omega)
    have hfixS' : aIsFix s = true := aIsFix_true (by omega) (by omega)
    have hwrapS : aFxWrap s = s := aFxWrap_id (by omega) (by omega)
    have hwrapRv : aFxWrap rv = rv := aFxWrap_id (by omega) (by omega)
    have hwrapM : aFxWrap maxPtoMs = maxPtoMs := aFxWrap_id hmLo hmHi61
    have hdivE : aFxDiv (AVal.int maxPtoMs) (AVal.int 4) = AVal.int (maxPtoMs / 4) := by
      unfold aFxDiv
      simp only [hfixM, hfix4, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h4ne : ((4 : Int) == 0) = false := rfl
      rw [h4ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : Int.fdiv maxPtoMs 4 = maxPtoMs / 4 :=
        Int.fdiv_eq_ediv_of_nonneg (a := maxPtoMs) (b := 4) (by omega)
      rw [hf, aFxWrap_id (by omega) (by omega)]
    have h4rvE : aFxMul (AVal.int 4) (AVal.int rv) = AVal.int (4 * rv) := by
      simp only [aFxMul, hfix4, hfixRv, Bool.and_self, ↓reduceIte, aFxMulInt]
      rw [aFxWrap_id (x := 4) (by omega) (by omega), hwrapRv, aFxWrap_id (by omega) (by omega)]
    let var4c : Int := if rv > maxPtoMs / 4 then maxPtoMs else 4 * rv
    have hvar4B : 0 <= var4c ∧ var4c <= maxPtoMs := by
      dsimp only [var4c]; split <;> omega
    have hvar4E :
        (if aTruth (aFxGt (AVal.int rv) (aFxDiv (AVal.int maxPtoMs) (AVal.int 4))) = true
         then AVal.int maxPtoMs else aFxMul (AVal.int 4) (AVal.int rv)) = AVal.int var4c := by
      rw [hdivE, h4rvE]
      dsimp only [var4c]
      simp only [aFxGt, hfixRv, aIsFix_true (by omega : (-1152921504606846976 : Int) <= maxPtoMs / 4) (by omega),
        Bool.and_self, ↓reduceIte, aTruth_aBool]
      by_cases h : rv > maxPtoMs / 4 <;> simp [h]
    let v1c : Int := if var4c > 1 then var4c else 1
    have hv1B : 1 <= v1c ∧ v1c <= maxPtoMs := by
      dsimp only [v1c]; split <;> omega
    have hfixV4 : aIsFix var4c = true := aIsFix_true (by omega) (by omega)
    have hfixV1 : aIsFix v1c = true := aIsFix_true (by omega) (by omega)
    have hwrapV1 : aFxWrap v1c = v1c := aFxWrap_id (by omega) (by omega)
    have hv1E :
        (if aTruth (aFxGt (AVal.int var4c) (AVal.int 1)) = true then AVal.int var4c else AVal.int 1) =
        AVal.int v1c := by
      dsimp only [v1c]
      simp only [aFxGt, hfixV4, hfix1, Bool.and_self, ↓reduceIte, aTruth_aBool]
      by_cases h : var4c > 1 <;> simp [h]
    let bc : Int :=
      if v1c > maxPtoMs - s ∨ 25 > maxPtoMs - (s + v1c) then maxPtoMs else s + (v1c + 25)
    have hbcB : 1 <= bc ∧ bc <= maxPtoMs := by
      dsimp only [bc]; split <;> omega
    have hAdd : forall a b : Int, -1152921504606846976 <= a -> a <= 1152921504606846975 ->
        -1152921504606846976 <= b -> b <= 1152921504606846975 -> -1152921504606846976 <= a + b ->
        a + b <= 1152921504606846975 -> aFxAdd (AVal.int a) (AVal.int b) = AVal.int (a + b) := by
      intro a b h1 h2 h3 h4 h5 h6
      simp only [aFxAdd, aIsFix_true h1 h2, aIsFix_true h3 h4, Bool.and_self, reduceIte, aFxAddInt]
      rw [aFxWrap_id h1 h2, aFxWrap_id h3 h4, aFxWrap_id h5 h6]
    have hSub : forall a b : Int, -1152921504606846976 <= a -> a <= 1152921504606846975 ->
        -1152921504606846976 <= b -> b <= 1152921504606846975 -> -1152921504606846976 <= a - b ->
        a - b <= 1152921504606846975 -> aFxSub (AVal.int a) (AVal.int b) = AVal.int (a - b) := by
      intro a b h1 h2 h3 h4 h5 h6
      simp only [aFxSub, aIsFix_true h1 h2, aIsFix_true h3 h4, Bool.and_self, reduceIte, aFxSubInt]
      rw [aFxWrap_id h1 h2, aFxWrap_id h3 h4, aFxWrap_id h5 h6]
    have hsub1 := hSub maxPtoMs s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd1 := hAdd s v1c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hsub2 := hSub maxPtoMs (s + v1c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd2 := hAdd v1c 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hadd3 := hAdd s (v1c + 25) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hbaseE :
        (if aTruth
            (let __xal_or := aFxGt (AVal.int v1c) (aFxSub (AVal.int maxPtoMs) (AVal.int s))
             if aTruth __xal_or = true then __xal_or
             else aFxGt (AVal.int 25) (aFxSub (AVal.int maxPtoMs) (aFxAdd (AVal.int s) (AVal.int v1c)))) = true
         then AVal.int maxPtoMs
         else aFxAdd (AVal.int s) (aFxAdd (AVal.int v1c) (AVal.int 25))) = AVal.int bc := by
      rw [hsub1, hadd1, hsub2, hadd2, hadd3]
      dsimp only [bc]
      simp only [aFxGt, hfixV1, hfix25,
        aIsFix_true (by omega : (-1152921504606846976 : Int) <= maxPtoMs - s) (by omega),
        aIsFix_true (by omega : (-1152921504606846976 : Int) <= maxPtoMs - (s + v1c)) (by omega),
        Bool.and_self, ↓reduceIte]
      by_cases hc1 : v1c > maxPtoMs - s
      · simp [hc1]
      · by_cases hc2 : 25 > maxPtoMs - (s + v1c) <;> simp [hc1, hc2]
    let sh : Nat := if probes < 0 then 0 else if probes > 6 then 6 else probes.toNat
    have hshLe6 : sh <= 6 := by
      dsimp only [sh]
      by_cases h1 : probes < 0
      · simp [h1]
      · by_cases h2 : probes > 6 <;> simp [h1, h2] <;> omega
    have hshE :
        (if aTruth (aFxLt (AVal.int probes) (AVal.int 0)) = true then AVal.int 0
         else if aTruth (aFxGt (AVal.int probes) (AVal.int 6)) = true then AVal.int 6
         else AVal.int probes) = AVal.int (sh : Int) := by
      dsimp only [sh]
      simp only [aFxLt, aFxGt, hfixP, hfix0, hfix6, Bool.and_self, ↓reduceIte, aTruth_aBool]
      by_cases h1 : probes < 0
      · simp [h1]
      · by_cases h2 : probes > 6
        · simp [h1, h2]
        · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact congrArg AVal.int (Int.toNat_of_nonneg (by omega)).symm
    have hfixBc : aIsFix bc = true := aIsFix_true (by omega) (by omega)
    have hshr : aFxShr (AVal.int maxPtoMs) (AVal.int (sh : Int)) = AVal.int (maxPtoMs / ((2 ^ sh : Nat) : Int)) :=
      aFxShr_nonneg_pow maxPtoMs sh (by omega) hmHi hshLe6
    have hpowPos : (0 : Int) < ((2 ^ sh : Nat) : Int) := by
      have h1 : 0 < 2 ^ sh := Nat.pow_pos (by decide : 0 < 2)
      omega
    have hfixDiv : aIsFix (maxPtoMs / ((2 ^ sh : Nat) : Int)) = true := by
      have h0 : 0 <= maxPtoMs / ((2 ^ sh : Nat) : Int) := Int.ediv_nonneg (by omega) (by omega)
      have hle : maxPtoMs / ((2 ^ sh : Nat) : Int) <= maxPtoMs :=
        @Int.ediv_le_self maxPtoMs ((2 ^ sh : Nat) : Int) (by omega)
      exact aIsFix_true (by omega) (by omega)
    rw [hcE srtt hfixS, hcE rvar hfixR, hvar4E, hv1E, hbaseE, hshE, hshr]
    simp only [aFxGt, hfixBc, hfixDiv, Bool.and_self, ↓reduceIte, aTruth_aBool]
    have hbc_model :
        bc = (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
              else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) := by
      dsimp only [bc, v1c, var4c]
      by_cases h1 : rv > maxPtoMs / 4
      · simp [h1]; split <;> split <;> omega
      · simp [h1]; by_cases h2 : 4 * rv > 1 <;> simp [h2] <;> split <;> split <;> omega
    have hgt_iff : bc > maxPtoMs / ((2 ^ sh : Nat) : Int) ↔ bc * ((2 ^ sh : Nat) : Int) > maxPtoMs := by
      have hle_iff : bc <= maxPtoMs / ((2 ^ sh : Nat) : Int) ↔ bc * ((2 ^ sh : Nat) : Int) <= maxPtoMs :=
        Int.le_ediv_iff_mul_le hpowPos
      omega
    have hrawPos : (1 : Int) <= bc * ((2 ^ sh : Nat) : Int) := by
      have h1 : 1 * 1 <= bc * ((2 ^ sh : Nat) : Int) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    have hnotltRaw : ¬ (bc * ((2 ^ sh : Nat) : Int) < 1) := by omega
    by_cases hgt : bc > maxPtoMs / ((2 ^ sh : Nat) : Int)
    · have hgtProd : bc * ((2 ^ sh : Nat) : Int) > maxPtoMs := hgt_iff.mp hgt
      simp only [hgt, decide_true, ↓reduceIte, aRet61_eq hmLo hmHi61]
      change AVal.int maxPtoMs =
        AVal.int (if (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
                      else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) * Int.ofNat (2 ^ sh) < 1 then 1
                  else if (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
                           else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) * Int.ofNat (2 ^ sh) > maxPtoMs
                       then maxPtoMs
                  else (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
                        else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) * Int.ofNat (2 ^ sh))
      rw [← hbc_model, Int.ofNat_eq_natCast]
      have hgtLt : maxPtoMs < bc * ((2 ^ sh : Nat) : Int) := hgtProd
      simp only [gt_iff_lt, hnotltRaw, hgtLt, ↓reduceIte]
    · have hleProd : bc * ((2 ^ sh : Nat) : Int) <= maxPtoMs := by omega
      have hnotgtProd : ¬ (maxPtoMs < bc * ((2 ^ sh : Nat) : Int)) := by omega
      have hshl : aFxShl (AVal.int bc) (AVal.int (sh : Int)) = AVal.int (bc * ((2 ^ sh : Nat) : Int)) :=
        aFxShl_nonneg_pow bc sh (by omega) (by omega) hshLe6
      have hfixRaw : aIsFix (bc * ((2 ^ sh : Nat) : Int)) = true := aIsFix_true (by omega) (by omega)
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, hshl,
        aFxLt, hfixRaw, hfix1, Bool.and_self, aTruth_aBool, hnotltRaw,
        aRet61_eq (by omega : (-1152921504606846976 : Int) <= bc * ((2 ^ sh : Nat) : Int)) (by omega)]
      change AVal.int (bc * ((2 ^ sh : Nat) : Int)) =
        AVal.int (if (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
                      else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) * Int.ofNat (2 ^ sh) < 1 then 1
                  else if (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
                           else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) * Int.ofNat (2 ^ sh) > maxPtoMs
                       then maxPtoMs
                  else (if s + (if 4 * rv > 1 then 4 * rv else 1) + 25 > maxPtoMs then maxPtoMs
                        else s + (if 4 * rv > 1 then 4 * rv else 1) + 25) * Int.ofNat (2 ^ sh))
      rw [← hbc_model, Int.ofNat_eq_natCast]
      simp only [gt_iff_lt, hnotltRaw, hnotgtProd, ↓reduceIte]

end OsNetHardeningExtractionProofs

#print axioms OsNetHardeningExtractionProofs.NHE1_extracted_constants_match_model
#print axioms OsNetHardeningExtractionProofs.NHE2_extracted_hpack_entry_size_refines_model
#print axioms OsNetHardeningExtractionProofs.NHE3_extracted_hpack_dyn_new_well_formed
#print axioms OsNetHardeningExtractionProofs.NHE4_extracted_quic_pto_refines_model
