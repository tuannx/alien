-- @alien-proof: extracted
-- @alien-extraction-check: bench/verify/check-xaoa-extraction.aln
-- bench/verify/xaoa_checked_proof.lean -- Lean 4.36.0 (Init-only, 0 sorry, 0 sorryAx)
-- formal proofs over the mechanically extracted pure Alien checked XAOA wire validator
-- (`tools/xao_linker/xa_xao_checked.aln`).
-- The extracted block between `-- BEGIN EXTRACTED XAOA_CHECKED` and `-- END EXTRACTED XAOA_CHECKED`
-- is generated mechanically by `build/alien-lean` and byte-verified by `make verify-xaoa-checked`.
--
-- Coverage (exactly what is and is not proved):
-- - PROVED: the 30 extracted pure per-record predicates (header bounds/flags/sum, one `fspan`/`dspan`/`xis_use`
--   record, their step partitions, one `xrel2` record, patch-site/kind/exec-target, symbolic target bounds).
-- - NOT PROVED (covered by T3 production witnesses and planted mutants instead): the Alien adapter glue in
--   `xa_xao_checked.aln` section 5 (the `xrel2` record loop, binary-search atom lookup, overlap detection, ADRP/ADD
--   template check, all-records-owned check), Phase-1 symbolic winner selection and Section-27 matching in
--   `xa_xao_shake.aln`, and any encoder/decoder round trip (theorem 23 proves verdict invariance only).

-- BEGIN EXTRACTED XAOA_CHECKED
-- Mechanically extracted from pure Alien by alien-lean (Lean 4 Init only)
import AlienPrelude

namespace XaoaCheckedProof

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open AlienPrelude
variable [AValModel]

/-- Alien type: (n : Int) -> (pos : Int) -> (k : Int) -> Bool -/
def xaoa_chk_span_ok (__xal_var_n : AVal) (__xal_var_pos : AVal) (__xal_var_k : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_k) (if aTruth (aGe __xal_var_n (AVal.int 0)) then (if aTruth (aGe __xal_var_pos (AVal.int 0)) then (if aTruth (aLe __xal_var_pos __xal_var_n) then (if aTruth (aGe __xal_var_k (AVal.int 0)) then (aLe __xal_var_k (aSub __xal_var_n __xal_var_pos)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))

@[simp] def xaoa_chk_span_ok_typed (__xal_var_n : Int) (__xal_var_pos : Int) (__xal_var_k : Int) : Bool :=
  (((((decide (__xal_var_n >= 0)) && (decide (__xal_var_pos >= 0))) && (decide (__xal_var_pos <= __xal_var_n))) && (decide (__xal_var_k >= 0))) && (decide (__xal_var_k <= (__xal_var_n - __xal_var_pos))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> Int -/
def xaoa_chk_u8 (__xal_var_buf : AVal) (__xal_var_pos : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aRet61 (if aTruth (if aTruth (aGe __xal_var_pos (AVal.int 0)) then (aLt __xal_var_pos (aU8VecLen __xal_var_buf)) else AVal.nil) then (aU8VecRef __xal_var_buf __xal_var_pos) else (AVal.int 0)))))

@[simp] def xaoa_chk_u8_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) : Int :=
  (if _h : ((decide (__xal_var_pos >= 0)) && (decide (__xal_var_pos < (aU8VecLenTyped __xal_var_buf)))) then (aU8VecRefTyped __xal_var_buf __xal_var_pos) else 0)

/-- Alien type: (buf : List Int) -> (pos : Int) -> Int -/
def xaoa_chk_u16le (__xal_var_buf : AVal) (__xal_var_pos : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aRet61 (if aTruth (xaoa_chk_span_ok (aU8VecLen __xal_var_buf) __xal_var_pos (AVal.int 2)) then (aAdd (xaoa_chk_u8 __xal_var_buf __xal_var_pos) (aMul (xaoa_chk_u8 __xal_var_buf (aAdd __xal_var_pos (AVal.int 1))) (AVal.int 256))) else (AVal.int 0)))))

@[simp] def xaoa_chk_u16le_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) : Int :=
  (if _h : (xaoa_chk_span_ok_typed (aU8VecLenTyped __xal_var_buf) __xal_var_pos 2) then ((xaoa_chk_u8_typed __xal_var_buf __xal_var_pos) + ((xaoa_chk_u8_typed __xal_var_buf (__xal_var_pos + 1)) * 256)) else 0)

/-- Alien type: (buf : List Int) -> (pos : Int) -> Int -/
def xaoa_chk_u32le (__xal_var_buf : AVal) (__xal_var_pos : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aRet61 (if aTruth (xaoa_chk_span_ok (aU8VecLen __xal_var_buf) __xal_var_pos (AVal.int 4)) then (aAdd (aAdd (aAdd (xaoa_chk_u8 __xal_var_buf __xal_var_pos) (aMul (xaoa_chk_u8 __xal_var_buf (aAdd __xal_var_pos (AVal.int 1))) (AVal.int 256))) (aMul (xaoa_chk_u8 __xal_var_buf (aAdd __xal_var_pos (AVal.int 2))) (AVal.int 65536))) (aMul (xaoa_chk_u8 __xal_var_buf (aAdd __xal_var_pos (AVal.int 3))) (AVal.int 16777216))) else (AVal.int 0)))))

@[simp] def xaoa_chk_u32le_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) : Int :=
  (if _h : (xaoa_chk_span_ok_typed (aU8VecLenTyped __xal_var_buf) __xal_var_pos 4) then ((((xaoa_chk_u8_typed __xal_var_buf __xal_var_pos) + ((xaoa_chk_u8_typed __xal_var_buf (__xal_var_pos + 1)) * 256)) + ((xaoa_chk_u8_typed __xal_var_buf (__xal_var_pos + 2)) * 65536)) + ((xaoa_chk_u8_typed __xal_var_buf (__xal_var_pos + 3)) * 16777216)) else 0)

/-- Alien type: (buf : List Int) -> (pos : Int) -> Int -/
def xaoa_chk_i32le (__xal_var_buf : AVal) (__xal_var_pos : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aRet61 (let __xal_var_u := (xaoa_chk_u32le __xal_var_buf __xal_var_pos); (if aTruth (aGe __xal_var_u (AVal.int 2147483648)) then (aSub __xal_var_u (AVal.int 4294967296)) else __xal_var_u)))))

@[simp] def xaoa_chk_i32le_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) : Int :=
  (let __xal_var_u := (xaoa_chk_u32le_typed __xal_var_buf __xal_var_pos); (if _h : __xal_var_u >= 2147483648 then (__xal_var_u - 4294967296) else __xal_var_u))

/-- Alien type: (a : Int) -> Bool -/
def xaoa_chk_pow2_align_p (__xal_var_a : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_a) (let __xal_or := (aNumEq __xal_var_a (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_a (AVal.int 2)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_a (AVal.int 4)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_a (AVal.int 8)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_a (AVal.int 16)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_a (AVal.int 32)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_a (AVal.int 64)))))))))

@[simp] def xaoa_chk_pow2_align_p_typed (__xal_var_a : Int) : Bool :=
  (((((((decide (__xal_var_a = 1)) || (decide (__xal_var_a = 2))) || (decide (__xal_var_a = 4))) || (decide (__xal_var_a = 8))) || (decide (__xal_var_a = 16))) || (decide (__xal_var_a = 32))) || (decide (__xal_var_a = 64)))

/-- Alien type: (v : Int) -> Bool -/
def xaoa_chk_sec_len_ok_p (__xal_var_v : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_v) (if aTruth (aGe __xal_var_v (AVal.int 0)) then (aLe __xal_var_v (AVal.int 268435456)) else AVal.nil))

@[simp] def xaoa_chk_sec_len_ok_p_typed (__xal_var_v : Int) : Bool :=
  ((decide (__xal_var_v >= 0)) && (decide (__xal_var_v <= 268435456)))

/-- Alien type: (hdr : List Int) -> Bool -/
def xaoa_chk_magic_p (__xal_var_hdr : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_hdr) __xal_var_hdr (if aTruth (aGe (aU8VecLen __xal_var_hdr) (AVal.int 124)) then (if aTruth (aNumEq (xaoa_chk_u8 __xal_var_hdr (AVal.int 0)) (AVal.int 88)) then (if aTruth (aNumEq (xaoa_chk_u8 __xal_var_hdr (AVal.int 1)) (AVal.int 65)) then (if aTruth (aNumEq (xaoa_chk_u8 __xal_var_hdr (AVal.int 2)) (AVal.int 79)) then (aNumEq (xaoa_chk_u8 __xal_var_hdr (AVal.int 3)) (AVal.int 65)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))

@[simp] def xaoa_chk_magic_p_typed (__xal_var_hdr : List Int) : Bool :=
  (if _h : (aU8VecLenTyped __xal_var_hdr) >= 124 then (if _h : (xaoa_chk_u8_typed __xal_var_hdr 0) = 88 then (if _h : (xaoa_chk_u8_typed __xal_var_hdr 1) = 65 then (if _h : (xaoa_chk_u8_typed __xal_var_hdr 2) = 79 then (decide ((xaoa_chk_u8_typed __xal_var_hdr 3) = 65)) else false) else false) else false) else false)

/-- Alien type: (flags : Int) -> Bool -/
def xaoa_chk_flags_ok_p (__xal_var_flags : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_flags) (if aTruth (aGe __xal_var_flags (AVal.int 0)) then (aLe __xal_var_flags (AVal.int 1023)) else AVal.nil))

@[simp] def xaoa_chk_flags_ok_p_typed (__xal_var_flags : Int) : Bool :=
  ((decide (__xal_var_flags >= 0)) && (decide (__xal_var_flags <= 1023)))

/-- Alien type: (off : Int) -> (aln : Int) -> Bool -/
def xaoa_chk_aligned_p (__xal_var_off : AVal) (__xal_var_aln : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_off) (aGuard (aIn61 __xal_var_aln) (if aTruth (aNumEq __xal_var_aln (AVal.int 1)) then aTrue else (if aTruth (aNumEq __xal_var_aln (AVal.int 2)) then (aNumEq (aMod __xal_var_off (AVal.int 2)) (AVal.int 0)) else (if aTruth (aNumEq __xal_var_aln (AVal.int 4)) then (aNumEq (aMod __xal_var_off (AVal.int 4)) (AVal.int 0)) else (if aTruth (aNumEq __xal_var_aln (AVal.int 8)) then (aNumEq (aMod __xal_var_off (AVal.int 8)) (AVal.int 0)) else (if aTruth (aNumEq __xal_var_aln (AVal.int 16)) then (aNumEq (aMod __xal_var_off (AVal.int 16)) (AVal.int 0)) else (if aTruth (aNumEq __xal_var_aln (AVal.int 32)) then (aNumEq (aMod __xal_var_off (AVal.int 32)) (AVal.int 0)) else (if aTruth (aNumEq __xal_var_aln (AVal.int 64)) then (aNumEq (aMod __xal_var_off (AVal.int 64)) (AVal.int 0)) else AVal.nil)))))))))

def xaoa_chk_aligned_p_typed (__xal_var_off : Int) (__xal_var_aln : Int) : Bool :=
  (if _h : __xal_var_aln = 1 then true else (if _h : __xal_var_aln = 2 then (decide ((Int.fmod __xal_var_off 2) = 0)) else (if _h : __xal_var_aln = 4 then (decide ((Int.fmod __xal_var_off 4) = 0)) else (if _h : __xal_var_aln = 8 then (decide ((Int.fmod __xal_var_off 8) = 0)) else (if _h : __xal_var_aln = 16 then (decide ((Int.fmod __xal_var_off 16) = 0)) else (if _h : __xal_var_aln = 32 then (decide ((Int.fmod __xal_var_off 32) = 0)) else (if _h : __xal_var_aln = 64 then (decide ((Int.fmod __xal_var_off 64) = 0)) else false)))))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> (n : Int) -> (cur_off : Int) -> (text_len : Int) -> (n_xrel2 : Int) -> (is_a64 : Bool) -> Int -/
def xaoa_chk_fspan_one (__xal_var_buf : AVal) (__xal_var_pos : AVal) (__xal_var_n : AVal) (__xal_var_cur_45_off : AVal) (__xal_var_text_45_len : AVal) (__xal_var_n_45_xrel2 : AVal) (__xal_var_is_45_a64 : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_cur_45_off) (aGuard (aIn61 __xal_var_text_45_len) (aGuard (aIn61 __xal_var_n_45_xrel2) (aRet61 (if aTruth (aNot (xaoa_chk_span_ok __xal_var_n __xal_var_pos (AVal.int 4))) then (AVal.int (-12)) else (let __xal_var_slen := (xaoa_chk_u32le __xal_var_buf __xal_var_pos); (let __xal_var_hdr_45_pos := (aAdd __xal_var_pos (aAdd (AVal.int 4) __xal_var_slen)); (if aTruth (aLe __xal_var_slen (AVal.int 0)) then (AVal.int (-12)) else (if aTruth (aGt __xal_var_slen (AVal.int 268435456)) then (AVal.int (-12)) else (if aTruth (aNot (xaoa_chk_span_ok __xal_var_n (aAdd __xal_var_pos (AVal.int 4)) (aAdd __xal_var_slen (AVal.int 84)))) then (AVal.int (-12)) else (let __xal_var_off := (xaoa_chk_u32le __xal_var_buf __xal_var_hdr_45_pos); (let __xal_var_tlen := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_hdr_45_pos (AVal.int 4))); (let __xal_var_aln := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_hdr_45_pos (AVal.int 8))); (let __xal_var_xr0 := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_hdr_45_pos (AVal.int 12))); (let __xal_var_xrc := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_hdr_45_pos (AVal.int 16))); (let __xal_var_fl := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_hdr_45_pos (AVal.int 20))); (if aTruth (let __xal_or := (aNot (aNumEq __xal_var_off __xal_var_cur_45_off)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_tlen (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_tlen (aSub __xal_var_text_45_len __xal_var_off)))) then (AVal.int (-13)) else (if aTruth (aNot (xaoa_chk_pow2_align_p __xal_var_aln)) then (AVal.int (-14)) else (if aTruth (aNot (xaoa_chk_aligned_p __xal_var_off __xal_var_aln)) then (AVal.int (-14)) else (if aTruth (if aTruth __xal_var_is_45_a64 then (let __xal_or := (aNot (aNumEq (aMod __xal_var_off (AVal.int 4)) (AVal.int 0))); if aTruth __xal_or then __xal_or else (let __xal_or := (aNot (aNumEq (aMod __xal_var_tlen (AVal.int 4)) (AVal.int 0))); if aTruth __xal_or then __xal_or else (aLt __xal_var_aln (AVal.int 4)))) else AVal.nil) then (AVal.int (-14)) else (if aTruth (aGt __xal_var_fl (AVal.int 63)) then (AVal.int (-15)) else (if aTruth (let __xal_or := (aGt __xal_var_xr0 __xal_var_n_45_xrel2); if aTruth __xal_or then __xal_or else (aGt __xal_var_xrc (aSub __xal_var_n_45_xrel2 __xal_var_xr0))) then (AVal.int (-16)) else (aAdd __xal_var_hdr_45_pos (AVal.int 84)))))))))))))))))))))))))))

def xaoa_chk_fspan_one_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_cur_45_off : Int) (__xal_var_text_45_len : Int) (__xal_var_n_45_xrel2 : Int) (__xal_var_is_45_a64 : Bool) : Int :=
  (if _h : (!(xaoa_chk_span_ok_typed __xal_var_n __xal_var_pos 4)) then (-12) else (let __xal_var_slen := (xaoa_chk_u32le_typed __xal_var_buf __xal_var_pos); (let __xal_var_hdr_45_pos := (__xal_var_pos + (4 + __xal_var_slen)); (if _h : __xal_var_slen <= 0 then (-12) else (if _h : __xal_var_slen > 268435456 then (-12) else (if _h : (!(xaoa_chk_span_ok_typed __xal_var_n (__xal_var_pos + 4) (__xal_var_slen + 84))) then (-12) else (let __xal_var_off := (xaoa_chk_u32le_typed __xal_var_buf __xal_var_hdr_45_pos); (let __xal_var_tlen := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_hdr_45_pos + 4)); (let __xal_var_aln := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_hdr_45_pos + 8)); (let __xal_var_xr0 := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_hdr_45_pos + 12)); (let __xal_var_xrc := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_hdr_45_pos + 16)); (let __xal_var_fl := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_hdr_45_pos + 20)); (if _h : (((!(decide (__xal_var_off = __xal_var_cur_45_off))) || (decide (__xal_var_tlen = 0))) || (decide (__xal_var_tlen > (__xal_var_text_45_len - __xal_var_off)))) then (-13) else (if _h : (!(xaoa_chk_pow2_align_p_typed __xal_var_aln)) then (-14) else (if _h : (!(xaoa_chk_aligned_p_typed __xal_var_off __xal_var_aln)) then (-14) else (if _h : (__xal_var_is_45_a64 && (((!(decide ((Int.fmod __xal_var_off 4) = 0))) || (!(decide ((Int.fmod __xal_var_tlen 4) = 0)))) || (decide (__xal_var_aln < 4)))) then (-14) else (if _h : __xal_var_fl > 63 then (-15) else (if _h : ((decide (__xal_var_xr0 > __xal_var_n_45_xrel2)) || (decide (__xal_var_xrc > (__xal_var_n_45_xrel2 - __xal_var_xr0)))) then (-16) else (__xal_var_hdr_45_pos + 84)))))))))))))))))))

/-- Alien type: (fl : Int) -> Bool -/
def xaoa_chk_dspan_flags_ok_p (__xal_var_fl : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_fl) (let __xal_or := (aNumEq __xal_var_fl (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_fl (AVal.int 16)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_fl (AVal.int 32)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_fl (AVal.int 48)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_fl (AVal.int 64)))))))

@[simp] def xaoa_chk_dspan_flags_ok_p_typed (__xal_var_fl : Int) : Bool :=
  (((((decide (__xal_var_fl = 0)) || (decide (__xal_var_fl = 16))) || (decide (__xal_var_fl = 32))) || (decide (__xal_var_fl = 48))) || (decide (__xal_var_fl = 64)))

/-- Alien type: (sec : Int) -> (clen : Int) -> (glen : Int) -> (mlen : Int) -> Int -/
def xaoa_chk_dsec_len (__xal_var_sec : AVal) (__xal_var_clen : AVal) (__xal_var_glen : AVal) (__xal_var_mlen : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_sec) (aGuard (aIn61 __xal_var_clen) (aGuard (aIn61 __xal_var_glen) (aGuard (aIn61 __xal_var_mlen) (aRet61 (if aTruth (aNumEq __xal_var_sec (AVal.int 1)) then __xal_var_clen else (if aTruth (aNumEq __xal_var_sec (AVal.int 2)) then __xal_var_glen else (if aTruth (aNumEq __xal_var_sec (AVal.int 3)) then __xal_var_mlen else (AVal.int (-1))))))))))

@[simp] def xaoa_chk_dsec_len_typed (__xal_var_sec : Int) (__xal_var_clen : Int) (__xal_var_glen : Int) (__xal_var_mlen : Int) : Int :=
  (if _h : __xal_var_sec = 1 then __xal_var_clen else (if _h : __xal_var_sec = 2 then __xal_var_glen else (if _h : __xal_var_sec = 3 then __xal_var_mlen else (-1))))

/-- Alien type: (prev_sec : Int) -> (next_sec : Int) -> (clen : Int) -> (glen : Int) -> (mlen : Int) -> Bool -/
def xaoa_chk_dsec_gaps_empty_p (__xal_var_prev_45_sec : AVal) (__xal_var_next_45_sec : AVal) (__xal_var_clen : AVal) (__xal_var_glen : AVal) (__xal_var_mlen : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_prev_45_sec) (aGuard (aIn61 __xal_var_next_45_sec) (aGuard (aIn61 __xal_var_clen) (aGuard (aIn61 __xal_var_glen) (aGuard (aIn61 __xal_var_mlen) (if aTruth (let __xal_or := (aNot (if aTruth (aLt __xal_var_prev_45_sec (AVal.int 1)) then (aLt (AVal.int 1) __xal_var_next_45_sec) else AVal.nil)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_clen (AVal.int 0))) then (if aTruth (let __xal_or := (aNot (if aTruth (aLt __xal_var_prev_45_sec (AVal.int 2)) then (aLt (AVal.int 2) __xal_var_next_45_sec) else AVal.nil)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_glen (AVal.int 0))) then (let __xal_or := (aNot (if aTruth (aLt __xal_var_prev_45_sec (AVal.int 3)) then (aLt (AVal.int 3) __xal_var_next_45_sec) else AVal.nil)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_mlen (AVal.int 0))) else AVal.nil) else AVal.nil))))))

@[simp] def xaoa_chk_dsec_gaps_empty_p_typed (__xal_var_prev_45_sec : Int) (__xal_var_next_45_sec : Int) (__xal_var_clen : Int) (__xal_var_glen : Int) (__xal_var_mlen : Int) : Bool :=
  ((((!((decide (__xal_var_prev_45_sec < 1)) && (decide (1 < __xal_var_next_45_sec)))) || (decide (__xal_var_clen = 0))) && ((!((decide (__xal_var_prev_45_sec < 2)) && (decide (2 < __xal_var_next_45_sec)))) || (decide (__xal_var_glen = 0)))) && ((!((decide (__xal_var_prev_45_sec < 3)) && (decide (3 < __xal_var_next_45_sec)))) || (decide (__xal_var_mlen = 0))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> (n : Int) -> (cur_sec : Int) -> (cur_off : Int) -> (clen : Int) -> (glen : Int) -> (mlen : Int) -> (n_xrel2 : Int) -> Int -/
def xaoa_chk_dspan_one (__xal_var_buf : AVal) (__xal_var_pos : AVal) (__xal_var_n : AVal) (__xal_var_cur_45_sec : AVal) (__xal_var_cur_45_off : AVal) (__xal_var_clen : AVal) (__xal_var_glen : AVal) (__xal_var_mlen : AVal) (__xal_var_n_45_xrel2 : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_cur_45_sec) (aGuard (aIn61 __xal_var_cur_45_off) (aGuard (aIn61 __xal_var_clen) (aGuard (aIn61 __xal_var_glen) (aGuard (aIn61 __xal_var_mlen) (aGuard (aIn61 __xal_var_n_45_xrel2) (aRet61 (if aTruth (aNot (xaoa_chk_span_ok __xal_var_n __xal_var_pos (AVal.int 25))) then (AVal.int (-21)) else (let __xal_var_sec := (xaoa_chk_u8 __xal_var_buf __xal_var_pos); (let __xal_var_off := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 1))); (let __xal_var_dlen := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 5))); (let __xal_var_aln := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 9))); (let __xal_var_xr0 := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 13))); (let __xal_var_xrc := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 17))); (let __xal_var_fl := (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 21))); (let __xal_var_slen := (xaoa_chk_dsec_len __xal_var_sec __xal_var_clen __xal_var_glen __xal_var_mlen); (let __xal_var_same_45_sec := (aNumEq __xal_var_sec __xal_var_cur_45_sec); (let __xal_var_cur_45_len := (xaoa_chk_dsec_len __xal_var_cur_45_sec __xal_var_clen __xal_var_glen __xal_var_mlen); (let __xal_var_prev_45_done := (let __xal_or := (aNumEq __xal_var_cur_45_sec (AVal.int 0)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_cur_45_off __xal_var_cur_45_len)); (let __xal_var_gaps_45_ok := (xaoa_chk_dsec_gaps_empty_p __xal_var_cur_45_sec __xal_var_sec __xal_var_clen __xal_var_glen __xal_var_mlen); (if aTruth (let __xal_or := (aLt __xal_var_sec (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aGt __xal_var_sec (AVal.int 3)); if aTruth __xal_or then __xal_or else (aLt __xal_var_sec __xal_var_cur_45_sec))) then (AVal.int (-22)) else (if aTruth (if aTruth (aNot __xal_var_same_45_sec) then (aNot __xal_var_prev_45_done) else AVal.nil) then (AVal.int (-23)) else (if aTruth (if aTruth (aNot __xal_var_same_45_sec) then (aNot __xal_var_gaps_45_ok) else AVal.nil) then (AVal.int (-23)) else (if aTruth (if aTruth __xal_var_same_45_sec then (aNot (aNumEq __xal_var_off __xal_var_cur_45_off)) else AVal.nil) then (AVal.int (-23)) else (if aTruth (if aTruth (aNot __xal_var_same_45_sec) then (aNot (aNumEq __xal_var_off (AVal.int 0))) else AVal.nil) then (AVal.int (-23)) else (if aTruth (let __xal_or := (aNumEq __xal_var_dlen (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_dlen (aSub __xal_var_slen __xal_var_off))) then (AVal.int (-23)) else (if aTruth (aNot (xaoa_chk_pow2_align_p __xal_var_aln)) then (AVal.int (-24)) else (if aTruth (aNot (xaoa_chk_aligned_p __xal_var_off __xal_var_aln)) then (AVal.int (-24)) else (if aTruth (aNot (xaoa_chk_dspan_flags_ok_p __xal_var_fl)) then (AVal.int (-25)) else (if aTruth (let __xal_or := (aGt __xal_var_xr0 __xal_var_n_45_xrel2); if aTruth __xal_or then __xal_or else (aGt __xal_var_xrc (aSub __xal_var_n_45_xrel2 __xal_var_xr0))) then (AVal.int (-26)) else (AVal.int 0))))))))))))))))))))))))))))))))))

def xaoa_chk_dspan_one_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_cur_45_sec : Int) (__xal_var_cur_45_off : Int) (__xal_var_clen : Int) (__xal_var_glen : Int) (__xal_var_mlen : Int) (__xal_var_n_45_xrel2 : Int) : Int :=
  (if _h : (!(xaoa_chk_span_ok_typed __xal_var_n __xal_var_pos 25)) then (-21) else (let __xal_var_sec := (xaoa_chk_u8_typed __xal_var_buf __xal_var_pos); (let __xal_var_off := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 1)); (let __xal_var_dlen := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 5)); (let __xal_var_aln := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 9)); (let __xal_var_xr0 := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 13)); (let __xal_var_xrc := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 17)); (let __xal_var_fl := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 21)); (let __xal_var_slen := (xaoa_chk_dsec_len_typed __xal_var_sec __xal_var_clen __xal_var_glen __xal_var_mlen); (let __xal_var_same_45_sec := (decide (__xal_var_sec = __xal_var_cur_45_sec)); (let __xal_var_cur_45_len := (xaoa_chk_dsec_len_typed __xal_var_cur_45_sec __xal_var_clen __xal_var_glen __xal_var_mlen); (let __xal_var_prev_45_done := ((decide (__xal_var_cur_45_sec = 0)) || (decide (__xal_var_cur_45_off = __xal_var_cur_45_len))); (let __xal_var_gaps_45_ok := (xaoa_chk_dsec_gaps_empty_p_typed __xal_var_cur_45_sec __xal_var_sec __xal_var_clen __xal_var_glen __xal_var_mlen); (if _h : (((decide (__xal_var_sec < 1)) || (decide (__xal_var_sec > 3))) || (decide (__xal_var_sec < __xal_var_cur_45_sec))) then (-22) else (if _h : ((!__xal_var_same_45_sec) && (!__xal_var_prev_45_done)) then (-23) else (if _h : ((!__xal_var_same_45_sec) && (!__xal_var_gaps_45_ok)) then (-23) else (if _h : (__xal_var_same_45_sec && (!(decide (__xal_var_off = __xal_var_cur_45_off)))) then (-23) else (if _h : ((!__xal_var_same_45_sec) && (!(decide (__xal_var_off = 0)))) then (-23) else (if _h : ((decide (__xal_var_dlen = 0)) || (decide (__xal_var_dlen > (__xal_var_slen - __xal_var_off)))) then (-23) else (if _h : (!(xaoa_chk_pow2_align_p_typed __xal_var_aln)) then (-24) else (if _h : (!(xaoa_chk_aligned_p_typed __xal_var_off __xal_var_aln)) then (-24) else (if _h : (!(xaoa_chk_dspan_flags_ok_p_typed __xal_var_fl)) then (-25) else (if _h : ((decide (__xal_var_xr0 > __xal_var_n_45_xrel2)) || (decide (__xal_var_xrc > (__xal_var_n_45_xrel2 - __xal_var_xr0)))) then (-26) else 0)))))))))))))))))))))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> (n : Int) -> Int -/
def xaoa_chk_xis_use_one (__xal_var_buf : AVal) (__xal_var_pos : AVal) (__xal_var_n : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_n) (aRet61 (if aTruth (aNot (xaoa_chk_span_ok __xal_var_n __xal_var_pos (AVal.int 4))) then (AVal.int (-31)) else (let __xal_var_mlen := (xaoa_chk_u32le __xal_var_buf __xal_var_pos); (if aTruth (aLe __xal_var_mlen (AVal.int 0)) then (AVal.int (-32)) else (if aTruth (aGt __xal_var_mlen (AVal.int 268435456)) then (AVal.int (-32)) else (if aTruth (aNot (xaoa_chk_span_ok __xal_var_n (aAdd __xal_var_pos (AVal.int 4)) (aAdd __xal_var_mlen (AVal.int 4)))) then (AVal.int (-32)) else (let __xal_var_spos := (aAdd __xal_var_pos (aAdd (AVal.int 4) __xal_var_mlen)); (let __xal_var_slen := (xaoa_chk_u32le __xal_var_buf __xal_var_spos); (if aTruth (aLe __xal_var_slen (AVal.int 0)) then (AVal.int (-32)) else (if aTruth (aGt __xal_var_slen (AVal.int 268435456)) then (AVal.int (-32)) else (if aTruth (aNot (xaoa_chk_span_ok __xal_var_n (aAdd __xal_var_spos (AVal.int 4)) (aAdd __xal_var_slen (AVal.int 60)))) then (AVal.int (-32)) else (aAdd __xal_var_spos (aAdd (AVal.int 4) (aAdd __xal_var_slen (AVal.int 60))))))))))))))))))

def xaoa_chk_xis_use_one_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) : Int :=
  (if _h : (!(xaoa_chk_span_ok_typed __xal_var_n __xal_var_pos 4)) then (-31) else (let __xal_var_mlen := (xaoa_chk_u32le_typed __xal_var_buf __xal_var_pos); (if _h : __xal_var_mlen <= 0 then (-32) else (if _h : __xal_var_mlen > 268435456 then (-32) else (if _h : (!(xaoa_chk_span_ok_typed __xal_var_n (__xal_var_pos + 4) (__xal_var_mlen + 4))) then (-32) else (let __xal_var_spos := (__xal_var_pos + (4 + __xal_var_mlen)); (let __xal_var_slen := (xaoa_chk_u32le_typed __xal_var_buf __xal_var_spos); (if _h : __xal_var_slen <= 0 then (-32) else (if _h : __xal_var_slen > 268435456 then (-32) else (if _h : (!(xaoa_chk_span_ok_typed __xal_var_n (__xal_var_spos + 4) (__xal_var_slen + 60))) then (-32) else (__xal_var_spos + (4 + (__xal_var_slen + 60)))))))))))))

/-- Alien type: (pkind : Int) -> Int -/
def xaoa_chk_patch_site_size (__xal_var_pkind : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_pkind) (aRet61 (if aTruth (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 3)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 4))))) then (AVal.int 4) else (if aTruth (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 2)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 5))) then (AVal.int 8) else (AVal.int (-1))))))

@[simp] def xaoa_chk_patch_site_size_typed (__xal_var_pkind : Int) : Int :=
  (if _h : ((((decide (__xal_var_pkind = 0)) || (decide (__xal_var_pkind = 1))) || (decide (__xal_var_pkind = 3))) || (decide (__xal_var_pkind = 4))) then 4 else (if _h : ((decide (__xal_var_pkind = 2)) || (decide (__xal_var_pkind = 5))) then 8 else (-1)))

/-- Alien type: (psec : Int) -> (pkind : Int) -> (poff : Int) -> (is_a64 : Bool) -> Bool -/
def xaoa_chk_patch_kind_ok_p (__xal_var_psec : AVal) (__xal_var_pkind : AVal) (__xal_var_poff : AVal) (__xal_var_is_45_a64 : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_psec) (aGuard (aIn61 __xal_var_pkind) (aGuard (aIn61 __xal_var_poff) (if aTruth (let __xal_or := (aLt __xal_var_psec (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aGt __xal_var_psec (AVal.int 3)); if aTruth __xal_or then __xal_or else (aLt __xal_var_poff (AVal.int 0)))) then AVal.nil else (if aTruth (aNumEq __xal_var_pkind (AVal.int 2)) then aTrue else (if aTruth (aNot __xal_var_is_45_a64) then (if aTruth (aNumEq __xal_var_psec (AVal.int 0)) then (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 0)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 1))) else AVal.nil) else (if aTruth (aNumEq __xal_var_psec (AVal.int 0)) then (if aTruth (aNumEq (aMod __xal_var_poff (AVal.int 4)) (AVal.int 0)) then (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 3)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 4)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 5)))) else AVal.nil) else AVal.nil)))))))

@[simp] def xaoa_chk_patch_kind_ok_p_typed (__xal_var_psec : Int) (__xal_var_pkind : Int) (__xal_var_poff : Int) (__xal_var_is_45_a64 : Bool) : Bool :=
  (if _h : (((decide (__xal_var_psec < 0)) || (decide (__xal_var_psec > 3))) || (decide (__xal_var_poff < 0))) then false else (if _h : __xal_var_pkind = 2 then true else (if _h : (!__xal_var_is_45_a64) then ((decide (__xal_var_psec = 0)) && ((decide (__xal_var_pkind = 0)) || (decide (__xal_var_pkind = 1)))) else (((decide (__xal_var_psec = 0)) && (decide ((Int.fmod __xal_var_poff 4) = 0))) && (((decide (__xal_var_pkind = 3)) || (decide (__xal_var_pkind = 4))) || (decide (__xal_var_pkind = 5)))))))

/-- Alien type: (pkind : Int) -> (tsec : Int) -> (eff : Int) -> (is_a64 : Bool) -> Bool -/
def xaoa_chk_exec_target_ok_p (__xal_var_pkind : AVal) (__xal_var_tsec : AVal) (__xal_var_eff : AVal) (__xal_var_is_45_a64 : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_pkind) (aGuard (aIn61 __xal_var_tsec) (aGuard (aIn61 __xal_var_eff) (if aTruth (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 3)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 4)))) then (if aTruth (aNumEq __xal_var_tsec (AVal.int 0)) then (let __xal_or := (aNot __xal_var_is_45_a64); if aTruth __xal_or then __xal_or else (aNumEq (aMod __xal_var_eff (AVal.int 4)) (AVal.int 0))) else AVal.nil) else aTrue))))

@[simp] def xaoa_chk_exec_target_ok_p_typed (__xal_var_pkind : Int) (__xal_var_tsec : Int) (__xal_var_eff : Int) (__xal_var_is_45_a64 : Bool) : Bool :=
  (if _h : (((decide (__xal_var_pkind = 0)) || (decide (__xal_var_pkind = 3))) || (decide (__xal_var_pkind = 4))) then ((decide (__xal_var_tsec = 0)) && ((!__xal_var_is_45_a64) || (decide ((Int.fmod __xal_var_eff 4) = 0)))) else true)

/-- Alien type: (psec : Int) -> (pkind : Int) -> (flags : Int) -> (poff : Int) -> (tid : Int) -> (addend : Int) -> (psec_len : Int) -> (is_a64 : Bool) -> (nsyms : Int) -> (tsec_len : Int) -> (atom_off : Int) -> (atom_len : Int) -> Int -/
def xaoa_chk_xrel2_rec_rc (__xal_var_psec : AVal) (__xal_var_pkind : AVal) (__xal_var_flags : AVal) (__xal_var_poff : AVal) (__xal_var_tid : AVal) (__xal_var_addend : AVal) (__xal_var_psec_45_len : AVal) (__xal_var_is_45_a64 : AVal) (__xal_var_nsyms : AVal) (__xal_var_tsec_45_len : AVal) (__xal_var_atom_45_off : AVal) (__xal_var_atom_45_len : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_psec) (aGuard (aIn61 __xal_var_pkind) (aGuard (aIn61 __xal_var_flags) (aGuard (aIn61 __xal_var_poff) (aGuard (aIn61 __xal_var_tid) (aGuard (aIn61 __xal_var_addend) (aGuard (aIn61 __xal_var_psec_45_len) (aGuard (aIn61 __xal_var_nsyms) (aGuard (aIn61 __xal_var_tsec_45_len) (aGuard (aIn61 __xal_var_atom_45_off) (aGuard (aIn61 __xal_var_atom_45_len) (aRet61 (let __xal_var_sz := (xaoa_chk_patch_site_size __xal_var_pkind); (if aTruth (aNot (aNumEq __xal_var_flags (AVal.int 0))) then (AVal.int (-41)) else (if aTruth (let __xal_or := (aLt __xal_var_psec (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_psec (AVal.int 3))) then (AVal.int (-42)) else (if aTruth (aLt __xal_var_sz (AVal.int 0)) then (AVal.int (-43)) else (if aTruth (aNot (xaoa_chk_patch_kind_ok_p __xal_var_psec __xal_var_pkind __xal_var_poff __xal_var_is_45_a64)) then (AVal.int (-43)) else (if aTruth (aNot (xaoa_chk_span_ok __xal_var_psec_45_len __xal_var_poff __xal_var_sz)) then (AVal.int (-44)) else (if aTruth (aLt __xal_var_tid (AVal.int 2147483648)) then (if aTruth (if aTruth (aGe __xal_var_tid (AVal.int 0)) then (aLt __xal_var_tid __xal_var_nsyms) else AVal.nil) then (AVal.int 0) else (AVal.int (-45))) else (let __xal_var_tsec := (aMod (aDiv __xal_var_tid (AVal.int 536870912)) (AVal.int 4)); (let __xal_var_raw_45_off := (aMod __xal_var_tid (AVal.int 536870912)); (let __xal_var_eff := (aAdd __xal_var_raw_45_off __xal_var_addend); (let __xal_var_exec_45_p := (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 3)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 4)))); (if aTruth (if aTruth __xal_var_exec_45_p then (aNot (aNumEq __xal_var_tsec (AVal.int 0))) else AVal.nil) then (AVal.int (-50)) else (if aTruth (let __xal_or := (aLt __xal_var_raw_45_off (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aGe __xal_var_raw_45_off __xal_var_tsec_45_len); if aTruth __xal_or then __xal_or else (let __xal_or := (aLe __xal_var_atom_45_len (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aLt __xal_var_atom_45_off (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aLt __xal_var_raw_45_off __xal_var_atom_45_off); if aTruth __xal_or then __xal_or else (aGe __xal_var_raw_45_off (aAdd __xal_var_atom_45_off __xal_var_atom_45_len))))))) then (AVal.int (-46)) else (if aTruth (aLt __xal_var_eff __xal_var_atom_45_off) then (AVal.int (-47)) else (if aTruth (aGe __xal_var_eff (aAdd __xal_var_atom_45_off __xal_var_atom_45_len)) then (AVal.int (-47)) else (if aTruth (aNot (xaoa_chk_exec_target_ok_p __xal_var_pkind __xal_var_tsec __xal_var_eff __xal_var_is_45_a64)) then (AVal.int (-47)) else (AVal.int 0)))))))))))))))))))))))))))))

def xaoa_chk_xrel2_rec_rc_typed (__xal_var_psec : Int) (__xal_var_pkind : Int) (__xal_var_flags : Int) (__xal_var_poff : Int) (__xal_var_tid : Int) (__xal_var_addend : Int) (__xal_var_psec_45_len : Int) (__xal_var_is_45_a64 : Bool) (__xal_var_nsyms : Int) (__xal_var_tsec_45_len : Int) (__xal_var_atom_45_off : Int) (__xal_var_atom_45_len : Int) : Int :=
  (let __xal_var_sz := (xaoa_chk_patch_site_size_typed __xal_var_pkind); (if _h : (!(decide (__xal_var_flags = 0))) then (-41) else (if _h : ((decide (__xal_var_psec < 0)) || (decide (__xal_var_psec > 3))) then (-42) else (if _h : __xal_var_sz < 0 then (-43) else (if _h : (!(xaoa_chk_patch_kind_ok_p_typed __xal_var_psec __xal_var_pkind __xal_var_poff __xal_var_is_45_a64)) then (-43) else (if _h : (!(xaoa_chk_span_ok_typed __xal_var_psec_45_len __xal_var_poff __xal_var_sz)) then (-44) else (if _h : __xal_var_tid < 2147483648 then (if _h : ((decide (__xal_var_tid >= 0)) && (decide (__xal_var_tid < __xal_var_nsyms))) then 0 else (-45)) else (let __xal_var_tsec := (Int.fmod (Int.fdiv __xal_var_tid 536870912) 4); (let __xal_var_raw_45_off := (Int.fmod __xal_var_tid 536870912); (let __xal_var_eff := (__xal_var_raw_45_off + __xal_var_addend); (let __xal_var_exec_45_p := (((decide (__xal_var_pkind = 0)) || (decide (__xal_var_pkind = 3))) || (decide (__xal_var_pkind = 4))); (if _h : (__xal_var_exec_45_p && (!(decide (__xal_var_tsec = 0)))) then (-50) else (if _h : ((((((decide (__xal_var_raw_45_off < 0)) || (decide (__xal_var_raw_45_off >= __xal_var_tsec_45_len))) || (decide (__xal_var_atom_45_len <= 0))) || (decide (__xal_var_atom_45_off < 0))) || (decide (__xal_var_raw_45_off < __xal_var_atom_45_off))) || (decide (__xal_var_raw_45_off >= (__xal_var_atom_45_off + __xal_var_atom_45_len)))) then (-46) else (if _h : __xal_var_eff < __xal_var_atom_45_off then (-47) else (if _h : __xal_var_eff >= (__xal_var_atom_45_off + __xal_var_atom_45_len) then (-47) else (if _h : (!(xaoa_chk_exec_target_ok_p_typed __xal_var_pkind __xal_var_tsec __xal_var_eff __xal_var_is_45_a64)) then (-47) else 0))))))))))))))))

/-- Alien type: (psec : Int) -> (pkind : Int) -> (poff : Int) -> (span_sec : Int) -> (span_off : Int) -> (span_len : Int) -> Bool -/
def xaoa_chk_span_xrel2_site_ok (__xal_var_psec : AVal) (__xal_var_pkind : AVal) (__xal_var_poff : AVal) (__xal_var_span_45_sec : AVal) (__xal_var_span_45_off : AVal) (__xal_var_span_45_len : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_psec) (aGuard (aIn61 __xal_var_pkind) (aGuard (aIn61 __xal_var_poff) (aGuard (aIn61 __xal_var_span_45_sec) (aGuard (aIn61 __xal_var_span_45_off) (aGuard (aIn61 __xal_var_span_45_len) (let __xal_var_sz := (xaoa_chk_patch_site_size __xal_var_pkind); (if aTruth (aNumEq __xal_var_psec __xal_var_span_45_sec) then (if aTruth (aGt __xal_var_sz (AVal.int 0)) then (if aTruth (aGe __xal_var_span_45_off (AVal.int 0)) then (if aTruth (aGt __xal_var_span_45_len (AVal.int 0)) then (if aTruth (aGe __xal_var_poff __xal_var_span_45_off) then (aLe __xal_var_sz (aSub (aAdd __xal_var_span_45_off __xal_var_span_45_len) __xal_var_poff)) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil) else AVal.nil))))))))

@[simp] def xaoa_chk_span_xrel2_site_ok_typed (__xal_var_psec : Int) (__xal_var_pkind : Int) (__xal_var_poff : Int) (__xal_var_span_45_sec : Int) (__xal_var_span_45_off : Int) (__xal_var_span_45_len : Int) : Bool :=
  (let __xal_var_sz := (xaoa_chk_patch_site_size_typed __xal_var_pkind); ((((((decide (__xal_var_psec = __xal_var_span_45_sec)) && (decide (__xal_var_sz > 0))) && (decide (__xal_var_span_45_off >= 0))) && (decide (__xal_var_span_45_len > 0))) && (decide (__xal_var_poff >= __xal_var_span_45_off))) && (decide (__xal_var_sz <= ((__xal_var_span_45_off + __xal_var_span_45_len) - __xal_var_poff)))))

/-- Alien type: (pkind : Int) -> (addend : Int) -> (atom_len : Int) -> (is_end_sentinel : Bool) -> Int -/
def xaoa_chk_sym_target_rc (__xal_var_pkind : AVal) (__xal_var_addend : AVal) (__xal_var_atom_45_len : AVal) (__xal_var_is_45_end_45_sentinel : AVal) : AVal :=
  (aGuard (aIn61 __xal_var_pkind) (aGuard (aIn61 __xal_var_addend) (aGuard (aIn61 __xal_var_atom_45_len) (aRet61 (if aTruth __xal_var_is_45_end_45_sentinel then (if aTruth (if aTruth (aNumEq __xal_var_addend (AVal.int 0)) then (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 1)); if aTruth __xal_or then __xal_or else (let __xal_or := (aNumEq __xal_var_pkind (AVal.int 2)); if aTruth __xal_or then __xal_or else (aNumEq __xal_var_pkind (AVal.int 5)))) else AVal.nil) then (AVal.int 0) else (AVal.int (-48))) else (if aTruth (if aTruth (aGt __xal_var_atom_45_len (AVal.int 0)) then (if aTruth (aGe __xal_var_addend (AVal.int 0)) then (aLt __xal_var_addend __xal_var_atom_45_len) else AVal.nil) else AVal.nil) then (AVal.int 0) else (AVal.int (-49))))))))

@[simp] def xaoa_chk_sym_target_rc_typed (__xal_var_pkind : Int) (__xal_var_addend : Int) (__xal_var_atom_45_len : Int) (__xal_var_is_45_end_45_sentinel : Bool) : Int :=
  (if _h : __xal_var_is_45_end_45_sentinel then (if _h : ((decide (__xal_var_addend = 0)) && (((decide (__xal_var_pkind = 1)) || (decide (__xal_var_pkind = 2))) || (decide (__xal_var_pkind = 5)))) then 0 else (-48)) else (if _h : (((decide (__xal_var_atom_45_len > 0)) && (decide (__xal_var_addend >= 0))) && (decide (__xal_var_addend < __xal_var_atom_45_len))) then 0 else (-49)))

mutual
/-- Alien type: (hdr : List Int) -> (idx : Int) -> (acc : Int) -> (rem : Int) -> Int -/
def xaoa_chk_header_sum (fuel : Nat) (__xal_var_hdr : AVal) (__xal_var_idx : AVal) (__xal_var_acc : AVal) (__xal_var_rem : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsU8Vec __xal_var_hdr) __xal_var_hdr (aGuard (aIn61 __xal_var_idx) (aGuard (aIn61 __xal_var_acc) (aGuard (aIn61 __xal_var_rem) (aRet61 (if aTruth (aNumEq __xal_var_idx (AVal.int 28)) then __xal_var_acc else (if aTruth (aLe __xal_var_rem (AVal.int 0)) then (AVal.int (-1)) else (if aTruth (let __xal_or := (aLt __xal_var_idx (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_idx (AVal.int 28))) then (AVal.int (-1)) else (let __xal_var_sl := (xaoa_chk_u32le __xal_var_hdr (aAdd (AVal.int 8) (aMul __xal_var_idx (AVal.int 4)))); (if aTruth (if aTruth (xaoa_chk_sec_len_ok_p __xal_var_sl) then (aLe __xal_var_sl (aSub (AVal.int 536870912) __xal_var_acc)) else AVal.nil) then (xaoa_chk_header_sum fuel __xal_var_hdr (aAdd __xal_var_idx (AVal.int 1)) (aAdd __xal_var_acc __xal_var_sl) (aSub __xal_var_rem (AVal.int 1))) else (AVal.int (-1))))))))))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> (n : Int) -> (cur_off : Int) -> (text_len : Int) -> (n_xrel2 : Int) -> (is_a64 : Bool) -> (rem : Int) -> Int -/
def xaoa_chk_fspan_step (fuel : Nat) (__xal_var_buf : AVal) (__xal_var_pos : AVal) (__xal_var_n : AVal) (__xal_var_cur_45_off : AVal) (__xal_var_text_45_len : AVal) (__xal_var_n_45_xrel2 : AVal) (__xal_var_is_45_a64 : AVal) (__xal_var_rem : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_cur_45_off) (aGuard (aIn61 __xal_var_text_45_len) (aGuard (aIn61 __xal_var_n_45_xrel2) (aGuard (aIn61 __xal_var_rem) (aRet61 (if aTruth (aNumEq __xal_var_pos __xal_var_n) then (if aTruth (aNumEq __xal_var_cur_45_off __xal_var_text_45_len) then (AVal.int 0) else (AVal.int (-11))) else (if aTruth (aLe __xal_var_rem (AVal.int 0)) then (AVal.int (-11)) else (if aTruth (let __xal_or := (aLt __xal_var_pos (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_pos __xal_var_n)) then (AVal.int (-11)) else (let __xal_var_nxt := (xaoa_chk_fspan_one __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_off __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64); (if aTruth (aLt __xal_var_nxt (AVal.int 0)) then __xal_var_nxt else (let __xal_var_tlen := (xaoa_chk_u32le __xal_var_buf (aSub __xal_var_nxt (AVal.int 80))); (xaoa_chk_fspan_step fuel __xal_var_buf __xal_var_nxt __xal_var_n (aAdd __xal_var_cur_45_off __xal_var_tlen) __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64 (aSub __xal_var_rem (AVal.int 1)))))))))))))))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> (n : Int) -> (cur_sec : Int) -> (cur_off : Int) -> (clen : Int) -> (glen : Int) -> (mlen : Int) -> (n_xrel2 : Int) -> (rem : Int) -> Int -/
def xaoa_chk_dspan_step (fuel : Nat) (__xal_var_buf : AVal) (__xal_var_pos : AVal) (__xal_var_n : AVal) (__xal_var_cur_45_sec : AVal) (__xal_var_cur_45_off : AVal) (__xal_var_clen : AVal) (__xal_var_glen : AVal) (__xal_var_mlen : AVal) (__xal_var_n_45_xrel2 : AVal) (__xal_var_rem : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_cur_45_sec) (aGuard (aIn61 __xal_var_cur_45_off) (aGuard (aIn61 __xal_var_clen) (aGuard (aIn61 __xal_var_glen) (aGuard (aIn61 __xal_var_mlen) (aGuard (aIn61 __xal_var_n_45_xrel2) (aGuard (aIn61 __xal_var_rem) (aRet61 (if aTruth (aNumEq __xal_var_pos __xal_var_n) then (let __xal_var_need := (if aTruth (aNumEq __xal_var_cur_45_sec (AVal.int 0)) then (AVal.int 0) else (xaoa_chk_dsec_len __xal_var_cur_45_sec __xal_var_clen __xal_var_glen __xal_var_mlen)); (if aTruth (if aTruth (aNumEq __xal_var_cur_45_off __xal_var_need) then (xaoa_chk_dsec_gaps_empty_p __xal_var_cur_45_sec (AVal.int 4) __xal_var_clen __xal_var_glen __xal_var_mlen) else AVal.nil) then (AVal.int 0) else (AVal.int (-21)))) else (if aTruth (aLe __xal_var_rem (AVal.int 0)) then (AVal.int (-21)) else (if aTruth (let __xal_or := (aLt __xal_var_pos (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_pos __xal_var_n)) then (AVal.int (-21)) else (let __xal_var_rc := (xaoa_chk_dspan_one __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_sec __xal_var_cur_45_off __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2); (if aTruth (aNot (aNumEq __xal_var_rc (AVal.int 0))) then __xal_var_rc else ((fun __xal_var_sec __xal_var_off __xal_var_dlen => (xaoa_chk_dspan_step fuel __xal_var_buf (aAdd __xal_var_pos (AVal.int 25)) __xal_var_n __xal_var_sec (aAdd __xal_var_off __xal_var_dlen) __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2 (aSub __xal_var_rem (AVal.int 1)))) (xaoa_chk_u8 __xal_var_buf __xal_var_pos) (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 1))) (xaoa_chk_u32le __xal_var_buf (aAdd __xal_var_pos (AVal.int 5))))))))))))))))))))

/-- Alien type: (buf : List Int) -> (pos : Int) -> (n : Int) -> (rem : Int) -> Int -/
def xaoa_chk_xis_use_step (fuel : Nat) (__xal_var_buf : AVal) (__xal_var_pos : AVal) (__xal_var_n : AVal) (__xal_var_rem : AVal) : AVal :=
  match fuel with
  | 0 => AVal.nil
  | fuel + 1 =>
    (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_pos) (aGuard (aIn61 __xal_var_n) (aGuard (aIn61 __xal_var_rem) (aRet61 (if aTruth (aNumEq __xal_var_pos __xal_var_n) then (AVal.int 0) else (if aTruth (aLe __xal_var_rem (AVal.int 0)) then (AVal.int (-31)) else (if aTruth (let __xal_or := (aLt __xal_var_pos (AVal.int 0)); if aTruth __xal_or then __xal_or else (aGt __xal_var_pos __xal_var_n)) then (AVal.int (-31)) else (let __xal_var_nxt := (xaoa_chk_xis_use_one __xal_var_buf __xal_var_pos __xal_var_n); (if aTruth (aLt __xal_var_nxt (AVal.int 0)) then __xal_var_nxt else (xaoa_chk_xis_use_step fuel __xal_var_buf __xal_var_nxt __xal_var_n (aSub __xal_var_rem (AVal.int 1)))))))))))))

end

/-- Alien type: (hdr : List Int) -> (total_len : Int) -> Int -/
def xaoa_chk_header_rc (fuel : Nat) (__xal_var_hdr : AVal) (__xal_var_total_45_len : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_hdr) __xal_var_hdr (aGuard (aIn61 __xal_var_total_45_len) (aRet61 (if aTruth (let __xal_or := (aLt __xal_var_total_45_len (AVal.int 124)); if aTruth __xal_or then __xal_or else (aNot (xaoa_chk_magic_p __xal_var_hdr))) then (AVal.int (-1)) else (let __xal_var_flags := (xaoa_chk_u32le __xal_var_hdr (AVal.int 4)); (let __xal_var_l_45_obj := (xaoa_chk_u32le __xal_var_hdr (AVal.int 8)); (let __xal_var_l_45_text := (xaoa_chk_u32le __xal_var_hdr (AVal.int 16)); (let __xal_var_l_45_tr32 := (xaoa_chk_u32le __xal_var_hdr (AVal.int 48)); (let __xal_var_l_45_cr64 := (xaoa_chk_u32le __xal_var_hdr (AVal.int 52)); (let __xal_var_l_45_dspan := (xaoa_chk_u32le __xal_var_hdr (AVal.int 108)); (let __xal_var_l_45_xrel2 := (xaoa_chk_u32le __xal_var_hdr (AVal.int 116)); (let __xal_var_ute := (xaoa_chk_u32le __xal_var_hdr (AVal.int 120)); (let __xal_var_is_45_a64 := (aNumEq (aMod (aDiv __xal_var_flags (AVal.int 16)) (AVal.int 2)) (AVal.int 1)); (let __xal_var_sum := (xaoa_chk_header_sum fuel __xal_var_hdr (AVal.int 0) (AVal.int 0) (AVal.int 28)); (if aTruth (aNot (xaoa_chk_flags_ok_p __xal_var_flags)) then (AVal.int (-2)) else (if aTruth (let __xal_or := (aNot (aNumEq __xal_var_l_45_tr32 (AVal.int 0))); if aTruth __xal_or then __xal_or else (aNot (aNumEq __xal_var_l_45_cr64 (AVal.int 0)))) then (AVal.int (-3)) else (if aTruth (let __xal_or := (aNumEq __xal_var_l_45_obj (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (if aTruth __xal_var_is_45_a64 then (aNot (aNumEq (aMod __xal_var_l_45_text (AVal.int 4)) (AVal.int 0))) else AVal.nil); if aTruth __xal_or then __xal_or else (let __xal_or := (aNot (aNumEq (aMod __xal_var_l_45_dspan (AVal.int 25)) (AVal.int 0))); if aTruth __xal_or then __xal_or else (aNot (aNumEq (aMod __xal_var_l_45_xrel2 (AVal.int 16)) (AVal.int 0)))))) then (AVal.int (-4)) else (if aTruth (let __xal_or := (aLt __xal_var_sum (AVal.int 0)); if aTruth __xal_or then __xal_or else (aNot (aNumEq (aAdd (AVal.int 124) __xal_var_sum) __xal_var_total_45_len))) then (AVal.int (-5)) else (if aTruth (if aTruth (aNot (aNumEq __xal_var_ute (AVal.int 4294967295))) then (let __xal_or := (aGt __xal_var_ute __xal_var_l_45_text); if aTruth __xal_or then __xal_or else (if aTruth __xal_var_is_45_a64 then (aNot (aNumEq (aMod __xal_var_ute (AVal.int 4)) (AVal.int 0))) else AVal.nil)) else AVal.nil) then (AVal.int (-6)) else (AVal.int 0))))))))))))))))))))

/-- Alien type: (buf : List Int) -> (text_len : Int) -> (n_xrel2 : Int) -> (is_a64 : Bool) -> Int -/
def xaoa_chk_fspan_rc (fuel : Nat) (__xal_var_buf : AVal) (__xal_var_text_45_len : AVal) (__xal_var_n_45_xrel2 : AVal) (__xal_var_is_45_a64 : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_text_45_len) (aGuard (aIn61 __xal_var_n_45_xrel2) (aRet61 (if aTruth (let __xal_or := (aLt __xal_var_text_45_len (AVal.int 0)); if aTruth __xal_or then __xal_or else (aLt __xal_var_n_45_xrel2 (AVal.int 0))) then (AVal.int (-11)) else (let __xal_var_n := (aU8VecLen __xal_var_buf); (xaoa_chk_fspan_step fuel __xal_var_buf (AVal.int 0) __xal_var_n (AVal.int 0) __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64 __xal_var_n)))))))

/-- Alien type: (buf : List Int) -> (clen : Int) -> (glen : Int) -> (mlen : Int) -> (n_xrel2 : Int) -> Int -/
def xaoa_chk_dspan_rc (fuel : Nat) (__xal_var_buf : AVal) (__xal_var_clen : AVal) (__xal_var_glen : AVal) (__xal_var_mlen : AVal) (__xal_var_n_45_xrel2 : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aGuard (aIn61 __xal_var_clen) (aGuard (aIn61 __xal_var_glen) (aGuard (aIn61 __xal_var_mlen) (aGuard (aIn61 __xal_var_n_45_xrel2) (aRet61 (let __xal_var_n := (aU8VecLen __xal_var_buf); (if aTruth (let __xal_or := (aLt __xal_var_clen (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aLt __xal_var_glen (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aLt __xal_var_mlen (AVal.int 0)); if aTruth __xal_or then __xal_or else (let __xal_or := (aLt __xal_var_n_45_xrel2 (AVal.int 0)); if aTruth __xal_or then __xal_or else (aNot (aNumEq (aMod __xal_var_n (AVal.int 25)) (AVal.int 0))))))) then (AVal.int (-21)) else (xaoa_chk_dspan_step fuel __xal_var_buf (AVal.int 0) __xal_var_n (AVal.int 0) (AVal.int 0) __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2 (aDiv __xal_var_n (AVal.int 25)))))))))))

/-- Alien type: (buf : List Int) -> Int -/
def xaoa_chk_xis_use_rc (fuel : Nat) (__xal_var_buf : AVal) : AVal :=
  (aGuardTy (aIsU8Vec __xal_var_buf) __xal_var_buf (aRet61 (let __xal_var_n := (aU8VecLen __xal_var_buf); (xaoa_chk_xis_use_step fuel __xal_var_buf (AVal.int 0) __xal_var_n __xal_var_n))))

def xaoa_chk_header_sum_typed (__xal_var_hdr : List Int) (__xal_var_idx : Int) (__xal_var_acc : Int) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_idx = 28 then __xal_var_acc else (if _h : __xal_var_rem <= 0 then (-1) else (if _h : ((decide (__xal_var_idx < 0)) || (decide (__xal_var_idx > 28))) then (-1) else (let __xal_var_sl := (xaoa_chk_u32le_typed __xal_var_hdr (8 + (__xal_var_idx * 4))); (if _h : ((xaoa_chk_sec_len_ok_p_typed __xal_var_sl) && (decide (__xal_var_sl <= (536870912 - __xal_var_acc)))) then (xaoa_chk_header_sum_typed __xal_var_hdr (__xal_var_idx + 1) (__xal_var_acc + __xal_var_sl) (__xal_var_rem - 1)) else (-1))))))
termination_by __xal_var_rem.toNat
decreasing_by all_goals (try simp_wf); first | omega | simp_all | (simp_all; omega)

set_option linter.unusedSimpArgs false in
theorem xaoa_chk_header_sum_spec (__xal_var_hdr : List Int) (__xal_var_idx : Int) (__xal_var_acc : Int) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0) :
    let _ := xaoa_chk_header_sum_typed __xal_var_hdr __xal_var_idx __xal_var_acc __xal_var_rem _h_req0
    __xal_var_rem ≥ 0 := by
  fun_induction xaoa_chk_header_sum_typed __xal_var_hdr __xal_var_idx __xal_var_acc __xal_var_rem _h_req0 <;> (try simp_all +zetaDelta) <;>
    (repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all +zetaDelta | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
    all_goals (try omega); all_goals (try (simp_all +zetaDelta; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc])
#print axioms xaoa_chk_header_sum_spec

def xaoa_chk_fspan_step_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_cur_45_off : Int) (__xal_var_text_45_len : Int) (__xal_var_n_45_xrel2 : Int) (__xal_var_is_45_a64 : Bool) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_pos = __xal_var_n then (if _h : __xal_var_cur_45_off = __xal_var_text_45_len then 0 else (-11)) else (if _h : __xal_var_rem <= 0 then (-11) else (if _h : ((decide (__xal_var_pos < 0)) || (decide (__xal_var_pos > __xal_var_n))) then (-11) else (let __xal_var_nxt := (xaoa_chk_fspan_one_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_off __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64); (if _h : __xal_var_nxt < 0 then __xal_var_nxt else (let __xal_var_tlen := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_nxt - 80)); (xaoa_chk_fspan_step_typed __xal_var_buf __xal_var_nxt __xal_var_n (__xal_var_cur_45_off + __xal_var_tlen) __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64 (__xal_var_rem - 1))))))))
termination_by __xal_var_rem.toNat
decreasing_by all_goals (try simp_wf); first | omega | simp_all | (simp_all; omega)

set_option linter.unusedSimpArgs false in
theorem xaoa_chk_fspan_step_spec (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_cur_45_off : Int) (__xal_var_text_45_len : Int) (__xal_var_n_45_xrel2 : Int) (__xal_var_is_45_a64 : Bool) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0) :
    let _ := xaoa_chk_fspan_step_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_off __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64 __xal_var_rem _h_req0
    __xal_var_rem ≥ 0 := by
  fun_induction xaoa_chk_fspan_step_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_off __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64 __xal_var_rem _h_req0 <;> (try simp_all +zetaDelta) <;>
    (repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all +zetaDelta | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
    all_goals (try omega); all_goals (try (simp_all +zetaDelta; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc])
#print axioms xaoa_chk_fspan_step_spec

def xaoa_chk_dspan_step_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_cur_45_sec : Int) (__xal_var_cur_45_off : Int) (__xal_var_clen : Int) (__xal_var_glen : Int) (__xal_var_mlen : Int) (__xal_var_n_45_xrel2 : Int) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_pos = __xal_var_n then (let __xal_var_need := (if _h : __xal_var_cur_45_sec = 0 then 0 else (xaoa_chk_dsec_len_typed __xal_var_cur_45_sec __xal_var_clen __xal_var_glen __xal_var_mlen)); (if _h : (if _h : __xal_var_cur_45_off = __xal_var_need then (xaoa_chk_dsec_gaps_empty_p_typed __xal_var_cur_45_sec 4 __xal_var_clen __xal_var_glen __xal_var_mlen) else false) then 0 else (-21))) else (if _h : __xal_var_rem <= 0 then (-21) else (if _h : ((decide (__xal_var_pos < 0)) || (decide (__xal_var_pos > __xal_var_n))) then (-21) else (let __xal_var_rc := (xaoa_chk_dspan_one_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_sec __xal_var_cur_45_off __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2); (if _h : (!(decide (__xal_var_rc = 0))) then __xal_var_rc else (let __xal_pb_0 := (xaoa_chk_u8_typed __xal_var_buf __xal_var_pos); (let __xal_pb_1 := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 1)); (let __xal_pb_2 := (xaoa_chk_u32le_typed __xal_var_buf (__xal_var_pos + 5)); (let __xal_var_sec := __xal_pb_0; (let __xal_var_off := __xal_pb_1; (let __xal_var_dlen := __xal_pb_2; (xaoa_chk_dspan_step_typed __xal_var_buf (__xal_var_pos + 25) __xal_var_n __xal_var_sec (__xal_var_off + __xal_var_dlen) __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2 (__xal_var_rem - 1)))))))))))))
termination_by __xal_var_rem.toNat
decreasing_by all_goals (try simp_wf); first | omega | simp_all | (simp_all; omega)

set_option linter.unusedSimpArgs false in
theorem xaoa_chk_dspan_step_spec (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_cur_45_sec : Int) (__xal_var_cur_45_off : Int) (__xal_var_clen : Int) (__xal_var_glen : Int) (__xal_var_mlen : Int) (__xal_var_n_45_xrel2 : Int) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0) :
    let _ := xaoa_chk_dspan_step_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_sec __xal_var_cur_45_off __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2 __xal_var_rem _h_req0
    __xal_var_rem ≥ 0 := by
  fun_induction xaoa_chk_dspan_step_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_cur_45_sec __xal_var_cur_45_off __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2 __xal_var_rem _h_req0 <;> (try simp_all +zetaDelta) <;>
    (repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all +zetaDelta | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
    all_goals (try omega); all_goals (try (simp_all +zetaDelta; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc])
#print axioms xaoa_chk_dspan_step_spec

def xaoa_chk_xis_use_step_typed (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0 := by first | rfl | decide | omega | (simp_all; done) | (simp_all; omega) | (grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]) | (simp_all [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega)) : Int :=
  (if _h : __xal_var_pos = __xal_var_n then 0 else (if _h : __xal_var_rem <= 0 then (-31) else (if _h : ((decide (__xal_var_pos < 0)) || (decide (__xal_var_pos > __xal_var_n))) then (-31) else (let __xal_var_nxt := (xaoa_chk_xis_use_one_typed __xal_var_buf __xal_var_pos __xal_var_n); (if _h : __xal_var_nxt < 0 then __xal_var_nxt else (xaoa_chk_xis_use_step_typed __xal_var_buf __xal_var_nxt __xal_var_n (__xal_var_rem - 1)))))))
termination_by __xal_var_rem.toNat
decreasing_by all_goals (try simp_wf); first | omega | simp_all | (simp_all; omega)

set_option linter.unusedSimpArgs false in
theorem xaoa_chk_xis_use_step_spec (__xal_var_buf : List Int) (__xal_var_pos : Int) (__xal_var_n : Int) (__xal_var_rem : Int) (_h_req0 : __xal_var_rem ≥ 0) :
    let _ := xaoa_chk_xis_use_step_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_rem _h_req0
    __xal_var_rem ≥ 0 := by
  fun_induction xaoa_chk_xis_use_step_typed __xal_var_buf __xal_var_pos __xal_var_n __xal_var_rem _h_req0 <;> (try simp_all +zetaDelta) <;>
    (repeat (first | rfl | omega | apply And.intro | (split <;> try dsimp only) | simp_all +zetaDelta | (simp only [Int.fdiv_eq_ediv, Int.fmod_eq_emod]; omega) | (apply Int.mul_pos <;> omega) | (apply Int.mul_nonneg <;> omega) | decide | grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc]));
    all_goals (try omega); all_goals (try (simp_all +zetaDelta; omega)); all_goals (try decide); all_goals (try grind [aAllList_car, aAllList_cdr, aAllList_cons, aAllList_headOr, aAllList_nth, aAllList_append, aAllList_reverse, aAllVec_ref, aAllVec_getOr, aAllVec_set, aVecLen_set_vec, aVecSetChecked_eq, aMapPutChecked_eq, aAllMapVals_get_str, aAllMapVals_get_sym, aAllMapVals_get_isSym, aAllMapVals_getOr_str, aAllMapVals_getOr_sym, aAllMapVals_getOr_isSym, aAllMapVals_put_str, aAllMapVals_put_sym, aAllMapVals_put_isSym, aAllMapVals_del_str, aAllMapVals_del_sym, aAllMapVals_del_isSym, aIsMap_put_sym, aIsMap_del_sym, aMapNoDup_put_sym, aMapNoDup_del_sym, aMapHasB_put_sym_same, aMapHasB_put_sym_ne, aMapGet_put_sym_same, aMapGet_put_sym_ne, aMapHasB_del_sym_same, aMapHasB_del_sym_ne, aMapGet_del_sym_ne, aMapLenN_put_sym, aMapLenN_del_sym, aMapGetOr_sym_of_has, aMapGetOr_sym_of_not_has, aFix61Pred, aFix61Pred_unbox, aFix61Pred_in61, aFix61Pred_noErr, aIntPred, aIntPred_unbox, aIntPred_noErr, aStrPred, aStrPred_unbox, aStrPred_noErr, aSymPred, aSymPred_val, aSymPred_noErr, aIn61, aIsInt, aIsStr, aIsSym, aIsMap, aIsErr, aUnboxInt, aUnboxStr, aUnboxBool, aLenAcc])
#print axioms xaoa_chk_xis_use_step_spec

def xaoa_chk_header_rc_typed (__xal_var_hdr : List Int) (__xal_var_total_45_len : Int) : Int :=
  (if _h : (if _h : __xal_var_total_45_len < 124 then true else (!(xaoa_chk_magic_p_typed __xal_var_hdr))) then (-1) else (let __xal_var_flags := (xaoa_chk_u32le_typed __xal_var_hdr 4); (let __xal_var_l_45_obj := (xaoa_chk_u32le_typed __xal_var_hdr 8); (let __xal_var_l_45_text := (xaoa_chk_u32le_typed __xal_var_hdr 16); (let __xal_var_l_45_tr32 := (xaoa_chk_u32le_typed __xal_var_hdr 48); (let __xal_var_l_45_cr64 := (xaoa_chk_u32le_typed __xal_var_hdr 52); (let __xal_var_l_45_dspan := (xaoa_chk_u32le_typed __xal_var_hdr 108); (let __xal_var_l_45_xrel2 := (xaoa_chk_u32le_typed __xal_var_hdr 116); (let __xal_var_ute := (xaoa_chk_u32le_typed __xal_var_hdr 120); (let __xal_var_is_45_a64 := (decide ((Int.fmod (Int.fdiv __xal_var_flags 16) 2) = 1)); (let __xal_var_sum := (xaoa_chk_header_sum_typed __xal_var_hdr 0 0 28); (if _h : (!(xaoa_chk_flags_ok_p_typed __xal_var_flags)) then (-2) else (if _h : ((!(decide (__xal_var_l_45_tr32 = 0))) || (!(decide (__xal_var_l_45_cr64 = 0)))) then (-3) else (if _h : ((((decide (__xal_var_l_45_obj = 0)) || (__xal_var_is_45_a64 && (!(decide ((Int.fmod __xal_var_l_45_text 4) = 0))))) || (!(decide ((Int.fmod __xal_var_l_45_dspan 25) = 0)))) || (!(decide ((Int.fmod __xal_var_l_45_xrel2 16) = 0)))) then (-4) else (if _h : ((decide (__xal_var_sum < 0)) || (!(decide ((124 + __xal_var_sum) = __xal_var_total_45_len)))) then (-5) else (if _h : ((!(decide (__xal_var_ute = 4294967295))) && ((decide (__xal_var_ute > __xal_var_l_45_text)) || (__xal_var_is_45_a64 && (!(decide ((Int.fmod __xal_var_ute 4) = 0)))))) then (-6) else 0))))))))))))))))

@[simp] def xaoa_chk_fspan_rc_typed (__xal_var_buf : List Int) (__xal_var_text_45_len : Int) (__xal_var_n_45_xrel2 : Int) (__xal_var_is_45_a64 : Bool) : Int :=
  (if _h : ((decide (__xal_var_text_45_len < 0)) || (decide (__xal_var_n_45_xrel2 < 0))) then (-11) else (let __xal_var_n := (aU8VecLenTyped __xal_var_buf); (xaoa_chk_fspan_step_typed __xal_var_buf 0 __xal_var_n 0 __xal_var_text_45_len __xal_var_n_45_xrel2 __xal_var_is_45_a64 __xal_var_n)))

@[simp] def xaoa_chk_dspan_rc_typed (__xal_var_buf : List Int) (__xal_var_clen : Int) (__xal_var_glen : Int) (__xal_var_mlen : Int) (__xal_var_n_45_xrel2 : Int) : Int :=
  (let __xal_var_n := (aU8VecLenTyped __xal_var_buf); (if _h : (((((decide (__xal_var_clen < 0)) || (decide (__xal_var_glen < 0))) || (decide (__xal_var_mlen < 0))) || (decide (__xal_var_n_45_xrel2 < 0))) || (!(decide ((Int.fmod __xal_var_n 25) = 0)))) then (-21) else (xaoa_chk_dspan_step_typed __xal_var_buf 0 __xal_var_n 0 0 __xal_var_clen __xal_var_glen __xal_var_mlen __xal_var_n_45_xrel2 (Int.fdiv __xal_var_n 25))))

@[simp] def xaoa_chk_xis_use_rc_typed (__xal_var_buf : List Int) : Int :=
  (let __xal_var_n := (aU8VecLenTyped __xal_var_buf); (xaoa_chk_xis_use_step_typed __xal_var_buf 0 __xal_var_n __xal_var_n))

end XaoaCheckedProof
-- END EXTRACTED XAOA_CHECKED

namespace XaoaCheckedTheorems
open AlienPrelude XaoaCheckedProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem fmod_eq_emod_pos (a b : Int) (hb : 0 ≤ b) : Int.fmod a b = a % b := by
  rw [Int.fmod_eq_emod]; simp [hb]

private theorem span_ok_iff (n pos k : Int) :
    xaoa_chk_span_ok_typed n pos k = true ↔
      0 ≤ n ∧ 0 ≤ pos ∧ pos ≤ n ∧ 0 ≤ k ∧ k ≤ n - pos := by
  grind [xaoa_chk_span_ok_typed]

private theorem not_bang_eq_true {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b with | true => rfl | false => exact False.elim (h rfl)

private theorem u8_nonneg (buf : List Int) (pos : Int) : 0 ≤ xaoa_chk_u8_typed buf pos := by
  unfold xaoa_chk_u8_typed aU8VecRefTyped aU8Wrap
  split
  · dsimp only; split <;> (try split) <;> omega
  · omega

private theorem u32le_nonneg (buf : List Int) (pos : Int) : 0 ≤ xaoa_chk_u32le_typed buf pos := by
  unfold xaoa_chk_u32le_typed
  split
  · have h0 := u8_nonneg buf pos
    have h1 := u8_nonneg buf (pos + 1)
    have h2 := u8_nonneg buf (pos + 2)
    have h3 := u8_nonneg buf (pos + 3)
    omega
  · omega

/-- 1. Header validator rejects truncated buffers or bad magic with exact code `-1`. -/
theorem xaoa_header_rejects_truncated_or_bad_magic (hdr : List Int) (total_len : Int)
    (h : total_len < 124 ∨ xaoa_chk_magic_p_typed hdr = false) :
    xaoa_chk_header_rc_typed hdr total_len = -1 := by
  grind [xaoa_chk_header_rc_typed, xaoa_chk_magic_p_typed]

/-- 2. Header validator rejects reserved flag bits 10..31 (`flags < 0` or `flags > 1023`; bits 6..9 carry the per-unit
    runtime-variant facts) with exact code `-2`. -/
theorem xaoa_header_rejects_reserved_flags (hdr : List Int) (total_len : Int)
    (hlen : 124 ≤ total_len) (hmag : xaoa_chk_magic_p_typed hdr = true)
    (hfl : xaoa_chk_u32le_typed hdr 4 < 0 ∨ xaoa_chk_u32le_typed hdr 4 > 1023) :
    xaoa_chk_header_rc_typed hdr total_len = -2 := by
  unfold xaoa_chk_header_rc_typed
  have h1 : ¬ (total_len < 124) := by omega
  have hf : xaoa_chk_flags_ok_p_typed (xaoa_chk_u32le_typed hdr 4) = false := by
    unfold xaoa_chk_flags_ok_p_typed
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [h1, hmag, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, hf, Bool.not_false]

/-- 3. Header validator rejects nonzero legacy relocation slots 11/12 (offsets 48/52) with exact code `-3`. -/
theorem xaoa_header_rejects_nonzero_legacy_slots_11_12 (hdr : List Int) (total_len : Int)
    (hlen : 124 ≤ total_len) (hmag : xaoa_chk_magic_p_typed hdr = true)
    (hfl : xaoa_chk_flags_ok_p_typed (xaoa_chk_u32le_typed hdr 4) = true)
    (hrel : xaoa_chk_u32le_typed hdr 48 ≠ 0 ∨ xaoa_chk_u32le_typed hdr 52 ≠ 0) :
    xaoa_chk_header_rc_typed hdr total_len = -3 := by
  grind [xaoa_chk_flags_ok_p_typed, xaoa_chk_header_rc_typed, xaoa_chk_magic_p_typed, xaoa_chk_u32le_typed]

/-- 4. Header acceptance guarantees magic `"XAOA"`, flags `0..1023`, zeroed legacy slots 11 & 12,
    non-empty `obj_id`, 25B `dspan` / 16B `xrel2` framing, and exact payload length sum. -/
theorem xaoa_header_ok_implies_invariants (hdr : List Int) (total_len : Int)
    (hok : xaoa_chk_header_rc_typed hdr total_len = 0) :
    124 ≤ total_len ∧
    xaoa_chk_magic_p_typed hdr = true ∧
    xaoa_chk_flags_ok_p_typed (xaoa_chk_u32le_typed hdr 4) = true ∧
    xaoa_chk_u32le_typed hdr 48 = 0 ∧
    xaoa_chk_u32le_typed hdr 52 = 0 ∧
    xaoa_chk_u32le_typed hdr 8 ≠ 0 ∧
    xaoa_chk_u32le_typed hdr 108 % 25 = 0 ∧
    xaoa_chk_u32le_typed hdr 116 % 16 = 0 ∧
    124 + xaoa_chk_header_sum_typed hdr 0 0 28 = total_len := by
  unfold xaoa_chk_header_rc_typed at hok
  split at hok
  · simp only [↓reduceDIte] at hok; omega
  rename_i h1
  have hge : 124 ≤ total_len := by omega
  split at hok; · omega
  rename_i h1b
  have hmag : xaoa_chk_magic_p_typed hdr = true := not_bang_eq_true h1b
  dsimp only at hok
  split at hok; · omega
  rename_i h2
  have hfl : xaoa_chk_flags_ok_p_typed (xaoa_chk_u32le_typed hdr 4) = true := not_bang_eq_true h2
  split at hok; · omega
  rename_i h3
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at h3
  have h48 : xaoa_chk_u32le_typed hdr 48 = 0 := Classical.byContradiction h3.1
  have h52 : xaoa_chk_u32le_typed hdr 52 = 0 := Classical.byContradiction h3.2
  split at hok; · omega
  rename_i h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
             decide_eq_false_iff_not, not_or] at h4
  rw [fmod_eq_emod_pos _ 25 (by omega), fmod_eq_emod_pos _ 16 (by omega)] at h4
  have h108 : xaoa_chk_u32le_typed hdr 108 % 25 = 0 := Classical.byContradiction h4.1.2
  have h116 : xaoa_chk_u32le_typed hdr 116 % 16 = 0 := Classical.byContradiction h4.2
  split at hok; · omega
  rename_i h5
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
             decide_eq_false_iff_not, not_or] at h5
  have hsum : 124 + xaoa_chk_header_sum_typed hdr 0 0 28 = total_len := Classical.byContradiction h5.2
  exact ⟨hge, hmag, hfl, h48, h52, h4.1.1.1, h108, h116, hsum⟩

/-- 5. `xaoa_chk_xrel2_rec_rc` rejects any non-zero reserved flags with exact code `-41`. -/
theorem xaoa_xrel2_rejects_nonzero_flags (psec pkind flags poff tid addend psec_len nsyms tsec_len aoff alen : Int)
    (is_a64 : Bool) (hfl : flags ≠ 0) :
    xaoa_chk_xrel2_rec_rc_typed psec pkind flags poff tid addend psec_len is_a64 nsyms tsec_len aoff alen = -41 := by
  unfold xaoa_chk_xrel2_rec_rc_typed
  simp only [hfl, decide_false, Bool.not_false, ↓reduceDIte]

/-- 6. `xaoa_chk_xrel2_rec_rc` rejects x86-64/AArch64 relocation kind mismatches with `-43`. -/
theorem xaoa_xrel2_rejects_arch_mismatch (psec pkind poff tid addend psec_len nsyms tsec_len aoff alen : Int)
    (is_a64 : Bool) (hsec : 0 ≤ psec ∧ psec ≤ 3)
    (hbad : (is_a64 = false ∧ (pkind = 3 ∨ pkind = 4 ∨ pkind = 5)) ∨
            (is_a64 = true ∧ (pkind = 0 ∨ pkind = 1))) :
    xaoa_chk_xrel2_rec_rc_typed psec pkind 0 poff tid addend psec_len is_a64 nsyms tsec_len aoff alen = -43 := by
  unfold xaoa_chk_xrel2_rec_rc_typed
  rcases hbad with ⟨ha, hk⟩ | ⟨ha, hk⟩
  · subst ha
    rcases hk with rfl | rfl | rfl <;>
      simp [xaoa_chk_patch_site_size_typed, xaoa_chk_patch_kind_ok_p_typed,
            show ¬ (psec < 0) by omega, show ¬ (psec > 3) by omega]
  · subst ha
    rcases hk with rfl | rfl <;>
      simp [xaoa_chk_patch_site_size_typed, xaoa_chk_patch_kind_ok_p_typed,
            show ¬ (psec < 0) by omega, show ¬ (psec > 3) by omega]

set_option maxHeartbeats 1000000 in
/-- 7. Acceptance of an XREL2 record guarantees zero reserved flags, valid patch section & site bounds, valid
    symbolic index (`< nsyms`), strictly half-open `[aoff, aoff + alen)` local raw & effective offsets, and that every
    executable local record (`TEXT_REL32`, `A64_CALL26`, `A64_JUMP26`) targets `.text` (`tsec = 0`). -/
theorem xaoa_xrel2_ok_implies_invariants
    (psec pkind flags poff tid addend psec_len nsyms tsec_len aoff alen : Int) (is_a64 : Bool)
    (hok : xaoa_chk_xrel2_rec_rc_typed psec pkind flags poff tid addend psec_len is_a64 nsyms tsec_len aoff alen = 0) :
    flags = 0 ∧
    0 ≤ psec ∧ psec ≤ 3 ∧
    0 ≤ poff ∧ poff + xaoa_chk_patch_site_size_typed pkind ≤ psec_len ∧
    (tid < 2147483648 → 0 ≤ tid ∧ tid < nsyms) ∧
    (2147483648 ≤ tid →
      0 ≤ aoff ∧ 0 < alen ∧
      aoff ≤ tid % 536870912 ∧ tid % 536870912 < aoff + alen ∧
      aoff ≤ (tid % 536870912) + addend ∧ (tid % 536870912) + addend < aoff + alen ∧
      ((pkind = 0 ∨ pkind = 3 ∨ pkind = 4) → Int.fmod (Int.fdiv tid 536870912) 4 = 0)) := by
  unfold xaoa_chk_xrel2_rec_rc_typed at hok
  dsimp only at hok
  rw [fmod_eq_emod_pos tid 536870912 (by omega)] at hok
  split at hok; · omega
  rename_i hf0
  have hfl : flags = 0 := Classical.byContradiction (by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hf0; exact hf0)
  split at hok; · omega
  rename_i hs0
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hs0
  split at hok; · omega
  split at hok; · omega
  split at hok; · omega
  rename_i hsp0
  have hsb := (span_ok_iff _ _ _).1 (not_bang_eq_true hsp0)
  split at hok
  · split at hok
    · rename_i hsb2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb2
      exact ⟨hfl, by omega, by omega, hsb.2.1, by omega, fun _ => hsb2, fun _ => by omega⟩
    · omega
  · split at hok; · omega
    rename_i hn50
    have hx : (pkind = 0 ∨ pkind = 3 ∨ pkind = 4) → Int.fmod (Int.fdiv tid 536870912) 4 = 0 := by
      intro hk
      apply Classical.byContradiction
      intro hne
      apply hn50
      have hk' : (decide (pkind = 0) || decide (pkind = 3) || decide (pkind = 4)) = true := by
        rcases hk with h | h | h <;> simp [h]
      simp [hk', hne]
    split at hok; · omega
    rename_i hraw
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hraw
    split at hok; · omega
    split at hok; · omega
    split at hok; · omega
    exact ⟨hfl, by omega, by omega, hsb.2.1, by omega, fun _ => by omega,
           fun _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega, hx⟩⟩

/-- 8. Strict half-open intra-atom boundary rejection: for ANY local raw XREL2 record (`tid >= 2^31`) whose effective
    offset `eff = (tid % 2^29) + addend` falls outside `[atom_off, atom_off + atom_len)`, the record is rejected. -/
theorem xaoa_xrel2_rejects_local_eff_outside_half_open
    (psec pkind flags poff tid addend psec_len nsyms tsec_len aoff alen : Int) (is_a64 : Bool)
    (hloc : 2147483648 ≤ tid)
    (hout : (tid % 536870912) + addend < aoff ∨ aoff + alen ≤ (tid % 536870912) + addend) :
    xaoa_chk_xrel2_rec_rc_typed psec pkind flags poff tid addend psec_len is_a64 nsyms tsec_len aoff alen ≠ 0 := by
  grind [xaoa_chk_xrel2_rec_rc_typed]

/-- 9. Corollary: `eff == atom_end` (`raw_off + addend == atom_off + atom_len`) is unconditionally rejected. -/
theorem xaoa_xrel2_rejects_local_eff_eq_atom_end
    (psec pkind flags poff tid addend psec_len nsyms tsec_len aoff alen : Int) (is_a64 : Bool)
    (hloc : 2147483648 ≤ tid)
    (heq : (tid % 536870912) + addend = aoff + alen) :
    xaoa_chk_xrel2_rec_rc_typed psec pkind flags poff tid addend psec_len is_a64 nsyms tsec_len aoff alen ≠ 0 :=
  xaoa_xrel2_rejects_local_eff_outside_half_open psec pkind flags poff tid addend psec_len nsyms tsec_len aoff alen is_a64 hloc (Or.inr (by omega))

/-- 9b. Executable local XREL2 records (`TEXT_REL32`, `A64_CALL26`, `A64_JUMP26`) whose raw target section is not
    `.text` (`tsec ≠ 0`) are always rejected. -/
theorem xaoa_xrel2_rejects_exec_non_text
    (psec pkind flags poff tid addend psec_len nsyms tsec_len aoff alen : Int) (is_a64 : Bool)
    (hloc : 2147483648 ≤ tid) (hexec : pkind = 0 ∨ pkind = 3 ∨ pkind = 4)
    (htsec : Int.fmod (Int.fdiv tid 536870912) 4 ≠ 0) :
    xaoa_chk_xrel2_rec_rc_typed psec pkind flags poff tid addend psec_len is_a64 nsyms tsec_len aoff alen ≠ 0 := by
  grind [xaoa_chk_xrel2_rec_rc_typed]

/-- 10. Symbolic end-marker sentinels (`is_end_sentinel = true`) are permitted ONLY on address-taking
    relocations `{1=RIP_REL32, 2=ABS64, 5=A64_ADRP_ADD21}` with `addend = 0`, NEVER on executable call/jump
    relocations `{0=TEXT_REL32, 3=A64_CALL26, 4=A64_JUMP26}` or non-zero addend. -/
theorem xaoa_sym_target_end_sentinel_address_only (pkind addend atom_len : Int) :
    (xaoa_chk_sym_target_rc_typed pkind addend atom_len true = 0 ↔
      addend = 0 ∧ (pkind = 1 ∨ pkind = 2 ∨ pkind = 5)) ∧
    ((pkind = 0 ∨ pkind = 3 ∨ pkind = 4 ∨ addend ≠ 0) →
      xaoa_chk_sym_target_rc_typed pkind addend atom_len true = -48) := by
  unfold xaoa_chk_sym_target_rc_typed
  simp only [↓reduceDIte]
  constructor
  · constructor
    · intro h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨ha, (h1 | h2) | h5⟩
        · exact ⟨ha, Or.inl h1⟩
        · exact ⟨ha, Or.inr (Or.inl h2)⟩
        · exact ⟨ha, Or.inr (Or.inr h5)⟩
      · omega
    · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> rfl
  . rintro (rfl | rfl | rfl | hne)
    all_goals split <;> first
      | rfl
      | (rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc; omega)

/-- 11. Ordinary / executable / dereference symbolic targets enforce strictly half-open `0 <= addend < atom_len`
    and explicitly reject `addend = atom_len` with `-49`. -/
theorem xaoa_sym_target_ordinary_strict_half_open (pkind addend atom_len : Int) :
    (xaoa_chk_sym_target_rc_typed pkind addend atom_len false = 0 ↔
      0 < atom_len ∧ 0 ≤ addend ∧ addend < atom_len) ∧
    (addend = atom_len → xaoa_chk_sym_target_rc_typed pkind addend atom_len false = -49) := by
  grind [xaoa_chk_sym_target_rc_typed]

/-- 12. Span-owned XREL2 site validation guarantees the patched byte window lies strictly inside its owning span. -/
theorem xaoa_span_xrel2_site_inbounds (psec pkind poff span_sec span_off span_len : Int)
    (hok : xaoa_chk_span_xrel2_site_ok_typed psec pkind poff span_sec span_off span_len = true) :
    psec = span_sec ∧
    0 < xaoa_chk_patch_site_size_typed pkind ∧
    span_off ≤ poff ∧
    poff + xaoa_chk_patch_site_size_typed pkind ≤ span_off + span_len := by
  grind [xaoa_chk_patch_site_size_typed, xaoa_chk_span_xrel2_site_ok_typed]

/-- 13. Section 25 `fspan` empty-buffer boundary: accepts iff `text_len = 0` and rejects `text_len > 0` with `-11`. -/
theorem xaoa_fspan_empty_exact (text_len n_xrel2 : Int) (is_a64 : Bool) (hn : 0 ≤ n_xrel2) :
    (text_len = 0 → xaoa_chk_fspan_rc_typed [] text_len n_xrel2 is_a64 = 0) ∧
    (0 < text_len → xaoa_chk_fspan_rc_typed [] text_len n_xrel2 is_a64 = -11) := by
  constructor
  · intro h0; subst h0
    unfold xaoa_chk_fspan_rc_typed
    have h1 : ¬ ((decide ((0 : Int) < 0) || decide (n_xrel2 < 0)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [h1, ↓reduceDIte, aU8VecLenTyped, List.length_nil, Int.ofNat_zero]
    unfold xaoa_chk_fspan_step_typed; rfl
  · intro hpos
    unfold xaoa_chk_fspan_rc_typed
    have h1 : ¬ ((decide (text_len < 0) || decide (n_xrel2 < 0)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [h1, ↓reduceDIte, aU8VecLenTyped, List.length_nil, Int.ofNat_zero]
    unfold xaoa_chk_fspan_step_typed
    have h0eq : (0 : Int) = Int.ofNat 0 := rfl
    have hne : ¬ (Int.ofNat 0 = text_len) := by omega
    simp only [h0eq, ↓reduceDIte, hne, Bool.false_eq_true]

/-- 14. Section 26 `dspan` empty-buffer boundary: accepts iff all three data sections are empty,
    and rejects any non-empty section with `-21`. -/
theorem xaoa_dspan_empty_exact (clen glen mlen n_xrel2 : Int)
    (hc : 0 ≤ clen) (hg : 0 ≤ glen) (hm : 0 ≤ mlen) (hn : 0 ≤ n_xrel2) :
    (clen = 0 ∧ glen = 0 ∧ mlen = 0 → xaoa_chk_dspan_rc_typed [] clen glen mlen n_xrel2 = 0) ∧
    ((0 < clen ∨ 0 < glen ∨ 0 < mlen) → xaoa_chk_dspan_rc_typed [] clen glen mlen n_xrel2 = -21) := by
  have hlen : aU8VecLenTyped ([] : List Int) = 0 := rfl
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    unfold xaoa_chk_dspan_rc_typed
    have h1 : ¬ (((((decide ((0 : Int) < 0) || decide ((0 : Int) < 0)) || decide ((0 : Int) < 0)) ||
                   decide (n_xrel2 < 0)) || !(decide (Int.fmod 0 25 = 0))) = true) := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      rw [fmod_eq_emod_pos 0 25 (by omega)]; omega
    simp only [hlen, h1, ↓reduceDIte]
    unfold xaoa_chk_dspan_step_typed
    have hgap : xaoa_chk_dsec_gaps_empty_p_typed 0 4 0 0 0 = true := by decide
    simp only [↓reduceDIte, hgap, Bool.and_true, Bool.false_eq_true]
  · intro hne
    unfold xaoa_chk_dspan_rc_typed
    have h1 : ¬ (((((decide (clen < 0) || decide (glen < 0)) || decide (mlen < 0)) ||
                   decide (n_xrel2 < 0)) || !(decide (Int.fmod 0 25 = 0))) = true) := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      rw [fmod_eq_emod_pos 0 25 (by omega)]; omega
    simp only [hlen, h1, ↓reduceDIte]
    unfold xaoa_chk_dspan_step_typed
    have hgap : xaoa_chk_dsec_gaps_empty_p_typed 0 4 clen glen mlen = false := by
      unfold xaoa_chk_dsec_gaps_empty_p_typed
      have hne_c : ¬ (clen = 0 ∧ glen = 0 ∧ mlen = 0) := by omega
      cases hcl : decide (clen = 0) <;> cases hgl : decide (glen = 0) <;> cases hml : decide (mlen = 0) <;> try rfl
      simp only [decide_eq_true_eq] at hcl hgl hml; exact False.elim (hne_c (.intro hcl (.intro hgl hml)))
    simp only [↓reduceDIte, hgap, Bool.and_false, Bool.false_eq_true]

/-- 15. `xaoa_chk_dspan_flags_ok_p` permits ONLY bits 4 (`is_always_keep = 16`) and 5 (`is_gc_scanned_range = 32`), or
    exactly bit 6 (`is_addr_insignificant = 64`, the explicit dedup eligibility marker, never combined with 16/32). -/
theorem xaoa_dspan_flags_exact (fl : Int) :
    xaoa_chk_dspan_flags_ok_p_typed fl = true ↔ (fl = 0 ∨ fl = 16 ∨ fl = 32 ∨ fl = 48 ∨ fl = 64) := by
  unfold xaoa_chk_dspan_flags_ok_p_typed
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega

/-- 16. `xaoa_chk_fspan_one` acceptance implies exact contiguous offset, positive length within `text_len`,
    power-of-two alignment honoured by the start offset, flags `<= 63`, `xrel2` slice bounds, and the exact next
    record position `hp + 84`. -/
theorem xaoa_fspan_one_ok_implies_invariants (buf : List Int) (pos n cur_off text_len n_xrel2 : Int)
    (is_a64 : Bool)
    (hok : 0 ≤ xaoa_chk_fspan_one_typed buf pos n cur_off text_len n_xrel2 is_a64) :
    let slen := xaoa_chk_u32le_typed buf pos
    let hp := pos + (4 + slen)
    let off := xaoa_chk_u32le_typed buf hp
    let tlen := xaoa_chk_u32le_typed buf (hp + 4)
    let aln := xaoa_chk_u32le_typed buf (hp + 8)
    let xr0 := xaoa_chk_u32le_typed buf (hp + 12)
    let xrc := xaoa_chk_u32le_typed buf (hp + 16)
    let fl := xaoa_chk_u32le_typed buf (hp + 20)
    0 < slen ∧ off = cur_off ∧ 0 < tlen ∧ off + tlen ≤ text_len ∧
    xaoa_chk_pow2_align_p_typed aln = true ∧ xaoa_chk_aligned_p_typed off aln = true ∧
    fl ≤ 63 ∧ xr0 ≤ n_xrel2 ∧ xr0 + xrc ≤ n_xrel2 ∧
    xaoa_chk_fspan_one_typed buf pos n cur_off text_len n_xrel2 is_a64 = hp + 84 := by
  revert hok
  unfold xaoa_chk_fspan_one_typed
  dsimp only
  split; · intro h; omega
  split; · intro h; omega
  split; · intro h; omega
  split; · intro h; omega
  split; · intro h; omega
  rename_i hb
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_or] at hb
  split; · intro h; omega
  rename_i ha
  split; · intro h; omega
  rename_i hal
  split; · intro h; omega
  split; · intro h; omega
  split; · intro h; omega
  rename_i hxr
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hxr
  intro _
  have hoff : xaoa_chk_u32le_typed buf (pos + (4 + xaoa_chk_u32le_typed buf pos)) = cur_off :=
    Classical.byContradiction hb.1.1
  have htlen_nn := u32le_nonneg buf (pos + (4 + xaoa_chk_u32le_typed buf pos) + 4)
  exact ⟨by omega, hoff, by omega, by omega, not_bang_eq_true ha, not_bang_eq_true hal, by omega, by omega, by omega, rfl⟩

/-- 17. `xaoa_chk_aligned_p` is exactly "power-of-two alignment in `1..64` honoured by `off`". -/
theorem xaoa_aligned_exact (off aln : Int) :
    xaoa_chk_aligned_p_typed off aln = true ↔ (xaoa_chk_pow2_align_p_typed aln = true ∧ off % aln = 0) := by
  unfold xaoa_chk_aligned_p_typed xaoa_chk_pow2_align_p_typed
  by_cases h1 : aln = 1
  · subst h1; simp
  by_cases h2 : aln = 2
  · subst h2; simp [fmod_eq_emod_pos]
  by_cases h4 : aln = 4
  · subst h4; simp [fmod_eq_emod_pos]
  by_cases h8 : aln = 8
  · subst h8; simp [fmod_eq_emod_pos]
  by_cases h16 : aln = 16
  · subst h16; simp [fmod_eq_emod_pos]
  by_cases h32 : aln = 32
  · subst h32; simp [fmod_eq_emod_pos]
  by_cases h64 : aln = 64
  · subst h64; simp [fmod_eq_emod_pos]
  simp [h1, h2, h4, h8, h16, h32, h64]

/-- 18. `xaoa_chk_dspan_one` acceptance pins the record bounds, section order, the exact running offset (`cur_off`
    inside the same section, `0` when a new section starts), positive in-section length, honoured power-of-two
    alignment, legal flags, and `xrel2` slice bounds. -/
theorem xaoa_dspan_one_ok_implies_invariants (buf : List Int) (pos n cur_sec cur_off clen glen mlen n_xrel2 : Int)
    (hok : xaoa_chk_dspan_one_typed buf pos n cur_sec cur_off clen glen mlen n_xrel2 = 0) :
    let sec := xaoa_chk_u8_typed buf pos
    let off := xaoa_chk_u32le_typed buf (pos + 1)
    let dlen := xaoa_chk_u32le_typed buf (pos + 5)
    let aln := xaoa_chk_u32le_typed buf (pos + 9)
    let xr0 := xaoa_chk_u32le_typed buf (pos + 13)
    let xrc := xaoa_chk_u32le_typed buf (pos + 17)
    let fl := xaoa_chk_u32le_typed buf (pos + 21)
    xaoa_chk_span_ok_typed n pos 25 = true ∧ 1 ≤ sec ∧ sec ≤ 3 ∧ cur_sec ≤ sec ∧
    (sec = cur_sec → off = cur_off) ∧ (sec ≠ cur_sec → off = 0) ∧
    0 < dlen ∧ off + dlen ≤ xaoa_chk_dsec_len_typed sec clen glen mlen ∧
    xaoa_chk_pow2_align_p_typed aln = true ∧ xaoa_chk_aligned_p_typed off aln = true ∧
    xaoa_chk_dspan_flags_ok_p_typed fl = true ∧ xr0 ≤ n_xrel2 ∧ xr0 + xrc ≤ n_xrel2 := by
  unfold xaoa_chk_dspan_one_typed at hok
  dsimp only at hok
  split at hok; · omega
  rename_i hsp
  split at hok; · omega
  rename_i h22
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h22
  split at hok; · omega
  split at hok; · omega
  split at hok; · omega
  rename_i hsame
  split at hok; · omega
  rename_i hnew
  split at hok; · omega
  rename_i hlen
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlen
  split at hok; · omega
  rename_i ha
  split at hok; · omega
  rename_i hal
  split at hok; · omega
  rename_i h25
  split at hok; · omega
  rename_i h26
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h26
  have hdn := u32le_nonneg buf (pos + 5)
  dsimp only
  refine ⟨not_bang_eq_true hsp, by omega, by omega, by omega, ?_, ?_, by omega, by omega,
          not_bang_eq_true ha, not_bang_eq_true hal, not_bang_eq_true h25, by omega, by omega⟩
  · intro hs
    have hd : decide (xaoa_chk_u8_typed buf pos = cur_sec) = true := decide_eq_true hs
    rw [hd] at hsame
    simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hsame
    exact hsame
  · intro hs
    have hd : decide (xaoa_chk_u8_typed buf pos = cur_sec) = false := decide_eq_false hs
    rw [hd] at hnew
    simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hnew
    exact hnew

/-- 19. Section 27 `xis_use` record framing: an accepted record has a non-empty owner module and native symbol, ends
    exactly after its fixed 60-byte contract tail, and lies inside the section. -/
theorem xaoa_xis_use_one_ok_framing (buf : List Int) (pos n : Int)
    (hok : 0 ≤ xaoa_chk_xis_use_one_typed buf pos n) :
    let mlen := xaoa_chk_u32le_typed buf pos
    let slen := xaoa_chk_u32le_typed buf (pos + (4 + mlen))
    0 < mlen ∧ 0 < slen ∧
    xaoa_chk_xis_use_one_typed buf pos n = pos + (4 + mlen) + (4 + (slen + 60)) ∧
    pos + (4 + mlen) + (4 + (slen + 60)) ≤ n := by
  grind [xaoa_chk_span_ok_typed, xaoa_chk_u32le_typed, xaoa_chk_u8_typed, xaoa_chk_xis_use_one_typed]

/-- 20. Inductive Section 27 cover step: an accepted `xis_use_step` either sits exactly at the end of the section, or
    its first record is well-framed, strictly advances, and the remaining records are accepted from its end. -/
theorem xaoa_xis_use_step_partition (buf : List Int) (pos n rem : Int) (h : rem ≥ 0)
    (hok : xaoa_chk_xis_use_step_typed buf pos n rem h = 0) :
    pos = n ∨ (0 < rem ∧ 0 ≤ pos ∧ pos < n ∧
      pos < xaoa_chk_xis_use_one_typed buf pos n ∧ xaoa_chk_xis_use_one_typed buf pos n ≤ n ∧
      ∃ hr : rem - 1 ≥ 0, xaoa_chk_xis_use_step_typed buf (xaoa_chk_xis_use_one_typed buf pos n) n (rem - 1) hr = 0) := by
  unfold xaoa_chk_xis_use_step_typed at hok
  split at hok
  · exact Or.inl (by assumption)
  split at hok; · omega
  split at hok; · omega
  rename_i hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
  dsimp only at hok
  split at hok; · omega
  have hf := xaoa_xis_use_one_ok_framing buf pos n (by omega)
  dsimp only at hf
  exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega, ⟨by omega, hok⟩⟩

/-- 21. Inductive Section 25 contiguous-partition step: an accepted `fspan_step` either sits exactly at the end of the
    table with the cursor exactly at `text_len`, or the record at `pos` starts exactly at the cursor with positive
    length inside `text_len` and the REST of the table is accepted from the advanced cursor `cur_off + tlen`. -/
theorem xaoa_fspan_step_partition (buf : List Int) (pos n cur_off text_len n_xrel2 : Int) (is_a64 : Bool)
    (rem : Int) (h : rem ≥ 0)
    (hok : xaoa_chk_fspan_step_typed buf pos n cur_off text_len n_xrel2 is_a64 rem h = 0) :
    (pos = n ∧ cur_off = text_len) ∨
    (0 < rem ∧ 0 ≤ pos ∧ pos < n ∧
      let nxt := xaoa_chk_fspan_one_typed buf pos n cur_off text_len n_xrel2 is_a64
      let tlen := xaoa_chk_u32le_typed buf (nxt - 80)
      pos < nxt ∧ 0 < tlen ∧ cur_off + tlen ≤ text_len ∧
      ∃ hr : rem - 1 ≥ 0, xaoa_chk_fspan_step_typed buf nxt n (cur_off + tlen) text_len n_xrel2 is_a64 (rem - 1) hr = 0) := by
  unfold xaoa_chk_fspan_step_typed at hok
  split at hok
  · split at hok
    · exact Or.inl ⟨by assumption, by assumption⟩
    · omega
  split at hok; · omega
  split at hok; · omega
  rename_i hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
  dsimp only at hok
  split at hok; · omega
  have hf := xaoa_fspan_one_ok_implies_invariants buf pos n cur_off text_len n_xrel2 is_a64 (by omega)
  dsimp only at hf
  obtain ⟨hsl, hoff, htl, hle, _, _, _, _, _, hnext⟩ := hf
  have hnx : xaoa_chk_fspan_one_typed buf pos n cur_off text_len n_xrel2 is_a64 - 80 =
      pos + (4 + xaoa_chk_u32le_typed buf pos) + 4 := by omega
  refine Or.inr ⟨by omega, by omega, by omega, ?_⟩
  dsimp only
  rw [hnx]
  exact ⟨by omega, htl, by omega, ⟨by omega, by rw [← hnx]; exact hok⟩⟩

/-- 22. Inductive Section 26 contiguous-partition step: an accepted `dspan_step` either ends the table, or its 25-byte
    record satisfies EVERY `dspan_one` invariant (theorem 18) and the REST of the table is accepted from the record's
    end cursor `(sec, off + dlen)`. -/
theorem xaoa_dspan_step_partition (buf : List Int) (pos n cur_sec cur_off clen glen mlen n_xrel2 : Int)
    (rem : Int) (h : rem ≥ 0)
    (hok : xaoa_chk_dspan_step_typed buf pos n cur_sec cur_off clen glen mlen n_xrel2 rem h = 0) :
    pos = n ∨
    (0 < rem ∧ 0 ≤ pos ∧ pos < n ∧
      xaoa_chk_dspan_one_typed buf pos n cur_sec cur_off clen glen mlen n_xrel2 = 0 ∧
      ∃ hr : rem - 1 ≥ 0, xaoa_chk_dspan_step_typed buf (pos + 25) n (xaoa_chk_u8_typed buf pos)
        (xaoa_chk_u32le_typed buf (pos + 1) + xaoa_chk_u32le_typed buf (pos + 5)) clen glen mlen n_xrel2 (rem - 1) hr = 0) := by
  unfold xaoa_chk_dspan_step_typed at hok
  split at hok
  · exact Or.inl (by assumption)
  split at hok; · omega
  split at hok; · omega
  rename_i hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
  dsimp only at hok
  split at hok
  · rename_i hne
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    omega
  rename_i hrc
  have hrc0 : xaoa_chk_dspan_one_typed buf pos n cur_sec cur_off clen glen mlen n_xrel2 = 0 :=
    Classical.byContradiction (fun hne => hrc (by simp [hne]))
  exact Or.inr ⟨by omega, by omega, by omega, hrc0, ⟨by omega, hok⟩⟩

/-- 23. Preserved-slot verdict invariance (NOT an encoder/decoder round trip): the twelve preserved metadata slots
    (13..24) are opaque payload for header validation -- two headers that agree on magic, flags, `obj_id`/`.text`
    lengths, zeroed slots 11/12, `dspan`/`xrel2` framing lengths, `user_text_end`, and the exact total section-length
    sum are accepted (or rejected) identically, so re-encoding rebased slots 13..24 can never change the verdict. -/
theorem xaoa_header_preserved_slots_opaque (h1 h2 : List Int) (total_len : Int)
    (hmag : xaoa_chk_magic_p_typed h1 = xaoa_chk_magic_p_typed h2)
    (h4 : xaoa_chk_u32le_typed h1 4 = xaoa_chk_u32le_typed h2 4)
    (h8 : xaoa_chk_u32le_typed h1 8 = xaoa_chk_u32le_typed h2 8)
    (h16 : xaoa_chk_u32le_typed h1 16 = xaoa_chk_u32le_typed h2 16)
    (h48 : xaoa_chk_u32le_typed h1 48 = xaoa_chk_u32le_typed h2 48)
    (h52 : xaoa_chk_u32le_typed h1 52 = xaoa_chk_u32le_typed h2 52)
    (h108 : xaoa_chk_u32le_typed h1 108 = xaoa_chk_u32le_typed h2 108)
    (h116 : xaoa_chk_u32le_typed h1 116 = xaoa_chk_u32le_typed h2 116)
    (h120 : xaoa_chk_u32le_typed h1 120 = xaoa_chk_u32le_typed h2 120)
    (hsum : xaoa_chk_header_sum_typed h1 0 0 28 = xaoa_chk_header_sum_typed h2 0 0 28) :
    xaoa_chk_header_rc_typed h1 total_len = xaoa_chk_header_rc_typed h2 total_len := by
  unfold xaoa_chk_header_rc_typed
  rw [hmag, h4, h8, h16, h48, h52, h108, h116, h120, hsum]

#print axioms xaoa_header_rejects_truncated_or_bad_magic
#print axioms xaoa_header_rejects_reserved_flags
#print axioms xaoa_header_rejects_nonzero_legacy_slots_11_12
#print axioms xaoa_header_ok_implies_invariants
#print axioms xaoa_xrel2_rejects_nonzero_flags
#print axioms xaoa_xrel2_rejects_arch_mismatch
#print axioms xaoa_xrel2_rejects_local_eff_outside_half_open
#print axioms xaoa_xrel2_rejects_local_eff_eq_atom_end
#print axioms xaoa_xrel2_ok_implies_invariants
#print axioms xaoa_sym_target_end_sentinel_address_only
#print axioms xaoa_sym_target_ordinary_strict_half_open
#print axioms xaoa_span_xrel2_site_inbounds
#print axioms xaoa_fspan_empty_exact
#print axioms xaoa_dspan_empty_exact
#print axioms xaoa_dspan_flags_exact
#print axioms xaoa_fspan_one_ok_implies_invariants
#print axioms xaoa_xrel2_rejects_exec_non_text
#print axioms xaoa_aligned_exact
#print axioms xaoa_dspan_one_ok_implies_invariants
#print axioms xaoa_xis_use_one_ok_framing
#print axioms xaoa_xis_use_step_partition
#print axioms xaoa_fspan_step_partition
#print axioms xaoa_dspan_step_partition
#print axioms xaoa_header_preserved_slots_opaque

end XaoaCheckedTheorems
