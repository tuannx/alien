-- @alien-proof: extracted
/-
  OsNetAccessSafety: universal Lean 4 safety theorems (N1..N16, N18) and the Appendix A.8 witnesses
  (NW1..NW19) of the AlienNet decision kernel, proved directly over the `_typed` companions of the
  mechanically extracted OsNetAccessExtracted (generated from lib/os/net_access.aln by build/alien-lean).
  Every theorem carries an explicit inFix61 hypothesis on every Int parameter.
  Specification: docs/ALIEN-OS-NETWORKING-DESIGN.md Section 3.4 and Appendix A.
  Init-only Lean 4, zero sorry, zero axiom, zero native_decide, 100% #print axioms audited.
-/

import AlienPrelude
import OsNetAccessExtracted
open AlienPrelude

namespace OsNetAccessSafety

open OsNetAccessExtracted

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- 61-bit fixnum range of every Int parameter of the extracted kernel. -/
def inFix61 (n : Int) : Prop :=
  -1152921504606846976 <= n /\ n <= 1152921504606846975

-- ===========================================================================
-- 1. Fixnum wrap, literal reduction and bitwise helpers
-- ===========================================================================

theorem W {n : Int} (h : inFix61 n) : aFxWrap n = n := by
  unfold inFix61 at h; unfold aFxWrap aFxModVal aFxHalf; dsimp only; by_cases hge : 0 <= n
  . have hmod : Int.emod n 2305843009213693952 = n := Int.emod_eq_of_lt hge (by omega); rw [hmod]; split
    . omega
    . rfl
  . have hmod : Int.emod n 2305843009213693952 = n + 2305843009213693952 := by
      have h1 : Int.emod (n + 2305843009213693952) 2305843009213693952 = n + 2305843009213693952 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [<- h1]
      exact (Int.add_emod_right n 2305843009213693952).symm
    rw [hmod]; split
    . omega
    . omega

theorem and_fix (a b : Int) : inFix61 (aFxAndInt a b) := by
  unfold aFxAndInt aFxWrap aFxModVal aFxHalf inFix61; dsimp only
  have h1 : 0 <= Int.emod (Int.ofNat ((Int.emod a 2305843009213693952).toNat &&& (Int.emod b
      2305843009213693952).toNat)) 2305843009213693952 := Int.emod_nonneg _ (by decide)
  have h2 : Int.emod (Int.ofNat ((Int.emod a 2305843009213693952).toNat &&& (Int.emod b 2305843009213693952).toNat))
      2305843009213693952 < 2305843009213693952 := Int.emod_lt_of_pos _ (by decide)
  split <;> omega

theorem W_and (a b : Int) : aFxWrap (aFxAndInt a b) = aFxAndInt a b := W (and_fix a b)


theorem w0 : aFxWrap 0 = 0 := rfl
theorem w1 : aFxWrap 1 = 1 := rfl
theorem w2 : aFxWrap 2 = 2 := rfl
theorem w3 : aFxWrap 3 = 3 := rfl
theorem w4 : aFxWrap 4 = 4 := rfl
theorem w5 : aFxWrap 5 = 5 := rfl
theorem w6 : aFxWrap 6 = 6 := rfl
theorem w7 : aFxWrap 7 = 7 := rfl
theorem w8 : aFxWrap 8 = 8 := rfl
theorem w9 : aFxWrap 9 = 9 := rfl
theorem w10 : aFxWrap 10 = 10 := rfl
theorem w12 : aFxWrap 12 = 12 := rfl
theorem w13 : aFxWrap 13 = 13 := rfl
theorem w16 : aFxWrap 16 = 16 := rfl
theorem w18 : aFxWrap 18 = 18 := rfl
theorem w19 : aFxWrap 19 = 19 := rfl
theorem w24 : aFxWrap 24 = 24 := rfl
theorem w31 : aFxWrap 31 = 31 := rfl
theorem w32 : aFxWrap 32 = 32 := rfl
theorem w39 : aFxWrap 39 = 39 := rfl
theorem w48 : aFxWrap 48 = 48 := rfl
theorem w51 : aFxWrap 51 = 51 := rfl
theorem w52 : aFxWrap 52 = 52 := rfl
theorem w56 : aFxWrap 56 = 56 := rfl
theorem w63 : aFxWrap 63 = 63 := rfl
theorem w64 : aFxWrap 64 = 64 := rfl
theorem w88 : aFxWrap 88 = 88 := rfl
theorem w99 : aFxWrap 99 = 99 := rfl
theorem w100 : aFxWrap 100 = 100 := rfl
theorem w113 : aFxWrap 113 = 113 := rfl
theorem w127 : aFxWrap 127 = 127 := rfl
theorem w128 : aFxWrap 128 = 128 := rfl
theorem w129 : aFxWrap 129 = 129 := rfl
theorem w168 : aFxWrap 168 = 168 := rfl
theorem w169 : aFxWrap 169 = 169 := rfl
theorem w172 : aFxWrap 172 = 172 := rfl
theorem w175 : aFxWrap 175 = 175 := rfl
theorem w192 : aFxWrap 192 = 192 := rfl
theorem w193 : aFxWrap 193 = 193 := rfl
theorem w196 : aFxWrap 196 = 196 := rfl
theorem w198 : aFxWrap 198 = 198 := rfl
theorem w200 : aFxWrap 200 = 200 := rfl
theorem w203 : aFxWrap 203 = 203 := rfl
theorem w206 : aFxWrap 206 = 206 := rfl
theorem w224 : aFxWrap 224 = 224 := rfl
theorem w254 : aFxWrap 254 = 254 := rfl
theorem w255 : aFxWrap 255 = 255 := rfl
theorem w256 : aFxWrap 256 = 256 := rfl
theorem w301 : aFxWrap 301 = 301 := rfl
theorem w302 : aFxWrap 302 = 302 := rfl
theorem w303 : aFxWrap 303 = 303 := rfl
theorem w307 : aFxWrap 307 = 307 := rfl
theorem w308 : aFxWrap 308 = 308 := rfl
theorem w512 : aFxWrap 512 = 512 := rfl
theorem w596 : aFxWrap 596 = 596 := rfl
theorem w3512 : aFxWrap 3512 = 3512 := rfl
theorem w3778 : aFxWrap 3778 = 3778 := rfl
theorem w4096 : aFxWrap 4096 = 4096 := rfl
theorem w8192 : aFxWrap 8192 = 8192 := rfl
theorem w8193 : aFxWrap 8193 = 8193 := rfl
theorem w8194 : aFxWrap 8194 = 8194 := rfl
theorem w16383 : aFxWrap 16383 = 16383 := rfl
theorem w64512 : aFxWrap 64512 = 64512 := rfl
theorem w64768 : aFxWrap 64768 = 64768 := rfl
theorem w64800 : aFxWrap 64800 = 64800 := rfl
theorem w65023 : aFxWrap 65023 = 65023 := rfl
theorem w65435 : aFxWrap 65435 = 65435 := rfl
theorem w65535 : aFxWrap 65535 = 65535 := rfl
theorem w65536 : aFxWrap 65536 = 65536 := rfl
theorem wmax : aFxWrap 4503599627370495 = 4503599627370495 := rfl
theorem fix0 : inFix61 0 := by unfold inFix61; omega
theorem fix1 : inFix61 1 := by unfold inFix61; omega
theorem fix2 : inFix61 2 := by unfold inFix61; omega
theorem fix3 : inFix61 3 := by unfold inFix61; omega
theorem fix4 : inFix61 4 := by unfold inFix61; omega
theorem fix5 : inFix61 5 := by unfold inFix61; omega
theorem fix6 : inFix61 6 := by unfold inFix61; omega
theorem fix7 : inFix61 7 := by unfold inFix61; omega
theorem fix8 : inFix61 8 := by unfold inFix61; omega
theorem fix9 : inFix61 9 := by unfold inFix61; omega
theorem fix10 : inFix61 10 := by unfold inFix61; omega
theorem fix12 : inFix61 12 := by unfold inFix61; omega
theorem fix13 : inFix61 13 := by unfold inFix61; omega
theorem fix16 : inFix61 16 := by unfold inFix61; omega
theorem fix18 : inFix61 18 := by unfold inFix61; omega
theorem fix19 : inFix61 19 := by unfold inFix61; omega
theorem fix24 : inFix61 24 := by unfold inFix61; omega
theorem fix31 : inFix61 31 := by unfold inFix61; omega
theorem fix32 : inFix61 32 := by unfold inFix61; omega
theorem fix39 : inFix61 39 := by unfold inFix61; omega
theorem fix48 : inFix61 48 := by unfold inFix61; omega
theorem fix51 : inFix61 51 := by unfold inFix61; omega
theorem fix52 : inFix61 52 := by unfold inFix61; omega
theorem fix56 : inFix61 56 := by unfold inFix61; omega
theorem fix63 : inFix61 63 := by unfold inFix61; omega
theorem fix64 : inFix61 64 := by unfold inFix61; omega
theorem fix88 : inFix61 88 := by unfold inFix61; omega
theorem fix99 : inFix61 99 := by unfold inFix61; omega
theorem fix100 : inFix61 100 := by unfold inFix61; omega
theorem fix113 : inFix61 113 := by unfold inFix61; omega
theorem fix127 : inFix61 127 := by unfold inFix61; omega
theorem fix128 : inFix61 128 := by unfold inFix61; omega
theorem fix129 : inFix61 129 := by unfold inFix61; omega
theorem fix168 : inFix61 168 := by unfold inFix61; omega
theorem fix169 : inFix61 169 := by unfold inFix61; omega
theorem fix172 : inFix61 172 := by unfold inFix61; omega
theorem fix175 : inFix61 175 := by unfold inFix61; omega
theorem fix192 : inFix61 192 := by unfold inFix61; omega
theorem fix193 : inFix61 193 := by unfold inFix61; omega
theorem fix196 : inFix61 196 := by unfold inFix61; omega
theorem fix198 : inFix61 198 := by unfold inFix61; omega
theorem fix200 : inFix61 200 := by unfold inFix61; omega
theorem fix203 : inFix61 203 := by unfold inFix61; omega
theorem fix206 : inFix61 206 := by unfold inFix61; omega
theorem fix224 : inFix61 224 := by unfold inFix61; omega
theorem fix254 : inFix61 254 := by unfold inFix61; omega
theorem fix255 : inFix61 255 := by unfold inFix61; omega
theorem fix256 : inFix61 256 := by unfold inFix61; omega
theorem fix301 : inFix61 301 := by unfold inFix61; omega
theorem fix302 : inFix61 302 := by unfold inFix61; omega
theorem fix303 : inFix61 303 := by unfold inFix61; omega
theorem fix307 : inFix61 307 := by unfold inFix61; omega
theorem fix308 : inFix61 308 := by unfold inFix61; omega
theorem fix512 : inFix61 512 := by unfold inFix61; omega
theorem fix596 : inFix61 596 := by unfold inFix61; omega
theorem fix3512 : inFix61 3512 := by unfold inFix61; omega
theorem fix3778 : inFix61 3778 := by unfold inFix61; omega
theorem fix4096 : inFix61 4096 := by unfold inFix61; omega
theorem fix8192 : inFix61 8192 := by unfold inFix61; omega
theorem fix8193 : inFix61 8193 := by unfold inFix61; omega
theorem fix8194 : inFix61 8194 := by unfold inFix61; omega
theorem fix16383 : inFix61 16383 := by unfold inFix61; omega
theorem fix64512 : inFix61 64512 := by unfold inFix61; omega
theorem fix64768 : inFix61 64768 := by unfold inFix61; omega
theorem fix64800 : inFix61 64800 := by unfold inFix61; omega
theorem fix65023 : inFix61 65023 := by unfold inFix61; omega
theorem fix65435 : inFix61 65435 := by unfold inFix61; omega
theorem fix65535 : inFix61 65535 := by unfold inFix61; omega
theorem fix65536 : inFix61 65536 := by unfold inFix61; omega
theorem fixmax : inFix61 4503599627370495 := by unfold inFix61; omega


theorem dite_false_iff {P : Prop} [Decidable P] {t : Bool} :
    ((if _h : P then t else false) = true) <-> (P /\ t = true) := by
  by_cases hp : P <;> simp [hp]

theorem dite_bool_iff {P : Prop} [Decidable P] {a b : Bool} :
    ((if _h : P then a else b) = true) <-> ((P -> a = true) /\ (Not (P) -> b = true)) := by
  by_cases hp : P <;> simp [hp]

theorem nat_of {x : Int} (h0 : 0 <= x) : ((x.toNat : Nat) : Int) = x :=
  Int.toNat_of_nonneg h0

-- ===========================================================================
-- 2. Helper predicates of the extracted kernel as clean Int propositions
-- ===========================================================================

theorem valid_id_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_valid_id_p_typed x = true <-> (1 <= x /\ x <= 4503599627370495) := by
  simp only [os_net_access_os_net_valid_id_p_typed, W hx, w1, wmax, Bool.and_eq_true, decide_eq_true_eq]; try omega

theorem valid_ts_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_valid_ts_p_typed x = true <-> (0 <= x /\ x <= 4503599627370495) := by
  simp only [os_net_access_os_net_valid_ts_p_typed, W hx, w0, wmax, Bool.and_eq_true, decide_eq_true_eq]; try omega

theorem flag_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_flag_p_typed x = true <-> (x = 0 \/ x = 1) := by
  simp only [os_net_access_os_net_flag_p_typed, W hx, w0, w1, Bool.or_eq_true, decide_eq_true_eq]

theorem mask_iff {x m : Int} (hx : inFix61 x) (hm : inFix61 m) :
    os_net_access_os_net_mask_p_typed x m = true <-> (0 <= x /\ x <= m) := by
  simp only [os_net_access_os_net_mask_p_typed, W hx, W hm, w0, Bool.and_eq_true, decide_eq_true_eq]; try omega

theorem lease_iff {n l : Int} (hn : inFix61 n) (hl : inFix61 l) :
    os_net_access_os_net_lease_ok_typed n l = true <->
      (0 <= n /\ n <= 4503599627370495 /\ 0 <= l /\ l <= 4503599627370495 /\ (l = 0 \/ (1 <= n /\ n <= l))) :=
          by
  simp only [os_net_access_os_net_lease_ok_typed, dite_false_iff, valid_ts_iff hn, valid_ts_iff hl, W hn, W hl, w0, w1,
      wmax, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem sinks39 : forall n : Nat, n < 64 -> aFxAndInt (n : Int) 39 = 0 -> 1 <= n -> n = 8 \/ n = 16 \/ n = 24
    := by
  decide

theorem sinks_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_sinks_shape_p_typed x = true <-> (x = 8 \/ x = 16 \/ x = 24) := by
  simp only [os_net_access_os_net_sinks_shape_p_typed, W hx, W_and, w0, w1, w8, w16, w24, w63, Bool.and_eq_true,
      decide_eq_true_eq]
  constructor
  . intro h; have e := nat_of (by omega : 0 <= x); have := sinks39 x.toNat (by omega) (by rw [e]; exact h.2) (by omega)
    omega
  . intro h; rcases h with rfl | rfl | rfl <;> decide

theorem bit32 : forall n : Nat, n < 33 -> 1 <= n -> aFxAndInt (n : Int) (aFxSubInt (n:Int) 1) = 0 ->
    n = 1 \/ n = 2 \/ n = 4 \/ n = 8 \/ n = 16 \/ n = 32 := by
  decide

theorem bit32_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_bit_p_typed x 32 = true <-> (x = 1 \/ x = 2 \/ x = 4 \/ x = 8 \/ x = 16 \/ x = 32) :=
        by
  simp only [os_net_access_os_net_bit_p_typed, W hx, W_and, w0, w1, w2, w4, w8, w16, w32, Bool.and_eq_true,
      decide_eq_true_eq]
  constructor
  . intro h; have e := nat_of (by omega : 0 <= x); have := bit32 x.toNat (by omega) (by omega) (by rw [e]; exact h.2)
    omega
  . intro h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ops0_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_ops_shape_p_typed 0 x = true <-> (1 <= x /\ x <= 3) := by
  simp only [os_net_access_os_net_ops_shape_p_typed, W hx, w0, w1, w2, w3, w4, w12, w16, Bool.and_eq_true,
      decide_eq_true_eq, dite_true]
  try omega

theorem ops1_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_ops_shape_p_typed 1 x = true <-> (x = 4 \/ x = 12) := by
  simp only [os_net_access_os_net_ops_shape_p_typed, W hx, w0, w1, w2, w3, w4, w12, w16, Bool.or_eq_true,
      decide_eq_true_eq, Int.reduceEq, dite_false, dite_true]

theorem ops2_iff {x : Int} (hx : inFix61 x) :
    os_net_access_os_net_ops_shape_p_typed 2 x = true <-> x = 16 := by
  simp only [os_net_access_os_net_ops_shape_p_typed, W hx, w0, w1, w2, w3, w4, w12, w16, decide_eq_true_eq,
      Int.reduceEq, dite_false, dite_true]

theorem cap_scheme_iff {cs t : Int} (hcs : inFix61 cs) (ht : inFix61 t) :
    os_net_access_os_net_cap_scheme_tls_p_typed cs t = true <->
      (1 <= cs /\ cs <= 63 /\ 0 <= t /\ t <= 3 /\ (t = 0 -> aFxAndInt cs 7 = 0) /\ (Ne t 0 -> aFxAndInt cs 56
          = 0)) := by
  simp only [os_net_access_os_net_cap_scheme_tls_p_typed, dite_false_iff, dite_bool_iff, mask_iff ht fix3, W hcs, W ht,
      W_and, w0, w1, w3, w7, w56, w63, decide_eq_true_eq]
  omega

theorem scheme_ok_iff {rs cs t : Int} (hrs : inFix61 rs) (hcs : inFix61 cs) (ht : inFix61 t) :
    os_net_access_os_net_scheme_tls_ok_typed rs cs t = true <->
      ((rs = 1 \/ rs = 2 \/ rs = 4 \/ rs = 8 \/ rs = 16 \/ rs = 32) /\
       (1 <= cs /\ cs <= 63 /\ 0 <= t /\ t <= 3 /\ (t = 0 -> aFxAndInt cs 7 = 0) /\ (Ne t 0 -> aFxAndInt cs 56
           = 0)) /\
       aFxAndInt cs rs = rs) := by
  simp only [os_net_access_os_net_scheme_tls_ok_typed, dite_false_iff, bit32_iff hrs, cap_scheme_iff hcs ht, W hrs,
      W_and, decide_eq_true_eq]

theorem port_iff {a b p : Int} (ha : inFix61 a) (hb : inFix61 b) (hp : inFix61 p) :
    os_net_access_os_net_port_ok_typed a b p = true <-> (1 <= a /\ a <= p /\ p <= b /\ b <= 65535) := by
  simp only [os_net_access_os_net_port_ok_typed, W ha, W hb, W hp, w1, w65535, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem zs_eq {z : Int} (hz : inFix61 z) :
    os_net_access_os_net_zone_sink_typed z = (if z = 1 then 8 else if z = 2 then 16 else if z = 3 then 16 else
        0) := by
  simp only [os_net_access_os_net_zone_sink_typed, dite_eq_ite]; simp only [W hz, w0, w1, w2, w3, w8, w16]

theorem zb_eq {z : Int} (hz : inFix61 z) :
    os_net_access_os_net_zone_bit_typed z = (if z = 1 then 1 else if z = 2 then 2 else if z = 3 then 4 else 0)
        := by
  simp only [os_net_access_os_net_zone_bit_typed, dite_eq_ite]; simp only [W hz, w0, w1, w2, w3, w4]

theorem zs_fix (z : Int) : inFix61 (os_net_access_os_net_zone_sink_typed z) := by
  unfold os_net_access_os_net_zone_sink_typed inFix61; split
  . omega
  . split
    . omega
    . split <;> omega

theorem zb_fix (z : Int) : inFix61 (os_net_access_os_net_zone_bit_typed z) := by
  unfold os_net_access_os_net_zone_bit_typed inFix61; split
  . omega
  . split
    . omega
    . split <;> omega

theorem W_zs (z : Int) : aFxWrap (os_net_access_os_net_zone_sink_typed z) =
    os_net_access_os_net_zone_sink_typed z :=
  W (zs_fix z)

theorem W_zb (z : Int) : aFxWrap (os_net_access_os_net_zone_bit_typed z) = os_net_access_os_net_zone_bit_typed
    z :=
  W (zb_fix z)

theorem prov_iff {h f s r : Int} (hh : inFix61 h) (hf : inFix61 f) (hs : inFix61 s) (hr : inFix61 r) :
    os_net_access_os_net_prov_ok_typed h f s r = true <->
      (0 <= h /\ h <= 2 /\ 0 <= f /\ f <= 1 /\ 0 <= s /\ s <= 63 /\ (r = 8 \/ r = 16) /\ (h = 2 -> r = 8) /\
       aFxAndInt s r = r) := by
  simp only [os_net_access_os_net_prov_ok_typed, dite_false_iff, mask_iff hh fix4, mask_iff hf fix4, mask_iff hs fix63,
      W hh, W hf, W hs, W hr, W_and, w0, w1, w2, w3, w8, w16, w63, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem zone_ok_iff {z cz u lo : Int} (hz : inFix61 z) (hcz : inFix61 cz) (hu : inFix61 u) (hlo : inFix61 lo)
    :
    os_net_access_os_net_zone_ok_typed z cz u lo = true <->
      (1 <= z /\ z <= 3 /\ 0 <= cz /\ cz <= 7 /\ (u = 0 \/ u = 1) /\ (lo = 0 \/ lo = 1) /\
       aFxAndInt cz (os_net_access_os_net_zone_bit_typed z) = os_net_access_os_net_zone_bit_typed z /\
       (z = 1 -> lo = 1 /\ u = 0) /\ (z = 2 -> u = 0)) := by
  simp only [os_net_access_os_net_zone_ok_typed, dite_false_iff, mask_iff hcz fix7, flag_iff hu, flag_iff hlo, W hz, W
      hcz, W hu, W hlo, W_and, W_zb, w0, w1, w2, w3, w7, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, <- Decidable.imp_iff_not_or, and_assoc]

theorem cap_live_nq_iff {ca aa cb lb co cd cg clg ne lne se lse n l : Int}
    (h1 : inFix61 ca) (h2 : inFix61 aa) (h3 : inFix61 cb) (h4 : inFix61 lb) (h5 : inFix61 co)
    (h6 : inFix61 cd) (h7 : inFix61 cg) (h8 : inFix61 clg) (h9 : inFix61 ne) (h10 : inFix61 lne)
    (h11 : inFix61 se) (h12 : inFix61 lse) (h13 : inFix61 n) (h14 : inFix61 l) :
    os_net_access_os_net_cap_live_nq_p_typed ca aa cb lb co cd cg clg ne lne se lse n l = true <->
      (ca = 1 /\ aa = 1 /\ 1 <= cb /\ cb <= 4503599627370495 /\ cb = lb /\
       1 <= co /\ co <= 4503599627370495 /\ co = cd /\ 1 <= cg /\ cg <= 4503599627370495 /\ cg = clg /\
       1 <= ne /\ ne <= 4503599627370495 /\ ne = lne /\ 1 <= se /\ se <= 4503599627370495 /\ se = lse /\
       0 <= n /\ n <= 4503599627370495 /\ 0 <= l /\ l <= 4503599627370495 /\ (l = 0 \/ (1 <= n /\ n <= l))) :=
           by
  simp only [os_net_access_os_net_cap_live_nq_p_typed, dite_false_iff, valid_id_iff h3, valid_id_iff h5, valid_id_iff
      h7, valid_id_iff h9, valid_id_iff h11, lease_iff h13 h14, W h1, W h2, W h3, W h4, W h5, W h6, W h7, W h8, W h9, W
      h10, W h11, W h12, w0, w1, wmax, and_assoc]

theorem cap_live_iff {ca aa cb lb co cd cg clg ne lne se lse n l q : Int}
    (h1 : inFix61 ca) (h2 : inFix61 aa) (h3 : inFix61 cb) (h4 : inFix61 lb) (h5 : inFix61 co)
    (h6 : inFix61 cd) (h7 : inFix61 cg) (h8 : inFix61 clg) (h9 : inFix61 ne) (h10 : inFix61 lne)
    (h11 : inFix61 se) (h12 : inFix61 lse) (h13 : inFix61 n) (h14 : inFix61 l) (h15 : inFix61 q) :
    os_net_access_os_net_cap_live_p_typed ca aa cb lb co cd cg clg ne lne se lse n l q = true <->
      (ca = 1 /\ aa = 1 /\ 1 <= cb /\ cb <= 4503599627370495 /\ cb = lb /\
       1 <= co /\ co <= 4503599627370495 /\ co = cd /\ 1 <= cg /\ cg <= 4503599627370495 /\ cg = clg /\
       1 <= ne /\ ne <= 4503599627370495 /\ ne = lne /\ 1 <= se /\ se <= 4503599627370495 /\ se = lse /\
       0 <= n /\ n <= 4503599627370495 /\ 0 <= l /\ l <= 4503599627370495 /\ (l = 0 \/ (1 <= n /\ n <= l)) /\
       q = 0) := by
  simp only [os_net_access_os_net_cap_live_p_typed, Bool.and_eq_true, cap_live_nq_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      h12 h13 h14, W h15, w0, w1, wmax, decide_eq_true_eq, and_assoc]

theorem sub_eq {a b : Int} (ha : 0 <= a) (ha' : a <= 4503599627370495) (hb : 0 <= b) (hb' : b <=
    4503599627370495) :
    aFxSubInt a b = a - b := by
  have hfa : inFix61 a := by unfold inFix61; omega
  have hfb : inFix61 b := by unfold inFix61; omega
  have hfs : inFix61 (a - b) := by unfold inFix61; omega
  simp only [aFxSubInt, W hfa, W hfb, W hfs]

theorem chunk_iff {c n m : Int} (hc : inFix61 c) (hn : inFix61 n) (hm : inFix61 m) :
    os_net_access_os_net_chunk_admit_typed c n m = true <->
      (0 <= c /\ c <= 4503599627370495 /\ 0 <= m /\ m <= 4503599627370495 /\ c <= m /\ 1 <= n /\ n <= 65536 /\
       n <= m - c) := by
  simp only [os_net_access_os_net_chunk_admit_typed, dite_false_iff, valid_ts_iff hc, valid_ts_iff hm, W hc, W hn, W hm,
      w0, w1, w65536, wmax, decide_eq_true_eq, and_assoc]
  constructor
  . intro h; have hfs : inFix61 (m - c) := by unfold inFix61; omega
    have g := h.2.2.2.2.2.2.2; rw [sub_eq h.2.2.1 h.2.2.2.1 h.1 h.2.1, W hfs] at g; omega
  . intro h; have hfs : inFix61 (m - c) := by unfold inFix61; omega
    rw [sub_eq h.2.2.1 h.2.2.2.1 h.1 h.2.1, W hfs]; omega

theorem quota_iff {c d m : Int} (hc : inFix61 c) (hd : inFix61 d) (hm : inFix61 m) :
    os_net_access_os_net_quota_admit_typed c d m = true <->
      (0 <= c /\ c <= 4503599627370495 /\ 0 <= d /\ d <= 4503599627370495 /\ 0 <= m /\ m <= 4503599627370495
          /\
       c <= m /\ d <= m - c) := by
  simp only [os_net_access_os_net_quota_admit_typed, dite_false_iff, valid_ts_iff hc, valid_ts_iff hd, valid_ts_iff hm,
      W hc, W hd, W hm, decide_eq_true_eq, and_assoc]
  constructor
  . intro h; have hfs : inFix61 (m - c) := by unfold inFix61; omega
    have g := h.2.2.2.2.2.2.2; rw [sub_eq h.2.2.2.2.1 h.2.2.2.2.2.1 h.1 h.2.1, W hfs] at g; omega
  . intro h; have hfs : inFix61 (m - c) := by unfold inFix61; omega
    rw [sub_eq h.2.2.2.2.1 h.2.2.2.2.2.1 h.1 h.2.1, W hfs]; omega

theorem stream_iff {aa so sa sse lse sb lb sow cd sg cg sne lne sie lie up co n sl q : Int}
    (h1 : inFix61 aa) (h2 : inFix61 so) (h3 : inFix61 sa) (h4 : inFix61 sse) (h5 : inFix61 lse)
    (h6 : inFix61 sb) (h7 : inFix61 lb) (h8 : inFix61 sow) (h9 : inFix61 cd) (h10 : inFix61 sg)
    (h11 : inFix61 cg) (h12 : inFix61 sne) (h13 : inFix61 lne) (h14 : inFix61 sie) (h15 : inFix61 lie)
    (h16 : inFix61 up) (h17 : inFix61 co) (h18 : inFix61 n) (h19 : inFix61 sl) (h20 : inFix61 q) :
    os_net_access_os_net_stream_live_p_typed aa so sa sse lse sb lb sow cd sg cg sne lne sie lie up co n sl q
        = true <->
      (aa = 1 /\ (so = 0 \/ so = 1) /\ (sa = 0 \/ sa = 1) /\ (so = 1 \/ sa = 1) /\
       1 <= sse /\ sse <= 4503599627370495 /\ sse = lse /\ 1 <= sb /\ sb <= 4503599627370495 /\ sb = lb /\
       1 <= sow /\ sow <= 4503599627370495 /\ sow = cd /\ 1 <= sg /\ sg <= 4503599627370495 /\ sg = cg /\
       1 <= sne /\ sne <= 4503599627370495 /\ sne = lne /\ 1 <= sie /\ sie <= 4503599627370495 /\ sie = lie /\
       up = 1 /\ co = 1 /\
       0 <= n /\ n <= 4503599627370495 /\ 0 <= sl /\ sl <= 4503599627370495 /\ (sl = 0 \/ (1 <= n /\ n <= sl))
           /\
       q = 0) := by
  simp only [os_net_access_os_net_stream_live_p_typed, dite_false_iff, flag_iff h2, flag_iff h3, valid_id_iff h4,
      valid_id_iff h6, valid_id_iff h8, valid_id_iff h10, valid_id_iff h12, valid_id_iff h14, lease_iff h18 h19, W h1, W
      h2, W h3, W h4, W h5, W h6, W h7, W h8, W h9, W h10, W h11, W h12, W h13, W h14, W h15, W h16, W h17, W h20, w0,
      w1, wmax, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem dite_true_iff {P : Prop} [Decidable P] {t : Bool} :
    ((if _h : P then true else t) = true) <-> (P \/ t = true) := by
  by_cases hp : P <;> simp [hp]

theorem hop_iff {i d h : Int} (hi : inFix61 i) (hd : inFix61 d) (hh : inFix61 h) :
    os_net_access_os_net_hop_ok_typed i d h = true <-> ((i < d -> h = 31) /\ (Not (i < d) -> h = 0)) := by
  simp only [os_net_access_os_net_hop_ok_typed, dite_bool_iff, W hi, W hd, W hh, w0, w31, decide_eq_true_eq]

-- ===========================================================================
-- 3. Finite bit-mask facts (exhaustive over the small masks, kernel-checked by decide)
-- ===========================================================================

theorem flags2_cases {f : Int} (h0 : 0 <= f) (h7 : f <= 7) (h : aFxAndInt f 2 = 0) :
    f = 0 \/ f = 1 \/ f = 4 \/ f = 5 := by
  have e := nat_of h0
  have key : forall n : Nat, n < 8 -> aFxAndInt (n : Int) 2 = 0 -> n = 0 \/ n = 1 \/ n = 4 \/ n = 5 := by
      decide
  have := key f.toNat (by omega) (by rw [e]; exact h); omega

theorem meta1_cases {m : Int} (h0 : 0 <= m) (h3 : m <= 3) (h : aFxAndInt m 1 = 1) : m = 1 \/ m = 3 := by
  have e := nat_of h0; have key : forall n : Nat, n < 4 -> aFxAndInt (n : Int) 1 = 1 -> n = 1 \/ n = 3 := by decide
  have := key m.toNat (by omega) (by rw [e]; exact h); omega

theorem pflags3_cases {f : Int} (h0 : 0 <= f) (h7 : f <= 7) (h : aFxAndInt f 3 = 0) : f = 0 \/ f = 4 := by
  have e := nat_of h0; have key : forall n : Nat, n < 8 -> aFxAndInt (n : Int) 3 = 0 -> n = 0 \/ n = 4 := by decide
  have := key f.toNat (by omega) (by rw [e]; exact h); omega

theorem fsflags3_cases {f : Int} (h0 : 0 <= f) (h7 : f <= 7) (h : aFxAndInt f 3 = 3) : f = 3 \/ f = 7 := by
  have e := nat_of h0; have key : forall n : Nat, n < 8 -> aFxAndInt (n : Int) 3 = 3 -> n = 3 \/ n = 7 := by decide
  have := key f.toNat (by omega) (by rw [e]; exact h); omega

theorem ops2_cases {o : Int} (h1 : 1 <= o) (h3 : o <= 3) (h : aFxAndInt o 2 = 2) : o = 2 \/ o = 3 := by
  have e := nat_of (by omega : 0 <= o)
  have key : forall n : Nat, n < 4 -> aFxAndInt (n : Int) 2 = 2 -> n = 2 \/ n = 3 := by decide
  have := key o.toNat (by omega) (by rw [e]; exact h); omega

theorem scheme1_cases {cs : Int} (h1 : 1 <= cs) (h63 : cs <= 63) (h : aFxAndInt cs 1 = 1) :
    Ne (aFxAndInt cs 7) 0 /\ (aFxAndInt cs 56 = 0 -> cs = 1 \/ cs = 3 \/ cs = 5 \/ cs = 7) := by
  have e := nat_of (by omega : 0 <= cs)
  have key : forall n : Nat, n < 64 -> aFxAndInt (n : Int) 1 = 1 ->
      Ne (aFxAndInt (n : Int) 7) 0 /\ (aFxAndInt (n : Int) 56 = 0 -> n = 1 \/ n = 3 \/ n = 5 \/ n = 7) := by
          decide
  have := key cs.toNat (by omega) (by rw [e]; exact h); rw [e] at this
  exact And.intro this.1 (fun h' => by have := this.2 h'; omega)

theorem plain_cases {cs : Int} (h1 : 1 <= cs) (h63 : cs <= 63) (h : aFxAndInt cs 7 = 0) :
    (cs = 8 \/ cs = 16 \/ cs = 24 \/ cs = 32 \/ cs = 40 \/ cs = 48 \/ cs = 56) /\
    Ne (aFxAndInt cs 1) 1 /\ Ne (aFxAndInt cs 2) 2 /\ Ne (aFxAndInt cs 4) 4 := by
  have e := nat_of (by omega : 0 <= cs)
  have key1 : forall n : Nat, n < 64 -> 1 <= n -> aFxAndInt (n : Int) 7 = 0 ->
      (n = 8 \/ n = 16 \/ n = 24 \/ n = 32 \/ n = 40 \/ n = 48 \/ n = 56) := by decide
  have key2 : forall n : Nat, n < 64 -> aFxAndInt (n : Int) 7 = 0 -> Ne (aFxAndInt (n : Int) 1) 1 := by decide
  have key3 : forall n : Nat, n < 64 -> aFxAndInt (n : Int) 7 = 0 -> Ne (aFxAndInt (n : Int) 2) 2 := by decide
  have key4 : forall n : Nat, n < 64 -> aFxAndInt (n : Int) 7 = 0 -> Ne (aFxAndInt (n : Int) 4) 4 := by decide
  have h' : aFxAndInt (cs.toNat : Int) 7 = 0 := by rw [e]; exact h
  have k1 := key1 cs.toNat (by omega) (by omega) h'; have k2 := key2 cs.toNat (by omega) h'
  have k3 := key3 cs.toNat (by omega) h'; have k4 := key4 cs.toNat (by omega) h'; rw [e] at k2 k3 k4
  exact And.intro (by omega) (And.intro k2 (And.intro k3 k4))

theorem zones_ge2 {cz : Int} (h0 : 0 <= cz) (h7 : cz <= 7) (h : aFxAndInt cz 2 = 2 \/ aFxAndInt cz 4 = 4) :
    2 <= cz := by
  have e := nat_of h0
  have key : forall n : Nat, n < 8 -> (aFxAndInt (n : Int) 2 = 2 \/ aFxAndInt (n : Int) 4 = 4) -> 2 <= n := by
      decide
  have := key cz.toNat (by omega) (by rw [e]; exact h); omega

theorem sinks16_cases {s : Int} (hs : s = 8 \/ s = 16 \/ s = 24) (h : aFxAndInt s 16 = 16) : s = 16 \/ s = 24
    := by
  rcases hs with rfl | rfl | rfl
  . exact absurd h (by decide)
  . exact Or.inl rfl
  . exact Or.inr rfl

theorem sinks_shape_of {s : Int} (hs : s = 8 \/ s = 16 \/ s = 24) : 1 <= s /\ aFxAndInt s 39 = 0 := by
  rcases hs with rfl | rfl | rfl <;> decide

theorem zs16 {z : Int} (hz : inFix61 z) (h : os_net_access_os_net_zone_sink_typed z = 16) : z = 2 \/ z = 3 :=
    by
  rw [zs_eq hz] at h; split at h
  . omega
  . split at h
    . omega
    . split at h
      . omega
      . omega

theorem zs_1 : os_net_access_os_net_zone_sink_typed 1 = 8 := by decide
theorem zs_2 : os_net_access_os_net_zone_sink_typed 2 = 16 := by decide
theorem zs_3 : os_net_access_os_net_zone_sink_typed 3 = 16 := by decide
theorem zb_1 : os_net_access_os_net_zone_bit_typed 1 = 1 := by decide
theorem zb_2 : os_net_access_os_net_zone_bit_typed 2 = 2 := by decide
theorem zb_3 : os_net_access_os_net_zone_bit_typed 3 = 4 := by decide


-- ===========================================================================
-- 4. Root predicates of the extracted kernel as clean Int conjunctions (one iff per root)
-- ===========================================================================

theorem provk_iff {dom_hwm dom_fhwm dom_sinks req_sink : Int}
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks)
        (h_req_sink : inFix61 req_sink) :
    os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks req_sink = true <->
      (0 <= dom_hwm /\
      dom_hwm <= 2 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 1 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      (req_sink = 8 \/ req_sink = 16) /\
      (dom_hwm = 2 -> req_sink = 8) /\
      aFxAndInt dom_sinks req_sink = req_sink) := by
  exact prov_iff h_dom_hwm h_dom_fhwm h_dom_sinks h_req_sink

theorem zonek_iff {zone cap_zones untrusted lo_dev : Int}
    (h_zone : inFix61 zone) (h_cap_zones : inFix61 cap_zones) (h_untrusted : inFix61 untrusted) (h_lo_dev :
        inFix61 lo_dev) :
    os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev = true <->
      (1 <= zone /\
      zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (untrusted = 0 \/ untrusted = 1) /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed zone) = os_net_access_os_net_zone_bit_typed
          zone /\
      (zone = 1 -> lo_dev = 1 /\ untrusted = 0) /\
      (zone = 2 -> untrusted = 0)) := by
  exact zone_ok_iff h_zone h_cap_zones h_untrusted h_lo_dev

theorem livenqk_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) :
    os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
        cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp)) := by
  exact cap_live_nq_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen
      h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp

theorem livek_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined) :
    os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen
        caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0) := by
  exact cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen h_caller_gen
      h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined

theorem quotak_iff {cur delta limit : Int}
    (h_cur : inFix61 cur) (h_delta : inFix61 delta) (h_limit : inFix61 limit) :
    os_net_access_os_net_quota_admit_typed cur delta limit = true <->
      (0 <= cur /\
      cur <= 4503599627370495 /\
      0 <= delta /\
      delta <= 4503599627370495 /\
      0 <= limit /\
      limit <= 4503599627370495 /\
      cur <= limit /\
      delta <= limit - cur) := by
  exact quota_iff h_cur h_delta h_limit

theorem chunkk_iff {cur len limit : Int}
    (h_cur : inFix61 cur) (h_len : inFix61 len) (h_limit : inFix61 limit) :
    os_net_access_os_net_chunk_admit_typed cur len limit = true <->
      (0 <= cur /\
      cur <= 4503599627370495 /\
      0 <= limit /\
      limit <= 4503599627370495 /\
      cur <= limit /\
      1 <= len /\
      len <= 65536 /\
      len <= limit - cur) := by
  exact chunk_iff h_cur h_len h_limit

theorem streamk_iff {anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner
    caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease
    quarantined : Int}
    (h_anc_alive : inFix61 anc_alive) (h_s_oneshot : inFix61 s_oneshot) (h_slot_active : inFix61 slot_active)
        (h_s_slot_ep : inFix61 s_slot_ep)
    (h_live_slot_ep : inFix61 live_slot_ep) (h_s_boot : inFix61 s_boot) (h_live_boot : inFix61 live_boot)
        (h_s_owner : inFix61 s_owner)
    (h_caller_dom : inFix61 caller_dom) (h_s_gen : inFix61 s_gen) (h_caller_gen : inFix61 caller_gen)
        (h_s_net_ep : inFix61 s_net_ep)
    (h_live_net_ep : inFix61 live_net_ep) (h_s_ifc_ep : inFix61 s_ifc_ep) (h_live_ifc_ep : inFix61
        live_ifc_ep) (h_ifc_up : inFix61 ifc_up)
    (h_conn_open : inFix61 conn_open) (h_now_ms : inFix61 now_ms) (h_s_lease : inFix61 s_lease) (h_quarantined
        : inFix61 quarantined) :
    os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
        live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
        conn_open now_ms s_lease quarantined = true <->
      (anc_alive = 1 /\
      (s_oneshot = 0 \/ s_oneshot = 1) /\
      (slot_active = 0 \/ slot_active = 1) /\
      (s_oneshot = 1 \/ slot_active = 1) /\
      1 <= s_slot_ep /\
      s_slot_ep <= 4503599627370495 /\
      s_slot_ep = live_slot_ep /\
      1 <= s_boot /\
      s_boot <= 4503599627370495 /\
      s_boot = live_boot /\
      1 <= s_owner /\
      s_owner <= 4503599627370495 /\
      s_owner = caller_dom /\
      1 <= s_gen /\
      s_gen <= 4503599627370495 /\
      s_gen = caller_gen /\
      1 <= s_net_ep /\
      s_net_ep <= 4503599627370495 /\
      s_net_ep = live_net_ep /\
      1 <= s_ifc_ep /\
      s_ifc_ep <= 4503599627370495 /\
      s_ifc_ep = live_ifc_ep /\
      ifc_up = 1 /\
      conn_open = 1 /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= s_lease /\
      s_lease <= 4503599627370495 /\
      (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
      quarantined = 0) := by
  exact stream_iff h_anc_alive h_s_oneshot h_slot_active h_s_slot_ep h_live_slot_ep h_s_boot h_live_boot h_s_owner
      h_caller_dom h_s_gen h_caller_gen h_s_net_ep h_live_net_ep h_s_ifc_ep h_live_ifc_ep h_ifc_up h_conn_open h_now_ms
      h_s_lease h_quarantined

theorem chain_iff {depth h0 h1 h2 h3 h4 h5 h6 h7 : Int}
    (h_depth : inFix61 depth) (h_h0 : inFix61 h0) (h_h1 : inFix61 h1) (h_h2 : inFix61 h2)
    (h_h3 : inFix61 h3) (h_h4 : inFix61 h4) (h_h5 : inFix61 h5) (h_h6 : inFix61 h6)
    (h_h7 : inFix61 h7) :
    os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true <->
      (depth >= 0 /\
      depth <= 8 /\
      (0 < depth -> h0 = 31) /\
      (Not (0 < depth) -> h0 = 0) /\
      (1 < depth -> h1 = 31) /\
      (Not (1 < depth) -> h1 = 0) /\
      (2 < depth -> h2 = 31) /\
      (Not (2 < depth) -> h2 = 0) /\
      (3 < depth -> h3 = 31) /\
      (Not (3 < depth) -> h3 = 0) /\
      (4 < depth -> h4 = 31) /\
      (Not (4 < depth) -> h4 = 0) /\
      (5 < depth -> h5 = 31) /\
      (Not (5 < depth) -> h5 = 0) /\
      (6 < depth -> h6 = 31) /\
      (Not (6 < depth) -> h6 = 0) /\
      (7 < depth -> h7 = 31) /\
      (Not (7 < depth) -> h7 = 0)) := by
  unfold os_net_access_os_net_chain_alive_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, hop_iff fix0 h_depth h_h0, hop_iff fix1 h_depth h_h1, hop_iff fix2 h_depth h_h2, hop_iff
      fix3 h_depth h_h3, hop_iff fix4 h_depth h_h4, hop_iff fix5 h_depth h_h5, hop_iff fix6 h_depth h_h6, hop_iff fix7
      h_depth h_h7, W h_depth, w0, w1, w2, w3, w4, w5, w6, w7, w8, w31, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem pair_iff {fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size
    max_req_bytes flow_method path_match max_redirects : Int}
    (h_fs_cap_kind : inFix61 fs_cap_kind) (h_fs_cap_flags : inFix61 fs_cap_flags) (h_fs_cid_pinned : inFix61
        fs_cid_pinned) (h_fs_req_sink : inFix61 fs_req_sink)
    (h_net_req_sink : inFix61 net_req_sink) (h_req_scheme : inFix61 req_scheme) (h_obj_size : inFix61
        obj_size) (h_max_req_bytes : inFix61 max_req_bytes)
    (h_flow_method : inFix61 flow_method) (h_path_match : inFix61 path_match) (h_max_redirects : inFix61
        max_redirects) :
    os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink
        req_scheme obj_size max_req_bytes flow_method path_match max_redirects = true <->
      (fs_cap_kind = 2 /\
      0 <= fs_cap_flags /\
      fs_cap_flags <= 7 /\
      aFxAndInt fs_cap_flags 3 = 3 /\
      fs_cid_pinned = 1 /\
      net_req_sink = 16 /\
      fs_req_sink = 16 /\
      req_scheme = 1 /\
      0 <= obj_size /\
      obj_size <= 4503599627370495 /\
      0 <= max_req_bytes /\
      max_req_bytes <= 4503599627370495 /\
      obj_size <= max_req_bytes /\
      (flow_method = 1 \/ flow_method = 2) /\
      path_match = 1 /\
      max_redirects = 0) := by
  unfold os_net_access_os_net_flow_pair_ok_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, mask_iff h_fs_cap_flags fix7, valid_ts_iff h_obj_size, valid_ts_iff h_max_req_bytes, W
      h_fs_cap_kind, W h_fs_cap_flags, W h_fs_cid_pinned, W h_fs_req_sink, W h_net_req_sink, W h_req_scheme, W
      h_obj_size, W h_max_req_bytes, W h_flow_method, W h_path_match, W h_max_redirects, w0, w1, w2, w3, w7, w16, wmax,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs,
      W_zb, and_assoc, true_or, or_true, and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false,
      and_false, or_false, false_or, false_and]

theorem resolve_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen
    cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm
    dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
    req_scheme req_port host_match host_ip needs_query conn_room : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks)
        (h_cap_kind : inFix61 cap_kind)
    (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_cap_sinks : inFix61 cap_sinks)
        (h_cap_schemes : inFix61 cap_schemes)
    (h_cap_tls : inFix61 cap_tls) (h_cap_pmin : inFix61 cap_pmin) (h_cap_pmax : inFix61 cap_pmax) (h_req_op :
        inFix61 req_op)
    (h_req_scheme : inFix61 req_scheme) (h_req_port : inFix61 req_port) (h_host_match : inFix61 host_match)
        (h_host_ip : inFix61 host_ip)
    (h_needs_query : inFix61 needs_query) (h_conn_room : inFix61 conn_room) :
    os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
        caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
        quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes
        cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query conn_room = true
        <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      (needs_query = 0 \/ needs_query = 1) /\
      0 <= dom_hwm /\
      dom_hwm <= 4 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 4 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      cap_kind = 0 /\
      1 <= cap_ops /\
      cap_ops <= 3 /\
      (req_op = 1 \/ req_op = 2) /\
      aFxAndInt cap_ops req_op = req_op /\
      0 <= cap_flags /\
      cap_flags <= 7 /\
      aFxAndInt cap_flags 2 = 0 /\
      (dom_untrusted = 0 \/ aFxAndInt cap_flags 4 = 4 /\ req_op = 1) /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme =
          32) /\
      1 <= cap_schemes /\
      cap_schemes <= 63 /\
      0 <= cap_tls /\
      cap_tls <= 3 /\
      (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
      (Ne cap_tls 0 -> aFxAndInt cap_schemes 56 = 0) /\
      aFxAndInt cap_schemes req_scheme = req_scheme /\
      (dom_untrusted = 0 \/ cap_tls >= 1) /\
      1 <= cap_pmin /\
      cap_pmin <= req_port /\
      req_port <= cap_pmax /\
      cap_pmax <= 65535 /\
      host_match = 1 /\
      (host_ip = 0 \/ host_ip = 1) /\
      ((host_ip = 0 \/ cap_tls = 0) \/ cap_tls = 3) /\
      (needs_query = 0 \/ aFxAndInt cap_sinks 16 = 16 /\ 0 <= dom_hwm /\ dom_hwm <= 2 /\ 0 <= dom_fhwm /\
          dom_fhwm <= 1 /\ 0 <= dom_sinks /\ dom_sinks <= 63 /\ Not (dom_hwm = 2) /\ aFxAndInt dom_sinks 16 =
          16) /\
      conn_room >= 1 /\
      0 <= conn_room /\
      conn_room <= 4503599627370495) := by
  unfold os_net_access_os_net_resolve_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, dite_true_iff, cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner
      h_caller_dom h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp
      h_quarantined, flag_iff h_dom_untrusted, flag_iff h_needs_query, mask_iff h_dom_hwm fix4, mask_iff h_dom_fhwm
      fix4, mask_iff h_dom_sinks fix63, ops0_iff h_cap_ops, mask_iff h_cap_flags fix7, sinks_iff h_cap_sinks,
      scheme_ok_iff h_req_scheme h_cap_schemes h_cap_tls, port_iff h_cap_pmin h_cap_pmax h_req_port, flag_iff h_host_ip,
      prov_iff h_dom_hwm h_dom_fhwm h_dom_sinks fix16, valid_ts_iff h_conn_room, W h_cap_active, W h_anc_alive, W
      h_cap_boot, W h_live_boot, W h_cap_owner, W h_caller_dom, W h_cap_gen, W h_caller_gen, W h_cap_net_ep, W
      h_live_net_ep, W h_cap_slot_ep, W h_live_slot_ep, W h_now_ms, W h_lease_exp, W h_quarantined, W h_dom_untrusted, W
      h_dom_hwm, W h_dom_fhwm, W h_dom_sinks, W h_cap_kind, W h_cap_ops, W h_cap_flags, W h_cap_sinks, W h_cap_schemes,
      W h_cap_tls, W h_cap_pmin, W h_cap_pmax, W h_req_op, W h_req_scheme, W h_req_port, W h_host_match, W h_host_ip, W
      h_needs_query, W h_conn_room, w0, w1, w2, w3, w4, w7, w8, w16, w24, w32, w56, w63, w65535, wmax, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc,
      true_or, or_true, and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false,
      or_false, false_or, false_and]

theorem dial_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
    cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
    req_port req_zone host_match host_ip lo_dev conn_room : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks)
        (h_cap_kind : inFix61 cap_kind)
    (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_cap_sinks : inFix61 cap_sinks)
        (h_cap_zones : inFix61 cap_zones)
    (h_cap_schemes : inFix61 cap_schemes) (h_cap_tls : inFix61 cap_tls) (h_cap_pmin : inFix61 cap_pmin)
        (h_cap_pmax : inFix61 cap_pmax)
    (h_req_op : inFix61 req_op) (h_req_scheme : inFix61 req_scheme) (h_req_port : inFix61 req_port)
        (h_req_zone : inFix61 req_zone)
    (h_host_match : inFix61 host_match) (h_host_ip : inFix61 host_ip) (h_lo_dev : inFix61 lo_dev) (h_conn_room
        : inFix61 conn_room) :
    os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
        cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
        dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes
        cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room =
        true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      cap_kind = 0 /\
      1 <= cap_ops /\
      cap_ops <= 3 /\
      (req_op = 1 \/ req_op = 2) /\
      aFxAndInt cap_ops req_op = req_op /\
      0 <= cap_flags /\
      cap_flags <= 7 /\
      aFxAndInt cap_flags 2 = 0 /\
      (dom_untrusted = 0 \/ aFxAndInt cap_flags 4 = 4 /\ req_op = 1) /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme =
          32) /\
      1 <= cap_schemes /\
      cap_schemes <= 63 /\
      0 <= cap_tls /\
      cap_tls <= 3 /\
      (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
      (Ne cap_tls 0 -> aFxAndInt cap_schemes 56 = 0) /\
      aFxAndInt cap_schemes req_scheme = req_scheme /\
      1 <= cap_pmin /\
      cap_pmin <= req_port /\
      req_port <= cap_pmax /\
      cap_pmax <= 65535 /\
      host_match = 1 /\
      (host_ip = 0 \/ host_ip = 1) /\
      ((host_ip = 0 \/ cap_tls = 0) \/ cap_tls = 3) /\
      1 <= req_zone /\
      req_zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) = os_net_access_os_net_zone_bit_typed
          req_zone /\
      (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
      (req_zone = 2 -> dom_untrusted = 0) /\
      ((req_scheme < 8 \/ req_zone = 1) \/ req_zone = 2) /\
      (dom_untrusted = 0 \/ req_zone = 3 /\ cap_tls >= 1) /\
      aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
          os_net_access_os_net_zone_sink_typed req_zone /\
      0 <= dom_hwm /\
      dom_hwm <= 2 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 1 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
          16) /\
      (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
      aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
          os_net_access_os_net_zone_sink_typed req_zone /\
      conn_room >= 1 /\
      0 <= conn_room /\
      conn_room <= 4503599627370495) := by
  unfold os_net_access_os_net_dial_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom
      h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined,
      flag_iff h_dom_untrusted, ops0_iff h_cap_ops, mask_iff h_cap_flags fix7, sinks_iff h_cap_sinks, scheme_ok_iff
      h_req_scheme h_cap_schemes h_cap_tls, port_iff h_cap_pmin h_cap_pmax h_req_port, flag_iff h_host_ip, zone_ok_iff
      h_req_zone h_cap_zones h_dom_untrusted h_lo_dev, prov_iff h_dom_hwm h_dom_fhwm h_dom_sinks (zs_fix _),
      valid_ts_iff h_conn_room, W h_cap_active, W h_anc_alive, W h_cap_boot, W h_live_boot, W h_cap_owner, W
      h_caller_dom, W h_cap_gen, W h_caller_gen, W h_cap_net_ep, W h_live_net_ep, W h_cap_slot_ep, W h_live_slot_ep, W
      h_now_ms, W h_lease_exp, W h_quarantined, W h_dom_untrusted, W h_dom_hwm, W h_dom_fhwm, W h_dom_sinks, W
      h_cap_kind, W h_cap_ops, W h_cap_flags, W h_cap_sinks, W h_cap_zones, W h_cap_schemes, W h_cap_tls, W h_cap_pmin,
      W h_cap_pmax, W h_req_op, W h_req_scheme, W h_req_port, W h_req_zone, W h_host_match, W h_host_ip, W h_lo_dev, W
      h_conn_room, w0, w1, w2, w3, w4, w7, w8, w16, w24, w32, w56, w63, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem flow_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
    cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
    req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size
    max_req_bytes flow_method path_match max_redirects : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks)
        (h_cap_kind : inFix61 cap_kind)
    (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_cap_sinks : inFix61 cap_sinks)
        (h_cap_zones : inFix61 cap_zones)
    (h_cap_schemes : inFix61 cap_schemes) (h_cap_tls : inFix61 cap_tls) (h_cap_pmin : inFix61 cap_pmin)
        (h_cap_pmax : inFix61 cap_pmax)
    (h_req_scheme : inFix61 req_scheme) (h_req_port : inFix61 req_port) (h_req_zone : inFix61 req_zone)
        (h_host_match : inFix61 host_match)
    (h_host_ip : inFix61 host_ip) (h_lo_dev : inFix61 lo_dev) (h_conn_room : inFix61 conn_room) (h_fs_cap_kind
        : inFix61 fs_cap_kind)
    (h_fs_cap_flags : inFix61 fs_cap_flags) (h_fs_cid_pinned : inFix61 fs_cid_pinned) (h_fs_req_sink : inFix61
        fs_req_sink) (h_obj_size : inFix61 obj_size)
    (h_max_req_bytes : inFix61 max_req_bytes) (h_flow_method : inFix61 flow_method) (h_path_match : inFix61
        path_match) (h_max_redirects : inFix61 max_redirects) :
    os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
        cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
        dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes
        cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind
        fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects =
        true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      cap_kind = 0 /\
      1 <= cap_ops /\
      cap_ops <= 3 /\
      aFxAndInt cap_ops 2 = 2 /\
      0 <= cap_flags /\
      cap_flags <= 7 /\
      aFxAndInt cap_flags 2 = 0 /\
      dom_untrusted = 0 /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme =
          32) /\
      1 <= cap_schemes /\
      cap_schemes <= 63 /\
      0 <= cap_tls /\
      cap_tls <= 3 /\
      (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
      (Ne cap_tls 0 -> aFxAndInt cap_schemes 56 = 0) /\
      aFxAndInt cap_schemes req_scheme = req_scheme /\
      1 <= cap_pmin /\
      cap_pmin <= req_port /\
      req_port <= cap_pmax /\
      cap_pmax <= 65535 /\
      host_match = 1 /\
      (host_ip = 0 \/ host_ip = 1) /\
      ((host_ip = 0 \/ cap_tls = 0) \/ cap_tls = 3) /\
      1 <= req_zone /\
      req_zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (dom_untrusted = 0 \/ dom_untrusted = 1) /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) = os_net_access_os_net_zone_bit_typed
          req_zone /\
      (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
      (req_zone = 2 -> dom_untrusted = 0) /\
      ((req_scheme < 8 \/ req_zone = 1) \/ req_zone = 2) /\
      (dom_untrusted = 0 \/ req_zone = 3 /\ cap_tls >= 1) /\
      aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
          os_net_access_os_net_zone_sink_typed req_zone /\
      0 <= dom_hwm /\
      dom_hwm <= 2 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 1 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
          16) /\
      (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
      aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
          os_net_access_os_net_zone_sink_typed req_zone /\
      conn_room >= 1 /\
      0 <= conn_room /\
      conn_room <= 4503599627370495 /\
      fs_cap_kind = 2 /\
      0 <= fs_cap_flags /\
      fs_cap_flags <= 7 /\
      aFxAndInt fs_cap_flags 3 = 3 /\
      fs_cid_pinned = 1 /\
      os_net_access_os_net_zone_sink_typed req_zone = 16 /\
      fs_req_sink = 16 /\
      req_scheme = 1 /\
      0 <= obj_size /\
      obj_size <= 4503599627370495 /\
      0 <= max_req_bytes /\
      max_req_bytes <= 4503599627370495 /\
      obj_size <= max_req_bytes /\
      (flow_method = 1 \/ flow_method = 2) /\
      path_match = 1 /\
      max_redirects = 0) := by
  unfold os_net_access_os_net_flow_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, dial_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom h_cap_gen
      h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined
      h_dom_untrusted h_dom_hwm h_dom_fhwm h_dom_sinks h_cap_kind h_cap_ops h_cap_flags h_cap_sinks h_cap_zones
      h_cap_schemes h_cap_tls h_cap_pmin h_cap_pmax fix2 h_req_scheme h_req_port h_req_zone h_host_match h_host_ip
      h_lo_dev h_conn_room, pair_iff h_fs_cap_kind h_fs_cap_flags h_fs_cid_pinned h_fs_req_sink (zs_fix _) h_req_scheme
      h_obj_size h_max_req_bytes h_flow_method h_path_match h_max_redirects, Int.reduceEq, or_true, true_or, true_and,
      and_true, w0, w1, w2, w3, w4, w7, w8, w16, w24, w32, w56, w63, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem session_iff {cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
    Int}
    (h_cap_tls : inFix61 cap_tls) (h_req_scheme : inFix61 req_scheme) (h_kex_policy : inFix61 kex_policy)
        (h_tls_ver : inFix61 tls_ver)
    (h_chain_ok : inFix61 chain_ok) (h_san_ok : inFix61 san_ok) (h_pin_ok : inFix61 pin_ok) (h_kex_hybrid :
        inFix61 kex_hybrid)
    (h_alpn_ok : inFix61 alpn_ok) (h_resumed : inFix61 resumed) :
    os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
        kex_hybrid alpn_ok resumed = true <->
      (0 <= cap_tls /\
      cap_tls <= 3 /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme =
          32) /\
      (kex_policy = 0 \/ kex_policy = 1) /\
      (chain_ok = 0 \/ chain_ok = 1) /\
      (san_ok = 0 \/ san_ok = 1) /\
      (pin_ok = 0 \/ pin_ok = 1) /\
      (kex_hybrid = 0 \/ kex_hybrid = 1) /\
      (alpn_ok = 0 \/ alpn_ok = 1) /\
      (resumed = 0 \/ resumed = 1) /\
      (cap_tls = 0 -> req_scheme >= 8 /\ tls_ver = 0 /\ kex_policy = 0) /\
      (Not (cap_tls = 0) -> req_scheme < 8 /\ tls_ver = 13 /\ resumed = 0 /\ alpn_ok = 1 /\ (kex_policy = 0 \/
          kex_hybrid = 1) /\ (cap_tls = 1 -> chain_ok = 1 /\ san_ok = 1) /\ (Not (cap_tls = 1) -> (cap_tls = 2
          -> chain_ok = 1 /\ san_ok = 1 /\ pin_ok = 1) /\ (Not (cap_tls = 2) -> pin_ok = 1)))) := by
  unfold os_net_access_os_net_session_ok_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, dite_bool_iff, mask_iff h_cap_tls fix3, bit32_iff h_req_scheme, flag_iff h_kex_policy,
      flag_iff h_chain_ok, flag_iff h_san_ok, flag_iff h_pin_ok, flag_iff h_kex_hybrid, flag_iff h_alpn_ok, flag_iff
      h_resumed, W h_cap_tls, W h_req_scheme, W h_kex_policy, W h_tls_ver, W h_chain_ok, W h_san_ok, W h_pin_ok, W
      h_kex_hybrid, W h_alpn_ok, W h_resumed, w0, w1, w2, w3, w4, w8, w13, w16, w32, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem tx_iff {anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
    s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
    dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int}
    (h_anc_alive : inFix61 anc_alive) (h_s_oneshot : inFix61 s_oneshot) (h_slot_active : inFix61 slot_active)
        (h_s_slot_ep : inFix61 s_slot_ep)
    (h_live_slot_ep : inFix61 live_slot_ep) (h_s_boot : inFix61 s_boot) (h_live_boot : inFix61 live_boot)
        (h_s_owner : inFix61 s_owner)
    (h_caller_dom : inFix61 caller_dom) (h_s_gen : inFix61 s_gen) (h_caller_gen : inFix61 caller_gen)
        (h_s_net_ep : inFix61 s_net_ep)
    (h_live_net_ep : inFix61 live_net_ep) (h_s_ifc_ep : inFix61 s_ifc_ep) (h_live_ifc_ep : inFix61
        live_ifc_ep) (h_ifc_up : inFix61 ifc_up)
    (h_conn_open : inFix61 conn_open) (h_now_ms : inFix61 now_ms) (h_s_lease : inFix61 s_lease) (h_quarantined
        : inFix61 quarantined)
    (h_dom_hwm : inFix61 dom_hwm) (h_dom_fhwm : inFix61 dom_fhwm) (h_dom_sinks : inFix61 dom_sinks) (h_s_sink
        : inFix61 s_sink)
    (h_bytes_sent : inFix61 bytes_sent) (h_chunk_len : inFix61 chunk_len) (h_max_bytes : inFix61 max_bytes) :
    os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
        live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
        conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes
        = true <->
      (anc_alive = 1 /\
      (s_oneshot = 0 \/ s_oneshot = 1) /\
      (slot_active = 0 \/ slot_active = 1) /\
      (s_oneshot = 1 \/ slot_active = 1) /\
      1 <= s_slot_ep /\
      s_slot_ep <= 4503599627370495 /\
      s_slot_ep = live_slot_ep /\
      1 <= s_boot /\
      s_boot <= 4503599627370495 /\
      s_boot = live_boot /\
      1 <= s_owner /\
      s_owner <= 4503599627370495 /\
      s_owner = caller_dom /\
      1 <= s_gen /\
      s_gen <= 4503599627370495 /\
      s_gen = caller_gen /\
      1 <= s_net_ep /\
      s_net_ep <= 4503599627370495 /\
      s_net_ep = live_net_ep /\
      1 <= s_ifc_ep /\
      s_ifc_ep <= 4503599627370495 /\
      s_ifc_ep = live_ifc_ep /\
      ifc_up = 1 /\
      conn_open = 1 /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= s_lease /\
      s_lease <= 4503599627370495 /\
      (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
      quarantined = 0 /\
      0 <= dom_hwm /\
      dom_hwm <= 2 /\
      0 <= dom_fhwm /\
      dom_fhwm <= 1 /\
      0 <= dom_sinks /\
      dom_sinks <= 63 /\
      (s_sink = 8 \/ s_sink = 16) /\
      (dom_hwm = 2 -> s_sink = 8) /\
      aFxAndInt dom_sinks s_sink = s_sink /\
      0 <= bytes_sent /\
      bytes_sent <= 4503599627370495 /\
      0 <= max_bytes /\
      max_bytes <= 4503599627370495 /\
      bytes_sent <= max_bytes /\
      1 <= chunk_len /\
      chunk_len <= 65536 /\
      chunk_len <= max_bytes - bytes_sent) := by
  unfold os_net_access_os_net_tx_chunk_ok_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, stream_iff h_anc_alive h_s_oneshot h_slot_active h_s_slot_ep h_live_slot_ep h_s_boot
      h_live_boot h_s_owner h_caller_dom h_s_gen h_caller_gen h_s_net_ep h_live_net_ep h_s_ifc_ep h_live_ifc_ep h_ifc_up
      h_conn_open h_now_ms h_s_lease h_quarantined, prov_iff h_dom_hwm h_dom_fhwm h_dom_sinks h_s_sink, chunk_iff
      h_bytes_sent h_chunk_len h_max_bytes, w0, w1, w2, w8, w16, w63, w65536, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem rx_iff {anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
    s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
    in_cls in_sinks bytes_recv chunk_len max_bytes : Int}
    (h_anc_alive : inFix61 anc_alive) (h_s_oneshot : inFix61 s_oneshot) (h_slot_active : inFix61 slot_active)
        (h_s_slot_ep : inFix61 s_slot_ep)
    (h_live_slot_ep : inFix61 live_slot_ep) (h_s_boot : inFix61 s_boot) (h_live_boot : inFix61 live_boot)
        (h_s_owner : inFix61 s_owner)
    (h_caller_dom : inFix61 caller_dom) (h_s_gen : inFix61 s_gen) (h_caller_gen : inFix61 caller_gen)
        (h_s_net_ep : inFix61 s_net_ep)
    (h_live_net_ep : inFix61 live_net_ep) (h_s_ifc_ep : inFix61 s_ifc_ep) (h_live_ifc_ep : inFix61
        live_ifc_ep) (h_ifc_up : inFix61 ifc_up)
    (h_conn_open : inFix61 conn_open) (h_now_ms : inFix61 now_ms) (h_s_lease : inFix61 s_lease) (h_quarantined
        : inFix61 quarantined)
    (h_in_cls : inFix61 in_cls) (h_in_sinks : inFix61 in_sinks) (h_bytes_recv : inFix61 bytes_recv)
        (h_chunk_len : inFix61 chunk_len)
    (h_max_bytes : inFix61 max_bytes) :
    os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
        live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
        conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true <->
      (anc_alive = 1 /\
      (s_oneshot = 0 \/ s_oneshot = 1) /\
      (slot_active = 0 \/ slot_active = 1) /\
      (s_oneshot = 1 \/ slot_active = 1) /\
      1 <= s_slot_ep /\
      s_slot_ep <= 4503599627370495 /\
      s_slot_ep = live_slot_ep /\
      1 <= s_boot /\
      s_boot <= 4503599627370495 /\
      s_boot = live_boot /\
      1 <= s_owner /\
      s_owner <= 4503599627370495 /\
      s_owner = caller_dom /\
      1 <= s_gen /\
      s_gen <= 4503599627370495 /\
      s_gen = caller_gen /\
      1 <= s_net_ep /\
      s_net_ep <= 4503599627370495 /\
      s_net_ep = live_net_ep /\
      1 <= s_ifc_ep /\
      s_ifc_ep <= 4503599627370495 /\
      s_ifc_ep = live_ifc_ep /\
      ifc_up = 1 /\
      conn_open = 1 /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= s_lease /\
      s_lease <= 4503599627370495 /\
      (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
      quarantined = 0 /\
      0 <= in_cls /\
      in_cls <= 3 /\
      0 <= in_sinks /\
      in_sinks <= 63 /\
      0 <= bytes_recv /\
      bytes_recv <= 4503599627370495 /\
      0 <= max_bytes /\
      max_bytes <= 4503599627370495 /\
      bytes_recv <= max_bytes /\
      1 <= chunk_len /\
      chunk_len <= 65536 /\
      chunk_len <= max_bytes - bytes_recv) := by
  unfold os_net_access_os_net_rx_chunk_ok_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, stream_iff h_anc_alive h_s_oneshot h_slot_active h_s_slot_ep h_live_slot_ep h_s_boot
      h_live_boot h_s_owner h_caller_dom h_s_gen h_caller_gen h_s_net_ep h_live_net_ep h_s_ifc_ep h_live_ifc_ep h_ifc_up
      h_conn_open h_now_ms h_s_lease h_quarantined, mask_iff h_in_cls fix3, mask_iff h_in_sinks fix63, chunk_iff
      h_bytes_recv h_chunk_len h_max_bytes, w0, w1, w3, w63, w65536, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]

theorem listen_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
    cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
    listen_room : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags)
        (h_cap_sinks : inFix61 cap_sinks)
    (h_cap_zones : inFix61 cap_zones) (h_cap_schemes : inFix61 cap_schemes) (h_cap_tls : inFix61 cap_tls)
        (h_cap_pmin : inFix61 cap_pmin)
    (h_cap_pmax : inFix61 cap_pmax) (h_req_op : inFix61 req_op) (h_req_scheme : inFix61 req_scheme)
        (h_req_port : inFix61 req_port)
    (h_bind_zone : inFix61 bind_zone) (h_lo_dev : inFix61 lo_dev) (h_listen_room : inFix61 listen_room) :
    os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
        caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
        quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin
        cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      dom_untrusted = 0 /\
      cap_kind = 1 /\
      (cap_ops = 4 \/ cap_ops = 12) /\
      req_op = 4 /\
      cap_flags = 0 /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      cap_tls = 0 /\
      (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme =
          32) /\
      1 <= cap_schemes /\
      cap_schemes <= 63 /\
      0 <= cap_tls /\
      cap_tls <= 3 /\
      (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
      (Ne cap_tls 0 -> aFxAndInt cap_schemes 56 = 0) /\
      aFxAndInt cap_schemes req_scheme = req_scheme /\
      1 <= cap_pmin /\
      cap_pmin <= req_port /\
      req_port <= cap_pmax /\
      cap_pmax <= 65535 /\
      1 <= bind_zone /\
      bind_zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
          os_net_access_os_net_zone_bit_typed bind_zone /\
      (bind_zone = 1 -> lo_dev = 1) /\
      (bind_zone = 1 \/ bind_zone = 2) /\
      aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
          os_net_access_os_net_zone_sink_typed bind_zone /\
      listen_room >= 1 /\
      0 <= listen_room /\
      listen_room <= 4503599627370495) := by
  unfold os_net_access_os_net_listen_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom
      h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined,
      ops1_iff h_cap_ops, sinks_iff h_cap_sinks, scheme_ok_iff h_req_scheme h_cap_schemes h_cap_tls, port_iff h_cap_pmin
      h_cap_pmax h_req_port, zone_ok_iff h_bind_zone h_cap_zones fix0 h_lo_dev, valid_ts_iff h_listen_room, W
      h_cap_active, W h_anc_alive, W h_cap_boot, W h_live_boot, W h_cap_owner, W h_caller_dom, W h_cap_gen, W
      h_caller_gen, W h_cap_net_ep, W h_live_net_ep, W h_cap_slot_ep, W h_live_slot_ep, W h_now_ms, W h_lease_exp, W
      h_quarantined, W h_dom_untrusted, W h_cap_kind, W h_cap_ops, W h_cap_flags, W h_cap_sinks, W h_cap_zones, W
      h_cap_schemes, W h_cap_tls, W h_cap_pmin, W h_cap_pmax, W h_req_op, W h_req_scheme, W h_req_port, W h_bind_zone, W
      h_lo_dev, W h_listen_room, w0, w1, w2, w3, w4, w7, w8, w12, w16, w24, w32, w56, w63, w65535, wmax,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs,
      W_zb, and_assoc, true_or, or_true, and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false,
      and_false, or_false, false_or, false_and]

theorem accept_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
    cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags)
        (h_cap_sinks : inFix61 cap_sinks)
    (h_cap_zones : inFix61 cap_zones) (h_lsn_open : inFix61 lsn_open) (h_peer_zone : inFix61 peer_zone)
        (h_lo_dev : inFix61 lo_dev)
    (h_conn_room : inFix61 conn_room) :
    os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
        caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
        quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
        conn_room = true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      quarantined = 0 /\
      dom_untrusted = 0 /\
      cap_kind = 1 /\
      cap_ops = 12 /\
      cap_flags = 0 /\
      lsn_open = 1 /\
      (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) /\
      1 <= peer_zone /\
      peer_zone <= 3 /\
      0 <= cap_zones /\
      cap_zones <= 7 /\
      (lo_dev = 0 \/ lo_dev = 1) /\
      aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
          os_net_access_os_net_zone_bit_typed peer_zone /\
      (peer_zone = 1 -> lo_dev = 1) /\
      (peer_zone = 1 \/ peer_zone = 2) /\
      aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
          os_net_access_os_net_zone_sink_typed peer_zone /\
      conn_room >= 1 /\
      0 <= conn_room /\
      conn_room <= 4503599627370495) := by
  unfold os_net_access_os_net_accept_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom
      h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp h_quarantined,
      sinks_iff h_cap_sinks, zone_ok_iff h_peer_zone h_cap_zones fix0 h_lo_dev, valid_ts_iff h_conn_room, W
      h_cap_active, W h_anc_alive, W h_cap_boot, W h_live_boot, W h_cap_owner, W h_caller_dom, W h_cap_gen, W
      h_caller_gen, W h_cap_net_ep, W h_live_net_ep, W h_cap_slot_ep, W h_live_slot_ep, W h_now_ms, W h_lease_exp, W
      h_quarantined, W h_dom_untrusted, W h_cap_kind, W h_cap_ops, W h_cap_flags, W h_cap_sinks, W h_cap_zones, W
      h_lsn_open, W h_peer_zone, W h_lo_dev, W h_conn_room, w0, w1, w2, w3, w7, w8, w12, w16, w24, wmax,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs,
      W_zb, and_assoc, true_or, or_true, and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false,
      and_false, or_false, false_or, false_and]

theorem derive_iff {p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep
    live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
    p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
    c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
    host_narrow_ok c_host_exact : Int}
    (h_p_active : inFix61 p_active) (h_anc_alive : inFix61 anc_alive) (h_p_boot : inFix61 p_boot) (h_live_boot
        : inFix61 live_boot)
    (h_p_owner : inFix61 p_owner) (h_caller_dom : inFix61 caller_dom) (h_p_gen : inFix61 p_gen) (h_caller_gen
        : inFix61 caller_gen)
    (h_p_net_ep : inFix61 p_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_p_slot_ep : inFix61 p_slot_ep)
        (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_p_lease : inFix61 p_lease) (h_quarantined : inFix61 quarantined)
        (h_target_untrusted : inFix61 target_untrusted)
    (h_target_net_ok : inFix61 target_net_ok) (h_target_slots : inFix61 target_slots) (h_p_depth : inFix61
        p_depth) (h_p_kind : inFix61 p_kind)
    (h_p_ops : inFix61 p_ops) (h_c_ops : inFix61 c_ops) (h_p_sinks : inFix61 p_sinks) (h_c_sinks : inFix61
        c_sinks)
    (h_p_zones : inFix61 p_zones) (h_c_zones : inFix61 c_zones) (h_p_schemes : inFix61 p_schemes) (h_c_schemes
        : inFix61 c_schemes)
    (h_p_tls : inFix61 p_tls) (h_p_meta : inFix61 p_meta) (h_c_meta : inFix61 c_meta) (h_p_flags : inFix61
        p_flags)
    (h_c_flags : inFix61 c_flags) (h_p_pmin : inFix61 p_pmin) (h_p_pmax : inFix61 p_pmax) (h_c_pmin : inFix61
        c_pmin)
    (h_c_pmax : inFix61 c_pmax) (h_p_conns : inFix61 p_conns) (h_c_conns : inFix61 c_conns) (h_p_redir :
        inFix61 p_redir)
    (h_c_redir : inFix61 c_redir) (h_p_req : inFix61 p_req) (h_c_req : inFix61 c_req) (h_p_resp : inFix61
        p_resp)
    (h_c_resp : inFix61 c_resp) (h_c_lease : inFix61 c_lease) (h_host_narrow_ok : inFix61 host_narrow_ok)
        (h_c_host_exact : inFix61 c_host_exact) :
    os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
        p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
        target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones
        p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns
        p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true <->
      (p_active = 1 /\
      anc_alive = 1 /\
      1 <= p_boot /\
      p_boot <= 4503599627370495 /\
      p_boot = live_boot /\
      1 <= p_owner /\
      p_owner <= 4503599627370495 /\
      p_owner = caller_dom /\
      1 <= p_gen /\
      p_gen <= 4503599627370495 /\
      p_gen = caller_gen /\
      1 <= p_net_ep /\
      p_net_ep <= 4503599627370495 /\
      p_net_ep = live_net_ep /\
      1 <= p_slot_ep /\
      p_slot_ep <= 4503599627370495 /\
      p_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= p_lease /\
      p_lease <= 4503599627370495 /\
      (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
      quarantined = 0 /\
      now_ms >= 1 /\
      (target_untrusted = 0 \/ target_untrusted = 1) /\
      target_net_ok = 1 /\
      target_slots >= 0 /\
      target_slots < 128 /\
      p_depth >= 0 /\
      p_depth < 8 /\
      p_kind = 0 /\
      1 <= p_ops /\
      p_ops <= 3 /\
      1 <= c_ops /\
      c_ops <= 3 /\
      aFxAndInt c_ops p_ops = c_ops /\
      0 <= p_meta /\
      p_meta <= 3 /\
      aFxAndInt p_meta 1 = 1 /\
      0 <= c_meta /\
      c_meta <= 3 /\
      aFxAndInt c_meta p_meta = c_meta /\
      0 <= p_flags /\
      p_flags <= 7 /\
      aFxAndInt p_flags 3 = 0 /\
      0 <= c_flags /\
      c_flags <= 7 /\
      aFxAndInt c_flags 2 = 0 /\
      (aFxAndInt p_flags 4 = 0 \/ aFxAndInt c_flags 4 = 4) /\
      (aFxAndInt c_flags 1 = 0 \/ c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns = 1
          /\ c_redir = 0) /\
      (p_sinks = 8 \/ p_sinks = 16 \/ p_sinks = 24) /\
      (c_sinks = 8 \/ c_sinks = 16 \/ c_sinks = 24) /\
      aFxAndInt c_sinks p_sinks = c_sinks /\
      0 <= p_zones /\
      p_zones <= 7 /\
      c_zones >= 1 /\
      c_zones <= 7 /\
      aFxAndInt c_zones p_zones = c_zones /\
      1 <= p_schemes /\
      p_schemes <= 63 /\
      0 <= p_tls /\
      p_tls <= 3 /\
      (p_tls = 0 -> aFxAndInt p_schemes 7 = 0) /\
      (Ne p_tls 0 -> aFxAndInt p_schemes 56 = 0) /\
      1 <= c_schemes /\
      c_schemes <= 63 /\
      0 <= p_tls /\
      p_tls <= 3 /\
      (p_tls = 0 -> aFxAndInt c_schemes 7 = 0) /\
      (Ne p_tls 0 -> aFxAndInt c_schemes 56 = 0) /\
      aFxAndInt c_schemes p_schemes = c_schemes /\
      p_pmin >= 1 /\
      p_pmin <= c_pmin /\
      c_pmin <= c_pmax /\
      c_pmax <= p_pmax /\
      p_pmax <= 65535 /\
      c_conns >= 1 /\
      c_conns <= p_conns /\
      p_conns <= 65535 /\
      c_redir >= 0 /\
      c_redir <= p_redir /\
      p_redir <= 5 /\
      c_req >= 0 /\
      c_req <= p_req /\
      0 <= p_req /\
      p_req <= 4503599627370495 /\
      c_resp >= 0 /\
      c_resp <= p_resp /\
      0 <= p_resp /\
      p_resp <= 4503599627370495 /\
      0 <= c_lease /\
      c_lease <= 4503599627370495 /\
      (p_lease = 0 \/ c_lease >= 1 /\ c_lease <= p_lease) /\
      (c_lease = 0 \/ now_ms <= c_lease) /\
      host_narrow_ok = 1 /\
      (c_host_exact = 0 \/ c_host_exact = 1) /\
      (target_untrusted = 0 \/ aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks =
          16 /\ p_tls >= 1 /\ c_host_exact = 1)) := by
  unfold os_net_access_os_net_derive_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_iff h_p_active h_anc_alive h_p_boot h_live_boot h_p_owner h_caller_dom h_p_gen
      h_caller_gen h_p_net_ep h_live_net_ep h_p_slot_ep h_live_slot_ep h_now_ms h_p_lease h_quarantined, flag_iff
      h_target_untrusted, ops0_iff h_p_ops, ops0_iff h_c_ops, mask_iff h_p_meta fix3, mask_iff h_c_meta fix3, mask_iff
      h_p_flags fix7, mask_iff h_c_flags fix7, sinks_iff h_p_sinks, sinks_iff h_c_sinks, mask_iff h_p_zones fix7,
      cap_scheme_iff h_p_schemes h_p_tls, cap_scheme_iff h_c_schemes h_p_tls, valid_ts_iff h_p_req, valid_ts_iff
      h_p_resp, valid_ts_iff h_c_lease, flag_iff h_c_host_exact, W h_p_active, W h_anc_alive, W h_p_boot, W h_live_boot,
      W h_p_owner, W h_caller_dom, W h_p_gen, W h_caller_gen, W h_p_net_ep, W h_live_net_ep, W h_p_slot_ep, W
      h_live_slot_ep, W h_now_ms, W h_p_lease, W h_quarantined, W h_target_untrusted, W h_target_net_ok, W
      h_target_slots, W h_p_depth, W h_p_kind, W h_p_ops, W h_c_ops, W h_p_sinks, W h_c_sinks, W h_p_zones, W h_c_zones,
      W h_p_schemes, W h_c_schemes, W h_p_tls, W h_p_meta, W h_c_meta, W h_p_flags, W h_c_flags, W h_p_pmin, W h_p_pmax,
      W h_c_pmin, W h_c_pmax, W h_p_conns, W h_c_conns, W h_p_redir, W h_c_redir, W h_p_req, W h_c_req, W h_p_resp, W
      h_c_resp, W h_c_lease, W h_host_narrow_ok, W h_c_host_exact, w0, w1, w2, w3, w4, w5, w7, w8, w16, w24, w56, w63,
      w128, w65535, wmax, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true, and_true, true_and, implies_true,
      Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or, false_and]

theorem revoke_iff {caller_dom caller_live slot_owner anc_revoker : Int}
    (h_caller_dom : inFix61 caller_dom) (h_caller_live : inFix61 caller_live) (h_slot_owner : inFix61
        slot_owner) (h_anc_revoker : inFix61 anc_revoker) :
    os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker = true <->
      (1 <= caller_dom /\
      caller_dom <= 4503599627370495 /\
      caller_live = 1 /\
      1 <= slot_owner /\
      slot_owner <= 4503599627370495 /\
      (anc_revoker = 0 \/ anc_revoker = 1) /\
      (((caller_dom = slot_owner \/ anc_revoker = 1) \/ caller_dom = 1) \/ caller_dom = 2)) := by
  unfold os_net_access_os_net_revoke_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, valid_id_iff h_caller_dom, valid_id_iff h_slot_owner, flag_iff h_anc_revoker, W
      h_caller_dom, W h_caller_live, W h_slot_owner, W h_anc_revoker, w0, w1, w2, wmax, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc,
      true_or, or_true, and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false,
      or_false, false_or, false_and]

theorem admin_iff {cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
    live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
    req_op reset_op : Int}
    (h_cap_active : inFix61 cap_active) (h_anc_alive : inFix61 anc_alive) (h_cap_boot : inFix61 cap_boot)
        (h_live_boot : inFix61 live_boot)
    (h_cap_owner : inFix61 cap_owner) (h_caller_dom : inFix61 caller_dom) (h_cap_gen : inFix61 cap_gen)
        (h_caller_gen : inFix61 caller_gen)
    (h_cap_net_ep : inFix61 cap_net_ep) (h_live_net_ep : inFix61 live_net_ep) (h_cap_slot_ep : inFix61
        cap_slot_ep) (h_live_slot_ep : inFix61 live_slot_ep)
    (h_now_ms : inFix61 now_ms) (h_lease_exp : inFix61 lease_exp) (h_quarantined : inFix61 quarantined)
        (h_dom_untrusted : inFix61 dom_untrusted)
    (h_cap_kind : inFix61 cap_kind) (h_cap_ops : inFix61 cap_ops) (h_cap_flags : inFix61 cap_flags) (h_req_op
        : inFix61 req_op)
    (h_reset_op : inFix61 reset_op) :
    os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner caller_dom
        cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined
        dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true <->
      (cap_active = 1 /\
      anc_alive = 1 /\
      1 <= cap_boot /\
      cap_boot <= 4503599627370495 /\
      cap_boot = live_boot /\
      1 <= cap_owner /\
      cap_owner <= 4503599627370495 /\
      cap_owner = caller_dom /\
      1 <= cap_gen /\
      cap_gen <= 4503599627370495 /\
      cap_gen = caller_gen /\
      1 <= cap_net_ep /\
      cap_net_ep <= 4503599627370495 /\
      cap_net_ep = live_net_ep /\
      1 <= cap_slot_ep /\
      cap_slot_ep <= 4503599627370495 /\
      cap_slot_ep = live_slot_ep /\
      0 <= now_ms /\
      now_ms <= 4503599627370495 /\
      0 <= lease_exp /\
      lease_exp <= 4503599627370495 /\
      (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
      (quarantined = 0 \/ quarantined = 1) /\
      (reset_op = 0 \/ reset_op = 1) /\
      (quarantined = 0 \/ reset_op = 1) /\
      dom_untrusted = 0 /\
      (caller_dom = 1 \/ caller_dom = 2) /\
      cap_kind = 2 /\
      cap_ops = 16 /\
      req_op = 16 /\
      cap_flags = 0) := by
  unfold os_net_access_os_net_admin_allowed_core_typed; simp only [dite_false_iff, dite_true_iff]
  simp only [dite_false_iff, cap_live_nq_iff h_cap_active h_anc_alive h_cap_boot h_live_boot h_cap_owner h_caller_dom
      h_cap_gen h_caller_gen h_cap_net_ep h_live_net_ep h_cap_slot_ep h_live_slot_ep h_now_ms h_lease_exp, flag_iff
      h_quarantined, flag_iff h_reset_op, ops2_iff h_cap_ops, W h_cap_active, W h_anc_alive, W h_cap_boot, W
      h_live_boot, W h_cap_owner, W h_caller_dom, W h_cap_gen, W h_caller_gen, W h_cap_net_ep, W h_live_net_ep, W
      h_cap_slot_ep, W h_live_slot_ep, W h_now_ms, W h_lease_exp, W h_quarantined, W h_dom_untrusted, W h_cap_kind, W
      h_cap_ops, W h_cap_flags, W h_req_op, W h_reset_op, w0, w1, w2, w16, wmax, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, W_and, W_zs, W_zb, and_assoc, true_or, or_true,
      and_true, true_and, implies_true, Int.reduceEq, not_false_eq_true, imp_false, and_false, or_false, false_or,
      false_and]


-- ===========================================================================
-- 5. Classifier and redirect normal forms, and ZoneSpec (Appendix A.4a transcribed by hand)
-- ===========================================================================

theorem bite {p : Prop} [Decidable p] (t : Bool) : (if p then t else false) = (decide p && t) := by
  by_cases h : p <;> simp [h]


theorem zone_v4_nf (a b c d : Int) (ha : inFix61 a) (hb : inFix61 b) (hc : inFix61 c) (hd : inFix61 d) :
    os_net_access_os_net_zone_v4_typed a b c d =
      if 0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255 then
        (if a = 0 \/ a = 100 /\ b = 100 /\ c = 100 /\ d = 200 \/ a = 168 /\ b = 63 /\ c = 129 /\ d = 16 \/
            a = 169 /\ b = 254 \/ a = 192 /\ b = 0 /\ c = 0 \/ a = 192 /\ b = 0 /\ c = 2 \/ a = 192 /\ b = 31
                /\ c = 196 \/
            a = 192 /\ b = 52 /\ c = 193 \/ a = 192 /\ b = 88 /\ c = 99 \/ a = 192 /\ b = 175 /\ c = 48 \/
            a = 198 /\ 18 <= b /\ b <= 19 \/ a = 198 /\ b = 51 /\ c = 100 \/ a = 203 /\ b = 0 /\ c = 113 \/
                224 <= a then 0
         else if a = 127 then 1
         else if a = 10 \/ a = 100 /\ 64 <= b /\ b <= 127 \/ a = 172 /\ 16 <= b /\ b <= 31 \/ a = 192 /\ b =
             168 then 2
         else 3)
      else 0 := by
  unfold os_net_access_os_net_zone_v4_typed os_net_access_os_net_v4_deny_p_typed; simp only [dite_eq_ite]
  simp only [os_net_access_os_net_octet_p_typed, os_net_access_os_net_v4_lan_p_typed, W ha, W hb, W hc, W hd, w0, w255,
      w100, w200, w168, w63, w129, w16, w169, w254, w192, w2, w31, w196, w52, w193, w88, w99, w175, w48, w198, w18, w19,
      w51, w203, w113, w224, w127, w10, w64, w172, bite, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, ite_not, or_assoc, and_assoc, ge_iff_le]


theorem zone_v4_fix (a b c d : Int) : inFix61 (os_net_access_os_net_zone_v4_typed a b c d) := by
  unfold os_net_access_os_net_zone_v4_typed; repeat' split
  all_goals (unfold inFix61; omega)


theorem zone_v6_nf (h0 h1 h2 h3 h4 h5 h6 h7 : Int) (g0 : inFix61 h0) (g1 : inFix61 h1) (g2 : inFix61 h2) (g3 :
    inFix61 h3)
    (g4 : inFix61 h4) (g5 : inFix61 h5) (g6 : inFix61 h6) (g7 : inFix61 h7) :
    os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
      if 0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <= 65535
          /\
         0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535
             then
        (if h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 then (if h6 = 0 /\ h7 = 1 then 1 else 0)
         else if h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 65535 then
           os_net_access_os_net_zone_v4_typed (aFxShrInt h6 8) (aFxAndInt h6 255) (aFxShrInt h7 8) (aFxAndInt
               h7 255)
         else if h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 then
           (if os_net_access_os_net_zone_v4_typed (aFxShrInt h6 8) (aFxAndInt h6 255) (aFxShrInt h7 8)
               (aFxAndInt h7 255) = 3
            then 3 else 0)
         else if (h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0
             /\ h6 = 0 /\
             h7 = 596 then 0
         else if 64512 <= h0 /\ h0 <= 65023 then 2
         else if 8192 <= h0 /\ h0 <= 16383 /\
             Not (h0 = 8193 /\ h1 < 512 \/ h0 = 8193 /\ h1 = 3512 \/ h0 = 8194 \/ h0 = 16383 /\ h1 < 4096)
                 then 3
         else 0)
      else 0 := by
  unfold os_net_access_os_net_zone_v6_typed os_net_access_os_net_v6_imds_p_typed; simp only [dite_eq_ite]
  simp only [os_net_access_os_net_hextet_p_typed, os_net_access_os_net_v6_zero80_p_typed,
      os_net_access_os_net_v6_gua_deny_p_typed, W g0, W g1, W g2, W g3, W g4, W g5, W g6, W g7, W (zone_v4_fix _ _ _ _),
      w0, w1, w3, w100, w596, w206, w3778, w64768, w64800, w65435, w65535, w64512, w65023, w8192, w16383, w8193, w8194,
      w512, w3512, w4096, w2, bite, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, ite_not, or_assoc, and_assoc, ge_iff_le]

namespace ZoneSpec

/-- True iff the first `len` bits of `addr` equal those of `net`; both are lists of `w`-bit fields,
    most significant field first (8 for IPv4 octets, 16 for IPv6 hextets). -/
def pfx (w : Nat) : List Int -> List Int -> Nat -> Bool
  | _, _, 0 => true
  | x :: xs, p :: ps, n + 1 =>
      if w <= n + 1 then (x == p) && pfx w xs ps (n + 1 - w)
      else x / 2 ^ (w - (n + 1)) == p / 2 ^ (w - (n + 1))
  | _, _, _ => false

/-- Every field of `xs` lies in `0..hi`. -/
def inRange (hi : Int) (xs : List Int) : Bool := xs.all (fun x => decide (0 <= x /\ x <= hi))

/-- First-match evaluation of an ordered prefix table: the first row whose prefix matches decides. -/
def firstMatch (w : Nat) (addr : List Int) : List (Prod (List Int) (Prod Nat Int)) -> Int -> Int
  | [], dflt => dflt
  | (net, len, z) :: rows, dflt => if pfx w addr net len then z else firstMatch w addr rows dflt

/-- Appendix A.4a IPv4 rows in table order (zone 0 DENY, 1 LOOPBACK, 2 LAN); everything else is PUBLIC (3). -/
def v4Rows : List (Prod (List Int) (Prod Nat Int)) :=
  [([0, 0, 0, 0], 8, 0),
   ([100, 100, 100, 200], 32, 0),
   ([168, 63, 129, 16], 32, 0),
   ([169, 254, 0, 0], 16, 0),
   ([192, 0, 0, 0], 24, 0),
   ([192, 0, 2, 0], 24, 0), ([198, 51, 100, 0], 24, 0), ([203, 0, 113, 0], 24, 0),
   ([192, 31, 196, 0], 24, 0), ([192, 175, 48, 0], 24, 0),
   ([192, 52, 193, 0], 24, 0),
   ([192, 88, 99, 0], 24, 0),
   ([198, 18, 0, 0], 15, 0),
   ([224, 0, 0, 0], 4, 0), ([240, 0, 0, 0], 4, 0),
   ([127, 0, 0, 0], 8, 1),
   ([10, 0, 0, 0], 8, 2), ([172, 16, 0, 0], 12, 2), ([192, 168, 0, 0], 16, 2),
   ([100, 64, 0, 0], 10, 2)]

/-- Zone of an IPv4 address by Appendix A.4a: malformed octets are DENY, then first match, else PUBLIC. -/
def v4 (a b c d : Int) : Int :=
  if inRange 255 [a, b, c, d] then firstMatch 8 [a, b, c, d] v4Rows 3 else 0

end ZoneSpec


theorem ite_ite_same {p q : Prop} [Decidable p] [Decidable q] {A : Type} (x y : A) :
    (if p then x else if q then x else y) = (if p \/ q then x else y) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]


theorem shr8 {h : Int} (h0 : 0 <= h) (h1 : h <= 65535) : aFxShrInt h 8 = h / 256 := by
  have hf : inFix61 h := by unfold inFix61; omega
  have hq : inFix61 (h / 256) := by unfold inFix61; omega
  unfold aFxShrInt; simp only [w8, W hf]; have e : (Int.emod 8 64).toNat = 8 := by decide
  rw [e, Int.fdiv_eq_ediv_of_nonneg h (by decide)]; exact W hq

theorem and255 {h : Int} (h0 : 0 <= h) (h1 : h <= 65535) : aFxAndInt h 255 = h % 256 := by
  have hq : inFix61 (h % 256) := by unfold inFix61; omega
  have e := nat_of h0
  have em : Int.emod h aFxModVal = ((h.toNat : Nat) : Int) := by
    rw [e]; exact Int.emod_eq_of_lt h0 (by unfold aFxModVal; omega)
  unfold aFxAndInt; have e255 : (Int.emod 255 aFxModVal).toNat = 2 ^ 8 - 1 := by decide
  rw [em, e255, Nat.and_two_pow_sub_one_eq_mod, Int.toNat_natCast, Int.ofNat_eq_natCast, Int.natCast_emod, e]
  exact W hq

namespace ZoneSpec

/-- Zone of the IPv4 address carried in the low 32 bits (hextets 6 and 7) of an IPv6 address. -/
def emb (h6 h7 : Int) : Int := v4 (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256)

/-- First-match evaluation of the IPv6 table; each row's zone may depend on the embedded IPv4 hextets. -/
def firstMatch6 (addr : List Int) (h6 h7 : Int) : List (Prod (List Int) (Prod Nat (Int -> Int -> Int))) -> Int
  | [] => 0
  | (net, len, z) :: rows => if pfx 16 addr net len then z h6 h7 else firstMatch6 addr h6 h7 rows

/-- Appendix A.4a IPv6 rows in table order; an address matching no row is DENY (0). -/
def v6Rows : List (Prod (List Int) (Prod Nat (Int -> Int -> Int))) :=
  [([0, 0, 0, 0, 0, 0, 0, 1], 128, fun _ _ => 1),
   ([0, 0, 0, 0, 0, 0, 0, 0], 96, fun _ _ => 0),
   ([0, 0, 0, 0, 0, 65535, 0, 0], 96, emb),
   ([100, 65435, 0, 0, 0, 0, 0, 0], 96, fun h6 h7 => if emb h6 h7 = 3 then 3 else 0),
   ([64768, 3778, 0, 0, 0, 0, 0, 596], 128, fun _ _ => 0),
   ([64800, 206, 0, 0, 0, 0, 0, 596], 128, fun _ _ => 0),
   ([64512, 0, 0, 0, 0, 0, 0, 0], 7, fun _ _ => 2),
   ([8193, 0, 0, 0, 0, 0, 0, 0], 23, fun _ _ => 0),
   ([8193, 3512, 0, 0, 0, 0, 0, 0], 32, fun _ _ => 0),
   ([16383, 0, 0, 0, 0, 0, 0, 0], 20, fun _ _ => 0),
   ([8194, 0, 0, 0, 0, 0, 0, 0], 16, fun _ _ => 0),
   ([8192, 0, 0, 0, 0, 0, 0, 0], 3, fun _ _ => 3)]

/-- Zone of an IPv6 address by Appendix A.4a: malformed hextets are DENY, then first match, else DENY. -/
def v6 (h0 h1 h2 h3 h4 h5 h6 h7 : Int) : Int :=
  if inRange 65535 [h0, h1, h2, h3, h4, h5, h6, h7] then
    firstMatch6 [h0, h1, h2, h3, h4, h5, h6, h7] h6 h7 v6Rows
  else 0

end ZoneSpec


theorem zone_v4_eq_spec (a b c d : Int) (ha : inFix61 a) (hb : inFix61 b) (hc : inFix61 c) (hd : inFix61 d) :
    os_net_access_os_net_zone_v4_typed a b c d = ZoneSpec.v4 a b c d := by
  rw [zone_v4_nf a b c d ha hb hc hd]
  simp only [ZoneSpec.v4, ZoneSpec.inRange, ZoneSpec.firstMatch, ZoneSpec.v4Rows, ZoneSpec.pfx, List.all_cons,
      List.all_nil, Nat.reduceLeDiff, Nat.reduceSub, Int.reducePow, Int.reduceDiv, Nat.le_refl, ite_true, ite_false,
      Bool.and_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ite_ite_same, Nat.reducePow, Int.reduceNeg,
      Nat.reduceAdd, and_true, and_assoc]
  by_cases hoct : 0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255
  . have e1 : (a / 16 = 14 \/ a / 16 = 15) <-> 224 <= a := by omega
    have e2 : (b / 2 = 9) <-> (18 <= b /\ b <= 19) := by omega
    have e3 : (b / 16 = 1) <-> (16 <= b /\ b <= 31) := by omega
    have e4 : (b / 64 = 1) <-> (64 <= b /\ b <= 127) := by omega
    simp only [e1, e2, e3, e4, hoct, ite_true, and_self]; simp only [or_comm, or_left_comm, or_assoc]
  . simp only [hoct, ite_false]


theorem zone_v6_eq_spec (h0 h1 h2 h3 h4 h5 h6 h7 : Int) (g0 : inFix61 h0) (g1 : inFix61 h1) (g2 : inFix61 h2)
    (g3 : inFix61 h3)
    (g4 : inFix61 h4) (g5 : inFix61 h5) (g6 : inFix61 h6) (g7 : inFix61 h7) :
    os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = ZoneSpec.v6 h0 h1 h2 h3 h4 h5 h6 h7 := by
  rw [zone_v6_nf h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7]
  simp only [ZoneSpec.v6, ZoneSpec.inRange, ZoneSpec.firstMatch6, ZoneSpec.v6Rows, ZoneSpec.pfx, List.all_cons,
      List.all_nil, Nat.reduceLeDiff, Nat.reduceSub, Int.reducePow, Int.reduceDiv, Nat.le_refl, ite_true, ite_false,
      Bool.and_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ite_ite_same, Nat.reducePow, Int.reduceNeg,
      Nat.reduceAdd, and_true, and_assoc]
  by_cases hx : 0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <= 65535 /\
      0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535
  . have a0 := hx.1; have b0 := hx.2.1; have a1 := hx.2.2.1; have b1 := hx.2.2.2.1; have a2 := hx.2.2.2.2.1
    have b2 := hx.2.2.2.2.2.1; have a3 := hx.2.2.2.2.2.2.1; have b3 := hx.2.2.2.2.2.2.2.1
    have a4 := hx.2.2.2.2.2.2.2.2.1; have b4 := hx.2.2.2.2.2.2.2.2.2.1; have a5 := hx.2.2.2.2.2.2.2.2.2.2.1
    have b5 := hx.2.2.2.2.2.2.2.2.2.2.2.1; have a6 := hx.2.2.2.2.2.2.2.2.2.2.2.2.1
    have b6 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have a7 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have b7 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [shr8 a6 b6, shr8 a7 b7, and255 a6 b6, and255 a7 b7, zone_v4_eq_spec _ _ _ _ (by unfold inFix61; omega)
        (by unfold inFix61; omega) (by unfold inFix61; omega) (by unfold inFix61; omega)]
    simp only [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, and_self, ite_true]
    simp only [ZoneSpec.emb]; by_cases c1 : h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0
    . have e0 := c1.1; have e1 := c1.2.1; have e2 := c1.2.2.1; have e3 := c1.2.2.2.1; have e4 := c1.2.2.2.2.1
      have e5 := c1.2.2.2.2.2; subst e0 e1 e2 e3 e4 e5; simp only [true_and, ite_true]
    have n1 : Not (h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 1) :=
      fun h => c1 (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro
          h.2.2.2.2.1 h.2.2.2.2.2.1)))))
    simp only [c1, n1, ite_false]; by_cases c2 : h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 65535
    . rw [ite_eq_left c2, ite_eq_left c2]
    simp only [c2, ite_false]; by_cases c3 : h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0
    . rw [ite_eq_left c3, ite_eq_left c3]
      by_cases hv : ZoneSpec.v4 (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256) = 3 <;> simp only [hv, ite_true, ite_false]
    simp only [c3, ite_false]
    by_cases c4 : (h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0
        /\ h7 = 596
    . have p4 : (h0 = 64768 /\ h1 = 3778 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 596 \/
          h0 = 64800 /\ h1 = 206 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 596) := by
        have r := c4.2
        rcases c4.1 with h | h
        . exact Or.inl (And.intro h.1 (And.intro h.2 r))
        . exact Or.inr (And.intro h.1 (And.intro h.2 r))
      rw [ite_eq_left c4, ite_eq_left p4]
    have n4 : Not (h0 = 64768 /\ h1 = 3778 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 596 \/
        h0 = 64800 /\ h1 = 206 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 596) := by
      intro h
      rcases h with h | h
      . exact c4 (And.intro (Or.inl (And.intro h.1 h.2.1)) h.2.2)
      . exact c4 (And.intro (Or.inr (And.intro h.1 h.2.1)) h.2.2)
    simp only [c4, n4, ite_false]; have e1 : (h0 / 512 = 126) <-> (64512 <= h0 /\ h0 <= 65023) := by omega
    have e2 : (h1 / 512 = 0) <-> h1 < 512 := by omega
    have e3 : (h1 / 4096 = 0) <-> h1 < 4096 := by omega
    have e4 : (h0 / 8192 = 1) <-> (8192 <= h0 /\ h0 <= 16383) := by omega
    by_cases c5 : 64512 <= h0 /\ h0 <= 65023
    . rw [ite_eq_left c5, ite_eq_left (e1.mpr c5)]
    rw [ite_eq_right c5, ite_eq_right (fun h => c5 (e1.mp h))]; simp only [e2, e3, e4]
    split <;> split <;> (try split) <;> omega
  . simp only [hx, ite_false]

theorem redirect_nf (hop_count max_redirects cur_scheme next_scheme same_origin status safe_method has_body :
    Int)
    (h_hop_count : inFix61 hop_count) (h_max_redirects : inFix61 max_redirects) (h_cur_scheme : inFix61
        cur_scheme)
    (h_next_scheme : inFix61 next_scheme) (h_same_origin : inFix61 same_origin) (h_status : inFix61 status)
    (h_safe_method : inFix61 safe_method) (h_has_body : inFix61 has_body) :
    os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin status
      safe_method has_body =
    (if (0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\ cur_scheme
        = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) then
      (if same_origin = 1 then 1 else if safe_method = 1 /\ has_body = 0 then 2 else 0)
     else 0) := by
  unfold os_net_access_os_net_redirect_step_typed; simp only [dite_eq_ite]
  simp only [os_net_access_os_net_mask_p_typed, os_net_access_os_net_flag_p_typed, W h_hop_count, W h_max_redirects, W
      h_cur_scheme, W h_next_scheme, W h_same_origin, W h_status, W h_safe_method, W h_has_body, w0, w1, w5, w301, w302,
      w303, w307, w308, bite, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, ite_not, or_assoc, and_assoc, ge_iff_le]


-- ===========================================================================
-- 6. N2 zone classification
-- ===========================================================================

theorem deny_iff (a b c d : Int) (ha : inFix61 a) (hb : inFix61 b) (hc : inFix61 c) (hd : inFix61 d) :
    os_net_access_os_net_v4_deny_p_typed a b c d = true <->
      (a = 0 \/ a = 100 /\ b = 100 /\ c = 100 /\ d = 200 \/ a = 168 /\ b = 63 /\ c = 129 /\ d = 16 \/
       a = 169 /\ b = 254 \/ a = 192 /\ b = 0 /\ c = 0 \/ a = 192 /\ b = 0 /\ c = 2 \/ a = 192 /\ b = 31 /\ c
           = 196 \/
       a = 192 /\ b = 52 /\ c = 193 \/ a = 192 /\ b = 88 /\ c = 99 \/ a = 192 /\ b = 175 /\ c = 48 \/
       a = 198 /\ 18 <= b /\ b <= 19 \/ a = 198 /\ b = 51 /\ c = 100 \/ a = 203 /\ b = 0 /\ c = 113 \/ 224 <=
           a) := by
  unfold os_net_access_os_net_v4_deny_p_typed
  simp only [W ha, W hb, W hc, W hd, w0, w2, w16, w18, w19, w31, w48, w51, w52, w63, w88, w99, w100, w113, w129, w168,
      w169, w175, w192, w193, w196, w198, w200, w203, w224, w254, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      or_assoc, and_assoc, ge_iff_le]

theorem lan_iff (a b : Int) (ha : inFix61 a) (hb : inFix61 b) :
    os_net_access_os_net_v4_lan_p_typed a b = true <->
      (a = 10 \/ a = 100 /\ 64 <= b /\ b <= 127 \/ a = 172 /\ 16 <= b /\ b <= 31 \/ a = 192 /\ b = 168) := by
  simp only [os_net_access_os_net_v4_lan_p_typed, W ha, W hb, w10, w16, w31, w64, w100, w127, w168, w172, w192,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc, and_assoc, ge_iff_le]

theorem gua_iff (h0 h1 : Int) (g0 : inFix61 h0) (g1 : inFix61 h1) :
    os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = true <->
      (h0 = 8193 /\ h1 < 512 \/ h0 = 8193 /\ h1 = 3512 \/ h0 = 8194 \/ h0 = 16383 /\ h1 < 4096) := by
  simp only [os_net_access_os_net_v6_gua_deny_p_typed, W g0, W g1, w512, w3512, w4096, w8193, w8194, w16383,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

/-- N2 (IPv4): the extracted classifier equals the hand-transcribed Appendix A.4a table on every input. -/
theorem N2_zone_v4_spec : forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    os_net_access_os_net_zone_v4_typed a b c d = ZoneSpec.v4 a b c d :=
  fun a b c d ha hb hc hd => zone_v4_eq_spec a b c d ha hb hc hd

/-- N2 (IPv6): the extracted classifier equals the hand-transcribed Appendix A.4a table on every input. -/
theorem N2_zone_v6_spec : forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
    inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = ZoneSpec.v6 h0 h1 h2 h3 h4 h5 h6 h7 :=
  fun h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7 => zone_v6_eq_spec h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3
      g4 g5 g6 g7

/-- N2(a): both classifiers return a zone in {0, 1, 2, 3}. -/
theorem N2a_zone_range :
    (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
      (os_net_access_os_net_zone_v4_typed a b c d = 0 \/ os_net_access_os_net_zone_v4_typed a b c d = 1 \/
       os_net_access_os_net_zone_v4_typed a b c d = 2 \/ os_net_access_os_net_zone_v4_typed a b c d = 3)) /\
    (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
      inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      (os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 1 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 2 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 3)) := by
  refine (And.intro (fun a b c d _ _ _ _ => ?_) (fun h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7 => ?_))
  . unfold os_net_access_os_net_zone_v4_typed; repeat' split
    all_goals omega
  . have r4 : forall x y z w : Int, (os_net_access_os_net_zone_v4_typed x y z w = 0 \/
        os_net_access_os_net_zone_v4_typed x y z w = 1 \/ os_net_access_os_net_zone_v4_typed x y z w = 2 \/
        os_net_access_os_net_zone_v4_typed x y z w = 3) := by
      intro x y z w
      unfold os_net_access_os_net_zone_v4_typed
      repeat' split
      all_goals omega
    rw [zone_v6_nf h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7]; repeat' split
    all_goals first | omega | exact r4 _ _ _ _

/-- N2(b): any octet outside 0..255 (any hextet outside 0..65535) is classified DENY (0). -/
theorem N2b_zone_malformed :
    (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
      Not (0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255) ->
      os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
      inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      Not (0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <=
          65535 /\
        0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535)
            ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) := by
  refine (And.intro (fun a b c d ha hb hc hd hn => ?_) (fun h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7 hn => ?_))
  . rw [zone_v4_nf a b c d ha hb hc hd, ite_eq_right hn]
  . rw [zone_v6_nf h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7, ite_eq_right hn]

/-- N2(c): for in-range octets the IPv4 zone is decided by the deny, loopback and LAN predicates. -/
theorem N2c_zone_v4_iff : forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    (0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255) ->
    (os_net_access_os_net_zone_v4_typed a b c d = 0 <-> os_net_access_os_net_v4_deny_p_typed a b c d = true)
        /\
    (os_net_access_os_net_zone_v4_typed a b c d = 1 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ a = 127)) /\
    (os_net_access_os_net_zone_v4_typed a b c d = 2 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ Ne a 127 /\ os_net_access_os_net_v4_lan_p_typed
          a b = true)) /\
    (os_net_access_os_net_zone_v4_typed a b c d = 3 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ Ne a 127 /\
       os_net_access_os_net_v4_lan_p_typed a b = false)) := by
  intro a b c d ha hb hc hd hr; rw [zone_v4_nf a b c d ha hb hc hd, ite_eq_left hr]
  simp only [Bool.eq_false_iff, ne_eq, deny_iff a b c d ha hb hc hd, lan_iff a b ha hb]
  by_cases hD : (a = 0 \/ a = 100 /\ b = 100 /\ c = 100 /\ d = 200 \/ a = 168 /\ b = 63 /\ c = 129 /\ d = 16 \/ a = 169
      /\ b = 254 \/ a = 192 /\ b = 0 /\ c = 0 \/ a = 192 /\ b = 0 /\ c = 2 \/ a = 192 /\ b = 31 /\ c = 196 \/ a = 192 /\
      b = 52 /\ c = 193 \/ a = 192 /\ b = 88 /\ c = 99 \/ a = 192 /\ b = 175 /\ c = 48 \/ a = 198 /\ 18 <= b /\ b <= 19
      \/ a = 198 /\ b = 51 /\ c = 100 \/ a = 203 /\ b = 0 /\ c = 113 \/ 224 <= a)
  . rw [ite_eq_left hD]
    exact (And.intro (Iff.intro (fun _ => hD) (fun _ => rfl)) (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun
        h => absurd hD h.1)) (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd hD h.1)) (Iff.intro
        (fun h => absurd h (by decide)) (fun h => absurd hD h.1)))))
  . rw [ite_eq_right hD]; by_cases h127 : a = 127
    . rw [ite_eq_left h127]
      exact (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h hD)) (And.intro (Iff.intro (fun _
          => (And.intro hD h127)) (fun _ => rfl)) (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd
          h127 h.2.1)) (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h127 h.2.1)))))
    . rw [ite_eq_right h127]
      by_cases hL : (a = 10 \/ a = 100 /\ 64 <= b /\ b <= 127 \/ a = 172 /\ 16 <= b /\ b <= 31 \/ a = 192 /\ b = 168)
      . rw [ite_eq_left hL]
        exact (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h hD)) (And.intro (Iff.intro (fun h
            => absurd h (by decide)) (fun h => absurd h.2 h127)) (And.intro (Iff.intro (fun _ => (And.intro hD
            (And.intro h127 hL))) (fun _ => rfl)) (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd hL
            h.2.2)))))
      . rw [ite_eq_right hL]
        exact (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h hD)) (And.intro (Iff.intro (fun h
            => absurd h (by decide)) (fun h => absurd h.2 h127)) (And.intro (Iff.intro (fun h => absurd h (by decide))
            (fun h => absurd h.2.2 hL)) (Iff.intro (fun _ => (And.intro hD (And.intro h127 hL))) (fun _ => rfl)))))

/-- N2(c) family lemma, DENY: 0.0.0.0/8 (this network). -/
theorem N2c_v4_this_network :
    forall (b c d : Int), inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 0 b c d = 0 := by
  intro b c d h_b h_c h_d p0 p1 p2 p3 p4 p5; rw [zone_v4_nf 0 b c d fix0 h_b h_c h_d]
  rw [ite_eq_left (show 0 <= (0:Int) /\ (0:Int) <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255
      by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5]

/-- N2(c) family lemma, DENY: 100.100.100.200/32 (cloud metadata endpoint). -/
theorem N2c_v4_cloud_metadata :
    os_net_access_os_net_zone_v4_typed 100 100 100 200 = 0 := by
  decide

/-- N2(c) family lemma, DENY: 168.63.129.16/32 (cloud platform endpoint). -/
theorem N2c_v4_platform_endpoint :
    os_net_access_os_net_zone_v4_typed 168 63 129 16 = 0 := by
  decide

/-- N2(c) family lemma, DENY: 169.254.0.0/16 (link-local, including 169.254.169.254). -/
theorem N2c_v4_link_local :
    forall (c d : Int), inFix61 c -> inFix61 d ->
    0 <= c -> c <= 255 -> 0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 169 254 c d = 0 := by
  intro c d h_c h_d p0 p1 p2 p3; rw [zone_v4_nf 169 254 c d fix169 fix254 h_c h_d]
  rw [ite_eq_left (show 0 <= (169:Int) /\ (169:Int) <= 255 /\ 0 <= (254:Int) /\ (254:Int) <= 255 /\ 0 <= c /\ c <= 255
      /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3]

/-- N2(c) family lemma, DENY: 192.0.0.0/24 (IETF protocol assignments). -/
theorem N2c_v4_ietf_protocol :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 0 0 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 192 0 0 d fix192 fix0 fix0 h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (0:Int) /\ (0:Int) <= 255 /\ 0 <= (0:Int) /\ (0:Int)
      <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 192.0.2.0/24 (documentation). -/
theorem N2c_v4_test_net_1 :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 0 2 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 192 0 2 d fix192 fix0 fix2 h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (0:Int) /\ (0:Int) <= 255 /\ 0 <= (2:Int) /\ (2:Int)
      <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 198.51.100.0/24 (documentation). -/
theorem N2c_v4_test_net_2 :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 198 51 100 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 198 51 100 d fix198 fix51 fix100 h_d]
  rw [ite_eq_left (show 0 <= (198:Int) /\ (198:Int) <= 255 /\ 0 <= (51:Int) /\ (51:Int) <= 255 /\ 0 <= (100:Int) /\
      (100:Int) <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 203.0.113.0/24 (documentation). -/
theorem N2c_v4_test_net_3 :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 203 0 113 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 203 0 113 d fix203 fix0 fix113 h_d]
  rw [ite_eq_left (show 0 <= (203:Int) /\ (203:Int) <= 255 /\ 0 <= (0:Int) /\ (0:Int) <= 255 /\ 0 <= (113:Int) /\
      (113:Int) <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 192.31.196.0/24 (AS112). -/
theorem N2c_v4_as112 :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 31 196 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 192 31 196 d fix192 fix31 fix196 h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (31:Int) /\ (31:Int) <= 255 /\ 0 <= (196:Int) /\
      (196:Int) <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 192.175.48.0/24 (AS112 direct delegation). -/
theorem N2c_v4_as112_direct :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 175 48 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 192 175 48 d fix192 fix175 fix48 h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (175:Int) /\ (175:Int) <= 255 /\ 0 <= (48:Int) /\
      (48:Int) <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 192.52.193.0/24 (AMT). -/
theorem N2c_v4_amt :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 52 193 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 192 52 193 d fix192 fix52 fix193 h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (52:Int) /\ (52:Int) <= 255 /\ 0 <= (193:Int) /\
      (193:Int) <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 192.88.99.0/24 (deprecated 6to4 relay anycast). -/
theorem N2c_v4_relay_6to4 :
    forall (d : Int), inFix61 d ->
    0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 88 99 d = 0 := by
  intro d h_d p0 p1; rw [zone_v4_nf 192 88 99 d fix192 fix88 fix99 h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (88:Int) /\ (88:Int) <= 255 /\ 0 <= (99:Int) /\
      (99:Int) <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1]

/-- N2(c) family lemma, DENY: 198.18.0.0/15 (benchmarking). -/
theorem N2c_v4_benchmarking :
    forall (b c d : Int), inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 -> 18 <= b -> b <= 19 ->
    os_net_access_os_net_zone_v4_typed 198 b c d = 0 := by
  intro b c d h_b h_c h_d p0 p1 p2 p3 p4 p5 p6 p7; rw [zone_v4_nf 198 b c d fix198 h_b h_c h_d]
  rw [ite_eq_left (show 0 <= (198:Int) /\ (198:Int) <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <=
      255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5, p6, p7]

/-- N2(c) family lemma, DENY: 224.0.0.0/4 and 240.0.0.0/4 (multicast, reserved, limited broadcast). -/
theorem N2c_v4_multicast_reserved :
    forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= a -> a <= 255 -> 0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 -> 224 <= a ->
    os_net_access_os_net_zone_v4_typed a b c d = 0 := by
  intro a b c d h_a h_b h_c h_d p0 p1 p2 p3 p4 p5 p6 p7 p8; rw [zone_v4_nf a b c d h_a h_b h_c h_d]
  rw [ite_eq_left (show 0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5, p6, p7, p8]

/-- N2(c) family lemma, LOOPBACK: 127.0.0.0/8. -/
theorem N2c_v4_loopback :
    forall (b c d : Int), inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 127 b c d = 1 := by
  intro b c d h_b h_c h_d p0 p1 p2 p3 p4 p5; rw [zone_v4_nf 127 b c d fix127 h_b h_c h_d]
  rw [ite_eq_left (show 0 <= (127:Int) /\ (127:Int) <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <=
      255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5]

/-- N2(c) family lemma, LAN: 10.0.0.0/8 (RFC 1918). -/
theorem N2c_v4_rfc1918_10 :
    forall (b c d : Int), inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 10 b c d = 2 := by
  intro b c d h_b h_c h_d p0 p1 p2 p3 p4 p5; rw [zone_v4_nf 10 b c d fix10 h_b h_c h_d]
  rw [ite_eq_left (show 0 <= (10:Int) /\ (10:Int) <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <=
      255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5]

/-- N2(c) family lemma, LAN: 172.16.0.0/12 (RFC 1918). -/
theorem N2c_v4_rfc1918_172 :
    forall (b c d : Int), inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 -> 16 <= b -> b <= 31 ->
    os_net_access_os_net_zone_v4_typed 172 b c d = 2 := by
  intro b c d h_b h_c h_d p0 p1 p2 p3 p4 p5 p6 p7; rw [zone_v4_nf 172 b c d fix172 h_b h_c h_d]
  rw [ite_eq_left (show 0 <= (172:Int) /\ (172:Int) <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <=
      255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5, p6, p7]

/-- N2(c) family lemma, LAN: 192.168.0.0/16 (RFC 1918). -/
theorem N2c_v4_rfc1918_192 :
    forall (c d : Int), inFix61 c -> inFix61 d ->
    0 <= c -> c <= 255 -> 0 <= d -> d <= 255 ->
    os_net_access_os_net_zone_v4_typed 192 168 c d = 2 := by
  intro c d h_c h_d p0 p1 p2 p3; rw [zone_v4_nf 192 168 c d fix192 fix168 h_c h_d]
  rw [ite_eq_left (show 0 <= (192:Int) /\ (192:Int) <= 255 /\ 0 <= (168:Int) /\ (168:Int) <= 255 /\ 0 <= c /\ c <= 255
      /\ 0 <= d /\ d <= 255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3]

/-- N2(c) family lemma, LAN: 100.64.0.0/10 (RFC 6598) minus the 100.100.100.200 metadata override. -/
theorem N2c_v4_cgnat :
    forall (b c d : Int), inFix61 b -> inFix61 c -> inFix61 d ->
    0 <= b -> b <= 255 -> 0 <= c -> c <= 255 -> 0 <= d -> d <= 255 -> 64 <= b -> b <= 127 -> (Not (b = 100 /\
        c = 100 /\ d = 200)) ->
    os_net_access_os_net_zone_v4_typed 100 b c d = 2 := by
  intro b c d h_b h_c h_d p0 p1 p2 p3 p4 p5 p6 p7 p8; rw [zone_v4_nf 100 b c d fix100 h_b h_c h_d]
  rw [ite_eq_left (show 0 <= (100:Int) /\ (100:Int) <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <=
      255 by omega)]
  simp only [Int.reduceEq, Int.reduceLE, true_and, false_and, and_false, false_or, or_false, true_or, or_true, and_true,
      and_self, not_false_eq_true, ite_true, ite_false, p0, p1, p2, p3, p4, p5, p6, p7, p8]

/-- N2(d): for in-range hextets the IPv6 zone is exactly the case of Appendix A.4a that applies. -/
theorem N2d_zone_v6_cases : forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
    inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <= 65535 /\
     0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535) ->
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 1) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 1) /\
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ Not (h6 = 0 /\ h7 = 1)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 65535) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
        os_net_access_os_net_zone_v4_typed (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256)) /\
    ((h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
        (if os_net_access_os_net_zone_v4_typed (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256) = 3 then 3 else 0))
            /\
    (((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\
        h7 = 596) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    ((64512 <= h0 /\ h0 <= 65023 /\
      Not ((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 =
          0 /\ h7 = 596)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 2) /\
    ((8192 <= h0 /\ h0 <= 16383 /\ os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 3) /\
    ((Not (h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ (h5 = 0 \/ h5 = 65535)) /\
      Not (h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0) /\
      Not ((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 =
          0 /\ h7 = 596) /\
      Not (64512 <= h0 /\ h0 <= 65023) /\
      Not (8192 <= h0 /\ h0 <= 16383 /\ os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7 hr
  have nf := zone_v6_nf h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7; rw [ite_eq_left hr] at nf; have a0 := hr.1
  have b0 := hr.2.1; have a1 := hr.2.2.1; have b1 := hr.2.2.2.1; have a2 := hr.2.2.2.2.1; have b2 := hr.2.2.2.2.2.1
  have a3 := hr.2.2.2.2.2.2.1; have b3 := hr.2.2.2.2.2.2.2.1; have a4 := hr.2.2.2.2.2.2.2.2.1
  have b4 := hr.2.2.2.2.2.2.2.2.2.1; have a5 := hr.2.2.2.2.2.2.2.2.2.2.1; have b5 := hr.2.2.2.2.2.2.2.2.2.2.2.1
  have a6 := hr.2.2.2.2.2.2.2.2.2.2.2.2.1; have b6 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a7 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have b7 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [shr8 a6 b6, shr8 a7 b7, and255 a6 b6, and255 a7 b7] at nf
  have gd : os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false <->
      Not (h0 = 8193 /\ h1 < 512 \/ h0 = 8193 /\ h1 = 3512 \/ h0 = 8194 \/ h0 = 16383 /\ h1 < 4096) := by
    rw [Bool.eq_false_iff, ne_eq, gua_iff h0 h1 g0 g1]
  refine (And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_) (And.intro
      (fun h => ?_) (And.intro (fun h => ?_) (And.intro (fun h => ?_) (fun h => ?_))))))))
  . rw [nf, ite_eq_left (by omega), ite_eq_left (by omega)]
  . rw [nf, ite_eq_left (by omega), ite_eq_right (by omega)]
  . rw [nf, ite_eq_right (by omega), ite_eq_left (by omega)]
  . rw [nf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  . rw [nf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  . rw [nf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.2.2, ite_eq_left
        (And.intro h.1 h.2.1)]
  . have hg := gd.mp h.2.2
    rw [nf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (And.intro h.1 (And.intro h.2.1 hg))]
  . have n1 := h.1; have n2 := h.2.1; have n3 := h.2.2.1; have n4 := h.2.2.2.1; have n5 := h.2.2.2.2
    rw [nf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right n2, ite_eq_right n3, ite_eq_right n4,
        ite_eq_right (fun hh => n5 (And.intro hh.1 (And.intro hh.2.1 (gd.mpr hh.2.2))))]

/-- N9: the redirect decision is in {0, 1, 2}, is 0 off the valid domain, follows same-origin hops (1), and
    follows cross-origin hops (2) only for a safe method without a body. -/
theorem N9_redirect_policy : forall (hop_count max_redirects cur_scheme next_scheme same_origin status
    safe_method
    has_body : Int), inFix61 hop_count -> inFix61 max_redirects -> inFix61 cur_scheme -> inFix61 next_scheme
        ->
    inFix61 same_origin -> inFix61 status -> inFix61 safe_method -> inFix61 has_body ->
    (os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
        status
        safe_method has_body = 0 \/
     os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
         status
        safe_method has_body = 1 \/
     os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
         status
        safe_method has_body = 2) /\
    (Not (0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\
        cur_scheme = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) ->
      os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
          status
        safe_method has_body = 0) /\
    (os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
        status
        safe_method has_body = 1 <->
      ((0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\ cur_scheme
          = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) /\ same_origin = 1))
             /\
    (os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
        status
        safe_method has_body = 2 <->
      ((0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\ cur_scheme
          = 1 /\
         next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\
         (has_body = 0 \/ has_body = 1) /\
         (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308)) /\
       same_origin = 0 /\ safe_method = 1 /\ has_body = 0)) := by
  intro hop_count max_redirects cur_scheme next_scheme same_origin status safe_method has_body g1 g2 g3 g4 g5 g6 g7 g8
  rw [redirect_nf hop_count max_redirects cur_scheme next_scheme same_origin status safe_method has_body g1 g2 g3 g4 g5
      g6 g7 g8]
  by_cases hv : (0 <= max_redirects /\ max_redirects <= 5 /\ 0 <= hop_count /\ hop_count < max_redirects /\ cur_scheme =
      1 /\ next_scheme = 1 /\ (same_origin = 0 \/ same_origin = 1) /\ (safe_method = 0 \/ safe_method = 1) /\ (has_body
      = 0 \/ has_body = 1) /\ (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308))
  . rw [ite_eq_left hv]; have so := hv.2.2.2.2.2.2.1; by_cases hs : same_origin = 1
    . rw [ite_eq_left hs]
      exact (And.intro (Or.inr (Or.inl rfl)) (And.intro (fun h => absurd hv h) (And.intro (Iff.intro (fun _ =>
          (And.intro hv hs)) (fun _ => rfl)) (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd
          hs (by omega))))))
    . rw [ite_eq_right hs]; by_cases hb : safe_method = 1 /\ has_body = 0
      . rw [ite_eq_left hb]
        exact (And.intro (Or.inr (Or.inr rfl)) (And.intro (fun h => absurd hv h) (And.intro (Iff.intro (fun h => absurd
            h (by decide)) (fun h => absurd h.2 hs)) (Iff.intro (fun _ => (And.intro hv (And.intro (by omega) (And.intro
            hb.1 hb.2)))) (fun _ => rfl)))))
      . rw [ite_eq_right hb]
        exact (And.intro (Or.inl rfl) (And.intro (fun _ => rfl) (And.intro (Iff.intro (fun h => absurd h (by decide))
            (fun h => absurd h.2 hs)) (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd (And.intro h.2.2.1
            h.2.2.2) hb)))))
  . rw [ite_eq_right hv]
    exact (And.intro (Or.inl rfl) (And.intro (fun _ => rfl) (And.intro (Iff.intro (fun h => absurd h (by decide)) (fun h
        => absurd h.1 hv)) (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h.1 hv)))))

/-- N13: an ancestor chain is alive exactly when the depth is in 0..8 and every hop word is canonical
    (31 below the depth, 0 at or above it). -/
theorem N13_chain_alive_canonical : forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0
    ->
    inFix61 h1 -> inFix61 h2 -> inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 = true <->
      (0 <= depth /\ depth <= 8 /\
       (0 < depth -> h0 = 31) /\ (depth <= 0 -> h0 = 0) /\ (1 < depth -> h1 = 31) /\ (depth <= 1 -> h1 = 0) /\
       (2 < depth -> h2 = 31) /\ (depth <= 2 -> h2 = 0) /\ (3 < depth -> h3 = 31) /\ (depth <= 3 -> h3 = 0) /\
       (4 < depth -> h4 = 31) /\ (depth <= 4 -> h4 = 0) /\ (5 < depth -> h5 = 31) /\ (depth <= 5 -> h5 = 0) /\
       (6 < depth -> h6 = 31) /\ (depth <= 6 -> h6 = 0) /\ (7 < depth -> h7 = 31) /\ (depth <= 7 -> h7 = 0)))
           := by
  intro depth h0 h1 h2 h3 h4 h5 h6 h7 h_depth h_h0 h_h1 h_h2 h_h3 h_h4 h_h5 h_h6 h_h7
  rw [chain_iff h_depth h_h0 h_h1 h_h2 h_h3 h_h4 h_h5 h_h6 h_h7]; simp only [Int.not_lt, ge_iff_le]

/-- N16 for redirect_step: every value outside a parameter's domain forces the result 0. -/
theorem N16_redirect_step : forall (hop_count max_redirects cur_scheme next_scheme same_origin status
    safe_method
    has_body : Int), inFix61 hop_count -> inFix61 max_redirects -> inFix61 cur_scheme -> inFix61 next_scheme
        ->
    inFix61 same_origin -> inFix61 status -> inFix61 safe_method -> inFix61 has_body ->
    (Not (0 <= hop_count /\ hop_count <= 4) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (0 <= max_redirects /\ max_redirects <= 5) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (cur_scheme = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (next_scheme = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (same_origin = 0 \/ same_origin = 1) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308) ->
      os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
          status
        safe_method has_body = 0) /\
    (Not (safe_method = 0 \/ safe_method = 1) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (has_body = 0 \/ has_body = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) := by
  intro hop_count max_redirects cur_scheme next_scheme same_origin status safe_method has_body g1 g2 g3 g4 g5 g6 g7 g8
  rw [redirect_nf hop_count max_redirects cur_scheme next_scheme same_origin status safe_method has_body g1 g2 g3 g4 g5
      g6 g7 g8]
  refine (And.intro (fun hd => ?_) (And.intro (fun hd => ?_) (And.intro (fun hd => ?_) (And.intro (fun hd =>
      ?_) (And.intro (fun hd => ?_) (And.intro (fun hd => ?_) (And.intro (fun hd => ?_) (fun hd => ?_))))))))
  . exact ite_eq_right (fun hv => hd (And.intro hv.2.2.1 (by omega)))
  . exact ite_eq_right (fun hv => hd (And.intro hv.1 hv.2.1))
  . exact ite_eq_right (fun hv => hd hv.2.2.2.2.1)
  . exact ite_eq_right (fun hv => hd hv.2.2.2.2.2.1)
  . exact ite_eq_right (fun hv => hd hv.2.2.2.2.2.2.1)
  . exact ite_eq_right (fun hv => hd hv.2.2.2.2.2.2.2.2.2)
  . exact ite_eq_right (fun hv => hd hv.2.2.2.2.2.2.2.1)
  . exact ite_eq_right (fun hv => hd hv.2.2.2.2.2.2.2.2.1)

/-- N16 for zone_v4: an octet outside 0..255 forces the zone 0 (DENY). -/
theorem N16_zone_v4 : forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    (Not (0 <= a /\ a <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= b /\ b <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= c /\ c <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= d /\ d <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) := by
  intro a b c d ha hb hc hd; rw [zone_v4_nf a b c d ha hb hc hd]
  exact (And.intro (fun h => ite_eq_right (fun r => h (And.intro r.1 r.2.1))) (And.intro (fun h =>
      ite_eq_right (fun r => h (And.intro r.2.2.1 r.2.2.2.1))) (And.intro (fun h => ite_eq_right (fun r =>
      h (And.intro r.2.2.2.2.1 r.2.2.2.2.2.1))) (fun h => ite_eq_right (fun r => h (And.intro
      r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2))))))

/-- N16 for zone_v6: a hextet outside 0..65535 forces the zone 0 (DENY). -/
theorem N16_zone_v6 : forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
    inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (Not (0 <= h0 /\ h0 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h1 /\ h1 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h2 /\ h2 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h3 /\ h3 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h4 /\ h4 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h5 /\ h5 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h6 /\ h6 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h7 /\ h7 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7; rw [zone_v6_nf h0 h1 h2 h3 h4 h5 h6 h7 g0 g1 g2 g3 g4 g5 g6 g7]
  refine (And.intro (fun h => ite_eq_right (fun r => h ?_)) (And.intro (fun h => ite_eq_right (fun r => h ?_))
      (And.intro (fun h => ite_eq_right (fun r => h ?_)) (And.intro (fun h => ite_eq_right (fun r => h ?_))
      (And.intro (fun h => ite_eq_right (fun r => h ?_)) (And.intro (fun h => ite_eq_right (fun r => h ?_))
      (And.intro (fun h => ite_eq_right (fun r => h ?_)) (fun h => ite_eq_right (fun r => h ?_))))))))) <;>
      omega

/-- N2: the classifiers equal ZoneSpec on every input, with the range, malformed-input, IPv4 and IPv6 case
    facts. -/
theorem N2_zone_classification :
    (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    os_net_access_os_net_zone_v4_typed a b c d = ZoneSpec.v4 a b c d)
    /\ (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = ZoneSpec.v6 h0 h1 h2 h3 h4 h5 h6 h7)
    /\ ((forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
      (os_net_access_os_net_zone_v4_typed a b c d = 0 \/ os_net_access_os_net_zone_v4_typed a b c d = 1 \/
       os_net_access_os_net_zone_v4_typed a b c d = 2 \/ os_net_access_os_net_zone_v4_typed a b c d = 3)) /\
    (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
      inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      (os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 1 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 2 \/
       os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 3)))
    /\ ((forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
      Not (0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255) ->
      os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
      inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
      Not (0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <=
          65535 /\
        0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535)
            ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0))
    /\ (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    (0 <= a /\ a <= 255 /\ 0 <= b /\ b <= 255 /\ 0 <= c /\ c <= 255 /\ 0 <= d /\ d <= 255) ->
    (os_net_access_os_net_zone_v4_typed a b c d = 0 <-> os_net_access_os_net_v4_deny_p_typed a b c d = true)
        /\
    (os_net_access_os_net_zone_v4_typed a b c d = 1 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ a = 127)) /\
    (os_net_access_os_net_zone_v4_typed a b c d = 2 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ Ne a 127 /\ os_net_access_os_net_v4_lan_p_typed
          a b = true)) /\
    (os_net_access_os_net_zone_v4_typed a b c d = 3 <->
      (os_net_access_os_net_v4_deny_p_typed a b c d = false /\ Ne a 127 /\
       os_net_access_os_net_v4_lan_p_typed a b = false)))
    /\ (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (0 <= h0 /\ h0 <= 65535 /\ 0 <= h1 /\ h1 <= 65535 /\ 0 <= h2 /\ h2 <= 65535 /\ 0 <= h3 /\ h3 <= 65535 /\
     0 <= h4 /\ h4 <= 65535 /\ 0 <= h5 /\ h5 <= 65535 /\ 0 <= h6 /\ h6 <= 65535 /\ 0 <= h7 /\ h7 <= 65535) ->
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\ h7 = 1) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 1) /\
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ Not (h6 = 0 /\ h7 = 1)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    ((h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 65535) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
        os_net_access_os_net_zone_v4_typed (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256)) /\
    ((h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 =
        (if os_net_access_os_net_zone_v4_typed (h6 / 256) (h6 % 256) (h7 / 256) (h7 % 256) = 3 then 3 else 0))
            /\
    (((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 = 0 /\
        h7 = 596) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    ((64512 <= h0 /\ h0 <= 65023 /\
      Not ((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 =
          0 /\ h7 = 596)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 2) /\
    ((8192 <= h0 /\ h0 <= 16383 /\ os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 3) /\
    ((Not (h0 = 0 /\ h1 = 0 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ (h5 = 0 \/ h5 = 65535)) /\
      Not (h0 = 100 /\ h1 = 65435 /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0) /\
      Not ((h0 = 64768 /\ h1 = 3778 \/ h0 = 64800 /\ h1 = 206) /\ h2 = 0 /\ h3 = 0 /\ h4 = 0 /\ h5 = 0 /\ h6 =
          0 /\ h7 = 596) /\
      Not (64512 <= h0 /\ h0 <= 65023) /\
      Not (8192 <= h0 /\ h0 <= 16383 /\ os_net_access_os_net_v6_gua_deny_p_typed h0 h1 = false)) ->
      os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0)) := by
  exact (And.intro N2_zone_v4_spec (And.intro N2_zone_v6_spec (And.intro N2a_zone_range (And.intro N2b_zone_malformed
      (And.intro N2c_zone_v4_iff N2d_zone_v6_cases)))))


-- ===========================================================================
-- 7. Safety theorems N1, N3..N8, N10..N12, N14, N15, N18
-- ===========================================================================

theorem N1_resolve :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.1

theorem N1_dial :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.1

theorem N1_flow :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.1

theorem N1_listen :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.1

theorem N1_accept :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.1

theorem N1_derive :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_active = 1 /\
        anc_alive = 1 /\
        1 <= p_boot /\
        p_boot <= 4503599627370495 /\
        p_boot = live_boot /\
        1 <= p_owner /\
        p_owner <= 4503599627370495 /\
        p_owner = caller_dom /\
        1 <= p_gen /\
        p_gen <= 4503599627370495 /\
        p_gen = caller_gen /\
        1 <= p_net_ep /\
        p_net_ep <= 4503599627370495 /\
        p_net_ep = live_net_ep /\
        1 <= p_slot_ep /\
        p_slot_ep <= 4503599627370495 /\
        p_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= p_lease /\
        p_lease <= 4503599627370495 /\
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
        quarantined = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.1

theorem N1_admin :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        (quarantined = 0 \/ reset_op = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 hok
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; exact E2.2.2.2.2.1

/-- N1: every admitted resolve, dial, flow, listen, accept and derive has a live, current, unexpired
    capability outside quarantine; admin admits quarantine only for the reset operation. -/
theorem N1_lifecycle_and_quarantine :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        quarantined = 0)
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_active = 1 /\
        anc_alive = 1 /\
        1 <= p_boot /\
        p_boot <= 4503599627370495 /\
        p_boot = live_boot /\
        1 <= p_owner /\
        p_owner <= 4503599627370495 /\
        p_owner = caller_dom /\
        1 <= p_gen /\
        p_gen <= 4503599627370495 /\
        p_gen = caller_gen /\
        1 <= p_net_ep /\
        p_net_ep <= 4503599627370495 /\
        p_net_ep = live_net_ep /\
        1 <= p_slot_ep /\
        p_slot_ep <= 4503599627370495 /\
        p_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= p_lease /\
        p_lease <= 4503599627370495 /\
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
        quarantined = 0)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        cap_active = 1 /\
        anc_alive = 1 /\
        1 <= cap_boot /\
        cap_boot <= 4503599627370495 /\
        cap_boot = live_boot /\
        1 <= cap_owner /\
        cap_owner <= 4503599627370495 /\
        cap_owner = caller_dom /\
        1 <= cap_gen /\
        cap_gen <= 4503599627370495 /\
        cap_gen = caller_gen /\
        1 <= cap_net_ep /\
        cap_net_ep <= 4503599627370495 /\
        cap_net_ep = live_net_ep /\
        1 <= cap_slot_ep /\
        cap_slot_ep <= 4503599627370495 /\
        cap_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= lease_exp /\
        lease_exp <= 4503599627370495 /\
        (lease_exp = 0 \/ 1 <= now_ms /\ now_ms <= lease_exp) /\
        (quarantined = 0 \/ reset_op = 1)) := by
  exact (And.intro N1_resolve (And.intro N1_dial (And.intro N1_flow (And.intro N1_listen (And.intro N1_accept (And.intro
      N1_derive N1_admin))))))

theorem N3_dial :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        1 <= req_zone /\
        req_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone /\
        (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (req_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2; have E6 := E5.2.2.2.2.2.2.2.2.2.2
  refine And.intro E4.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E5.1 ?_; refine And.intro E5.2.2.2.2.2.1 ?_
  refine And.intro E5.2.2.2.2.2.2.1 ?_; refine And.intro E5.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; exact (sinks_shape_of E3.2.2.2.1).1
  refine And.intro ?_ ?_; exact (sinks_shape_of E3.2.2.2.1).2; exact E6.1

theorem N3_flow :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        1 <= req_zone /\
        req_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone /\
        (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (req_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2
  refine And.intro E4.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E5.2.2.2.2.1 ?_
  refine And.intro E5.2.2.2.2.2.1 ?_; refine And.intro E5.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; exact (sinks_shape_of E3.2.2.1).1; refine And.intro ?_ ?_; exact (sinks_shape_of E3.2.2.1).2
  exact E5.2.2.2.2.2.2.2.2.2.1

theorem N3_listen :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        1 <= bind_zone /\
        bind_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone /\
        (bind_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (bind_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2
  refine And.intro E4.2.2.1 ?_; refine And.intro E4.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; exact fun h => (And.intro (E4.2.2.2.2.2.2.2.2.1 h) E2.2.2.2.1)
  refine And.intro ?_ ?_; exact fun _ => E2.2.2.2.1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).2; exact E5.1

theorem N3_accept :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        1 <= peer_zone /\
        peer_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone /\
        (peer_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (peer_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E3.1 ?_; refine And.intro E3.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; exact fun h => (And.intro (E3.2.2.2.2.2.1 h) E2.2.2.2.1)
  refine And.intro ?_ ?_; exact fun _ => E2.2.2.2.1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).2; exact E3.2.2.2.2.2.2.2.1

/-- N3: an admitted dial, flow, listen or accept stays inside its zone grant and the zone sink. -/
theorem N3_zone_sink_confinement :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        1 <= req_zone /\
        req_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone /\
        (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (req_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        1 <= req_zone /\
        req_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed req_zone) =
            os_net_access_os_net_zone_bit_typed req_zone /\
        (req_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (req_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        1 <= bind_zone /\
        bind_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone /\
        (bind_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (bind_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        1 <= peer_zone /\
        peer_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone /\
        (peer_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (peer_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone) := by
  exact (And.intro N3_dial (And.intro N3_flow (And.intro N3_listen N3_accept)))

theorem N4_dial :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
            16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
        aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E6 := E5.2.2.2.2.2.2.2.2.2.2
  refine And.intro E6.2.2.2.2.2.2.2.1 ?_; refine And.intro E6.2.1 ?_; refine And.intro E6.2.2.1 ?_
  refine And.intro E6.2.2.2.1 ?_; refine And.intro E6.2.2.2.2.1 ?_; refine And.intro E6.2.2.2.2.2.2.2.2.1 ?_
  exact E6.2.2.2.2.2.2.2.2.2.1

theorem N4_flow :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
            16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
        aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E6 := E5.2.2.2.2.2.2.2.2.2.2
  refine And.intro E6.2.2.2.2.2.2.1 ?_; refine And.intro E6.1 ?_; refine And.intro E6.2.1 ?_
  refine And.intro E6.2.2.1 ?_; refine And.intro E6.2.2.2.1 ?_; refine And.intro E6.2.2.2.2.2.2.2.1 ?_
  exact E6.2.2.2.2.2.2.2.2.1

theorem N4_tx :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_sink = 8 \/ s_sink = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> s_sink = 8) /\
        aFxAndInt dom_sinks s_sink = s_sink := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine And.intro E3.2.2.2.2.2.2.1 ?_; refine And.intro E3.1 ?_; refine And.intro E3.2.1 ?_
  refine And.intro E3.2.2.1 ?_; refine And.intro E3.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.2.1 ?_
  exact E3.2.2.2.2.2.2.2.2.1

theorem N4_resolve_query :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true -> needs_query = 1 ->
        (16 = 8 \/ 16 = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> 16 = 8) /\
        aFxAndInt dom_sinks 16 = 16 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok hp0
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E5 := E2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ ?_; omega
  refine And.intro ?_ ?_; have := E2.2.2.2.2.1; have := E5.2.2.2.2.2.2.2.1; clear E E2 E5; omega
  refine And.intro ?_ ?_; have := E2.2.2.2.2.1; have := E5.2.2.2.2.2.2.2.1; clear E E2 E5; omega
  refine And.intro ?_ ?_; have := E2.2.2.2.2.1; have := E5.2.2.2.2.2.2.2.1; clear E E2 E5; omega
  refine And.intro ?_ ?_; have := E2.2.2.2.2.1; have := E5.2.2.2.2.2.2.2.1; clear E E2 E5; omega
  refine And.intro ?_ ?_; have := E5.2.2.2.2.2.2.2.1; clear E E2 E5; omega
  have := E5.2.2.2.2.2.2.2.1; clear E E2 E5; omega

/-- N4: every admitted network egress satisfies the AlienFS provenance rule for its sink. -/
theorem N4_provenance_egress :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
            16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
        aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (os_net_access_os_net_zone_sink_typed req_zone = 8 \/ os_net_access_os_net_zone_sink_typed req_zone =
            16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> os_net_access_os_net_zone_sink_typed req_zone = 8) /\
        aFxAndInt dom_sinks (os_net_access_os_net_zone_sink_typed req_zone) =
            os_net_access_os_net_zone_sink_typed req_zone)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        (s_sink = 8 \/ s_sink = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> s_sink = 8) /\
        aFxAndInt dom_sinks s_sink = s_sink)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true -> needs_query = 1 ->
        (16 = 8 \/ 16 = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> 16 = 8) /\
        aFxAndInt dom_sinks 16 = 16) := by
  exact (And.intro N4_dial (And.intro N4_flow (And.intro N4_tx N4_resolve_query)))

/-- N5: an accepted session matches the TLS mode of its capability. -/
theorem N5_tls_session_gate :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->
      os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok
          kex_hybrid alpn_ok resumed = true ->
        (cap_tls = 0 <-> req_scheme >= 8) /\
        (cap_tls = 0 -> tls_ver = 0 /\ kex_policy = 0) /\
        (cap_tls >= 1 -> tls_ver = 13 /\ resumed = 0 /\ alpn_ok = 1 /\ (kex_policy = 1 -> kex_hybrid = 1)) /\
        ((cap_tls = 1 \/ cap_tls = 2) -> chain_ok = 1 /\ san_ok = 1) /\
        ((cap_tls = 2 \/ cap_tls = 3) -> pin_ok = 1) := by
  intro cap_tls _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hok
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ ?_; have f10 := E1.1; have f11 := E1.2; clear E E1
  exact Iff.intro (fun h => (f10 h).1) (fun h => Decidable.byContradiction (fun hc => by have := (f11 hc).1; omega))
  refine And.intro ?_ ?_; exact fun h => (E1.1 h).2
  refine And.intro ?_ ?_; have f11 := E1.2; clear E E1; intro h; have g := f11 (by omega)
  exact (And.intro g.2.1 (And.intro g.2.2.1 (And.intro g.2.2.2.1 (by have := g.2.2.2.2.1; omega))))
  refine And.intro ?_ ?_; have f11 := E1.2; clear E E1; intro h; have g := (f11 (by omega)).2.2.2.2.2
  exact if h1 : cap_tls = 1 then g.1 h1 else (by have g2 := (g.2 h1).1 (by omega); exact (And.intro g2.1 g2.2.1))
  have := E.1; have := E.2.1; have f11 := E1.2; clear E E1; intro h; have g := (f11 (by omega)).2.2.2.2.2
  have g1 := g.2 (by omega); exact if h2 : cap_tls = 2 then (g1.1 h2).2.2 else g1.2 h2

theorem N6_resolve :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E4 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2
  refine And.intro E4.2.1 ?_; refine And.intro E4.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E4.2.2.1 ?_
  refine And.intro E4.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have f47 := E4.2.2.2.2.2.2.2.1; clear E E4 E5; exact fun h => f47 (by omega)
  refine And.intro E5.2.2.2.2.1 ?_; refine And.intro E5.1 ?_; refine And.intro E5.2.1 ?_; refine And.intro E5.2.2.1 ?_
  refine And.intro E5.2.2.2.1 ?_; have := E5.2.2.2.2.2.2.1; clear E E4 E5; omega

theorem N6_dial :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) /\
        (req_scheme >= 8 -> (req_zone = 1 \/ req_zone = 2) /\ dom_untrusted = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2
  refine And.intro E3.2.2.2.2.1 ?_; refine And.intro E4.2.1 ?_; refine And.intro E3.2.2.2.2.2.1 ?_
  refine And.intro E3.2.2.2.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have f40 := E4.1; clear E E3 E4 E5; exact fun h => f40 (by omega)
  refine And.intro E4.2.2.2.2.2.2.1 ?_; refine And.intro E4.2.2.1 ?_; refine And.intro E4.2.2.2.1 ?_
  refine And.intro E4.2.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E4.2.2.2.2.2.2.2.2.1; clear E E3 E4 E5; omega
  have := E5.2.2.2.2.2.2.2.2.1; have := E5.2.2.2.2.2.2.2.2.2.1; clear E E3 E4 E5; omega

theorem N6_flow :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) /\
        (req_scheme >= 8 -> (req_zone = 1 \/ req_zone = 2) /\ dom_untrusted = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  have E5 := E4.2.2.2.2.2.2.2.2.2.2; have E7 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ ?_; have := E7.2.2.2.2.2.2.2.2.2.1; clear E E3 E4 E5 E7; omega; refine And.intro E4.1 ?_
  refine And.intro E3.2.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have f39 := E3.2.2.2.2.2.2.2.2.2.1; clear E E3 E4 E5 E7; exact fun h => f39 (by omega)
  refine And.intro E4.2.2.2.2.2.1 ?_; refine And.intro E4.2.1 ?_; refine And.intro E4.2.2.1 ?_
  refine And.intro E4.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E4.2.2.2.2.2.2.2.1; clear E E3 E4 E5 E7; omega
  have := E3.2.1; have := E5.2.2.2.2.2.2.2.1; clear E E3 E4 E5 E7; omega

/-- N6: admitted resolve, dial and flow requests respect the scheme, port and host bounds of their capability.
    -/
theorem N6_scheme_port_host :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) /\
        (req_scheme >= 8 -> (req_zone = 1 \/ req_zone = 2) /\ dom_untrusted = 0))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/ req_scheme
            = 32) /\
        aFxAndInt cap_schemes req_scheme = req_scheme /\
        1 <= cap_schemes /\
        cap_schemes <= 63 /\
        (cap_tls = 0 -> aFxAndInt cap_schemes 7 = 0) /\
        (cap_tls >= 1 -> aFxAndInt cap_schemes 56 = 0) /\
        host_match = 1 /\
        1 <= cap_pmin /\
        cap_pmin <= req_port /\
        req_port <= cap_pmax /\
        cap_pmax <= 65535 /\
        (host_ip = 1 -> cap_tls = 0 \/ cap_tls = 3) /\
        (req_scheme >= 8 -> (req_zone = 1 \/ req_zone = 2) /\ dom_untrusted = 0)) := by
  exact (And.intro N6_resolve (And.intro N6_dial N6_flow))

theorem N7_resolve :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true -> dom_untrusted = 1 ->
        aFxAndInt cap_flags 4 = 4 /\
        req_op = 1 /\
        cap_tls >= 1 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 hok hp0
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E4 := E3.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ ?_; have := E3.2.2.2.2.2.2.2.2.2.1; clear E E3 E4; omega
  refine And.intro ?_ ?_; have := E3.2.2.2.2.2.2.2.2.2.1; clear E E3 E4; omega
  have := E4.2.2.2.2.2.2.2.2.2.1; clear E E3 E4; omega

theorem N7_dial :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true -> dom_untrusted = 1 ->
        aFxAndInt cap_flags 4 = 4 /\
        req_op = 1 /\
        cap_tls >= 1 /\
        req_zone = 3 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hok hp0
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp hok
  have E3 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E5 := E3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ ?_; have := E3.2.2.1; clear E E3 E5; omega
  refine And.intro ?_ ?_; have := E3.2.2.1; clear E E3 E5; omega
  refine And.intro ?_ ?_; have := E5.2.2.2.2.2.2.2.2.2.1; clear E E3 E5; omega
  have := E5.2.2.2.2.2.2.2.2.2.1; clear E E3 E5; omega

theorem N7_flow :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      dom_untrusted = 1 -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
          cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
          host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
          flow_method path_match max_redirects = false := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hp
  refine Bool.eq_false_iff.mpr fun hok => ?_
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; clear E; omega

theorem N7_listen :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      dom_untrusted = 1 -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
          false := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hp
  refine Bool.eq_false_iff.mpr fun hok => ?_
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; clear E; omega

theorem N7_accept :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      dom_untrusted = 1 -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
          peer_zone lo_dev conn_room = false := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hp
  refine Bool.eq_false_iff.mpr fun hok => ?_
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; clear E; omega

theorem N7_admin :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      dom_untrusted = 1 -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 hp
  refine Bool.eq_false_iff.mpr fun hok => ?_
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp hok
  have := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; clear E; omega

/-- N7: an untrusted domain only issues flagged TLS requests to public endpoints and never flows, listens,
    accepts or administers. -/
theorem N7_untrusted_confinement :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->
      os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
          conn_room = true -> dom_untrusted = 1 ->
        aFxAndInt cap_flags 4 = 4 /\
        req_op = 1 /\
        cap_tls >= 1)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->
      os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room = true -> dom_untrusted = 1 ->
        aFxAndInt cap_flags 4 = 4 /\
        req_op = 1 /\
        cap_tls >= 1 /\
        req_zone = 3)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      dom_untrusted = 1 -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
          cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
          host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
          flow_method path_match max_redirects = false)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      dom_untrusted = 1 -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
          false)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      dom_untrusted = 1 -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
          peer_zone lo_dev conn_room = false)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      dom_untrusted = 1 -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
          live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
          now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) := by
  exact (And.intro N7_resolve (And.intro N7_dial (And.intro N7_flow (And.intro N7_listen (And.intro N7_accept
      N7_admin)))))

/-- N8: an admitted derivation only attenuates the live parent capability. -/
theorem N8_derive_attenuation :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->
      os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner caller_dom
          p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
          target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
          c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns
          c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact = true ->
        p_active = 1 /\
        anc_alive = 1 /\
        1 <= p_boot /\
        p_boot <= 4503599627370495 /\
        p_boot = live_boot /\
        1 <= p_owner /\
        p_owner <= 4503599627370495 /\
        p_owner = caller_dom /\
        1 <= p_gen /\
        p_gen <= 4503599627370495 /\
        p_gen = caller_gen /\
        1 <= p_net_ep /\
        p_net_ep <= 4503599627370495 /\
        p_net_ep = live_net_ep /\
        1 <= p_slot_ep /\
        p_slot_ep <= 4503599627370495 /\
        p_slot_ep = live_slot_ep /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= p_lease /\
        p_lease <= 4503599627370495 /\
        (p_lease = 0 \/ 1 <= now_ms /\ now_ms <= p_lease) /\
        quarantined = 0 /\
        now_ms >= 1 /\
        target_net_ok = 1 /\
        target_slots >= 0 /\
        target_slots < 128 /\
        p_depth >= 0 /\
        p_depth < 8 /\
        p_kind = 0 /\
        (p_ops = 1 \/ p_ops = 2 \/ p_ops = 3) /\
        (c_ops = 1 \/ c_ops = 2 \/ c_ops = 3) /\
        aFxAndInt c_ops p_ops = c_ops /\
        aFxAndInt p_meta 1 = 1 /\
        aFxAndInt c_meta p_meta = c_meta /\
        aFxAndInt p_flags 3 = 0 /\
        aFxAndInt c_flags 2 = 0 /\
        (aFxAndInt p_flags 4 = 4 -> aFxAndInt c_flags 4 = 4) /\
        (aFxAndInt c_flags 1 = 1 -> c_meta = 0 /\ c_host_exact = 1 /\ c_ops = 1 /\ c_schemes = 1 /\ c_conns =
            1 /\ c_redir = 0) /\
        1 <= c_sinks /\
        aFxAndInt c_sinks 39 = 0 /\
        aFxAndInt c_sinks p_sinks = c_sinks /\
        c_zones >= 1 /\
        aFxAndInt c_zones p_zones = c_zones /\
        1 <= c_schemes /\
        aFxAndInt c_schemes p_schemes = c_schemes /\
        (p_tls = 0 -> aFxAndInt c_schemes 7 = 0) /\
        (p_tls >= 1 -> aFxAndInt c_schemes 56 = 0) /\
        (p_tls = 0 -> aFxAndInt p_schemes 7 = 0) /\
        (p_tls >= 1 -> aFxAndInt p_schemes 56 = 0) /\
        p_pmin <= c_pmin /\
        c_pmin <= c_pmax /\
        c_pmax <= p_pmax /\
        p_pmax <= 65535 /\
        1 <= c_conns /\
        c_conns <= p_conns /\
        p_conns <= 65535 /\
        0 <= c_redir /\
        c_redir <= p_redir /\
        p_redir <= 5 /\
        0 <= c_req /\
        c_req <= p_req /\
        p_req <= 4503599627370495 /\
        0 <= c_resp /\
        c_resp <= p_resp /\
        p_resp <= 4503599627370495 /\
        (p_lease > 0 -> 1 <= c_lease /\ c_lease <= p_lease) /\
        (c_lease > 0 -> now_ms <= c_lease) /\
        host_narrow_ok = 1 /\
        (target_untrusted = 1 -> aFxAndInt c_flags 4 = 4 /\ c_meta = 0 /\ c_ops = 1 /\ c_zones = 4 /\ c_sinks
            = 16 /\ p_tls >= 1 /\ c_host_exact = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 hok
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  have E4 := E3.2.2.2.2.2.2.2.2.2.2; have E5 := E4.2.2.2.2.2.2.2.2.2.2; have E6 := E5.2.2.2.2.2.2.2.2.2.2
  have E7 := E6.2.2.2.2.2.2.2.2.2.2; have E8 := E7.2.2.2.2.2.2.2.2.2.2; have E9 := E8.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_; refine And.intro E1.2.1 ?_
  refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_
  refine And.intro E2.2.1 ?_; refine And.intro E2.2.2.1 ?_; refine And.intro E2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E3.1 ?_
  refine And.intro ?_ ?_; have := E3.2.1; have := E3.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro ?_ ?_; have := E3.2.2.2.1; have := E3.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro E3.2.2.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E4.2.1 ?_
  refine And.intro E4.2.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E4.2.2.2.2.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro ?_ ?_; have f49 := E4.2.2.2.2.2.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9
  exact fun h => f49.elim (fun h0 => absurd h0 (by omega)) id
  refine And.intro ?_ ?_; have := E5.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro ?_ ?_; exact (sinks_shape_of E5.2.1).2; refine And.intro E5.2.2.1 ?_
  refine And.intro E5.2.2.2.2.2.1 ?_; refine And.intro E5.2.2.2.2.2.2.2.1 ?_; refine And.intro E6.2.2.2.2.1 ?_
  refine And.intro E7.1 ?_; refine And.intro E6.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have f69 := E6.2.2.2.2.2.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9
  exact fun h => f69 (by omega); refine And.intro E6.2.2.1 ?_
  refine And.intro ?_ ?_; have f63 := E6.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; exact fun h => f63 (by omega)
  refine And.intro E7.2.2.1 ?_; refine And.intro E7.2.2.2.1 ?_; refine And.intro E7.2.2.2.2.1 ?_
  refine And.intro E7.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E7.2.2.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro E7.2.2.2.2.2.2.2.1 ?_; refine And.intro E7.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E7.2.2.2.2.2.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro E8.1 ?_; refine And.intro E8.2.1 ?_
  refine And.intro ?_ ?_; have := E8.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega; refine And.intro E8.2.2.2.1 ?_
  refine And.intro E8.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E8.2.2.2.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro E8.2.2.2.2.2.2.2.1 ?_; refine And.intro E8.2.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E9.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro ?_ ?_; have := E9.2.2.2.1; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9; omega
  refine And.intro E9.2.2.2.2.1 ?_
  have f96 := E9.2.2.2.2.2.2; clear E E1 E2 E3 E4 E5 E6 E7 E8 E9
  exact fun h => f96.elim (fun h0 => absurd h0 (by omega)) id

theorem N10_tx :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        anc_alive = 1 /\
        (s_oneshot = 1 \/ slot_active = 1) /\
        1 <= s_slot_ep /\
        s_slot_ep <= 4503599627370495 /\
        s_slot_ep = live_slot_ep /\
        1 <= s_boot /\
        s_boot <= 4503599627370495 /\
        s_boot = live_boot /\
        1 <= s_owner /\
        s_owner <= 4503599627370495 /\
        s_owner = caller_dom /\
        1 <= s_gen /\
        s_gen <= 4503599627370495 /\
        s_gen = caller_gen /\
        1 <= s_net_ep /\
        s_net_ep <= 4503599627370495 /\
        s_net_ep = live_net_ep /\
        1 <= s_ifc_ep /\
        s_ifc_ep <= 4503599627370495 /\
        s_ifc_ep = live_ifc_ep /\
        ifc_up = 1 /\
        conn_open = 1 /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= s_lease /\
        s_lease <= 4503599627370495 /\
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
        quarantined = 0 /\
        1 <= chunk_len /\
        chunk_len <= 65536 /\
        0 <= bytes_sent /\
        bytes_sent <= bytes_sent + chunk_len /\
        bytes_sent + chunk_len <= max_bytes /\
        max_bytes <= 4503599627370495 /\
        (s_sink = 8 \/ s_sink = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> s_sink = 8) /\
        aFxAndInt dom_sinks s_sink = s_sink := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hok
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  have E4 := E3.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.2.2.1 ?_; refine And.intro E.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_
  refine And.intro E1.2.1 ?_; refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_; refine And.intro E2.2.1 ?_
  refine And.intro E2.2.2.1 ?_; refine And.intro E2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E4.2.2.2.2.1 ?_
  refine And.intro E4.2.2.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E3.2.2.2.2.2.2.2.2.2.1; have := E4.1; have := E4.2.1; have := E4.2.2.1
  have := E4.2.2.2.1; have := E4.2.2.2.2.1; have := E4.2.2.2.2.2.1; have := E4.2.2.2.2.2.2; clear E E1 E2 E3 E4; omega
  refine And.intro ?_ ?_; have := E3.2.2.2.2.2.2.2.2.2.1; have := E4.1; have := E4.2.1; have := E4.2.2.1
  have := E4.2.2.2.1; have := E4.2.2.2.2.1; have := E4.2.2.2.2.2.1; have := E4.2.2.2.2.2.2; clear E E1 E2 E3 E4; omega
  refine And.intro E4.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.1 ?_; refine And.intro E3.1 ?_
  refine And.intro E3.2.1 ?_; refine And.intro E3.2.2.1 ?_; refine And.intro E3.2.2.2.1 ?_
  refine And.intro E3.2.2.2.2.2.2.2.1 ?_; exact E3.2.2.2.2.2.2.2.2.1

theorem N10_rx :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        anc_alive = 1 /\
        (s_oneshot = 1 \/ slot_active = 1) /\
        1 <= s_slot_ep /\
        s_slot_ep <= 4503599627370495 /\
        s_slot_ep = live_slot_ep /\
        1 <= s_boot /\
        s_boot <= 4503599627370495 /\
        s_boot = live_boot /\
        1 <= s_owner /\
        s_owner <= 4503599627370495 /\
        s_owner = caller_dom /\
        1 <= s_gen /\
        s_gen <= 4503599627370495 /\
        s_gen = caller_gen /\
        1 <= s_net_ep /\
        s_net_ep <= 4503599627370495 /\
        s_net_ep = live_net_ep /\
        1 <= s_ifc_ep /\
        s_ifc_ep <= 4503599627370495 /\
        s_ifc_ep = live_ifc_ep /\
        ifc_up = 1 /\
        conn_open = 1 /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= s_lease /\
        s_lease <= 4503599627370495 /\
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
        quarantined = 0 /\
        1 <= chunk_len /\
        chunk_len <= 65536 /\
        0 <= bytes_recv /\
        bytes_recv <= bytes_recv + chunk_len /\
        bytes_recv + chunk_len <= max_bytes /\
        max_bytes <= 4503599627370495 /\
        0 <= in_cls /\
        in_cls <= 3 /\
        0 <= in_sinks /\
        in_sinks <= 63 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp hok
  have E1 := E.2.2.2.2.2.2.2.2.2.2; have E2 := E1.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  have E4 := E3.2.2.2.2.2.2.2.2.2.2
  refine And.intro E.1 ?_; refine And.intro E.2.2.2.1 ?_; refine And.intro E.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.1 ?_
  refine And.intro E1.2.1 ?_; refine And.intro E1.2.2.1 ?_; refine And.intro E1.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.1 ?_; refine And.intro E1.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E1.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.1 ?_; refine And.intro E2.2.1 ?_
  refine And.intro E2.2.2.1 ?_; refine And.intro E2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E3.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E4.1 ?_; refine And.intro E3.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have := E3.2.2.2.2.1; have := E3.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.1
  have := E3.2.2.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.2.2.2.1; have := E4.1; have := E4.2
  clear E E1 E2 E3 E4; omega
  refine And.intro ?_ ?_; have := E3.2.2.2.2.1; have := E3.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.1
  have := E3.2.2.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.2.2.1; have := E3.2.2.2.2.2.2.2.2.2.1; have := E4.1; have := E4.2
  clear E E1 E2 E3 E4; omega; refine And.intro E3.2.2.2.2.2.2.2.1 ?_; refine And.intro E3.1 ?_
  refine And.intro E3.2.1 ?_; refine And.intro E3.2.2.1 ?_; exact E3.2.2.2.1

/-- N10: every admitted TX or RX chunk belongs to a live stream and stays inside its byte budget. -/
theorem N10_stream_liveness_and_quota :
    (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->
      os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len
          max_bytes = true ->
        anc_alive = 1 /\
        (s_oneshot = 1 \/ slot_active = 1) /\
        1 <= s_slot_ep /\
        s_slot_ep <= 4503599627370495 /\
        s_slot_ep = live_slot_ep /\
        1 <= s_boot /\
        s_boot <= 4503599627370495 /\
        s_boot = live_boot /\
        1 <= s_owner /\
        s_owner <= 4503599627370495 /\
        s_owner = caller_dom /\
        1 <= s_gen /\
        s_gen <= 4503599627370495 /\
        s_gen = caller_gen /\
        1 <= s_net_ep /\
        s_net_ep <= 4503599627370495 /\
        s_net_ep = live_net_ep /\
        1 <= s_ifc_ep /\
        s_ifc_ep <= 4503599627370495 /\
        s_ifc_ep = live_ifc_ep /\
        ifc_up = 1 /\
        conn_open = 1 /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= s_lease /\
        s_lease <= 4503599627370495 /\
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
        quarantined = 0 /\
        1 <= chunk_len /\
        chunk_len <= 65536 /\
        0 <= bytes_sent /\
        bytes_sent <= bytes_sent + chunk_len /\
        bytes_sent + chunk_len <= max_bytes /\
        max_bytes <= 4503599627370495 /\
        (s_sink = 8 \/ s_sink = 16) /\
        0 <= dom_hwm /\
        dom_hwm <= 2 /\
        0 <= dom_fhwm /\
        dom_fhwm <= 1 /\
        (dom_hwm = 2 -> s_sink = 8) /\
        aFxAndInt dom_sinks s_sink = s_sink)
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->
      os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot
          live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up
          conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len max_bytes = true ->
        anc_alive = 1 /\
        (s_oneshot = 1 \/ slot_active = 1) /\
        1 <= s_slot_ep /\
        s_slot_ep <= 4503599627370495 /\
        s_slot_ep = live_slot_ep /\
        1 <= s_boot /\
        s_boot <= 4503599627370495 /\
        s_boot = live_boot /\
        1 <= s_owner /\
        s_owner <= 4503599627370495 /\
        s_owner = caller_dom /\
        1 <= s_gen /\
        s_gen <= 4503599627370495 /\
        s_gen = caller_gen /\
        1 <= s_net_ep /\
        s_net_ep <= 4503599627370495 /\
        s_net_ep = live_net_ep /\
        1 <= s_ifc_ep /\
        s_ifc_ep <= 4503599627370495 /\
        s_ifc_ep = live_ifc_ep /\
        ifc_up = 1 /\
        conn_open = 1 /\
        0 <= now_ms /\
        now_ms <= 4503599627370495 /\
        0 <= s_lease /\
        s_lease <= 4503599627370495 /\
        (s_lease = 0 \/ 1 <= now_ms /\ now_ms <= s_lease) /\
        quarantined = 0 /\
        1 <= chunk_len /\
        chunk_len <= 65536 /\
        0 <= bytes_recv /\
        bytes_recv <= bytes_recv + chunk_len /\
        bytes_recv + chunk_len <= max_bytes /\
        max_bytes <= 4503599627370495 /\
        0 <= in_cls /\
        in_cls <= 3 /\
        0 <= in_sinks /\
        in_sinks <= 63) := by
  exact (And.intro N10_tx N10_rx)

/-- N11: an admitted flow is an admitted FLOW dial paired with a pinned picker ObjectCap of bounded size. -/
theorem N11_flow_pairing :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->
      os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones
          cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip lo_dev
          conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method
          path_match max_redirects = true ->
        os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax 2 req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room = true /\
        fs_cap_kind = 2 /\
        aFxAndInt fs_cap_flags 3 = 3 /\
        fs_cid_pinned = 1 /\
        fs_req_sink = 16 /\
        os_net_access_os_net_zone_sink_typed req_zone = 16 /\
        req_scheme = 1 /\
        0 <= obj_size /\
        obj_size <= max_req_bytes /\
        max_req_bytes <= 4503599627370495 /\
        (flow_method = 1 \/ flow_method = 2) /\
        path_match = 1 /\
        max_redirects = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
    h38 h39 h40 h41 h42 h43 h44 hok
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp hok
  have E5 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have E7 := E5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E8 := E7.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ ?_; unfold os_net_access_os_net_flow_allowed_core_typed at hok; exact (dite_false_iff.mp hok).1
  refine And.intro E7.2.2.1 ?_; refine And.intro E7.2.2.2.2.2.1 ?_; refine And.intro E7.2.2.2.2.2.2.1 ?_
  refine And.intro E7.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E7.2.2.2.2.2.2.2.1 ?_
  refine And.intro E7.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E8.1 ?_; refine And.intro E8.2.2.2.2.1 ?_
  refine And.intro E8.2.2.2.1 ?_; refine And.intro E8.2.2.2.2.2.1 ?_; refine And.intro E8.2.2.2.2.2.2.1 ?_
  exact E8.2.2.2.2.2.2.2

theorem N12_quota :
    forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        0 <= cur /\
        0 <= delta /\
        cur + delta <= limit /\
        limit <= 4503599627370495 := by
  intro _ _ _ h1 h2 h3 hok
  have E := (quotak_iff h1 h2 h3).mp hok
  refine And.intro E.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro ?_ ?_; have := E.2.2.2.2.2.2.2; clear E; omega
  exact E.2.2.2.2.2.1

theorem N12_chunk :
    forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        0 <= cur /\
        0 <= len /\
        cur + len <= limit /\
        limit <= 4503599627370495 := by
  intro _ _ _ h1 h2 h3 hok
  have E := (chunkk_iff h1 h2 h3).mp hok
  refine And.intro E.1 ?_; refine And.intro ?_ ?_; have := E.2.2.2.2.2.1; clear E; omega
  refine And.intro ?_ ?_; have := E.2.2.2.2.2.2.2; clear E; omega; exact E.2.2.2.1

/-- N12: quota and chunk admission never overflow the limit in exact Int arithmetic. -/
theorem N12_quota_no_overflow :
    (forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->
      os_net_access_os_net_quota_admit_typed cur delta limit = true ->
        0 <= cur /\
        0 <= delta /\
        cur + delta <= limit /\
        limit <= 4503599627370495)
    /\ (forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->
      os_net_access_os_net_chunk_admit_typed cur len limit = true ->
        0 <= cur /\
        0 <= len /\
        cur + len <= limit /\
        limit <= 4503599627370495) := by
  exact (And.intro N12_quota N12_chunk)

theorem N14_listen :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        dom_untrusted = 0 /\
        cap_kind = 1 /\
        (cap_ops = 4 \/ cap_ops = 12) /\
        req_op = 4 /\
        cap_flags = 0 /\
        cap_tls = 0 /\
        (req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32) /\
        (bind_zone = 1 \/ bind_zone = 2) /\
        1 <= bind_zone /\
        bind_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone /\
        (bind_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (bind_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone /\
        listen_room >= 1 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hok
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  have E4 := E3.2.2.2.2.2.2.2.2.2.2; have E5 := E4.2.2.2.2.2.2.2.2.2.2
  refine And.intro E2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; have f29 := E2.2.2.2.2.2.2.2.2.2.1; have f30 := E3.1; have f31 := E3.2.1; have f32 := E3.2.2.1
  have f35 := E3.2.2.2.2.2.1; have f37 := E3.2.2.2.2.2.2.2.1; clear E E2 E3 E4 E5
  have p := plain_cases f31 f32 (f35 f29)
  rcases f30 with h | h | h | h | h | h <;> first
    | omega
    | (rw [h] at f37; first | exact absurd f37 p.2.1 | exact absurd f37 p.2.2.1 | exact absurd f37 p.2.2.2)
  refine And.intro E4.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E4.2.2.1 ?_; refine And.intro E4.2.2.2.1 ?_
  refine And.intro E4.2.2.2.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; exact fun h => (And.intro (E4.2.2.2.2.2.2.2.2.1 h) E2.2.2.2.1)
  refine And.intro ?_ ?_; exact fun _ => E2.2.2.2.1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).2; refine And.intro E5.1 ?_; exact E5.2.1

theorem N14_accept :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        dom_untrusted = 0 /\
        cap_kind = 1 /\
        cap_ops = 12 /\
        cap_flags = 0 /\
        lsn_open = 1 /\
        (peer_zone = 1 \/ peer_zone = 2) /\
        1 <= peer_zone /\
        peer_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone /\
        (peer_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (peer_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone /\
        conn_room >= 1 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25 hok
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  refine And.intro E2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.1 ?_; refine And.intro E3.2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E3.1 ?_; refine And.intro E3.2.2.2.2.1 ?_
  refine And.intro ?_ ?_; exact fun h => (And.intro (E3.2.2.2.2.2.1 h) E2.2.2.2.1)
  refine And.intro ?_ ?_; exact fun _ => E2.2.2.2.1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).1
  refine And.intro ?_ ?_; exact (sinks_shape_of E2.2.2.2.2.2.2.2.2.1).2; refine And.intro E3.2.2.2.2.2.2.2.1 ?_
  exact E3.2.2.2.2.2.2.2.2.1

/-- N14: the reserved listen and accept roots only admit trusted PLAIN LAN or loopback listeners. -/
theorem N14_listen_accept :
    (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->
      os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
          cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = true ->
        dom_untrusted = 0 /\
        cap_kind = 1 /\
        (cap_ops = 4 \/ cap_ops = 12) /\
        req_op = 4 /\
        cap_flags = 0 /\
        cap_tls = 0 /\
        (req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32) /\
        (bind_zone = 1 \/ bind_zone = 2) /\
        1 <= bind_zone /\
        bind_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed bind_zone) =
            os_net_access_os_net_zone_bit_typed bind_zone /\
        (bind_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (bind_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed bind_zone) =
            os_net_access_os_net_zone_sink_typed bind_zone /\
        listen_room >= 1)
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->
      os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
          conn_room = true ->
        dom_untrusted = 0 /\
        cap_kind = 1 /\
        cap_ops = 12 /\
        cap_flags = 0 /\
        lsn_open = 1 /\
        (peer_zone = 1 \/ peer_zone = 2) /\
        1 <= peer_zone /\
        peer_zone <= 3 /\
        aFxAndInt cap_zones (os_net_access_os_net_zone_bit_typed peer_zone) =
            os_net_access_os_net_zone_bit_typed peer_zone /\
        (peer_zone = 1 -> lo_dev = 1 /\ dom_untrusted = 0) /\
        (peer_zone = 2 -> dom_untrusted = 0) /\
        1 <= cap_sinks /\
        aFxAndInt cap_sinks 39 = 0 /\
        aFxAndInt cap_sinks (os_net_access_os_net_zone_sink_typed peer_zone) =
            os_net_access_os_net_zone_sink_typed peer_zone /\
        conn_room >= 1) := by
  exact (And.intro N14_listen N14_accept)

/-- N15: only the supervisor domains administer the network, and only reset while quarantined. -/
theorem N15_admin_supervisor_only :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->
      os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
          caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
          quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = true ->
        (caller_dom = 1 \/ caller_dom = 2) /\
        dom_untrusted = 0 /\
        cap_kind = 2 /\
        cap_ops = 16 /\
        req_op = 16 /\
        cap_flags = 0 /\
        (quarantined = 1 -> reset_op = 1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 hok
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp hok
  have E2 := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have E3 := E2.2.2.2.2.2.2.2.2.2.2
  refine And.intro E2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.1 ?_
  refine And.intro E2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E2.2.2.2.2.2.2.2.2.2.1 ?_; refine And.intro E3 ?_
  have := E2.2.2.2.2.1; clear E E2 E3; omega

/-- N18: revocation needs the owner, a revoking ancestor, or a supervisor domain. -/
theorem N18_revoke_authority :
    forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61 caller_live ->
        inFix61 slot_owner -> inFix61 anc_revoker ->
      os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker = true ->
        1 <= caller_dom /\
        caller_dom <= 4503599627370495 /\
        caller_live = 1 /\
        1 <= slot_owner /\
        slot_owner <= 4503599627370495 /\
        (caller_dom = slot_owner \/ anc_revoker = 1 \/ caller_dom = 1 \/ caller_dom = 2) := by
  intro _ _ _ _ h1 h2 h3 h4 hok
  have E := (revoke_iff h1 h2 h3 h4).mp hok
  refine And.intro E.1 ?_; refine And.intro E.2.1 ?_; refine And.intro E.2.2.1 ?_; refine And.intro E.2.2.2.1 ?_
  refine And.intro E.2.2.2.2.1 ?_; have := E.2.2.2.2.2.2; clear E; omega


-- ===========================================================================
-- 8. N16 deny-by-default outer bounds (Appendix A.7 middle column)
-- ===========================================================================

theorem N16_chain_alive :
    forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->

        (Not (0 <= depth /\ depth <= 8) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6
            h7 = false) /\
        (Not (h0 = 0 \/ h0 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h1 = 0 \/ h1 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h2 = 0 \/ h2 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h3 = 0 \/ h3 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h4 = 0 \/ h4 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h5 = 0 \/ h5 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h6 = 0 \/ h6 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h7 = 0 \/ h7 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) := by
  intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9
  have E := (chain_iff h1 h2 h3 h4 h5 h6 h7 h8 h9).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  have := (E hok).1; have := (E hok).2.1; have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; have := (E1 hok).2.1
  have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2; omega
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; omega; have := (E hok).2.2.2.2.1; have := (E hok).2.2.2.2.2.1; omega
  have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; omega
  have := (E1 hok).1; have := (E1 hok).2.1; omega; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; omega
  have := (E1 hok).2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2; omega

theorem N16_prov_ok :
    forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->

        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm
            dom_sinks req_sink = false) /\
        (Not (req_sink = 8 \/ req_sink = 16) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) := by
  intro _ _ _ _ h1 h2 h3 h4
  have E := (provk_iff h1 h2 h3 h4).mp
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact And.intro (E hok).1 (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  exact And.intro (E hok).2.2.2.2.1 (E hok).2.2.2.2.2.1; exact (E hok).2.2.2.2.2.2.1

theorem N16_zone_ok :
    forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted ->
        inFix61 lo_dev ->

        (Not (1 <= zone /\ zone <= 3) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev =
            false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted
            lo_dev = false) /\
        (Not (untrusted = 0 \/ untrusted = 1) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted
            lo_dev = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev
            = false) := by
  intro _ _ _ _ h1 h2 h3 h4
  have E := (zonek_iff h1 h2 h3 h4).mp
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact And.intro (E hok).1 (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1; exact (E hok).2.2.2.2.1
  exact (E hok).2.2.2.2.2.1

theorem N16_cap_live_nq :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->

        (Not (cap_active = 1) -> os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp =
            false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have E := (livenqk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1

theorem N16_cap_live :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->

        (Not (cap_active = 1) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
            lease_exp quarantined = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
            lease_exp quarantined = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have E := (livek_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2

theorem N16_quota_admit :
    forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->

        (Not (0 <= cur /\ cur <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta limit =
            false) /\
        (Not (0 <= delta /\ delta <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta
            limit = false) /\
        (Not (0 <= limit /\ limit <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta
            limit = false) := by
  intro _ _ _ h1 h2 h3
  have E := (quotak_iff h1 h2 h3).mp
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact And.intro (E hok).1 (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  exact And.intro (E hok).2.2.2.2.1 (E hok).2.2.2.2.2.1

theorem N16_chunk_admit :
    forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->

        (Not (0 <= cur /\ cur <= 4503599627370495) -> os_net_access_os_net_chunk_admit_typed cur len limit =
            false) /\
        (Not (1 <= len /\ len <= 65536) -> os_net_access_os_net_chunk_admit_typed cur len limit = false) /\
        (Not (0 <= limit /\ limit <= 4503599627370495) -> os_net_access_os_net_chunk_admit_typed cur len limit
            = false) := by
  intro _ _ _ h1 h2 h3
  have E := (chunkk_iff h1 h2 h3).mp
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact And.intro (E hok).1 (E hok).2.1; exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  exact And.intro (E hok).2.2.1 (E hok).2.2.2.1

theorem N16_flow_pair_ok :
    forall (fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes
        flow_method path_match max_redirects : Int), inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61
        fs_cid_pinned -> inFix61 fs_req_sink -> inFix61 net_req_sink -> inFix61 req_scheme -> inFix61 obj_size
        -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61 max_redirects ->

        (Not (fs_cap_kind = 2) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (fs_cap_flags = 3 \/ fs_cap_flags = 7) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind
            fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method
            path_match max_redirects = false) /\
        (Not (fs_cid_pinned = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (fs_req_sink = 16) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (net_req_sink = 16) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (req_scheme = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (0 <= obj_size /\ obj_size <= 4503599627370495) -> os_net_access_os_net_flow_pair_ok_typed
            fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= max_req_bytes /\ max_req_bytes <= 4503599627370495) ->
            os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            net_req_sink req_scheme obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (flow_method = 1 \/ flow_method = 2) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind
            fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method
            path_match max_redirects = false) /\
        (Not (path_match = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (max_redirects = 0) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have E := (pair_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1
  have f1 := (E hok).2.1; have f2 := (E hok).2.2.1; have f3 := (E hok).2.2.2.1; exact fsflags3_cases f1 f2 f3
  exact (E hok).2.2.2.2.1; exact (E hok).2.2.2.2.2.2.1; exact (E hok).2.2.2.2.2.1; exact (E hok).2.2.2.2.2.2.2.1
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1; exact And.intro (E1 hok).1 (E1 hok).2.1
  exact (E1 hok).2.2.2.1; exact (E1 hok).2.2.2.2.1; exact (E1 hok).2.2.2.2.2

theorem N16_resolve :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            host_match host_ip needs_query conn_room = false) /\
        (Not (dom_untrusted = 0 \/ dom_untrusted = 1) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 4) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 4) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (cap_ops = 1 \/ cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_schemes /\ cap_schemes <= 63) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (req_op = 1 \/ req_op = 2) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (needs_query = 0 \/ needs_query = 1) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
  have E := (resolve_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  have E5 := fun h => (E4 h).2.2.2.2.2.2.2.2.2.2; have E6 := fun h => (E5 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1; exact (E2 hok).2.2.2.1
  exact And.intro (E2 hok).2.2.2.2.2.1 (E2 hok).2.2.2.2.2.2.1
  exact And.intro (E2 hok).2.2.2.2.2.2.2.1 (E2 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E2 hok).2.2.2.2.2.2.2.2.2.1 (E3 hok).1; exact (E3 hok).2.1
  have := (E3 hok).2.2.1; have := (E3 hok).2.2.2.1; have := (E3 hok).2.2.2.2.2.1; omega
  have f36 := (E3 hok).2.2.2.2.2.2.1; have f37 := (E3 hok).2.2.2.2.2.2.2.1; have f38 := (E3 hok).2.2.2.2.2.2.2.2.1
  exact flags2_cases f36 f37 f38; exact (E4 hok).1; exact And.intro (E4 hok).2.2.1 (E4 hok).2.2.2.1
  exact And.intro (E4 hok).2.2.2.2.1 (E4 hok).2.2.2.2.2.1
  have := (E5 hok).1; have := (E5 hok).2.1; have := (E5 hok).2.2.1; have := (E5 hok).2.2.2.1; omega
  have := (E5 hok).1; have := (E5 hok).2.1; have := (E5 hok).2.2.1; have := (E5 hok).2.2.2.1; omega
  exact (E3 hok).2.2.2.2.1; exact (E4 hok).2.1
  have := (E5 hok).1; have := (E5 hok).2.1; have := (E5 hok).2.2.1; have := (E5 hok).2.2.2.1; omega
  exact (E5 hok).2.2.2.2.1; exact (E5 hok).2.2.2.2.2.1; exact (E2 hok).2.2.2.2.1
  have := (E5 hok).2.2.2.2.2.2.2.2.1; have := (E5 hok).2.2.2.2.2.2.2.2.2.1; have := (E6 hok); omega

theorem N16_dial :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (dom_untrusted = 0 \/ dom_untrusted = 1) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_ops = 1 \/ cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_schemes /\ cap_schemes <= 63) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (req_op = 1 \/ req_op = 2) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= req_zone /\ req_zone <= 3) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36
  have E := (dial_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  have E5 := fun h => (E4 h).2.2.2.2.2.2.2.2.2.2; have E6 := fun h => (E5 h).2.2.2.2.2.2.2.2.2.2
  have E7 := fun h => (E6 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1; exact (E2 hok).2.2.2.1
  exact And.intro (E6 hok).2.1 (E6 hok).2.2.1; exact And.intro (E6 hok).2.2.2.1 (E6 hok).2.2.2.2.1
  exact And.intro (E6 hok).2.2.2.2.2.1 (E6 hok).2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.1
  have := (E2 hok).2.2.2.2.2.1; have := (E2 hok).2.2.2.2.2.2.1; have := (E2 hok).2.2.2.2.2.2.2.2.1; omega
  have f29 := (E2 hok).2.2.2.2.2.2.2.2.2.1; have f30 := (E3 hok).1; have f31 := (E3 hok).2.1
  exact flags2_cases f29 f30 f31; exact (E3 hok).2.2.2.1; exact And.intro (E5 hok).2.1 (E5 hok).2.2.1
  exact And.intro (E3 hok).2.2.2.2.2.1 (E3 hok).2.2.2.2.2.2.1
  exact And.intro (E3 hok).2.2.2.2.2.2.2.1 (E3 hok).2.2.2.2.2.2.2.2.1
  have := (E4 hok).2.2.1; have := (E4 hok).2.2.2.1; have := (E4 hok).2.2.2.2.1; have := (E4 hok).2.2.2.2.2.1; omega
  have := (E4 hok).2.2.1; have := (E4 hok).2.2.2.1; have := (E4 hok).2.2.2.2.1; have := (E4 hok).2.2.2.2.2.1; omega
  exact (E2 hok).2.2.2.2.2.2.2.1; exact (E3 hok).2.2.2.2.1
  have := (E4 hok).2.2.1; have := (E4 hok).2.2.2.1; have := (E4 hok).2.2.2.2.1; have := (E4 hok).2.2.2.2.2.1; omega
  exact And.intro (E4 hok).2.2.2.2.2.2.2.2.2.1 (E5 hok).1; exact (E4 hok).2.2.2.2.2.2.1; exact (E4 hok).2.2.2.2.2.2.2.1
  exact (E5 hok).2.2.2.2.1; have := (E7 hok).1; have := (E7 hok).2.1; have := (E7 hok).2.2; omega

theorem N16_flow :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->

        (Not (cap_active = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (cap_sinks = 16 \/ cap_sinks = 24) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (2 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_schemes = 1 \/ cap_schemes = 3 \/ cap_schemes = 5 \/ cap_schemes = 7) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (req_scheme = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (req_zone = 2 \/ req_zone = 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (fs_cap_kind = 2) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (fs_cap_flags = 3 \/ fs_cap_flags = 7) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (fs_cid_pinned = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (fs_req_sink = 16) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= obj_size /\ obj_size <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= max_req_bytes /\ max_req_bytes <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (flow_method = 1 \/ flow_method = 2) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (path_match = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (max_redirects = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cap_tls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
    h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36
    h37 h38 h39 h40 h41 h42 h43 h44
  have E := (flow_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  have E5 := fun h => (E4 h).2.2.2.2.2.2.2.2.2.2; have E6 := fun h => (E5 h).2.2.2.2.2.2.2.2.2.2
  have E7 := fun h => (E6 h).2.2.2.2.2.2.2.2.2.2; have E8 := fun h => (E7 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1; exact (E3 hok).2.1
  have := (E6 hok).1; have := (E6 hok).2.1; have := (E6 hok).2.2.2.2.2.2.2.1; have := (E7 hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E6 hok).2.2.1 (E6 hok).2.2.2.1; exact And.intro (E6 hok).2.2.2.2.1 (E6 hok).2.2.2.2.2.1
  exact (E2 hok).2.2.2.2.1
  have f25 := (E2 hok).2.2.2.2.2.1; have f26 := (E2 hok).2.2.2.2.2.2.1; have f27 := (E2 hok).2.2.2.2.2.2.2.1
  exact ops2_cases f25 f26 f27
  have f28 := (E2 hok).2.2.2.2.2.2.2.2.1; have f29 := (E2 hok).2.2.2.2.2.2.2.2.2.1; have f30 := (E3 hok).1
  exact flags2_cases f28 f29 f30
  have f32 := (E3 hok).2.2.1; have f59 := (E5 hok).2.2.2.2.2.2.2.2.2.1; have f77 := (E7 hok).2.2.2.2.2.2.2.1
  rw [f77] at f59; exact sinks16_cases f32 f59
  have f50 := (E5 hok).1; have f51 := (E5 hok).2.1; have f54 := (E5 hok).2.2.2.2.1; have f77 := (E7 hok).2.2.2.2.2.2.2.1
  rcases zs16 h31 f77 with h | h <;> rw [h] at f54 <;> first
    | (rw [zb_2] at f54; exact (And.intro (zones_ge2 f50 f51 (Or.inl f54)) f51))
    | (rw [zb_3] at f54; exact (And.intro (zones_ge2 f50 f51 (Or.inr f54)) f51))
  have f34 := (E3 hok).2.2.2.2.1; have f35 := (E3 hok).2.2.2.2.2.1; have f38 := (E3 hok).2.2.2.2.2.2.2.2.1
  have f39 := (E3 hok).2.2.2.2.2.2.2.2.2.1; have f40 := (E4 hok).1; have f79 := (E7 hok).2.2.2.2.2.2.2.2.2.1
  rw [f79] at f40; exact (scheme1_cases f34 f35 f40).2 (f39 (fun h0 => (scheme1_cases f34 f35 f40).1 (f38 h0)))
  have f34 := (E3 hok).2.2.2.2.1; have f35 := (E3 hok).2.2.2.2.2.1; have := (E3 hok).2.2.2.2.2.2.1
  have := (E3 hok).2.2.2.2.2.2.2.1; have f38 := (E3 hok).2.2.2.2.2.2.2.2.1; have f40 := (E4 hok).1
  have f79 := (E7 hok).2.2.2.2.2.2.2.2.2.1; rw [f79] at f40
  have hne : Ne cap_tls 0 := fun h0 => (scheme1_cases f34 f35 f40).1 (f38 h0); omega
  have := (E4 hok).2.1; have := (E4 hok).2.2.1; have := (E4 hok).2.2.2.1; have := (E4 hok).2.2.2.2.1; omega
  have := (E4 hok).2.1; have := (E4 hok).2.2.1; have := (E4 hok).2.2.2.1; have := (E4 hok).2.2.2.2.1; omega
  exact (E7 hok).2.2.2.2.2.2.2.2.2.1
  have := (E4 hok).2.1; have := (E4 hok).2.2.1; have := (E4 hok).2.2.2.1; have := (E4 hok).2.2.2.2.1; omega
  have f77 := (E7 hok).2.2.2.2.2.2.2.1; exact zs16 h31 f77; exact (E4 hok).2.2.2.2.2.1; exact (E4 hok).2.2.2.2.2.2.1
  exact (E5 hok).2.2.2.1; have := (E6 hok).2.2.2.2.2.2.2.2.2.1; have := (E7 hok).1; have := (E7 hok).2.1; omega
  exact (E7 hok).2.2.1
  have f73 := (E7 hok).2.2.2.1; have f74 := (E7 hok).2.2.2.2.1; have f75 := (E7 hok).2.2.2.2.2.1
  exact fsflags3_cases f73 f74 f75; exact (E7 hok).2.2.2.2.2.2.1; exact (E7 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E8 hok).1 (E8 hok).2.1; exact And.intro (E8 hok).2.2.1 (E8 hok).2.2.2.1; exact (E8 hok).2.2.2.2.2.1
  exact (E8 hok).2.2.2.2.2.2.1; exact (E8 hok).2.2.2.2.2.2.2

theorem N16_session :
    forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed : Int),
        inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61 chain_ok ->
        inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61 resumed ->

        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver
            chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (kex_policy = 0 \/ kex_policy = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (tls_ver = 0 \/ tls_ver = 13) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (chain_ok = 0 \/ chain_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (san_ok = 0 \/ san_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy
            tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (pin_ok = 0 \/ pin_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy
            tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (kex_hybrid = 0 \/ kex_hybrid = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (alpn_ok = 0 \/ alpn_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (resumed = 0 \/ resumed = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) := by
  intro cap_tls _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have E := (session_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact And.intro (E hok).1 (E hok).2.1; exact (E hok).2.2.1; exact (E hok).2.2.2.1
  have f10 := (E1 hok).1; have f11 := (E1 hok).2
  exact if hc : cap_tls = 0 then Or.inl (f10 hc).2.1 else Or.inr (f11 hc).2.1; exact (E hok).2.2.2.2.1
  exact (E hok).2.2.2.2.2.1; exact (E hok).2.2.2.2.2.2.1; exact (E hok).2.2.2.2.2.2.2.1; exact (E hok).2.2.2.2.2.2.2.2.1
  exact (E hok).2.2.2.2.2.2.2.2.2.1

theorem N16_stream_live :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined :
        Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->

        (Not (anc_alive = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep
            s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep
            ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have E := (streamk_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact (E hok).2.2.1; exact And.intro (E hok).2.2.2.2.1 (E hok).2.2.2.2.2.1
  have := (E hok).2.2.2.2.1; have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).1 (E1 hok).2.1; have := (E1 hok).1; have := (E1 hok).2.1; have := (E1 hok).2.2.1; omega
  exact And.intro (E1 hok).2.2.2.1 (E1 hok).2.2.2.2.1
  have := (E1 hok).2.2.2.1; have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1
  have := (E1 hok).2.2.2.2.2.2.2.2.2.1; have := (E2 hok).1; have := (E2 hok).2.1; omega; exact (E2 hok).2.2.1
  exact (E2 hok).2.2.2.1; exact And.intro (E2 hok).2.2.2.2.1 (E2 hok).2.2.2.2.2.1
  exact And.intro (E2 hok).2.2.2.2.2.2.1 (E2 hok).2.2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.2.2

theorem N16_tx_chunk :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->

        (Not (anc_alive = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep
            live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep
            live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (s_sink = 8 \/ s_sink = 16) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= bytes_sent /\ bytes_sent <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= chunk_len /\ chunk_len <= 65536) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= max_bytes /\ max_bytes <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
  have E := (tx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact (E hok).2.2.1; exact And.intro (E hok).2.2.2.2.1 (E hok).2.2.2.2.2.1
  have := (E hok).2.2.2.2.1; have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).1 (E1 hok).2.1; have := (E1 hok).1; have := (E1 hok).2.1; have := (E1 hok).2.2.1; omega
  exact And.intro (E1 hok).2.2.2.1 (E1 hok).2.2.2.2.1
  have := (E1 hok).2.2.2.1; have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1
  have := (E1 hok).2.2.2.2.2.2.2.2.2.1; have := (E2 hok).1; have := (E2 hok).2.1; omega; exact (E2 hok).2.2.1
  exact (E2 hok).2.2.2.1; exact And.intro (E2 hok).2.2.2.2.1 (E2 hok).2.2.2.2.2.1
  exact And.intro (E2 hok).2.2.2.2.2.2.1 (E2 hok).2.2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.2.2.1
  exact And.intro (E3 hok).1 (E3 hok).2.1; exact And.intro (E3 hok).2.2.1 (E3 hok).2.2.2.1
  exact And.intro (E3 hok).2.2.2.2.1 (E3 hok).2.2.2.2.2.1; exact (E3 hok).2.2.2.2.2.2.1
  exact And.intro (E3 hok).2.2.2.2.2.2.2.2.2.1 (E4 hok).1; exact And.intro (E4 hok).2.2.2.2.1 (E4 hok).2.2.2.2.2.1
  exact And.intro (E4 hok).2.1 (E4 hok).2.2.1

theorem N16_rx_chunk :
    forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
        caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->

        (Not (anc_alive = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep
            live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep
            live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len
            max_bytes = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (0 <= in_cls /\ in_cls <= 3) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= in_sinks /\ in_sinks <= 63) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= bytes_recv /\ bytes_recv <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= chunk_len /\ chunk_len <= 65536) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= max_bytes /\ max_bytes <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25
  have E := (rx_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact (E hok).2.2.1; exact And.intro (E hok).2.2.2.2.1 (E hok).2.2.2.2.2.1
  have := (E hok).2.2.2.2.1; have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).1 (E1 hok).2.1; have := (E1 hok).1; have := (E1 hok).2.1; have := (E1 hok).2.2.1; omega
  exact And.intro (E1 hok).2.2.2.1 (E1 hok).2.2.2.2.1
  have := (E1 hok).2.2.2.1; have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1
  have := (E1 hok).2.2.2.2.2.2.2.2.2.1; have := (E2 hok).1; have := (E2 hok).2.1; omega; exact (E2 hok).2.2.1
  exact (E2 hok).2.2.2.1; exact And.intro (E2 hok).2.2.2.2.1 (E2 hok).2.2.2.2.2.1
  exact And.intro (E2 hok).2.2.2.2.2.2.1 (E2 hok).2.2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.2.2.1
  exact And.intro (E3 hok).1 (E3 hok).2.1; exact And.intro (E3 hok).2.2.1 (E3 hok).2.2.2.1
  exact And.intro (E3 hok).2.2.2.2.1 (E3 hok).2.2.2.2.2.1; exact And.intro (E3 hok).2.2.2.2.2.2.2.2.2.1 (E4 hok).1
  exact And.intro (E3 hok).2.2.2.2.2.2.1 (E3 hok).2.2.2.2.2.2.2.1

theorem N16_listen :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
            listen_room = false) /\
        (Not (cap_kind = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (cap_ops = 4 \/ cap_ops = 12) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (cap_schemes = 8 \/ cap_schemes = 16 \/ cap_schemes = 24 \/ cap_schemes = 32 \/ cap_schemes = 40
            \/ cap_schemes = 48 \/ cap_schemes = 56) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (cap_tls = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (req_op = 4) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (bind_zone = 1 \/ bind_zone = 2) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
            listen_room = false) /\
        (Not (1 <= listen_room /\ listen_room <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  have E := (listen_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  have E5 := fun h => (E4 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1; exact (E2 hok).2.2.2.1
  exact (E2 hok).2.2.2.2.1; exact (E2 hok).2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E4 hok).2.2.2.2.1 (E4 hok).2.2.2.2.2.1
  have f29 := (E2 hok).2.2.2.2.2.2.2.2.2.1; have f31 := (E3 hok).2.1; have f32 := (E3 hok).2.2.1
  have f35 := (E3 hok).2.2.2.2.2.1; exact (plain_cases f31 f32 (f35 f29)).1; exact (E2 hok).2.2.2.2.2.2.2.2.2.1
  have := (E3 hok).2.2.2.2.2.2.2.2.1; have := (E3 hok).2.2.2.2.2.2.2.2.2.1; have := (E4 hok).1; have := (E4 hok).2.1
  omega
  have := (E3 hok).2.2.2.2.2.2.2.2.1; have := (E3 hok).2.2.2.2.2.2.2.2.2.1; have := (E4 hok).1; have := (E4 hok).2.1
  omega; exact (E2 hok).2.2.2.2.2.2.1
  have f29 := (E2 hok).2.2.2.2.2.2.2.2.2.1; have f30 := (E3 hok).1; have f31 := (E3 hok).2.1; have f32 := (E3 hok).2.2.1
  have f35 := (E3 hok).2.2.2.2.2.1; have f37 := (E3 hok).2.2.2.2.2.2.2.1; have p := plain_cases f31 f32 (f35 f29)
  rcases f30 with h | h | h | h | h | h <;> first
    | omega
    | (rw [h] at f37; first | exact absurd f37 p.2.1 | exact absurd f37 p.2.2.1 | exact absurd f37 p.2.2.2)
  have := (E3 hok).2.2.2.2.2.2.2.2.1; have := (E3 hok).2.2.2.2.2.2.2.2.2.1; have := (E4 hok).1; have := (E4 hok).2.1
  omega; exact (E4 hok).2.2.2.2.2.2.2.2.2.1; exact (E4 hok).2.2.2.2.2.2.1
  have := (E5 hok).2.1; have := (E5 hok).2.2.1; have := (E5 hok).2.2.2; omega

theorem N16_accept :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->

        (Not (cap_active = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (cap_kind = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_ops = 12) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_accept_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (lsn_open = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (peer_zone = 1 \/ peer_zone = 2) -> os_net_access_os_net_accept_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21 h22 h23 h24 h25
  have E := (accept_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1; exact (E2 hok).2.2.2.1
  exact (E2 hok).2.2.2.2.1; exact (E2 hok).2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E3 hok).2.1 (E3 hok).2.2.1; exact (E2 hok).2.2.2.2.2.2.2.1; exact (E3 hok).2.2.2.2.2.2.1
  exact (E3 hok).2.2.2.1
  have := (E3 hok).2.2.2.2.2.2.2.2.1; have := (E3 hok).2.2.2.2.2.2.2.2.2.1; have := (E4 hok); omega

theorem N16_derive :
    forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->

        (Not (p_active = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (1 <= p_boot /\ p_boot <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_owner /\ p_owner <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_gen /\ p_gen <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_net_ep /\ p_net_ep <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_slot_ep /\ p_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_lease /\ p_lease <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (target_untrusted = 0 \/ target_untrusted = 1) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (target_net_ok = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (0 <= target_slots /\ target_slots <= 127) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_depth /\ p_depth <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (p_kind = 0) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (p_ops = 1 \/ p_ops = 2 \/ p_ops = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (c_ops = 1 \/ c_ops = 2 \/ c_ops = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (p_sinks = 8 \/ p_sinks = 16 \/ p_sinks = 24) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (c_sinks = 8 \/ c_sinks = 16 \/ c_sinks = 24) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_zones /\ p_zones <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_zones /\ c_zones <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_schemes /\ p_schemes <= 63) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_schemes /\ c_schemes <= 63) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_tls /\ p_tls <= 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (p_meta = 1 \/ p_meta = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_meta /\ c_meta <= 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (p_flags = 0 \/ p_flags = 4) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (c_flags = 0 \/ c_flags = 1 \/ c_flags = 4 \/ c_flags = 5) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_pmin /\ p_pmin <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_pmax /\ p_pmax <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_pmin /\ c_pmin <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_pmax /\ c_pmax <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_conns /\ p_conns <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_conns /\ c_conns <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_redir /\ p_redir <= 5) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_redir /\ c_redir <= 5) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_req /\ p_req <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_req /\ c_req <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_resp /\ p_resp <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_resp /\ c_resp <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_lease /\ c_lease <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (host_narrow_ok = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (c_host_exact = 0 \/ c_host_exact = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
    h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48
  have E := (derive_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2; have E4 := fun h => (E3 h).2.2.2.2.2.2.2.2.2.2
  have E5 := fun h => (E4 h).2.2.2.2.2.2.2.2.2.2; have E6 := fun h => (E5 h).2.2.2.2.2.2.2.2.2.2
  have E7 := fun h => (E6 h).2.2.2.2.2.2.2.2.2.2; have E8 := fun h => (E7 h).2.2.2.2.2.2.2.2.2.2
  have E9 := fun h => (E8 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  have := (E1 hok).2.2.2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.2.2.1; have := (E2 hok).2.1; have := (E2 hok).2.2.2.1
  have := (E9 hok).2.2.2.1; omega; exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1
  exact (E2 hok).2.2.2.2.1; exact (E2 hok).2.2.2.2.2.1
  have := (E2 hok).2.2.2.2.2.2.1; have := (E2 hok).2.2.2.2.2.2.2.1; omega
  have := (E2 hok).2.2.2.2.2.2.2.2.1; have := (E2 hok).2.2.2.2.2.2.2.2.2.1; omega; exact (E3 hok).1
  have := (E3 hok).2.1; have := (E3 hok).2.2.1; have := (E3 hok).2.2.2.2.2.1; omega
  have := (E3 hok).2.2.2.1; have := (E3 hok).2.2.2.2.1; have := (E3 hok).2.2.2.2.2.1
  have := (E4 hok).2.2.2.2.2.2.2.2.2.1; have := (E9 hok).2.2.2.2.2.2; omega; exact (E5 hok).1; exact (E5 hok).2.1
  exact And.intro (E5 hok).2.2.2.1 (E5 hok).2.2.2.2.1
  have := (E5 hok).2.2.2.2.2.1; have := (E5 hok).2.2.2.2.2.2.1; have := (E5 hok).2.2.2.2.2.2.2.1
  have := (E9 hok).2.2.2.2.2.2; omega; exact And.intro (E5 hok).2.2.2.2.2.2.2.2.1 (E5 hok).2.2.2.2.2.2.2.2.2.1
  exact And.intro (E6 hok).2.2.2.2.1 (E6 hok).2.2.2.2.2.1
  exact And.intro (E6 hok).2.2.2.2.2.2.1 (E6 hok).2.2.2.2.2.2.2.1
  have f36 := (E3 hok).2.2.2.2.2.2.1; have f37 := (E3 hok).2.2.2.2.2.2.2.1; have f38 := (E3 hok).2.2.2.2.2.2.2.2.1
  exact meta1_cases f36 f37 f38; exact And.intro (E3 hok).2.2.2.2.2.2.2.2.2.1 (E4 hok).1
  have f42 := (E4 hok).2.2.1; have f43 := (E4 hok).2.2.2.1; have f44 := (E4 hok).2.2.2.2.1
  exact pflags3_cases f42 f43 f44
  have f45 := (E4 hok).2.2.2.2.2.1; have f46 := (E4 hok).2.2.2.2.2.2.1; have f47 := (E4 hok).2.2.2.2.2.2.2.1
  exact flags2_cases f45 f46 f47
  have := (E7 hok).2.1; have := (E7 hok).2.2.1; have := (E7 hok).2.2.2.1; have := (E7 hok).2.2.2.2.1
  have := (E7 hok).2.2.2.2.2.1; omega
  have := (E7 hok).2.1; have := (E7 hok).2.2.1; have := (E7 hok).2.2.2.1; have := (E7 hok).2.2.2.2.1
  have := (E7 hok).2.2.2.2.2.1; omega
  have := (E7 hok).2.1; have := (E7 hok).2.2.1; have := (E7 hok).2.2.2.1; have := (E7 hok).2.2.2.2.1
  have := (E7 hok).2.2.2.2.2.1; omega
  have := (E7 hok).2.1; have := (E7 hok).2.2.1; have := (E7 hok).2.2.2.1; have := (E7 hok).2.2.2.2.1
  have := (E7 hok).2.2.2.2.2.1; omega
  have := (E7 hok).2.2.2.2.2.2.1; have := (E7 hok).2.2.2.2.2.2.2.1; have := (E7 hok).2.2.2.2.2.2.2.2.1; omega
  have := (E4 hok).2.2.2.2.2.2.2.2.2.1; have := (E7 hok).2.2.2.2.2.2.1; have := (E7 hok).2.2.2.2.2.2.2.1
  have := (E7 hok).2.2.2.2.2.2.2.2.1; omega
  have := (E7 hok).2.2.2.2.2.2.2.2.2.1; have := (E8 hok).1; have := (E8 hok).2.1; omega
  have := (E4 hok).2.2.2.2.2.2.2.2.2.1; have := (E7 hok).2.2.2.2.2.2.2.2.2.1; have := (E8 hok).1; have := (E8 hok).2.1
  omega; exact And.intro (E8 hok).2.2.2.2.1 (E8 hok).2.2.2.2.2.1
  have := (E8 hok).2.2.1; have := (E8 hok).2.2.2.1; have := (E8 hok).2.2.2.2.1; have := (E8 hok).2.2.2.2.2.1; omega
  exact And.intro (E8 hok).2.2.2.2.2.2.2.2.1 (E8 hok).2.2.2.2.2.2.2.2.2.1
  have := (E8 hok).2.2.2.2.2.2.1; have := (E8 hok).2.2.2.2.2.2.2.1; have := (E8 hok).2.2.2.2.2.2.2.2.1
  have := (E8 hok).2.2.2.2.2.2.2.2.2.1; omega; exact And.intro (E9 hok).1 (E9 hok).2.1; exact (E9 hok).2.2.2.2.1
  exact (E9 hok).2.2.2.2.2.1

theorem N16_revoke :
    forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61 caller_live ->
        inFix61 slot_owner -> inFix61 anc_revoker ->

        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker =
            false) /\
        (Not (caller_live = 1) -> os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live
            slot_owner anc_revoker = false) /\
        (Not (1 <= slot_owner /\ slot_owner <= 4503599627370495) ->
            os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker =
            false) /\
        (Not (anc_revoker = 0 \/ anc_revoker = 1) -> os_net_access_os_net_revoke_allowed_core_typed caller_dom
            caller_live slot_owner anc_revoker = false) := by
  intro _ _ _ _ h1 h2 h3 h4
  have E := (revoke_iff h1 h2 h3 h4).mp
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact And.intro (E hok).1 (E hok).2.1; exact (E hok).2.2.1; exact And.intro (E hok).2.2.2.1 (E hok).2.2.2.2.1
  exact (E hok).2.2.2.2.2.1

theorem N16_admin :
    forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->

        (Not (cap_active = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (caller_dom = 1 \/ caller_dom = 2) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (quarantined = 0 \/ quarantined = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op
            = false) /\
        (Not (cap_kind = 2) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (cap_ops = 16) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (req_op = 16) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (reset_op = 0 \/ reset_op = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21
  have E := (admin_iff h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21).mp
  have E1 := fun h => (E h).2.2.2.2.2.2.2.2.2.2; have E2 := fun h => (E1 h).2.2.2.2.2.2.2.2.2.2
  have E3 := fun h => (E2 h).2.2.2.2.2.2.2.2.2.2
  repeat' apply And.intro
  all_goals refine fun hd => Bool.eq_false_iff.mpr fun hok => hd ?_
  exact (E hok).1; exact (E hok).2.1; exact And.intro (E hok).2.2.1 (E hok).2.2.2.1
  have := (E hok).2.2.1; have := (E hok).2.2.2.1; have := (E hok).2.2.2.2.1; omega
  exact And.intro (E hok).2.2.2.2.2.1 (E hok).2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.1
  exact And.intro (E hok).2.2.2.2.2.2.2.2.1 (E hok).2.2.2.2.2.2.2.2.2.1
  have := (E hok).2.2.2.2.2.2.2.2.1; have := (E hok).2.2.2.2.2.2.2.2.2.1; have := (E1 hok).1; omega
  exact And.intro (E1 hok).2.1 (E1 hok).2.2.1
  have := (E1 hok).2.1; have := (E1 hok).2.2.1; have := (E1 hok).2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.1 (E1 hok).2.2.2.2.2.1
  have := (E1 hok).2.2.2.2.1; have := (E1 hok).2.2.2.2.2.1; have := (E1 hok).2.2.2.2.2.2.1; omega
  exact And.intro (E1 hok).2.2.2.2.2.2.2.1 (E1 hok).2.2.2.2.2.2.2.2.1
  exact And.intro (E1 hok).2.2.2.2.2.2.2.2.2.1 (E2 hok).1; exact (E2 hok).2.2.1; exact (E2 hok).2.2.2.2.2.1
  exact (E2 hok).2.2.2.2.2.2.2.1; exact (E2 hok).2.2.2.2.2.2.2.2.1; exact (E3 hok); exact (E2 hok).2.2.2.2.2.2.2.2.2.1
  exact (E2 hok).2.2.2.1

/-- N16: for every decision root and every parameter, a value outside its Appendix A.7 domain forces false (0
    for redirect_step, zone_v4 and zone_v6). -/
theorem N16_deny_by_default_bounds :
    (forall (depth h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 depth -> inFix61 h0 -> inFix61 h1 -> inFix61 h2 ->
        inFix61 h3 -> inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->

        (Not (0 <= depth /\ depth <= 8) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6
            h7 = false) /\
        (Not (h0 = 0 \/ h0 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h1 = 0 \/ h1 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h2 = 0 \/ h2 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h3 = 0 \/ h3 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h4 = 0 \/ h4 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h5 = 0 \/ h5 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h6 = 0 \/ h6 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false) /\
        (Not (h7 = 0 \/ h7 = 31) -> os_net_access_os_net_chain_alive_typed depth h0 h1 h2 h3 h4 h5 h6 h7 =
            false))
    /\ (forall (dom_hwm dom_fhwm dom_sinks req_sink : Int), inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 req_sink ->

        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm
            dom_sinks req_sink = false) /\
        (Not (req_sink = 8 \/ req_sink = 16) -> os_net_access_os_net_prov_ok_typed dom_hwm dom_fhwm dom_sinks
            req_sink = false))
    /\ (forall (zone cap_zones untrusted lo_dev : Int), inFix61 zone -> inFix61 cap_zones -> inFix61 untrusted
        -> inFix61 lo_dev ->

        (Not (1 <= zone /\ zone <= 3) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev =
            false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted
            lo_dev = false) /\
        (Not (untrusted = 0 \/ untrusted = 1) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted
            lo_dev = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_zone_ok_typed zone cap_zones untrusted lo_dev
            = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp : Int), inFix61 cap_active -> inFix61 anc_alive
        -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen
        -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->

        (Not (cap_active = 1) -> os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_cap_live_nq_p_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp =
            false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_cap_live_nq_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->

        (Not (cap_active = 1) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
            lease_exp quarantined = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot live_boot
            cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms
            lease_exp quarantined = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_cap_live_p_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_cap_live_p_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined = false))
    /\ (forall (cur delta limit : Int), inFix61 cur -> inFix61 delta -> inFix61 limit ->

        (Not (0 <= cur /\ cur <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta limit =
            false) /\
        (Not (0 <= delta /\ delta <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta
            limit = false) /\
        (Not (0 <= limit /\ limit <= 4503599627370495) -> os_net_access_os_net_quota_admit_typed cur delta
            limit = false))
    /\ (forall (cur len limit : Int), inFix61 cur -> inFix61 len -> inFix61 limit ->

        (Not (0 <= cur /\ cur <= 4503599627370495) -> os_net_access_os_net_chunk_admit_typed cur len limit =
            false) /\
        (Not (1 <= len /\ len <= 65536) -> os_net_access_os_net_chunk_admit_typed cur len limit = false) /\
        (Not (0 <= limit /\ limit <= 4503599627370495) -> os_net_access_os_net_chunk_admit_typed cur len limit
            = false))
    /\ (forall (fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size
        max_req_bytes flow_method path_match max_redirects : Int), inFix61 fs_cap_kind -> inFix61 fs_cap_flags
        -> inFix61 fs_cid_pinned -> inFix61 fs_req_sink -> inFix61 net_req_sink -> inFix61 req_scheme ->
        inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61 path_match -> inFix61
        max_redirects ->

        (Not (fs_cap_kind = 2) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (fs_cap_flags = 3 \/ fs_cap_flags = 7) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind
            fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method
            path_match max_redirects = false) /\
        (Not (fs_cid_pinned = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (fs_req_sink = 16) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (net_req_sink = 16) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (req_scheme = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (0 <= obj_size /\ obj_size <= 4503599627370495) -> os_net_access_os_net_flow_pair_ok_typed
            fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= max_req_bytes /\ max_req_bytes <= 4503599627370495) ->
            os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            net_req_sink req_scheme obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (flow_method = 1 \/ flow_method = 2) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind
            fs_cap_flags fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method
            path_match max_redirects = false) /\
        (Not (path_match = 1) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false) /\
        (Not (max_redirects = 0) -> os_net_access_os_net_flow_pair_ok_typed fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink net_req_sink req_scheme obj_size max_req_bytes flow_method path_match
            max_redirects = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
        req_port host_match host_ip needs_query conn_room : Int), inFix61 cap_active -> inFix61 anc_alive ->
        inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen ->
        inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61
        live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted ->
        inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops ->
        inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin
        -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme -> inFix61 req_port -> inFix61 host_match
        -> inFix61 host_ip -> inFix61 needs_query -> inFix61 conn_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            host_match host_ip needs_query conn_room = false) /\
        (Not (dom_untrusted = 0 \/ dom_untrusted = 1) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 4) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 4) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (cap_ops = 1 \/ cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false) /\
        (Not (1 <= cap_schemes /\ cap_schemes <= 63) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (req_op = 1 \/ req_op = 2) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip
            needs_query conn_room = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_resolve_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port host_match host_ip needs_query conn_room = false) /\
        (Not (needs_query = 0 \/ needs_query = 1) -> os_net_access_os_net_resolve_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port host_match host_ip needs_query conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) ->
            os_net_access_os_net_resolve_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port host_match host_ip needs_query
            conn_room = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room : Int), inFix61 cap_active -> inFix61
        anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom ->
        inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 cap_kind
        -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61
        cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (dom_untrusted = 0 \/ dom_untrusted = 1) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_ops = 1 \/ cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_schemes /\ cap_schemes <= 63) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (req_op = 1 \/ req_op = 2) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= req_zone /\ req_zone <= 3) -> os_net_access_os_net_dial_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port req_zone
            host_match host_ip lo_dev conn_room = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_dial_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) -> os_net_access_os_net_dial_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_op req_scheme req_port req_zone host_match host_ip lo_dev conn_room = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
        dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
        req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
        fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects : Int), inFix61
        cap_active -> inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner ->
        inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61
        live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp ->
        inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 dom_hwm -> inFix61 dom_fhwm -> inFix61
        dom_sinks -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61
        cap_zones -> inFix61 cap_schemes -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61
        req_scheme -> inFix61 req_port -> inFix61 req_zone -> inFix61 host_match -> inFix61 host_ip -> inFix61
        lo_dev -> inFix61 conn_room -> inFix61 fs_cap_kind -> inFix61 fs_cap_flags -> inFix61 fs_cid_pinned ->
        inFix61 fs_req_sink -> inFix61 obj_size -> inFix61 max_req_bytes -> inFix61 flow_method -> inFix61
        path_match -> inFix61 max_redirects ->

        (Not (cap_active = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_kind = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (cap_ops = 2 \/ cap_ops = 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_flags = 0 \/ cap_flags = 1 \/ cap_flags = 4 \/ cap_flags = 5) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (cap_sinks = 16 \/ cap_sinks = 24) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (2 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (cap_schemes = 1 \/ cap_schemes = 3 \/ cap_schemes = 5 \/ cap_schemes = 7) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (req_scheme = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (req_zone = 2 \/ req_zone = 3) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (host_match = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (host_ip = 0 \/ host_ip = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind
            cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port
            req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink
            obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (fs_cap_kind = 2) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (fs_cap_flags = 3 \/ fs_cap_flags = 7) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (fs_cid_pinned = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (fs_req_sink = 16) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (0 <= obj_size /\ obj_size <= 4503599627370495) -> os_net_access_os_net_flow_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm
            dom_sinks cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax
            req_scheme req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags
            fs_cid_pinned fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (0 <= max_req_bytes /\ max_req_bytes <= 4503599627370495) ->
            os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match host_ip
            lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (flow_method = 1 \/ flow_method = 2) -> os_net_access_os_net_flow_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks
            cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme
            req_port req_zone host_match host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned
            fs_req_sink obj_size max_req_bytes flow_method path_match max_redirects = false) /\
        (Not (path_match = 1) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false) /\
        (Not (max_redirects = 0) -> os_net_access_os_net_flow_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted dom_hwm dom_fhwm dom_sinks cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_scheme req_port req_zone host_match
            host_ip lo_dev conn_room fs_cap_kind fs_cap_flags fs_cid_pinned fs_req_sink obj_size max_req_bytes
            flow_method path_match max_redirects = false))
    /\ (forall (cap_tls req_scheme kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed :
        Int), inFix61 cap_tls -> inFix61 req_scheme -> inFix61 kex_policy -> inFix61 tls_ver -> inFix61
        chain_ok -> inFix61 san_ok -> inFix61 pin_ok -> inFix61 kex_hybrid -> inFix61 alpn_ok -> inFix61
        resumed ->

        (Not (0 <= cap_tls /\ cap_tls <= 3) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (req_scheme = 1 \/ req_scheme = 2 \/ req_scheme = 4 \/ req_scheme = 8 \/ req_scheme = 16 \/
            req_scheme = 32) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy tls_ver
            chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (kex_policy = 0 \/ kex_policy = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (tls_ver = 0 \/ tls_ver = 13) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (chain_ok = 0 \/ chain_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (san_ok = 0 \/ san_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy
            tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (pin_ok = 0 \/ pin_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme kex_policy
            tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (kex_hybrid = 0 \/ kex_hybrid = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (alpn_ok = 0 \/ alpn_ok = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false) /\
        (Not (resumed = 0 \/ resumed = 1) -> os_net_access_os_net_session_ok_typed cap_tls req_scheme
            kex_policy tls_ver chain_ok san_ok pin_ok kex_hybrid alpn_ok resumed = false))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        : Int), inFix61 anc_alive -> inFix61 s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61
        live_slot_ep -> inFix61 s_boot -> inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom ->
        inFix61 s_gen -> inFix61 caller_gen -> inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep ->
        inFix61 live_ifc_ep -> inFix61 ifc_up -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease ->
        inFix61 quarantined ->

        (Not (anc_alive = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active s_slot_ep live_slot_ep
            s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep
            ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_stream_live_p_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined =
            false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_stream_live_p_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined = false))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61
        s_oneshot -> inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot ->
        inFix61 live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen ->
        inFix61 s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up
        -> inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 dom_hwm ->
        inFix61 dom_fhwm -> inFix61 dom_sinks -> inFix61 s_sink -> inFix61 bytes_sent -> inFix61 chunk_len ->
        inFix61 max_bytes ->

        (Not (anc_alive = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep
            live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep
            live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm dom_sinks s_sink
            bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_hwm /\ dom_hwm <= 2) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_fhwm /\ dom_fhwm <= 1) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= dom_sinks /\ dom_sinks <= 63) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (s_sink = 8 \/ s_sink = 16) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm dom_fhwm
            dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= bytes_sent /\ bytes_sent <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (1 <= chunk_len /\ chunk_len <= 65536) -> os_net_access_os_net_tx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined dom_hwm
            dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false) /\
        (Not (0 <= max_bytes /\ max_bytes <= 4503599627370495) -> os_net_access_os_net_tx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            dom_hwm dom_fhwm dom_sinks s_sink bytes_sent chunk_len max_bytes = false))
    /\ (forall (anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom
        s_gen caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
        in_cls in_sinks bytes_recv chunk_len max_bytes : Int), inFix61 anc_alive -> inFix61 s_oneshot ->
        inFix61 slot_active -> inFix61 s_slot_ep -> inFix61 live_slot_ep -> inFix61 s_boot -> inFix61
        live_boot -> inFix61 s_owner -> inFix61 caller_dom -> inFix61 s_gen -> inFix61 caller_gen -> inFix61
        s_net_ep -> inFix61 live_net_ep -> inFix61 s_ifc_ep -> inFix61 live_ifc_ep -> inFix61 ifc_up ->
        inFix61 conn_open -> inFix61 now_ms -> inFix61 s_lease -> inFix61 quarantined -> inFix61 in_cls ->
        inFix61 in_sinks -> inFix61 bytes_recv -> inFix61 chunk_len -> inFix61 max_bytes ->

        (Not (anc_alive = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (s_oneshot = 0 \/ s_oneshot = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (slot_active = 0 \/ slot_active = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_slot_ep /\ s_slot_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_boot /\ s_boot <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_owner /\ s_owner <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_gen /\ s_gen <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_net_ep /\ s_net_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= s_ifc_ep /\ s_ifc_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= live_ifc_ep /\ live_ifc_ep <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (ifc_up = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active s_slot_ep
            live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep s_ifc_ep
            live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv chunk_len
            max_bytes = false) /\
        (Not (conn_open = 1) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= s_lease /\ s_lease <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot slot_active
            s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep live_net_ep
            s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks bytes_recv
            chunk_len max_bytes = false) /\
        (Not (0 <= in_cls /\ in_cls <= 3) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= in_sinks /\ in_sinks <= 63) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive s_oneshot
            slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen s_net_ep
            live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls in_sinks
            bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= bytes_recv /\ bytes_recv <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (1 <= chunk_len /\ chunk_len <= 65536) -> os_net_access_os_net_rx_chunk_ok_typed anc_alive
            s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen caller_gen
            s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined in_cls
            in_sinks bytes_recv chunk_len max_bytes = false) /\
        (Not (0 <= max_bytes /\ max_bytes <= 4503599627370495) -> os_net_access_os_net_rx_chunk_ok_typed
            anc_alive s_oneshot slot_active s_slot_ep live_slot_ep s_boot live_boot s_owner caller_dom s_gen
            caller_gen s_net_ep live_net_ep s_ifc_ep live_ifc_ep ifc_up conn_open now_ms s_lease quarantined
            in_cls in_sinks bytes_recv chunk_len max_bytes = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
        bind_zone lo_dev listen_room : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks -> inFix61 cap_zones -> inFix61 cap_schemes
        -> inFix61 cap_tls -> inFix61 cap_pmin -> inFix61 cap_pmax -> inFix61 req_op -> inFix61 req_scheme ->
        inFix61 req_port -> inFix61 bind_zone -> inFix61 lo_dev -> inFix61 listen_room ->

        (Not (cap_active = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
            listen_room = false) /\
        (Not (cap_kind = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (cap_ops = 4 \/ cap_ops = 12) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (cap_schemes = 8 \/ cap_schemes = 16 \/ cap_schemes = 24 \/ cap_schemes = 32 \/ cap_schemes = 40
            \/ cap_schemes = 48 \/ cap_schemes = 56) -> os_net_access_os_net_listen_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port
            bind_zone lo_dev listen_room = false) /\
        (Not (cap_tls = 0) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (1 <= cap_pmin /\ cap_pmin <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (1 <= cap_pmax /\ cap_pmax <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (req_op = 4) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones
            cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room =
            false) /\
        (Not (req_scheme = 8 \/ req_scheme = 16 \/ req_scheme = 32) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false) /\
        (Not (1 <= req_port /\ req_port <= 65535) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (bind_zone = 1 \/ bind_zone = 2) -> os_net_access_os_net_listen_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone
            lo_dev listen_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones cap_schemes cap_tls cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev
            listen_room = false) /\
        (Not (1 <= listen_room /\ listen_room <= 4503599627370495) ->
            os_net_access_os_net_listen_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones cap_schemes cap_tls
            cap_pmin cap_pmax req_op req_scheme req_port bind_zone lo_dev listen_room = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room : Int), inFix61 cap_active ->
        inFix61 anc_alive -> inFix61 cap_boot -> inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom
        -> inFix61 cap_gen -> inFix61 caller_gen -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61
        cap_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms -> inFix61 lease_exp -> inFix61 quarantined ->
        inFix61 dom_untrusted -> inFix61 cap_kind -> inFix61 cap_ops -> inFix61 cap_flags -> inFix61 cap_sinks
        -> inFix61 cap_zones -> inFix61 lsn_open -> inFix61 peer_zone -> inFix61 lo_dev -> inFix61 conn_room
        ->

        (Not (cap_active = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_accept_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (cap_kind = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_ops = 12) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (cap_sinks = 8 \/ cap_sinks = 16 \/ cap_sinks = 24) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false) /\
        (Not (0 <= cap_zones /\ cap_zones <= 7) -> os_net_access_os_net_accept_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (lsn_open = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open
            peer_zone lo_dev conn_room = false) /\
        (Not (peer_zone = 1 \/ peer_zone = 2) -> os_net_access_os_net_accept_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            cap_sinks cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (lo_dev = 0 \/ lo_dev = 1) -> os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks
            cap_zones lsn_open peer_zone lo_dev conn_room = false) /\
        (Not (1 <= conn_room /\ conn_room <= 4503599627370495) ->
            os_net_access_os_net_accept_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags cap_sinks cap_zones lsn_open peer_zone lo_dev
            conn_room = false))
    /\ (forall (p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
        p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth
        p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
        c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
        host_narrow_ok c_host_exact : Int), inFix61 p_active -> inFix61 anc_alive -> inFix61 p_boot -> inFix61
        live_boot -> inFix61 p_owner -> inFix61 caller_dom -> inFix61 p_gen -> inFix61 caller_gen -> inFix61
        p_net_ep -> inFix61 live_net_ep -> inFix61 p_slot_ep -> inFix61 live_slot_ep -> inFix61 now_ms ->
        inFix61 p_lease -> inFix61 quarantined -> inFix61 target_untrusted -> inFix61 target_net_ok -> inFix61
        target_slots -> inFix61 p_depth -> inFix61 p_kind -> inFix61 p_ops -> inFix61 c_ops -> inFix61 p_sinks
        -> inFix61 c_sinks -> inFix61 p_zones -> inFix61 c_zones -> inFix61 p_schemes -> inFix61 c_schemes ->
        inFix61 p_tls -> inFix61 p_meta -> inFix61 c_meta -> inFix61 p_flags -> inFix61 c_flags -> inFix61
        p_pmin -> inFix61 p_pmax -> inFix61 c_pmin -> inFix61 c_pmax -> inFix61 p_conns -> inFix61 c_conns ->
        inFix61 p_redir -> inFix61 c_redir -> inFix61 p_req -> inFix61 c_req -> inFix61 p_resp -> inFix61
        c_resp -> inFix61 c_lease -> inFix61 host_narrow_ok -> inFix61 c_host_exact ->

        (Not (p_active = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (1 <= p_boot /\ p_boot <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_owner /\ p_owner <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_gen /\ p_gen <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_net_ep /\ p_net_ep <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_slot_ep /\ p_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_lease /\ p_lease <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (quarantined = 0) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (target_untrusted = 0 \/ target_untrusted = 1) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (target_net_ok = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (0 <= target_slots /\ target_slots <= 127) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_depth /\ p_depth <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (p_kind = 0) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (p_ops = 1 \/ p_ops = 2 \/ p_ops = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (c_ops = 1 \/ c_ops = 2 \/ c_ops = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (p_sinks = 8 \/ p_sinks = 16 \/ p_sinks = 24) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (c_sinks = 8 \/ c_sinks = 16 \/ c_sinks = 24) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_zones /\ p_zones <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_zones /\ c_zones <= 7) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_schemes /\ p_schemes <= 63) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_schemes /\ c_schemes <= 63) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_tls /\ p_tls <= 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (p_meta = 1 \/ p_meta = 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_meta /\ c_meta <= 3) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (p_flags = 0 \/ p_flags = 4) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive
            p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep
            now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops
            p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin
            p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease
            host_narrow_ok c_host_exact = false) /\
        (Not (c_flags = 0 \/ c_flags = 1 \/ c_flags = 4 \/ c_flags = 5) ->
            os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot live_boot p_owner
            caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms p_lease quarantined
            target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones
            c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax c_pmin c_pmax
            p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok c_host_exact =
            false) /\
        (Not (1 <= p_pmin /\ p_pmin <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_pmax /\ p_pmax <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_pmin /\ c_pmin <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_pmax /\ c_pmax <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= p_conns /\ p_conns <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (1 <= c_conns /\ c_conns <= 65535) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_redir /\ p_redir <= 5) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_redir /\ c_redir <= 5) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_req /\ p_req <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_req /\ c_req <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= p_resp /\ p_resp <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_resp /\ c_resp <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (0 <= c_lease /\ c_lease <= 4503599627370495) -> os_net_access_os_net_derive_allowed_core_typed
            p_active anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep
            p_slot_ep live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots
            p_depth p_kind p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta
            p_flags c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp
            c_resp c_lease host_narrow_ok c_host_exact = false) /\
        (Not (host_narrow_ok = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active anc_alive p_boot
            live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep live_slot_ep now_ms
            p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind p_ops c_ops p_sinks
            c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags c_flags p_pmin p_pmax
            c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp c_lease host_narrow_ok
            c_host_exact = false) /\
        (Not (c_host_exact = 0 \/ c_host_exact = 1) -> os_net_access_os_net_derive_allowed_core_typed p_active
            anc_alive p_boot live_boot p_owner caller_dom p_gen caller_gen p_net_ep live_net_ep p_slot_ep
            live_slot_ep now_ms p_lease quarantined target_untrusted target_net_ok target_slots p_depth p_kind
            p_ops c_ops p_sinks c_sinks p_zones c_zones p_schemes c_schemes p_tls p_meta c_meta p_flags
            c_flags p_pmin p_pmax c_pmin c_pmax p_conns c_conns p_redir c_redir p_req c_req p_resp c_resp
            c_lease host_narrow_ok c_host_exact = false))
    /\ (forall (caller_dom caller_live slot_owner anc_revoker : Int), inFix61 caller_dom -> inFix61
        caller_live -> inFix61 slot_owner -> inFix61 anc_revoker ->

        (Not (1 <= caller_dom /\ caller_dom <= 4503599627370495) ->
            os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker =
            false) /\
        (Not (caller_live = 1) -> os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live
            slot_owner anc_revoker = false) /\
        (Not (1 <= slot_owner /\ slot_owner <= 4503599627370495) ->
            os_net_access_os_net_revoke_allowed_core_typed caller_dom caller_live slot_owner anc_revoker =
            false) /\
        (Not (anc_revoker = 0 \/ anc_revoker = 1) -> os_net_access_os_net_revoke_allowed_core_typed caller_dom
            caller_live slot_owner anc_revoker = false))
    /\ (forall (cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
        live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
        cap_flags req_op reset_op : Int), inFix61 cap_active -> inFix61 anc_alive -> inFix61 cap_boot ->
        inFix61 live_boot -> inFix61 cap_owner -> inFix61 caller_dom -> inFix61 cap_gen -> inFix61 caller_gen
        -> inFix61 cap_net_ep -> inFix61 live_net_ep -> inFix61 cap_slot_ep -> inFix61 live_slot_ep -> inFix61
        now_ms -> inFix61 lease_exp -> inFix61 quarantined -> inFix61 dom_untrusted -> inFix61 cap_kind ->
        inFix61 cap_ops -> inFix61 cap_flags -> inFix61 req_op -> inFix61 reset_op ->

        (Not (cap_active = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (anc_alive = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_boot /\ cap_boot <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (1 <= live_boot /\ live_boot <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_owner /\ cap_owner <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (caller_dom = 1 \/ caller_dom = 2) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) /\
        (Not (1 <= cap_gen /\ cap_gen <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (1 <= caller_gen /\ caller_gen <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_net_ep /\ cap_net_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= live_net_ep /\ live_net_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= cap_slot_ep /\ cap_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (1 <= live_slot_ep /\ live_slot_ep <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (0 <= now_ms /\ now_ms <= 4503599627370495) -> os_net_access_os_net_admin_allowed_core_typed
            cap_active anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep
            live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops
            cap_flags req_op reset_op = false) /\
        (Not (0 <= lease_exp /\ lease_exp <= 4503599627370495) ->
            os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot live_boot cap_owner
            caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep now_ms lease_exp
            quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (quarantined = 0 \/ quarantined = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false) /\
        (Not (dom_untrusted = 0) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive
            cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep
            live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op
            = false) /\
        (Not (cap_kind = 2) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (cap_ops = 16) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (cap_flags = 0) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (req_op = 16) -> os_net_access_os_net_admin_allowed_core_typed cap_active anc_alive cap_boot
            live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep cap_slot_ep live_slot_ep
            now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags req_op reset_op = false) /\
        (Not (reset_op = 0 \/ reset_op = 1) -> os_net_access_os_net_admin_allowed_core_typed cap_active
            anc_alive cap_boot live_boot cap_owner caller_dom cap_gen caller_gen cap_net_ep live_net_ep
            cap_slot_ep live_slot_ep now_ms lease_exp quarantined dom_untrusted cap_kind cap_ops cap_flags
            req_op reset_op = false))
    /\ (forall (hop_count max_redirects cur_scheme next_scheme same_origin status safe_method
    has_body : Int), inFix61 hop_count -> inFix61 max_redirects -> inFix61 cur_scheme -> inFix61 next_scheme
        ->
    inFix61 same_origin -> inFix61 status -> inFix61 safe_method -> inFix61 has_body ->
    (Not (0 <= hop_count /\ hop_count <= 4) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (0 <= max_redirects /\ max_redirects <= 5) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (cur_scheme = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (next_scheme = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme
      next_scheme same_origin status safe_method has_body = 0) /\
    (Not (same_origin = 0 \/ same_origin = 1) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (status = 301 \/ status = 302 \/ status = 303 \/ status = 307 \/ status = 308) ->
      os_net_access_os_net_redirect_step_typed hop_count max_redirects cur_scheme next_scheme same_origin
          status
        safe_method has_body = 0) /\
    (Not (safe_method = 0 \/ safe_method = 1) -> os_net_access_os_net_redirect_step_typed hop_count
        max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0) /\
    (Not (has_body = 0 \/ has_body = 1) -> os_net_access_os_net_redirect_step_typed hop_count max_redirects
      cur_scheme next_scheme same_origin status safe_method has_body = 0))
    /\ (forall (a b c d : Int), inFix61 a -> inFix61 b -> inFix61 c -> inFix61 d ->
    (Not (0 <= a /\ a <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= b /\ b <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= c /\ c <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0) /\
    (Not (0 <= d /\ d <= 255) -> os_net_access_os_net_zone_v4_typed a b c d = 0))
    /\ (forall (h0 h1 h2 h3 h4 h5 h6 h7 : Int), inFix61 h0 -> inFix61 h1 -> inFix61 h2 -> inFix61 h3 ->
    inFix61 h4 -> inFix61 h5 -> inFix61 h6 -> inFix61 h7 ->
    (Not (0 <= h0 /\ h0 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h1 /\ h1 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h2 /\ h2 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h3 /\ h3 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h4 /\ h4 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h5 /\ h5 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h6 /\ h6 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0) /\
    (Not (0 <= h7 /\ h7 <= 65535) -> os_net_access_os_net_zone_v6_typed h0 h1 h2 h3 h4 h5 h6 h7 = 0)) := by
  exact (And.intro N16_chain_alive (And.intro N16_prov_ok (And.intro N16_zone_ok (And.intro N16_cap_live_nq (And.intro
      N16_cap_live (And.intro N16_quota_admit (And.intro N16_chunk_admit (And.intro N16_flow_pair_ok (And.intro
      N16_resolve (And.intro N16_dial (And.intro N16_flow (And.intro N16_session (And.intro N16_stream_live (And.intro
      N16_tx_chunk (And.intro N16_rx_chunk (And.intro N16_listen (And.intro N16_accept (And.intro N16_derive (And.intro
      N16_revoke (And.intro N16_admin (And.intro N16_redirect_step (And.intro N16_zone_v4
      N16_zone_v6))))))))))))))))))))))


-- ===========================================================================
-- 9. Witnesses NW1..NW19 (Appendix A.8) and NW11 (Appendix A.4)
-- ===========================================================================

/-- NW1 (Appendix A.8): positive. -/
theorem NW1_flow_positive :
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 1 0 0 2 2 3 1 16 4000000 16777216 1 1 0 = true := by
  decide

/-- NW2 (Appendix A.8): request op; wrong host; LAN zone; not a picker cap; max + 1. -/
theorem NW2_flow_negatives :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 2 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 0 0 0 2 2 3 1 16 4000000 16777216 1 1 0 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 2 1 0 0 2 2 3 1 16 4000000 16777216 1 1 0 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 1 0 0 2 0 0 1 16 4000000 16777216 1 1 0 = false /\
    os_net_access_os_net_flow_allowed_core_typed 1 1 1 1 6 6 1 1 1 1 1 1 1000 0 0 0 1 0 27 0 2 0 16 4 1 1 443
        443 1 443 3 1 0 0 2 2 3 1 16 16777217 16777216 1 1 0 = false := by
  decide

/-- NW3 (Appendix A.8): positive. -/
theorem NW3_chrome_dial :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = true := by
  decide

/-- NW4 (Appendix A.8): positive; LAN; flag 4 missing. -/
theorem NW4_untrusted_dial :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 0 0 1 0 0 63 0 1 4
        16 4 1 1 443 443 1 1 443 3 1 0 0 4 = true /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 0 0 1 0 0 63 0 1 4
        16 6 1 1 443 443 1 1 443 2 1 0 0 4 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 0 0 1 0 0 63 0 1 0
        16 4 1 1 443 443 1 1 443 3 1 0 0 4 = false := by
  decide

/-- NW5 (Appendix A.8): same origin; cross-origin GET; cross-origin unsafe; cross-origin body; downgrade; hop
    limit; max > 5; not a redirect; same-origin 307 body. -/
theorem NW5_redirect_truth_table :
    os_net_access_os_net_redirect_step_typed 0 5 1 1 1 302 0 0 = 1 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 0 302 1 0 = 2 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 0 302 0 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 0 307 1 1 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 8 1 302 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 5 5 1 1 1 302 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 6 1 1 1 302 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 1 200 1 0 = 0 /\
    os_net_access_os_net_redirect_step_typed 0 5 1 1 1 307 0 1 = 1 := by
  decide

/-- NW6 (Appendix A.8): to an untrusted domain; zone widening; target-net-ok 0; ONESHOT exact child; ONESHOT
    wildcard child; ONESHOT child, 2 conns; ONESHOT child, redirects; re-derive. -/
theorem NW6_derive_shapes :
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 4 443 443 443 443 16 4 5 3 4194304 1048576 33554432 8388608 601000 1 1 = true /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 6 1
        1 1 3 0 0 4 443 443 443 443 16 4 5 3 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 0 443 443 443 443 16 4 5 3 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 1 5 0 4194304 1048576 33554432 8388608 601000 1 1 = true /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 1 5 0 4194304 1048576 33554432 8388608 601000 1 0 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 2 5 0 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 1 1 0 0 0 1 1 16 16 4 4 1
        1 1 3 0 0 5 443 443 443 443 16 1 5 1 4194304 1048576 33554432 8388608 601000 1 1 = false /\
    os_net_access_os_net_derive_allowed_core_typed 1 1 1 1 1048576 1048576 1 1 1 1 1 1 1000 601000 0 1 1 0 1 0
        1 1 16 16 4 4 1 1 1 0 0 4 4 443 443 443 443 4 4 3 3 1048576 1048576 8388608 8388608 601000 1 1 = false
        := by
  decide

/-- NW7 (Appendix A.8): LAN HTTP; untrusted; TLS listener. -/
theorem NW7_listen :
    os_net_access_os_net_listen_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 8 0 8080
        8080 4 8 8080 2 0 1 = true /\
    os_net_access_os_net_listen_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 1 1 12 0 16 2 8 0 8080
        8080 4 8 8080 2 0 1 = false /\
    os_net_access_os_net_listen_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 1 1 8443
        8443 4 1 8443 2 0 1 = false := by
  decide

/-- NW8 (Appendix A.8): positive; hwm 3; burned ONESHOT; burned durable; ifc reset; chunk > 64 KiB. -/
theorem NW8_tx_chunk :
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = true /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 3 0 27 16 0 16384
        16777216 = false /\
    os_net_access_os_net_tx_chunk_ok_typed 1 1 0 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = true /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 0 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = false /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 2 1 1 1000 0 0 1 0 27 16 0 16384
        16777216 = false /\
    os_net_access_os_net_tx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 0 27 16 0 65537
        16777216 = false := by
  decide

/-- NW9 (Appendix A.8): positive; positive; positive; positive. -/
theorem NW9_quota :
    os_net_access_os_net_quota_admit_typed 99 1 100 = true /\
    os_net_access_os_net_quota_admit_typed 100 1 100 = false /\
    os_net_access_os_net_quota_admit_typed 0 4503599627370495 4503599627370495 = true /\
    os_net_access_os_net_quota_admit_typed 1 4503599627370495 4503599627370495 = false := by
  decide

/-- NW10 (Appendix A.8): positive; stale hop; non-canonical word; positive; depth 9. -/
theorem NW10_chain :
    os_net_access_os_net_chain_alive_typed 8 31 31 31 31 31 31 31 31 = true /\
    os_net_access_os_net_chain_alive_typed 8 31 31 31 31 31 31 31 30 = false /\
    os_net_access_os_net_chain_alive_typed 2 31 31 31 0 0 0 0 0 = false /\
    os_net_access_os_net_chain_alive_typed 0 0 0 0 0 0 0 0 0 = true /\
    os_net_access_os_net_chain_alive_typed 9 31 31 31 31 31 31 31 31 = false := by
  decide

/-- NW12 (Appendix A.8): CA; resumed; PIN; PIN missing; PLAIN; TLS 1.2; CA-PIN; CA-PIN chain; CA-PIN SAN;
    CA-PIN pin; hybrid required, absent; hybrid required, present. -/
theorem NW12_session_modes :
    os_net_access_os_net_session_ok_typed 1 1 0 13 1 1 0 0 1 0 = true /\
    os_net_access_os_net_session_ok_typed 1 1 0 13 1 1 0 0 1 1 = false /\
    os_net_access_os_net_session_ok_typed 3 1 0 13 0 0 1 0 1 0 = true /\
    os_net_access_os_net_session_ok_typed 3 1 0 13 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 0 8 0 0 0 0 0 0 0 0 = true /\
    os_net_access_os_net_session_ok_typed 1 1 0 12 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 1 1 1 0 1 0 = true /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 0 1 1 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 1 0 1 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 2 1 0 13 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 1 1 1 13 1 1 0 0 1 0 = false /\
    os_net_access_os_net_session_ok_typed 1 1 1 13 1 1 0 1 1 0 = true := by
  decide

/-- NW13 (Appendix A.8): positive; in-cls 4. -/
theorem NW13_rx_chunk :
    os_net_access_os_net_rx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 1 63 0 4096 65536 = true
        /\
    os_net_access_os_net_rx_chunk_ok_typed 1 0 1 1 1 1 1 6 6 1 1 1 1 1 1 1 1 1000 0 0 4 63 0 4096 65536 =
        false := by
  decide

/-- NW14 (Appendix A.8): kernel; quarantined; reset; not supervisor. -/
theorem NW14_admin :
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 1 1 1 1 1 1 1 1 1000 0 0 0 2 16 0 16 0 = true /\
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 1 1 1 1 1 1 1 1 1000 0 1 0 2 16 0 16 0 = false /\
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 1 1 1 1 1 1 1 1 1000 0 1 0 2 16 0 16 1 = true /\
    os_net_access_os_net_admin_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 2 16 0 16 0 = false := by
  decide

/-- NW15 (Appendix A.8): owner; ancestor revoker; supervisor; unrelated. -/
theorem NW15_revoke :
    os_net_access_os_net_revoke_allowed_core_typed 5 1 5 0 = true /\
    os_net_access_os_net_revoke_allowed_core_typed 5 1 1048576 1 = true /\
    os_net_access_os_net_revoke_allowed_core_typed 2 1 1048576 0 = true /\
    os_net_access_os_net_revoke_allowed_core_typed 6 1 1048576 0 = false := by
  decide

/-- NW16 (Appendix A.8): positive; public peer; listener closed. -/
theorem NW16_accept :
    os_net_access_os_net_accept_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 1 2 0 4 =
        true /\
    os_net_access_os_net_accept_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 6 1 3 0 4 =
        false /\
    os_net_access_os_net_accept_allowed_core_typed 1 1 1 1 9 9 1 1 1 1 1 1 1000 0 0 0 1 12 0 16 2 0 2 0 4 =
        false := by
  decide

/-- NW17 (Appendix A.8): query at hwm 3; host map, no query; real query at hwm 1; IP literal, CA mode; hwm 99
    (bounds). -/
theorem NW17_resolve :
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 3 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 0 1 16 = false /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 3 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 0 0 16 = true /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 0 1 16 = true /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 0 63 0 1 0 16 1 1 443
        443 1 1 443 1 1 0 16 = false /\
    os_net_access_os_net_resolve_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 99 0 63 0 1 0 16 1 1
        443 443 1 1 443 1 0 0 16 = false := by
  decide

/-- NW18 (Appendix A.8): hwm 2; hwm 3; fhwm 2; ceiling lacks 16. -/
theorem NW18_provenance_pairs :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 2 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 3 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 2 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 1 0 47 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 0 0 16 = false := by
  decide

/-- NW19 (Appendix A.8): IP host in CA mode; IP host in PIN mode. -/
theorem NW19_ip_literal_host :
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 63 0 1 0 16 4 1 1 443
        443 1 1 443 3 1 1 0 16 = false /\
    os_net_access_os_net_dial_allowed_core_typed 1 1 1 1 5 5 1 1 1 1 1 1 1000 0 0 0 0 0 63 0 1 0 16 4 1 3 443
        443 1 1 443 3 1 1 0 16 = true := by
  decide

/-- NW11 (Appendix A.4): all 70 normative address-classification vectors. -/
theorem NW11_zone_vectors :
    os_net_access_os_net_zone_v4_typed 0 0 0 0 = 0 /\
    os_net_access_os_net_zone_v4_typed 0 255 255 255 = 0 /\
    os_net_access_os_net_zone_v4_typed 127 0 0 1 = 1 /\
    os_net_access_os_net_zone_v4_typed 127 255 255 254 = 1 /\
    os_net_access_os_net_zone_v4_typed 10 0 0 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 10 255 255 255 = 2 /\
    os_net_access_os_net_zone_v4_typed 172 15 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 172 16 0 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 172 31 255 255 = 2 /\
    os_net_access_os_net_zone_v4_typed 172 32 0 1 = 3 /\
    os_net_access_os_net_zone_v4_typed 192 168 1 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 100 63 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 100 64 0 1 = 2 /\
    os_net_access_os_net_zone_v4_typed 100 127 255 255 = 2 /\
    os_net_access_os_net_zone_v4_typed 100 128 0 1 = 3 /\
    os_net_access_os_net_zone_v4_typed 100 100 100 200 = 0 /\
    os_net_access_os_net_zone_v4_typed 169 254 169 254 = 0 /\
    os_net_access_os_net_zone_v4_typed 169 254 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 168 63 129 16 = 0 /\
    os_net_access_os_net_zone_v4_typed 168 63 129 17 = 3 /\
    os_net_access_os_net_zone_v4_typed 192 0 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 0 0 170 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 0 2 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 31 196 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 52 193 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 88 99 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 192 175 48 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 198 17 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 198 18 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 198 19 255 255 = 0 /\
    os_net_access_os_net_zone_v4_typed 198 20 0 1 = 3 /\
    os_net_access_os_net_zone_v4_typed 198 51 100 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 203 0 113 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 223 255 255 255 = 3 /\
    os_net_access_os_net_zone_v4_typed 224 0 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 240 0 0 1 = 0 /\
    os_net_access_os_net_zone_v4_typed 255 255 255 255 = 0 /\
    os_net_access_os_net_zone_v4_typed 93 184 216 34 = 3 /\
    os_net_access_os_net_zone_v4_typed 1 1 1 1 = 3 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 0 0 0 = 0 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 0 0 1 = 1 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 0 43518 43518 = 0 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 32512 1 = 1 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 43518 43518 = 0 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 2560 1 = 2 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 0 65535 23992 55330 = 3 /\
    os_net_access_os_net_zone_v6_typed 0 0 0 0 65535 0 32512 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 100 65435 0 0 0 0 23992 55330 = 3 /\
    os_net_access_os_net_zone_v6_typed 100 65435 0 0 0 0 43518 43518 = 0 /\
    os_net_access_os_net_zone_v6_typed 100 65435 0 0 0 0 2560 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 100 65435 1 0 0 0 23992 55330 = 0 /\
    os_net_access_os_net_zone_v6_typed 256 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 64512 0 0 0 0 0 0 1 = 2 /\
    os_net_access_os_net_zone_v6_typed 64786 13398 30874 0 0 0 0 1 = 2 /\
    os_net_access_os_net_zone_v6_typed 64768 3778 0 0 0 0 0 596 = 0 /\
    os_net_access_os_net_zone_v6_typed 64800 206 0 0 0 0 0 596 = 0 /\
    os_net_access_os_net_zone_v6_typed 65152 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 65216 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 65282 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 0 16694 58232 32768 25535 16383 64978 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 2 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 511 65535 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8193 512 0 0 0 0 0 1 = 3 /\
    os_net_access_os_net_zone_v6_typed 8193 3512 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 8194 43518 43518 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 16383 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 16383 4096 0 0 0 0 0 1 = 3 /\
    os_net_access_os_net_zone_v6_typed 24320 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 16384 0 0 0 0 0 0 1 = 0 /\
    os_net_access_os_net_zone_v6_typed 9734 10240 544 1 584 6291 9672 6470 = 3 := by
  exact (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro
      (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (by decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- ===========================================================================
-- 10. Axiom audit of every public theorem
-- ===========================================================================

#print axioms W
#print axioms and_fix
#print axioms W_and
#print axioms w0
#print axioms w1
#print axioms w2
#print axioms w3
#print axioms w4
#print axioms w5
#print axioms w6
#print axioms w7
#print axioms w8
#print axioms w9
#print axioms w10
#print axioms w12
#print axioms w13
#print axioms w16
#print axioms w18
#print axioms w19
#print axioms w24
#print axioms w31
#print axioms w32
#print axioms w39
#print axioms w48
#print axioms w51
#print axioms w52
#print axioms w56
#print axioms w63
#print axioms w64
#print axioms w88
#print axioms w99
#print axioms w100
#print axioms w113
#print axioms w127
#print axioms w128
#print axioms w129
#print axioms w168
#print axioms w169
#print axioms w172
#print axioms w175
#print axioms w192
#print axioms w193
#print axioms w196
#print axioms w198
#print axioms w200
#print axioms w203
#print axioms w206
#print axioms w224
#print axioms w254
#print axioms w255
#print axioms w256
#print axioms w301
#print axioms w302
#print axioms w303
#print axioms w307
#print axioms w308
#print axioms w512
#print axioms w596
#print axioms w3512
#print axioms w3778
#print axioms w4096
#print axioms w8192
#print axioms w8193
#print axioms w8194
#print axioms w16383
#print axioms w64512
#print axioms w64768
#print axioms w64800
#print axioms w65023
#print axioms w65435
#print axioms w65535
#print axioms w65536
#print axioms wmax
#print axioms fix0
#print axioms fix1
#print axioms fix2
#print axioms fix3
#print axioms fix4
#print axioms fix5
#print axioms fix6
#print axioms fix7
#print axioms fix8
#print axioms fix9
#print axioms fix10
#print axioms fix12
#print axioms fix13
#print axioms fix16
#print axioms fix18
#print axioms fix19
#print axioms fix24
#print axioms fix31
#print axioms fix32
#print axioms fix39
#print axioms fix48
#print axioms fix51
#print axioms fix52
#print axioms fix56
#print axioms fix63
#print axioms fix64
#print axioms fix88
#print axioms fix99
#print axioms fix100
#print axioms fix113
#print axioms fix127
#print axioms fix128
#print axioms fix129
#print axioms fix168
#print axioms fix169
#print axioms fix172
#print axioms fix175
#print axioms fix192
#print axioms fix193
#print axioms fix196
#print axioms fix198
#print axioms fix200
#print axioms fix203
#print axioms fix206
#print axioms fix224
#print axioms fix254
#print axioms fix255
#print axioms fix256
#print axioms fix301
#print axioms fix302
#print axioms fix303
#print axioms fix307
#print axioms fix308
#print axioms fix512
#print axioms fix596
#print axioms fix3512
#print axioms fix3778
#print axioms fix4096
#print axioms fix8192
#print axioms fix8193
#print axioms fix8194
#print axioms fix16383
#print axioms fix64512
#print axioms fix64768
#print axioms fix64800
#print axioms fix65023
#print axioms fix65435
#print axioms fix65535
#print axioms fix65536
#print axioms fixmax
#print axioms dite_false_iff
#print axioms dite_bool_iff
#print axioms nat_of
#print axioms valid_id_iff
#print axioms valid_ts_iff
#print axioms flag_iff
#print axioms mask_iff
#print axioms lease_iff
#print axioms sinks39
#print axioms sinks_iff
#print axioms bit32
#print axioms bit32_iff
#print axioms ops0_iff
#print axioms ops1_iff
#print axioms ops2_iff
#print axioms cap_scheme_iff
#print axioms scheme_ok_iff
#print axioms port_iff
#print axioms zs_eq
#print axioms zb_eq
#print axioms zs_fix
#print axioms zb_fix
#print axioms W_zs
#print axioms W_zb
#print axioms prov_iff
#print axioms zone_ok_iff
#print axioms cap_live_nq_iff
#print axioms cap_live_iff
#print axioms sub_eq
#print axioms chunk_iff
#print axioms quota_iff
#print axioms stream_iff
#print axioms dite_true_iff
#print axioms hop_iff
#print axioms flags2_cases
#print axioms meta1_cases
#print axioms pflags3_cases
#print axioms fsflags3_cases
#print axioms ops2_cases
#print axioms scheme1_cases
#print axioms plain_cases
#print axioms zones_ge2
#print axioms sinks16_cases
#print axioms sinks_shape_of
#print axioms zs16
#print axioms zs_1
#print axioms zs_2
#print axioms zs_3
#print axioms zb_1
#print axioms zb_2
#print axioms zb_3
#print axioms provk_iff
#print axioms zonek_iff
#print axioms livenqk_iff
#print axioms livek_iff
#print axioms quotak_iff
#print axioms chunkk_iff
#print axioms streamk_iff
#print axioms chain_iff
#print axioms pair_iff
#print axioms resolve_iff
#print axioms dial_iff
#print axioms flow_iff
#print axioms session_iff
#print axioms tx_iff
#print axioms rx_iff
#print axioms listen_iff
#print axioms accept_iff
#print axioms derive_iff
#print axioms revoke_iff
#print axioms admin_iff
#print axioms bite
#print axioms zone_v4_nf
#print axioms zone_v4_fix
#print axioms zone_v6_nf
#print axioms ite_ite_same
#print axioms shr8
#print axioms and255
#print axioms zone_v4_eq_spec
#print axioms zone_v6_eq_spec
#print axioms redirect_nf
#print axioms deny_iff
#print axioms lan_iff
#print axioms gua_iff
#print axioms N2_zone_v4_spec
#print axioms N2_zone_v6_spec
#print axioms N2a_zone_range
#print axioms N2b_zone_malformed
#print axioms N2c_zone_v4_iff
#print axioms N2c_v4_this_network
#print axioms N2c_v4_cloud_metadata
#print axioms N2c_v4_platform_endpoint
#print axioms N2c_v4_link_local
#print axioms N2c_v4_ietf_protocol
#print axioms N2c_v4_test_net_1
#print axioms N2c_v4_test_net_2
#print axioms N2c_v4_test_net_3
#print axioms N2c_v4_as112
#print axioms N2c_v4_as112_direct
#print axioms N2c_v4_amt
#print axioms N2c_v4_relay_6to4
#print axioms N2c_v4_benchmarking
#print axioms N2c_v4_multicast_reserved
#print axioms N2c_v4_loopback
#print axioms N2c_v4_rfc1918_10
#print axioms N2c_v4_rfc1918_172
#print axioms N2c_v4_rfc1918_192
#print axioms N2c_v4_cgnat
#print axioms N2d_zone_v6_cases
#print axioms N9_redirect_policy
#print axioms N13_chain_alive_canonical
#print axioms N16_redirect_step
#print axioms N16_zone_v4
#print axioms N16_zone_v6
#print axioms N2_zone_classification
#print axioms N1_resolve
#print axioms N1_dial
#print axioms N1_flow
#print axioms N1_listen
#print axioms N1_accept
#print axioms N1_derive
#print axioms N1_admin
#print axioms N1_lifecycle_and_quarantine
#print axioms N3_dial
#print axioms N3_flow
#print axioms N3_listen
#print axioms N3_accept
#print axioms N3_zone_sink_confinement
#print axioms N4_dial
#print axioms N4_flow
#print axioms N4_tx
#print axioms N4_resolve_query
#print axioms N4_provenance_egress
#print axioms N5_tls_session_gate
#print axioms N6_resolve
#print axioms N6_dial
#print axioms N6_flow
#print axioms N6_scheme_port_host
#print axioms N7_resolve
#print axioms N7_dial
#print axioms N7_flow
#print axioms N7_listen
#print axioms N7_accept
#print axioms N7_admin
#print axioms N7_untrusted_confinement
#print axioms N8_derive_attenuation
#print axioms N10_tx
#print axioms N10_rx
#print axioms N10_stream_liveness_and_quota
#print axioms N11_flow_pairing
#print axioms N12_quota
#print axioms N12_chunk
#print axioms N12_quota_no_overflow
#print axioms N14_listen
#print axioms N14_accept
#print axioms N14_listen_accept
#print axioms N15_admin_supervisor_only
#print axioms N18_revoke_authority
#print axioms N16_chain_alive
#print axioms N16_prov_ok
#print axioms N16_zone_ok
#print axioms N16_cap_live_nq
#print axioms N16_cap_live
#print axioms N16_quota_admit
#print axioms N16_chunk_admit
#print axioms N16_flow_pair_ok
#print axioms N16_resolve
#print axioms N16_dial
#print axioms N16_flow
#print axioms N16_session
#print axioms N16_stream_live
#print axioms N16_tx_chunk
#print axioms N16_rx_chunk
#print axioms N16_listen
#print axioms N16_accept
#print axioms N16_derive
#print axioms N16_revoke
#print axioms N16_admin
#print axioms N16_deny_by_default_bounds
#print axioms NW1_flow_positive
#print axioms NW2_flow_negatives
#print axioms NW3_chrome_dial
#print axioms NW4_untrusted_dial
#print axioms NW5_redirect_truth_table
#print axioms NW6_derive_shapes
#print axioms NW7_listen
#print axioms NW8_tx_chunk
#print axioms NW9_quota
#print axioms NW10_chain
#print axioms NW12_session_modes
#print axioms NW13_rx_chunk
#print axioms NW14_admin
#print axioms NW15_revoke
#print axioms NW16_accept
#print axioms NW17_resolve
#print axioms NW18_provenance_pairs
#print axioms NW19_ip_literal_host
#print axioms NW11_zone_vectors

end OsNetAccessSafety
