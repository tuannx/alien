-- @alien-proof: extracted
/-
UnifiedRefinementProofs.lean -- machine-checked refinement proofs of the extracted AlienOS
`unified_x64` Typed Alien-S leaves (`ExtractedUnified.lean`, generated directly from
`examples/alien_os/unified_x64/{kernel_emit,virtio_gpu_input}.aln` by `tools/os_unified_extract.aln`).

Init-only Lean 4.36.0, `0 sorry`, zero `native_decide` / `bv_decide`, zero custom axioms.
Covers all 4 security domains of the unified_x64 kernel:
  1. Cap32 One-Shot & ABA Non-Forgery (`cap32_mint`, `cap32_check_consume`, `cap32_revoke_slot`).
  2. VirtIO-GPU 2D Trusted-Overlay Isolation (`vgpu_rect_safe`, `vgpu_submit_cmd`, `vgpu_poll_resp`).
  3. Linear Moved-Page IPC & User Page Table (`upt_map`, `upt_lookup`, `upt_tomb`, `cap_grant`, `ipc_take`).
  4. D4a 8/16-bit VirtIO Ring & Device Bounds Safety (`vq_desc`, `vq_publish`, `vq_take`,
     `blk_submit`, `blk_done`, `vinp_post_event`, `vinp_poll_event`, `ioapic_route`, `ioapic_mask`).
-/
import ExtractedUnified

namespace AlienOSUnifiedExtract

/-! ## Section 0: Byte-Memory, Slice & MMIO Foundations -/

private theorem rdLE_lt (m : Nat -> BitVec 8) (b w : Nat) : rdLE m b w < 2 ^ (8 * w) := by
  induction w generalizing b with
  | zero => simp [rdLE]
  | succ w ih =>
    have h1 : (m b).toNat < 256 := (m b).isLt; have h2 := ih (b + 1)
    have h3 : 2 ^ (8 * (w + 1)) = 256 * 2 ^ (8 * w) := by rw [show 8 * (w + 1) = 8 + 8 * w by omega, Nat.pow_add]
    simp only [rdLE, h3]; omega

private theorem wrLE_outside (m : Nat -> BitVec 8) (b v w j : Nat) (h : j < b \/ b + w <= j) : wrLE m b v w j = m
    j := by
  induction w generalizing m b v with
  | zero => rfl
  | succ w ih => simp only [wrLE]; rw [ih _ _ _ (by omega)]; simp only [show Ne j b by omega, ite_false]

private theorem rdLE_congr (m m' : Nat -> BitVec 8) (c w : Nat) (h : forall j, c <= j -> j < c + w -> m j = m' j) : rdLE
    m c w = rdLE m' c w := by
  induction w generalizing c with
  | zero => rfl
  | succ w ih => simp only [rdLE]; rw [h c (by omega) (by omega), ih (c + 1) (fun j h1 h2 => h j (by omega) (by omega))]

private theorem rdLE_wrLE_disj (m : Nat -> BitVec 8) (b v w c w' : Nat) (h : c + w' <= b \/ b + w <= c) : rdLE
    (wrLE m b v w) c w' = rdLE m c w' := rdLE_congr _ _ _ _ (fun j h1 h2 => wrLE_outside m b v w j (by omega))

private theorem rdLE_wrLE_self (m : Nat -> BitVec 8) (b v w : Nat) : rdLE (wrLE m b v w) b w = v % 2 ^ (8 * w) := by
  induction w generalizing m b v with
  | zero => simp [rdLE, Nat.mod_one]
  | succ w ih =>
    simp only [wrLE, rdLE]; rw [wrLE_outside _ _ _ _ _ (by omega), ih]; simp only [ite_true, BitVec.toNat_ofNat]
    rw [show 8 * (w + 1) = 8 + 8 * w by omega, Nat.pow_add, Nat.mod_mul]

private theorem load_eq_some {s : Slice} {i : W} {off w : Nat} {v : W} : s.load i off w = some v <-> inRange s i
    (off + w) = true /\ v = BitVec.ofNat 64 (rdLE s.mem (i.toNat + off) w) := by
  unfold Slice.load; by_cases h : inRange s i (off + w) = true
  simp only [h, reduceIte, Option.some.injEq, true_and]; exact eq_comm; simp [h]

private theorem store_eq_some {s s' : Slice} {i : W} {off w : Nat} {v : W} : s.store i off w v = some s' <->
    (inRange s i (off + w) = true /\ (w = 8 \/ v.toNat < 2 ^ (8 * w))) /\ s' = Slice.mk s.len
    (wrLE s.mem (i.toNat + off) v.toNat w) := by
  unfold Slice.store; by_cases h : (inRange s i (off + w) && (decide (w = 8) || decide (v.toNat < 2 ^ (8 * w)))) = true
  simp only [h, reduceIte, Option.some.injEq]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [h, true_and]; exact eq_comm; simp only [h, Bool.false_eq_true, reduceIte]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [reduceCtorEq, false_iff, not_and]
  intro h1; exact absurd h1 h

private theorem mmioStore_eq_some {s s' : Slice} {i : W} {w : Nat} {v : W} : s.mmioStore i w v = some s' <->
    ((inRange s i w = true /\ i.toNat % w = 0) /\ (w = 8 \/ v.toNat < 2 ^ (8 * w))) /\ s' = Slice.mk s.len
    (wrLE s.mem i.toNat v.toNat w) := by
  unfold Slice.mmioStore; by_cases h : ((inRange s i w && decide (i.toNat % w = 0)) &&
      (decide (w = 8) || decide (v.toNat < 2 ^ (8 * w)))) = true; simp only [h, reduceIte, Option.some.injEq]; simp only
      [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; simp only [h, true_and]; exact eq_comm; simp only
      [h, Bool.false_eq_true, reduceIte]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; simp
      only [reduceCtorEq, false_iff, not_and]; intro h1; exact absurd h1 h

private theorem mmioLoad_eq_some {s : Slice} {i : W} {w : Nat} {v : W} : s.mmioLoad i w = some v <->
    (inRange s i w = true /\ i.toNat % w = 0) /\ v = BitVec.ofNat 64 (rdLE s.mem i.toNat w) := by
  unfold Slice.mmioLoad; by_cases h : (inRange s i w && decide (i.toNat % w = 0)) = true; simp only
      [h, reduceIte, Option.some.injEq]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simp only [h, true_and];
      exact eq_comm; simp only [h, Bool.false_eq_true, reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h;
      simp only [reduceCtorEq, false_iff, not_and]; intro h1; exact absurd h1 h

private theorem bind_some_elim {A B : Type} {o : Option A} {f : A -> Option B} {y : B} {P : Prop}
    (k : forall x, o = some x -> f x = some y -> P) : Option.bind o f = some y -> P := by
  intro h; cases o; cases h; exact k _ rfl h

private theorem store_preserves_len_and_outside {s s' : Slice} {i : W} {off w : Nat} {v : W}
    (h : s.store i off w v = some s') : s'.len = s.len /\ forall j, j < i.toNat + off \/ i.toNat + off + w <= j ->
    s'.mem j = s.mem j := by
  have xq86292 := store_eq_some.mp h; cases xq86292; rename_i _ xq86293; subst xq86293
  exact (.intro rfl (fun j hj => wrLE_outside s.mem (i.toNat + off) v.toNat w j hj))

private theorem mmioStore_preserves_len_and_outside {s s' : Slice} {i : W} {w : Nat} {v : W}
    (h : s.mmioStore i w v = some s') : s'.len = s.len /\ forall j, j < i.toNat \/ i.toNat + w <= j -> s'.mem j = s.mem
    j := by
  have xq86294 := mmioStore_eq_some.mp h; cases xq86294; rename_i _ xq86295; subst xq86295
  exact (.intro rfl (fun j hj => wrLE_outside s.mem i.toNat v.toNat w j hj))

private theorem slt_eq_true_iff (a b : W) : BitVec.slt a b = true <-> a.toInt < b.toInt := by simp [BitVec.slt]

private theorem sle_eq_true_iff (a b : W) : BitVec.sle a b = true <-> a.toInt <= b.toInt := by simp [BitVec.sle]

private theorem ult_eq_true_iff (a b : W) : BitVec.ult a b = true <-> a.toNat < b.toNat := by simp [BitVec.ult]

private theorem ule_eq_true_iff (a b : W) : BitVec.ule a b = true <-> a.toNat <= b.toNat := by simp [BitVec.ule]

private theorem slt_eq_false_iff (a b : W) : BitVec.slt a b = false <-> b.toInt <= a.toInt := by
  have := slt_eq_true_iff a b; cases h : BitVec.slt a b <;> simp [h] at this |- <;> omega

private theorem sle_eq_false_iff (a b : W) : BitVec.sle a b = false <-> b.toInt < a.toInt := by
  have := sle_eq_true_iff a b; cases h : BitVec.sle a b <;> simp [h] at this |- <;> omega

private theorem ult_eq_false_iff (a b : W) : BitVec.ult a b = false <-> b.toNat <= a.toNat := by
  have := ult_eq_true_iff a b; cases h : BitVec.ult a b <;> simp [h] at this |- <;> omega

private theorem ule_eq_false_iff (a b : W) : BitVec.ule a b = false <-> b.toNat < a.toNat := by
  have := ule_eq_true_iff a b; cases h : BitVec.ule a b <;> simp [h] at this |- <;> omega

private theorem toInt_eq_toNat_of_lt {x : W} (h : x.toNat < 2 ^ 63) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem inRange_of_toNat {s : Slice} {i : W} {span : Nat} (hi : i.toNat < 2 ^ 63)
    (hlen : (i.toNat + span : Int) <= s.len.toInt) : inRange s i span = true := by
  unfold inRange; rw [toInt_eq_toNat_of_lt hi]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem toNat_shl5_of_le31 {slot : W} (h : slot.toNat <= 31) : (slot <<< 5).toNat = slot.toNat * 32 := by
  have h1 : (slot <<< 5).toNat = (slot.toNat * 2 ^ 5) % 2 ^ 64 := by simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [h1]; omega

private theorem cap32_inRange {tbl : Slice} {slot : W} {off w : Nat} (hlen : (1024 : Int) <= tbl.len.toInt)
    (hs : slot.toNat <= 31) (hspan : off + w <= 32) : inRange tbl (slot <<< 5) (off + w) = true := by
  apply inRange_of_toNat; (iterate 2 rw [toNat_shl5_of_le31 hs]; omega)

private theorem mask32_getLsbD : forall i : Fin 64, (4294967295 : W).getLsbD i.val = decide (i.val < 32) := by decide

private theorem bitvec_pack32_lo {a b : W} (ha : a.toNat < 2 ^ 32) : ((a ||| (b <<< 32)) &&& (4294967295 : W)) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask := mask32_getLsbD ⟨i, hi⟩
  by_cases h32 : i < 32; simp only [h32, decide_true] at hmask; rw [hmask]; simp [show Not (32 <= i) by omega]
  simp only [h32, decide_false] at hmask
  have ha0 : a.getLsbD i = false := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (by have : 2 ^ 32 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
  rw [hmask, ha0]; simp

private theorem bitvec_pack32_hi {a b : W} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) : ((a ||| (b <<< 32)) >>>
    32) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]; by_cases h32 : i < 32; have ha0 : a.getLsbD (32 + i) = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (by have : 2 ^ 32 <= 2 ^ (32 + i) := Nat.pow_le_pow_right (by omega) (by omega); omega)
  rw [ha0]; simp [show 32 + i < 64 by omega, show 32 + i - 32 = i by omega]; have ha0 : a.getLsbD (32 + i) = false := by
    simp only [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (by
      have hlt := a.isLt; have : 2 ^ 64 <= 2 ^ (32 + i) := Nat.pow_le_pow_right (by omega) (by omega); omega)
  have hb0 : b.getLsbD i = false := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (by have : 2 ^ 32 <= 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
  rw [ha0, hb0]; simp [show Not (32 + i < 64) by omega]

/-! ## Section 1: Cap32 One-Shot & ABA Non-Forgery -/

/-- `cap32_mint` fails closed without mutating `tbl` when `tbl.len < 1024`. -/
theorem cap32_mint_short_table_fails (tbl objs : Slice) (slot_oid rf : W) (hlen : BitVec.slt tbl.len (1024 : W) =
    true) : cap32_mint tbl objs slot_oid rf = some ((-1 : W), tbl) := by unfold cap32_mint; simp only [hlen, reduceIte]

/-- `cap32_mint` fails closed when the slot index exceeds 31. -/
theorem cap32_mint_bad_slot_fails (tbl objs : Slice) (slot_oid rf : W) (hslot : BitVec.ult (31 : W)
    (slot_oid &&& (4294967295 : W)) = true) : cap32_mint tbl objs slot_oid rf = some ((-1 : W), tbl) := by
  unfold cap32_mint; dsimp only; by_cases hlen : BitVec.slt tbl.len (1024 : W) = true; simp only [hlen, reduceIte]
  simp only [hlen, Bool.false_eq_true, reduceIte, hslot, Bool.true_or]

/-- `cap32_mint` refuses to overwrite a live slot (`(fl &&& 1) != 0`), returning `-1` without mutating `tbl`. -/
theorem cap32_mint_live_slot_fails_closed (tbl objs tbl' : Slice) (slot_oid rf cur_fl h : W)
    (hfl : tbl.load ((slot_oid &&& (4294967295 : W)) <<< 5) 26 2 = some cur_fl) (hlive : (cur_fl &&& (1 : W)) !=
    (0 : W)) (hmint : cap32_mint tbl objs slot_oid rf = some (h, tbl')) : h = (-1 : W) /\ tbl' = tbl := by
  unfold cap32_mint at hmint; dsimp only at hmint; split at hmint; (cases hmint; exact (.intro rfl rfl)); split at hmint
  (cases hmint; exact (.intro rfl rfl)); (revert hmint; refine bind_some_elim fun ep _ hmint => ?_); split at hmint
  (cases hmint; exact (.intro rfl rfl)); rw [hfl] at hmint; simp only [Option.bind_some, hlive, reduceIte] at hmint
  cases hmint; exact (.intro rfl rfl)

/-- Saturation retirement: once a slot's stored generation reaches `2147483646` (including
the saturated sentinel `2147483647`), `cap32_mint` refuses to mint into that slot (`-1`)
without mutating `tbl`, permanently retiring the slot against ABA handle reuse. -/
theorem cap32_mint_saturated_slot_retired (tbl objs tbl' : Slice) (slot_oid rf prev h : W)
    (hprev : tbl.load ((slot_oid &&& (4294967295 : W)) <<< 5) 20 4 = some prev) (hsat : 2147483646 <= prev.toNat)
    (hmint : cap32_mint tbl objs slot_oid rf = some (h, tbl')) : h = (-1 : W) /\ tbl' = tbl := by
  have hlt32 : prev.toNat < 2 ^ 32 := by
    have xq86296 := load_eq_some.mp hprev; cases xq86296; rename_i _ xq86297; subst xq86297
    have hlt := rdLE_lt tbl.mem (((slot_oid &&& (4294967295 : W)) <<< 5).toNat + 20) 4; rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt
  have hsle : BitVec.sle (2147483646 : W) prev = true := by
    rw [sle_eq_true_iff, toInt_eq_toNat_of_lt (x := prev) (by omega)]
    (have h2 : (2147483646 : W).toInt = 2147483646 := by decide); rw [h2]; omega
  unfold cap32_mint at hmint; dsimp only at hmint; split at hmint; (cases hmint; exact (.intro rfl rfl)); split at hmint
  (cases hmint; exact (.intro rfl rfl)); (revert hmint; refine bind_some_elim fun ep _ hmint => ?_); split at hmint
  (cases hmint; exact (.intro rfl rfl)); (revert hmint; refine bind_some_elim fun cur_fl _ hmint => ?_); split at hmint
  cases hmint; exact (.intro rfl rfl)
  rw [hprev] at hmint; simp only [Option.bind_some, hsle, Bool.or_true, reduceIte] at hmint
  cases hmint; exact (.intro rfl rfl)

/-- `cap32_mint` fails closed when rights are zero or the active flag bit is clear. -/
theorem cap32_mint_zero_rights_or_inactive_fails (tbl objs : Slice) (slot_oid rf : W)
    (hbad : (rf &&& (4294967295 : W)) = (0 : W) \/ (((rf >>> 32) &&& (3 : W)) &&& (1 : W)) = (0 : W)) : cap32_mint tbl
    objs slot_oid rf = some ((-1 : W), tbl) := by
  unfold cap32_mint; dsimp only; by_cases hlen : BitVec.slt tbl.len (1024 : W) = true; simp only [hlen, reduceIte];
      rcases hbad with hr | hf; simp only [hlen, Bool.false_eq_true, reduceIte, hr, beq_self_eq_true, Bool.true_or,
      Bool.or_true]; simp only [hlen, Bool.false_eq_true, reduceIte, hf, beq_self_eq_true, Bool.or_true]

/-- `cap32_mint` preserves `tbl.len` and every byte outside the target 32-byte slot `[slot*32, slot*32+32)`. -/
theorem cap32_mint_slot_isolation (tbl objs tbl' : Slice) (slot_oid rf h : W) (hmint : cap32_mint tbl objs slot_oid rf =
    some (h, tbl')) : tbl'.len = tbl.len /\ forall j, j < (slot_oid &&& (4294967295 : W)).toNat * 32 \/
    (slot_oid &&& (4294967295 : W)).toNat * 32 + 32 <= j -> tbl'.mem j = tbl.mem j := by
  unfold cap32_mint at hmint; dsimp only at hmint; split at hmint; cases hmint; exact (.intro rfl (fun _ _ => rfl))
  split at hmint; (cases hmint; exact (.intro rfl (fun _ _ => rfl))); rename_i hlen hbad
  have hsle : (slot_oid &&& (4294967295 : W)).toNat <= 31 := by
    simp only [Bool.or_eq_true, not_or] at hbad
    have h1 : BitVec.ult (31 : W) (slot_oid &&& (4294967295 : W)) = false := by
      refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hbad.1
    have := (ult_eq_false_iff _ _).mp h1; simpa using this
  have hoff : ((slot_oid &&& (4294967295 : W)) <<< 5).toNat = (slot_oid &&& (4294967295 : W)).toNat *
      32 := toNat_shl5_of_le31 hsle
  (revert hmint; refine bind_some_elim fun ep _ hmint => ?_); split at hmint
  (cases hmint; exact (.intro rfl (fun _ _ => rfl))); revert hmint; refine bind_some_elim fun cur_fl _ hmint => ?_
  split at hmint; cases hmint; exact (.intro rfl (fun _ _ => rfl))
  (revert hmint; refine bind_some_elim fun prev _ hmint => ?_); split at hmint
  (cases hmint; exact (.intro rfl (fun _ _ => rfl))); revert hmint; refine bind_some_elim fun t1 ht1 hmint => ?_
  revert hmint; refine bind_some_elim fun t2 ht2 hmint => ?_
  revert hmint; refine bind_some_elim fun t3 ht3 hmint => ?_
  revert hmint; refine bind_some_elim fun t4 ht4 hmint => ?_
  revert hmint; refine bind_some_elim fun t5 ht5 hmint => ?_
  (revert hmint; refine bind_some_elim fun t6 ht6 hmint => ?_); cases hmint
  have p1 := store_preserves_len_and_outside ht1; have p2 := store_preserves_len_and_outside ht2
  have p3 := store_preserves_len_and_outside ht3; have p4 := store_preserves_len_and_outside ht4
  have p5 := store_preserves_len_and_outside ht5; have p6 := store_preserves_len_and_outside ht6
  refine (.intro (by rw [p6.1, p5.1, p4.1, p3.1, p2.1, p1.1]) (fun j hj => ?_))
  rw [p6.2 j (by omega), p5.2 j (by omega), p4.2 j (by omega), p3.2 j (by omega), p2.2 j (by omega), p1.2 j (by omega)]

/-- `cap32_check_consume` fails closed without mutation on short tables, negative handles, or zero required rights. -/
theorem cap32_check_consume_short_or_neg_fails (tbl objs : Slice) (handle req : W) (hbad : BitVec.slt tbl.len
    (1024 : W) = true \/ BitVec.slt handle (0 : W) = true \/ req = (0 : W)) : cap32_check_consume tbl objs handle req =
    some ((0 : W), tbl) := by
  unfold cap32_check_consume; dsimp only; rcases hbad with h1 | h2 | h3; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.true_or, Bool.or_true, reduceIte]; simp only [h3, beq_self_eq_true, Bool.or_true, reduceIte]

/-- Necessary authorization conditions for `cap32_check_consume`: returning `some (1, tbl')`
necessarily implies `tbl.len >= 1024`, valid slot `<= 31`, positive handle generation, active flag
bit 0 set, slot generation equal to `handle >>> 32`, positive object epoch matching live
`obj_get_epoch`, and stored rights covering every requested bit `req`. -/
theorem cap32_check_consume_ok_implies_valid (tbl objs tbl' : Slice) (handle req : W)
    (hok : cap32_check_consume tbl objs handle req = some ((1 : W), tbl')) : BitVec.slt tbl.len (1024 : W) = false /\
    (handle &&& (4294967295 : W)).toNat <= 31 /\ BitVec.sle (handle >>> 32) (0 : W) = false /\ exists fl se oid cep cur
    r, tbl.load ((handle &&& (4294967295 : W)) <<< 5) 26 2 = some fl /\ Ne (fl &&& (1 : W)) (0 : W) /\ tbl.load
    ((handle &&& (4294967295 : W)) <<< 5) 20 4 = some se /\ se = (handle >>> 32) /\ tbl.load
    ((handle &&& (4294967295 : W)) <<< 5) 0 8 = some oid /\ tbl.load ((handle &&& (4294967295 : W)) <<< 5) 8 8 = some
    cep /\ obj_get_epoch objs oid = some cur /\ BitVec.sle cep (0 : W) = false /\ cep = cur /\ tbl.load
    ((handle &&& (4294967295 : W)) <<< 5) 16 4 = some r /\ (r &&& req) = req := by
  unfold cap32_check_consume at hok; dsimp only at hok; split at hok; (cases hok); rename_i hg1; split at hok; cases hok
  rename_i hg2; revert hok; refine bind_some_elim fun fl hfl hok => ?_
  (revert hok; refine bind_some_elim fun se hse hok => ?_); split at hok; (cases hok); rename_i hg3
  (revert hok; refine bind_some_elim fun oid hoid hok => ?_); revert hok; refine bind_some_elim fun cep hcep hok => ?_
  (revert hok; refine bind_some_elim fun cur hcur hok => ?_); revert hok; refine bind_some_elim fun r hr hok => ?_
  split at hok; (cases hok); rename_i hg4; simp only [Bool.or_eq_true, not_or] at hg1 hg2 hg3 hg4
  have hlen : BitVec.slt tbl.len (1024 : W) = false := by
    refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hg1.1
  have hslot : (handle &&& (4294967295 : W)).toNat <= 31 := by
    have h1 : BitVec.ult (31 : W) (handle &&& (4294967295 : W)) = false := by
      refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hg2.1
    simpa using (ult_eq_false_iff _ _).mp h1
  have hgen : BitVec.sle (handle >>> 32) (0 : W) = false := by
    refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hg2.2
  have hact : Ne (fl &&& (1 : W)) (0 : W) := by intro hz; apply hg3.1; rw [hz]; rfl
  have hse_eq : se = (handle >>> 32) := by
    apply Classical.byContradiction; intro hne; apply hg3.2; exact bne_iff_ne.mpr hne
  have hcep_pos : BitVec.sle cep (0 : W) = false := by refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hg4.1
  have hcep_eq : cep = cur := by apply Classical.byContradiction; intro hne; apply hg4.2.1; exact bne_iff_ne.mpr hne
  have hr_ok : (r &&& req) = req := by
    apply Classical.byContradiction; intro hne; apply hg4.2.2; exact bne_iff_ne.mpr hne
  exact (.intro hlen (.intro hslot (.intro hgen (.intro fl (.intro se (.intro oid
      (.intro cep (.intro cur (.intro r (.intro hfl (.intro hact (.intro hse (.intro hse_eq
      (.intro hoid (.intro hcep (.intro hcur (.intro hcep_pos (.intro hcep_eq (.intro hr hr_ok)))))))))))))))))))

/-- If `cap32_check_consume` succeeds (`1`), the slot's stored rights necessarily cover all requested bits `req`. -/
theorem cap32_check_consume_requires_rights (tbl objs tbl' : Slice) (handle req : W) (hok : cap32_check_consume tbl objs
    handle req = some ((1 : W), tbl')) : exists r, tbl.load ((handle &&& (4294967295 : W)) <<< 5) 16 4 = some r /\
    (r &&& req) = req := by
  unfold cap32_check_consume at hok; dsimp only at hok; split at hok; (cases hok); split at hok; (cases hok);
      (revert hok; refine bind_some_elim fun fl _ hok => ?_); (revert hok; refine bind_some_elim fun se _ hok => ?_);
      split at hok; (cases hok); (revert hok; refine bind_some_elim fun oid _ hok => ?_);
      (revert hok; refine bind_some_elim fun cep _ hok => ?_); (revert hok; refine bind_some_elim fun cur _ hok => ?_);
      (revert hok; refine bind_some_elim fun r hr hok => ?_); split at hok; (cases hok); rename_i hfail; simp only
      [Bool.or_eq_true, bne_iff_ne, not_or] at hfail; exact (.intro r (.intro hr (Classical.byContradiction hfail.2.2)))

/-- One-shot single-use guarantee: once a one-shot capability (`(fl &&& 2) != 0`) is consumed by
`cap32_check_consume`, any second `cap32_check_consume` with the same handle fails (`0`) without mutation. -/
theorem cap32_oneshot_single_use (tbl objs tbl' : Slice) (handle req req2 fl : W)
    (hfl : tbl.load ((handle &&& (4294967295 : W)) <<< 5) 26 2 = some fl) (honeshot : (fl &&& (2 : W)) != (0 : W))
    (hok : cap32_check_consume tbl objs handle req = some ((1 : W), tbl')) : cap32_check_consume tbl' objs handle req2 =
    some ((0 : W), tbl') := by
  unfold cap32_check_consume at hok; dsimp only at hok; split at hok; (cases hok); rename_i hguard1; split at hok
  (cases hok); rename_i hguard2; rw [hfl] at hok; simp only [Option.bind_some] at hok
  (revert hok; refine bind_some_elim fun se hse hok => ?_); split at hok; cases hok
  (revert hok; refine bind_some_elim fun oid _ hok => ?_); revert hok; refine bind_some_elim fun cep _ hok => ?_
  (revert hok; refine bind_some_elim fun cur _ hok => ?_); revert hok; refine bind_some_elim fun r _ hok => ?_
  split at hok; (cases hok); revert hok; refine bind_some_elim fun t1 ht1 hok => ?_
  (revert hok; refine bind_some_elim fun t2 ht2 hok => ?_); revert hok; refine bind_some_elim fun t3 ht3 hok => ?_
  cases hok
  have xq86298 := store_eq_some.mp ht1; cases xq86298; rename_i xq86299 xq86300; cases xq86299; rename_i hir1 _; subst
      xq86300
  have xq86301 := store_eq_some.mp ht2; cases xq86301; rename_i xq86302 xq86303; cases xq86302; rename_i hir2 _; subst
      xq86303
  have xq86304 := store_eq_some.mp ht3; cases xq86304; rename_i xq86305 xq86306; cases xq86305; rename_i hir3 _; subst
      xq86306
  have hfl_zero : (Slice.mk tbl.len (wrLE (wrLE (wrLE tbl.mem (((handle &&& 4294967295) <<< 5).toNat + 26) 0 2)
      (((handle &&& 4294967295) <<< 5).toNat + 16) 0 4) (((handle &&& 4294967295) <<< 5).toNat + 20)
      (if BitVec.slt se 2147483647 = true then se + 1 else 2147483647).toNat 4)).load
      ((handle &&& (4294967295 : W)) <<< 5) 26 2 = some (0 : W) := by
    rw [load_eq_some]; refine (.intro hir1 ?_)
    rw [rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_self]; rfl
  have hse_load : exists se', (Slice.mk tbl.len (wrLE (wrLE (wrLE tbl.mem (((handle &&& 4294967295) <<< 5).toNat + 26) 0
      2) (((handle &&& 4294967295) <<< 5).toNat + 16) 0 4) (((handle &&& 4294967295) <<< 5).toNat + 20)
      (if BitVec.slt se 2147483647 = true then se + 1 else 2147483647).toNat 4)).load
      ((handle &&& (4294967295 : W)) <<< 5) 20 4 = some se' := by
    exact (.intro _ (load_eq_some.mpr (.intro hir3 rfl)))
  (cases hse_load; rename_i se' hse'); unfold cap32_check_consume; dsimp only
  by_cases hg1 : (BitVec.slt tbl.len 1024 || (BitVec.slt handle 0 || (req2 == 0))) = true; simp only [hg1, reduceIte]
  have hz0 : (0 : W).toNat = 0 := rfl
  simp only [hg1, Bool.false_eq_true, reduceIte, hguard2, hz0, hfl_zero, hse', Option.bind_some]
  (have hz : (((0 : W) &&& (1 : W)) == (0 : W)) = true := by decide); simp only [hz, Bool.true_or, reduceIte]

/-- End-to-end one-shot single-use guarantee from `cap32_mint`: minting a handle with
`CAP_FLAG_ONESHOT` (`((rf >>> 32) &&& 2) != 0`) and consuming it once via `cap32_check_consume`
guarantees any second `cap32_check_consume` with that handle fails (`0`) without mutation,
without requiring any external hypothesis on the stored slot flags. -/
theorem cap32_mint_oneshot_single_use (tbl objs tbl1 tbl2 : Slice) (slot_oid rf h req req2 : W)
    (hmint : cap32_mint tbl objs slot_oid rf = some (h, tbl1)) (h_ok : Ne h (-1 : W))
    (honeshot : ((rf >>> 32) &&& (2 : W)) != (0 : W)) (hok : cap32_check_consume tbl1 objs h req = some
    ((1 : W), tbl2)) : cap32_check_consume tbl2 objs h req2 = some ((0 : W), tbl2) := by
  unfold cap32_mint at hmint; dsimp only at hmint; split at hmint; (cases hmint; exact absurd rfl h_ok); rename_i _
  split at hmint; (cases hmint; exact absurd rfl h_ok); rename_i hg2
  (revert hmint; refine bind_some_elim fun ep _ hmint => ?_); split at hmint; cases hmint; exact absurd rfl h_ok
  (revert hmint; refine bind_some_elim fun cur_fl _ hmint => ?_); split at hmint; cases hmint; exact absurd rfl h_ok
  (revert hmint; refine bind_some_elim fun prev _ hmint => ?_); split at hmint; cases hmint; exact absurd rfl h_ok
  revert hmint; refine bind_some_elim fun m1 hm1 hmint => ?_
  revert hmint; refine bind_some_elim fun m2 hm2 hmint => ?_
  revert hmint; refine bind_some_elim fun m3 hm3 hmint => ?_
  revert hmint; refine bind_some_elim fun m4 hm4 hmint => ?_
  revert hmint; refine bind_some_elim fun m5 hm5 hmint => ?_
  (revert hmint; refine bind_some_elim fun m6 hm6 hmint => ?_); cases hmint
  have xq86307 := store_eq_some.mp hm6; cases xq86307; rename_i xq86308 xq86309; cases xq86308; rename_i hmir6 _; subst
      xq86309
  have hsle : (slot_oid &&& (4294967295 : W)).toNat <= 31 := by
    simp only [Bool.or_eq_true, not_or] at hg2
    have h1 : BitVec.ult (31 : W) (slot_oid &&& (4294967295 : W)) = false := by
      refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hg2.1
    simpa using (ult_eq_false_iff _ _).mp h1
  have hslot_unp : (((slot_oid &&& (4294967295 : W)) ||| ((prev + (1 : W)) <<< 32)) &&& (4294967295 : W)) =
      (slot_oid &&& (4294967295 : W)) := bitvec_pack32_lo (by omega)
  have hfl_lt : (((rf >>> 32) &&& (3 : W))).toNat < 4 := by
    (have h3 : (3 : W).toNat = 2 ^ 2 - 1 := by decide); rw [BitVec.toNat_and, h3, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  have hfl_load : (Slice.mk m5.len (wrLE m5.mem (((slot_oid &&& (4294967295 : W)) <<< 5).toNat + 26)
      (((rf >>> 32) &&& (3 : W))).toNat 2)).load ((((slot_oid &&& (4294967295 : W)) ||| ((prev + (1 : W)) <<< 32)) &&&
      (4294967295 : W)) <<< 5) 26 2 = some ((rf >>> 32) &&& (3 : W)) := by
    rw [hslot_unp, load_eq_some]; refine (.intro hmir6 ?_); rw [rdLE_wrLE_self]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  have hfl_bit2 : ((((rf >>> 32) &&& (3 : W)) &&& (2 : W)) != (0 : W)) = true := by
    (have h32 : ((3 : W) &&& (2 : W)) = (2 : W) := by decide); rw [BitVec.and_assoc, h32]; exact honeshot
  exact cap32_oneshot_single_use _ objs tbl2 _ req req2 ((rf >>> 32) &&& (3 : W)) hfl_load hfl_bit2 hok

/-- `cap32_revoke_slot` preserves `tbl.len` and all bytes outside `[slot*32, slot*32+32)`, and
immediately invalidates any handle targeting `slot`. -/
theorem cap32_revoke_slot_isolates_and_invalidates (tbl objs tbl' : Slice) (slot handle req : W)
    (hrev : cap32_revoke_slot tbl slot = some ((0 : W), tbl')) (hsame : (handle &&& (4294967295 : W)) = slot) :
    tbl'.len = tbl.len /\ (forall j, j < slot.toNat * 32 \/ slot.toNat * 32 + 32 <= j -> tbl'.mem j = tbl.mem j) /\
    cap32_check_consume tbl' objs handle req = some ((0 : W), tbl') := by
  unfold cap32_revoke_slot at hrev; dsimp only at hrev; split at hrev; (cases hrev); rename_i hguard
  have hsle : slot.toNat <= 31 := by
    simp only [Bool.or_eq_true, not_or] at hguard
    have h1 : BitVec.ult (31 : W) slot = false := by refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hguard.2
    simpa using (ult_eq_false_iff _ _).mp h1
  have hoff : (slot <<< 5).toNat = slot.toNat * 32 := toNat_shl5_of_le31 hsle
  (revert hrev; refine bind_some_elim fun se _ hrev => ?_); revert hrev; refine bind_some_elim fun t1 ht1 hrev => ?_
  (revert hrev; refine bind_some_elim fun t2 ht2 hrev => ?_); revert hrev; refine bind_some_elim fun t3 ht3 hrev => ?_
  (cases hrev); have p1 := store_preserves_len_and_outside ht1; have p2 := store_preserves_len_and_outside ht2
  have p3 := store_preserves_len_and_outside ht3
  have xq86310 := store_eq_some.mp ht1; cases xq86310; rename_i xq86311 xq86312; cases xq86311; rename_i hir1 _; subst
      xq86312
  have xq86313 := store_eq_some.mp ht2; cases xq86313; rename_i xq86314 xq86315; cases xq86314; rename_i hir2 _; subst
      xq86315
  have xq86316 := store_eq_some.mp ht3; cases xq86316; rename_i xq86317 xq86318; cases xq86317; rename_i hir3 _; subst
      xq86318
  refine (.intro rfl (.intro (fun j hj => ?_) ?_)); rw [p3.2 j (by omega), p2.2 j (by omega), p1.2 j (by omega)]
  have hfl_zero : (Slice.mk tbl.len (wrLE (wrLE (wrLE tbl.mem ((slot <<< 5).toNat + 26) 0 2) ((slot <<< 5).toNat + 16) 0
      4) ((slot <<< 5).toNat + 20) (if BitVec.slt se 2147483647 = true then se + 1 else 2147483647).toNat 4)).load
      (slot <<< 5) 26 2 = some (0 : W) := by
    rw [load_eq_some]; refine (.intro hir1 ?_)
    rw [rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_self]; rfl
  have hse_load : exists se', (Slice.mk tbl.len (wrLE (wrLE (wrLE tbl.mem ((slot <<< 5).toNat + 26) 0 2)
      ((slot <<< 5).toNat + 16) 0 4) ((slot <<< 5).toNat + 20) (if BitVec.slt se 2147483647 = true
      then se + 1 else 2147483647).toNat 4)).load (slot <<< 5) 20 4 = some se' := (.intro _
      (load_eq_some.mpr (.intro hir3 rfl)))
  (cases hse_load; rename_i se' hse'); unfold cap32_check_consume; dsimp only
  by_cases hg1 : (BitVec.slt tbl.len 1024 || (BitVec.slt handle 0 || (req == 0))) = true; simp only [hg1, reduceIte]
  simp only [hg1, Bool.false_eq_true, reduceIte, hsame]
  by_cases hg2 : (BitVec.ult 31 slot || BitVec.sle (handle >>> 32) 0) = true; simp only [hg2, reduceIte]
  have hz0 : (0 : W).toNat = 0 := rfl
  simp only [hg2, Bool.false_eq_true, reduceIte, hz0, hfl_zero, hse', Option.bind_some]
  (have hz : (((0 : W) &&& (1 : W)) == (0 : W)) = true := by decide); simp only [hz, Bool.true_or, reduceIte]

/-- Unconditional post-remint ABA non-forgery: revoking a slot with ANY generation `se` and
subsequently attempting `cap32_mint` on the same slot always rejects any stale handle carrying `se`
in `cap32_check_consume`. Covers both `se < 2147483645` (where `cap32_mint` either fails leaving
`flags = 0`, or succeeds with generation `se + 2 ≠ se`) and `se >= 2147483645` (including saturation
at `2147483647`, where `cap32_mint` refuses to re-mint the retired slot and leaves `flags = 0`). -/
theorem cap32_revoke_then_remint_rejects_stale_aba (tbl objs tbl1 tbl2 : Slice) (slot slot_oid rf h_new req se : W)
    (hse_load : tbl.load (slot <<< 5) 20 4 = some se) (hrev : cap32_revoke_slot tbl slot = some ((0 : W), tbl1))
    (hsame_slot : (slot_oid &&& (4294967295 : W)) = slot) (hmint : cap32_mint tbl1 objs slot_oid rf = some
    (h_new, tbl2)) : cap32_check_consume tbl2 objs (slot ||| (se <<< 32)) req = some ((0 : W), tbl2) := by
  have hse_lt32 : se.toNat < 2 ^ 32 := by
    have xq86319 := load_eq_some.mp hse_load; cases xq86319; rename_i _ xq86320; subst xq86320
    have hlt := rdLE_lt tbl.mem ((slot <<< 5).toNat + 20) 4; rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt
  have hrev_inv : forall h_stale, (h_stale &&& (4294967295 : W)) = slot -> cap32_check_consume tbl1 objs h_stale req =
      some
      ((0 : W), tbl1) :=
      fun h_stale hs => (cap32_revoke_slot_isolates_and_invalidates tbl objs tbl1 slot h_stale req hrev hs).2.2
  unfold cap32_revoke_slot at hrev; dsimp only at hrev; split at hrev; (cases hrev); rename_i hrev_g
  have hsle : slot.toNat <= 31 := by
    simp only [Bool.or_eq_true, not_or] at hrev_g
    have h1 : BitVec.ult (31 : W) slot = false := by refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hrev_g.2
    simpa using (ult_eq_false_iff _ _).mp h1
  have hslot_unp : ((slot ||| (se <<< 32)) &&& (4294967295 : W)) = slot := bitvec_pack32_lo (by omega)
  have hgen_unp : ((slot ||| (se <<< 32)) >>> 32) = se := bitvec_pack32_hi (by omega) (by omega)
  rw [hse_load] at hrev; simp only [Option.bind_some] at hrev; revert hrev; refine bind_some_elim fun r1 hr1 hrev => ?_
  (revert hrev; refine bind_some_elim fun r2 hr2 hrev => ?_); revert hrev; refine bind_some_elim fun r3 hr3 hrev => ?_
  cases hrev
  have xq86321 := store_eq_some.mp hr1; cases xq86321; rename_i xq86322 xq86323; cases xq86322; rename_i hir1 _; subst
      xq86323
  have xq86324 := store_eq_some.mp hr2; cases xq86324; rename_i xq86325 xq86326; cases xq86325; rename_i hir2 _; subst
      xq86326
  have xq86327 := store_eq_some.mp hr3; cases xq86327; rename_i xq86328 xq86329; cases xq86328; rename_i hir3 _; subst
      xq86329
  let se1 : W := if BitVec.slt se (2147483647 : W) then se + (1 : W) else (2147483647 : W)
  have hse1_lt32 : se1.toNat < 2 ^ 32 := by
    dsimp only [se1]; split; rename_i hslt; have hlt := (slt_eq_true_iff _ _).mp hslt
    rw [toInt_eq_toNat_of_lt (x := se) (by omega)] at hlt; have h2 : (2147483647 : W).toInt = 2147483647 := by decide
    rw [h2] at hlt; simp [BitVec.toNat_add]; omega; decide
  have hse1_load : (Slice.mk tbl.len (wrLE (wrLE (wrLE tbl.mem ((slot <<< 5).toNat + 26) (0 : W).toNat 2)
      ((slot <<< 5).toNat + 16) (0 : W).toNat 4) ((slot <<< 5).toNat + 20) se1.toNat 4)).load (slot <<< 5) 20 4 = some
      se1 := by
    rw [load_eq_some]; refine (.intro hir3 ?_); rw [rdLE_wrLE_self]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  unfold cap32_mint at hmint; dsimp only at hmint; split at hmint
  (cases hmint; exact hrev_inv (slot ||| (se <<< 32)) hslot_unp); split at hmint
  cases hmint; exact hrev_inv (slot ||| (se <<< 32)) hslot_unp
  (revert hmint; refine bind_some_elim fun ep _ hmint => ?_); split at hmint
  (cases hmint; exact hrev_inv (slot ||| (se <<< 32)) hslot_unp); rw [hsame_slot] at hmint
  (revert hmint; refine bind_some_elim fun cur_fl _ hmint => ?_); split at hmint
  cases hmint; exact hrev_inv (slot ||| (se <<< 32)) hslot_unp
  change Option.bind ((Slice.mk tbl.len (wrLE (wrLE (wrLE tbl.mem ((slot <<< 5).toNat + 26) (0 : W).toNat 2)
      ((slot <<< 5).toNat + 16) (0 : W).toNat 4) ((slot <<< 5).toNat + 20) se1.toNat 4)).load (slot <<< 5) 20 4) _ =
      _ at hmint
  rw [hse1_load] at hmint; simp only [Option.bind_some] at hmint; split at hmint
  (cases hmint; exact hrev_inv (slot ||| (se <<< 32)) hslot_unp); rename_i hprev_ok
  simp only [Bool.or_eq_true, not_or] at hprev_ok
  have hse1_lt_2147483646 : se1.toNat < 2147483646 := by
    have h1 : BitVec.sle (2147483646 : W) se1 = false := by
      refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hprev_ok.2
    have h2 := (sle_eq_false_iff _ _).mp h1; rw [toInt_eq_toNat_of_lt (x := se1) (by omega)] at h2
    (have h3 : (2147483646 : W).toInt = 2147483646 := by decide); rw [h3] at h2; omega
  have hse_lt_2147483645 : se.toNat < 2147483645 /\ se1 = se + (1 : W) := by
    dsimp only [se1] at hse1_lt_2147483646 |-; split at hse1_lt_2147483646; rename_i hslt
    have hlt := (slt_eq_true_iff _ _).mp hslt; rw [toInt_eq_toNat_of_lt (x := se) (by omega)] at hlt
    (have h2 : (2147483647 : W).toInt = 2147483647 := by decide); rw [h2] at hlt
    have hadd : (se + (1 : W)).toNat = se.toNat + 1 := by simp [BitVec.toNat_add]; omega
    refine (.intro (by omega) ?_); simp only [hslt, reduceIte]
    (have hmax : (2147483647 : W).toNat = 2147483647 := by decide); omega
  revert hmint; refine bind_some_elim fun m1 hm1 hmint => ?_
  revert hmint; refine bind_some_elim fun m2 hm2 hmint => ?_
  revert hmint; refine bind_some_elim fun m3 hm3 hmint => ?_
  revert hmint; refine bind_some_elim fun m4 hm4 hmint => ?_
  revert hmint; refine bind_some_elim fun m5 hm5 hmint => ?_
  (revert hmint; refine bind_some_elim fun m6 hm6 hmint => ?_); cases hmint
  have xq86330 := store_eq_some.mp hm1; cases xq86330; rename_i _ xq86331; subst xq86331
  have xq86332 := store_eq_some.mp hm2; cases xq86332; rename_i _ xq86333; subst xq86333
  have xq86334 := store_eq_some.mp hm3; cases xq86334; rename_i _ xq86335; subst xq86335
  have xq86336 := store_eq_some.mp hm4; cases xq86336; rename_i xq86337 xq86338; cases xq86337; rename_i hmir4 _; subst
      xq86338
  have xq86339 := store_eq_some.mp hm5; cases xq86339; rename_i _ xq86340; subst xq86340
  have xq86341 := store_eq_some.mp hm6; cases xq86341; rename_i xq86342 xq86343; cases xq86342; rename_i hmir6 _; subst
      xq86343
  have hse2_val : (se1 + (1 : W)).toNat = se.toNat + 2 := by rw [hse_lt_2147483645.2]; simp [BitVec.toNat_add]; omega
  have hse2_ne : Ne (se1 + (1 : W)) se := by intro heq; have := congrArg BitVec.toNat heq; omega
  have hfl_load : exists fl', (Slice.mk tbl.len (wrLE (wrLE (wrLE (wrLE (wrLE (wrLE (wrLE
      (wrLE (wrLE tbl.mem ((slot <<< 5).toNat + 26) (0 : W).toNat 2) ((slot <<< 5).toNat + 16) (0 : W).toNat 4)
      ((slot <<< 5).toNat + 20) se1.toNat 4) ((slot <<< 5).toNat + 0) (slot_oid >>> 32).toNat 8)
      ((slot <<< 5).toNat + 8) ep.toNat 8) ((slot <<< 5).toNat + 16) (rf &&& 4294967295).toNat 4)
      ((slot <<< 5).toNat + 20) (se1 + 1).toNat 4) ((slot <<< 5).toNat + 24) (1 : W).toNat 2) ((slot <<< 5).toNat + 26)
      ((rf >>> 32) &&& 3).toNat 2)).load (slot <<< 5) 26 2 = some fl' := (.intro _
      (load_eq_some.mpr (.intro hmir6 rfl)))
  have hse2_load : (Slice.mk tbl.len (wrLE (wrLE (wrLE (wrLE (wrLE (wrLE (wrLE (wrLE (wrLE tbl.mem
      ((slot <<< 5).toNat + 26) (0 : W).toNat 2) ((slot <<< 5).toNat + 16) (0 : W).toNat 4) ((slot <<< 5).toNat + 20)
      se1.toNat 4) ((slot <<< 5).toNat + 0) (slot_oid >>> 32).toNat 8) ((slot <<< 5).toNat + 8) ep.toNat 8)
      ((slot <<< 5).toNat + 16) (rf &&& 4294967295).toNat 4) ((slot <<< 5).toNat + 20) (se1 + 1).toNat 4)
      ((slot <<< 5).toNat + 24) (1 : W).toNat 2) ((slot <<< 5).toNat + 26) ((rf >>> 32) &&& 3).toNat 2)).load
      (slot <<< 5) 20 4 = some (se1 + (1 : W)) := by
    rw [load_eq_some]; refine (.intro hmir4 ?_)
    rw [rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_self]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hse2_val]; omega
  (cases hfl_load; rename_i fl' hfl'); unfold cap32_check_consume; dsimp only
  by_cases hg1 : (BitVec.slt tbl.len 1024 || (BitVec.slt (slot ||| (se <<< 32)) 0 || (req == 0))) = true
  simp only [hg1, reduceIte]; simp only [hg1, Bool.false_eq_true, reduceIte, hslot_unp, hgen_unp]
  by_cases hg2 : (BitVec.ult 31 slot || BitVec.sle se 0) = true; simp only [hg2, reduceIte]
  simp only [hg2, Bool.false_eq_true, reduceIte]; rw [hfl', hse2_load]; simp only [Option.bind_some]
  have hne_b : ((se1 + (1 : W)) != se) = true := by rw [bne_iff_ne]; exact hse2_ne
  simp only [hne_b, Bool.or_true, reduceIte]

/-- Concrete witness of the Cap32 one-shot lifecycle: mint one-shot handle, first consume succeeds (`1`),
second consume fails (`0`), and revoke + stale-handle check fails (`0`). -/
theorem cap32_oneshot_lifecycle_witness :
    let objs : Slice := Slice.mk (16 : W) (fun j => if j = 0 then (1 : BitVec 8) else (0 : BitVec 8))
    let tbl0 : Slice := Slice.mk (1024 : W) (fun _ => (0 : BitVec 8))
    let rf : W := (7 : W) ||| ((3 : W) <<< 32) -- rights=7, flags=ACTIVE|ONESHOT (3)
    match cap32_mint tbl0 objs (0 : W) rf with
    | some (h, tbl1) =>
      match cap32_check_consume tbl1 objs h (1 : W) with
      | some (r1, tbl2) =>
        match cap32_check_consume tbl2 objs h (1 : W) with
        | some (r2, tbl3) =>
          match cap32_revoke_slot tbl3 (0 : W) with
          | some (rv, tbl4) =>
            match cap32_check_consume tbl4 objs h (1 : W) with
            | some (r3, _) => h = ((1 : W) <<< 32) ∧ r1 = (1 : W) ∧ r2 = (0 : W) ∧ rv = (0 : W) ∧ r3 = (0 : W)
            | none => False
          | none => False
        | none => False
      | none => False
    | none => False :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: VirtIO-GPU 2D Trusted-Overlay Isolation

`vgpu_rect_safe` is the pure Typed Alien-S viewport bounds gate invoked by `kdev.c` before
dispatching unprivileged framebuffer commands to `vgpu_submit_cmd`. -/

private theorem mask16_toNat_lt (x : W) : (x &&& (65535 : W)).toNat < 65536 := by
  (have h1 : (65535 : W).toNat = 2 ^ 16 - 1 := by decide); rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by omega)

private theorem mask16_sub_toInt {a b : W} (ha : a.toNat < 65536) (hb : b.toNat < 65536)
    (hle : b.toNat <= a.toNat) : (a - b).toInt = (a.toNat - b.toNat : Int) := by
  have hsub : (a - b).toNat = a.toNat - b.toNat := by rw [BitVec.toNat_sub]; omega
  rw [toInt_eq_toNat_of_lt (by omega), hsub]; omega

/-- Exact rectangle-bounds specification for `vgpu_rect_safe`: it returns `some 1` if and only if
width and height are nonzero and `[x, x + w) ⊆ [0, mw)` and `[y, y + h) ⊆ [0, ch)` without overflow. -/
theorem vgpu_rect_safe_iff (xy wh lim : W) : vgpu_rect_safe xy wh lim = some (1 : W) <-> 0 <
    (wh &&& (65535 : W)).toNat /\ 0 < ((wh >>> 16) &&& (65535 : W)).toNat /\ (xy &&& (65535 : W)).toNat +
    (wh &&& (65535 : W)).toNat <= (lim &&& (65535 : W)).toNat /\ ((xy >>> 16) &&& (65535 : W)).toNat +
    ((wh >>> 16) &&& (65535 : W)).toNat <= ((lim >>> 16) &&& (65535 : W)).toNat := by
  have hx := mask16_toNat_lt xy; have hy := mask16_toNat_lt (xy >>> 16); have hw := mask16_toNat_lt wh
  have hh := mask16_toNat_lt (wh >>> 16); have hmw := mask16_toNat_lt lim; have hch := mask16_toNat_lt (lim >>> 16)
  have hxi := toInt_eq_toNat_of_lt (x := xy &&& (65535 : W)) (by omega)
  have hyi := toInt_eq_toNat_of_lt (x := (xy >>> 16) &&& (65535 : W)) (by omega)
  have hwi := toInt_eq_toNat_of_lt (x := wh &&& (65535 : W)) (by omega)
  have hhi := toInt_eq_toNat_of_lt (x := (wh >>> 16) &&& (65535 : W)) (by omega)
  have hmwi := toInt_eq_toNat_of_lt (x := lim &&& (65535 : W)) (by omega)
  have hchi := toInt_eq_toNat_of_lt (x := (lim >>> 16) &&& (65535 : W)) (by omega); unfold vgpu_rect_safe; dsimp only
  constructor; intro hok; split at hok; (cases hok); rename_i h1; split at hok; (cases hok); rename_i h2
  simp only [Bool.or_eq_true, beq_iff_eq, slt_eq_true_iff, not_or] at h1 h2
  have hw0 : Ne ((wh &&& (65535 : W)).toNat) 0 := fun hz => h1.1 (BitVec.eq_of_toNat_eq hz)
  have hh0 : Ne (((wh >>> 16) &&& (65535 : W)).toNat) 0 := fun hz => h1.2.1 (BitVec.eq_of_toNat_eq hz)
  have hmw_le : (wh &&& (65535 : W)).toNat <= (lim &&& (65535 : W)).toNat := by omega
  have hch_le : ((wh >>> 16) &&& (65535 : W)).toNat <= ((lim >>> 16) &&& (65535 : W)).toNat := by omega
  have hsubw := mask16_sub_toInt hmw hw hmw_le; have hsubh := mask16_sub_toInt hch hh hch_le; omega
  intro xq86344; cases xq86344; rename_i hwpos xq86345; cases xq86345; rename_i hhpos xq86346; cases xq86346; rename_i
      hxb hyb
  have hmw_le : (wh &&& (65535 : W)).toNat <= (lim &&& (65535 : W)).toNat := by omega
  have hch_le : ((wh >>> 16) &&& (65535 : W)).toNat <= ((lim >>> 16) &&& (65535 : W)).toNat := by omega
  have hsubw := mask16_sub_toInt hmw hw hmw_le; have hsubh := mask16_sub_toInt hch hh hch_le
  have hc1 : (((wh &&& (65535 : W)) == (0 : W)) || ((((wh >>> 16) &&& (65535 : W)) == (0 : W)) ||
      (BitVec.slt (lim &&& (65535 : W)) (wh &&& (65535 : W)) || BitVec.slt ((lim >>> 16) &&& (65535 : W))
      ((wh >>> 16) &&& (65535 : W))))) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, slt_eq_false_iff]
    refine (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
    (iterate 2 intro h; have := congrArg BitVec.toNat h; have hz : (0 : W).toNat = 0 := rfl; omega); (iterate 2 omega)
  have hc2 : (BitVec.slt ((lim &&& (65535 : W)) - (wh &&& (65535 : W))) (xy &&& (65535 : W)) || BitVec.slt
      (((lim >>> 16) &&& (65535 : W)) - ((wh >>> 16) &&& (65535 : W))) ((xy >>> 16) &&& (65535 : W))) = false := by
    simp only [Bool.or_eq_false_iff, slt_eq_false_iff]; omega
  simp only [hc1, hc2, Bool.false_eq_true, reduceIte]

/-- Trusted-overlay isolation: with client viewport limit `lim = (320, 168)`, any rectangle accepted
by `vgpu_rect_safe` has every pixel `(px, py)` strictly inside `[0, 320) × [0, 168)`, so unprivileged
draws can never touch trusted chrome rows `168..199`. -/
theorem vgpu_rect_safe_client_never_touches_chrome (xy wh : W) (hok : vgpu_rect_safe xy wh
    ((320 : W) ||| ((168 : W) <<< 16)) = some (1 : W)) (px py : Nat) (hx : (xy &&& (65535 : W)).toNat <= px /\ px <
    (xy &&& (65535 : W)).toNat + (wh &&& (65535 : W)).toNat) (hy : ((xy >>> 16) &&& (65535 : W)).toNat <= py /\ py <
    ((xy >>> 16) &&& (65535 : W)).toNat + ((wh >>> 16) &&& (65535 : W)).toNat) : px < 320 /\ py < 168 := by
  have hspec := (vgpu_rect_safe_iff xy wh ((320 : W) ||| ((168 : W) <<< 16))).mp hok
  have hmw : (((320 : W) ||| ((168 : W) <<< 16)) &&& (65535 : W)).toNat = 320 := by decide
  have hch : ((((320 : W) ||| ((168 : W) <<< 16)) >>> 16) &&& (65535 : W)).toNat = 168 := by decide
  rw [hmw, hch] at hspec; omega

/-- Any rectangle overlapping the trusted chrome band (`y + h > 168`) is rejected (`some 0`). -/
theorem vgpu_rect_safe_rejects_chrome_spoof (xy wh : W) (hspoof : 168 < ((xy >>> 16) &&& (65535 : W)).toNat +
    ((wh >>> 16) &&& (65535 : W)).toNat) : vgpu_rect_safe xy wh ((320 : W) ||| ((168 : W) <<< 16)) = some (0 : W) := by
  have hne : Ne (vgpu_rect_safe xy wh ((320 : W) ||| ((168 : W) <<< 16))) (some (1 : W)) := by
    intro hok; have hspec := (vgpu_rect_safe_iff xy wh ((320 : W) ||| ((168 : W) <<< 16))).mp hok
    have hch : ((((320 : W) ||| ((168 : W) <<< 16)) >>> 16) &&& (65535 : W)).toNat = 168 := by decide
    rw [hch] at hspec; omega
  unfold vgpu_rect_safe at hne |-; dsimp only at hne |-; split; rfl; split; rfl; simp_all

/-- Any zero-width or zero-height rectangle is rejected (`some 0`). -/
theorem vgpu_rect_safe_rejects_zero_dim (xy wh lim : W) (hzero : (wh &&& (65535 : W)) = (0 : W) \/
    ((wh >>> 16) &&& (65535 : W)) = (0 : W)) : vgpu_rect_safe xy wh lim = some (0 : W) := by
  unfold vgpu_rect_safe; dsimp only; rcases hzero with hw | hh; simp only [hw, beq_self_eq_true, Bool.true_or,
      reduceIte]; simp only [hh, beq_self_eq_true, Bool.true_or, Bool.or_true, reduceIte]

/-- `vgpu_submit_cmd` fails closed without mutating `q` on short rings, negative physical addresses,
or command/response lengths outside `[24, 512]`. -/
theorem vgpu_submit_cmd_fail_closed (q : Slice) (cmd_pa cmd_len resp_pa resp_len : W)
    (hbad : BitVec.slt q.len (1024 : W) = true \/ BitVec.slt cmd_pa (0 : W) = true \/ BitVec.slt resp_pa (0 : W) =
    true \/ BitVec.slt cmd_len (24 : W) = true \/ BitVec.slt (512 : W) cmd_len = true \/ BitVec.slt resp_len (24 : W) =
    true \/ BitVec.slt (512 : W) resp_len = true) : vgpu_submit_cmd q cmd_pa cmd_len resp_pa resp_len = some
    ((-1 : W), q) := by
  unfold vgpu_submit_cmd; rcases hbad with h1 | h2 | h3 | h4 | h5 | h6 | h7; simp only [h1, Bool.true_or, reduceIte]
  have h2le : BitVec.sle cmd_pa (0 : W) = true := by
    rw [BitVec.sle_eq_decide]; rw
        [BitVec.slt_eq_decide] at h2; exact decide_eq_true (Int.le_of_lt (of_decide_eq_true h2))
  simp only [h2le, Bool.true_or, Bool.or_true, reduceIte]; have h3le : BitVec.sle resp_pa (0 : W) = true := by
    rw [BitVec.sle_eq_decide]; rw
        [BitVec.slt_eq_decide] at h3; exact decide_eq_true (Int.le_of_lt (of_decide_eq_true h3))
  simp only [h3le, Bool.or_true, reduceIte]; split; rfl; simp only [h4, Bool.true_or, reduceIte]; split; rfl
  simp only [h5, Bool.true_or, Bool.or_true, reduceIte]; split; rfl
  simp only [h6, Bool.true_or, Bool.or_true, reduceIte]; split; rfl; simp only [h7, Bool.or_true, reduceIte]

/-- `vgpu_poll_resp` fails closed (`-2`) without mutating `q` on a truncated ring (`q.len < 1024`). -/
theorem vgpu_poll_resp_short_ring_fails (q : Slice) (hlen : BitVec.slt q.len (1024 : W) = true) : vgpu_poll_resp q =
    some ((-2 : W), q) := by unfold vgpu_poll_resp vq_take; simp only [hlen, reduceIte, Option.bind_some]; rfl

private theorem vq_desc_preserves_ge128 {q q' : Slice} {i addr ln fnx r : W} (h : vq_desc q i addr ln fnx = some
    (r, q')) : q'.len = q.len /\ forall j, 128 <= j -> q'.mem j = q.mem j := by
  unfold vq_desc at h; dsimp only at h; split at h; (cases h; exact (.intro rfl (fun _ _ => rfl))); rename_i hg
  simp only [Bool.or_eq_true, not_or] at hg; have hi : i.toNat <= 7 := by
    have h1 : BitVec.ult (7 : W) i = false := by refine Bool.eq_false_iff.mpr fun hx => ?_; exact absurd hx hg.2
    simpa using (ult_eq_false_iff _ _).mp h1
  have hd : (i <<< 4).toNat = i.toNat * 16 := by simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  (revert h; refine bind_some_elim fun q2 h2 h => ?_); revert h; refine bind_some_elim fun q3 h3 h => ?_
  (revert h; refine bind_some_elim fun q4 h4 h => ?_); (revert h; refine bind_some_elim fun q5 h5 h => ?_); cases h
  have p2 := store_preserves_len_and_outside h2; have p3 := store_preserves_len_and_outside h3
  have p4 := store_preserves_len_and_outside h4; have p5 := store_preserves_len_and_outside h5
  refine (.intro (by rw [p5.1, p4.1, p3.1, p2.1]) (fun j hj => ?_))
  rw [p5.2 j (by omega), p4.2 j (by omega), p3.2 j (by omega), p2.2 j (by omega)]

private theorem vq_publish_preserves_ge256 {q q' : Slice} {head r : W} (h : vq_publish q head = some (r, q')) : q'.len =
    q.len /\ forall j, 256 <= j -> q'.mem j = q.mem j := by
  unfold vq_publish at h; dsimp only at h; split at h; cases h; exact (.intro rfl (fun _ _ => rfl))
  (revert h; refine bind_some_elim fun idx _ h => ?_); revert h; refine bind_some_elim fun q3 h3 h => ?_
  (revert h; refine bind_some_elim fun q4 h4 h => ?_); (cases h); have p3 := store_preserves_len_and_outside h3
  have p4 := mmioStore_preserves_len_and_outside h4; have hidx7 : (idx &&& (7 : W)).toNat < 8 := by
    (have h7 : (7 : W).toNat = 2 ^ 3 - 1 := by decide); rw [BitVec.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  have hoff3 : (((128 : W) + (4 : W)) + (((idx &&& (7 : W)) <<< 1))).toNat = 132 + (idx &&& (7 : W)).toNat * 2 := by
    have h1 : ((128 : W) + (4 : W)).toNat = 132 := by decide
    have h2 : ((idx &&& (7 : W)) <<< 1).toNat = (idx &&& (7 : W)).toNat * 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_add, h1, h2]; omega
  (have hoff4 : ((128 : W) + (2 : W)).toNat = 130 := by decide); refine (.intro (by rw [p4.1, p3.1]) (fun j hj => ?_))
  rw [p4.2 j (by omega), p3.2 j (by omega)]

/-- `vgpu_submit_cmd` preserves `q.len` and every byte at offset `j ≥ 256` (used ring and driver state). -/
theorem vgpu_submit_cmd_preserves_used_ring (q q' : Slice) (cmd_pa cmd_len resp_pa resp_len r : W)
    (hsub : vgpu_submit_cmd q cmd_pa cmd_len resp_pa resp_len = some (r, q')) : q'.len = q.len /\ forall j, 256 <= j ->
    q'.mem j = q.mem j := by
  unfold vgpu_submit_cmd at hsub; dsimp only at hsub; split at hsub; cases hsub; exact (.intro rfl (fun _ _ => rfl))
  split at hsub; cases hsub; exact (.intro rfl (fun _ _ => rfl))
  revert hsub; refine bind_some_elim fun xpr h1 hsub => ?_; cases xpr; rename_i a q2
  revert hsub; refine bind_some_elim fun xpr h2 hsub => ?_; cases xpr; rename_i b q5
  have p1 := vq_desc_preserves_ge128 h1; have p2 := vq_desc_preserves_ge128 h2; split at hsub; cases hsub
  exact (.intro (by rw [p2.1, p1.1]) (fun j hj => by rw [p2.2 j (by omega), p1.2 j (by omega)]))
  (revert hsub; refine bind_some_elim fun xpr h3 hsub => ?_; cases xpr; rename_i c q8); cases hsub
  have p3 := vq_publish_preserves_ge256 h3
  exact (.intro (by rw [p3.1, p2.1, p1.1]) (fun j hj => by rw [p3.2 j hj, p2.2 j (by omega), p1.2 j (by omega)]))

/-! ## Section 3: Linear Moved-Page IPC & User Page Table -/

/-- `upt_map` strictly enforces W^X: any mapping requesting both write and execute (`(flags &&& 3) == 3`)
is rejected (`-3`) without mutating `pt` (when `pt` and `va` pass length/range checks). -/
theorem upt_map_wx_rejected (pt : Slice) (va phys flags : W) (hlen : BitVec.slt pt.len (4096 : W) = false)
    (hva_lo : BitVec.ult va (1073741824 : W) = false) (hva_hi : BitVec.ule (1075838976 : W) va = false)
    (hva_al : (va &&& (4095 : W)) = (0 : W)) (hwx : (flags &&& (3 : W)) = (3 : W)) : upt_map pt va phys flags = some
    ((-3 : W), pt) := by
  unfold upt_map
  simp only [hlen, hva_lo, hva_hi, hva_al, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, reduceIte, hwx,
      beq_self_eq_true]

/-- `upt_map` fails closed without mutating `pt` when `pt.len < 4096`, or `va` is out of the
user window `[0x40000000, 0x40200000)` or not 4 KiB-aligned. -/
theorem upt_map_short_or_bad_va_fails (pt : Slice) (va phys flags : W) (hbad : BitVec.slt pt.len (4096 : W) = true \/
    BitVec.ult va (1073741824 : W) = true \/ BitVec.ule (1075838976 : W) va = true \/ (va &&& (4095 : W)) != (0 : W)) :
    exists err, (err = (-1 : W) \/ err = (-2 : W)) /\ upt_map pt va phys flags = some (err, pt) := by
  unfold upt_map; by_cases hlen : BitVec.slt pt.len (4096 : W) = true; exact
      (.intro (-1) (.intro (Or.inl rfl) (by simp only [hlen, reduceIte]))); rcases hbad with h1 | h2 | h3 | h4; exact
      absurd h1 hlen; exact
      (.intro (-2) (.intro (Or.inr rfl) (by simp only [hlen, Bool.false_eq_true, reduceIte, h2, Bool.true_or]))); exact
      (.intro (-2)
      (.intro (Or.inr rfl) (by simp only [hlen, Bool.false_eq_true, reduceIte, h3, Bool.true_or, Bool.or_true]))); exact
      (.intro (-2) (.intro (Or.inr rfl) (by simp only [hlen, Bool.false_eq_true, reduceIte, h4, Bool.or_true])))

/-- `upt_map` preserves `pt.len` and every byte outside the 8-byte PTE slot for `va`. -/
theorem upt_map_preserves_other_slots (pt pt' : Slice) (va phys flags r : W) (hmap : upt_map pt va phys flags = some
    (r, pt')) : pt'.len = pt.len /\ forall j, j < (((va >>> 12) &&& (511 : W)) <<< 3).toNat \/
    (((va >>> 12) &&& (511 : W)) <<< 3).toNat + 8 <= j -> pt'.mem j = pt.mem j := by
  unfold upt_map at hmap; dsimp only at hmap; split at hmap; cases hmap; exact (.intro rfl (fun _ _ => rfl))
  split at hmap; (cases hmap; exact (.intro rfl (fun _ _ => rfl))); split at hmap
  (cases hmap; exact (.intro rfl (fun _ _ => rfl))); split at hmap; cases hmap; exact (.intro rfl (fun _ _ => rfl))
  (revert hmap; refine bind_some_elim fun ld _ hmap => ?_); split at hmap
  (cases hmap; exact (.intro rfl (fun _ _ => rfl))); revert hmap; refine bind_some_elim fun pte _ hmap => ?_
  (revert hmap; refine bind_some_elim fun pt5 hst hmap => ?_); cases hmap
  have p := store_preserves_len_and_outside hst; exact (.intro p.1 (fun j hj => p.2 j (by omega)))

/-- Linear moved-page IPC invariant: when `upt_tomb` tombstones a valid mapped page (`r ≠ -1 ∧ r ≠ -2`),
every subsequent `upt_lookup` on `va` returns `ERR_MOVED (-2)` regardless of `need_w`, and a second
`upt_tomb` on `va` also returns `(-2, pt')` without mutating `pt'` (single-move discipline). -/
theorem upt_tomb_marks_moved_and_blocks_reuse (pt pt' : Slice) (va r need_w : W)
    (htomb : upt_tomb pt va = some (r, pt')) (hne1 : Ne r (-1 : W)) (hne2 : Ne r (-2 : W)) : upt_lookup pt' va need_w =
    some ((-2 : W)) /\ upt_tomb pt' va = some ((-2 : W), pt') := by
  unfold upt_tomb at htomb; dsimp only at htomb; split at htomb; (cases htomb; exact absurd rfl hne1); rename_i hguard
  (revert htomb; refine bind_some_elim fun e _ htomb => ?_); split at htomb; cases htomb; exact absurd rfl hne2
  split at htomb; (cases htomb; exact absurd rfl hne1); revert htomb; refine bind_some_elim fun pt4 hst htomb => ?_
  (revert htomb; refine bind_some_elim fun pa _ htomb => ?_); cases htomb
  have xq86347 := store_eq_some.mp hst; cases xq86347; rename_i xq86348 xq86349; cases xq86348; rename_i hir _; subst
      xq86349
  have hload512 : (Slice.mk pt.len (wrLE pt.mem ((((va >>> 12) &&& (511 : W)) <<< 3).toNat + 0) (512 : W).toNat 8)).load
      (((va >>> 12) &&& (511 : W)) <<< 3) 0 8 = some (512 : W) := by
    rw [load_eq_some]; refine (.intro hir ?_); rw [rdLE_wrLE_self]; decide
  constructor; unfold upt_lookup; dsimp only; simp only [hguard, Bool.false_eq_true, reduceIte, hload512,
      Option.bind_some, beq_self_eq_true]; unfold upt_tomb; dsimp only; simp only
      [hguard, Bool.false_eq_true, reduceIte, hload512, Option.bind_some, beq_self_eq_true]

/-- `upt_tomb` preserves `pt.len` and every byte outside the 8-byte PTE slot for `va`. -/
theorem upt_tomb_preserves_other_slots (pt pt' : Slice) (va r : W) (htomb : upt_tomb pt va = some (r, pt')) : pt'.len =
    pt.len /\ forall j, j < (((va >>> 12) &&& (511 : W)) <<< 3).toNat \/ (((va >>> 12) &&& (511 : W)) <<< 3).toNat +
    8 <= j -> pt'.mem j = pt.mem j := by
  unfold upt_tomb at htomb; dsimp only at htomb; split at htomb; cases htomb; exact (.intro rfl (fun _ _ => rfl))
  (revert htomb; refine bind_some_elim fun e _ htomb => ?_); split at htomb
  (cases htomb; exact (.intro rfl (fun _ _ => rfl))); split at htomb; cases htomb; exact (.intro rfl (fun _ _ => rfl))
  revert htomb; refine bind_some_elim fun pt4 hst htomb => ?_
  (revert htomb; refine bind_some_elim fun pa _ htomb => ?_); cases htomb
  have p := store_preserves_len_and_outside hst; exact (.intro p.1 (fun j hj => p.2 j (by omega)))

/-- `upt_lookup` fails closed (`-1`) when `pt.len < 4096` or `va` lies outside `[0x40000000, 0x40200000)`. -/
theorem upt_lookup_rejects_bad_va_and_short_pt (pt : Slice) (va need_w : W) (hbad : BitVec.slt pt.len (4096 : W) =
    true \/ BitVec.ult va (1073741824 : W) = true \/ BitVec.ule (1075838976 : W) va = true) : upt_lookup pt va need_w =
    some ((-1 : W)) := by
  unfold upt_lookup; rcases hbad with h1 | h2 | h3; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.true_or, Bool.or_true, reduceIte]; simp only [h3, Bool.or_true, reduceIte]

/-- `upt_lookup` rejects write access (`need_w != 0`) on any read-only PTE (`(e &&& 2) = 0`). -/
theorem upt_lookup_rejects_write_on_ro (pt : Slice) (va need_w e : W) (hload : pt.load
    (((va >>> 12) &&& (511 : W)) <<< 3) 0 8 = some e) (hne_tomb : Ne e (512 : W)) (hneed : Ne need_w (0 : W))
    (hro : (e &&& (2 : W)) = (0 : W)) : upt_lookup pt va need_w = some ((-1 : W)) := by
  unfold upt_lookup; dsimp only; split; rfl; rw [hload]; simp only [Option.bind_some]; have hnt : (e == (512 : W)) =
      false := beq_eq_false_iff_ne.mpr hne_tomb; simp only [hnt, Bool.false_eq_true, reduceIte]; split; rfl; have
      hnb : (need_w != (0 : W)) = true := bne_iff_ne.mpr hneed; simp only [hnb, hro, beq_self_eq_true, Bool.and_true,
      reduceIte]

/-- `cap_grant` fails closed on short capability tables (`caps.len < 16384`) or out-of-range route fields. -/
theorem cap_grant_short_or_bad_route_fails (caps objs : Slice) (route mask : W) (hbad : BitVec.slt caps.len
    (16384 : W) = true \/ BitVec.ult (31 : W) (route &&& (255 : W)) = true \/ BitVec.ult (15 : W)
    ((route >>> 8) &&& (255 : W)) = true \/ BitVec.ult (15 : W) ((route >>> 16) &&& (255 : W)) = true) : cap_grant caps
    objs route mask = some ((-1 : W), caps) := by
  unfold cap_grant; dsimp only; by_cases hlen : BitVec.slt caps.len (16384 : W) = true; simp only [hlen, reduceIte];
      rcases hbad with h1 | h2 | h3 | h4; exact absurd h1 hlen; simp only [hlen, Bool.false_eq_true, reduceIte, h2,
      Bool.true_or]; simp only [hlen, Bool.false_eq_true, reduceIte, h3, Bool.true_or, Bool.or_true]; simp only
      [hlen, Bool.false_eq_true, reduceIte, h4, Bool.or_true]

/-- Non-escalation & non-transitive GRANT stripping: whenever `cap_grant` succeeds (`r ≠ -1`),
the granted rights `r` are a subset of `mask` (`(r &&& mask) = r`) and never include the GRANT
bit 5 (`(r &&& 32) = 0`). -/
theorem cap_grant_attenuates_and_strips_grant (caps objs caps' : Slice) (route mask r : W)
    (hgrant : cap_grant caps objs route mask = some (r, caps')) (hok : Ne r (-1 : W)) : (r &&& mask) = r /\
    (r &&& (32 : W)) = (0 : W) := by
  unfold cap_grant at hgrant; dsimp only at hgrant; split at hgrant; cases hgrant; exact absurd rfl hok
  . split at hgrant; cases hgrant; exact absurd rfl hok
    . (revert hgrant; refine bind_some_elim fun fl _ hgrant => ?_); split at hgrant; cases hgrant; exact absurd rfl hok
      . revert hgrant; refine bind_some_elim fun oid _ hgrant => ?_
        revert hgrant; refine bind_some_elim fun cep _ hgrant => ?_
        revert hgrant; refine bind_some_elim fun cur _ hgrant => ?_
        revert hgrant; refine bind_some_elim fun sr _ hgrant => ?_
        (revert hgrant; refine bind_some_elim fun prev _ hgrant => ?_); split at hgrant
        cases hgrant; exact absurd rfl hok
        . revert hgrant; refine bind_some_elim fun c1 _ hgrant => ?_
          revert hgrant; refine bind_some_elim fun c2 _ hgrant => ?_
          revert hgrant; refine bind_some_elim fun c3 _ hgrant => ?_
          revert hgrant; refine bind_some_elim fun c4 _ hgrant => ?_
          revert hgrant; refine bind_some_elim fun c5 _ hgrant => ?_
          (revert hgrant; refine bind_some_elim fun c6 _ hgrant => ?_); (cases hgrant); constructor
          apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and]
          cases (sr.getLsbD i) <;> cases (mask.getLsbD i) <;> cases ((-33 : W).getLsbD i) <;> rfl
          . apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
            have h33 : forall k : Fin 64, ((-33 : W).getLsbD k.val && (32 : W).getLsbD k.val) = false := by decide
            have hk := h33 ⟨i, hi⟩
            cases h1 : ((-33 : W).getLsbD i) <;> cases h2 : ((32 : W).getLsbD i) <;> simp_all

/-- Monotonic destination `slot-epoch` (zero ABA reset): whenever `cap_grant` succeeds (`r ≠ -1`),
the destination slot's prior epoch `prev` satisfies `0 ≤ prev < 2147483646`, and the resulting table
`caps'` stores `prev + 1` at the destination `slot-epoch` field (offset 20, width 4). -/
theorem cap_grant_slot_epoch_monotonic (caps objs caps' : Slice) (route mask r : W) (hgrant : cap_grant caps objs route
    mask = some (r, caps')) (hok : Ne r (-1 : W)) :
    let doff := ((((route >>> 16) &&& (255 : W)) <<< 10) + ((route &&& (255 : W)) <<< 5))
    exists prev : W, caps.load doff 20 4 = some prev /\ (0 : Int) <= prev.toInt /\ prev.toInt < 2147483646 /\ caps'.load
      doff 20 4 = some (prev + (1 : W)) := by
  unfold cap_grant at hgrant; dsimp only at hgrant; split at hgrant; cases hgrant; exact absurd rfl hok
  split at hgrant; (cases hgrant; exact absurd rfl hok); revert hgrant; refine bind_some_elim fun fl _ hgrant => ?_
  split at hgrant; (cases hgrant; exact absurd rfl hok); revert hgrant; refine bind_some_elim fun oid _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun cep _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun cur _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun sr _ hgrant => ?_
  (revert hgrant; refine bind_some_elim fun prev hprev hgrant => ?_); split at hgrant
  (cases hgrant; exact absurd rfl hok); rename_i hcond; revert hgrant; refine bind_some_elim fun c1 _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun c2 _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun c3 _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun c4 hc4 hgrant => ?_
  revert hgrant; refine bind_some_elim fun c5 hc5 hgrant => ?_
  (revert hgrant; refine bind_some_elim fun c6 hc6 hgrant => ?_); cases hgrant
  have hnot_neg : BitVec.slt prev (0 : W) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; exact absurd (by simp only [h, Bool.true_or, Bool.or_true]) hcond
  have hnot_sat : BitVec.sle (2147483646 : W) prev = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_; exact absurd (by simp only [h, Bool.or_true]) hcond
  have hge0 : (0 : Int) <= prev.toInt := by have := (slt_eq_false_iff prev (0 : W)).mp hnot_neg; simpa using this
  have hltmax : prev.toInt < 2147483646 := by
    have := (sle_eq_false_iff (2147483646 : W) prev).mp hnot_sat; simpa using this
  refine (.intro prev (.intro hprev (.intro hge0 (.intro hltmax ?_))))
  have xq86350 := store_eq_some.mp hc4; cases xq86350; rename_i xq86351 xq86352; cases xq86351; rename_i hir4 hfit4;
      subst xq86352
  have xq86353 := store_eq_some.mp hc5; cases xq86353; rename_i _ xq86354; subst xq86354
  (have xq86355 := store_eq_some.mp hc6; cases xq86355; rename_i _ xq86356; subst xq86356); unfold Slice.load
  have hir6 : inRange (Slice.mk c3.len (wrLE (wrLE (wrLE c3.mem (((((route >>> 16) &&& (255 : W)) <<< 10) +
      ((route &&& (255 : W)) <<< 5)).toNat + 20) (prev + (1 : W)).toNat 4) (((((route >>> 16) &&& (255 : W)) <<< 10) +
      ((route &&& (255 : W)) <<< 5)).toNat + 24) (1 : W).toNat 2) (((((route >>> 16) &&& (255 : W)) <<< 10) +
      ((route &&& (255 : W)) <<< 5)).toNat + 26) (1 : W).toNat 2)) ((((route >>> 16) &&& (255 : W)) <<< 10) +
      ((route &&& (255 : W)) <<< 5)) (20 + 4) = true := by
    exact hir4
  simp only [hir6, reduceIte, Option.some.injEq]
  rw [rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_disj _ _ _ _ _ _ (by omega), rdLE_wrLE_self]
  have hlt32 : (prev + (1 : W)).toNat < 2 ^ (8 * 4) := by rcases hfit4 with h8 | hlt; omega; exact hlt
  rw [Nat.mod_eq_of_lt hlt32, BitVec.ofNat_toNat]; rfl

/-- Saturated or negative destination `slot-epoch` fails closed: when `prev < 0` or `prev ≥ 2147483646`,
`cap_grant` cannot succeed and always returns `(-1, caps)` without mutating `caps`. -/
theorem cap_grant_saturated_slot_epoch_fails_closed (caps objs caps' : Slice) (route mask r : W) (prev : W)
    (hprev : caps.load ((((route >>> 16) &&& (255 : W)) <<< 10) + ((route &&& (255 : W)) <<< 5)) 20 4 = some prev)
    (hbad : prev.toInt < 0 \/ 2147483646 <= prev.toInt) (hgrant : cap_grant caps objs route mask = some (r, caps')) :
    r = (-1 : W) /\ caps' = caps := by
  unfold cap_grant at hgrant; dsimp only at hgrant; split at hgrant; cases hgrant; exact (.intro rfl rfl)
  split at hgrant; (cases hgrant; exact (.intro rfl rfl)); revert hgrant; refine bind_some_elim fun fl _ hgrant => ?_
  split at hgrant; (cases hgrant; exact (.intro rfl rfl)); revert hgrant; refine bind_some_elim fun oid _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun cep _ hgrant => ?_
  revert hgrant; refine bind_some_elim fun cur _ hgrant => ?_
  (revert hgrant; refine bind_some_elim fun sr _ hgrant => ?_); rw [hprev] at hgrant; dsimp only [Option.bind] at hgrant
  have hflag : (BitVec.slt prev (0 : W) || BitVec.sle (2147483646 : W) prev) = true := by
    rcases hbad with hlt | hge; have h1 : BitVec.slt prev (0 : W) = true := (slt_eq_true_iff prev (0 : W)).mpr
        (by simpa using hlt); exact Bool.or_eq_true_iff.mpr (Or.inl h1); have h2 : BitVec.sle (2147483646 : W) prev =
        true := (sle_eq_true_iff (2147483646 : W) prev).mpr (by simpa using hge); exact Bool.or_eq_true_iff.mpr
        (Or.inr h2)
  simp only [hflag, Bool.or_true, reduceIte, Option.some.injEq, Prod.mk.injEq] at hgrant
  exact (.intro hgrant.1.symm hgrant.2.symm)

/-- `ipc_take` fails closed without mutating `ring` or `out` when `ring.len < 16` or `out.len < 24`. -/
theorem ipc_take_short_bufs_fail_closed (ring out : Slice) (hbad : BitVec.slt ring.len (16 : W) = true \/ BitVec.slt
    out.len (24 : W) = true) : ipc_take ring out = some ((-1 : W), ring, out) := by
  unfold ipc_take; rcases hbad with h1 | h2; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.or_true, reduceIte]

/-- Successful `ipc_take` writes `out` strictly within `[0, 24)`, writes `ring` strictly at the
4-byte `head` header `[0, 4)`, preserves both slice lengths, and advances `head` by `1 (mod 2^32)`
so the consumed descriptor cannot be delivered twice. -/
theorem ipc_take_writes_only_out_24_and_advances_head (ring out ring' out' : Slice) (head : W)
    (hhead : ring.load (0 : W) 0 4 = some head) (htake : ipc_take ring out = some ((0 : W), ring', out')) : ring'.len =
    ring.len /\ out'.len = out.len /\ (forall j, 24 <= j -> out'.mem j = out.mem j) /\
    (forall j, 4 <= j -> ring'.mem j = ring.mem j) /\ ring'.load (0 : W) 0 4 = some ((head + (1 : W)) &&&
    (4294967295 : W)) := by
  unfold ipc_take at htake; dsimp only at htake; split at htake; cases htake
  rw [hhead] at htake; simp only [Option.bind_some] at htake; revert htake; refine bind_some_elim fun tail _ htake => ?_
  (revert htake; refine bind_some_elim fun mask _ htake => ?_); split at htake; (cases htake); split at htake
  (cases htake); revert htake; refine bind_some_elim fun w0 _ htake => ?_
  (revert htake; refine bind_some_elim fun o1 ho1 htake => ?_); revert htake; refine bind_some_elim fun w1 _ htake => ?_
  (revert htake; refine bind_some_elim fun o2 ho2 htake => ?_); revert htake; refine bind_some_elim fun w2 _ htake => ?_
  revert htake; refine bind_some_elim fun o3 ho3 htake => ?_
  (revert htake; refine bind_some_elim fun r1 hr1 htake => ?_); cases htake
  have po1 := store_preserves_len_and_outside ho1; have po2 := store_preserves_len_and_outside ho2
  have po3 := store_preserves_len_and_outside ho3; have pr1 := store_preserves_len_and_outside hr1
  have xq86357 := store_eq_some.mp hr1; cases xq86357; rename_i xq86358 xq86359; cases xq86358; rename_i hir_r1 _; subst
      xq86359
  have hlt32 : ((head + (1 : W)) &&& (4294967295 : W)).toNat < 2 ^ 32 := by
    have hm : (4294967295 : W).toNat = 2 ^ 32 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  have hnew_head : (Slice.mk ring.len (wrLE ring.mem ((0 : W).toNat + 0) ((head + (1 : W)) &&& (4294967295 : W)).toNat
      4)).load (0 : W) 0 4 = some ((head + (1 : W)) &&& (4294967295 : W)) := by
    rw [load_eq_some]; refine (.intro hir_r1 ?_); rw [rdLE_wrLE_self]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  refine (.intro rfl (.intro (by rw [po3.1, po2.1, po1.1]) (.intro ?_ (.intro ?_ hnew_head)))); intro j hj
  have h0 : (0 : W).toNat = 0 := rfl; have h8 : (8 : W).toNat = 8 := rfl; have h16 : (16 : W).toNat = 16 := rfl
  rw [po3.2 j (by omega), po2.2 j (by omega), po1.2 j (by omega)]; intro j hj; have h0 : (0 : W).toNat = 0 := rfl
  exact pr1.2 j (by omega)

/-! ## Section 4: D4a 8/16-bit VirtIO Ring & Device Bounds Safety -/

/-- `vq_desc` fails closed without mutating `q` when `q.len < 1024` or descriptor index `i > 7`. -/
theorem vq_desc_fail_closed (q : Slice) (i addr ln fnx : W) (hbad : BitVec.slt q.len (1024 : W) = true \/ BitVec.ult
    (7 : W) i = true) : vq_desc q i addr ln fnx = some ((-1 : W), q) := by
  unfold vq_desc; rcases hbad with h1 | h2; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.or_true, reduceIte]

/-- `vq_publish` fails closed without mutating `q` when `q.len < 1024` or `head > 7`. -/
theorem vq_publish_fail_closed (q : Slice) (head : W) (hbad : BitVec.slt q.len (1024 : W) = true \/ BitVec.ult (7 : W)
    head = true) : vq_publish q head = some ((-1 : W), q) := by
  unfold vq_publish; rcases hbad with h1 | h2; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.or_true, reduceIte]

/-- `vq_take` fails closed (`-2`) without mutating `q` when `q.len < 1024`. -/
theorem vq_take_short_ring_fails (q : Slice) (hlen : BitVec.slt q.len (1024 : W) = true) : vq_take q = some
    ((-2 : W), q) := by unfold vq_take; simp only [hlen, reduceIte]

/-- `blk_submit` fails closed without mutating `q` on short rings, negative/unaligned `qpa`,
invalid transfer size `n`, or negative `sector` / `data_op`. -/
theorem blk_submit_fail_closed (q : Slice) (qpa sector data_op n : W) (hbad : BitVec.slt q.len (1024 : W) = true \/
    BitVec.slt qpa (0 : W) = true \/ (qpa &&& (1023 : W)) != (0 : W) \/ BitVec.slt n (512 : W) = true \/ BitVec.slt
    (1048576 : W) n = true \/ (n &&& (511 : W)) != (0 : W) \/ BitVec.slt sector (0 : W) = true \/ BitVec.slt data_op
    (0 : W) = true) : blk_submit q qpa sector data_op n = some ((-1 : W), q) := by
  unfold blk_submit; rcases hbad with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8; simp only [h1, Bool.true_or, reduceIte]
  have h2le : BitVec.sle qpa (0 : W) = true := by
    rw [BitVec.sle_eq_decide]; rw
        [BitVec.slt_eq_decide] at h2; exact decide_eq_true (Int.le_of_lt (of_decide_eq_true h2))
  simp only [h2le, Bool.true_or, Bool.or_true, reduceIte]; simp only [h3, Bool.or_true, reduceIte]; split; rfl; simp
      only [h4, Bool.true_or, reduceIte]; split; rfl; simp only [h5, Bool.true_or, Bool.or_true, reduceIte]; split; rfl;
      simp only [h6, Bool.true_or, Bool.or_true, reduceIte]; split; rfl; simp only
      [h7, Bool.true_or, Bool.or_true, reduceIte]; split; rfl; have h8lt : BitVec.slt data_op (512 : W) = true := by
    rw [BitVec.slt_eq_decide] at h8 |-; have hlt := of_decide_eq_true h8; have h512 : (512 : W).toInt = 512 := by decide
    (have h0 : (0 : W).toInt = 0 := by decide); exact decide_eq_true (by omega)
  simp only [h8lt, Bool.or_true, reduceIte]

/-- `blk_submit` fails closed without mutating `q` on a null ring PA (`qpa = 0`) or sub-sector/null data DMA PA (`data_op < 512`). -/
theorem blk_submit_rejects_null_pa (q : Slice) (qpa sector data_op n : W) (hnull : qpa = (0 : W) \/ BitVec.slt data_op
    (512 : W) = true) : blk_submit q qpa sector data_op n = some ((-1 : W), q) := by
  unfold blk_submit; rcases hnull with rfl | hlt; have h0 : BitVec.sle (0 : W) (0 : W) = true := by decide
  simp only [h0, Bool.true_or, Bool.or_true, reduceIte]; split; rfl; simp only [hlt, Bool.or_true, reduceIte]

/-- `net_post` fails closed without mutating `q` on a null physical DMA address (`addr = 0`). -/
theorem net_post_rejects_null_pa (q : Slice) (ln rx : W) : net_post q (0 : W) ln rx = some ((-1 : W), q) := by
  unfold net_post; (have h0 : BitVec.sle (0 : W) (0 : W) = true := by decide); simp only [h0, Bool.or_true, reduceIte]

/-- `blk_done` fails closed (`-2`) without mutating `q` on a truncated ring (`q.len < 1024`). -/
theorem blk_done_short_ring_fails (q : Slice) (hlen : BitVec.slt q.len (1024 : W) = true) : blk_done q = some
    ((-2 : W), q) := by unfold blk_done vq_take; simp only [hlen, reduceIte, Option.bind_some]; rfl

/-- `vinp_post_event` fails closed without mutating `q` on a truncated ring or negative `evt_pa`. -/
theorem vinp_post_event_fail_closed (q : Slice) (evt_pa : W) (hbad : BitVec.slt q.len (1024 : W) = true \/ BitVec.slt
    evt_pa (0 : W) = true) : vinp_post_event q evt_pa = some ((-1 : W), q) := by
  unfold vinp_post_event; rcases hbad with h1 | h2; simp only [h1, Bool.true_or, reduceIte]
  have h2le : BitVec.sle evt_pa (0 : W) = true := by
    rw [BitVec.sle_eq_decide]; rw
        [BitVec.slt_eq_decide] at h2; exact decide_eq_true (Int.le_of_lt (of_decide_eq_true h2))
  simp only [h2le, Bool.or_true, reduceIte]

/-- `vinp_post_event` fails closed without mutating `q` on a null physical DMA address (`evt_pa = 0`). -/
theorem vinp_post_event_rejects_null_pa (q : Slice) : vinp_post_event q (0 : W) = some ((-1 : W), q) := by
  unfold vinp_post_event; have h0 : BitVec.sle (0 : W) (0 : W) = true := by decide
  simp only [h0, Bool.or_true, reduceIte]

/-- `vgpu_submit_cmd` fails closed without mutating `q` on a null command or response physical DMA address. -/
theorem vgpu_submit_cmd_rejects_null_pa (q : Slice) (cmd_pa cmd_len resp_pa resp_len : W)
    (hnull : cmd_pa = (0 : W) \/ resp_pa = (0 : W)) : vgpu_submit_cmd q cmd_pa cmd_len resp_pa resp_len = some
    ((-1 : W), q) := by
  unfold vgpu_submit_cmd; (have h0 : BitVec.sle (0 : W) (0 : W) = true := by decide); rcases hnull with rfl | rfl
  simp only [h0, Bool.true_or, Bool.or_true, reduceIte]; simp only [h0, Bool.or_true, reduceIte]

/-- `vinp_poll_event` fails closed (`-2`) without mutating `q` on a truncated ring (`q.len < 1024`). -/
theorem vinp_poll_event_short_ring_fails (q : Slice) (hlen : BitVec.slt q.len (1024 : W) = true) : vinp_poll_event q =
    some ((-2 : W), q) := by unfold vinp_poll_event vq_take; simp only [hlen, reduceIte, Option.bind_some]; rfl

/-- `ioapic_route` fails closed without mutating `io` when `io.len < 32`, `pin > 23`,
`dest > 255`, or `lo > 131071`. -/
theorem ioapic_route_fail_closed (io : Slice) (pin lo dest : W) (hbad : BitVec.slt io.len (32 : W) = true \/ BitVec.ult
    (23 : W) pin = true \/ BitVec.ult (255 : W) dest = true \/ BitVec.ult (131071 : W) lo = true) : ioapic_route io pin
    lo dest = some ((-1 : W), io) := by
  unfold ioapic_route; rcases hbad with h1 | h2 | h3 | h4; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.true_or, Bool.or_true, reduceIte]; simp only [h3, Bool.true_or, Bool.or_true, reduceIte]
  simp only [h4, Bool.or_true, reduceIte]

/-- `ioapic_mask` fails closed without mutating `io` when `io.len < 32` or `pin > 23`. -/
theorem ioapic_mask_fail_closed (io : Slice) (pin masked : W) (hbad : BitVec.slt io.len (32 : W) = true \/ BitVec.ult
    (23 : W) pin = true) : ioapic_mask io pin masked = some ((-1 : W), io) := by
  unfold ioapic_mask; rcases hbad with h1 | h2; simp only [h1, Bool.true_or, reduceIte]
  simp only [h2, Bool.or_true, reduceIte]

/-- D4a 16-bit MMIO totality: on any valid ring (`q.len ≥ 1024`) and descriptor head (`head ≤ 7`),
`vq_publish` never traps (all 16-bit load, store, and 2-byte aligned MMIO-store bounds and value-fit
checks succeed) and preserves `q.len`. -/
theorem vq_publish_total_on_valid_ring (q : Slice) (head : W) (hlen : (1024 : Int) <= q.len.toInt)
    (hhead : head.toNat <= 7) : exists q', vq_publish q head = some ((0 : W), q') /\ q'.len = q.len := by
  unfold vq_publish; dsimp only
  have h1 : BitVec.slt q.len (1024 : W) = false := by rw [slt_eq_false_iff]; simpa using hlen
  have h2 : BitVec.ult (7 : W) head = false := by rw [ult_eq_false_iff]; simpa using hhead
  simp only [h1, h2, Bool.or_false, Bool.false_eq_true, reduceIte]
  have hir130 : inRange q ((128 : W) + (2 : W)) (0 + 2) = true := by
    apply inRange_of_toNat; (have : ((128 : W) + (2 : W)).toNat = 130 := by decide); rw [this]; omega
    (have : ((128 : W) + (2 : W)).toNat = 130 := by decide); rw [this]; omega
  have hld : exists idx, q.load ((128 : W) + (2 : W)) 0 2 = some idx := (.intro _
      (load_eq_some.mpr (.intro hir130 rfl)))
  (cases hld; rename_i idx hld); rw [hld]; simp only [Option.bind_some]
  have hidx7 : (idx &&& (7 : W)).toNat < 8 := by
    (have h7 : (7 : W).toNat = 2 ^ 3 - 1 := by decide); rw [BitVec.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by omega)
  have hoff3 : (((128 : W) + (4 : W)) + ((idx &&& (7 : W)) <<< 1)).toNat = 132 + (idx &&& (7 : W)).toNat * 2 := by
    have ha : ((128 : W) + (4 : W)).toNat = 132 := by decide
    have hb : ((idx &&& (7 : W)) <<< 1).toNat = (idx &&& (7 : W)).toNat * 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [BitVec.toNat_add, ha, hb]; omega
  have hir3 : inRange q (((128 : W) + (4 : W)) + ((idx &&& (7 : W)) <<< 1)) (0 + 2) = true := by
    apply inRange_of_toNat <;> (rw [hoff3]; omega)
  have hst3 : exists q3, q.store (((128 : W) + (4 : W)) + ((idx &&& (7 : W)) <<< 1)) 0 2 head = some q3 /\ q3.len =
      q.len := (.intro _ (.intro (store_eq_some.mpr (.intro (.intro hir3 (Or.inr (by omega))) rfl)) rfl))
  (cases hst3; rename_i q3 xq86360; cases xq86360; rename_i hst3 hq3len); rw [hst3]; simp only [Option.bind_some]
  have hir4 : inRange q3 ((128 : W) + (2 : W)) 2 = true := by
    apply inRange_of_toNat; (have : ((128 : W) + (2 : W)).toNat = 130 := by decide); rw [this]; omega
    (have : ((128 : W) + (2 : W)).toNat = 130 := by decide); rw [this, hq3len]; omega
  have halign4 : ((128 : W) + (2 : W)).toNat % 2 = 0 := by decide
  have hval4 : ((idx + (1 : W)) &&& (65535 : W)).toNat < 2 ^ (8 * 2) := by
    have := mask16_toNat_lt (idx + (1 : W)); omega
  have hst4 : exists q4, q3.mmioStore ((128 : W) + (2 : W)) 2 ((idx + (1 : W)) &&& (65535 : W)) = some q4 /\ q4.len =
      q3.len := (.intro _ (.intro (mmioStore_eq_some.mpr (.intro (.intro (.intro hir4 halign4) (Or.inr hval4)) rfl))
      rfl))
  (cases hst4; rename_i q4 xq86361; cases xq86361; rename_i hst4 hq4len); rw [hst4]; simp only [Option.bind_some]
  exact (.intro q4 (.intro rfl (by rw [hq4len, hq3len])))

/-- D4a device-controlled index bounds for `vq_take`: on any valid ring (`q.len >= 1024`) with
arbitrary device-written `used.idx` and `used.ring[].id` bytes, `vq_take` never traps, preserves
`q.len`, and either reports empty (`-1`), rejects malformed device indices (`-2`), or returns a
non-negative packed completion word whose low byte (descriptor id) is bounded in `0..7`. -/
theorem vq_take_total_and_bounded_on_valid_ring (q : Slice) (hlen : (1024 : Int) <= q.len.toInt) : exists r q', vq_take
    q = some (r, q') /\ q'.len = q.len /\ (r = (-1 : W) \/ r = (-2 : W) \/ (BitVec.slt r (0 : W) = false /\
    (r &&& (255 : W)).toNat <= 7)) := by
  unfold vq_take; dsimp only
  have h1 : BitVec.slt q.len (1024 : W) = false := by rw [slt_eq_false_iff]; simpa using hlen
  simp only [h1, Bool.false_eq_true, reduceIte]
  have hir512 : inRange q (512 : W) (0 + 8) = true := by
    apply inRange_of_toNat; (have : (512 : W).toNat = 512 := by decide); rw [this]; omega
    (have : (512 : W).toNat = 512 := by decide); rw [this]; omega
  rcases (⟨_, load_eq_some.mpr ⟨hir512, rfl⟩⟩ : ∃ v, q.load (512 : W) 0 8 = some v) with ⟨last, hlast⟩
  rw [hlast]; simp only [Option.bind_some]
  have hir258 : inRange q ((256 : W) + (2 : W)) 2 = true := by
    apply inRange_of_toNat; (have : ((256 : W) + (2 : W)).toNat = 258 := by decide); rw [this]; omega
    (have : ((256 : W) + (2 : W)).toNat = 258 := by decide); rw [this]; omega
  have hal258 : ((256 : W) + (2 : W)).toNat % 2 = 0 := by decide
  rcases (⟨_, mmioLoad_eq_some.mpr ⟨⟨hir258, hal258⟩, rfl⟩⟩ :
    ∃ v, q.mmioLoad ((256 : W) + (2 : W)) 2 = some v) with ⟨uidx, huidx⟩
  rw [huidx]; simp only [Option.bind_some]; split
  · exact ⟨(-1 : W), q, rfl, rfl, Or.inl rfl⟩
  · split
    · exact ⟨(-2 : W), q, rfl, rfl, Or.inr (Or.inl rfl)⟩
    · have hlast7 : (last &&& (7 : W)).toNat < 8 := by
        (have h7 : (7 : W).toNat = 2 ^ 3 - 1 := by decide); rw [BitVec.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by omega)
      let e : W := ((256 : W) + (4 : W)) + ((last &&& (7 : W)) <<< 3)
      have he_nat : e.toNat = 260 + (last &&& (7 : W)).toNat * 8 := by
        dsimp only [e]; have ha : ((256 : W) + (4 : W)).toNat = 260 := by decide
        have hb : ((last &&& (7 : W)) <<< 3).toNat = (last &&& (7 : W)).toNat * 8 := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        rw [BitVec.toNat_add, ha, hb]; omega
      have hire0 : inRange q e (0 + 4) = true := by apply inRange_of_toNat <;> (rw [he_nat]; omega)
      have he4_nat : (e + (4 : W)).toNat = e.toNat + 4 := by
        have h4 : (4 : W).toNat = 4 := rfl; rw [BitVec.toNat_add, h4]; omega
      have hire4 : inRange q (e + (4 : W)) (0 + 4) = true := by apply inRange_of_toNat <;> (rw [he4_nat, he_nat]; omega)
      rcases (⟨_, load_eq_some.mpr ⟨hire0, rfl⟩⟩ : ∃ v, q.load e 0 4 = some v) with ⟨id, hid⟩
      rcases (⟨_, load_eq_some.mpr ⟨hire4, rfl⟩⟩ : ∃ v, q.load (e + (4 : W)) 0 4 = some v) with ⟨ln, hln⟩
      have hbind : (Option.bind (q.load (((256 : W) + (4 : W)) + ((last &&& (7 : W)) <<< 3)) 0 4) (fun ld_7 =>
          Option.bind (q.load ((((256 : W) + (4 : W)) + ((last &&& (7 : W)) <<< 3)) + (4 : W)) 0 4) (fun ld_9 =>
            if BitVec.ult (7 : W) ld_7 = true then some ((-2 : W), q)
            else Option.bind (q.store (512 : W) 0 8 ((last + (1 : W)) &&& (65535 : W))) (fun q_11 =>
              some (ld_7 ||| (ld_9 <<< 8), q_11))))) =
          (if BitVec.ult (7 : W) id = true then some ((-2 : W), q)
           else Option.bind (q.store (512 : W) 0 8 ((last + (1 : W)) &&& (65535 : W))) (fun q_11 =>
             some (id ||| (ln <<< 8), q_11))) := by
        change Option.bind (q.load e 0 4) (fun ld_7 => Option.bind (q.load (e + (4 : W)) 0 4) _) = _
        rw [hid, hln]; rfl
      rw [hbind]; split
      · exact ⟨(-2 : W), q, rfl, rfl, Or.inr (Or.inl rfl)⟩
      · rename_i hid_ok
        have hid_le7 : id.toNat <= 7 := by
          have hfalse : BitVec.ult (7 : W) id = false := by
            (cases hx : BitVec.ult (7 : W) id); rfl; exact absurd hx hid_ok
          simpa using (ult_eq_false_iff _ _).mp hfalse
        have hln_lt32 : ln.toNat < 2 ^ 32 := by
          rcases load_eq_some.mp hln with ⟨_, rfl⟩
          have hlt := rdLE_lt q.mem ((e + (4 : W)).toNat + 0) 4; rw [BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt
        rcases (⟨_, store_eq_some.mpr ⟨⟨hir512, Or.inl rfl⟩, rfl⟩, rfl⟩ :
          ∃ q11, q.store (512 : W) 0 8 ((last + (1 : W)) &&& (65535 : W)) = some q11 ∧ q11.len = q.len)
          with ⟨q11, hst11, hq11len⟩
        rw [hst11]; simp only [Option.bind_some]
        have hpack_lo : ((id ||| (ln <<< 8)) &&& (255 : W)) = id := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; by_cases h8 : i < 8
          · have hm : ((255 : W).getLsbD i) = true := by
              have hall : forall k : Fin 8, (255 : W).getLsbD k.val = true := by decide
              exact hall ⟨i, h8⟩
            simp only [h8, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, hm, Bool.and_true]
          have hm : ((255 : W).getLsbD i) = false := by
            have h255 : (255 : W).toNat < 2 ^ 8 := by decide
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h255 (Nat.pow_le_pow_right (by omega) (by omega)))
          have hid_hi : id.getLsbD i = false := by
            have hlt : id.toNat < 2 ^ 8 := by omega
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hm, Bool.and_false, hid_hi]
        have hpack_nonneg : BitVec.slt (id ||| (ln <<< 8)) (0 : W) = false := by
          rw [slt_eq_false_iff]
          have hlt63 : (id ||| (ln <<< 8)).toNat < 2 ^ 63 := by
            have h1 : id.toNat < 2 ^ 40 := by omega
            have h2 : (ln <<< 8).toNat < 2 ^ 40 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
            have h3 : (id ||| (ln <<< 8)).toNat < 2 ^ 40 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow h1 h2
            omega
          rw [toInt_eq_toNat_of_lt (x := id ||| (ln <<< 8)) hlt63]; simp
        exact ⟨id ||| (ln <<< 8), q11, rfl, hq11len, Or.inr (Or.inr ⟨hpack_nonneg, by rw [hpack_lo]; exact hid_le7⟩)⟩

/-- D4a device-controlled index bounds for `blk_done`: on any valid ring (`q.len >= 1024`) with
arbitrary device-written bytes, `blk_done` never traps, preserves `q.len`, and returns a bounded
status in `{-2, -1, 0, 1}`. -/
theorem blk_done_total_and_bounded_on_valid_ring (q : Slice) (hlen : (1024 : Int) <= q.len.toInt) : exists r q',
    blk_done q = some (r, q') /\ q'.len = q.len /\ (r = (-2 : W) \/ r = (-1 : W) \/ r = (0 : W) \/ r = (1 : W)) := by
  (have xq86362 := vq_take_total_and_bounded_on_valid_ring q hlen; cases xq86362; rename_i u xq86363; cases xq86363;
      rename_i q2 xq86364; cases xq86364; rename_i htake xq86365; cases xq86365; rename_i hq2len _); unfold blk_done; rw
      [htake]; simp only [Option.bind_some]; split; exact (.intro (0 : W) (.intro q2
      (.intro rfl (.intro hq2len (Or.inr (Or.inr (Or.inl rfl))))))); split; exact (.intro (-2 : W)
      (.intro q2 (.intro rfl (.intro hq2len (Or.inl rfl))))); have hir784 : inRange q2 (784 : W) 1 = true := by
    apply inRange_of_toNat; (have : (784 : W).toNat = 784 := by decide); rw [this]; omega
    (have : (784 : W).toNat = 784 := by decide); rw [this, hq2len]; omega
  have hal784 : (784 : W).toNat % 1 = 0 := Nat.mod_one _
  have xq86366 := ((.intro _ (mmioLoad_eq_some.mpr (.intro (.intro hir784 hal784) rfl))) : exists v, q2.mmioLoad
      (784 : W) 1 = some v); cases xq86366; rename_i st hst
  rw [hst]; simp only [Option.bind_some]; split
  exact (.intro (1 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inr (Or.inr (Or.inr rfl)))))))
  exact (.intro (-1 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inr (Or.inl rfl))))))

/-- D4a device-controlled index bounds for `vgpu_poll_resp`: on any valid ring (`q.len >= 1024`)
with arbitrary device-written bytes, `vgpu_poll_resp` never traps, preserves `q.len`, and returns
either pending (`0`), protocol error (`-2`), or a non-negative completion word with bit 32 set. -/
theorem vgpu_poll_resp_total_and_bounded_on_valid_ring (q : Slice) (hlen : (1024 : Int) <= q.len.toInt) : exists r q',
    vgpu_poll_resp q = some (r, q') /\ q'.len = q.len /\ (r = (0 : W) \/ r = (-2 : W) \/
    (BitVec.slt r (0 : W) = false /\ (r &&& (4294967296 : W)) = (4294967296 : W))) := by
  have xq86367 := vq_take_total_and_bounded_on_valid_ring q hlen; cases xq86367; rename_i u xq86368; cases xq86368;
      rename_i q2 xq86369; cases xq86369; rename_i htake xq86370; cases xq86370; rename_i hq2len _
  unfold vgpu_poll_resp; rw [htake]; simp only [Option.bind_some]; split
  exact (.intro (0 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inl rfl))))); split
  exact (.intro (-2 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inr (Or.inl rfl))))))
  have hnonneg : BitVec.slt ((u >>> 8) ||| (4294967296 : W)) (0 : W) = false := by
    rw [slt_eq_false_iff]; have hlt56 : (u >>> 8).toNat < 2 ^ 56 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := u.isLt; omega
    have hlt63 : ((u >>> 8) ||| (4294967296 : W)).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_or]; have hbit : (4294967296 : W).toNat < 2 ^ 56 := by decide
      have := Nat.or_lt_two_pow hlt56 hbit; omega
    rw [toInt_eq_toNat_of_lt (x := (u >>> 8) ||| (4294967296 : W)) hlt63]; simp
  have hbit32 : (((u >>> 8) ||| (4294967296 : W)) &&& (4294967296 : W)) = (4294967296 : W) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases ((4294967296 : W).getLsbD i) <;> simp
  exact (.intro ((u >>> 8) ||| (4294967296 : W)) (.intro q2 (.intro rfl (.intro hq2len
      (Or.inr (Or.inr (.intro hnonneg hbit32)))))))

/-- D4a device-controlled index bounds for `vinp_poll_event`: on any valid ring (`q.len >= 1024`)
with arbitrary device-written bytes, `vinp_poll_event` never traps, preserves `q.len`, and returns
a bounded status in `{-2, 0, 1}`. -/
theorem vinp_poll_event_total_and_bounded_on_valid_ring (q : Slice) (hlen : (1024 : Int) <= q.len.toInt) : exists r q',
    vinp_poll_event q = some (r, q') /\ q'.len = q.len /\ (r = (-2 : W) \/ r = (0 : W) \/ r = (1 : W)) := by
  have xq86371 := vq_take_total_and_bounded_on_valid_ring q hlen; cases xq86371; rename_i u xq86372; cases xq86372;
      rename_i q2 xq86373; cases xq86373; rename_i htake xq86374; cases xq86374; rename_i hq2len _
  unfold vinp_poll_event; rw [htake]; simp only [Option.bind_some]; split
  exact (.intro (0 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inr (Or.inl rfl)))))); split
  exact (.intro (-2 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inl rfl))))); split
  exact (.intro (1 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inr (Or.inr rfl))))))
  exact (.intro (-2 : W) (.intro q2 (.intro rfl (.intro hq2len (Or.inl rfl)))))

/-- C6a consent-mint admission soundness: whenever `capstone_consent_mint_admit args = some 1`,
the caller is `files` (`dom_id = 3`), caller equals owner and differs from requester, the consent
record is confirmed and allowed for a live requester and window, all generations, boot ID,
display/egress/metadata/space epochs match live state, `picker_space_ep` is even (quiescent),
the ticket is armed and uncancelled, `now_ms` lies within `[confirm_ms, deadline_ms]` and
`confirm_ms + owner_limit_ms`, and the display is visible, non-read-only, and not quarantined. -/
theorem capstone_consent_mint_admit_sound (args : Slice) (h : capstone_consent_mint_admit args = some (1 : W)) :
    (288 : Int) <= args.len.toInt /\ exists caller_dom owner_dom req_dom kind state decision req_live req_gen
    live_req_gen req_boot live_boot owner_gen live_owner_gen req_win_live obj_id bound_match eligible now_ms deadline_ms
    confirm_ms owner_limit_ms page_visible framed_ro quarantined ticket_armed cancelled display_dom_gen
    live_display_dom_gen ev_m_gen live_ev_m_gen presented_egress_ep live_egress_ep picker_space_ep live_space_ep
    ticket_obj_meta_ep req_obj_meta_ep : W, args.load (0 : W) 0 8 = some caller_dom /\ args.load (8 : W) 0 8 = some
    owner_dom /\ args.load (16 : W) 0 8 = some req_dom /\ args.load (24 : W) 0 8 = some kind /\ args.load (32 : W) 0 8 =
    some state /\ args.load (40 : W) 0 8 = some decision /\ args.load (48 : W) 0 8 = some req_live /\ args.load (56 : W)
    0 8 = some req_gen /\ args.load (64 : W) 0 8 = some live_req_gen /\ args.load (72 : W) 0 8 = some req_boot /\
    args.load (80 : W) 0 8 = some live_boot /\ args.load (88 : W) 0 8 = some owner_gen /\ args.load (96 : W) 0 8 = some
    live_owner_gen /\ args.load (104 : W) 0 8 = some req_win_live /\ args.load (112 : W) 0 8 = some obj_id /\ args.load
    (120 : W) 0 8 = some bound_match /\ args.load (128 : W) 0 8 = some eligible /\ args.load (136 : W) 0 8 = some
    now_ms /\ args.load (144 : W) 0 8 = some deadline_ms /\ args.load (152 : W) 0 8 = some confirm_ms /\ args.load
    (160 : W) 0 8 = some owner_limit_ms /\ args.load (168 : W) 0 8 = some page_visible /\ args.load (176 : W) 0 8 = some
    framed_ro /\ args.load (184 : W) 0 8 = some quarantined /\ args.load (192 : W) 0 8 = some ticket_armed /\ args.load
    (200 : W) 0 8 = some cancelled /\ args.load (208 : W) 0 8 = some display_dom_gen /\ args.load (216 : W) 0 8 = some
    live_display_dom_gen /\ args.load (224 : W) 0 8 = some ev_m_gen /\ args.load (232 : W) 0 8 = some live_ev_m_gen /\
    args.load (240 : W) 0 8 = some presented_egress_ep /\ args.load (248 : W) 0 8 = some live_egress_ep /\ args.load
    (256 : W) 0 8 = some picker_space_ep /\ args.load (264 : W) 0 8 = some live_space_ep /\ args.load (272 : W) 0 8 =
    some ticket_obj_meta_ep /\ args.load (280 : W) 0 8 = some req_obj_meta_ep /\ caller_dom = (3 : W) /\ owner_dom =
    (3 : W) /\ Ne req_dom (3 : W) /\ (kind = (1 : W) \/ kind = (2 : W) \/ kind = (4 : W)) /\ state = (3 : W) /\
    decision = (1 : W) /\ req_live = (1 : W) /\ req_win_live = (1 : W) /\ req_gen = live_req_gen /\ req_boot =
    live_boot /\ owner_gen = live_owner_gen /\ (kind = (1 : W) -> (1 : Int) <= obj_id.toInt /\ bound_match = (1 : W) /\
    eligible = (1 : W)) /\ (Ne kind (1 : W) -> obj_id = (0 : W)) /\ confirm_ms.toInt <= now_ms.toInt /\ now_ms.toInt <=
    deadline_ms.toInt /\ now_ms.toInt <= (confirm_ms + owner_limit_ms).toInt /\ (1 : Int) <= owner_limit_ms.toInt /\
    owner_limit_ms.toInt <= (60000 : Int) /\ page_visible = (1 : W) /\ framed_ro = (0 : W) /\ quarantined = (0 : W) /\
    ticket_armed = (1 : W) /\ cancelled = (0 : W) /\ display_dom_gen = live_display_dom_gen /\ ev_m_gen =
    live_ev_m_gen /\ presented_egress_ep = live_egress_ep /\ (picker_space_ep &&& (1 : W)) = (0 : W) /\
    picker_space_ep = live_space_ep /\ ticket_obj_meta_ep = req_obj_meta_ep := by
  unfold capstone_consent_mint_admit at h; split at h; cases h
  . rename_i hlen; have hlen_ge : (288 : Int) <= args.len.toInt := by
      have hff : BitVec.slt args.len (288 : W) = false := Bool.eq_false_iff.mpr hlen
      have := (slt_eq_false_iff args.len (288 : W)).mp hff; simpa using this
    (revert h; refine bind_some_elim fun v0 h0 h => ?_); revert h; refine bind_some_elim fun v1 h1 h => ?_
    (revert h; refine bind_some_elim fun v2 h2 h => ?_); revert h; refine bind_some_elim fun v3 h3 h => ?_
    (revert h; refine bind_some_elim fun v4 h4 h => ?_); revert h; refine bind_some_elim fun v5 h5 h => ?_
    (revert h; refine bind_some_elim fun v6 h6 h => ?_); revert h; refine bind_some_elim fun v7 h7 h => ?_
    (revert h; refine bind_some_elim fun v8 h8 h => ?_); revert h; refine bind_some_elim fun v9 h9 h => ?_
    (revert h; refine bind_some_elim fun v10 h10 h => ?_); revert h; refine bind_some_elim fun v11 h11 h => ?_
    (revert h; refine bind_some_elim fun v12 h12 h => ?_); revert h; refine bind_some_elim fun v13 h13 h => ?_
    (revert h; refine bind_some_elim fun v14 h14 h => ?_); revert h; refine bind_some_elim fun v15 h15 h => ?_
    (revert h; refine bind_some_elim fun v16 h16 h => ?_); revert h; refine bind_some_elim fun v17 h17 h => ?_
    (revert h; refine bind_some_elim fun v18 h18 h => ?_); revert h; refine bind_some_elim fun v19 h19 h => ?_
    (revert h; refine bind_some_elim fun v20 h20 h => ?_); revert h; refine bind_some_elim fun v21 h21 h => ?_
    (revert h; refine bind_some_elim fun v22 h22 h => ?_); revert h; refine bind_some_elim fun v23 h23 h => ?_
    (revert h; refine bind_some_elim fun v24 h24 h => ?_); revert h; refine bind_some_elim fun v25 h25 h => ?_
    (revert h; refine bind_some_elim fun v26 h26 h => ?_); revert h; refine bind_some_elim fun v27 h27 h => ?_
    (revert h; refine bind_some_elim fun v28 h28 h => ?_); revert h; refine bind_some_elim fun v29 h29 h => ?_
    (revert h; refine bind_some_elim fun v30 h30 h => ?_); revert h; refine bind_some_elim fun v31 h31 h => ?_
    (revert h; refine bind_some_elim fun v32 h32 h => ?_); revert h; refine bind_some_elim fun v33 h33 h => ?_
    (revert h; refine bind_some_elim fun v34 h34 h => ?_); revert h; refine bind_some_elim fun v35 h35 h => ?_
    dsimp only at h; split at h; cases h
    . rename_i g1; split at h; cases h
      . rename_i g2; split at h; cases h
        . rename_i g3; split at h; cases h
          . rename_i g4; split at h; cases h
            . rename_i g5; split at h; cases h
              . rename_i g6; have g1 := Bool.eq_false_iff.mpr g1; have g2 := Bool.eq_false_iff.mpr g2
                have g3 := Bool.eq_false_iff.mpr g3; have g4 := Bool.eq_false_iff.mpr g4
                have g5 := Bool.eq_false_iff.mpr g5; have g6 := Bool.eq_false_iff.mpr g6
                have xq100599 := Bool.or_eq_false_iff.mp g1; cases xq100599; rename_i _ g1
                have xq100600 := Bool.or_eq_false_iff.mp g1; cases xq100600; rename_i _ g1
                have xq100601 := Bool.or_eq_false_iff.mp g1; cases xq100601; rename_i _ g1
                have xq100602 := Bool.or_eq_false_iff.mp g1; cases xq100602; rename_i _ g1
                have xq100603 := Bool.or_eq_false_iff.mp g1; cases xq100603; rename_i _ g1
                have xq100604 := Bool.or_eq_false_iff.mp g1; cases xq100604; rename_i _ g1
                have xq100605 := Bool.or_eq_false_iff.mp g1; cases xq100605; rename_i hc3_f g1
                have xq100606 := Bool.or_eq_false_iff.mp g1; cases xq100606; rename_i hco_f hcr_f
                have xq100607 := Bool.or_eq_false_iff.mp g2; cases xq100607; rename_i hk_f g2
                have xq100608 := Bool.or_eq_false_iff.mp g2; cases xq100608; rename_i hst_f g2
                have xq100609 := Bool.or_eq_false_iff.mp g2; cases xq100609; rename_i hdec_f g2
                have xq100610 := Bool.or_eq_false_iff.mp g2; cases xq100610; rename_i hrl_f hwl_f
                have xq100611 := Bool.or_eq_false_iff.mp g3; cases xq100611; rename_i _ g3
                have xq100612 := Bool.or_eq_false_iff.mp g3; cases xq100612; rename_i _ g3
                have xq100613 := Bool.or_eq_false_iff.mp g3; cases xq100613; rename_i hrg_f g3
                have xq100614 := Bool.or_eq_false_iff.mp g3; cases xq100614; rename_i _ g3
                have xq100615 := Bool.or_eq_false_iff.mp g3; cases xq100615; rename_i _ g3
                have xq100616 := Bool.or_eq_false_iff.mp g3; cases xq100616; rename_i hrb_f g3
                have xq100617 := Bool.or_eq_false_iff.mp g3; cases xq100617; rename_i _ g3
                have xq100618 := Bool.or_eq_false_iff.mp g3; cases xq100618; rename_i _ hog_f
                have xq100619 := Bool.or_eq_false_iff.mp g4; cases xq100619; rename_i _ g4
                have xq100620 := Bool.or_eq_false_iff.mp g4; cases xq100620; rename_i _ g4
                have xq100621 := Bool.or_eq_false_iff.mp g4; cases xq100621; rename_i ho0_f g4
                have xq100622 := Bool.or_eq_false_iff.mp g4; cases xq100622; rename_i ho1_f _
                have xq100623 := Bool.or_eq_false_iff.mp g5; cases xq100623; rename_i _ g5
                have xq100624 := Bool.or_eq_false_iff.mp g5; cases xq100624; rename_i _ g5
                have xq100625 := Bool.or_eq_false_iff.mp g5; cases xq100625; rename_i _ g5
                have xq100626 := Bool.or_eq_false_iff.mp g5; cases xq100626; rename_i _ g5
                have xq100627 := Bool.or_eq_false_iff.mp g5; cases xq100627; rename_i _ g5
                have xq100628 := Bool.or_eq_false_iff.mp g5; cases xq100628; rename_i _ g5
                have xq100629 := Bool.or_eq_false_iff.mp g5; cases xq100629; rename_i hlo_f g5
                have xq100630 := Bool.or_eq_false_iff.mp g5; cases xq100630; rename_i hhi_f g5
                have xq100631 := Bool.or_eq_false_iff.mp g5; cases xq100631; rename_i hdl_f g5
                have xq100632 := Bool.or_eq_false_iff.mp g5; cases xq100632; rename_i hcf_f g5
                have xq100633 := Bool.or_eq_false_iff.mp g5; cases xq100633; rename_i hnc_f g5
                have xq100634 := Bool.or_eq_false_iff.mp g5; cases xq100634; rename_i hpv_f g5
                have xq100635 := Bool.or_eq_false_iff.mp g5; cases xq100635; rename_i hfr_f hq_f
                have xq100636 := Bool.or_eq_false_iff.mp g6; cases xq100636; rename_i hta_f g6
                have xq100637 := Bool.or_eq_false_iff.mp g6; cases xq100637; rename_i hcan_f g6
                have xq100638 := Bool.or_eq_false_iff.mp g6; cases xq100638; rename_i _ g6
                have xq100639 := Bool.or_eq_false_iff.mp g6; cases xq100639; rename_i _ g6
                have xq100640 := Bool.or_eq_false_iff.mp g6; cases xq100640; rename_i hdg_f g6
                have xq100641 := Bool.or_eq_false_iff.mp g6; cases xq100641; rename_i _ g6
                have xq100642 := Bool.or_eq_false_iff.mp g6; cases xq100642; rename_i _ g6
                have xq100643 := Bool.or_eq_false_iff.mp g6; cases xq100643; rename_i hev_f g6
                have xq100644 := Bool.or_eq_false_iff.mp g6; cases xq100644; rename_i _ g6
                have xq100645 := Bool.or_eq_false_iff.mp g6; cases xq100645; rename_i _ g6
                have xq100646 := Bool.or_eq_false_iff.mp g6; cases xq100646; rename_i heg_f g6
                have xq100647 := Bool.or_eq_false_iff.mp g6; cases xq100647; rename_i _ g6
                have xq100648 := Bool.or_eq_false_iff.mp g6; cases xq100648; rename_i _ g6
                have xq100649 := Bool.or_eq_false_iff.mp g6; cases xq100649; rename_i hpe_f g6
                have xq100650 := Bool.or_eq_false_iff.mp g6; cases xq100650; rename_i hps_f g6
                have xq100651 := Bool.or_eq_false_iff.mp g6; cases xq100651; rename_i _ g6
                have xq100652 := Bool.or_eq_false_iff.mp g6; cases xq100652; rename_i _ hme_f
                have hc3 : v0 = (3 : W) := of_decide_eq_true (by simpa [bne] using hc3_f)
                have hco : v0 = v1 := of_decide_eq_true (by simpa [bne] using hco_f)
                have ho3 : v1 = (3 : W) := hco.symm.trans hc3; have hr3 : Ne v2 (3 : W) := fun heq => by
                  have : (v0 == v2) = true := beq_iff_eq.mpr (hc3.trans heq.symm); rw [this] at hcr_f; cases hcr_f
                have hkind : v3 = (1 : W) \/ v3 = (2 : W) \/ v3 = (4 : W) := by
                  have hkt : ((v3 == (1 : W)) || ((v3 == (2 : W)) || (v3 == (4 : W)))) = true := by
                    (cases hb : ((v3 == (1 : W)) || ((v3 == (2 : W)) || (v3 == (4 : W))))); rw [hb] at hk_f; cases hk_f
                    rfl
                  rcases Bool.or_eq_true_iff.mp hkt with h1k | h24k; exact Or.inl (beq_iff_eq.mp h1k)
                  rcases Bool.or_eq_true_iff.mp h24k with h2k | h4k; exact Or.inr (Or.inl (beq_iff_eq.mp h2k))
                  exact Or.inr (Or.inr (beq_iff_eq.mp h4k))
                have hobj1 : v3 = (1 : W) -> (1 : Int) <= v14.toInt /\ v15 = (1 : W) /\ v16 = (1 : W) := by
                  intro hk1; have hk1b : (v3 == (1 : W)) = true := beq_iff_eq.mpr hk1; rw [hk1b, Bool.true_and] at ho1_f
                  have xq100653 := Bool.or_eq_false_iff.mp ho1_f; cases xq100653; rename_i ho1a ho1b
                  have xq100654 := Bool.or_eq_false_iff.mp ho1b; cases xq100654; rename_i hbm_f hel_f
                  exact (.intro (by simpa using (slt_eq_false_iff v14 (1 : W)).mp ho1a)
                      (.intro (of_decide_eq_true (by simpa [bne] using hbm_f))
                      (of_decide_eq_true (by simpa [bne] using hel_f))))
                have hobj0 : Ne v3 (1 : W) -> v14 = (0 : W) := by
                  intro hnk1; have hnk1b : (v3 != (1 : W)) = true := bne_iff_ne.mpr hnk1
                  rw [hnk1b, Bool.true_and] at ho0_f; exact of_decide_eq_true (by simpa [bne] using ho0_f)
                refine ⟨hlen_ge, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
                  v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30,
                  v31, v32, v33, v34, v35, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                  h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
                  h29, h30, h31, h32, h33, h34, h35, hc3, ho3, hr3, hkind,
                  of_decide_eq_true (by simpa [bne] using hst_f),
                  of_decide_eq_true (by simpa [bne] using hdec_f),
                  of_decide_eq_true (by simpa [bne] using hrl_f),
                  of_decide_eq_true (by simpa [bne] using hwl_f),
                  of_decide_eq_true (by simpa [bne] using hrg_f),
                  of_decide_eq_true (by simpa [bne] using hrb_f),
                  of_decide_eq_true (by simpa [bne] using hog_f),
                  hobj1, hobj0,
                  (slt_eq_false_iff v17 v19).mp hcf_f,
                  (slt_eq_false_iff v18 v17).mp hdl_f,
                  (slt_eq_false_iff (v19 + v20) v17).mp hnc_f,
                  by simpa using (slt_eq_false_iff v20 (1 : W)).mp hlo_f,
                  by simpa using (slt_eq_false_iff (60000 : W) v20).mp hhi_f,
                  of_decide_eq_true (by simpa [bne] using hpv_f),
                  of_decide_eq_true (by simpa [bne] using hfr_f),
                  of_decide_eq_true (by simpa [bne] using hq_f),
                  of_decide_eq_true (by simpa [bne] using hta_f),
                  of_decide_eq_true (by simpa [bne] using hcan_f),
                  of_decide_eq_true (by simpa [bne] using hdg_f),
                  of_decide_eq_true (by simpa [bne] using hev_f),
                  of_decide_eq_true (by simpa [bne] using heg_f),
                  of_decide_eq_true (by simpa [bne] using hpe_f),
                  of_decide_eq_true (by simpa [bne] using hps_f),
                  of_decide_eq_true (by simpa [bne] using hme_f)⟩

end AlienOSUnifiedExtract
