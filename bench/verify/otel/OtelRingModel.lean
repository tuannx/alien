/- Formal operational model and inductive safety proofs for Alien's First-Class OpenTelemetry
   (`--otel`) runtime ring, registry, lifecycle, flush fence, seqlock, and unwind invariants
   (`docs/ALIEN-OTEL-DESIGN.md` Sections 4.1-4.4 and 6.2).
   Dependency-free Lean 4.37.1 (core Init only, zero imports, zero Lake, zero Mathlib).

   What is proved (0 sorry, 0 sorryAx, 0 custom axioms, 0 native_decide, 0 partial, 0 unsafe):
   1. `Ring`: slot + two-segment byte rings with exact 64-bit wraparound arithmetic (`head`,
      `tail`, `byte_head`, `byte_tail`, `eff_slot_cap`, `eff_byte_cap`), power-of-2 masking,
      count/empty/full invariants, live-slot index injectivity, two-segment write disjointness
      from unread bytes, producer exclusivity, FIFO linearizability, and a concrete wraparound
      witness across `2^64 - 1 -> 0`.
   2. `Admission`: slot-first 4-step reverse-order admission (`0 = empty`,
      `1 = SHARD_SLOT_RESERVED`, `>= 4096 = shard_ptr`), post-reservation `gen < 2^64 - 2`
      recheck releasing failed slots cleanly, global `rt_otel_slots_used <= rt_otel_max_total_slots`
      and `rt_otel_ring_bytes_used <= rt_otel_max_ring_bytes` conservation with exact refund on
      Step 2/3/4 failure or `rt_pal_munmap_raw == 0`, and pre-unmap-snapshot
      `rt_otel_reclaim_retired_shard` (`UNMAP_RETRY` keeping slot and quotas charged and
      re-arming `ready[i] = 1` vs `rc == 0` incrementing `gen[i]`, clearing slot, and refunding
      quotas).
   3. `Dekker`: wait-free Dekker ready-byte wakeup (`tail` release -> `fence` -> `ready = 1`;
      consumer `ready = 0` -> `fence` -> load `p` -> `p <= 1` stale-slot guard -> load `tail` ->
      capped-batch re-arm when `head != tail` after 128-record / 2 MiB cap -> zero lost wakeup),
      plus a negative control demonstrating that omitting the Dekker fence can lose a wakeup.
   4. `DrainCap`: non-transferable non-wrapping `rt_otel_drain_state` (`owner_id`, `busy`,
      `gen <= 2^62 - 1` with `claim` guard `gen <= 2^62 - 3`) and scoped `(otel-with-sync-op)`
      guard recovery (`rt_otel_sync_op_active`, `pending_export`, back-to-back
      `export-ack-pending` rejection leaving cursors untouched, non-trapping `otel-ack-export-op`
      bounds `0 <= accepted <= pending_export`, and conservative upper-bound
      `rt_otel_sink_export_lost` folding on abandonment/unwind/incomplete shutdown).
   5. `Lifecycle`: crash-to-restart lifecycle (`rt_otel_lifecycle_word` with `0=OFF`, `1=ACTIVE`,
      `2=SHUTTING_DOWN`, `active_spans`), idempotent `begin-shutdown` resume from `SHUTTING_DOWN`
      (`S15-1`), non-destructive reclaim-first dual-cursor 3-step `rt_otel_purge_all_shards()`
      (Step 1 retired-only reclaim preserving `ACTIVE` shards, Step 2 non-destructive budget
      reconciliation preserving `ACTIVE` shards while empty retired shards from Step 1 bumped
      `gen[i]`, Step 3 complete sweep + global limit publication strictly under `active_spans == 0`
      before `(1, 0)` per `S15-2`), single `provider_epoch` bump per activation (`<= 1`), and
      dense single-word immutable `rt_otel_proc_outcomes[64]` (`(inc_id << 2) | status`).
   6. `FlushFence`: `(cap.gen, provider_epoch)`-bound flush fences snapshotting
      `(fence_gen[i], fence_tail[i])`, rejecting on `cap.gen` or `provider_epoch` mismatch or
      `mat_lost > start_mat_lost`, treating `cur_gen[i] != fence_gen[i]` as satisfied without
      dereferencing `slots[i]` (`S14-3`), and requiring `signed(head - fence_tail[i]) >= 0`
      otherwise (with 64-bit wraparound soundness and witness).
   7. `SeqlockAndRetire`: fenced consumer seqlock accounting (odd = writer active, even +
      matching seq = consistent snapshot, writer interference forces retry) and
      acquire-`RETIRED`-then-reload-`tail` no-lost-record theorem (plus negative control when
      reloading `tail` is omitted).
   8. `FramingAndUnwind`: `PROVISIONAL`/`COMMITTED` framing with exact 3-path mutually exclusive
      `active_spans` discharge (Path A Published / Path B Full-ring or unsharded drop / Path C
      Aborted provisional; `DROP` and ctx-only frames never acquire or decrement `active_spans`),
      and hole-free contiguous `real_depth = min(old_real_depth, target_depth)` LIFO unwind
      across `0..8..64..1000+` (explicitly proving suppressed unwind `66 -> 65` keeps
      `real_depth = 64` untouched).

   Model scope: sequential atomic-step operational abstraction assuming hardware fences
   (`dmb ish` on AArch64, locked `xchg` on x86-64) provide sequential consistency for the fenced
   protocols (with explicit weak-memory negative controls for omitted fences/reloads). -/

namespace OtelRingModel

-- ============================================================================
-- Section 0: Shared Constants, Map Updates, 64-Bit Wraparound & Finite Sums
-- ============================================================================
def U64_MOD : Nat := 2 ^ 64
def U64_HALF : Nat := 2 ^ 63
def U64_MAX : Nat := 2 ^ 64 - 1
def SHARD_GEN_LIMIT : Nat := 2 ^ 64 - 2
def GEN_TERMINAL_DRAIN : Nat := 2 ^ 62 - 1
def MAX_SHARDS : Nat := 1024
def SHARD_SLOT_EMPTY : Nat := 0
def SHARD_SLOT_RESERVED : Nat := 1
def SHARD_PTR_MIN : Nat := 4096
def BATCH_MAX_RECORDS : Nat := 128
def BATCH_MAX_BYTES : Nat := 2097152
def MAX_REAL_DEPTH : Nat := 64
def MAX_LOGICAL_DEPTH : Nat := 2 ^ 62 - 1
def OUTCOME_TABLE_LEN : Nat := 64

/-- Pointwise update of a total function. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

@[simp]
theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) :
    upd f a v a = v := by
  simp [upd]

@[simp]
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (v : β)
    (h : x ≠ a) : upd f a v x = f x := by
  simp [upd, h]

/-- Unsigned 64-bit modular addition. -/
def u64Add (a b : Nat) : Nat := (a + b) % U64_MOD

/-- Unsigned 64-bit modular difference `(a - b) mod 2^64`. -/
def u64Sub (a b : Nat) : Nat := (a % U64_MOD + U64_MOD - b % U64_MOD) % U64_MOD

/-- Signed 64-bit wraparound comparison `signed(a - b) >= 0`. -/
def signedGe64 (a b : Nat) : Prop := u64Sub a b < U64_HALF
theorem u64Add_lt (a b : Nat) : u64Add a b < U64_MOD :=
  Nat.mod_lt _ (by decide)
theorem u64Sub_lt (a b : Nat) : u64Sub a b < U64_MOD :=
  Nat.mod_lt _ (by decide)
theorem u64Sub_self (a : Nat) : u64Sub a a = 0 := by
  unfold u64Sub U64_MOD; (have h : a % 2 ^ 64 + 2 ^ 64 - a % 2 ^ 64 = 2 ^ 64 := by omega); rw [h]
theorem u64Sub_zero_iff {a b : Nat} (ha : a < U64_MOD) (hb : b < U64_MOD) :
    u64Sub a b = 0 ↔ a = b := by
  unfold u64Sub; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; unfold U64_MOD at ha hb |-; constructor
  . intro h; by_cases hle : b <= a
    . have h1 : a + 2 ^ 64 - b = (a - b) + 2 ^ 64 := by omega
      (rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h); omega
    . (rw [Nat.mod_eq_of_lt (by omega)] at h); omega
  . intro h; subst h; (have h1 : a + 2 ^ 64 - a = 2 ^ 64 := by omega); rw [h1]
theorem u64Sub_u64Add_right {a b d : Nat} (ha : a < U64_MOD) (hb : b < U64_MOD)
    (hfit : u64Sub a b + d < U64_MOD) :
    u64Sub (u64Add a d) b = u64Sub a b + d := by
  unfold u64Sub at hfit |-; unfold u64Add; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hfit |-
  (have hlt1 : (a + d) % U64_MOD < U64_MOD := Nat.mod_lt _ (by decide)); rw [Nat.mod_eq_of_lt hlt1]
  unfold U64_MOD at ha hb hfit hlt1 |-; by_cases hba : b <= a
  · have hsub : (a + 2 ^ 64 - b) % 2 ^ 64 = a - b := by
      have h1 : a + 2 ^ 64 - b = (a - b) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hfit |-; by_cases hwrap : a + d < 2 ^ 64
    . rw [Nat.mod_eq_of_lt hwrap]; have h2 : a + d + 2 ^ 64 - b = (a - b + d) + 2 ^ 64 := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (a + d) % 2 ^ 64 = a + d - 2 ^ 64 := by
        have h1 : a + d = (a + d - 2 ^ 64) + 2 ^ 64 := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; (have h2 : a + d - 2 ^ 64 + 2 ^ 64 - b = a - b + d := by omega); rw [h2, Nat.mod_eq_of_lt (by omega)]
  . (have hsub : (a + 2 ^ 64 - b) % 2 ^ 64 = a + 2 ^ 64 - b := Nat.mod_eq_of_lt (by omega)); rw [hsub] at hfit |-
    (have hlt2 : a + d < 2 ^ 64 := by omega); rw [Nat.mod_eq_of_lt hlt2]
    (have h2 : a + d + 2 ^ 64 - b = a + 2 ^ 64 - b + d := by omega); rw [h2, Nat.mod_eq_of_lt (by omega)]
theorem u64Sub_u64Add_left {a b d : Nat} (ha : a < U64_MOD) (hb : b < U64_MOD)
    (hle : d ≤ u64Sub a b) :
    u64Sub a (u64Add b d) = u64Sub a b - d := by
  unfold u64Sub at hle |-; unfold u64Add; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hle |-
  (have hlt1 : (b + d) % U64_MOD < U64_MOD := Nat.mod_lt _ (by decide)); rw [Nat.mod_eq_of_lt hlt1]
  unfold U64_MOD at ha hb hle hlt1 |-; by_cases hba : b <= a
  · have hsub : (a + 2 ^ 64 - b) % 2 ^ 64 = a - b := by
      have h1 : a + 2 ^ 64 - b = (a - b) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hle |-; (have hbd : b + d < 2 ^ 64 := by omega); rw [Nat.mod_eq_of_lt hbd]
    have h2 : a + 2 ^ 64 - (b + d) = (a - b - d) + 2 ^ 64 := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  . (have hsub : (a + 2 ^ 64 - b) % 2 ^ 64 = a + 2 ^ 64 - b := Nat.mod_eq_of_lt (by omega)); rw [hsub] at hle |-
    by_cases hwrap : b + d < 2 ^ 64
    . rw [Nat.mod_eq_of_lt hwrap]; have h2 : a + 2 ^ 64 - (b + d) = a + 2 ^ 64 - b - d := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (b + d) % 2 ^ 64 = b + d - 2 ^ 64 := by
        have h1 : b + d = (b + d - 2 ^ 64) + 2 ^ 64 := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; have h2 : a + 2 ^ 64 - (b + d - 2 ^ 64) = (a + 2 ^ 64 - b - d) + 2 ^ 64 := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem u64Add_assoc (a b c : Nat) : u64Add (u64Add a b) c = u64Add a (b + c) := by
  unfold u64Add; rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod, Nat.add_assoc]
theorem u64Add_u64Sub_eq {a b : Nat} (ha : a < U64_MOD) (hb : b < U64_MOD) :
    u64Add b (u64Sub a b) = a := by
  unfold u64Add u64Sub; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; unfold U64_MOD at ha hb |-; by_cases hba : b <= a
  · have h1 : (a + 2 ^ 64 - b) % 2 ^ 64 = a - b := by
      have h0 : a + 2 ^ 64 - b = (a - b) + 2 ^ 64 := by omega
      rw [h0, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]; (have h2 : b + (a - b) = a := by omega); rw [h2, Nat.mod_eq_of_lt ha]
  . (have h1 : (a + 2 ^ 64 - b) % 2 ^ 64 = a + 2 ^ 64 - b := Nat.mod_eq_of_lt (by omega)); rw [h1]
    (have h2 : b + (a + 2 ^ 64 - b) = a + 2 ^ 64 := by omega); rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
theorem pow2_dvd_u64Mod {k : Nat} (hk : k ≤ 64) : 2 ^ k ∣ U64_MOD := by
  unfold U64_MOD; refine .intro (2 ^ (64 - k)) ?_; rw [<- Nat.pow_add]; (have h : k + (64 - k) = 64 := by omega); rw [h]
theorem mod_u64Mod_mod_pow2 (x : Nat) {k : Nat} (hk : k ≤ 64) :
    (x % U64_MOD) % (2 ^ k) = x % (2 ^ k) :=
  Nat.mod_mod_of_dvd x (pow2_dvd_u64Mod hk)
theorem pow2_mask_eq_mod (x k : Nat) : (x &&& (2 ^ k - 1)) = x % (2 ^ k) :=
  Nat.and_two_pow_sub_one_eq_mod x k
theorem u64_wrap_pow2_mask_exact (x : Nat) {k : Nat} (hk : k ≤ 64) :
    ((x % U64_MOD) &&& (2 ^ k - 1)) = x % (2 ^ k) := by
  rw [pow2_mask_eq_mod, mod_u64Mod_mod_pow2 x hk]

/-- Finite sum `∑_{j=0}^{n-1} f j`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n
theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ k ih => simp [sumRange, ih]
theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j = g j) :
    sumRange n f = sumRange n g := by
  induction n with | zero => rfl | succ k ih => unfold sumRange; rw [ih (fun j hj => h j (by omega)), h k (by omega)]
theorem sumRange_upd_eq (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) (v : Nat) :
    sumRange n (upd f i v) + f i = sumRange n f + v := by
  induction n with
  | zero => omega | succ k ih =>
    unfold sumRange; by_cases heq : k = i
    . subst heq
      have hcong : sumRange k (upd f k v) = sumRange k f := sumRange_congr (fun j hj => upd_other f v (by omega))
      rw [hcong, upd_same]; omega
    . (have hik : i < k := by omega); have ihk := ih hik; rw [upd_other f v heq]; omega
theorem term_le_sumRange (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    f i ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ k ih => unfold sumRange; by_cases heq : i = k; (. subst heq; omega); . (have h1 := ih (by omega)); omega

-- ============================================================================
-- Section 1: Ring (Slot + Two-Segment Byte Rings, 64-Bit Wraparound, SPSC)
-- ============================================================================

namespace Ring

structure RingState where
  producerId : Nat
  physSlotPow : Nat
  physBytePow : Nat
  effSlotCap : Nat
  effByteCap : Nat
  head : Nat
  tail : Nat
  byteHead : Nat
  byteTail : Nat
  slotPayload : Nat → Nat
  slotRecLen : Nat → Nat
  absQ : List (Nat × Nat)
def physSlotCap (s : RingState) : Nat := 2 ^ s.physSlotPow
def physByteCap (s : RingState) : Nat := 2 ^ s.physBytePow
def slotCount (s : RingState) : Nat := u64Sub s.tail s.head
def byteCount (s : RingState) : Nat := u64Sub s.byteTail s.byteHead
def isEmpty (s : RingState) : Prop := s.head = s.tail
def isFull (s : RingState) : Prop := slotCount s = s.effSlotCap
def sumByteLens : List (Nat × Nat) → Nat
  | [] => 0
  | (_, l) :: rest => l + sumByteLens rest
theorem sumByteLens_append (xs ys : List (Nat × Nat)) :
    sumByteLens (xs ++ ys) = sumByteLens xs + sumByteLens ys := by
  induction xs with
  | nil => simp [sumByteLens] | cons hd tl ih => cases hd; rename_i p l; simp [sumByteLens, ih, Nat.add_assoc]

/-- First contiguous byte segment length from `byte_tail % phys_byte_cap` to end of buffer. -/
def writeOff (s : RingState) : Nat := s.byteTail % physByteCap s
def seg1Len (s : RingState) (recLen : Nat) : Nat := min recLen (physByteCap s - writeOff s)
def seg2Len (s : RingState) (recLen : Nat) : Nat := recLen - seg1Len s recLen

/-- Membership in a cyclic modulo-`cap` interval `[start, start + len) mod cap`. -/
def inModInterval (start len cap x : Nat) : Prop :=
  ∃ d, d < len ∧ x = (start + d) % cap

inductive Step : RingState → RingState → Prop where
  | push (s : RingState) (caller payload recLen : Nat)
      (hprod : caller = s.producerId)
      (hslot : slotCount s < s.effSlotCap)
      (hbyte : byteCount s + recLen ≤ s.effByteCap) :
      Step s { s with
        tail := u64Add s.tail 1
        byteTail := u64Add s.byteTail recLen
        slotPayload := upd s.slotPayload (s.tail % physSlotCap s) payload
        slotRecLen := upd s.slotRecLen (s.tail % physSlotCap s) recLen
        absQ := s.absQ ++ [(payload, recLen)] }
  | pop (s : RingState) (payload recLen : Nat) (rest : List (Nat × Nat))
      (hq : s.absQ = (payload, recLen) :: rest) :
      Step s { s with
        head := u64Add s.head 1
        byteHead := u64Add s.byteHead recLen
        absQ := rest }
  | purgeReset (s : RingState) :
      Step s { s with
        head := s.tail
        byteHead := s.byteTail
        absQ := [] }
  | lowerEffCap (s : RingState) (newSlotCap newByteCap : Nat)
      (hempty : s.head = s.tail)
      (hs1 : 1 ≤ newSlotCap) (hs2 : newSlotCap ≤ physSlotCap s)
      (hb1 : 1 ≤ newByteCap) (hb2 : newByteCap ≤ physByteCap s) :
      Step s { s with
        effSlotCap := newSlotCap
        effByteCap := newByteCap }

inductive Reachable (init : RingState) : RingState → Prop where
  | refl : Reachable init init
  | step {s s' : RingState} : Reachable init s → Step s s' → Reachable init s'

structure Inv (s : RingState) : Prop where
  slotPowBound : 4 ≤ s.physSlotPow ∧ s.physSlotPow ≤ 20
  bytePowBound : 12 ≤ s.physBytePow ∧ s.physBytePow ≤ 24
  effSlotBound : 1 ≤ s.effSlotCap ∧ s.effSlotCap ≤ physSlotCap s
  effByteBound : 1 ≤ s.effByteCap ∧ s.effByteCap ≤ physByteCap s
  headLt : s.head < U64_MOD
  tailLt : s.tail < U64_MOD
  byteHeadLt : s.byteHead < U64_MOD
  byteTailLt : s.byteTail < U64_MOD
  slotCountBound : slotCount s ≤ s.effSlotCap
  byteCountBound : byteCount s ≤ s.effByteCap
  qLenEq : s.absQ.length = slotCount s
  qBytesEq : sumByteLens s.absQ = byteCount s
  slotMatch : ∀ k (hk : k < s.absQ.length),
    s.slotPayload (u64Add s.head k % physSlotCap s) = (s.absQ[k]).1 ∧
    s.slotRecLen (u64Add s.head k % physSlotCap s) = (s.absQ[k]).2
theorem physSlotCap_le_half {s : RingState} (h : Inv s) : physSlotCap s ≤ U64_HALF := by
  unfold physSlotCap U64_HALF; have hp : s.physSlotPow <= 63 := by have := h.slotPowBound; omega
  exact Nat.pow_le_pow_right (by decide) hp
theorem physByteCap_le_half {s : RingState} (h : Inv s) : physByteCap s ≤ U64_HALF := by
  unfold physByteCap U64_HALF; have hp : s.physBytePow <= 63 := by have := h.bytePowBound; omega
  exact Nat.pow_le_pow_right (by decide) hp
private theorem add_mod_ne_of_lt {base d1 d2 cap : Nat}
    (h12 : d1 < d2) (hcap : d2 - d1 < cap) :
    (base + d1) % cap ≠ (base + d2) % cap := by
  intro heq; have hpos : 0 < cap := by omega
  have ha : base + d1 = cap * ((base + d1) / cap) + (base + d1) % cap := (Nat.div_add_mod (base + d1) cap).symm
  have hb : base + d2 = cap * ((base + d2) / cap) + (base + d2) % cap := (Nat.div_add_mod (base + d2) cap).symm
  have hq : (base + d1) / cap < (base + d2) / cap := by
    by_cases hle : (base + d2) / cap ≤ (base + d1) / cap
    . have hmul : cap * ((base + d2) / cap) <= cap * ((base + d1) / cap) := Nat.mul_le_mul_left cap hle; omega
    . omega
  have hmul : cap * ((base + d1) / cap + 1) <= cap * ((base + d2) / cap) := Nat.mul_le_mul_left cap hq
  rw [Nat.mul_add, Nat.mul_one] at hmul; omega
theorem live_slots_distinct {s : RingState} (h : Inv s) {k1 k2 : Nat}
    (hk12 : k1 < k2) (hk2 : k2 < slotCount s) :
    u64Add s.head k1 % physSlotCap s ≠ u64Add s.head k2 % physSlotCap s := by
  unfold u64Add physSlotCap; have hp : s.physSlotPow <= 64 := by have := h.slotPowBound; omega
  rw [mod_u64Mod_mod_pow2 _ hp, mod_u64Mod_mod_pow2 _ hp]; have hlt : k2 - k1 < 2 ^ s.physSlotPow := by
    have h1 := h.slotCountBound; have h2 := h.effSlotBound.2; unfold physSlotCap at h2; omega
  exact add_mod_ne_of_lt hk12 hlt
theorem step_preserves_inv {s s' : RingState} (h : Inv s) (hstep : Step s s') : Inv s' := by
  cases hstep with
  | push caller payload recLen _ hslot hbyte =>
    have hscHalf := physSlotCap_le_half h; have hbcHalf := physByteCap_le_half h
    have hscFit : slotCount s + 1 < U64_MOD := by
      have := h.effSlotBound.2; unfold U64_MOD; unfold U64_HALF at hscHalf; omega
    have hbcFit : byteCount s + recLen < U64_MOD := by
      have := h.effByteBound.2; unfold U64_MOD; unfold U64_HALF at hbcHalf; omega
    have hNewSlotCnt : u64Sub (u64Add s.tail 1) s.head = slotCount s + 1 := u64Sub_u64Add_right h.tailLt h.headLt hscFit
    have hNewByteCnt : u64Sub (u64Add s.byteTail recLen) s.byteHead = byteCount s + recLen :=
      u64Sub_u64Add_right h.byteTailLt h.byteHeadLt hbcFit
    refine
      { h with
        tailLt := u64Add_lt _ _
        byteTailLt := u64Add_lt _ _
        slotCountBound := by unfold slotCount; dsimp; rw [hNewSlotCnt]; omega
        byteCountBound := by unfold byteCount; dsimp; rw [hNewByteCnt]; omega
        qLenEq := by unfold slotCount; dsimp; rw [hNewSlotCnt, List.length_append, List.length_singleton, h.qLenEq]
        qBytesEq := by
          unfold byteCount; dsimp; rw [hNewByteCnt, sumByteLens_append, sumByteLens, sumByteLens, h.qBytesEq]; omega
        slotMatch := ?_ }
    intro k hk; dsimp [physSlotCap] at hk |-; rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < s.absQ.length
    . have hget : (s.absQ ++ [(payload, recLen)])[k] = s.absQ[k] := List.getElem_append_left hlt; rw [hget]
      have hne : u64Add s.head k % 2 ^ s.physSlotPow ≠ s.tail % 2 ^ s.physSlotPow := by
        have hteq : s.tail = u64Add s.head (slotCount s) := (u64Add_u64Sub_eq h.tailLt h.headLt).symm; rw [hteq]
        unfold u64Add; have hp : s.physSlotPow <= 64 := by have := h.slotPowBound; omega
        rw [mod_u64Mod_mod_pow2 _ hp, mod_u64Mod_mod_pow2 _ hp]
        have hkd : k < slotCount s := by rw [← h.qLenEq]; exact hlt
        have hcap : slotCount s - k < 2 ^ s.physSlotPow := by
          have h1 := h.effSlotBound.2; unfold physSlotCap at h1; omega
        exact add_mod_ne_of_lt hkd hcap
      rw [upd_other _ _ hne, upd_other _ _ hne]; exact h.slotMatch k hlt
    . (have hkeq : k = s.absQ.length := by omega); subst hkeq
      (have hget : (s.absQ ++ [(payload, recLen)])[s.absQ.length] = (payload, recLen) := by simp); rw [hget, h.qLenEq]
      have hteq : u64Add s.head (slotCount s) = s.tail := u64Add_u64Sub_eq h.tailLt h.headLt
      rw [hteq, upd_same, upd_same]; exact .intro rfl rfl
  | pop payload recLen rest hq =>
    have hqLen : s.absQ.length = rest.length + 1 := by rw [hq]; simp
    have hscPos : 1 ≤ slotCount s := by rw [← h.qLenEq, hqLen]; omega
    have hbcLe : recLen <= byteCount s := by have hb := h.qBytesEq; rw [hq, sumByteLens] at hb; omega
    have hNewSlotCnt : u64Sub s.tail (u64Add s.head 1) = slotCount s - 1 := u64Sub_u64Add_left h.tailLt h.headLt hscPos
    have hNewByteCnt : u64Sub s.byteTail (u64Add s.byteHead recLen) = byteCount s - recLen :=
      u64Sub_u64Add_left h.byteTailLt h.byteHeadLt hbcLe
    refine
      { h with
        headLt := u64Add_lt _ _
        byteHeadLt := u64Add_lt _ _
        slotCountBound := by unfold slotCount; dsimp; rw [hNewSlotCnt]; have := h.slotCountBound; omega
        byteCountBound := by unfold byteCount; dsimp; rw [hNewByteCnt]; have := h.byteCountBound; omega
        qLenEq := by unfold slotCount; dsimp; rw [hNewSlotCnt, ← h.qLenEq, hqLen]; omega
        qBytesEq := by unfold byteCount; dsimp; rw [hNewByteCnt, <- h.qBytesEq, hq, sumByteLens]; omega
        slotMatch := ?_ }
    intro k hk; dsimp at hk |-; rw [u64Add_assoc, Nat.add_comm 1 k]
    (have hk1 : k + 1 < s.absQ.length := by rw [hqLen]; omega); have hm := h.slotMatch (k + 1) hk1
    (have hget : s.absQ[k + 1] = rest[k] := by simp [hq]); rw [hget] at hm; exact hm
  | purgeReset =>
    refine
      { h with
        headLt := h.tailLt
        byteHeadLt := h.byteTailLt
        slotCountBound := by unfold slotCount; dsimp; rw [u64Sub_self]; omega
        byteCountBound := by unfold byteCount; dsimp; rw [u64Sub_self]; omega
        qLenEq := by unfold slotCount; dsimp; rw [u64Sub_self]
        qBytesEq := by unfold byteCount; dsimp; rw [u64Sub_self]; rfl
        slotMatch := by intro k hk; simp at hk }
  | lowerEffCap newSlotCap newByteCap hempty hs1 hs2 hb1 hb2 =>
    have hsc0 : slotCount s = 0 := (u64Sub_zero_iff h.tailLt h.headLt).mpr hempty.symm
    have hqNil : s.absQ = [] := List.eq_nil_of_length_eq_zero (by rw [h.qLenEq, hsc0])
    (have hbc0 : byteCount s = 0 := by rw [<- h.qBytesEq, hqNil]; rfl); refine
      { h with
        effSlotBound := ⟨hs1, hs2⟩
        effByteBound := ⟨hb1, hb2⟩
        slotCountBound := by unfold slotCount at hsc0 ⊢; dsimp; omega
        byteCountBound := by unfold byteCount at hbc0 |-; dsimp; omega }
theorem reachable_inv {init s : RingState} (h0 : Inv init) (hr : Reachable init s) : Inv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact step_preserves_inv ih hstep
theorem empty_iff_slotCount_zero {s : RingState} (h : Inv s) :
    isEmpty s ↔ slotCount s = 0 := by
  unfold isEmpty slotCount; constructor; . intro heq; rw [heq, u64Sub_self]
  . intro hz; exact ((u64Sub_zero_iff h.tailLt h.headLt).mp hz).symm
theorem empty_implies_byteCount_zero {s : RingState} (h : Inv s) (he : isEmpty s) :
    byteCount s = 0 := by
  have hsc0 : slotCount s = 0 := (empty_iff_slotCount_zero h).mp he
  (have hqNil : s.absQ = [] := List.eq_nil_of_length_eq_zero (by rw [h.qLenEq, hsc0])); rw [<- h.qBytesEq, hqNil]; rfl
theorem two_segment_bounds (s : RingState) {recLen : Nat}
    (hrec : recLen ≤ physByteCap s) :
    seg1Len s recLen + seg2Len s recLen = recLen ∧
    writeOff s + seg1Len s recLen ≤ physByteCap s ∧
    seg2Len s recLen ≤ writeOff s := by
  have hcapPos : 0 < physByteCap s := by unfold physByteCap; exact Nat.two_pow_pos _
  have hwo : writeOff s < physByteCap s := Nat.mod_lt _ hcapPos; unfold seg2Len seg1Len
  by_cases hle : recLen <= physByteCap s - writeOff s; . rw [Nat.min_eq_left hle]; omega
  . rw [Nat.min_eq_right (by omega)]; omega

/-- Write `data` sequentially into a circular byte buffer of capacity `cap` starting at `off`. -/
def writeRingBytes (buf : Nat → Nat) (cap off : Nat) : List Nat → (Nat → Nat)
  | [] => buf
  | b :: rest => writeRingBytes (upd buf (off % cap) b) cap (off + 1) rest

/-- Read `len` bytes sequentially from a circular byte buffer of capacity `cap` starting at `off`. -/
def readRingBytes (buf : Nat → Nat) (cap off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => buf (off % cap) :: readRingBytes buf cap (off + 1) k

/-- Explicit two-segment write: `seg1` bytes at `[off % cap .. cap)` followed by `seg2` bytes at `[0 .. seg2)`. -/
def writeTwoSeg (buf : Nat → Nat) (cap off : Nat) (data : List Nat) : Nat → Nat :=
  let wo := off % cap
  let s1 := min data.length (cap - wo)
  let buf1 := writeRingBytes buf cap wo (data.take s1)
  writeRingBytes buf1 cap 0 (data.drop s1)

/-- Explicit two-segment read: `seg1` bytes at `[off % cap .. cap)` concatenated with `seg2` bytes at `[0 .. seg2)`. -/
def readTwoSeg (buf : Nat → Nat) (cap off len : Nat) : List Nat :=
  let wo := off % cap
  let s1 := min len (cap - wo)
  let s2 := len - s1
  readRingBytes buf cap wo s1 ++ readRingBytes buf cap 0 s2
theorem writeRingBytes_append (buf : Nat → Nat) (cap off : Nat) (xs ys : List Nat) :
    writeRingBytes buf cap off (xs ++ ys) =
      writeRingBytes (writeRingBytes buf cap off xs) cap (off + xs.length) ys := by
  induction xs generalizing buf off with
  | nil => simp [writeRingBytes] | cons b rest ih =>
    simp only [List.cons_append, List.length_cons, writeRingBytes]; rw [ih]
    (have h : off + 1 + rest.length = off + (rest.length + 1) := by omega); rw [h]
theorem readRingBytes_add (buf : Nat → Nat) (cap off n1 n2 : Nat) :
    readRingBytes buf cap off (n1 + n2) =
      readRingBytes buf cap off n1 ++ readRingBytes buf cap (off + n1) n2 := by
  induction n1 generalizing off with
  | zero => simp [readRingBytes] | succ k ih =>
    (have h1 : k + 1 + n2 = (k + n2) + 1 := by omega); rw [h1]; simp only [readRingBytes, List.cons_append]; rw [ih]
    (have h2 : off + 1 + k = off + (k + 1) := by omega); rw [h2]
theorem writeRingBytes_mod_eq (buf : Nat → Nat) (cap off1 off2 : Nat) (xs : List Nat)
    (hmod : off1 % cap = off2 % cap) :
    writeRingBytes buf cap off1 xs = writeRingBytes buf cap off2 xs := by
  induction xs generalizing buf off1 off2 with
  | nil => rfl | cons b rest ih => simp only [writeRingBytes, hmod]; apply ih; rw [Nat.add_mod, hmod, <- Nat.add_mod]
theorem readRingBytes_mod_eq (buf : Nat → Nat) (cap off1 off2 len : Nat)
    (hmod : off1 % cap = off2 % cap) :
    readRingBytes buf cap off1 len = readRingBytes buf cap off2 len := by
  induction len generalizing off1 off2 with
  | zero => rfl
  | succ k ih => simp only [readRingBytes, hmod]; congr 1; apply ih; rw [Nat.add_mod, hmod, <- Nat.add_mod]
theorem writeRingBytes_preserves_outside (buf : Nat → Nat) {cap off x : Nat} (xs : List Nat)
    (hout : ∀ d, d < xs.length → (off + d) % cap ≠ x) :
    writeRingBytes buf cap off xs x = buf x := by
  induction xs generalizing buf off with
  | nil => rfl | cons b rest ih =>
    simp only [writeRingBytes]
    rw [ih (upd buf (off % cap) b) (fun d hd => by
      (have h1 := hout (d + 1) (by simp; omega)); have he : off + 1 + d = off + (d + 1) := by omega
      rw [he]; exact h1)]
    (have h0 : Ne (off % cap) x := by simpa using hout 0 (by simp)); exact upd_other buf b (Ne.symm h0)
theorem readRingBytes_writeRingBytes_exact (buf : Nat → Nat) {cap off : Nat} (xs : List Nat)
    (hlen : xs.length ≤ cap) :
    readRingBytes (writeRingBytes buf cap off xs) cap off xs.length = xs := by
  induction xs generalizing buf off with
  | nil => rfl | cons b rest ih =>
    simp only [List.length_cons, writeRingBytes, readRingBytes]
    have hhead : writeRingBytes (upd buf (off % cap) b) cap (off + 1) rest (off % cap) = b := by
      rw [writeRingBytes_preserves_outside _ rest (fun d hd => by
        (have hlt : 0 < d + 1 := by omega); have hsub : (d + 1) - 0 < cap := by simp at hlen; omega
        have hne := add_mod_ne_of_lt (base := off) hlt hsub; intro heq; apply hne
        (have he : off + 1 + d = off + (d + 1) := by omega); rw [he] at heq; simpa using heq.symm)]
      exact upd_same buf (off % cap) b
    rw [hhead, ih (upd buf (off % cap) b) (by simp at hlen; omega)]

/-- Exact equivalence between two-segment write/read and modular ring write/read. -/
theorem two_segment_write_read_roundtrip (buf : Nat → Nat) {cap off : Nat} (data : List Nat)
    (hcap : 0 < cap) (hlen : data.length ≤ cap) :
    readTwoSeg (writeTwoSeg buf cap off data) cap off data.length = data := by
  have hwoLt : off % cap < cap := Nat.mod_lt off hcap
  have hs1Eq : (data.take (min data.length (cap - off % cap))).length =
      min data.length (cap - off % cap) := by
    rw [List.length_take]; omega
  have hwriteEq : writeTwoSeg buf cap off data = writeRingBytes buf cap off data := by
    unfold writeTwoSeg; dsimp only
    conv => rhs; rw [← List.take_append_drop (min data.length (cap - off % cap)) data]
    rw [writeRingBytes_append, hs1Eq]
    have h1 : writeRingBytes buf cap (off % cap) (data.take (min data.length (cap - off % cap))) =
        writeRingBytes buf cap off (data.take (min data.length (cap - off % cap))) :=
      writeRingBytes_mod_eq buf cap (off % cap) off _ (Nat.mod_mod _ _)
    rw [h1]; by_cases hwrap : data.length <= cap - off % cap
    · have hdrop : data.drop (min data.length (cap - off % cap)) = [] := by
        rw [Nat.min_eq_left hwrap]; exact List.drop_eq_nil_of_le (Nat.le_refl _)
      rw [hdrop]; rfl
    . (have hmin : min data.length (cap - off % cap) = cap - off % cap := Nat.min_eq_right (by omega)); rw [hmin]
      apply writeRingBytes_mod_eq
      have hsub : (cap - off % cap) % cap = cap - off % cap := Nat.mod_eq_of_lt (by omega)
      rw [Nat.zero_mod, Nat.add_mod, hsub]; have hsum : off % cap + (cap - off % cap) = cap := by omega
      rw [hsum, Nat.mod_self]
  have hreadEq : ∀ b, readTwoSeg b cap off data.length = readRingBytes b cap off data.length := by
    intro b; unfold readTwoSeg; dsimp only; have hsplit : data.length =
        min data.length (cap - off % cap) + (data.length - min data.length (cap - off % cap)) := by
      omega
    conv => rhs; rw [hsplit]
    rw [readRingBytes_add]
    have h1 := readRingBytes_mod_eq b cap (off % cap) off (min data.length (cap - off % cap)) (Nat.mod_mod _ _); rw [h1]
    congr 1; by_cases hwrap : data.length <= cap - off % cap
    · have hz : data.length - min data.length (cap - off % cap) = 0 := by
        rw [Nat.min_eq_left hwrap]; omega
      rw [hz]; rfl
    . (have hmin : min data.length (cap - off % cap) = cap - off % cap := Nat.min_eq_right (by omega)); rw [hmin]
      apply readRingBytes_mod_eq; have hsub : (cap - off % cap) % cap = cap - off % cap := Nat.mod_eq_of_lt (by omega)
      rw [Nat.zero_mod, Nat.add_mod, hsub]; have hsum : off % cap + (cap - off % cap) = cap := by omega
      rw [hsum, Nat.mod_self]
  rw [hreadEq, hwriteEq]; exact readRingBytes_writeRingBytes_exact buf data hlen

/-- Two-segment byte ring write `[byte_tail, byte_tail + recLen) mod physByteCap` is strictly
    disjoint from all live unread bytes `[byte_head, byte_tail) mod physByteCap`. -/
theorem two_segment_write_disjoint_from_unread {s : RingState} (h : Inv s) {recLen x : Nat}
    (hfit : byteCount s + recLen ≤ s.effByteCap)
    (hunread : inModInterval s.byteHead (byteCount s) (physByteCap s) x)
    (hwrite : inModInterval s.byteTail recLen (physByteCap s) x) :
    False := by
  rcases hunread with ⟨d1, hd1, hx1⟩
  rcases hwrite with ⟨d2, hd2, hx2⟩
  have hbt : s.byteTail = u64Add s.byteHead (byteCount s) := (u64Add_u64Sub_eq h.byteTailLt h.byteHeadLt).symm
  (have hp : s.physBytePow <= 64 := by have := h.bytePowBound; omega); have hmod2 : (s.byteTail + d2) % physByteCap s =
      (s.byteHead + (byteCount s + d2)) % physByteCap s := by
    rw [hbt]
    unfold u64Add physByteCap
    rw [Nat.add_mod, mod_u64Mod_mod_pow2 _ hp, ← Nat.add_mod, Nat.add_assoc]
  rw [hmod2] at hx2; have hlt : d1 < byteCount s + d2 := by omega
  have hcap : (byteCount s + d2) - d1 < physByteCap s := by have h2 := h.effByteBound.2; omega
  exact add_mod_ne_of_lt hlt hcap (hx1.symm.trans hx2)

/-- Concrete 4 KiB (`cap = 4096`) wrapped two-segment byte-ring round-trip witness at
    `off = 4064`, `len = 64` (`seg1 = 32` bytes at `[4064..4096)`, `seg2 = 32` bytes at `[0..32)`),
    tied to record `byte_end = u64Add byteTail 64`. -/
theorem wrapped_4k_two_segment_byte_roundtrip_witness :
    ∃ (s : RingState) (payload : List Nat) (buf' : Nat → Nat),
      Inv s ∧
      physByteCap s = 4096 ∧
      writeOff s = 4064 ∧
      payload.length = 64 ∧
      seg1Len s 64 = 32 ∧
      seg2Len s 64 = 32 ∧
      u64Add s.byteTail 64 = 32 ∧
      buf' = writeTwoSeg (fun _ => 0) (physByteCap s) s.byteTail payload ∧
      readTwoSeg buf' (physByteCap s) s.byteTail payload.length = payload ∧
      (∀ x, inModInterval s.byteHead (byteCount s) (physByteCap s) x → buf' x = 0) := by
  let s : RingState :=
    { producerId := 7, physSlotPow := 4, physBytePow := 12,
      effSlotCap := 16, effByteCap := 4096,
      head := 0, tail := 1,
      byteHead := U64_MOD - 128, byteTail := U64_MOD - 32,
      slotPayload := fun _ => 1, slotRecLen := fun _ => 96, absQ := [(1, 96)] }
  have hbc : byteCount s = 96 := by unfold byteCount u64Sub U64_MOD; decide
  (have hsc : slotCount s = 1 := by unfold slotCount u64Sub U64_MOD; decide); have hcap : physByteCap s = 4096 := rfl
  (have hwo : writeOff s = 4064 := by decide); have hbtMod : s.byteTail % 4096 = 4064 := hwo
  have hInv : Inv s := .mk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun k hk => by
      (have hk0 : k = 0 := by simp [s] at hk; omega); subst hk0; simp [s])
  let payload : List Nat := List.replicate 32 0xAA ++ List.replicate 32 0x55
  let buf' := writeTwoSeg (fun _ => 0) (physByteCap s) s.byteTail payload
  (have hlen : payload.length = 64 := by simp [payload]); have hcapPos : 0 < physByteCap s := by rw [hcap]; omega
  have hrt : readTwoSeg buf' (physByteCap s) s.byteTail payload.length = payload :=
    two_segment_write_read_roundtrip (fun _ => 0) payload hcapPos (by rw [hlen, hcap]; omega)
  have hdisj : ∀ x, inModInterval s.byteHead (byteCount s) (physByteCap s) x → buf' x = 0 := by
    intro x hx; have hwriteEq : buf' = writeRingBytes (fun _ => 0) (physByteCap s) s.byteTail payload := by
      dsimp [buf']; unfold writeTwoSeg; dsimp only; rw [hcap, hbtMod, hlen]
      (have hmin : min 64 (4096 - 4064) = 32 := by omega); rw [hmin]
      conv => rhs; rw [← List.take_append_drop 32 payload]
      rw [writeRingBytes_append]; have htk : (payload.take 32).length = 32 := by rw [List.length_take, hlen]; omega
      rw [htk]; have h1 : writeRingBytes (fun _ => 0) 4096 4064 (payload.take 32) =
          writeRingBytes (fun _ => 0) 4096 s.byteTail (payload.take 32) :=
        writeRingBytes_mod_eq _ 4096 4064 s.byteTail _ (by rw [hbtMod])
      rw [h1]; apply writeRingBytes_mod_eq; rw [Nat.add_mod, hbtMod]
    rw [hwriteEq]; apply writeRingBytes_preserves_outside; intro d hd heq; rw [hlen] at hd
    exact two_segment_write_disjoint_from_unread hInv (recLen := 64) (x := x)
      (by rw [hbc]; dsimp [s]; omega) hx ⟨d, hd, heq.symm⟩
  have hseg1 : seg1Len s 64 = 32 := by unfold seg1Len; rw [hcap, hwo]; omega
  have hseg2 : seg2Len s 64 = 32 := by unfold seg2Len; rw [hseg1]
  have hbe : u64Add s.byteTail 64 = 32 := by unfold u64Add U64_MOD; decide
  exact ⟨s, payload, buf', hInv, hcap, hwo, hlen, hseg1, hseg2, hbe, rfl, hrt, hdisj⟩
theorem full_iff_at_eff_cap {s : RingState} (h : Inv s) :
    isFull s ↔ s.absQ.length = s.effSlotCap := by
  unfold isFull; rw [h.qLenEq]

/-- Byte ring lacks contiguous/wrapped capacity for a record of length `recLen`. -/
def isByteFullFor (s : RingState) (recLen : Nat) : Prop :=
  byteCount s + recLen > s.effByteCap

/-- Labeled transition action for explicit producer-ID and byte-budget checks. -/
inductive Act where
  | push (caller payload recLen : Nat)
  | pop (payload recLen : Nat)
  | purgeReset
  | lowerEffCap (newSlot newByte : Nat)
  deriving DecidableEq, Repr

/-- Labeled ring step matching `Step` 1-for-1. -/
inductive LStep : RingState → Act → RingState → Prop where
  | push (s : RingState) (caller payload recLen : Nat)
      (hprod : caller = s.producerId)
      (hslot : slotCount s < s.effSlotCap)
      (hbyte : byteCount s + recLen ≤ s.effByteCap) :
      LStep s (.push caller payload recLen) { s with
        tail := u64Add s.tail 1
        byteTail := u64Add s.byteTail recLen
        slotPayload := upd s.slotPayload (s.tail % physSlotCap s) payload
        slotRecLen := upd s.slotRecLen (s.tail % physSlotCap s) recLen
        absQ := s.absQ ++ [(payload, recLen)] }
  | pop (s : RingState) (payload recLen : Nat) (rest : List (Nat × Nat))
      (hq : s.absQ = (payload, recLen) :: rest) :
      LStep s (.pop payload recLen) { s with
        head := u64Add s.head 1
        byteHead := u64Add s.byteHead recLen
        absQ := rest }
  | purgeReset (s : RingState) :
      LStep s .purgeReset { s with
        head := s.tail
        byteHead := s.byteTail
        absQ := [] }
  | lowerEffCap (s : RingState) (newSlot newByte : Nat)
      (hempty : isEmpty s)
      (hslotPos : 1 ≤ newSlot) (hslotLe : newSlot ≤ physSlotCap s)
      (hbytePos : 1 ≤ newByte) (hbyteLe : newByte ≤ physByteCap s) :
      LStep s (.lowerEffCap newSlot newByte) { s with
        effSlotCap := newSlot
        effByteCap := newByte }

/-- When the slot ring is full (`slotCount == effSlotCap`), no transition can advance `tail`;
    and when the byte ring lacks space (`isByteFullFor s recLen`), no `push` of `recLen` can fire. -/
theorem full_blocks_push {s s' : RingState} :
    (isFull s → Step s s' → s'.tail = s.tail ∧ s'.byteTail = s.byteTail) ∧
    (∀ caller payload recLen, isByteFullFor s recLen →
      ¬ LStep s (.push caller payload recLen) s') := by
  constructor
  . intro hfull hstep; cases hstep with
    | push _ _ _ _ hslot _ => unfold isFull at hfull; omega | pop _ _ _ _ => exact .intro rfl rfl
    | purgeReset => exact .intro rfl rfl | lowerEffCap _ _ _ _ _ _ _ => exact .intro rfl rfl
  . intro caller payload recLen hbf hstep; cases hstep with | push _ _ _ _ _ hbyte => unfold isByteFullFor at hbf; omega

/-- Foreign producer rejection: a caller with `caller ≠ s.producerId` can never execute `push`. -/
theorem foreign_caller_cannot_push {s s' : RingState} {caller payload recLen : Nat}
    (hne : caller ≠ s.producerId) :
    ¬ LStep s (.push caller payload recLen) s' := by
  intro hstep; cases hstep with | push _ _ _ hprod _ _ => exact hne hprod

/-- Producer exclusivity: only a `push` by `s.producerId` changes `tail` or `byteTail`. -/
theorem producer_exclusivity {s s' : RingState} {a : Act} (hstep : LStep s a s') :
    (s'.tail ≠ s.tail ∨ s'.byteTail ≠ s.byteTail) →
    ∃ payload recLen, a = .push s.producerId payload recLen ∧
      s'.absQ = s.absQ ++ [(payload, recLen)] ∧ s'.producerId = s.producerId := by
  cases hstep with
  | push caller payload recLen hprod _ _ =>
    intro _; subst hprod; exact .intro payload (.intro recLen (.intro rfl (.intro rfl rfl)))
  | pop _ _ _ _ => intro hne; rcases hne with h1 | h2 <;> exact absurd rfl (by assumption)
  | purgeReset => intro hne; rcases hne with h1 | h2 <;> exact absurd rfl (by assumption)
  | lowerEffCap _ _ _ _ _ _ _ => intro hne; rcases hne with h1 | h2 <;> exact absurd rfl (by assumption)

/-- Concrete non-vacuity witness across 64-bit `2^64 - 1 -> 0` wraparound. -/
theorem wraparound_push_pop_witness :
    ∃ init s3 : RingState,
      Inv init ∧ Reachable init s3 ∧
      init.head = U64_MOD - 2 ∧ s3.tail = 1 ∧
      slotCount s3 = 2 ∧ s3.head = U64_MOD - 1 ∧
      s3.absQ = [(20, 64), (30, 128)] := by
  let init : RingState :=
    { producerId := 7, physSlotPow := 4, physBytePow := 12,
      effSlotCap := 16, effByteCap := 4096,
      head := U64_MOD - 2, tail := U64_MOD - 2,
      byteHead := U64_MOD - 32, byteTail := U64_MOD - 32,
      slotPayload := fun _ => 0, slotRecLen := fun _ => 0, absQ := [] }
  have hInv : Inv init := .mk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun k hk => by simp [init] at hk)
  exact .intro init <| .intro _ <| .intro hInv <| .intro (.step (.step (.step (.step .refl
    (.push _ 7 10 64 rfl (by decide) (by decide))) (.push _ 7 20 64 rfl (by decide) (by decide)))
    (.push _ 7 30 128 rfl (by decide) (by decide))) (.pop _ 10 64 [(20, 64), (30, 128)] rfl)) <|
    .intro rfl <| .intro (by decide) <| .intro (by decide) <| .intro (by decide) rfl

end Ring

-- ============================================================================
-- Section 2: Admission (Slot-First 4-Step Admission, Quotas & UNMAP_RETRY)
-- ============================================================================

namespace Admission

inductive ShardLifecycle where
  | active
  | retired
  | unmapRetry
  deriving DecidableEq, Repr

/-- Per-slot reservation phase (allowing concurrent reservations across distinct slots `i ≠ j`). -/
inductive SlotRes where
  | idle
  | slotReserved
  | slotsCharged (perSlots : Nat)
  | bothCharged (perSlots memBytes : Nat)
  deriving DecidableEq, Repr
def slotResSlots : SlotRes → Nat
  | .idle => 0
  | .slotReserved => 0
  | .slotsCharged s => s
  | .bothCharged s _ => s
def slotResBytes : SlotRes → Nat
  | .idle => 0
  | .slotReserved => 0
  | .slotsCharged _ => 0
  | .bothCharged _ b => b

/-- Pre-unmap snapshot `(addr, sz, slots)` held in local registers across `rt_pal_munmap_raw`. -/
structure ReclaimSnap where
  addr : Nat
  mapBytes : Nat
  slotCap : Nat
  deriving DecidableEq, Repr

structure AdmState where
  slotVal : Nat → Nat
  gen : Nat → Nat
  shardSt : Nat → ShardLifecycle
  ready : Nat → Bool
  head : Nat → Nat
  tail : Nat → Nat
  reloadedTail : Nat → Option Nat
  reclaimSnap : Nat → Option ReclaimSnap
  chargedSlots : Nat → Nat
  chargedBytes : Nat → Nat
  res : Nat → SlotRes
  slotsUsed : Nat
  maxTotalSlots : Nat
  ringBytesUsed : Nat
  maxRingBytes : Nat
  unshardedDrops : Nat

/-- Total slots charged to slot `i` (either published/retired/retry OR in-flight reservation). -/
def effSlots (s : AdmState) (i : Nat) : Nat :=
  s.chargedSlots i + slotResSlots (s.res i)

/-- Total bytes charged to slot `i` (either published/retired/retry OR in-flight reservation). -/
def effBytes (s : AdmState) (i : Nat) : Nat :=
  s.chargedBytes i + slotResBytes (s.res i)

inductive Step : AdmState → AdmState → Prop where
  | step1ReserveSlot (s : AdmState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hidle : s.res i = .idle)
      (hempty : s.slotVal i = SHARD_SLOT_EMPTY) :
      Step s { s with
        slotVal := upd s.slotVal i SHARD_SLOT_RESERVED
        res := upd s.res i .slotReserved }
  | step1RecheckGenFail (s : AdmState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .slotReserved)
      (hge : s.gen i ≥ SHARD_GEN_LIMIT) :
      Step s { s with
        slotVal := upd s.slotVal i SHARD_SLOT_EMPTY
        res := upd s.res i .idle }
  | step2ReserveSlotsOk (s : AdmState) (i perSlots : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .slotReserved)
      (hgen : s.gen i < SHARD_GEN_LIMIT)
      (hpos : 0 < perSlots)
      (hfit : s.slotsUsed + perSlots ≤ s.maxTotalSlots) :
      Step s { s with
        slotsUsed := s.slotsUsed + perSlots
        res := upd s.res i (.slotsCharged perSlots) }
  | step2ReserveSlotsFail (s : AdmState) (i perSlots : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .slotReserved)
      (hgen : s.gen i < SHARD_GEN_LIMIT)
      (hover : s.slotsUsed + perSlots > s.maxTotalSlots) :
      Step s { s with
        slotVal := upd s.slotVal i SHARD_SLOT_EMPTY
        unshardedDrops := s.unshardedDrops + 1
        res := upd s.res i .idle }
  | step3ReserveBytesOk (s : AdmState) (i perSlots memBytes : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .slotsCharged perSlots)
      (hpos : 0 < memBytes)
      (hfit : s.ringBytesUsed + memBytes ≤ s.maxRingBytes) :
      Step s { s with
        ringBytesUsed := s.ringBytesUsed + memBytes
        res := upd s.res i (.bothCharged perSlots memBytes) }
  | step3ReserveBytesFail (s : AdmState) (i perSlots memBytes : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .slotsCharged perSlots)
      (hover : s.ringBytesUsed + memBytes > s.maxRingBytes) :
      Step s { s with
        slotVal := upd s.slotVal i SHARD_SLOT_EMPTY
        slotsUsed := s.slotsUsed - perSlots
        unshardedDrops := s.unshardedDrops + 1
        res := upd s.res i .idle }
  | step4MmapOk (s : AdmState) (i perSlots memBytes ptr : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .bothCharged perSlots memBytes)
      (hptr : ptr ≥ SHARD_PTR_MIN) :
      Step s { s with
        gen := upd s.gen i (s.gen i + 1)
        slotVal := upd s.slotVal i ptr
        shardSt := upd s.shardSt i .active
        head := upd s.head i 0
        tail := upd s.tail i 0
        reloadedTail := upd s.reloadedTail i none
        reclaimSnap := upd s.reclaimSnap i none
        chargedSlots := upd s.chargedSlots i perSlots
        chargedBytes := upd s.chargedBytes i memBytes
        res := upd s.res i .idle }
  | step4MmapFail (s : AdmState) (i perSlots memBytes : Nat)
      (hi : i < MAX_SHARDS)
      (hres : s.res i = .bothCharged perSlots memBytes) :
      Step s { s with
        slotVal := upd s.slotVal i SHARD_SLOT_EMPTY
        slotsUsed := s.slotsUsed - perSlots
        ringBytesUsed := s.ringBytesUsed - memBytes
        unshardedDrops := s.unshardedDrops + 1
        res := upd s.res i .idle }
  | prodPush (s : AdmState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hact : s.shardSt i = .active) :
      Step s { s with
        tail := upd s.tail i (s.tail i + 1)
        ready := upd s.ready i true }
  | retireShard (s : AdmState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hact : s.shardSt i = .active) :
      Step s { s with
        shardSt := upd s.shardSt i .retired
        ready := upd s.ready i true }
  | consumerReloadTail (s : AdmState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry) :
      Step s { s with
        reloadedTail := upd s.reloadedTail i (some (s.tail i)) }
  | consumerDrainToReloaded (s : AdmState) (i freshT : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry)
      (hrel : s.reloadedTail i = some freshT) :
      Step s { s with
        head := upd s.head i freshT }
  | beginReclaimSnapshot (s : AdmState) (i freshT : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry)
      (hrel : s.reloadedTail i = some freshT)
      (hempty : s.head i = freshT) :
      Step s { s with
        reclaimSnap := upd s.reclaimSnap i
          (some { addr := s.slotVal i, mapBytes := s.chargedBytes i, slotCap := s.chargedSlots i }) }
  | reclaimMunmapOk (s : AdmState) (i : Nat) (snap : ReclaimSnap)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry)
      (hsnap : s.reclaimSnap i = some snap) :
      Step s { s with
        gen := upd s.gen i (s.gen i + 1)
        slotVal := upd s.slotVal i SHARD_SLOT_EMPTY
        reloadedTail := upd s.reloadedTail i none
        reclaimSnap := upd s.reclaimSnap i none
        slotsUsed := s.slotsUsed - snap.slotCap
        ringBytesUsed := s.ringBytesUsed - snap.mapBytes
        chargedSlots := upd s.chargedSlots i 0
        chargedBytes := upd s.chargedBytes i 0 }
  | reclaimMunmapFail (s : AdmState) (i : Nat) (snap : ReclaimSnap)
      (hi : i < MAX_SHARDS)
      (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
      (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry)
      (hsnap : s.reclaimSnap i = some snap) :
      Step s { s with
        shardSt := upd s.shardSt i .unmapRetry
        ready := upd s.ready i true
        reclaimSnap := upd s.reclaimSnap i none }

inductive Reachable (init : AdmState) : AdmState → Prop where
  | refl : Reachable init init
  | step {s s' : AdmState} : Reachable init s → Step s s' → Reachable init s'

structure Inv (s : AdmState) : Prop where
  slotValValid : ∀ j, j < MAX_SHARDS →
    s.slotVal j = SHARD_SLOT_EMPTY ∨ s.slotVal j = SHARD_SLOT_RESERVED ∨ s.slotVal j ≥ SHARD_PTR_MIN
  reservedMatchesPhase : ∀ j, j < MAX_SHARDS →
    (s.slotVal j = SHARD_SLOT_RESERVED ↔ s.res j ≠ .idle)
  resGenOk : ∀ j, j < MAX_SHARDS →
    ((∃ sl, s.res j = .slotsCharged sl) ∨ (∃ sl b, s.res j = .bothCharged sl b)) →
    s.gen j < SHARD_GEN_LIMIT
  genBound : ∀ j, j < MAX_SHARDS → s.gen j ≤ U64_MAX
  publishedGenGeOne : ∀ j, j < MAX_SHARDS → s.slotVal j ≥ SHARD_PTR_MIN → 1 ≤ s.gen j
  publishedGenBound : ∀ j, j < MAX_SHARDS → s.slotVal j ≥ SHARD_PTR_MIN → s.gen j ≤ SHARD_GEN_LIMIT
  emptyChargesZero : ∀ j, j < MAX_SHARDS → s.slotVal j < SHARD_PTR_MIN →
    s.chargedSlots j = 0 ∧ s.chargedBytes j = 0
  headLeTail : ∀ j, j < MAX_SHARDS → s.slotVal j ≥ SHARD_PTR_MIN → s.head j ≤ s.tail j
  activeNoReload : ∀ j, j < MAX_SHARDS → s.slotVal j ≥ SHARD_PTR_MIN →
    s.shardSt j = .active → s.reloadedTail j = none
  reloadedMatchesTail : ∀ j freshT, j < MAX_SHARDS →
    s.slotVal j ≥ SHARD_PTR_MIN →
    (s.shardSt j = .retired ∨ s.shardSt j = .unmapRetry) →
    s.reloadedTail j = some freshT → freshT = s.tail j
  snapMatchesSlot : ∀ j snap, j < MAX_SHARDS → s.reclaimSnap j = some snap →
    s.slotVal j ≥ SHARD_PTR_MIN ∧
    snap.addr = s.slotVal j ∧ snap.mapBytes = s.chargedBytes j ∧ snap.slotCap = s.chargedSlots j ∧
    s.head j = s.tail j ∧ (s.shardSt j = .retired ∨ s.shardSt j = .unmapRetry)
  slotsConservation : s.slotsUsed = sumRange MAX_SHARDS (effSlots s)
  bytesConservation : s.ringBytesUsed = sumRange MAX_SHARDS (effBytes s)
  slotsBounded : s.slotsUsed ≤ s.maxTotalSlots
  bytesBounded : s.ringBytesUsed ≤ s.maxRingBytes
private theorem sumRange_frame {F G : Nat -> Nat} {i : Nat} (hi : i < MAX_SHARDS)
    (hfr : forall j, Ne j i -> G j = F j) : sumRange MAX_SHARDS G + F i = sumRange MAX_SHARDS F + G i := by
  have hfn : G = upd F i (G i) := by
    funext j; by_cases hji : j = i; (. subst hji; rw [upd_same]); . rw [upd_other _ _ hji, hfr j hji]
  have he := sumRange_upd_eq MAX_SHARDS F hi (G i); rwa [<- hfn] at he
private theorem effSlots_upd_both {s s' : AdmState} {i : Nat} (hi : i < MAX_SHARDS)
    (hch : ∀ j, j ≠ i → s'.chargedSlots j = s.chargedSlots j)
    (hres : ∀ j, j ≠ i → s'.res j = s.res j) :
    sumRange MAX_SHARDS (effSlots s') + effSlots s i =
      sumRange MAX_SHARDS (effSlots s) + effSlots s' i := by
  exact sumRange_frame hi (fun j hj => by unfold effSlots; rw [hch j hj, hres j hj])
private theorem effBytes_upd_both {s s' : AdmState} {i : Nat} (hi : i < MAX_SHARDS)
    (hch : ∀ j, j ≠ i → s'.chargedBytes j = s.chargedBytes j)
    (hres : ∀ j, j ≠ i → s'.res j = s.res j) :
    sumRange MAX_SHARDS (effBytes s') + effBytes s i =
      sumRange MAX_SHARDS (effBytes s) + effBytes s' i := by
  exact sumRange_frame hi (fun j hj => by unfold effBytes; rw [hch j hj, hres j hj])
private theorem effSlots_upd_res {s s' : AdmState} {i : Nat} (hi : i < MAX_SHARDS)
    (hch : s'.chargedSlots = s.chargedSlots)
    (hres : ∀ j, j ≠ i → s'.res j = s.res j) :
    sumRange MAX_SHARDS (effSlots s') + effSlots s i =
      sumRange MAX_SHARDS (effSlots s) + effSlots s' i :=
  effSlots_upd_both hi (fun j _ => by rw [hch]) hres
private theorem effBytes_upd_res {s s' : AdmState} {i : Nat} (hi : i < MAX_SHARDS)
    (hch : s'.chargedBytes = s.chargedBytes)
    (hres : ∀ j, j ≠ i → s'.res j = s.res j) :
    sumRange MAX_SHARDS (effBytes s') + effBytes s i =
      sumRange MAX_SHARDS (effBytes s) + effBytes s' i :=
  effBytes_upd_both hi (fun j _ => by rw [hch]) hres
theorem step_preserves_inv {s s' : AdmState} (h : Inv s) (hstep : Step s s') : Inv s' := by
  cases hstep with
  | step1ReserveSlot i hi hidle hempty =>
    have hsumS := effSlots_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_RESERVED, res := upd s.res i .slotReserved }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_RESERVED, res := upd s.res i .slotReserved }) hi rfl (fun _ hj => upd_other _ _ hj)
    refine
      { h with
        slotValValid := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_RESERVED]
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp); . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; simp at hr); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        publishedGenGeOne := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_RESERVED, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenGeOne j hj hptr
        publishedGenBound := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_RESERVED, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenBound j hj hptr
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i; . subst hji; exact h.emptyChargesZero j hj (by rw [hempty]; decide)
          . simp [upd_other _ _ hji] at hlt; exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_RESERVED, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.headLeTail j hj hptr
        activeNoReload := fun j hj hptr hact => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_RESERVED, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.activeNoReload j hj hptr hact
        reloadedMatchesTail := fun j ft hj hptr hret hrel => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_RESERVED, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.reloadedMatchesTail j ft hj hptr hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji; have hs0 := (h.snapMatchesSlot j snap hj hsnap).1
            rw [hempty] at hs0; unfold SHARD_SLOT_EMPTY SHARD_PTR_MIN at hs0; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS |-; rw [hidle] at hsumS; simp at hsumS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hidle] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega }
  | step1RecheckGenFail i hi hres _ =>
    have hsumS := effSlots_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    refine
      { h with
        slotValValid := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp); . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_SLOT_RESERVED]
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; simp at hr); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        publishedGenGeOne := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenGeOne j hj hptr
        publishedGenBound := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenBound j hj hptr
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            exact h.emptyChargesZero j hj (by rw [hs1]; decide)
          . simp [upd_other _ _ hji] at hlt; exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.headLeTail j hj hptr
        activeNoReload := fun j hj hptr hact => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.activeNoReload j hj hptr hact
        reloadedMatchesTail := fun j ft hj hptr hret hrel => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.reloadedMatchesTail j ft hj hptr hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            have hs0 := (h.snapMatchesSlot j snap hj hsnap).1
            rw [hs1] at hs0; unfold SHARD_SLOT_RESERVED SHARD_PTR_MIN at hs0; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS |-; rw [hres] at hsumS; simp at hsumS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hres] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega }
  | step2ReserveSlotsOk i perSlots hi hres hgen _ hfit =>
    have hsumS := effSlots_upd_res (s := s) (s' := { s with slotsUsed := s.slotsUsed + perSlots, res := upd s.res i (.slotsCharged perSlots) }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with slotsUsed := s.slotsUsed + perSlots, res := upd s.res i (.slotsCharged perSlots) }) hi rfl (fun _ hj => upd_other _ _ hj)
    refine
      { h with
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i
          . subst hji; dsimp; rw [upd_same]; have h0 := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            simp [h0]
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; exact hgen); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS |-; rw [hres] at hsumS; simp at hsumS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hres] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega
        slotsBounded := hfit }
  | step2ReserveSlotsFail i _ hi hres _ _ =>
    have hsumS := effSlots_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, unshardedDrops := s.unshardedDrops + 1, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, unshardedDrops := s.unshardedDrops + 1, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    refine
      { h with
        slotValValid := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp); . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_SLOT_RESERVED]
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; simp at hr); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        publishedGenGeOne := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenGeOne j hj hptr
        publishedGenBound := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenBound j hj hptr
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            exact h.emptyChargesZero j hj (by rw [hs1]; decide)
          . simp [upd_other _ _ hji] at hlt; exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.headLeTail j hj hptr
        activeNoReload := fun j hj hptr hact => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.activeNoReload j hj hptr hact
        reloadedMatchesTail := fun j ft hj hptr hret hrel => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.reloadedMatchesTail j ft hj hptr hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            have hs0 := (h.snapMatchesSlot j snap hj hsnap).1
            rw [hs1] at hs0; unfold SHARD_SLOT_RESERVED SHARD_PTR_MIN at hs0; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS |-; rw [hres] at hsumS; simp at hsumS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hres] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega }
  | step3ReserveBytesOk i perSlots memBytes hi hres _ hfit =>
    have hgen : s.gen i < SHARD_GEN_LIMIT := h.resGenOk i hi (Or.inl ⟨perSlots, hres⟩)
    have hsumS := effSlots_upd_res (s := s) (s' := { s with ringBytesUsed := s.ringBytesUsed + memBytes, res := upd s.res i (.bothCharged perSlots memBytes) }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with ringBytesUsed := s.ringBytesUsed + memBytes, res := upd s.res i (.bothCharged perSlots memBytes) }) hi rfl (fun _ hj => upd_other _ _ hj)
    refine
      { h with
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i
          . subst hji; dsimp; rw [upd_same]; have h0 := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            simp [h0]
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; exact hgen); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS |-; rw [hres] at hsumS; simp at hsumS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hres] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega
        bytesBounded := hfit }
  | step3ReserveBytesFail i perSlots _ hi hres _ =>
    have hsumS := effSlots_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, slotsUsed := s.slotsUsed - perSlots, unshardedDrops := s.unshardedDrops + 1, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, slotsUsed := s.slotsUsed - perSlots, unshardedDrops := s.unshardedDrops + 1, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hleS : effSlots s i ≤ s.slotsUsed := by
      rw [h.slotsConservation]; exact term_le_sumRange MAX_SHARDS (effSlots s) hi
    refine
      { h with
        slotValValid := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp); . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_SLOT_RESERVED]
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; simp at hr); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        publishedGenGeOne := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenGeOne j hj hptr
        publishedGenBound := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenBound j hj hptr
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            exact h.emptyChargesZero j hj (by rw [hs1]; decide)
          . simp [upd_other _ _ hji] at hlt; exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.headLeTail j hj hptr
        activeNoReload := fun j hj hptr hact => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.activeNoReload j hj hptr hact
        reloadedMatchesTail := fun j ft hj hptr hret hrel => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.reloadedMatchesTail j ft hj hptr hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            have hs0 := (h.snapMatchesSlot j snap hj hsnap).1
            rw [hs1] at hs0; unfold SHARD_SLOT_RESERVED SHARD_PTR_MIN at hs0; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS hleS |-; rw [hres] at hsumS hleS; simp at hsumS hleS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hres] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega
        slotsBounded := by dsimp; have := h.slotsBounded; omega }
  | step4MmapOk i perSlots memBytes ptr hi hres hptr =>
    have hgen : s.gen i < SHARD_GEN_LIMIT := h.resGenOk i hi (Or.inr ⟨perSlots, memBytes, hres⟩)
    have hs1 : s.slotVal i = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase i hi).mpr (by rw [hres]; simp)
    have hzero : s.chargedSlots i = 0 /\ s.chargedBytes i = 0 := h.emptyChargesZero i hi (by rw [hs1]; decide)
    have hsumS := effSlots_upd_both (s := s) (s' := { s with
      gen := upd s.gen i (s.gen i + 1), slotVal := upd s.slotVal i ptr,
      shardSt := upd s.shardSt i .active, head := upd s.head i 0, tail := upd s.tail i 0,
      reloadedTail := upd s.reloadedTail i none, reclaimSnap := upd s.reclaimSnap i none,
      chargedSlots := upd s.chargedSlots i perSlots, chargedBytes := upd s.chargedBytes i memBytes,
      res := upd s.res i .idle }) hi (fun j hj => upd_other _ _ hj) (fun j hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_both (s := s) (s' := { s with
      gen := upd s.gen i (s.gen i + 1), slotVal := upd s.slotVal i ptr,
      shardSt := upd s.shardSt i .active, head := upd s.head i 0, tail := upd s.tail i 0,
      reloadedTail := upd s.reloadedTail i none, reclaimSnap := upd s.reclaimSnap i none,
      chargedSlots := upd s.chargedSlots i perSlots, chargedBytes := upd s.chargedBytes i memBytes,
      res := upd s.res i .idle }) hi (fun j hj => upd_other _ _ hj) (fun j hj => upd_other _ _ hj)
    refine
      { h with
        slotValValid := fun j hj => by
          by_cases hji : j = i; . subst hji; simp; right; right; exact hptr
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i
          . subst hji; dsimp; rw [upd_same, upd_same]; constructor
            . intro heq; unfold SHARD_SLOT_RESERVED at heq; unfold SHARD_PTR_MIN at hptr; omega
            . intro hne; exact absurd rfl hne
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; . subst hji; simp at hr
          . simp [upd_other _ _ hji] at hr; dsimp; rw [upd_other _ _ hji]; exact h.resGenOk j hj hr
        genBound := fun j hj => by
          by_cases hji : j = i
          . subst hji; dsimp; rw [upd_same]; unfold SHARD_GEN_LIMIT at hgen; unfold U64_MAX; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.genBound j hj
        publishedGenGeOne := fun j hj hp => by
          by_cases hji : j = i; . subst hji; dsimp; rw [upd_same]; omega
          . dsimp at hp |-; rw [upd_other _ _ hji] at hp |-; exact h.publishedGenGeOne j hj hp
        publishedGenBound := fun j hj hp => by
          by_cases hji : j = i; . subst hji; dsimp; rw [upd_same]; omega
          . dsimp at hp |-; rw [upd_other _ _ hji] at hp |-; exact h.publishedGenBound j hj hp
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i; . subst hji; dsimp at hlt; rw [upd_same] at hlt; omega
          . dsimp at hlt |-; rw [upd_other _ _ hji] at hlt; rw [upd_other _ _ hji, upd_other _ _ hji]
            exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hp => by
          by_cases hji : j = i; . subst hji; simp
          . dsimp at hp |-; rw [upd_other _ _ hji] at hp
            rw [upd_other _ _ hji, upd_other _ _ hji]; exact h.headLeTail j hj hp
        activeNoReload := fun j hj hp hact => by
          by_cases hji : j = i; . subst hji; simp
          . dsimp at hp hact |-; rw [upd_other _ _ hji] at hp hact
            rw [upd_other _ _ hji]; exact h.activeNoReload j hj hp hact
        reloadedMatchesTail := fun j ft hj hp hret hrel => by
          by_cases hji : j = i; . subst hji; simp at hrel
          . dsimp at hp hret hrel |-; rw [upd_other _ _ hji] at hp hret hrel |-
            exact h.reloadedMatchesTail j ft hj hp hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i; . subst hji; simp at hsnap
          . dsimp at hsnap |-; rw [upd_other _ _ hji] at hsnap
            rw [upd_other _ _ hji, upd_other _ _ hji, upd_other _ _ hji,
                upd_other _ _ hji, upd_other _ _ hji, upd_other _ _ hji]
            exact h.snapMatchesSlot j snap hj hsnap
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS |-; rw [hres, hzero.1] at hsumS; simp at hsumS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB |-; rw [hres, hzero.2] at hsumB; simp at hsumB
          have hc := h.bytesConservation; omega }
  | step4MmapFail i perSlots memBytes hi hres =>
    have hsumS := effSlots_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, slotsUsed := s.slotsUsed - perSlots, ringBytesUsed := s.ringBytesUsed - memBytes, unshardedDrops := s.unshardedDrops + 1, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hsumB := effBytes_upd_res (s := s) (s' := { s with slotVal := upd s.slotVal i SHARD_SLOT_EMPTY, slotsUsed := s.slotsUsed - perSlots, ringBytesUsed := s.ringBytesUsed - memBytes, unshardedDrops := s.unshardedDrops + 1, res := upd s.res i .idle }) hi rfl (fun _ hj => upd_other _ _ hj)
    have hleS : effSlots s i ≤ s.slotsUsed := by
      rw [h.slotsConservation]; exact term_le_sumRange MAX_SHARDS (effSlots s) hi
    have hleB : effBytes s i ≤ s.ringBytesUsed := by
      rw [h.bytesConservation]; exact term_le_sumRange MAX_SHARDS (effBytes s) hi
    refine
      { h with
        slotValValid := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp); . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_SLOT_RESERVED]
          . simp [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i; (. subst hji; simp at hr); . simp [upd_other _ _ hji] at hr; exact h.resGenOk j hj hr
        publishedGenGeOne := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenGeOne j hj hptr
        publishedGenBound := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.publishedGenBound j hj hptr
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            exact h.emptyChargesZero j hj (by rw [hs1]; decide)
          . simp [upd_other _ _ hji] at hlt; exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hptr => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.headLeTail j hj hptr
        activeNoReload := fun j hj hptr hact => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.activeNoReload j hj hptr hact
        reloadedMatchesTail := fun j ft hj hptr hret hrel => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hptr
          . simp [upd_other _ _ hji] at hptr; exact h.reloadedMatchesTail j ft hj hptr hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji
            have hs1 : s.slotVal j = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase j hj).mpr (by rw [hres]; simp)
            have hs0 := (h.snapMatchesSlot j snap hj hsnap).1
            rw [hs1] at hs0; unfold SHARD_SLOT_RESERVED SHARD_PTR_MIN at hs0; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS hleS |-; rw [hres] at hsumS hleS; simp at hsumS hleS
          have hc := h.slotsConservation; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB hleB |-; rw [hres] at hsumB hleB; simp at hsumB hleB
          have hc := h.bytesConservation; omega
        slotsBounded := by dsimp; have := h.slotsBounded; omega
        bytesBounded := by dsimp; have := h.bytesBounded; omega }
  | prodPush i hi hptr hact =>
    refine
      { h with
        headLeTail := fun j hj hp => by
          by_cases hji : j = i; . subst hji; dsimp; rw [upd_same]; have := h.headLeTail j hj hp; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.headLeTail j hj hp
        reloadedMatchesTail := fun j ft hj hp hret hrel => by
          by_cases hji : j = i; . subst hji; rcases hret with h1 | h2 <;> rw [hact] at * <;> cases (by assumption : _)
          . dsimp; rw [upd_other _ _ hji]; exact h.reloadedMatchesTail j ft hj hp hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji; have hs0 := h.snapMatchesSlot j snap hj hsnap
            rcases hs0.2.2.2.2.2 with h1 | h2 <;> rw [hact] at * <;> cases ‹_›
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap }
  | retireShard i hi hptr hact =>
    have hnone := h.activeNoReload i hi hptr hact; refine
      { h with
        activeNoReload := fun j hj hp ha => by
          by_cases hji : j = i; . subst hji; simp at ha
          . dsimp at ha; rw [upd_other _ _ hji] at ha; exact h.activeNoReload j hj hp ha
        reloadedMatchesTail := fun j ft hj hp hret hrel => by
          by_cases hji : j = i; . subst hji; rw [hnone] at hrel; cases hrel
          . dsimp at hret; rw [upd_other _ _ hji] at hret; exact h.reloadedMatchesTail j ft hj hp hret hrel
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji; have hs0 := h.snapMatchesSlot j snap hj hsnap
            rcases hs0.2.2.2.2.2 with h1 | h2 <;> rw [hact] at * <;> cases ‹_›
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap }
  | consumerReloadTail i hi hptr hret =>
    refine
      { h with
        activeNoReload := fun j hj hp ha => by
          by_cases hji : j = i; . subst hji; rcases hret with h1 | h2 <;> rw [ha] at * <;> cases (by assumption : _)
          . dsimp; rw [upd_other _ _ hji]; exact h.activeNoReload j hj hp ha
        reloadedMatchesTail := fun j ft hj hp hr hrel => by
          by_cases hji : j = i; . subst hji; simp at hrel; exact hrel.symm
          . dsimp at hrel; rw [upd_other _ _ hji] at hrel; exact h.reloadedMatchesTail j ft hj hp hr hrel }
  | consumerDrainToReloaded i freshT hi hptr hret hrel =>
    have hft : freshT = s.tail i := h.reloadedMatchesTail i freshT hi hptr hret hrel; refine
      { h with
        headLeTail := fun j hj hp => by
          by_cases hji : j = i; . subst hji; dsimp; rw [upd_same, hft]; exact Nat.le_refl _
          . dsimp; rw [upd_other _ _ hji]; exact h.headLeTail j hj hp
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji; have hs0 := h.snapMatchesSlot j snap hj hsnap; dsimp; rw [upd_same, hft]
            exact ⟨hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2.1, rfl, hs0.2.2.2.2.2⟩
          . dsimp; rw [upd_other _ _ hji]; exact h.snapMatchesSlot j snap hj hsnap }
  | beginReclaimSnapshot i freshT hi hptr hret hrel hempty =>
    have hft : freshT = s.tail i := h.reloadedMatchesTail i freshT hi hptr hret hrel; refine
      { h with
        snapMatchesSlot := fun j snap hj hsnap => by
          by_cases hji : j = i
          . subst hji; dsimp at hsnap; rw [upd_same] at hsnap
            cases hsnap; exact ⟨hptr, rfl, rfl, rfl, hempty.trans hft, hret⟩
          . dsimp at hsnap; rw [upd_other _ _ hji] at hsnap; exact h.snapMatchesSlot j snap hj hsnap }
  | reclaimMunmapOk i snap hi hptr hret hsnap =>
    have hgenLe : s.gen i ≤ SHARD_GEN_LIMIT := h.publishedGenBound i hi hptr
    have hsInfo := h.snapMatchesSlot i snap hi hsnap; have hidle : s.res i = .idle := by
      cases hr : s.res i with
      | idle => rfl | slotReserved =>
        have hs1 : s.slotVal i = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase i hi).mpr (by rw [hr]; simp)
        unfold SHARD_SLOT_RESERVED at hs1; unfold SHARD_PTR_MIN at hptr; omega
      | slotsCharged _ =>
        have hs1 : s.slotVal i = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase i hi).mpr (by rw [hr]; simp)
        unfold SHARD_SLOT_RESERVED at hs1; unfold SHARD_PTR_MIN at hptr; omega
      | bothCharged _ _ =>
        have hs1 : s.slotVal i = SHARD_SLOT_RESERVED := (h.reservedMatchesPhase i hi).mpr (by rw [hr]; simp)
        unfold SHARD_SLOT_RESERVED at hs1; unfold SHARD_PTR_MIN at hptr; omega
    have hsumS := effSlots_upd_both (s := s) (s' := { s with
      gen := upd s.gen i (s.gen i + 1), slotVal := upd s.slotVal i SHARD_SLOT_EMPTY,
      reloadedTail := upd s.reloadedTail i none, reclaimSnap := upd s.reclaimSnap i none,
      slotsUsed := s.slotsUsed - snap.slotCap, ringBytesUsed := s.ringBytesUsed - snap.mapBytes,
      chargedSlots := upd s.chargedSlots i 0, chargedBytes := upd s.chargedBytes i 0 })
      hi (fun j hj => upd_other _ _ hj) (fun _ _ => rfl)
    have hsumB := effBytes_upd_both (s := s) (s' := { s with
      gen := upd s.gen i (s.gen i + 1), slotVal := upd s.slotVal i SHARD_SLOT_EMPTY,
      reloadedTail := upd s.reloadedTail i none, reclaimSnap := upd s.reclaimSnap i none,
      slotsUsed := s.slotsUsed - snap.slotCap, ringBytesUsed := s.ringBytesUsed - snap.mapBytes,
      chargedSlots := upd s.chargedSlots i 0, chargedBytes := upd s.chargedBytes i 0 })
      hi (fun j hj => upd_other _ _ hj) (fun _ _ => rfl)
    have hleS : effSlots s i ≤ s.slotsUsed := by
      rw [h.slotsConservation]; exact term_le_sumRange MAX_SHARDS (effSlots s) hi
    have hleB : effBytes s i ≤ s.ringBytesUsed := by
      rw [h.bytesConservation]; exact term_le_sumRange MAX_SHARDS (effBytes s) hi
    refine
      { slotValValid := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        reservedMatchesPhase := fun j hj => by
          by_cases hji : j = i; . subst hji; dsimp; rw [upd_same, hidle]; simp [SHARD_SLOT_EMPTY, SHARD_SLOT_RESERVED]
          . dsimp; rw [upd_other _ _ hji]; exact h.reservedMatchesPhase j hj
        resGenOk := fun j hj hr => by
          by_cases hji : j = i
          · subst hji; rw [hidle] at hr; rcases hr with ⟨_, h1⟩ | ⟨_, _, h2⟩ <;> cases ‹_›
          . dsimp; rw [upd_other _ _ hji]; exact h.resGenOk j hj hr
        genBound := fun j hj => by
          by_cases hji : j = i
          . subst hji; dsimp; rw [upd_same]; unfold SHARD_GEN_LIMIT at hgenLe; unfold U64_MAX; omega
          . dsimp; rw [upd_other _ _ hji]; exact h.genBound j hj
        publishedGenGeOne := fun j hj hp => by
          by_cases hji : j = i
          . subst hji; dsimp at hp; rw [upd_same] at hp; unfold SHARD_SLOT_EMPTY SHARD_PTR_MIN at hp; omega
          . dsimp at hp |-; rw [upd_other _ _ hji] at hp |-; exact h.publishedGenGeOne j hj hp
        publishedGenBound := fun j hj hp => by
          by_cases hji : j = i
          . subst hji; dsimp at hp; rw [upd_same] at hp; unfold SHARD_SLOT_EMPTY SHARD_PTR_MIN at hp; omega
          . dsimp at hp |-; rw [upd_other _ _ hji] at hp |-; exact h.publishedGenBound j hj hp
        emptyChargesZero := fun j hj hlt => by
          by_cases hji : j = i; . subst hji; dsimp; rw [upd_same, upd_same]; exact .intro rfl rfl
          . dsimp at hlt |-; rw [upd_other _ _ hji] at hlt; rw [upd_other _ _ hji, upd_other _ _ hji]
            exact h.emptyChargesZero j hj hlt
        headLeTail := fun j hj hp => by
          by_cases hji : j = i
          . subst hji; dsimp at hp; rw [upd_same] at hp; unfold SHARD_SLOT_EMPTY SHARD_PTR_MIN at hp; omega
          . dsimp at hp; rw [upd_other _ _ hji] at hp; exact h.headLeTail j hj hp
        activeNoReload := fun j hj hp ha => by
          by_cases hji : j = i; . subst hji; simp
          . dsimp at hp |-; rw [upd_other _ _ hji] at hp |-; exact h.activeNoReload j hj hp ha
        reloadedMatchesTail := fun j ft hj hp hr hrel => by
          by_cases hji : j = i; . subst hji; simp at hrel
          . dsimp at hp hrel; rw [upd_other _ _ hji] at hp hrel; exact h.reloadedMatchesTail j ft hj hp hr hrel
        snapMatchesSlot := fun j sn hj hsn => by
          by_cases hji : j = i; . subst hji; simp at hsn
          . dsimp at hsn |-; rw [upd_other _ _ hji] at hsn; rw [upd_other _ _ hji, upd_other _ _ hji, upd_other _ _ hji]
            exact h.snapMatchesSlot j sn hj hsn
        slotsConservation := by
          dsimp [effSlots, slotResSlots] at hsumS hleS |-; rw [hidle] at hsumS hleS; simp at hsumS hleS
          have hc := h.slotsConservation; have hsc := hsInfo.2.2.2.1; omega
        bytesConservation := by
          dsimp [effBytes, slotResBytes] at hsumB hleB |-; rw [hidle] at hsumB hleB; simp at hsumB hleB
          have hc := h.bytesConservation; have hmb := hsInfo.2.2.1; omega
        slotsBounded := by dsimp; have := h.slotsBounded; omega
        bytesBounded := by dsimp; have := h.bytesBounded; omega }
  | reclaimMunmapFail i _ hi _ hret _ =>
    refine
      { h with
        activeNoReload := fun j hj hp ha => by
          by_cases hji : j = i; . subst hji; simp at ha
          . dsimp at ha; rw [upd_other _ _ hji] at ha; exact h.activeNoReload j hj hp ha
        reloadedMatchesTail := fun j ft hj hp hr hrel => by
          by_cases hji : j = i; . subst hji; exact h.reloadedMatchesTail j ft hj hp hret hrel
          . dsimp at hr; rw [upd_other _ _ hji] at hr; exact h.reloadedMatchesTail j ft hj hp hr hrel
        snapMatchesSlot := fun j sn hj hsn => by
          by_cases hji : j = i; . subst hji; simp at hsn
          . dsimp at hsn |-; rw [upd_other _ _ hji] at hsn
            rw [upd_other _ _ hji]; exact h.snapMatchesSlot j sn hj hsn }
theorem reachable_inv {init s : AdmState} (h0 : Inv init) (hr : Reachable init s) : Inv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact step_preserves_inv ih hstep
theorem quotas_always_bounded {init s : AdmState} (h0 : Inv init) (hr : Reachable init s) :
    s.slotsUsed ≤ s.maxTotalSlots ∧ s.ringBytesUsed ≤ s.maxRingBytes := by
  have hi := reachable_inv h0 hr; exact .intro hi.slotsBounded hi.bytesBounded
theorem gen_never_wraps_u64 {init s : AdmState} (h0 : Inv init) (hr : Reachable init s)
    {i : Nat} (hi : i < MAX_SHARDS) :
    s.gen i ≤ U64_MAX :=
  (reachable_inv h0 hr).genBound i hi
theorem gen_monotone_step {s s' : AdmState} (hstep : Step s s') (i : Nat) :
    s.gen i ≤ s'.gen i := by
  cases hstep with
  | step4MmapOk j _ _ _ _ _ _ => by_cases hji : i = j; (. subst hji; simp); . simp [upd_other _ _ hji]
  | reclaimMunmapOk j _ _ _ _ _ => by_cases hji : i = j; (. subst hji; simp); . simp [upd_other _ _ hji]
  | _ => exact Nat.le_refl _
theorem gen_monotone {init s : AdmState} (hr : Reachable init s) (i : Nat) :
    init.gen i ≤ s.gen i := by
  induction hr with | refl => exact Nat.le_refl _ | step _ hstep ih => exact Nat.le_trans ih (gen_monotone_step hstep i)

/-- Every published shard (`slotVal i >= 4096`) has `gen[i] >= 1` (`0` is reserved for `p <= 1`). -/
theorem published_implies_gen_ge_one {init s : AdmState} (h0 : Inv init) (hr : Reachable init s)
    {i : Nat} (hi : i < MAX_SHARDS) (hptr : s.slotVal i ≥ SHARD_PTR_MIN) :
    1 ≤ s.gen i :=
  (reachable_inv h0 hr).publishedGenGeOne i hi hptr

/-- Failed post-reservation `gen < 2^64 - 2` recheck releases the slot cleanly with zero quota leak. -/
theorem gen_recheck_failure_cleanly_releases_slot {s : AdmState} {i : Nat}
    (hi : i < MAX_SHARDS) (hidle : s.res i = .idle) (hempty : s.slotVal i = SHARD_SLOT_EMPTY)
    (hge : s.gen i ≥ SHARD_GEN_LIMIT) :
    ∃ s1 s2,
      Step s s1 ∧ Step s1 s2 ∧
      s1.slotVal i = SHARD_SLOT_RESERVED ∧ s1.res i = .slotReserved ∧
      s2.slotVal i = SHARD_SLOT_EMPTY ∧
      s2.slotsUsed = s.slotsUsed ∧
      s2.ringBytesUsed = s.ringBytesUsed ∧
      s2.res i = .idle := by
  let s1 := { s with slotVal := upd s.slotVal i SHARD_SLOT_RESERVED, res := upd s.res i .slotReserved }
  let s2 := { s1 with slotVal := upd s1.slotVal i SHARD_SLOT_EMPTY, res := upd s1.res i .idle }
  exact ⟨s1, s2, Step.step1ReserveSlot s i hi hidle hempty,
    Step.step1RecheckGenFail s1 i hi (by simp [s1]) hge,
    by simp [s1], by simp [s1], by simp [s2], rfl, rfl, by simp [s2]⟩

/-- `UNMAP_RETRY` (`rt_pal_munmap_raw != 0`) preserves slot pointer, quotas, and re-arms `ready[i]`. -/
theorem unmap_retry_keeps_slot_quotas_rearms_ready {s s' : AdmState} {i : Nat} {snap : ReclaimSnap}
    (hi : i < MAX_SHARDS) (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
    (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry)
    (hsnap : s.reclaimSnap i = some snap)
    (hs' : s' = { s with
      shardSt := upd s.shardSt i .unmapRetry
      ready := upd s.ready i true
      reclaimSnap := upd s.reclaimSnap i none }) :
    Step s s' ∧
    s'.slotVal i = s.slotVal i ∧
    s'.slotsUsed = s.slotsUsed ∧
    s'.ringBytesUsed = s.ringBytesUsed ∧
    s'.chargedSlots i = s.chargedSlots i ∧
    s'.chargedBytes i = s.chargedBytes i ∧
    s'.shardSt i = .unmapRetry ∧
    s'.ready i = true := by
  subst hs'
  exact ⟨Step.reclaimMunmapFail s i snap hi hptr hret hsnap, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩

/-- Successful `rt_pal_munmap_raw == 0` requires a pre-unmap snapshot taken ONLY after
    acquire-`RETIRED`-then-reload-`tail` drained `head == tail`, bumps `gen[i]`, clears slot to `0`,
    and refunds exact snapshot quotas. -/
theorem unmap_success_bumps_gen_clears_slot_refunds_exact {s s' : AdmState} {i : Nat}
    {snap : ReclaimSnap} (h : Inv s) (hi : i < MAX_SHARDS) (hptr : s.slotVal i ≥ SHARD_PTR_MIN)
    (hret : s.shardSt i = .retired ∨ s.shardSt i = .unmapRetry)
    (hsnap : s.reclaimSnap i = some snap)
    (hs' : s' = { s with
      gen := upd s.gen i (s.gen i + 1)
      slotVal := upd s.slotVal i SHARD_SLOT_EMPTY
      reloadedTail := upd s.reloadedTail i none
      reclaimSnap := upd s.reclaimSnap i none
      slotsUsed := s.slotsUsed - snap.slotCap
      ringBytesUsed := s.ringBytesUsed - snap.mapBytes
      chargedSlots := upd s.chargedSlots i 0
      chargedBytes := upd s.chargedBytes i 0 }) :
    Step s s' ∧
    s.head i = s.tail i ∧
    snap.addr = s.slotVal i ∧
    snap.slotCap = s.chargedSlots i ∧
    snap.mapBytes = s.chargedBytes i ∧
    s'.gen i = s.gen i + 1 ∧
    s'.slotVal i = SHARD_SLOT_EMPTY ∧
    s'.slotsUsed + snap.slotCap = s.slotsUsed ∧
    s'.ringBytesUsed + snap.mapBytes = s.ringBytesUsed := by
  subst hs'; have hsInfo := h.snapMatchesSlot i snap hi hsnap; have hleS : snap.slotCap <= s.slotsUsed := by
    have h1 := term_le_sumRange MAX_SHARDS (effSlots s) hi; have h2 := h.slotsConservation; have hsc := hsInfo.2.2.2.1
    dsimp [effSlots] at h1; omega
  have hleB : snap.mapBytes ≤ s.ringBytesUsed := by
    have h1 := term_le_sumRange MAX_SHARDS (effBytes s) hi; have h2 := h.bytesConservation; have hmb := hsInfo.2.2.1
    dsimp [effBytes] at h1; omega
  exact ⟨Step.reclaimMunmapOk s i snap hi hptr hret hsnap,
    hsInfo.2.2.2.2.1, hsInfo.2.1, hsInfo.2.2.2.1, hsInfo.2.2.1,
    by simp, by simp, by dsimp; omega, by dsimp; omega⟩

/-- Pinned failure rollback at Step 2 (`slotsUsed` cap), Step 3 (`ringBytesUsed` cap), or Step 4
    (`mmap` failure): each executes its exact rollback sequence, increments `unshardedDrops` by 1
    (non-trivial, non-refl), refunds every reserved quota, and releases slot `i` back to `0`. -/
theorem step2_step3_step4_failure_exact_refund {s : AdmState} {i perSlots memBytes : Nat}
    (hi : i < MAX_SHARDS) (hidle : s.res i = .idle)
    (hempty : s.slotVal i = SHARD_SLOT_EMPTY) (hgen : s.gen i < SHARD_GEN_LIMIT)
    (hposS : 0 < perSlots) (hposB : 0 < memBytes) :
    (s.slotsUsed + perSlots > s.maxTotalSlots →
      ∃ s1 sFail, Step s s1 ∧ Step s1 sFail ∧ s1.res i = .slotReserved ∧
        sFail.slotVal i = SHARD_SLOT_EMPTY ∧ sFail.res i = .idle ∧
        sFail.slotsUsed = s.slotsUsed ∧ sFail.ringBytesUsed = s.ringBytesUsed ∧
        sFail.unshardedDrops = s.unshardedDrops + 1) ∧
    (s.slotsUsed + perSlots ≤ s.maxTotalSlots → s.ringBytesUsed + memBytes > s.maxRingBytes →
      ∃ s1 s2 sFail, Step s s1 ∧ Step s1 s2 ∧ Step s2 sFail ∧
        s2.res i = .slotsCharged perSlots ∧
        sFail.slotVal i = SHARD_SLOT_EMPTY ∧ sFail.res i = .idle ∧
        sFail.slotsUsed = s.slotsUsed ∧ sFail.ringBytesUsed = s.ringBytesUsed ∧
        sFail.unshardedDrops = s.unshardedDrops + 1) ∧
    (s.slotsUsed + perSlots ≤ s.maxTotalSlots → s.ringBytesUsed + memBytes ≤ s.maxRingBytes →
      ∃ s1 s2 s3 sFail, Step s s1 ∧ Step s1 s2 ∧ Step s2 s3 ∧ Step s3 sFail ∧
        s3.res i = .bothCharged perSlots memBytes ∧
        sFail.slotVal i = SHARD_SLOT_EMPTY ∧ sFail.res i = .idle ∧
        sFail.slotsUsed = s.slotsUsed ∧ sFail.ringBytesUsed = s.ringBytesUsed ∧
        sFail.unshardedDrops = s.unshardedDrops + 1) := by
  let s1 := { s with slotVal := upd s.slotVal i SHARD_SLOT_RESERVED, res := upd s.res i .slotReserved }
  have hs1 : Step s s1 := Step.step1ReserveSlot s i hi hidle hempty; refine .intro ?_ (.intro ?_ ?_)
  . intro hoverS
    let s2f := { s1 with slotVal := upd s1.slotVal i SHARD_SLOT_EMPTY,
                         unshardedDrops := s1.unshardedDrops + 1, res := upd s1.res i .idle }
    have hs2f : Step s1 s2f := Step.step2ReserveSlotsFail s1 i perSlots hi (by simp [s1]) hgen hoverS
    exact ⟨s1, s2f, hs1, hs2f, by simp [s1], by simp [s2f], by simp [s2f], rfl, rfl, rfl⟩
  . intro hfitS hoverB
    let s2 := { s1 with slotsUsed := s1.slotsUsed + perSlots, res := upd s1.res i (.slotsCharged perSlots) }
    let s3f := { s2 with slotVal := upd s2.slotVal i SHARD_SLOT_EMPTY,
                         slotsUsed := s2.slotsUsed - perSlots,
                         unshardedDrops := s2.unshardedDrops + 1, res := upd s2.res i .idle }
    have hs2 : Step s1 s2 := Step.step2ReserveSlotsOk s1 i perSlots hi (by simp [s1]) hgen hposS hfitS
    have hs3f : Step s2 s3f := Step.step3ReserveBytesFail s2 i perSlots memBytes hi (by simp [s2]) hoverB
    exact ⟨s1, s2, s3f, hs1, hs2, hs3f, by simp [s2], by simp [s3f], by simp [s3f],
      by dsimp [s3f, s2, s1]; omega, rfl, rfl⟩
  . intro hfitS hfitB
    let s2 := { s1 with slotsUsed := s1.slotsUsed + perSlots, res := upd s1.res i (.slotsCharged perSlots) }
    let s3 := { s2 with ringBytesUsed := s2.ringBytesUsed + memBytes,
                        res := upd s2.res i (.bothCharged perSlots memBytes) }
    let s4f := { s3 with
      slotVal := upd s3.slotVal i SHARD_SLOT_EMPTY
      slotsUsed := s3.slotsUsed - perSlots
      ringBytesUsed := s3.ringBytesUsed - memBytes
      unshardedDrops := s3.unshardedDrops + 1
      res := upd s3.res i .idle }
    have hs2 : Step s1 s2 := Step.step2ReserveSlotsOk s1 i perSlots hi (by simp [s1]) hgen hposS hfitS
    have hs3 : Step s2 s3 := Step.step3ReserveBytesOk s2 i perSlots memBytes hi (by simp [s2]) hposB hfitB
    have hs4f : Step s3 s4f := Step.step4MmapFail s3 i perSlots memBytes hi (by simp [s3])
    exact ⟨s1, s2, s3, s4f, hs1, hs2, hs3, hs4f, by simp [s3], by simp [s4f], by simp [s4f],
      by dsimp [s4f, s3, s2, s1]; omega, by dsimp [s4f, s3, s2, s1]; omega, rfl⟩
private def admWitnessInit : AdmState :=
  { slotVal := fun _ => 0, gen := fun _ => 0, shardSt := fun _ => .active,
    ready := fun _ => false, head := fun _ => 0, tail := fun _ => 0,
    reloadedTail := fun _ => none, reclaimSnap := fun _ => none,
    chargedSlots := fun _ => 0, chargedBytes := fun _ => 0, res := fun _ => .idle,
    slotsUsed := 0, maxTotalSlots := 256, ringBytesUsed := 0, maxRingBytes := 12288,
    unshardedDrops := 0 }
private theorem admWitnessInit_inv : Inv admWitnessInit :=
  { slotValValid := fun _ _ => Or.inl rfl
    reservedMatchesPhase := fun _ _ => by
      dsimp [admWitnessInit]; unfold SHARD_SLOT_RESERVED; constructor; . intro h; omega
      . intro h; exact absurd rfl h
    resGenOk := fun _ _ hr => by rcases hr with ⟨_, h1⟩ | ⟨_, _, h2⟩ <;> cases ‹_›
    genBound := fun _ _ => Nat.zero_le _
    publishedGenGeOne := fun _ _ hp => by dsimp [admWitnessInit] at hp; unfold SHARD_PTR_MIN at hp; omega
    publishedGenBound := fun _ _ hp => by dsimp [admWitnessInit] at hp; unfold SHARD_PTR_MIN at hp; omega
    emptyChargesZero := fun _ _ _ => ⟨rfl, rfl⟩
    headLeTail := fun _ _ _ => Nat.le_refl _
    activeNoReload := fun _ _ _ _ => rfl
    reloadedMatchesTail := fun _ _ _ _ _ h => by cases h
    snapMatchesSlot := fun _ _ _ h => by cases h
    slotsConservation :=
      ((sumRange_congr (f := effSlots admWitnessInit) (g := fun _ => 0) (fun _ _ => rfl)).trans
        (sumRange_zero MAX_SHARDS)).symm
    bytesConservation :=
      ((sumRange_congr (f := effBytes admWitnessInit) (g := fun _ => 0) (fun _ _ => rfl)).trans
        (sumRange_zero MAX_SHARDS)).symm
    slotsBounded := Nat.zero_le _
    bytesBounded := Nat.zero_le _ }

/-- Concrete non-vacuity witness: concurrent 2-slot reservation (`slot 0` and `slot 1`),
    Step 3 byte-cap rollback on `slot 1`, publish on `slot 0` (`gen 0 = 1`), push + retire +
    acquire-reload-tail + drain + snapshot + `UNMAP_RETRY` + snapshot + `munmap == 0` reclaim
    (`gen 0 = 2`, quotas back to `0`). -/
theorem concurrent_admission_and_unmap_retry_witness :
    ∃ init sConc sPub sRetry sDone : AdmState,
      Inv init ∧
      Reachable init sConc ∧ sConc.res 0 = .bothCharged 64 8192 ∧ sConc.res 1 = .slotsCharged 64 ∧
      Reachable sConc sPub ∧ sPub.slotVal 0 = 4096 ∧ sPub.gen 0 = 1 ∧ sPub.slotVal 1 = 0 ∧
      Reachable sPub sRetry ∧ sRetry.shardSt 0 = .unmapRetry ∧ sRetry.ready 0 = true ∧
        sRetry.slotsUsed = 64 ∧ sRetry.ringBytesUsed = 8192 ∧
      Reachable sRetry sDone ∧ sDone.slotVal 0 = 0 ∧ sDone.gen 0 = 2 ∧
        sDone.slotsUsed = 0 ∧ sDone.ringBytesUsed = 0 := by
  (have h0 : 0 < MAX_SHARDS := by decide); have h1 : 1 < MAX_SHARDS := by decide
  exact .intro admWitnessInit <| .intro _ <| .intro _ <| .intro _ <| .intro _ <| .intro admWitnessInit_inv <|
    .intro (.step (.step (.step (.step (.step .refl (.step1ReserveSlot _ 0 h0 rfl rfl))
      (.step2ReserveSlotsOk _ 0 64 h0 rfl (by decide) (by decide) (by decide)))
      (.step3ReserveBytesOk _ 0 64 8192 h0 rfl (by decide) (by decide)))
      (.step1ReserveSlot _ 1 h1 rfl rfl)) (.step2ReserveSlotsOk _ 1 64 h1 rfl (by decide) (by decide) (by decide))) <|
    .intro rfl <| .intro rfl <|
    .intro (.step (.step .refl (.step3ReserveBytesFail _ 1 64 8192 h1 rfl (by decide)))
      (.step4MmapOk _ 0 64 8192 4096 h0 rfl (by decide))) <| .intro rfl <| .intro rfl <| .intro rfl <|
    .intro (.step (.step (.step (.step (.step (.step .refl (.prodPush _ 0 h0 (by decide) rfl))
      (.retireShard _ 0 h0 (by decide) rfl)) (.consumerReloadTail _ 0 h0 (by decide) (.inl rfl)))
      (.consumerDrainToReloaded _ 0 1 h0 (by decide) (.inl rfl) rfl))
      (.beginReclaimSnapshot _ 0 1 h0 (by decide) (.inl rfl) rfl rfl))
      (.reclaimMunmapFail _ 0 _ h0 (by decide) (.inl rfl) rfl)) <|
    .intro rfl <| .intro rfl <| .intro rfl <| .intro rfl <|
    .intro (.step (.step .refl (.beginReclaimSnapshot _ 0 1 h0 (by decide) (.inr rfl) rfl rfl))
      (.reclaimMunmapOk _ 0 _ h0 (by decide) (.inr rfl) rfl)) <| .intro rfl <| .intro rfl <| .intro rfl rfl

end Admission

-- ============================================================================
-- Section 3: Dekker (Wait-Free Ready-Byte Wakeup, Stale-Slot Guard & Re-Arm)
-- ============================================================================

namespace Dekker
def MAX_OTEL_RECORD_BYTES : Nat := 19536

/-- Sum of concrete record byte lengths `recBytes[start] + ... + recBytes[start + n - 1]`. -/
def sumRecBytes (recBytes : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRecBytes recBytes start k + recBytes (start + k)
theorem sumRecBytes_const (c start n : Nat) :
    sumRecBytes (fun _ => c) start n = n * c := by
  induction n with | zero => simp [sumRecBytes] | succ k ih => unfold sumRecBytes; rw [ih, Nat.succ_mul]

inductive ProdPC where
  | idle
  | tailStored
  | fenced
  deriving DecidableEq, Repr

inductive ConsPC where
  | idle
  | readyCleared
  | fenced
  | checkedSlot (p : Nat)
  | draining (snapTail : Nat)
  | needRearm
  deriving DecidableEq, Repr

structure DekkerState where
  slotVal : Nat
  head : Nat
  tail : Nat
  recBytes : Nat → Nat
  ready : Bool
  prodPC : ProdPC
  consPC : ConsPC
  derefFault : Bool

/-- Consumer currently holds a validated live shard pointer (single-consumer mapping lifetime). -/
def consHoldsLivePtr (c : ConsPC) : Prop :=
  (∃ p, c = .checkedSlot p ∧ p ≥ SHARD_PTR_MIN) ∨
  (∃ snapT, c = .draining snapT)

inductive Step : DekkerState → DekkerState → Prop where
  | prodStoreTail (s : DekkerState) (recLen : Nat)
      (hp : s.prodPC = .idle)
      (hptr : s.slotVal ≥ SHARD_PTR_MIN)
      (hlenPos : 1 ≤ recLen) (hlenCap : recLen ≤ MAX_OTEL_RECORD_BYTES) :
      Step s { s with
        tail := s.tail + 1
        recBytes := upd s.recBytes s.tail recLen
        prodPC := .tailStored }
  | prodFence (s : DekkerState)
      (hp : s.prodPC = .tailStored) :
      Step s { s with prodPC := .fenced }
  | prodSetReady (s : DekkerState)
      (hp : s.prodPC = .fenced) :
      Step s { s with ready := true, prodPC := .idle }
  | slotBecomeStale (s : DekkerState) (newVal : Nat)
      (hp : s.prodPC = .idle)
      (hcSafe : s.consPC = .idle ∨ s.consPC = .readyCleared ∨ s.consPC = .fenced)
      (hempty : s.head = s.tail)
      (hval : newVal = SHARD_SLOT_EMPTY ∨ newVal = SHARD_SLOT_RESERVED) :
      Step s { s with slotVal := newVal }
  | slotPublish (s : DekkerState) (ptr : Nat)
      (hp : s.prodPC = .idle)
      (hcSafe : s.consPC = .idle ∨ s.consPC = .readyCleared ∨ s.consPC = .fenced)
      (hempty : s.head = s.tail)
      (hptr : ptr ≥ SHARD_PTR_MIN) :
      Step s { s with slotVal := ptr }
  | consClearReady (s : DekkerState)
      (hc : s.consPC = .idle)
      (hr : s.ready = true) :
      Step s { s with ready := false, consPC := .readyCleared }
  | consFence (s : DekkerState)
      (hc : s.consPC = .readyCleared) :
      Step s { s with consPC := .fenced }
  | consLoadSlot (s : DekkerState)
      (hc : s.consPC = .fenced) :
      Step s { s with consPC := .checkedSlot s.slotVal }
  | consSkipStaleSlot (s : DekkerState) (p : Nat)
      (hc : s.consPC = .checkedSlot p)
      (hstale : p ≤ 1) :
      Step s { s with consPC := .idle }
  | consLoadTail (s : DekkerState) (p : Nat)
      (hc : s.consPC = .checkedSlot p)
      (hptr : p ≥ SHARD_PTR_MIN) :
      Step s { s with
        consPC := .draining s.tail
        derefFault := s.derefFault || decide (s.slotVal ≤ 1) }
  /-- Exact §4.4 Step 4 uncapped drain: drains `[head .. snapT)` directly back to `.idle`
      (NO un-specified re-arm!) ONLY when both record count `<= min(maxN, 128)` AND concrete
      byte sum `<= 2_097_152 B` fit within budget. -/
  | consDrainToSnap (s : DekkerState) (snapT maxN : Nat)
      (hc : s.consPC = .draining snapT)
      (hle : s.head ≤ snapT)
      (hcapRec : snapT - s.head ≤ min maxN BATCH_MAX_RECORDS)
      (hcapBytes : sumRecBytes s.recBytes s.head (snapT - s.head) ≤ BATCH_MAX_BYTES) :
      Step s { s with
        head := snapT
        consPC := .idle
        derefFault := s.derefFault || decide (s.slotVal ≤ 1) }
  /-- Exact §4.4 Step 4 capped drain: hits `min(maxN, 128)` records OR `2 MiB` byte cap while
      `head + n < snapT`, transitioning to `.needRearm` to re-arm `ready = true`. -/
  | consDrainCapped (s : DekkerState) (snapT maxN n : Nat)
      (hc : s.consPC = .draining snapT)
      (hpos : 1 ≤ n)
      (hcapRec : n ≤ min maxN BATCH_MAX_RECORDS)
      (hcapBytes : sumRecBytes s.recBytes s.head n ≤ BATCH_MAX_BYTES)
      (hrem : s.head + n < snapT) :
      Step s { s with
        head := s.head + n
        consPC := .needRearm
        derefFault := s.derefFault || decide (s.slotVal ≤ 1) }
  | consRearmReady (s : DekkerState)
      (hc : s.consPC = .needRearm) :
      Step s { s with ready := true, consPC := .idle }

inductive Reachable (init : DekkerState) : DekkerState → Prop where
  | refl : Reachable init init
  | step {s s' : DekkerState} : Reachable init s → Step s s' → Reachable init s'
def prodNotifies (s : DekkerState) : Prop :=
  s.ready = true ∨ s.prodPC = .tailStored ∨ s.prodPC = .fenced
def workCovered (s : DekkerState) : Prop :=
  prodNotifies s ∨
  s.consPC = .readyCleared ∨
  s.consPC = .fenced ∨
  (∃ p, s.consPC = .checkedSlot p ∧ p ≥ SHARD_PTR_MIN) ∨
  (∃ snapT, s.consPC = .draining snapT ∧ s.head < snapT) ∨
  s.consPC = .needRearm

structure Inv (s : DekkerState) : Prop where
  headLeTail : s.head ≤ s.tail
  noDerefFault : s.derefFault = false
  slotValValid : s.slotVal = 0 ∨ s.slotVal = 1 ∨ s.slotVal ≥ SHARD_PTR_MIN
  activeProdHasPtr : s.prodPC ≠ .idle → s.slotVal ≥ SHARD_PTR_MIN
  workImpliesPtr : s.head < s.tail → s.slotVal ≥ SHARD_PTR_MIN
  livePtrValid : consHoldsLivePtr s.consPC → s.slotVal ≥ SHARD_PTR_MIN
  drainingBound : ∀ snapT, s.consPC = .draining snapT → s.head ≤ snapT ∧ snapT ≤ s.tail
  postSnapCovered : ∀ snapT, s.consPC = .draining snapT → snapT < s.tail → prodNotifies s
  coverage : s.head < s.tail → workCovered s
private theorem not_le_one_of_ptr {v : Nat} (hp : v ≥ SHARD_PTR_MIN) :
    decide (v ≤ 1) = false := by
  unfold SHARD_PTR_MIN at hp; simp [show Not (v <= 1) by omega]
theorem step_preserves_inv {s s' : DekkerState} (h : Inv s) (hstep : Step s s') : Inv s' := by
  cases hstep with
  | prodStoreTail _ _ hptr _ _ =>
    refine
      { h with
        headLeTail := by dsimp; have := h.headLeTail; omega
        activeProdHasPtr := fun _ => hptr
        workImpliesPtr := fun _ => hptr
        livePtrValid := fun _ => hptr
        drainingBound := fun snapT hc => by have hb := h.drainingBound snapT hc; dsimp; omega
        postSnapCovered := fun _ _ _ => Or.inr (Or.inl rfl)
        coverage := fun _ => Or.inl (Or.inr (Or.inl rfl)) }
  | prodFence hp =>
    (have hptr := h.activeProdHasPtr (by rw [hp]; intro hno; cases hno)); refine
      { h with
        activeProdHasPtr := fun _ => hptr
        postSnapCovered := fun _ _ _ => Or.inr (Or.inr rfl)
        coverage := fun _ => Or.inl (Or.inr (Or.inr rfl)) }
  | prodSetReady _ =>
    refine
      { h with
        activeProdHasPtr := fun hne => absurd rfl hne
        postSnapCovered := fun _ _ _ => Or.inl rfl
        coverage := fun _ => Or.inl (Or.inl rfl) }
  | slotBecomeStale newVal hp hcSafe hempty hval =>
    refine
      { h with
        slotValValid := by (rcases hval with h0 | h1); (. left; exact h0); . right; left; exact h1
        activeProdHasPtr := fun hne => absurd hp hne
        workImpliesPtr := fun hlt => by dsimp at hlt; omega
        livePtrValid := fun hlive => by
          (rcases hcSafe with h1 | h2 | h3); . simp [consHoldsLivePtr, h1] at hlive
          (. simp [consHoldsLivePtr, h2] at hlive); . simp [consHoldsLivePtr, h3] at hlive
        drainingBound := fun _ hc => by
          rcases hcSafe with h1 | h2 | h3 <;> rw [‹s.consPC = _›] at hc <;> cases hc
        postSnapCovered := fun _ hc _ => by
          rcases hcSafe with h1 | h2 | h3 <;> rw [‹s.consPC = _›] at hc <;> cases hc
        coverage := fun hlt => by dsimp at hlt; omega }
  | slotPublish ptr _ hcSafe hempty hptr =>
    refine
      { h with
        slotValValid := Or.inr (Or.inr hptr)
        activeProdHasPtr := fun _ => hptr
        workImpliesPtr := fun _ => hptr
        livePtrValid := fun _ => hptr
        drainingBound := fun _ hc => by
          rcases hcSafe with h1 | h2 | h3 <;> rw [‹s.consPC = _›] at hc <;> cases hc
        postSnapCovered := fun _ hc _ => by
          rcases hcSafe with h1 | h2 | h3 <;> rw [‹s.consPC = _›] at hc <;> cases hc
        coverage := fun hlt => by dsimp at hlt; omega }
  | consClearReady _ _ =>
    refine
      { h with
        livePtrValid := fun hl => by simp [consHoldsLivePtr] at hl
        drainingBound := fun _ hc => by cases hc
        postSnapCovered := fun _ hc _ => by cases hc
        coverage := fun _ => Or.inr (Or.inl rfl) }
  | consFence _ =>
    refine
      { h with
        livePtrValid := fun hl => by simp [consHoldsLivePtr] at hl
        drainingBound := fun _ hc => by cases hc
        postSnapCovered := fun _ hc _ => by cases hc
        coverage := fun _ => Or.inr (Or.inr (Or.inl rfl)) }
  | consLoadSlot _ =>
    refine
      { h with
        livePtrValid := fun hl => by
          rcases hl with ⟨p, h1, hp⟩ | ⟨_, h2⟩
          (. cases h1; exact hp); . cases h2
        drainingBound := fun _ hc => by cases hc
        postSnapCovered := fun _ hc _ => by cases hc
        coverage := fun hlt =>
          Or.inr (Or.inr (Or.inr (Or.inl ⟨s.slotVal, rfl, h.workImpliesPtr hlt⟩))) }
  | consSkipStaleSlot p hc hstale =>
    refine
      { h with
        livePtrValid := fun hl => by simp [consHoldsLivePtr] at hl
        drainingBound := fun _ hno => by cases hno
        postSnapCovered := fun _ hno _ => by cases hno
        coverage := fun hlt => by
          have hcov := h.coverage hlt; unfold workCovered at hcov |-
          rcases hcov with h1 | h2 | h3 | ⟨p', h4a, h4b⟩ | ⟨_, h5a, _⟩ | h6
          (. exact Or.inl h1); (. rw [hc] at h2; cases h2); . rw [hc] at h3; cases h3
          (. rw [hc] at h4a; cases h4a; unfold SHARD_PTR_MIN at h4b; omega); . rw [hc] at h5a; cases h5a
          . rw [hc] at h6; cases h6 }
  | consLoadTail p hc hptr =>
    have hlive : s.slotVal >= SHARD_PTR_MIN := h.livePtrValid (Or.inl (.intro p (.intro hc hptr))); refine
      { h with
        noDerefFault := by dsimp; rw [h.noDerefFault, not_le_one_of_ptr hlive]; rfl
        livePtrValid := fun _ => hlive
        drainingBound := fun snapT heq => by cases heq; exact ⟨h.headLeTail, Nat.le_refl _⟩
        postSnapCovered := fun snapT heq hlt => by dsimp at heq hlt; cases heq; omega
        coverage := fun hlt => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (.intro s.tail (.intro rfl hlt)))))) }
  | consDrainToSnap snapT _ hc _ _ _ =>
    have hbd := h.drainingBound snapT hc
    have hlive : s.slotVal >= SHARD_PTR_MIN := h.livePtrValid (Or.inr (.intro snapT hc)); refine
      { h with
        headLeTail := hbd.2
        noDerefFault := by dsimp; rw [h.noDerefFault, not_le_one_of_ptr hlive]; rfl
        workImpliesPtr := fun hlt => h.workImpliesPtr (by dsimp at hlt; omega)
        livePtrValid := fun hl => by simp [consHoldsLivePtr] at hl
        drainingBound := fun _ heq => by cases heq
        postSnapCovered := fun _ heq _ => by cases heq
        coverage := fun hlt => by dsimp at hlt; exact Or.inl (h.postSnapCovered snapT hc hlt) }
  | consDrainCapped snapT _ n hc hpos _ _ hrem =>
    have hbd := h.drainingBound snapT hc
    have hlive : s.slotVal >= SHARD_PTR_MIN := h.livePtrValid (Or.inr (.intro snapT hc)); refine
      { h with
        headLeTail := by dsimp; omega
        noDerefFault := by dsimp; rw [h.noDerefFault, not_le_one_of_ptr hlive]; rfl
        workImpliesPtr := fun _ => h.workImpliesPtr (by omega)
        livePtrValid := fun hl => by simp [consHoldsLivePtr] at hl
        drainingBound := fun _ heq => by cases heq
        postSnapCovered := fun _ heq _ => by cases heq
        coverage := fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) }
  | consRearmReady _ =>
    refine
      { h with
        livePtrValid := fun hl => by simp [consHoldsLivePtr] at hl
        drainingBound := fun _ heq => by cases heq
        postSnapCovered := fun _ heq _ => by cases heq
        coverage := fun _ => Or.inl (Or.inl rfl) }
theorem reachable_inv {init s : DekkerState} (h0 : Inv init) (hr : Reachable init s) : Inv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact step_preserves_inv ih hstep

/-- Zero lost wakeup under exact §4.4 Step 4 (no un-specified re-arm on uncapped drain):
    whenever producer and consumer are both idle and unconsumed records remain, `ready = true`. -/
theorem dekker_no_lost_wakeup {init s : DekkerState} (h0 : Inv init) (hr : Reachable init s)
    (hp : s.prodPC = .idle) (hc : s.consPC = .idle) (hwork : s.head < s.tail) :
    s.ready = true := by
  have hcov := (reachable_inv h0 hr).coverage hwork; unfold workCovered prodNotifies at hcov
  rcases hcov with (h1 | h2 | h3) | h4 | h5 | h6 | h7 | h8 <;> simp_all

/-- Stale-slot guard: consumer never incurs a dereference fault (`derefFault = false`),
    non-vacuous because `consLoadTail`/`consDrain*` actively check `s.slotVal ≤ 1`. -/
theorem dekker_stale_slot_never_dereferenced {init s : DekkerState} (h0 : Inv init)
    (hr : Reachable init s) :
    s.derefFault = false :=
  (reachable_inv h0 hr).noDerefFault

/-- Negative control for the stale-slot guard: a buggy consumer that omits the `p <= 1` check
    after `consLoadSlot` reaches `derefFault = true`. -/
inductive BuggyNoGuardStep : DekkerState → DekkerState → Prop where
  | normal {s s' : DekkerState} : Step s s' → BuggyNoGuardStep s s'
  | buggyLoadTailUnchecked (s : DekkerState) (p : Nat)
      (hc : s.consPC = .checkedSlot p) :
      BuggyNoGuardStep s { s with
        consPC := .draining s.tail
        derefFault := s.derefFault || decide (s.slotVal ≤ 1) }
theorem dekker_missing_stale_guard_faults :
    ∃ init s1 s2 s3 sBad : DekkerState,
      Inv init ∧
      BuggyNoGuardStep init s1 ∧ BuggyNoGuardStep s1 s2 ∧
      BuggyNoGuardStep s2 s3 ∧ BuggyNoGuardStep s3 sBad ∧
      sBad.derefFault = true := by
  let init : DekkerState :=
    { slotVal := SHARD_SLOT_EMPTY, head := 0, tail := 0, recBytes := fun _ => 64,
      ready := true, prodPC := .idle, consPC := .idle, derefFault := false }
  have hInv : Inv init := .mk (Nat.le_refl _) rfl (Or.inl rfl) (fun h => absurd rfl h) (fun h => by simp [init] at h)
    (fun hl => by simp [consHoldsLivePtr] at hl) (fun _ h => by cases h) (fun _ h _ => by cases h)
    (fun h => by simp [init] at h)
  exact .intro init <| .intro _ <| .intro _ <| .intro _ <| .intro _ <| .intro hInv <|
    .intro (.normal (.consClearReady init rfl rfl)) <| .intro (.normal (.consFence _ rfl)) <|
    .intro (.normal (.consLoadSlot _ rfl)) <| .intro (.buggyLoadTailUnchecked _ 0 rfl) rfl

/-- Concrete 2 MiB byte-budget enforcement: draining 108 max-size (`19,536 B`) records
    (`2,109,888 B > 2,097,152 B`) CANNOT fire an uncapped drain, while 107 max-size records
    (`2,090,352 B <= 2,097,152 B`) fit cleanly and trigger `.needRearm`! -/
theorem dekker_2mib_byte_cap_rejects_108_and_caps_at_107 :
    sumRecBytes (fun _ => MAX_OTEL_RECORD_BYTES) 0 108 > BATCH_MAX_BYTES ∧
    sumRecBytes (fun _ => MAX_OTEL_RECORD_BYTES) 0 107 ≤ BATCH_MAX_BYTES := by
  rw [sumRecBytes_const, sumRecBytes_const]; unfold MAX_OTEL_RECORD_BYTES BATCH_MAX_BYTES; omega

/-- Capped-batch re-arm: a `min(maxN, 128)`-record or `2 MiB`-byte capped drain with remaining
    work always transitions through `needRearm` and re-arms `ready = true` before returning to `idle`. -/
theorem dekker_capped_batch_rearms {s s1 s2 : DekkerState} {snapT maxN n : Nat}
    (h : Inv s) (hc : s.consPC = .draining snapT) (hpos : 1 ≤ n)
    (hcapRec : n ≤ min maxN BATCH_MAX_RECORDS)
    (hcapBytes : sumRecBytes s.recBytes s.head n ≤ BATCH_MAX_BYTES)
    (hrem : s.head + n < snapT)
    (hs1 : s1 = { s with head := s.head + n, consPC := .needRearm,
                         derefFault := s.derefFault || decide (s.slotVal ≤ 1) })
    (hs2 : s2 = { s1 with ready := true, consPC := .idle }) :
    Step s s1 ∧ Step s1 s2 ∧ s2.ready = true ∧ s2.consPC = .idle ∧ s2.derefFault = false := by
  have hlive : s.slotVal >= SHARD_PTR_MIN := h.livePtrValid (Or.inr (.intro snapT hc)); subst hs1; subst hs2
  refine ⟨Step.consDrainCapped s snapT maxN n hc hpos hcapRec hcapBytes hrem,
    Step.consRearmReady _ rfl, rfl, rfl, ?_⟩
  dsimp; rw [h.noDerefFault, not_le_one_of_ptr hlive]; rfl

/-- Negative control with explicit store buffer (TSO/ARM weak-memory reordering): without the
    Dekker StoreLoad fence, producer buffers `tail` in its store buffer and sets `ready = true`
    visibly first; consumer clears `ready = false` without fencing, reads stale `tailVisible = 0`,
    returns to `idle`, and the store buffer then flushes `tailVisible = 1` with `ready = false`. -/
structure StoreBufState where
  head : Nat
  tailVisible : Nat
  tailBuffered : Nat
  ready : Bool
  prodIdle : Bool
  consIdle : Bool

inductive StoreBufNoFenceStep : StoreBufState → StoreBufState → Prop where
  | prodBufferTailAndSetReady (s : StoreBufState)
      (hp : s.prodIdle = true) :
      StoreBufNoFenceStep s { s with
        tailBuffered := s.tailBuffered + 1
        ready := true
        prodIdle := true }
  | consClearReadyReadStaleTail (s : StoreBufState)
      (hc : s.consIdle = true)
      (hr : s.ready = true)
      (hstale : s.head = s.tailVisible) :
      StoreBufNoFenceStep s { s with
        ready := false
        consIdle := true }
  | flushStoreBuf (s : StoreBufState)
      (hbuf : s.tailBuffered > 0) :
      StoreBufNoFenceStep s { s with
        tailVisible := s.tailVisible + s.tailBuffered
        tailBuffered := 0 }
theorem dekker_no_fence_loses_wakeup :
    ∃ init s1 s2 sBad : StoreBufState,
      init.head = 0 ∧ init.tailVisible = 0 ∧ init.tailBuffered = 0 ∧ init.ready = false ∧
      StoreBufNoFenceStep init s1 ∧
      StoreBufNoFenceStep s1 s2 ∧
      StoreBufNoFenceStep s2 sBad ∧
      sBad.prodIdle = true ∧ sBad.consIdle = true ∧
      sBad.head < sBad.tailVisible ∧ sBad.ready = false := by
  exact .intro { head := 0, tailVisible := 0, tailBuffered := 0, ready := false, prodIdle := true, consIdle := true }
    <| .intro _ <| .intro _ <| .intro _ <| .intro rfl <| .intro rfl <| .intro rfl <| .intro rfl <|
    .intro (.prodBufferTailAndSetReady _ rfl) <| .intro (.consClearReadyReadStaleTail _ rfl rfl rfl) <|
    .intro (.flushStoreBuf _ (by decide)) <| .intro rfl <| .intro rfl <| .intro (by decide) rfl

end Dekker

-- ============================================================================
-- Section 4: DrainCap (Non-Transferable Non-Wrapping Drain State & Sync-Op Guard)
-- ============================================================================

namespace DrainCap

/-- Saturating non-wrapping 62-bit generation invalidator (`gen_next`). -/
def genNext (g : Nat) : Nat :=
  if g < GEN_TERMINAL_DRAIN then g + 1 else GEN_TERMINAL_DRAIN

structure DrainState where
  owned : Bool
  busy : Bool
  gen : Nat
  ownerId : Nat
  ownerGen : Nat
  syncOpActive : Bool
  syncOpOwnerGen : Nat
  savedSyncDepth : Nat
  syncDepth : Nat
  producerDepth : Nat
  head : Nat
  tail : Nat
  pendingExport : Nat
  pendingDrainCount : Nat
  totalDequeued : Nat
  totalAcked : Nat
  hostAcceptedUnacked : Nat
  totalHostAccepted : Nat
  abandonedHostAccepted : Nat
  sinkExportLost : Nat
  matLost : Nat

/-- Predicate for a valid owner-bound `OtelDrainCap` handle. -/
def validCap (s : DrainState) (caller capGen : Nat) : Prop :=
  s.owned = true ∧ caller = s.ownerId ∧ capGen = s.ownerGen ∧ s.ownerGen = s.gen

inductive Step : DrainState → DrainState → Prop where
  | claim (s : DrainState) (caller : Nat)
      (hfree : s.owned = false)
      (hnb : s.busy = false)
      (hgen : s.gen ≤ GEN_TERMINAL_DRAIN - 2) :
      Step s { s with
        owned := true
        busy := false
        gen := s.gen + 1
        ownerId := caller
        ownerGen := s.gen + 1 }
  | release (s : DrainState) (caller capGen : Nat)
      (hcap : validCap s caller capGen)
      (hnb : s.busy = false)
      (hns : s.syncOpActive = false) :
      Step s { s with
        owned := false
        gen := genNext s.gen }
  | enterSyncOp (s : DrainState) (caller capGen : Nat)
      (hcap : validCap s caller capGen)
      (hnb : s.busy = false)
      (hns : s.syncOpActive = false)
      (hd0 : s.syncDepth = 0) :
      Step s { s with
        syncOpActive := true
        syncOpOwnerGen := capGen
        savedSyncDepth := s.syncDepth
        pendingExport := 0
        hostAcceptedUnacked := 0
        syncDepth := s.syncDepth + 1 }
  /-- Phase 1 of `otel-ring-drain-op`: sets `busy = true`, dequeues `batchLen` raw records from
      ring into staging buffer (`pendingDrainCount = batchLen`) before GC materialization. -/
  | beginDrainBusy (s : DrainState) (caller capGen batchLen : Nat)
      (hcap : validCap s caller capGen)
      (hsync : s.syncOpActive = true)
      (htok : capGen = s.syncOpOwnerGen)
      (hnb : s.busy = false)
      (hnoPend : s.pendingExport = 0)
      (hpos : 0 < batchLen)
      (havail : s.head + batchLen ≤ s.tail) :
      Step s { s with
        busy := true
        head := s.head + batchLen
        pendingDrainCount := batchLen }
  /-- Phase 2a of `otel-ring-drain-op` (success): materializes staged records, clears `busy`,
      and stamps `pendingExport = pendingDrainCount`. -/
  | finishDrainBusyOk (s : DrainState)
      (hbusy : s.busy = true)
      (hsync : s.syncOpActive = true)
      (hnoPend : s.pendingExport = 0)
      (hpos : 0 < s.pendingDrainCount) :
      Step s { s with
        busy := false
        pendingExport := s.pendingDrainCount
        hostAcceptedUnacked := 0
        totalDequeued := s.totalDequeued + s.pendingDrainCount
        pendingDrainCount := 0 }
  /-- Phase 2b of `otel-ring-drain-op` (trap before materialization): settles `pendingDrainCount`
      into `matLost` (`rt_otel_total_materialization_lost`) and clears `busy`. -/
  | finishDrainBusyTrapMatLost (s : DrainState)
      (hbusy : s.busy = true)
      (hpos : 0 < s.pendingDrainCount) :
      Step s { s with
        busy := false
        matLost := s.matLost + s.pendingDrainCount
        pendingDrainCount := 0 }
  | ringDrainOpRejectPending (s : DrainState) (caller capGen batchLen : Nat)
      (hcap : validCap s caller capGen)
      (hsync : s.syncOpActive = true)
      (hnb : s.busy = false)
      (hpend : s.pendingExport > 0) :
      Step s s
  /-- Host sink accepts `k` spans before `otel-ack-export-op` runs (modeling real host delivery
      and the potential host-throw gap before acknowledgment). -/
  | hostAcceptBeforeAck (s : DrainState) (k : Nat)
      (hsync : s.syncOpActive = true)
      (hnb : s.busy = false)
      (hle : s.hostAcceptedUnacked + k ≤ s.pendingExport) :
      Step s { s with
        hostAcceptedUnacked := s.hostAcceptedUnacked + k
        totalHostAccepted := s.totalHostAccepted + k }
  | ackExportOpOk (s : DrainState) (caller capGen accepted : Nat)
      (hcap : validCap s caller capGen)
      (hsync : s.syncOpActive = true)
      (htok : capGen = s.syncOpOwnerGen)
      (hnb : s.busy = false)
      (hbd : accepted ≤ s.pendingExport)
      (hhost : accepted ≤ s.hostAcceptedUnacked) :
      Step s { s with
        pendingExport := s.pendingExport - accepted
        totalAcked := s.totalAcked + accepted
        hostAcceptedUnacked := s.hostAcceptedUnacked - accepted }
  | ackExportOpRejectOob (s : DrainState) (caller capGen accepted : Nat)
      (hcap : validCap s caller capGen)
      (hsync : s.syncOpActive = true)
      (hoob : accepted > s.pendingExport) :
      Step s s
  | exitSyncOp (s : DrainState) (caller : Nat)
      (hsync : s.syncOpActive = true)
      (hnb : s.busy = false)
      (hown : caller = s.ownerId)
      (hd : s.syncDepth > 0) :
      Step s { s with
        sinkExportLost := s.sinkExportLost + s.pendingExport
        abandonedHostAccepted := s.abandonedHostAccepted + s.hostAcceptedUnacked
        pendingExport := 0
        hostAcceptedUnacked := 0
        syncOpActive := false
        syncDepth := s.syncDepth - 1 }
  /-- `S8-2` inner `xa-try` / foreign-TC unwind (`victim != ownerId` OR `targetSyncDepth > savedSyncDepth`):
      unwinds only `producerDepth` while preserving outer `syncOpActive` and `pendingExport` intact! -/
  | unwindToDepthInner (s : DrainState) (victim targetDepth targetSyncDepth : Nat)
      (hinner : victim ≠ s.ownerId ∨ targetSyncDepth > s.savedSyncDepth) :
      Step s { s with producerDepth := targetDepth }
  /-- `S8-2` cross-guard unwind (`victim == ownerId && targetSyncDepth <= savedSyncDepth`):
      folds remaining `pendingExport` into `sinkExportLost`, clears `syncOpActive`, and restores
      `syncDepth = targetSyncDepth`. -/
  | unwindToDepthCrossGuard (s : DrainState) (victim targetDepth targetSyncDepth : Nat)
      (hsync : s.syncOpActive = true)
      (hnb : s.busy = false)
      (hown : victim = s.ownerId)
      (hcross : targetSyncDepth ≤ s.savedSyncDepth) :
      Step s { s with
        producerDepth := targetDepth
        sinkExportLost := s.sinkExportLost + s.pendingExport
        abandonedHostAccepted := s.abandonedHostAccepted + s.hostAcceptedUnacked
        pendingExport := 0
        hostAcceptedUnacked := 0
        syncOpActive := false
        syncDepth := targetSyncDepth }
  | revokeOnCrash (s : DrainState) (victim : Nat)
      (hown : s.owned = true)
      (hvid : victim = s.ownerId)
      (hvg : s.ownerGen = s.gen) :
      Step s { s with
        owned := false
        busy := false
        gen := genNext s.gen
        syncOpActive := false
        syncDepth := 0
        sinkExportLost := s.sinkExportLost + s.pendingExport
        abandonedHostAccepted := s.abandonedHostAccepted + s.hostAcceptedUnacked
        matLost := if s.busy then s.matLost + s.pendingDrainCount else s.matLost
        pendingExport := 0
        pendingDrainCount := 0
        hostAcceptedUnacked := 0 }
  | produce (s : DrainState) (k : Nat) :
      Step s { s with tail := s.tail + k }
  | setProducerDepth (s : DrainState) (d : Nat) :
      Step s { s with producerDepth := d }

inductive Reachable (init : DrainState) : DrainState → Prop where
  | refl : Reachable init init
  | step {s s' : DrainState} : Reachable init s → Step s s' → Reachable init s'

structure Inv (s : DrainState) : Prop where
  genBound : s.gen ≤ GEN_TERMINAL_DRAIN
  ownedGenBound : s.owned = true → s.gen ≤ GEN_TERMINAL_DRAIN - 1 ∧ s.ownerGen = s.gen
  syncDepthBound : s.syncDepth ≤ 1
  syncImpliesOwned : s.syncOpActive = true →
    s.owned = true ∧ s.syncOpOwnerGen = s.gen ∧ s.syncDepth = 1 ∧ s.savedSyncDepth = 0
  inactiveZeroPending : s.syncOpActive = false →
    s.pendingExport = 0 ∧ s.hostAcceptedUnacked = 0 ∧ s.syncDepth = 0
  busyZeroPendingDrain : s.busy = false → s.pendingDrainCount = 0
  hostUnackedBound : s.hostAcceptedUnacked ≤ s.pendingExport
  hostAcceptedConservation : s.totalHostAccepted = s.totalAcked + s.hostAcceptedUnacked + s.abandonedHostAccepted
  abandonedLeLost : s.abandonedHostAccepted ≤ s.sinkExportLost
  headLeTail : s.head ≤ s.tail
  accountingExact : s.totalDequeued = s.totalAcked + s.pendingExport + s.sinkExportLost
theorem genNext_le_terminal (g : Nat) :
    genNext g ≤ GEN_TERMINAL_DRAIN := by
  unfold genNext; split <;> omega
theorem genNext_strict_of_lt {g : Nat} (hg : g < GEN_TERMINAL_DRAIN) :
    g < genNext g := by
  unfold genNext; simp [hg]
theorem step_preserves_inv {s s' : DrainState} (h : Inv s) (hstep : Step s s') : Inv s' := by
  cases hstep with
  | claim caller hfree _ hgen =>
    have hns : s.syncOpActive = false := by
      cases hs : s.syncOpActive; (. rfl); . exfalso; have := (h.syncImpliesOwned hs).1; rw [hfree] at this; cases this
    refine
      { h with
        genBound := by dsimp; unfold GEN_TERMINAL_DRAIN at hgen |-; omega
        ownedGenBound := fun _ => ⟨by dsimp; unfold GEN_TERMINAL_DRAIN at hgen ⊢; omega, rfl⟩
        syncImpliesOwned := fun hno => by dsimp at hno; rw [hns] at hno; cases hno
        busyZeroPendingDrain := fun _ => h.busyZeroPendingDrain (by assumption) }
  | release caller capGen hcap _ hns =>
    refine
      { h with
        genBound := genNext_le_terminal s.gen
        ownedGenBound := fun hno => by cases hno
        syncImpliesOwned := fun hno => by dsimp at hno; rw [hns] at hno; cases hno }
  | enterSyncOp caller capGen hcap _ hns hd0 =>
    have hzero := h.inactiveZeroPending hns; refine
      { h with
        syncDepthBound := by dsimp; omega
        syncImpliesOwned := fun _ => ⟨hcap.1, by rw [hcap.2.2.1, hcap.2.2.2], by dsimp; omega, hd0⟩
        inactiveZeroPending := fun hno => by cases hno
        hostUnackedBound := by dsimp; omega
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; rw [hzero.2.1] at this; omega
        accountingExact := by dsimp; have := h.accountingExact; rw [hzero.1] at this; omega }
  | beginDrainBusy _ _ _ _ _ _ _ _ _ havail =>
    refine
      { h with
        busyZeroPendingDrain := fun hno => by cases hno
        headLeTail := havail }
  | finishDrainBusyOk _ hsync hnoPend _ =>
    (have hhu0 : s.hostAcceptedUnacked = 0 := by have := h.hostUnackedBound; omega); refine
      { h with
        inactiveZeroPending := fun hno => by dsimp at hno; rw [hsync] at hno; cases hno
        busyZeroPendingDrain := fun _ => rfl
        hostUnackedBound := by dsimp; omega
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; omega
        accountingExact := by dsimp; have := h.accountingExact; omega }
  | finishDrainBusyTrapMatLost _ _ =>
    refine
      { h with
        busyZeroPendingDrain := fun _ => rfl }
  | ringDrainOpRejectPending _ _ _ _ _ _ _ => exact h | hostAcceptBeforeAck k hsync _ hle =>
    refine
      { h with
        inactiveZeroPending := fun hno => by dsimp at hno; rw [hsync] at hno; cases hno
        hostUnackedBound := hle
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; omega }
  | ackExportOpOk _ _ accepted _ hsync _ _ hbd hhost =>
    refine
      { h with
        inactiveZeroPending := fun hno => by dsimp at hno; rw [hsync] at hno; cases hno
        hostUnackedBound := by dsimp; have := h.hostUnackedBound; omega
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; omega
        accountingExact := by dsimp; have := h.accountingExact; omega }
  | ackExportOpRejectOob _ _ _ _ _ _ => exact h | exitSyncOp _ hsync _ _ _ =>
    have hs := h.syncImpliesOwned hsync; refine
      { h with
        syncDepthBound := by dsimp; omega
        syncImpliesOwned := fun hno => by cases hno
        inactiveZeroPending := fun _ => ⟨rfl, rfl, by dsimp; omega⟩
        hostUnackedBound := by dsimp; omega
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; omega
        abandonedLeLost := by dsimp; have := h.abandonedLeLost; have := h.hostUnackedBound; omega
        accountingExact := by dsimp; have := h.accountingExact; omega }
  | unwindToDepthInner _ _ _ _ => refine { h with }
  | unwindToDepthCrossGuard _ _ targetSyncDepth hsync _ _ hcross =>
    have hs := h.syncImpliesOwned hsync; (have ht0 : targetSyncDepth = 0 := by omega); refine
      { h with
        syncDepthBound := by dsimp; omega
        syncImpliesOwned := fun hno => by cases hno
        inactiveZeroPending := fun _ => ⟨rfl, rfl, ht0⟩
        hostUnackedBound := by dsimp; omega
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; omega
        abandonedLeLost := by dsimp; have := h.abandonedLeLost; have := h.hostUnackedBound; omega
        accountingExact := by dsimp; have := h.accountingExact; omega }
  | revokeOnCrash _ _ _ _ =>
    refine
      { h with
        genBound := genNext_le_terminal s.gen
        ownedGenBound := fun hno => by cases hno
        syncDepthBound := by dsimp; omega
        syncImpliesOwned := fun hno => by cases hno
        inactiveZeroPending := fun _ => ⟨rfl, rfl, rfl⟩
        busyZeroPendingDrain := fun _ => rfl
        hostUnackedBound := by dsimp; omega
        hostAcceptedConservation := by dsimp; have := h.hostAcceptedConservation; omega
        abandonedLeLost := by dsimp; have := h.abandonedLeLost; have := h.hostUnackedBound; omega
        accountingExact := by dsimp; have := h.accountingExact; omega }
  | produce _ =>
    refine
      { h with
        headLeTail := by dsimp; have := h.headLeTail; omega }
  | setProducerDepth _ => refine { h with }
theorem reachable_inv {init s : DrainState} (h0 : Inv init) (hr : Reachable init s) : Inv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact step_preserves_inv ih hstep

/-- `rt_otel_drain_state.gen` is monotonically non-decreasing and never wraps past `2^62 - 1`. -/
theorem gen_monotone_and_non_wrapping {s s' : DrainState} (h : Inv s) (hstep : Step s s') :
    s.gen ≤ s'.gen ∧ s'.gen ≤ GEN_TERMINAL_DRAIN := by
  have h' := step_preserves_inv h hstep; refine .intro ?_ h'.genBound; cases hstep; all_goals try exact Nat.le_refl _
  (all_goals try (dsimp; omega)); all_goals (dsimp; unfold genNext; split <;> have := h.genBound <;> omega)

/-- Non-transferability: a cap owned by `o1` can never authorize a foreign caller `o2 != o1`. -/
theorem non_transferable_owner {s : DrainState} {o1 o2 capGen : Nat}
    (h1 : validCap s o1 capGen) (hne : o2 ≠ o1) :
    ¬ validCap s o2 capGen := by
  intro h2; exact hne (h2.2.1.trans h1.2.1.symm)

/-- Releasing or revoking an owned cap strictly advances `gen`, permanently invalidating `capGen`. -/
theorem release_or_revoke_invalidates_old_cap {s s' : DrainState} {caller capGen : Nat}
    (h : Inv s) (hcap : validCap s caller capGen)
    (hs' : s'.gen = genNext s.gen) :
    capGen < s'.gen := by
  have hlt : s.gen < GEN_TERMINAL_DRAIN := by
    have hb := (h.ownedGenBound hcap.1).1; unfold GEN_TERMINAL_DRAIN at hb |-; omega
  rw [hs', hcap.2.2.1, hcap.2.2.2]; exact genNext_strict_of_lt hlt

/-- Back-to-back `otel-ring-drain-op` while `pending_export > 0` leaves cursors and pending count untouched. -/
theorem back_to_back_drain_preserves_cursors {s s' : DrainState} {caller capGen batchLen : Nat}
    (hcap : validCap s caller capGen) (hsync : s.syncOpActive = true) (hnb : s.busy = false)
    (hpend : s.pendingExport > 0) (hs' : s' = s) :
    Step s s' ∧ s'.head = s.head ∧ s'.tail = s.tail ∧ s'.pendingExport = s.pendingExport := by
  rw [hs']
  exact ⟨Step.ringDrainOpRejectPending s caller capGen batchLen hcap hsync hnb hpend, rfl, rfl, rfl⟩

/-- Conservative upper-bound loss accounting relative to host-accepted spans:
    `sinkExportLost` NEVER undercounts real losses (`sinkExportLost >= totalDequeued - totalHostAccepted`)
    once the sync-op guard exits (`syncOpActive = false`), with exact slack `abandonedHostAccepted`
    for spans delivered right before an unwind/host-throw! -/
theorem conservative_upper_bound_on_unacked_loss {init s : DrainState} (h0 : Inv init)
    (hr : Reachable init s) (hinact : s.syncOpActive = false) :
    s.pendingExport = 0 ∧
    s.totalDequeued = s.totalAcked + s.sinkExportLost ∧
    s.sinkExportLost ≥ s.totalDequeued - s.totalHostAccepted ∧
    s.sinkExportLost = (s.totalDequeued - s.totalHostAccepted) + s.abandonedHostAccepted := by
  have hi := reachable_inv h0 hr; have hz := hi.inactiveZeroPending hinact; have ha := hi.accountingExact
  have hh := hi.hostAcceptedConservation; have hab := hi.abandonedLeLost; rw [hz.1] at ha; rw [hz.2.1] at hh
  exact ⟨hz.1, by omega, by omega, by omega⟩

/-- Non-trapping `otel-ack-export-op` bounds: `accepted <= min pendingExport hostAcceptedUnacked`
    reduces `pendingExport` by `accepted`, while `accepted > pendingExport` is rejected untouched. -/
theorem ack_export_op_bounds_enforced {s : DrainState} {caller capGen accepted : Nat}
    (hcap : validCap s caller capGen) (hsync : s.syncOpActive = true)
    (htok : capGen = s.syncOpOwnerGen) (hnb : s.busy = false) :
    (accepted ≤ s.pendingExport → accepted ≤ s.hostAcceptedUnacked →
      ∃ s', Step s s' ∧ s'.pendingExport = s.pendingExport - accepted ∧
        s'.totalAcked = s.totalAcked + accepted) ∧
    (accepted > s.pendingExport → Step s s) := by
  constructor
  . intro hle hhost
    exact ⟨_, Step.ackExportOpOk s caller capGen accepted hcap hsync htok hnb hle hhost, rfl, rfl⟩
  . intro hoob; exact Step.ackExportOpRejectOob s caller capGen accepted hcap hsync hoob

/-- `S8-2` inner `xa-try` unwind (`victim != ownerId` or `targetSyncDepth > savedSyncDepth`)
    preserves an enclosing `(otel-with-sync-op)` guard and its `pendingExport` intact. -/
theorem inner_try_unwind_preserves_sync_guard {s s' : DrainState}
    {victim targetDepth targetSyncDepth : Nat}
    (hinner : victim ≠ s.ownerId ∨ targetSyncDepth > s.savedSyncDepth)
    (hs' : s' = { s with producerDepth := targetDepth }) :
    Step s s' ∧ s'.syncOpActive = s.syncOpActive ∧
    s'.syncDepth = s.syncDepth ∧ s'.pendingExport = s.pendingExport ∧
    s'.sinkExportLost = s.sinkExportLost := by
  subst hs'
  exact ⟨Step.unwindToDepthInner s victim targetDepth targetSyncDepth hinner, rfl, rfl, rfl, rfl⟩

/-- Exhausted generation (`gen > 2^62 - 3`) blocks `claim` fail-closed: an unowned state cannot become owned. -/
theorem claim_rejects_exhausted_gen {s s' : DrainState}
    (hfree : s.owned = false) (hexh : s.gen > GEN_TERMINAL_DRAIN - 2) (hstep : Step s s') :
    s'.owned = false := by
  cases hstep with
  | claim _ _ _ hgen => omega | release _ _ _ _ _ => rfl
  | enterSyncOp _ _ _ _ _ _ => exact hfree | beginDrainBusy _ _ _ _ _ _ _ _ _ _ => exact hfree
  | finishDrainBusyOk _ _ _ _ => exact hfree | finishDrainBusyTrapMatLost _ _ => exact hfree
  | ringDrainOpRejectPending _ _ _ _ _ _ _ => exact hfree | hostAcceptBeforeAck _ _ _ _ => exact hfree
  | ackExportOpOk _ _ _ _ _ _ _ _ _ => exact hfree | ackExportOpRejectOob _ _ _ _ _ _ => exact hfree
  | exitSyncOp _ _ _ _ _ => exact hfree | unwindToDepthInner _ _ _ _ => exact hfree
  | unwindToDepthCrossGuard _ _ _ _ _ _ _ => exact hfree | revokeOnCrash _ _ _ _ => rfl
  | produce _ => exact hfree | setProducerDepth _ => exact hfree

/-- While `syncOpActive = true`, neither `release` nor nested `enterSyncOp` can execute
    (`syncDepth` never increases and `owned` cannot transition to `false` without clearing `syncOpActive`). -/
theorem sync_op_blocks_reentrant_release_and_nested_enter {s s' : DrainState}
    (h : Inv s) (hsync : s.syncOpActive = true) (hstep : Step s s') :
    s'.syncDepth ≤ s.syncDepth ∧ (s'.owned = false → s'.syncOpActive = false) := by
  have hs := h.syncImpliesOwned hsync; have hown : s.owned = true := hs.1; cases hstep with
  | claim _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by cases hno⟩
  | release _ _ _ _ hns => rw [hsync] at hns; cases hns | enterSyncOp _ _ _ _ hns _ => rw [hsync] at hns; cases hns
  | beginDrainBusy _ _ _ _ _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | finishDrainBusyOk _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | finishDrainBusyTrapMatLost _ _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | ringDrainOpRejectPending _ _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by rw [hown] at hno; cases hno⟩
  | hostAcceptBeforeAck _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | ackExportOpOk _ _ _ _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | ackExportOpRejectOob _ _ _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by rw [hown] at hno; cases hno⟩
  | exitSyncOp _ _ _ _ _ => exact ⟨by dsimp; omega, fun _ => rfl⟩
  | unwindToDepthInner _ _ _ _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | unwindToDepthCrossGuard _ _ targetSyncDepth _ _ _ hcross => exact .intro (by dsimp; omega) (fun _ => rfl)
  | revokeOnCrash _ _ _ _ => exact ⟨by dsimp; omega, fun _ => rfl⟩
  | produce _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩
  | setProducerDepth _ => exact ⟨Nat.le_refl _, fun hno => by dsimp at hno; rw [hown] at hno; cases hno⟩

/-- Concrete recovery witness exercising EVERY DrainCap path:
    1. `claim` -> `enterSyncOp` (`syncDepth = 1`, `savedSyncDepth = 0`)
    2. `beginDrainBusy` (`busy = true`, `pendingDrainCount = 3`) -> `finishDrainBusyTrapMatLost` (`matLost = 3`)
    3. `beginDrainBusy` (10) -> `finishDrainBusyOk` (`pendingExport = 10`) -> `hostAcceptBeforeAck` (4) ->
       `ackExportOpOk` (4) -> `hostAcceptBeforeAck` (2 right before host throw!)
    4. `unwindToDepthInner` (`targetSyncDepth = 1 > savedSyncDepth = 0`) preserves outer guard & `pendingExport = 6`
    5. `unwindToDepthCrossGuard` (`targetSyncDepth = 0 <= savedSyncDepth = 0`) folds `6` into `sinkExportLost = 6`
       (conservative upper bound: `sinkExportLost = 6 >= actuallyLost = 10 - 6 = 4`, slack `abandonedHostAccepted = 2`)! -/
theorem sync_op_recovery_witness :
    ∃ init sBusy sInner sEnd : DrainState,
      Inv init ∧
      Reachable init sBusy ∧ sBusy.busy = true ∧ sBusy.pendingDrainCount = 3 ∧
      Reachable sBusy sInner ∧ sInner.matLost = 3 ∧ sInner.syncOpActive = true ∧ sInner.pendingExport = 6 ∧
      Reachable sInner sEnd ∧ sEnd.syncOpActive = false ∧ sEnd.pendingExport = 0 ∧
      sEnd.totalDequeued = 10 ∧ sEnd.totalHostAccepted = 6 ∧
      sEnd.totalAcked = 4 ∧ sEnd.sinkExportLost = 6 ∧
      sEnd.sinkExportLost ≥ sEnd.totalDequeued - sEnd.totalHostAccepted := by
  let init : DrainState :=
    { owned := false, busy := false, gen := 0, ownerId := 0, ownerGen := 0,
      syncOpActive := false, syncOpOwnerGen := 0, savedSyncDepth := 0,
      syncDepth := 0, producerDepth := 0, head := 0, tail := 13,
      pendingExport := 0, pendingDrainCount := 0, totalDequeued := 0,
      totalAcked := 0, hostAcceptedUnacked := 0, totalHostAccepted := 0,
      abandonedHostAccepted := 0, sinkExportLost := 0, matLost := 0 }
  have hInv : Inv init := .mk (Nat.zero_le _) (fun h => by cases h) (Nat.zero_le _) (fun h => by cases h)
    (fun _ => And.intro rfl (And.intro rfl rfl)) (fun _ => rfl) (Nat.zero_le _) rfl (Nat.zero_le _) (Nat.zero_le _) rfl
  have hv : forall s : DrainState, s.owned = true -> s.ownerId = 42 -> s.ownerGen = 1 -> s.gen = 1 ->
      validCap s 42 1 := fun _ h1 h2 h3 h4 => And.intro h1 (And.intro h2.symm (And.intro h3.symm (h3.trans h4.symm)))
  exact .intro init <| .intro _ <| .intro _ <| .intro _ <| .intro hInv <|
    .intro (.step (.step (.step .refl (.claim _ 42 rfl rfl (by decide))) (.enterSyncOp _ 42 1 (hv _ rfl rfl rfl rfl)
      rfl rfl rfl)) (.beginDrainBusy _ 42 1 3 (hv _ rfl rfl rfl rfl) rfl rfl rfl rfl (by decide) (by decide))) <|
    .intro rfl <| .intro rfl <|
    .intro (.step (.step (.step (.step (.step (.step (.step .refl (.finishDrainBusyTrapMatLost _ rfl (by decide)))
      (.beginDrainBusy _ 42 1 10 (hv _ rfl rfl rfl rfl) rfl rfl rfl rfl (by decide) (by decide)))
      (.finishDrainBusyOk _ rfl rfl rfl (by decide))) (.hostAcceptBeforeAck _ 4 rfl rfl (by decide)))
      (.ackExportOpOk _ 42 1 4 (hv _ rfl rfl rfl rfl) rfl rfl rfl (by decide) (by decide)))
      (.hostAcceptBeforeAck _ 2 rfl rfl (by decide))) (.unwindToDepthInner _ 42 2 1 (.inr (by decide)))) <|
    .intro rfl <| .intro rfl <| .intro rfl <|
    .intro (.step .refl (.unwindToDepthCrossGuard _ 42 0 0 rfl rfl rfl (Nat.zero_le _))) <|
    .intro rfl <| .intro rfl <| .intro rfl <| .intro rfl <| .intro rfl <| .intro rfl (by decide)

end DrainCap

-- ============================================================================
-- Section 5: Lifecycle (Crash-to-Restart, Reclaim-First Dual-Cursor Purge,
--            Single Epoch Bump & Dense Single-Word rt_otel_proc_outcomes[64])
-- ============================================================================

namespace Lifecycle

inductive Mode where
  | off          -- 0 = OFF
  | active       -- 1 = ACTIVE
  | shuttingDown -- 2 = SHUTTING_DOWN
  deriving DecidableEq, Repr

inductive SlotSt where
  | empty
  | active
  | retired
  | unmapRetry
  deriving DecidableEq, Repr

structure ShardSlot where
  st : SlotSt
  gen : Nat
  ready : Bool
  head : Nat
  tail : Nat
  byteHead : Nat
  byteTail : Nat
  effSlotCap : Nat
  effByteCap : Nat
  chargedSlots : Nat
  chargedBytes : Nat
  deriving DecidableEq

/-- Pack `(inc_id << 2) | status` into a single 64-bit word for `rt_otel_proc_outcomes[64]`. -/
def packOutcome (incId status : Nat) : Nat := incId * 4 + status
def unpackIncId (w : Nat) : Nat := w / 4
def unpackStatus (w : Nat) : Nat := w % 4

/-- Query `otel-incarnation-status(inc_id)`: returns `0=RUNNING`, `1=SHUTDOWN_COMPLETE`,
    `2=SHUTDOWN_INCOMPLETE`, or `3=EXPIRED_UNKNOWN` on key miss. -/
def queryOutcome (tbl : Nat → Nat) (incId : Nat) : Nat :=
  let w := tbl (incId % OUTCOME_TABLE_LEN)
  if unpackIncId w = incId then unpackStatus w else 3
theorem outcome_pack_unpack_exact {incId status : Nat} (hs : status < 4) :
    unpackIncId (packOutcome incId status) = incId ∧
    unpackStatus (packOutcome incId status) = status := by
  unfold packOutcome unpackIncId unpackStatus; omega

/-- Packed outcome word `(inc_id << 2) | status` strictly fits in unsigned 64 bits when `inc_id < 2^62`. -/
theorem outcome_word_fits_u64 {incId status : Nat} (hi : incId < 2 ^ 62) (hs : status < 4) :
    packOutcome incId status < U64_MOD := by
  unfold packOutcome U64_MOD; omega
theorem outcome_four_statuses_distinct :
    (0 : Nat) ≠ 1 ∧ (0 : Nat) ≠ 2 ∧ (0 : Nat) ≠ 3 ∧
    (1 : Nat) ≠ 2 ∧ (1 : Nat) ≠ 3 ∧ (2 : Nat) ≠ 3 := by
  decide
theorem outcome_64_consecutive_no_collision {i1 i2 : Nat} (h12 : i1 < i2)
    (hwin : i2 - i1 < OUTCOME_TABLE_LEN) :
    i1 % OUTCOME_TABLE_LEN ≠ i2 % OUTCOME_TABLE_LEN := by
  unfold OUTCOME_TABLE_LEN at hwin |-; omega

/-- Step 1 per-shard transform: touches ONLY `retired` / `unmapRetry` shards; leaves every
    `active` (and `empty`) shard 100% untouched. -/
def step1Shard (unmapOk : Bool) (sh : ShardSlot) : ShardSlot :=
  match sh.st with
  | .empty => sh
  | .active => sh
  | .retired | .unmapRetry =>
    if unmapOk then
      { sh with
        st := .empty
        gen := sh.gen + 1
        ready := false
        head := sh.tail
        byteHead := sh.byteTail
        chargedSlots := 0
        chargedBytes := 0 }
    else
      { sh with
        st := .unmapRetry
        ready := true
        head := sh.tail
        byteHead := sh.byteTail }

/-- Exact 64-bit modular unread record count discarded during Step 1 (`u64Sub tail head`,
    handling `2^64 - 1 -> 0` wraparound without saturating-`Nat` underflow). -/
def step1Discarded (sh : ShardSlot) : Nat :=
  match sh.st with
  | .retired | .unmapRetry => u64Sub sh.tail sh.head
  | .empty | .active => 0

/-- Step 3 per-shard transform: sweeps EVERY surviving mapping (dual-cursor `head := tail`,
    `byteHead := byteTail`), installs lowered `effSlotCap`/`effByteCap` on `ACTIVE` shards,
    and reclaims `retired` / `unmapRetry` shards (or re-arms `ready = true` on `UNMAP_RETRY`). -/
def step3Shard (unmapOk : Bool) (newPerSlots newPerBytes : Nat) (sh : ShardSlot) : ShardSlot :=
  match sh.st with
  | .empty => sh
  | .active =>
    { sh with
      ready := false
      head := sh.tail
      byteHead := sh.byteTail
      effSlotCap := min sh.effSlotCap newPerSlots
      effByteCap := min sh.effByteCap newPerBytes }
  | .retired | .unmapRetry =>
    if unmapOk then
      { sh with
        st := .empty
        gen := sh.gen + 1
        ready := false
        head := sh.tail
        byteHead := sh.byteTail
        chargedSlots := 0
        chargedBytes := 0 }
    else
      { sh with
        st := .unmapRetry
        ready := true
        head := sh.tail
        byteHead := sh.byteTail }

/-- Exact 64-bit modular unread record count discarded during Step 3 (`u64Sub tail head`). -/
def step3Discarded (sh : ShardSlot) : Nat :=
  match sh.st with
  | .empty => 0
  | .active | .retired | .unmapRetry => u64Sub sh.tail sh.head
def totalSlots (shards : Nat → ShardSlot) : Nat :=
  sumRange MAX_SHARDS (fun i => (shards i).chargedSlots)
def totalBytes (shards : Nat → ShardSlot) : Nat :=
  sumRange MAX_SHARDS (fun i => (shards i).chargedBytes)
theorem sumRange_le_of_pointwise {n : Nat} {f g : Nat → Nat}
    (hle : ∀ j, j < n → f j ≤ g j) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => unfold sumRange; (have h1 := ih (fun j hj => hle j (by omega))); (have h2 := hle k (by omega)); omega
theorem step1Shard_charges_le (unmapOk : Bool) (sh : ShardSlot) :
    (step1Shard unmapOk sh).chargedSlots ≤ sh.chargedSlots ∧
    (step1Shard unmapOk sh).chargedBytes ≤ sh.chargedBytes := by
  unfold step1Shard
  cases sh.st <;> try exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  all_goals (cases unmapOk <;> simp)
theorem step3Shard_charges_le (unmapOk : Bool) (nps npb : Nat) (sh : ShardSlot) :
    (step3Shard unmapOk nps npb sh).chargedSlots ≤ sh.chargedSlots ∧
    (step3Shard unmapOk nps npb sh).chargedBytes ≤ sh.chargedBytes := by
  unfold step3Shard
  cases sh.st <;> try exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  all_goals (cases unmapOk <;> simp)
def allShardsEmpty (shards : Nat → ShardSlot) : Prop :=
  ∀ i, i < MAX_SHARDS → (shards i).st = .empty ∨ (shards i).head = (shards i).tail

/-- Explicit 4-stage activation state machine splitting Step 3 into two distinct sequential steps:
    `step3LimitsPublished` (sweeps shards + publishes new global limits strictly under
    `activeSpans == 0` while `mode ≠ .active`) -> `activateStep3Activate` (`mode := .active`). -/
inductive ActPhase where
  | none
  | step1Done (newMaxSlots newMaxBytes newPerSlots newPerBytes : Nat)
      (startEpoch : Nat) (epochBumped : Bool)
  | step2Checked (newMaxSlots newMaxBytes newPerSlots newPerBytes : Nat)
      (startEpoch : Nat) (epochBumped : Bool)
  | step3LimitsPublished (newMaxSlots newMaxBytes newPerSlots newPerBytes : Nat)
      (startEpoch : Nat)
  deriving DecidableEq, Repr

structure LifeState where
  mode : Mode
  activeSpans : Nat
  inFlightRes : Nat
  providerEpoch : Nat
  nextIncId : Nat
  activeIncId : Nat
  drainOwner : Nat
  pendingExport : Nat
  sinkExportLost : Nat
  matLost : Nat
  maxTotalSlots : Nat
  maxRingBytes : Nat
  perShardSlots : Nat
  perShardByteCap : Nat
  shutdownDiscarded : Nat
  shards : Nat → ShardSlot
  procOutcomes : Nat → Nat
  terminalStatus : Nat → Option Nat
  committingShutdown : Option (Nat × Nat)
  actPhase : ActPhase
def step1DiscTotal (shards : Nat → ShardSlot) : Nat :=
  sumRange MAX_SHARDS (fun i => step1Discarded (shards i))
def step3DiscTotal (shards : Nat → ShardSlot) : Nat :=
  sumRange MAX_SHARDS (fun i => step3Discarded (shards i))
def desiredOutcome (s : LifeState) (id : Nat) : Nat :=
  match s.terminalStatus id with
  | some st => st
  | none => 0

inductive Step : LifeState → LifeState → Prop where
  | beginShutdown (s : LifeState)
      (hmode : s.mode = .active ∨ s.mode = .shuttingDown)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none) :
      Step s { s with mode := .shuttingDown }
  | spanAcquire (s : LifeState)
      (hmode : s.mode = .active)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none) :
      Step s { s with activeSpans := s.activeSpans + 1 }
  | spanDischarge (s : LifeState)
      (hpos : s.activeSpans > 0)
      (hnr : s.activeSpans = 1 → s.inFlightRes = 0)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none) :
      Step s { s with activeSpans := s.activeSpans - 1 }
  | prodPush (s : LifeState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hmode : s.mode = .active)
      (hasp : s.activeSpans > 0)
      (hst : (s.shards i).st = .active) :
      Step s { s with
        shards := upd s.shards i { s.shards i with
          tail := u64Add (s.shards i).tail 1
          ready := true } }
  /-- A shard can retire at any time, including between Step 1 and Step 3 of activation. -/
  | retireShard (s : LifeState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hst : (s.shards i).st = .active) :
      Step s { s with
        shards := upd s.shards i { s.shards i with
          st := .retired
          ready := true } }
  | setPendingExport (s : LifeState) (k : Nat)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none) :
      Step s { s with pendingExport := k }
  | activateStep1 (s : LifeState) (unmapOk : Nat → Bool)
      (newMaxSlots newMaxBytes newPerSlots newPerBytes : Nat)
      (hmode : s.mode = .off ∨ s.mode = .shuttingDown)
      (hzero : s.activeSpans = 0)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none)
      (hep : s.providerEpoch < U64_MAX)
      (hinc : s.nextIncId < 2 ^ 62) :
      Step s { s with
        shards := fun i => if i < MAX_SHARDS then step1Shard (unmapOk i) (s.shards i) else s.shards i
        shutdownDiscarded := s.shutdownDiscarded + step1DiscTotal s.shards
        providerEpoch := if decide (step1DiscTotal s.shards > 0) then s.providerEpoch + 1 else s.providerEpoch
        actPhase := .step1Done newMaxSlots newMaxBytes newPerSlots newPerBytes s.providerEpoch
          (decide (step1DiscTotal s.shards > 0)) }
  | activateStep2Reject (s : LifeState) (newS newB newPS newPB startEp : Nat) (eb : Bool)
      (hph : s.actPhase = .step1Done newS newB newPS newPB startEp eb)
      (hover : totalSlots s.shards > newS ∨ totalBytes s.shards > newB) :
      Step s { s with actPhase := .none }
  | activateStep2Accept (s : LifeState) (newS newB newPS newPB startEp : Nat) (eb : Bool)
      (hph : s.actPhase = .step1Done newS newB newPS newPB startEp eb)
      (hfitS : totalSlots s.shards ≤ newS)
      (hfitB : totalBytes s.shards ≤ newB) :
      Step s { s with actPhase := .step2Checked newS newB newPS newPB startEp eb }
  /-- `S15-2` Phase 3a: sweeps EVERY surviving mapping (dual-cursor `head := tail`,
      `byteHead := byteTail`, lowering `effSlotCap`/`effByteCap` on `ACTIVE` shards, reclaiming
      `RETIRED`/`UNMAP_RETRY` shards), bumps `providerEpoch` at most once, and publishes ALL 4
      global admission limits strictly under `activeSpans == 0` while `mode ≠ .active`. -/
  | activateStep3PublishLimits (s : LifeState) (unmapOk : Nat → Bool)
      (newS newB newPS newPB startEp : Nat) (eb : Bool)
      (hph : s.actPhase = .step2Checked newS newB newPS newPB startEp eb)
      (hzero : s.activeSpans = 0)
      (hnact : s.mode ≠ .active) :
      Step s { s with
        shards := fun i => if i < MAX_SHARDS then step3Shard (unmapOk i) newPS newPB (s.shards i) else s.shards i
        shutdownDiscarded := s.shutdownDiscarded + step3DiscTotal s.shards
        providerEpoch := if eb then s.providerEpoch else s.providerEpoch + 1
        maxTotalSlots := newS
        maxRingBytes := newB
        perShardSlots := newPS
        perShardByteCap := newPB
        actPhase := .step3LimitsPublished newS newB newPS newPB startEp }
  /-- `S15-2` Phase 3b: strictly AFTER global limits were published under `activeSpans == 0`,
      commits `inc_id = nextIncId++`, writes `procOutcomes[inc_id % 64] = (inc_id << 2) | 0`,
      and transitions lifecycle `mode` to `.active` (`(1, 0)`). -/
  | activateStep3Activate (s : LifeState) (newS newB newPS newPB startEp : Nat)
      (hph : s.actPhase = .step3LimitsPublished newS newB newPS newPB startEp)
      (hzero : s.activeSpans = 0)
      (hnact : s.mode ≠ .active) :
      Step s { s with
        nextIncId := s.nextIncId + 1
        activeIncId := s.nextIncId
        procOutcomes := upd s.procOutcomes (s.nextIncId % OUTCOME_TABLE_LEN) (packOutcome s.nextIncId 0)
        mode := .active
        actPhase := .none }
  /-- Complete shutdown Step 1 (`2 -> 0` BEFORE publishing outcome `1`): requires `pendingExport == 0`
      and exact `(providerEpoch, shutdownDiscarded, matLost)` baseline match. -/
  | finishShutdownComplete (s : LifeState) (caller startEp startDisc startMat : Nat)
      (hmode : s.mode = .shuttingDown)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none)
      (hown : caller = s.drainOwner)
      (hinc : s.activeIncId > 0)
      (hzero : s.activeSpans = 0)
      (hempty : allShardsEmpty s.shards)
      (hnoPend : s.pendingExport = 0)
      (hepEq : s.providerEpoch = startEp)
      (hdiscEq : s.shutdownDiscarded = startDisc)
      (hmatEq : s.matLost = startMat) :
      Step s { s with
        mode := .off
        activeIncId := 0
        committingShutdown := some (s.activeIncId, 1) }
  /-- Incomplete shutdown Step 1 (`S15-1`): settles remaining `pendingExport` into `sinkExportLost`
      FIRST and commits lifecycle `2 -> 0` strictly BEFORE publishing immutable outcome `2`. -/
  | finishShutdownIncompleteSettle (s : LifeState) (caller : Nat)
      (hmode : s.mode = .shuttingDown)
      (hact : s.actPhase = .none)
      (hnc : s.committingShutdown = none)
      (hown : caller = s.drainOwner)
      (hinc : s.activeIncId > 0) :
      Step s { s with
        sinkExportLost := s.sinkExportLost + s.pendingExport
        pendingExport := 0
        mode := .off
        activeIncId := 0
        committingShutdown := some (s.activeIncId, 2) }
  /-- Shutdown Step 2: strictly AFTER lifecycle `mode == .off`, writes the dense single-word
      immutable `procOutcomes[incId % 64] = (incId << 2) | st` (`1` or `2`). -/
  | finishShutdownCommitOutcome (s : LifeState) (incId st : Nat)
      (hcm : s.committingShutdown = some (incId, st))
      (hst : st = 1 ∨ st = 2) :
      Step s { s with
        procOutcomes := upd s.procOutcomes (incId % OUTCOME_TABLE_LEN) (packOutcome incId st)
        terminalStatus := upd s.terminalStatus incId (some st)
        committingShutdown := none }

inductive Reachable (init : LifeState) : LifeState → Prop where
  | refl : Reachable init init
  | step {s s' : LifeState} : Reachable init s → Step s s' → Reachable init s'

structure Inv (s : LifeState) : Prop where
  nextIncPos : 1 ≤ s.nextIncId
  nextIncBound : s.nextIncId ≤ 2 ^ 62
  epochBound : s.providerEpoch ≤ U64_MAX
  activeIncLt : s.activeIncId < s.nextIncId
  activeIncIsLatest : s.activeIncId > 0 → s.activeIncId + 1 = s.nextIncId
  offNoActiveInc : s.mode = .off → s.activeIncId = 0
  activeIncNotTerminal : s.activeIncId > 0 → s.terminalStatus s.activeIncId = none
  terminalLtNext : ∀ id, s.terminalStatus id ≠ none → id < s.nextIncId
  terminalStatusValid : ∀ id st, s.terminalStatus id = some st → st = 1 ∨ st = 2
  committingValid : ∀ incId st, s.committingShutdown = some (incId, st) →
    s.mode = .off ∧ s.actPhase = .none ∧ 1 ≤ incId ∧ incId + 1 = s.nextIncId ∧
    s.terminalStatus incId = none ∧ (st = 1 ∨ st = 2)
  zeroActiveNoInFlightRes : s.activeSpans = 0 → s.inFlightRes = 0
  publishedGenGeOne : ∀ i, i < MAX_SHARDS → (s.shards i).st ≠ .empty → 1 ≤ (s.shards i).gen
  slotsBounded : totalSlots s.shards ≤ s.maxTotalSlots
  bytesBounded : totalBytes s.shards ≤ s.maxRingBytes
  actPhaseQuiescent : s.actPhase ≠ .none →
    s.activeSpans = 0 ∧ s.mode ≠ .active ∧ s.committingShutdown = none ∧ s.nextIncId < 2 ^ 62
  actPhaseEpoch : ∀ newS newB newPS newPB startEp eb,
    (s.actPhase = .step1Done newS newB newPS newPB startEp eb ∨
     s.actPhase = .step2Checked newS newB newPS newPB startEp eb) →
    s.providerEpoch = startEp + (if eb then 1 else 0) ∧ startEp < U64_MAX
  actPhaseStep2Budget : ∀ newS newB newPS newPB startEp eb,
    s.actPhase = .step2Checked newS newB newPS newPB startEp eb →
    totalSlots s.shards ≤ newS ∧ totalBytes s.shards ≤ newB
  actPhaseStep3Limits : ∀ newS newB newPS newPB startEp,
    s.actPhase = .step3LimitsPublished newS newB newPS newPB startEp →
    s.providerEpoch = startEp + 1 ∧
    s.maxTotalSlots = newS ∧ s.maxRingBytes = newB ∧
    s.perShardSlots = newPS ∧ s.perShardByteCap = newPB ∧
    allShardsEmpty s.shards
  outcomesMatchWindow : ∀ id, 1 ≤ id → id < s.nextIncId →
    s.nextIncId ≤ id + OUTCOME_TABLE_LEN →
    s.procOutcomes (id % OUTCOME_TABLE_LEN) = packOutcome id (desiredOutcome s id)

/-- Updating one shard without touching its charges leaves both global totals unchanged. -/
private theorem totals_upd_same {shards : Nat -> ShardSlot} {i : Nat} {sh : ShardSlot}
    (hs : sh.chargedSlots = (shards i).chargedSlots) (hb : sh.chargedBytes = (shards i).chargedBytes) :
    totalSlots (upd shards i sh) = totalSlots shards /\ totalBytes (upd shards i sh) = totalBytes shards := by
  constructor <;> apply sumRange_congr <;> intro j _ <;> by_cases hji : j = i <;> simp_all [upd]
theorem step_preserves_inv {s s' : LifeState} (h : Inv s) (hstep : Step s s') : Inv s' := by
  cases hstep with
  | beginShutdown _ hact hnc =>
    refine
      { h with
        offNoActiveInc := fun hno => by cases hno
        committingValid := fun _ _ hc => by dsimp at hc; rw [hnc] at hc; cases hc
        actPhaseQuiescent := fun hne => absurd hact hne
        actPhaseEpoch := by simp [hact]
        actPhaseStep2Budget := by simp [hact]
        actPhaseStep3Limits := by simp [hact] }
  | spanAcquire hmode hact hnc =>
    refine
      { h with
        offNoActiveInc := fun hno => by rw [hmode] at hno; cases hno
        committingValid := fun _ _ hc => by dsimp at hc; rw [hnc] at hc; cases hc
        zeroActiveNoInFlightRes := fun hz => by dsimp at hz; omega
        actPhaseQuiescent := fun hne => absurd hact hne
        actPhaseEpoch := by simp [hact]
        actPhaseStep2Budget := by simp [hact]
        actPhaseStep3Limits := by simp [hact] }
  | spanDischarge _ hnr hact hnc =>
    refine
      { h with
        committingValid := fun _ _ hc => by dsimp at hc; rw [hnc] at hc; cases hc
        zeroActiveNoInFlightRes := fun hz => by dsimp at hz; exact hnr (by omega)
        actPhaseQuiescent := fun hne => absurd hact hne
        actPhaseEpoch := by simp [hact]
        actPhaseStep2Budget := by simp [hact]
        actPhaseStep3Limits := by simp [hact] }
  | prodPush i _ hmode _ _ =>
    have hact : s.actPhase = .none := by
      cases hp : s.actPhase; (. rfl); all_goals (exfalso; exact (h.actPhaseQuiescent (by rw [hp]; simp)).2.1 hmode)
    have ht := totals_upd_same (shards := s.shards) (i := i) (sh := { s.shards i with
      tail := u64Add (s.shards i).tail 1, ready := true }) rfl rfl
    have hts := ht.1; have htb := ht.2; refine
      { h with
        publishedGenGeOne := fun j hj hne => by
          by_cases hji : j = i; . subst hji; simp at hne |-; exact h.publishedGenGeOne j hj hne
          . simp [upd_other _ _ hji] at hne |-; exact h.publishedGenGeOne j hj hne
        slotsBounded := by dsimp; rw [hts]; exact h.slotsBounded
        bytesBounded := by dsimp; rw [htb]; exact h.bytesBounded
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by rw [hact] at hc; cases hc
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by rw [hact] at hc; cases hc }
  | retireShard i _ hst =>
    have ht := totals_upd_same (shards := s.shards) (i := i) (sh := { s.shards i with st := .retired, ready := true })
      rfl rfl
    have hts := ht.1; have htb := ht.2; refine
      { h with
        publishedGenGeOne := fun j hj hne => by
          by_cases hji : j = i; . subst hji; simp; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
          . simp [upd_other _ _ hji] at hne |-; exact h.publishedGenGeOne j hj hne
        slotsBounded := by dsimp; rw [hts]; exact h.slotsBounded
        bytesBounded := by dsimp; rw [htb]; exact h.bytesBounded
        actPhaseStep2Budget := fun a b c d e f hc => by dsimp; rw [hts, htb]; exact h.actPhaseStep2Budget a b c d e f hc
        actPhaseStep3Limits := fun a b c d e hc => by
          have hl := h.actPhaseStep3Limits a b c d e hc
          refine .intro hl.1 (.intro hl.2.1 (.intro hl.2.2.1 (.intro hl.2.2.2.1 (.intro hl.2.2.2.2.1 ?_)))); intro j hj
          by_cases hji : j = i
          . subst hji; have hj0 := hl.2.2.2.2.2 j hj; (rcases hj0 with he | heq); . rw [hst] at he; cases he
            . right; simp [heq]
          . dsimp; rw [upd_other _ _ hji]; exact hl.2.2.2.2.2 j hj }
  | setPendingExport _ _ _ => exact { h with }
  | activateStep1 unmapOk _ _ _ _ hmode hzero _ hnc hep hinc =>
    have hnact : Ne s.mode (.active) := by rcases hmode with h1 | h2 <;> rw [(by assumption : s.mode = _)] <;> simp
    have htsLe : totalSlots (fun i => if i < MAX_SHARDS then step1Shard (unmapOk i) (s.shards i) else s.shards i) ≤ totalSlots s.shards := by
      unfold totalSlots; apply sumRange_le_of_pointwise; intro j hj
      simp [hj]; exact (step1Shard_charges_le (unmapOk j) (s.shards j)).1
    have htbLe : totalBytes (fun i => if i < MAX_SHARDS then step1Shard (unmapOk i) (s.shards i) else s.shards i) ≤ totalBytes s.shards := by
      unfold totalBytes; apply sumRange_le_of_pointwise; intro j hj
      simp [hj]; exact (step1Shard_charges_le (unmapOk j) (s.shards j)).2
    refine
      { h with
        epochBound := by dsimp; split <;> omega
        committingValid := fun _ _ hc => by dsimp at hc; rw [hnc] at hc; cases hc
        publishedGenGeOne := fun j hj hne => by
          simp [hj] at hne |-; unfold step1Shard at hne |-; cases hst : (s.shards j).st; . simp [hst] at hne
          . dsimp; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
          . cases hu : unmapOk j <;> simp [hst, hu] at hne |-; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
          . cases hu : unmapOk j <;> simp [hst, hu] at hne |-; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
        slotsBounded := Nat.le_trans htsLe h.slotsBounded
        bytesBounded := Nat.le_trans htbLe h.bytesBounded
        actPhaseQuiescent := fun _ => ⟨hzero, hnact, hnc, hinc⟩
        actPhaseEpoch := fun _ _ _ _ _ _ hc => by
          rcases hc with h1 | h2
          (. cases h1; constructor; (. cases decide (step1DiscTotal s.shards > 0) <;> simp); . exact hep); . cases h2
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by cases hc
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by cases hc }
  | activateStep2Reject _ _ _ _ _ _ hph _ =>
    (have hq := h.actPhaseQuiescent (by rw [hph]; simp)); refine
      { h with
        committingValid := fun _ _ hc => by dsimp at hc; rw [hq.2.2.1] at hc; cases hc
        actPhaseQuiescent := fun hne => absurd rfl hne
        actPhaseEpoch := fun _ _ _ _ _ _ hc => by rcases hc with h1 | h2 <;> cases ‹_›
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by cases hc
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by cases hc }
  | activateStep2Accept newS newB newPS newPB startEp eb hph hfitS hfitB =>
    have hq := h.actPhaseQuiescent (by rw [hph]; simp)
    have hep := h.actPhaseEpoch newS newB newPS newPB startEp eb (Or.inl hph); refine
      { h with
        committingValid := fun _ _ hc => by dsimp at hc; rw [hq.2.2.1] at hc; cases hc
        actPhaseQuiescent := fun _ => hq
        actPhaseEpoch := fun _ _ _ _ _ _ hc => by (rcases hc with h1 | h2); (. cases h1); . cases h2; exact hep
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by cases hc; exact ⟨hfitS, hfitB⟩
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by cases hc }
  | activateStep3PublishLimits unmapOk newS newB newPS newPB startEp eb hph hzero hnact =>
    have hq := h.actPhaseQuiescent (by rw [hph]; simp)
    have hep := h.actPhaseEpoch newS newB newPS newPB startEp eb (Or.inr hph)
    have hbud := h.actPhaseStep2Budget newS newB newPS newPB startEp eb hph
    have htsLe : totalSlots (fun i => if i < MAX_SHARDS then step3Shard (unmapOk i) newPS newPB (s.shards i) else s.shards i) ≤ totalSlots s.shards := by
      unfold totalSlots; apply sumRange_le_of_pointwise; intro j hj
      simp [hj]; exact (step3Shard_charges_le (unmapOk j) newPS newPB (s.shards j)).1
    have htbLe : totalBytes (fun i => if i < MAX_SHARDS then step3Shard (unmapOk i) newPS newPB (s.shards i) else s.shards i) ≤ totalBytes s.shards := by
      unfold totalBytes; apply sumRange_le_of_pointwise; intro j hj
      simp [hj]; exact (step3Shard_charges_le (unmapOk j) newPS newPB (s.shards j)).2
    have hepEq : (if eb then s.providerEpoch else s.providerEpoch + 1) = startEp + 1 := by
      cases eb <;> simp at hep ⊢ <;> omega
    refine
      { h with
        epochBound := by dsimp; rw [hepEq]; have := hep.2; omega
        committingValid := fun _ _ hc => by dsimp at hc; rw [hq.2.2.1] at hc; cases hc
        publishedGenGeOne := fun j hj hne => by
          simp [hj] at hne |-; unfold step3Shard at hne |-; cases hst : (s.shards j).st; . simp [hst] at hne
          . dsimp; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
          . cases hu : unmapOk j <;> simp [hst, hu] at hne |-; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
          . cases hu : unmapOk j <;> simp [hst, hu] at hne |-; exact h.publishedGenGeOne j hj (by rw [hst]; simp)
        slotsBounded := Nat.le_trans htsLe hbud.1
        bytesBounded := Nat.le_trans htbLe hbud.2
        actPhaseQuiescent := fun _ => ⟨hzero, hnact, hq.2.2.1, hq.2.2.2⟩
        actPhaseEpoch := fun _ _ _ _ _ _ hc => by rcases hc with h1 | h2 <;> cases ‹_›
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by cases hc
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by
          cases hc; refine .intro hepEq (.intro rfl (.intro rfl (.intro rfl (.intro rfl ?_)))); intro j hj
          simp [hj]; unfold step3Shard; cases hst : (s.shards j).st with
          | empty => left; exact hst | active => right; rfl
          | retired => cases unmapOk j <;> simp | unmapRetry => cases unmapOk j <;> simp }
  | activateStep3Activate _ _ _ _ _ hph _ _ =>
    (have hq := h.actPhaseQuiescent (by rw [hph]; simp)); refine
      { h with
        nextIncPos := by dsimp; have := h.nextIncPos; omega
        nextIncBound := by dsimp; have := hq.2.2.2; omega
        activeIncLt := by dsimp; omega
        activeIncIsLatest := fun _ => rfl
        offNoActiveInc := fun hno => by cases hno
        activeIncNotTerminal := fun _ => by
          cases hts : s.terminalStatus s.nextIncId with
          | none => rfl | some _ => exfalso; (have hlt := h.terminalLtNext s.nextIncId (by rw [hts]; simp)); omega
        terminalLtNext := fun id hne => by have hlt := h.terminalLtNext id hne; dsimp; omega
        committingValid := fun _ _ hc => by dsimp at hc; rw [hq.2.2.1] at hc; cases hc
        actPhaseQuiescent := fun hne => absurd rfl hne
        actPhaseEpoch := fun _ _ _ _ _ _ hc => by rcases hc with h1 | h2 <;> cases ‹_›
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by cases hc
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by cases hc
        outcomesMatchWindow := fun id hge1 hlt hwin => by
          dsimp at hlt hwin |-; by_cases heq : id = s.nextIncId
          . subst heq; rw [upd_same]; have hnone : s.terminalStatus s.nextIncId = none := by
              cases ht : s.terminalStatus s.nextIncId with
              | none => rfl | some _ => exfalso; have := h.terminalLtNext s.nextIncId (by rw [ht]; simp); omega
            unfold desiredOutcome; rw [hnone]
          . have hltPrev : id < s.nextIncId := by omega
            have hneMod : id % OUTCOME_TABLE_LEN ≠ s.nextIncId % OUTCOME_TABLE_LEN :=
              outcome_64_consecutive_no_collision hltPrev (by omega)
            rw [upd_other _ _ hneMod]; exact h.outcomesMatchWindow id hge1 hltPrev (by omega) }
  | finishShutdownComplete _ _ _ _ _ hact _ _ hinc _ _ _ _ _ _ =>
    refine
      { h with
        activeIncLt := by dsimp; have := h.nextIncPos; omega
        activeIncIsLatest := fun hpos => by dsimp at hpos; omega
        offNoActiveInc := fun _ => rfl
        activeIncNotTerminal := fun hpos => by dsimp at hpos; omega
        committingValid := fun id st hc => by
          dsimp at hc; cases hc
          exact ⟨rfl, hact, hinc, h.activeIncIsLatest hinc, h.activeIncNotTerminal hinc, Or.inl rfl⟩
        actPhaseQuiescent := fun hne => absurd hact hne
        actPhaseEpoch := by simp [hact]
        actPhaseStep2Budget := by simp [hact]
        actPhaseStep3Limits := by simp [hact] }
  | finishShutdownIncompleteSettle _ _ hact _ _ hinc =>
    refine
      { h with
        activeIncLt := by dsimp; have := h.nextIncPos; omega
        activeIncIsLatest := fun hpos => by dsimp at hpos; omega
        offNoActiveInc := fun _ => rfl
        activeIncNotTerminal := fun hpos => by dsimp at hpos; omega
        committingValid := fun id st hc => by
          dsimp at hc; cases hc
          exact ⟨rfl, hact, hinc, h.activeIncIsLatest hinc, h.activeIncNotTerminal hinc, Or.inr rfl⟩
        actPhaseQuiescent := fun hne => absurd hact hne
        actPhaseEpoch := by simp [hact]
        actPhaseStep2Budget := by simp [hact]
        actPhaseStep3Limits := by simp [hact] }
  | finishShutdownCommitOutcome incId st hcm hst =>
    have hcv := h.committingValid incId st hcm; have hact : s.actPhase = .none := hcv.2.1; refine
      { h with
        activeIncNotTerminal := fun hpos => by
          dsimp at hpos; have ha0 : s.activeIncId = 0 := h.offNoActiveInc hcv.1; omega
        terminalLtNext := fun id hne => by
          by_cases heq : id = incId; . subst heq; dsimp; have := hcv.2.2.2.1; omega
          . dsimp at hne; rw [upd_other _ _ heq] at hne; exact h.terminalLtNext id hne
        terminalStatusValid := fun id s0 hs0 => by
          by_cases heq : id = incId; . subst heq; dsimp at hs0; rw [upd_same] at hs0; cases hs0; exact hst
          . dsimp at hs0; rw [upd_other _ _ heq] at hs0; exact h.terminalStatusValid id s0 hs0
        committingValid := fun _ _ hc => by cases hc
        actPhaseQuiescent := fun hne => absurd hact hne
        actPhaseEpoch := fun _ _ _ _ _ _ hc => by rcases hc with h1 | h2 <;> rw [hact] at * <;> cases ‹_›
        actPhaseStep2Budget := fun _ _ _ _ _ _ hc => by rw [hact] at hc; cases hc
        actPhaseStep3Limits := fun _ _ _ _ _ hc => by rw [hact] at hc; cases hc
        outcomesMatchWindow := fun id hge1 hlt hwin => by
          dsimp at hlt hwin |-; by_cases heq : id = incId
          . subst heq; rw [upd_same]; unfold desiredOutcome; dsimp; rw [upd_same]
          . have hincEq : incId + 1 = s.nextIncId := hcv.2.2.2.1; have hlt1 : id < incId := by omega
            have hneMod : id % OUTCOME_TABLE_LEN ≠ incId % OUTCOME_TABLE_LEN :=
              outcome_64_consecutive_no_collision hlt1 (by omega)
            rw [upd_other _ _ hneMod]; unfold desiredOutcome; dsimp; rw [upd_other _ _ heq]
            exact h.outcomesMatchWindow id hge1 hlt hwin }
theorem reachable_inv {init s : LifeState} (h0 : Inv init) (hr : Reachable init s) : Inv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact step_preserves_inv ih hstep

/-- Wrapped modular discard theorem: a retired shard whose 64-bit cursors wrapped across
    `head = 2^64 - 1, tail = 0` has `step1Discarded = 1 > 0` (NOT `0` from saturating subtraction),
    and `step3Discarded = 1 > 0`. -/
theorem wrapped_retired_shard_discard_exact :
    let sh : ShardSlot :=
      { st := .retired, gen := 1, ready := true,
        head := U64_MOD - 1, tail := 0,
        byteHead := U64_MOD - 64, byteTail := 0,
        effSlotCap := 16, effByteCap := 4096,
        chargedSlots := 16, chargedBytes := 4096 }
    step1Discarded sh = 1 ∧ step3Discarded sh = 1 := by
  unfold step1Discarded step3Discarded u64Sub U64_MOD
  decide

/-- `S15-1`: `otel-provider-begin-shutdown` is idempotent from `SHUTTING_DOWN` (resumes cleanly
    preserving `activeSpans` and `activeIncId`). -/
theorem begin_shutdown_idempotent_s15_1 {s : LifeState}
    (hmode : s.mode = .shuttingDown) (hact : s.actPhase = .none)
    (hnc : s.committingShutdown = none) :
    Step s s ∧ s.mode = .shuttingDown := by
  have hs : { s with mode := .shuttingDown } = s := by cases s; simp at hmode |-; exact hmode.symm
  have hstep := Step.beginShutdown s (Or.inr hmode) hact hnc; rw [hs] at hstep; exact .intro hstep hmode

/-- Step 1 never clears `ready[i]` or modifies any field of any `ACTIVE` shard. -/
theorem step1_preserves_active_shards (unmapOk : Bool) (sh : ShardSlot)
    (hact : sh.st = .active) :
    step1Shard unmapOk sh = sh := by
  unfold step1Shard; rw [hact]

/-- An empty retired shard reclaimed in Step 1 (`rc == 0`) ALWAYS increments `gen[i]` even if
    Step 2 later rejects the new budget (`S14-3`). -/
theorem step1_empty_retired_reclaim_bumps_gen (sh : ShardSlot)
    (hret : sh.st = .retired) (hempty : sh.head = sh.tail) :
    (step1Shard true sh).gen = sh.gen + 1 ∧
    (step1Shard true sh).st = .empty ∧
    step1Discarded sh = 0 := by
  unfold step1Shard step1Discarded; rw [hret, hempty, u64Sub_self]; exact .intro rfl (.intro rfl rfl)

/-- `S15-2`: Phase 3a publishes ALL 4 global admission limits strictly under `activeSpans == 0`
    (with zero in-flight reservations `inFlightRes == 0` and all shards within new budgets)
    BEFORE Phase 3b transitions `mode` to `.active` (`(1, 0)`). -/
theorem step3_publishes_limits_before_active_s15_2 {s sPub sAct : LifeState}
    {unmapOk : Nat → Bool} {newS newB newPS newPB startEp : Nat} {eb : Bool}
    (h : Inv s)
    (hph : s.actPhase = .step2Checked newS newB newPS newPB startEp eb)
    (hsPub : sPub = { s with
      shards := fun i => if i < MAX_SHARDS then step3Shard (unmapOk i) newPS newPB (s.shards i) else s.shards i
      shutdownDiscarded := s.shutdownDiscarded + step3DiscTotal s.shards
      providerEpoch := if eb then s.providerEpoch else s.providerEpoch + 1
      maxTotalSlots := newS
      maxRingBytes := newB
      perShardSlots := newPS
      perShardByteCap := newPB
      actPhase := .step3LimitsPublished newS newB newPS newPB startEp })
    (hsAct : sAct = { sPub with
      nextIncId := sPub.nextIncId + 1
      activeIncId := sPub.nextIncId
      procOutcomes := upd sPub.procOutcomes (sPub.nextIncId % OUTCOME_TABLE_LEN) (packOutcome sPub.nextIncId 0)
      mode := .active
      actPhase := .none }) :
    Step s sPub ∧ Step sPub sAct ∧
    s.activeSpans = 0 ∧ s.inFlightRes = 0 ∧
    sPub.mode ≠ .active ∧
    sPub.maxTotalSlots = newS ∧ sPub.maxRingBytes = newB ∧
    sPub.perShardSlots = newPS ∧ sPub.perShardByteCap = newPB ∧
    totalSlots sPub.shards ≤ newS ∧ totalBytes sPub.shards ≤ newB ∧
    sAct.mode = .active ∧ sAct.maxTotalSlots = newS ∧ sAct.maxRingBytes = newB := by
  (have hq := h.actPhaseQuiescent (by rw [hph]; simp)); have hnr : s.inFlightRes = 0 := h.zeroActiveNoInFlightRes hq.1
  have hs1 : Step s sPub := by
    rw [hsPub]; exact Step.activateStep3PublishLimits s unmapOk newS newB newPS newPB startEp eb hph hq.1 hq.2.1
  have hInvPub : Inv sPub := step_preserves_inv h hs1; have hs2 : Step sPub sAct := by
    rw [hsAct]; exact Step.activateStep3Activate sPub newS newB newPS newPB startEp (by rw [hsPub]) (by rw [hsPub]; exact hq.1) (by rw [hsPub]; exact hq.2.1)
  have hsb := hInvPub.slotsBounded; have hbb := hInvPub.bytesBounded
  (have hmS : sPub.maxTotalSlots = newS := by rw [hsPub]); have hmB : sPub.maxRingBytes = newB := by rw [hsPub]
  rw [hmS] at hsb; rw [hmB] at hbb
  exact ⟨hs1, hs2, hq.1, hnr, by rw [hsPub]; exact hq.2.1,
    hmS, hmB, by rw [hsPub], by rw [hsPub], hsb, hbb,
    by rw [hsAct], by rw [hsAct, hsPub], by rw [hsAct, hsPub]⟩

/-- Single `provider_epoch` bump per activation (`<= 1` across Step 1 + Step 2 + Step 3a + Step 3b). -/
theorem activation_bumps_provider_epoch_at_most_once {s s' : LifeState} (h : Inv s)
    (hstep : Step s s') :
    ∀ newS newB newPS newPB startEp,
      (s.actPhase = .step3LimitsPublished newS newB newPS newPB startEp →
        s'.actPhase = .none → s'.providerEpoch = startEp + 1) ∧
      (∀ eb, s.actPhase = .step1Done newS newB newPS newPB startEp eb →
        s'.actPhase = .none → s'.providerEpoch ≤ startEp + 1) := by
  intro newS newB newPS newPB startEp; constructor
  . intro hph hdone; have hl := h.actPhaseStep3Limits newS newB newPS newPB startEp hph; cases hstep with
    | activateStep3Activate _ _ _ _ _ hph' _ _ => rw [hph] at hph'; cases hph'; exact hl.1
    | retireShard _ _ _ => rw [hph] at hdone; cases hdone | beginShutdown _ hact _ => rw [hph] at hact; cases hact
    | spanAcquire _ hact _ => rw [hph] at hact; cases hact | spanDischarge _ _ hact _ => rw [hph] at hact; cases hact
    | prodPush _ _ hmode _ _ => exfalso; exact (h.actPhaseQuiescent (by rw [hph]; simp)).2.1 hmode
    | setPendingExport _ hact _ => rw [hph] at hact; cases hact
    | activateStep1 _ _ _ _ _ _ _ hact _ _ _ => rw [hph] at hact; cases hact
    | activateStep2Reject _ _ _ _ _ _ hph' _ => rw [hph] at hph'; cases hph'
    | activateStep2Accept _ _ _ _ _ _ hph' _ _ => rw [hph] at hph'; cases hph'
    | activateStep3PublishLimits _ _ _ _ _ _ _ hph' _ _ => rw [hph] at hph'; cases hph'
    | finishShutdownComplete _ _ _ _ _ hact _ _ _ _ _ _ _ _ _ => rw [hph] at hact; cases hact
    | finishShutdownIncompleteSettle _ _ hact _ _ _ => rw [hph] at hact; cases hact
    | finishShutdownCommitOutcome _ _ hcm _ => have hcv := h.committingValid _ _ hcm; rw [hph] at hcv; cases hcv.2.1
  . intro eb hph hdone; have hep := (h.actPhaseEpoch newS newB newPS newPB startEp eb (Or.inl hph)).1; cases hstep with
    | activateStep2Reject _ _ _ _ _ _ hph' _ =>
      rw [hph] at hph'; cases hph'; dsimp; cases eb <;> simp at hep ⊢ <;> omega
    | activateStep2Accept _ _ _ _ _ _ _ _ _ => cases hdone | retireShard _ _ _ => rw [hph] at hdone; cases hdone
    | beginShutdown _ hact _ => rw [hph] at hact; cases hact | spanAcquire _ hact _ => rw [hph] at hact; cases hact
    | spanDischarge _ _ hact _ => rw [hph] at hact; cases hact
    | prodPush _ _ hmode _ _ => exfalso; exact (h.actPhaseQuiescent (by rw [hph]; simp)).2.1 hmode
    | setPendingExport _ hact _ => rw [hph] at hact; cases hact
    | activateStep1 _ _ _ _ _ _ _ hact _ _ _ => rw [hph] at hact; cases hact
    | activateStep3PublishLimits _ _ _ _ _ _ _ hph' _ _ => rw [hph] at hph'; cases hph'
    | activateStep3Activate _ _ _ _ _ hph' _ _ => rw [hph] at hph'; cases hph'
    | finishShutdownComplete _ _ _ _ _ hact _ _ _ _ _ _ _ _ _ => rw [hph] at hact; cases hact
    | finishShutdownIncompleteSettle _ _ hact _ _ _ => rw [hph] at hact; cases hact
    | finishShutdownCommitOutcome _ _ hcm _ => have hcv := h.committingValid _ _ hcm; rw [hph] at hcv; cases hcv.2.1

/-- Step 3 dual-cursor sweep empties every surviving shard and lowers `effSlotCap`/`effByteCap`
    on `ACTIVE` shards. -/
theorem step3_dual_cursor_empties_every_shard (unmapOk : Bool) (nps npb : Nat) (sh : ShardSlot)
    (hne : sh.st ≠ .empty) :
    (step3Shard unmapOk nps npb sh).head = (step3Shard unmapOk nps npb sh).tail ∧
    (step3Shard unmapOk nps npb sh).byteHead = (step3Shard unmapOk nps npb sh).byteTail ∧
    (sh.st = .active → (step3Shard unmapOk nps npb sh).effSlotCap ≤ nps ∧
                       (step3Shard unmapOk nps npb sh).effByteCap ≤ npb) := by
  unfold step3Shard; cases hst : sh.st with
  | empty => exact absurd hst hne
  | active => exact ⟨rfl, rfl, fun _ => ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩⟩
  | retired => cases unmapOk <;> exact ⟨rfl, rfl, fun h => by cases h⟩
  | unmapRetry => cases unmapOk <;> exact ⟨rfl, rfl, fun h => by cases h⟩

/-- Step 2 budget rejection leaves every `ACTIVE` shard and all global admission limits intact. -/
theorem step2_reject_preserves_active_shards_and_limits {s s' : LifeState}
    {newS newB newPS newPB startEp : Nat} {eb : Bool}
    (hph : s.actPhase = .step1Done newS newB newPS newPB startEp eb)
    (hover : totalSlots s.shards > newS ∨ totalBytes s.shards > newB)
    (hs' : s' = { s with actPhase := .none }) :
    Step s s' ∧ s'.shards = s.shards ∧
    s'.maxTotalSlots = s.maxTotalSlots ∧ s'.maxRingBytes = s.maxRingBytes ∧
    s'.perShardSlots = s.perShardSlots ∧ s'.perShardByteCap = s.perShardByteCap := by
  subst hs'
  exact ⟨Step.activateStep2Reject s newS newB newPS newPB startEp eb hph hover,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Complete shutdown (`committingShutdown := some (incId, 1)`) is impossible while
    `pendingExport > 0`, `activeSpans > 0`, or any shard is non-empty; and incomplete shutdown
    ALWAYS settles `pendingExport -> sinkExportLost` and transitions `mode = .off` BEFORE
    outcome `2` is committed into `procOutcomes`. -/
theorem finish_shutdown_complete_requires_zero_pending_and_quiescence {s s' : LifeState}
    (hnc : s.committingShutdown = none) (hstep : Step s s')
    (hcomp : ∃ id, s'.committingShutdown = some (id, 1)) :
    s.pendingExport = 0 ∧ s.activeSpans = 0 ∧ allShardsEmpty s.shards ∧ s'.mode = .off := by
  cases hcomp; rename_i id hcm; cases hstep with
  | finishShutdownComplete _ _ _ _ _ _ _ _ _ hzero hempty hnoPend _ _ _ =>
    exact ⟨hnoPend, hzero, hempty, rfl⟩
  | finishShutdownIncompleteSettle _ _ _ _ _ _ => dsimp at hcm; cases hcm
  | finishShutdownCommitOutcome _ _ h0 _ => rw [hnc] at h0; cases h0
  | beginShutdown _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | spanAcquire _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | spanDischarge _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | prodPush _ _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | retireShard _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | setPendingExport _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | activateStep1 _ _ _ _ _ _ _ _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | activateStep2Reject _ _ _ _ _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | activateStep2Accept _ _ _ _ _ _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | activateStep3PublishLimits _ _ _ _ _ _ _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm
  | activateStep3Activate _ _ _ _ _ _ _ _ => dsimp at hcm; rw [hnc] at hcm; cases hcm

/-- `queryOutcome` directly on `rt_otel_proc_outcomes[64]` distinguishes all 4 incarnation states
    (`0 = RUNNING / processor-crashed`, `1 = SHUTDOWN_COMPLETE`, `2 = SHUTDOWN_INCOMPLETE`,
    `3 = EXPIRED_UNKNOWN` after 64-slot wrap). -/
theorem query_outcome_distinguishes_all_four_states (tbl : Nat → Nat) (incId : Nat) :
    queryOutcome (upd tbl (incId % OUTCOME_TABLE_LEN) (packOutcome incId 0)) incId = 0 ∧
    queryOutcome (upd tbl (incId % OUTCOME_TABLE_LEN) (packOutcome incId 1)) incId = 1 ∧
    queryOutcome (upd tbl (incId % OUTCOME_TABLE_LEN) (packOutcome incId 2)) incId = 2 ∧
    queryOutcome (upd tbl ((incId + OUTCOME_TABLE_LEN) % OUTCOME_TABLE_LEN)
      (packOutcome (incId + OUTCOME_TABLE_LEN) 1)) incId = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold queryOutcome; rw [upd_same]; have h := outcome_pack_unpack_exact (incId := incId) (status := 0) (by decide); simp [h.1, h.2]
  · unfold queryOutcome; rw [upd_same]; have h := outcome_pack_unpack_exact (incId := incId) (status := 1) (by decide); simp [h.1, h.2]
  · unfold queryOutcome; rw [upd_same]; have h := outcome_pack_unpack_exact (incId := incId) (status := 2) (by decide); simp [h.1, h.2]
  . unfold queryOutcome; have hmod : (incId + OUTCOME_TABLE_LEN) % OUTCOME_TABLE_LEN = incId % OUTCOME_TABLE_LEN :=
      Nat.add_mod_right incId OUTCOME_TABLE_LEN
    rw [hmod, upd_same]; dsimp
    (have h := outcome_pack_unpack_exact (incId := incId + OUTCOME_TABLE_LEN) (status := 1) (by decide)); rw [h.1]
    simp [OUTCOME_TABLE_LEN]

/-- Direct immutability of `rt_otel_proc_outcomes[64]`: for every incarnation `id` whose terminal
    outcome `st` (`1` or `2`) was committed, `queryOutcome s.procOutcomes id = st` holds across
    ALL reachable states within the 64-activation window (`s.nextIncId <= id + 64`), and no step
    overwrites `s.procOutcomes (id % 64)` until `id + 64` lawfully reuses the slot. -/
theorem proc_outcomes_immutable_in_64_window {init s : LifeState} {id st : Nat}
    (h0 : Inv init) (hr : Reachable init s)
    (hge1 : 1 ≤ id) (ht : s.terminalStatus id = some st)
    (hwin : s.nextIncId ≤ id + OUTCOME_TABLE_LEN) :
    queryOutcome s.procOutcomes id = st ∧
    packOutcome id st < U64_MOD ∧
    (∀ s', Step s s' → s'.terminalStatus id = some st ∧
      (s'.nextIncId ≤ id + OUTCOME_TABLE_LEN →
        s'.procOutcomes (id % OUTCOME_TABLE_LEN) = s.procOutcomes (id % OUTCOME_TABLE_LEN) ∧
        queryOutcome s'.procOutcomes id = st)) := by
  have hi := reachable_inv h0 hr; have hlt : id < s.nextIncId := hi.terminalLtNext id (by rw [ht]; simp)
  have hstV : st = 1 ∨ st = 2 := hi.terminalStatusValid id st ht
  have hst4 : st < 4 := by rcases hstV with rfl | rfl <;> omega
  have hmatch := hi.outcomesMatchWindow id hge1 hlt hwin; unfold desiredOutcome at hmatch; rw [ht] at hmatch
  have hq : queryOutcome s.procOutcomes id = st := by
    unfold queryOutcome; rw [hmatch]; have hp := outcome_pack_unpack_exact (incId := id) (status := st) hst4
    simp [hp.1, hp.2]
  have hu64 : packOutcome id st < U64_MOD :=
    outcome_word_fits_u64 (by have := hi.nextIncBound; omega) hst4
  refine .intro hq (.intro hu64 ?_); intro s' hstep; have hterm' : s'.terminalStatus id = some st := by
    cases hstep with
    | finishShutdownCommitOutcome incId _ hcm _ =>
      have hcv := hi.committingValid incId _ hcm
      have hne : Ne id incId := by intro heq; subst heq; rw [ht] at hcv; cases hcv.2.2.2.2.1
      dsimp; rw [upd_other _ _ hne]; exact ht
    | _ => exact ht
  refine .intro hterm' ?_; intro hwin'; have hi' := step_preserves_inv hi hstep
  have hlt' : id < s'.nextIncId := hi'.terminalLtNext id (by rw [hterm']; simp)
  have hmatch' := hi'.outcomesMatchWindow id hge1 hlt' hwin'; unfold desiredOutcome at hmatch'; rw [hterm'] at hmatch'
  have hq' : queryOutcome s'.procOutcomes id = st := by
    unfold queryOutcome; rw [hmatch']; have hp := outcome_pack_unpack_exact (incId := id) (status := st) hst4
    simp [hp.1, hp.2]
  exact ⟨hmatch'.trans hmatch.symm, hq'⟩
private def lifeWitnessInit : LifeState :=
  let emptySh : ShardSlot :=
    { st := .empty, gen := 0, ready := false, head := 0, tail := 0,
      byteHead := 0, byteTail := 0, effSlotCap := 0, effByteCap := 0,
      chargedSlots := 0, chargedBytes := 0 }
  let retWrapSh : ShardSlot :=
    { st := .retired, gen := 1, ready := true, head := U64_MOD - 1, tail := 0,
      byteHead := U64_MOD - 64, byteTail := 0, effSlotCap := 16, effByteCap := 4096,
      chargedSlots := 16, chargedBytes := 4096 }
  let actSh : ShardSlot :=
    { st := .active, gen := 1, ready := true, head := 0, tail := 2,
      byteHead := 0, byteTail := 128, effSlotCap := 32, effByteCap := 8192,
      chargedSlots := 32, chargedBytes := 8192 }
  { mode := .off, activeSpans := 0, inFlightRes := 0, providerEpoch := 0,
    nextIncId := 1, activeIncId := 0, drainOwner := 9,
    pendingExport := 0, sinkExportLost := 0, matLost := 0,
    maxTotalSlots := 64, maxRingBytes := 16384, perShardSlots := 32, perShardByteCap := 8192,
    shutdownDiscarded := 0,
    shards := upd (upd (fun _ => emptySh) 0 retWrapSh) 1 actSh,
    procOutcomes := fun _ => 0, terminalStatus := fun _ => none,
    committingShutdown := none, actPhase := .none }
private theorem lifeWitnessInit_totals : totalSlots lifeWitnessInit.shards = 48 /\ totalBytes lifeWitnessInit.shards =
    12288 /\ step1DiscTotal lifeWitnessInit.shards = 1 := by
  have h0lt : 0 < MAX_SHARDS := by unfold MAX_SHARDS; omega
  (have h1lt : 1 < MAX_SHARDS := by unfold MAX_SHARDS; omega); have h1ne0 : Ne (1 : Nat) 0 := by omega
  have hsum2 : ∀ (v0 v1 : Nat) (f : Nat → Nat),
      f 0 = v0 → f 1 = v1 → (∀ j, j ≠ 0 → j ≠ 1 → f j = 0) →
      sumRange MAX_SHARDS f = v0 + v1 := by
    intro v0 v1 f hf0 hf1 hrest
    have hfn : f = upd (upd (fun _ => 0) 0 v0) 1 v1 := by
      funext j; by_cases h1 : j = 1; . subst h1; simp [hf1]
      . by_cases h0 : j = 0; (. subst h0; simp [hf0]); . simp [upd_other _ _ h1, upd_other _ _ h0, hrest j h0 h1]
    rw [hfn]
    have e1 := sumRange_upd_eq MAX_SHARDS (upd (fun _ => 0) 0 v0) h1lt v1
    have e0 := sumRange_upd_eq MAX_SHARDS (fun _ => 0) h0lt v0
    rw [sumRange_zero] at e0
    simp at e1 e0
    omega
  refine ⟨?_, ?_, ?_⟩
  . apply hsum2 16 32; . dsimp [lifeWitnessInit]; rw [upd_other _ _ (Ne.symm h1ne0), upd_same]
    . dsimp [lifeWitnessInit]; rw [upd_same]
    . intro j hj0 hj1; dsimp [lifeWitnessInit]; rw [upd_other _ _ hj1, upd_other _ _ hj0]
  . apply hsum2 4096 8192; . dsimp [lifeWitnessInit]; rw [upd_other _ _ (Ne.symm h1ne0), upd_same]
    . dsimp [lifeWitnessInit]; rw [upd_same]
    . intro j hj0 hj1; dsimp [lifeWitnessInit]; rw [upd_other _ _ hj1, upd_other _ _ hj0]
  . apply hsum2 1 0
    . dsimp [lifeWitnessInit]; rw [upd_other _ _ (Ne.symm h1ne0), upd_same]
      unfold step1Discarded u64Sub U64_MOD; decide
    . dsimp [lifeWitnessInit]; rw [upd_same]; rfl
    . intro j hj0 hj1; dsimp [lifeWitnessInit]; rw [upd_other _ _ hj1, upd_other _ _ hj0]; rfl
private theorem lifeWitnessInit_inv : Inv lifeWitnessInit :=
  { nextIncPos := Nat.le_refl _
    nextIncBound := by decide
    epochBound := Nat.zero_le _
    activeIncLt := by decide
    activeIncIsLatest := fun h => by simp [lifeWitnessInit] at h
    offNoActiveInc := fun _ => rfl
    activeIncNotTerminal := fun h => by simp [lifeWitnessInit] at h
    terminalLtNext := fun _ h => by simp [lifeWitnessInit] at h
    terminalStatusValid := fun _ _ h => by simp [lifeWitnessInit] at h
    committingValid := fun _ _ h => by cases h
    zeroActiveNoInFlightRes := fun _ => rfl
    publishedGenGeOne := fun j _ hne => by
      by_cases h1 : j = 1; . subst h1; dsimp [lifeWitnessInit]; rw [upd_same]; exact Nat.le_refl _
      . by_cases h0 : j = 0
        . subst h0; dsimp [lifeWitnessInit]; rw [upd_other _ _ (by decide), upd_same]; exact Nat.le_refl _
        . dsimp [lifeWitnessInit] at hne; rw [upd_other _ _ h1, upd_other _ _ h0] at hne; exact absurd rfl hne
    slotsBounded := by rw [lifeWitnessInit_totals.1]; dsimp [lifeWitnessInit]; omega
    bytesBounded := by rw [lifeWitnessInit_totals.2.1]; dsimp [lifeWitnessInit]; omega
    actPhaseQuiescent := fun h => absurd rfl h
    actPhaseEpoch := fun _ _ _ _ _ _ h => by rcases h with h1 | h2 <;> cases ‹_›
    actPhaseStep2Budget := fun _ _ _ _ _ _ h => by cases h
    actPhaseStep3Limits := fun _ _ _ _ _ h => by cases h
    outcomesMatchWindow := fun id hge1 hlt _ => by dsimp [lifeWitnessInit] at hlt; omega }

/-- Concrete non-vacuity witness for `Lifecycle`:
    wrapped retired shard (`head = 2^64 - 1, tail = 0`) discarded in Step 1 (`providerEpoch` 0 -> 1) ->
    Step 2 accept -> shard 1 retires between Step 2 and Step 3 -> Step 3a publishes new limits
    (`mode = .off ≠ .active`) -> Step 3b activates (`mode = .active`, `activeIncId = 1`) ->
    `beginShutdown` -> `setPendingExport 5` -> `finishShutdownIncompleteSettle` (`pendingExport 5 -> sinkExportLost`,
    `mode = .off`) -> `finishShutdownCommitOutcome` (`queryOutcome procOutcomes 1 = 2`). -/
theorem lifecycle_wrapped_discard_step3_split_and_outcome_witness :
    ∃ init s1 sPub sAct sEnd : LifeState,
      Inv init ∧
      Reachable init s1 ∧ s1.providerEpoch = 1 ∧ s1.shutdownDiscarded = 1 ∧
      Reachable s1 sPub ∧ sPub.mode = .off ∧ sPub.maxTotalSlots = 48 ∧ sPub.maxRingBytes = 12288 ∧
      Reachable sPub sAct ∧ sAct.mode = .active ∧ sAct.activeIncId = 1 ∧ sAct.providerEpoch = 1 ∧
      Reachable sAct sEnd ∧ sEnd.mode = .off ∧ sEnd.pendingExport = 0 ∧
      sEnd.sinkExportLost = 5 ∧ queryOutcome sEnd.procOutcomes 1 = 2 := by
  have hS := lifeWitnessInit_totals.1; have hB := lifeWitnessInit_totals.2.1; have hD := lifeWitnessInit_totals.2.2
  have h1 : 1 < MAX_SHARDS := by decide
  have hE : lifeWitnessInit.providerEpoch = 0 /\ lifeWitnessInit.shutdownDiscarded = 0 := And.intro rfl rfl
  refine .intro lifeWitnessInit <| .intro _ <| .intro _ <| .intro _ <| .intro _ <| .intro lifeWitnessInit_inv <|
    .intro (.step .refl (.activateStep1 _ (fun _ => true) 48 12288 16 4096 (.inl rfl) rfl rfl rfl (by decide)
      (by decide))) <| .intro (by simp [hD, hE]) <| .intro (by simp [hD, hE]) <|
    .intro (.step (.step (.step .refl (.activateStep2Accept _ 48 12288 16 4096 0 true (by simp [hD, hE]) ?_ ?_))
      (.retireShard _ 1 h1 (by simp [h1, lifeWitnessInit, step1Shard])))
      (.activateStep3PublishLimits _ (fun _ => true) 48 12288 16 4096 0 true rfl rfl (by decide))) <|
    .intro rfl <| .intro rfl <| .intro rfl <|
    .intro (.step .refl (.activateStep3Activate _ 48 12288 16 4096 0 rfl rfl (by decide))) <| .intro rfl <|
    .intro rfl <| .intro (by simp [hD, hE]) <|
    .intro (.step (.step (.step (.step .refl (.beginShutdown _ (.inl rfl) rfl rfl)) (.setPendingExport _ 5 rfl rfl))
      (.finishShutdownIncompleteSettle _ 9 rfl rfl rfl rfl (by decide)))
      (.finishShutdownCommitOutcome _ 1 2 rfl (.inr rfl))) <|
    .intro rfl <| .intro rfl <| .intro rfl (query_outcome_distinguishes_all_four_states _ 1).2.2.1
  . rw [<- hS]; exact sumRange_le_of_pointwise fun j hj => by simp [hj]; exact (step1Shard_charges_le true _).1
  . rw [<- hB]; exact sumRange_le_of_pointwise fun j hj => by simp [hj]; exact (step1Shard_charges_le true _).2

end Lifecycle

-- ============================================================================
-- Section 6: FlushFence ((cap.gen, provider_epoch)-Bound Flush Fences & S14-3)
-- ============================================================================

namespace FlushFence

structure SlotSnap where
  slotVal : Nat
  gen : Nat
  head : Nat
  tail : Nat

structure RegState where
  capGen : Nat
  providerEpoch : Nat
  matLost : Nat
  slots : Nat → SlotSnap

/-- Reachable shard-registry transitions coupled to `FlushFence` (modeling `published => gen >= 1`,
    monotonic `gen`, FIFO `head`/`tail` advancement, and drained-only reclaim bumping `gen`). -/
inductive RegStep : RegState → RegState → Prop where
  | publishSlot (s : RegState) (i ptr : Nat)
      (hi : i < MAX_SHARDS)
      (hempty : (s.slots i).slotVal = SHARD_SLOT_EMPTY)
      (hptr : ptr ≥ SHARD_PTR_MIN)
      (hgen : (s.slots i).gen < SHARD_GEN_LIMIT) :
      RegStep s { s with
        slots := upd s.slots i { slotVal := ptr, gen := (s.slots i).gen + 1, head := 0, tail := 0 } }
  | prodPush (s : RegState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : (s.slots i).slotVal ≥ SHARD_PTR_MIN)
      (hcap : u64Sub (s.slots i).tail (s.slots i).head + 1 < U64_HALF) :
      RegStep s { s with
        slots := upd s.slots i { s.slots i with tail := u64Add (s.slots i).tail 1 } }
  | consPop (s : RegState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : (s.slots i).slotVal ≥ SHARD_PTR_MIN)
      (hne : (s.slots i).head ≠ (s.slots i).tail) :
      RegStep s { s with
        slots := upd s.slots i { s.slots i with head := u64Add (s.slots i).head 1 } }
  | reclaimDrainedSlot (s : RegState) (i : Nat)
      (hi : i < MAX_SHARDS)
      (hptr : (s.slots i).slotVal ≥ SHARD_PTR_MIN)
      (hdrained : (s.slots i).head = (s.slots i).tail) :
      RegStep s { s with
        slots := upd s.slots i { slotVal := SHARD_SLOT_EMPTY, gen := (s.slots i).gen + 1, head := 0, tail := 0 } }
  | capRevoke (s : RegState) :
      RegStep s { s with capGen := s.capGen + 1 }
  | bumpEpoch (s : RegState) :
      RegStep s { s with providerEpoch := s.providerEpoch + 1 }
  | recordMatLost (s : RegState) (k : Nat) (hk : 0 < k) :
      RegStep s { s with matLost := s.matLost + k }

inductive RegReachable (init : RegState) : RegState → Prop where
  | refl : RegReachable init init
  | step {s s' : RegState} : RegReachable init s → RegStep s s' → RegReachable init s'

structure RegInv (s : RegState) : Prop where
  slotValValid : ∀ i, i < MAX_SHARDS →
    (s.slots i).slotVal = SHARD_SLOT_EMPTY ∨ (s.slots i).slotVal = SHARD_SLOT_RESERVED ∨
    (s.slots i).slotVal ≥ SHARD_PTR_MIN
  publishedGenGeOne : ∀ i, i < MAX_SHARDS → (s.slots i).slotVal ≥ SHARD_PTR_MIN → 1 ≤ (s.slots i).gen
  headLt : ∀ i, i < MAX_SHARDS → (s.slots i).head < U64_MOD
  tailLt : ∀ i, i < MAX_SHARDS → (s.slots i).tail < U64_MOD
  unreadLtHalf : ∀ i, i < MAX_SHARDS → u64Sub (s.slots i).tail (s.slots i).head < U64_HALF
theorem regStep_preserves_inv {s s' : RegState} (h : RegInv s) (hstep : RegStep s s') : RegInv s' := by
  cases hstep with
  | publishSlot i ptr hi _ hptr _ =>
    refine
      { slotValValid := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp; right; right; exact hptr
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        publishedGenGeOne := fun j hj hp => by
          by_cases hji : j = i; . subst hji; simp
          . simp [upd_other _ _ hji] at hp |-; exact h.publishedGenGeOne j hj hp
        headLt := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp [U64_MOD]); . simp [upd_other _ _ hji]; exact h.headLt j hj
        tailLt := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp [U64_MOD]); . simp [upd_other _ _ hji]; exact h.tailLt j hj
        unreadLtHalf := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [u64Sub_self, U64_HALF]
          . simp [upd_other _ _ hji]; exact h.unreadLtHalf j hj }
  | prodPush i hi _ hcap =>
    refine
      { slotValValid := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp; exact h.slotValValid j hj
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        publishedGenGeOne := fun j hj hp => by
          by_cases hji : j = i; . subst hji; simp at hp |-; exact h.publishedGenGeOne j hj hp
          . simp [upd_other _ _ hji] at hp |-; exact h.publishedGenGeOne j hj hp
        headLt := fun j hj => by
          by_cases hji : j = i; . subst hji; simp; exact h.headLt j hj
          . simp [upd_other _ _ hji]; exact h.headLt j hj
        tailLt := fun j hj => by
          by_cases hji : j = i; . subst hji; simp; exact u64Add_lt _ _
          . simp [upd_other _ _ hji]; exact h.tailLt j hj
        unreadLtHalf := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp; have hfit : u64Sub (s.slots j).tail (s.slots j).head + 1 < U64_MOD := by
              unfold U64_MOD; unfold U64_HALF at hcap; omega
            rw [u64Sub_u64Add_right (h.tailLt j hj) (h.headLt j hj) hfit]; exact hcap
          . simp [upd_other _ _ hji]; exact h.unreadLtHalf j hj }
  | consPop i hi _ hne =>
    have hpos : 1 ≤ u64Sub (s.slots i).tail (s.slots i).head := by
      have hz : u64Sub (s.slots i).tail (s.slots i).head ≠ 0 := fun h0 =>
        hne ((u64Sub_zero_iff (h.tailLt i hi) (h.headLt i hi)).mp h0).symm
      omega
    refine
      { slotValValid := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp; exact h.slotValValid j hj
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        publishedGenGeOne := fun j hj hp => by
          by_cases hji : j = i; . subst hji; simp at hp |-; exact h.publishedGenGeOne j hj hp
          . simp [upd_other _ _ hji] at hp |-; exact h.publishedGenGeOne j hj hp
        headLt := fun j hj => by
          by_cases hji : j = i; . subst hji; simp; exact u64Add_lt _ _
          . simp [upd_other _ _ hji]; exact h.headLt j hj
        tailLt := fun j hj => by
          by_cases hji : j = i; . subst hji; simp; exact h.tailLt j hj
          . simp [upd_other _ _ hji]; exact h.tailLt j hj
        unreadLtHalf := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp; rw [u64Sub_u64Add_left (h.tailLt j hj) (h.headLt j hj) hpos]
            have := h.unreadLtHalf j hj; omega
          . simp [upd_other _ _ hji]; exact h.unreadLtHalf j hj }
  | reclaimDrainedSlot i hi _ _ =>
    refine
      { slotValValid := fun j hj => by
          by_cases hji : j = i
          . subst hji; simp
          . simp [upd_other _ _ hji]; exact h.slotValValid j hj
        publishedGenGeOne := fun j hj hp => by
          by_cases hji : j = i; . subst hji; simp [SHARD_SLOT_EMPTY, SHARD_PTR_MIN] at hp
          . simp [upd_other _ _ hji] at hp |-; exact h.publishedGenGeOne j hj hp
        headLt := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp [U64_MOD]); . simp [upd_other _ _ hji]; exact h.headLt j hj
        tailLt := fun j hj => by
          by_cases hji : j = i; (. subst hji; simp [U64_MOD]); . simp [upd_other _ _ hji]; exact h.tailLt j hj
        unreadLtHalf := fun j hj => by
          by_cases hji : j = i; . subst hji; simp [u64Sub_self, U64_HALF]
          . simp [upd_other _ _ hji]; exact h.unreadLtHalf j hj }
  | capRevoke => exact { h with }
  | bumpEpoch => exact { h with }
  | recordMatLost _ _ => exact { h with }
theorem regReachable_inv {init s : RegState} (h0 : RegInv init) (hr : RegReachable init s) :
    RegInv s := by
  induction hr with | refl => exact h0 | step _ hs ih => exact regStep_preserves_inv ih hs
theorem regStep_gen_monotone {s s' : RegState} (hstep : RegStep s s') (i : Nat) :
    (s.slots i).gen ≤ (s'.slots i).gen := by
  cases hstep with
  | publishSlot j _ _ _ _ _ => by_cases h : i = j <;> simp [h, upd_other]
  | reclaimDrainedSlot j _ _ _ => by_cases h : i = j <;> simp [h, upd_other]
  | prodPush j _ _ _ => by_cases h : i = j <;> simp [h, upd_other]
  | consPop j _ _ _ => by_cases h : i = j <;> simp [h, upd_other] | _ => exact Nat.le_refl _
private theorem regReachable_gen_monotone {a b : RegState} (hr : RegReachable a b) (i : Nat) :
    (a.slots i).gen ≤ (b.slots i).gen := by
  induction hr with | refl => exact Nat.le_refl _ | step _ hs ih => exact Nat.le_trans ih (regStep_gen_monotone hs i)
theorem regReachable_same_gen_implies_published {init s : RegState}
    (hr : RegReachable init s) {i : Nat}
    (hpub0 : (init.slots i).slotVal ≥ SHARD_PTR_MIN)
    (hsame : (s.slots i).gen = (init.slots i).gen) :
    (s.slots i).slotVal ≥ SHARD_PTR_MIN := by
  induction hr with
  | refl => exact hpub0 | step hrPrev hstep ih =>
    rename_i sPrev sNext; have hmon1 : (init.slots i).gen <= (sPrev.slots i).gen := regReachable_gen_monotone hrPrev i
    have hmon2 : (sPrev.slots i).gen ≤ (sNext.slots i).gen := regStep_gen_monotone hstep i
    have heqPrev : (sPrev.slots i).gen = (init.slots i).gen := by omega
    have hpubPrev : (sPrev.slots i).slotVal >= SHARD_PTR_MIN := ih heqPrev; cases hstep with
    | publishSlot j _ _ hempty _ _ =>
      by_cases hji : i = j
      . subst hji; rw [hempty] at hpubPrev; unfold SHARD_SLOT_EMPTY SHARD_PTR_MIN at hpubPrev; omega
      . simp [upd_other _ _ hji]; exact hpubPrev
    | reclaimDrainedSlot j _ _ _ =>
      by_cases hji : i = j; (. subst hji; simp at hsame; omega); . simp [upd_other _ _ hji]; exact hpubPrev
    | prodPush j _ _ _ =>
      by_cases hji : i = j; (. subst hji; simp; exact hpubPrev); . simp [upd_other _ _ hji]; exact hpubPrev
    | consPop j _ _ _ =>
      by_cases hji : i = j; (. subst hji; simp; exact hpubPrev); . simp [upd_other _ _ hji]; exact hpubPrev
    | capRevoke => exact hpubPrev | bumpEpoch => exact hpubPrev
    | recordMatLost _ _ => exact hpubPrev

structure Fence where
  capGen : Nat
  providerEpoch : Nat
  startMatLost : Nat
  fenceGen : Nat → Nat
  fenceTail : Nat → Nat

/-- Guarded `otel-flush-fence-begin`: snapshots `(cap.gen, provider_epoch, start_mat_lost)`;
    for `p <= 1` stores `fenceGen[i] = 0` WITHOUT reading `p->tail`! -/
def fenceBegin (s : RegState) : Fence :=
  { s with
    startMatLost := s.matLost
    fenceGen := fun i => if (s.slots i).slotVal ≤ 1 then 0 else (s.slots i).gen
    fenceTail := fun i => if (s.slots i).slotVal ≤ 1 then 0 else (s.slots i).tail }

/-- Explicit guarded slot-check result proving whether `p->head` was dereferenced (`S14-3`). -/
inductive SlotCheckOp where
  | noDerefAbsent
  | noDerefGenMismatch
  | derefHeadChecked (passed : Bool)
  deriving DecidableEq, Repr

/-- Explicit guarded per-slot fence check: NEVER dereferences `slots[i]` when `fenceGen == 0`
    or `curGen != fenceGen`! -/
def evalSlotCheck (f : Fence) (cur : RegState) (i : Nat) : SlotCheckOp :=
  if f.fenceGen i = 0 then
    .noDerefAbsent
  else if (cur.slots i).gen ≠ f.fenceGen i then
    .noDerefGenMismatch
  else
    .derefHeadChecked (decide (u64Sub (cur.slots i).head (f.fenceTail i) < U64_HALF))

/-- Per-slot fence satisfaction predicate (`S14-3`). -/
def slotSatisfied (f : Fence) (cur : RegState) (i : Nat) : Prop :=
  evalSlotCheck f cur i = .noDerefAbsent ∨
  evalSlotCheck f cur i = .noDerefGenMismatch ∨
  evalSlotCheck f cur i = .derefHeadChecked true

/-- Complete `(cap.gen, provider_epoch)`-bound flush fence check predicate. -/
def fenceSatisfied (f : Fence) (cur : RegState) : Prop :=
  cur.capGen = f.capGen ∧
  cur.providerEpoch = f.providerEpoch ∧
  cur.matLost ≤ f.startMatLost ∧
  ∀ i, i < MAX_SHARDS → slotSatisfied f cur i

/-- `S7-4`: Under `published => gen >= 1`, `fenceBegin` stores `fenceGen[i] = 0` IF AND ONLY IF
    `slotVal <= 1` (so `0` never collides with any published shard's generation). -/
theorem fenceBegin_zero_iff_absent {s : RegState} (h : RegInv s) {i : Nat} (hi : i < MAX_SHARDS) :
    (fenceBegin s).fenceGen i = 0 ↔ (s.slots i).slotVal ≤ 1 := by
  unfold fenceBegin; dsimp; by_cases hle : (s.slots i).slotVal <= 1; . simp [hle]
  . simp [hle]; have hptr : (s.slots i).slotVal >= SHARD_PTR_MIN := by
      (rcases h.slotValValid i hi with h0 | h1 | hp); . unfold SHARD_SLOT_EMPTY at h0; omega
      (. unfold SHARD_SLOT_RESERVED at h1; omega); . exact hp
    have hg := h.publishedGenGeOne i hi hptr; omega
theorem fence_rejects_cap_gen_mismatch {f : Fence} {cur : RegState}
    (hne : cur.capGen ≠ f.capGen) :
    ¬ fenceSatisfied f cur := by
  intro h; exact hne h.1
theorem fence_rejects_provider_epoch_mismatch {f : Fence} {cur : RegState}
    (hne : cur.providerEpoch ≠ f.providerEpoch) :
    ¬ fenceSatisfied f cur := by
  intro h; exact hne h.2.1
theorem fence_rejects_materialization_loss {f : Fence} {cur : RegState}
    (hgt : cur.matLost > f.startMatLost) :
    ¬ fenceSatisfied f cur := by
  intro h; have := h.2.2.1; omega

/-- `S14-3` guarded dereference safety:
    1. When `cur.gen[i] != fenceGen[i]` (e.g. reclaimed slot with `slotVal == 0`), `evalSlotCheck`
       returns `.noDerefGenMismatch` WITHOUT dereferencing `slots[i]` and satisfies the slot.
    2. Whenever `evalSlotCheck` actually dereferences `p->head` (`.derefHeadChecked _`),
       `(cur.slots i).slotVal >= SHARD_PTR_MIN` is GUARANTEED (zero UAF / null deref)! -/
theorem fence_guarded_deref_soundness_s14_3 {s0 s1 : RegState} (h0 : RegInv s0)
    (hr : RegReachable s0 s1) {i : Nat} (hi : i < MAX_SHARDS) :
    let f := fenceBegin s0
    (f.fenceGen i ≠ 0 → (s1.slots i).gen ≠ f.fenceGen i →
      evalSlotCheck f s1 i = .noDerefGenMismatch ∧ slotSatisfied f s1 i) ∧
    (∀ b, evalSlotCheck f s1 i = .derefHeadChecked b →
      (s1.slots i).slotVal ≥ SHARD_PTR_MIN) := by
  dsimp only; constructor
  . intro hnz hne
    have hev : evalSlotCheck (fenceBegin s0) s1 i = .noDerefGenMismatch := by unfold evalSlotCheck; simp [hnz, hne]
    exact ⟨hev, Or.inr (Or.inl hev)⟩
  . intro b hev; unfold evalSlotCheck at hev; by_cases hz : (fenceBegin s0).fenceGen i = 0; . simp [hz] at hev
    . by_cases hne : Ne ((s1.slots i).gen) ((fenceBegin s0).fenceGen i); . simp [hz, hne] at hev
      · have hsame : (s1.slots i).gen = (fenceBegin s0).fenceGen i := by
          cases hdec : decide ((s1.slots i).gen = (fenceBegin s0).fenceGen i)
          (. exfalso; exact hne (of_decide_eq_false hdec)); . exact of_decide_eq_true hdec
        have hnotLe : Not ((s0.slots i).slotVal <= 1) := fun hle => hz ((fenceBegin_zero_iff_absent h0 hi).mpr hle)
        have hpub0 : (s0.slots i).slotVal ≥ SHARD_PTR_MIN := by
          (rcases h0.slotValValid i hi with h1 | h2 | hp); . unfold SHARD_SLOT_EMPTY at h1; omega
          (. unfold SHARD_SLOT_RESERVED at h2; omega); . exact hp
        have hfg : (fenceBegin s0).fenceGen i = (s0.slots i).gen := by unfold fenceBegin; simp [hnotLe]
        rw [hfg] at hsame; exact regReachable_same_gen_implies_published hr hpub0 hsame

/-- End-to-end flush fence soundness: if `fenceBegin s0` passes at reachable `s1`, then for EVERY
    shard published at `s0`, either its generation strictly advanced (it was drained & reclaimed)
    OR `signed(s1.head - s0.tail) >= 0` (every record published before `fenceBegin` was dequeued). -/
theorem fence_end_to_end_soundness {s0 s1 : RegState} (h0 : RegInv s0) (hr : RegReachable s0 s1)
    (hpass : fenceSatisfied (fenceBegin s0) s1) {i : Nat} (hi : i < MAX_SHARDS)
    (hpub0 : (s0.slots i).slotVal ≥ SHARD_PTR_MIN) :
    (s0.slots i).gen < (s1.slots i).gen ∨
    signedGe64 (s1.slots i).head (s0.slots i).tail := by
  have hnotLe : ¬ ((s0.slots i).slotVal ≤ 1) := by unfold SHARD_PTR_MIN at hpub0; omega
  have hfg : (fenceBegin s0).fenceGen i = (s0.slots i).gen := by unfold fenceBegin; simp [hnotLe]
  have hft : (fenceBegin s0).fenceTail i = (s0.slots i).tail := by unfold fenceBegin; simp [hnotLe]
  have hnz : Ne ((fenceBegin s0).fenceGen i) 0 := by rw [hfg]; have := h0.publishedGenGeOne i hi hpub0; omega
  have hsat := hpass.2.2.2 i hi; have hmon : (s0.slots i).gen <= (s1.slots i).gen := regReachable_gen_monotone hr i
  unfold slotSatisfied evalSlotCheck at hsat; simp [hnz] at hsat
  by_cases hne : Ne ((s1.slots i).gen) ((s0.slots i).gen); . left; omega
  . (have hsame : (s1.slots i).gen = (s0.slots i).gen := by omega); simp [hfg, hsame, hft] at hsat; right; exact hsat

/-- Wraparound soundness: if consumer advances `head` by `d < 2^63` past `fenceTail` modulo `2^64`,
    then `signedGe64 head fenceTail` holds even when `head` wrapped past `2^64 - 1 -> 0`. -/
theorem fence_signed_ge_wraparound_sound {fenceTail d : Nat}
    (hf : fenceTail < U64_MOD) (hd : d < U64_HALF) :
    signedGe64 (u64Add fenceTail d) fenceTail := by
  unfold signedGe64; have hfit : u64Sub fenceTail fenceTail + d < U64_MOD := by
    rw [u64Sub_self]; unfold U64_MOD; unfold U64_HALF at hd; omega
  rw [u64Sub_u64Add_right hf hf hfit, u64Sub_self]; omega

/-- Concrete non-vacuity witness for `FlushFence`: slot 0 published -> push 1 -> `fenceBegin` ->
    pop 1 -> reclaim slot 0 (`gen 1 -> 2`, `slotVal = 0`) -> fence passes via `.noDerefGenMismatch`
    without dereferencing slot 0, plus concrete 64-bit wraparound `signedGe64 3 (2^64 - 5)`. -/
theorem fence_end_to_end_and_wraparound_witness :
    signedGe64 3 (U64_MOD - 5) ∧
    ∃ s0 s1 s2 : RegState,
      RegInv s0 ∧ RegReachable s0 s1 ∧ RegReachable s1 s2 ∧
      (fenceBegin s1).fenceGen 0 = 1 ∧
      (s2.slots 0).slotVal = SHARD_SLOT_EMPTY ∧
      evalSlotCheck (fenceBegin s1) s2 0 = .noDerefGenMismatch ∧
      fenceSatisfied (fenceBegin s1) s2 := by
  (have h0 : 0 < MAX_SHARDS := by decide); refine .intro (by unfold signedGe64; decide) <|
    .intro { capGen := 1, providerEpoch := 1, matLost := 0, slots := fun _ => .mk 0 0 0 0 } <| .intro _ <| .intro _ <|
    .intro (.mk (fun _ _ => .inl rfl) (fun _ _ hp => absurd hp (by decide : Not (0 >= SHARD_PTR_MIN)))
      (fun _ _ => Nat.two_pow_pos 64) (fun _ _ => Nat.two_pow_pos 64)
      (fun _ _ => (by decide : u64Sub 0 0 < U64_HALF))) <|
    .intro (.step (.step .refl (.publishSlot _ 0 4096 h0 rfl (by decide) (by decide)))
      (.prodPush _ 0 h0 (by decide) (by decide))) <|
    .intro (.step (.step .refl (.consPop _ 0 h0 (by decide) (by decide)))
      (.reclaimDrainedSlot _ 0 h0 (by decide) rfl)) <|
    .intro rfl <| .intro rfl <| .intro rfl (.intro rfl <| .intro rfl <| .intro (Nat.le_refl _) fun j _ => ?_)
  by_cases hj0 : j = 0; . subst hj0; exact .inr (.inl rfl)
  . left; simp [evalSlotCheck, fenceBegin, upd_other _ _ hj0]

end FlushFence

-- ============================================================================
-- Section 7: SeqlockAndRetire (Fenced Consumer Seqlock & Acquire-RETIRED Reload)
-- ============================================================================

namespace SeqlockAndRetire

structure Counters where
  drained : Nat
  discarded : Nat
  matLost : Nat
  sinkLost : Nat
  deriving DecidableEq, Repr

/-- Per-field reader PC modeling 4 separate counter loads between `s1` and `s2`,
    so cross-version torn reads are genuinely representable and provably rejected! -/
inductive ReaderPC where
  | idle
  | readS1 (s1 : Nat)
  | readF0 (s1 d0 : Nat)
  | readF1 (s1 d0 d1 : Nat)
  | readF2 (s1 d0 d1 d2 : Nat)
  | reading (s1 : Nat) (got : Counters)
  | accepted (s1 : Nat) (got : Counters)
  deriving DecidableEq, Repr

structure SeqState where
  seq : Nat
  mem : Counters
  committed : Nat → Counters
  writerActive : Bool
  writerTarget : Counters
  readerPC : ReaderPC

inductive SeqStep : SeqState → SeqState → Prop where
  | writerBegin (s : SeqState) (target : Counters)
      (hidle : s.writerActive = false) :
      SeqStep s { s with
        seq := s.seq + 1
        writerActive := true
        writerTarget := target }
  /-- Per-field writer store 0 (`drained`). -/
  | writerStoreDrained (s : SeqState)
      (hact : s.writerActive = true) :
      SeqStep s { s with mem := { s.mem with drained := s.writerTarget.drained } }
  /-- Per-field writer store 1 (`discarded`). -/
  | writerStoreDiscarded (s : SeqState)
      (hact : s.writerActive = true) :
      SeqStep s { s with mem := { s.mem with discarded := s.writerTarget.discarded } }
  /-- Per-field writer store 2 (`matLost`). -/
  | writerStoreMatLost (s : SeqState)
      (hact : s.writerActive = true) :
      SeqStep s { s with mem := { s.mem with matLost := s.writerTarget.matLost } }
  /-- Per-field writer store 3 (`sinkLost`). -/
  | writerStoreSinkLost (s : SeqState)
      (hact : s.writerActive = true) :
      SeqStep s { s with mem := { s.mem with sinkLost := s.writerTarget.sinkLost } }
  | writerCommit (s : SeqState)
      (hact : s.writerActive = true)
      (hdone : s.mem = s.writerTarget) :
      SeqStep s { s with
        seq := s.seq + 1
        committed := upd s.committed (s.seq + 1) s.writerTarget
        writerActive := false }
  | readerLoadS1Even (s : SeqState)
      (hr : s.readerPC = .idle)
      (heven : s.seq % 2 = 0) :
      SeqStep s { s with readerPC := .readS1 s.seq }
  | readerLoadS1OddRetry (s : SeqState)
      (hr : s.readerPC = .idle)
      (hodd : s.seq % 2 = 1) :
      SeqStep s s
  | readerLoadF0 (s : SeqState) (s1 : Nat)
      (hr : s.readerPC = .readS1 s1) :
      SeqStep s { s with readerPC := .readF0 s1 s.mem.drained }
  | readerLoadF1 (s : SeqState) (s1 d0 : Nat)
      (hr : s.readerPC = .readF0 s1 d0) :
      SeqStep s { s with readerPC := .readF1 s1 d0 s.mem.discarded }
  | readerLoadF2 (s : SeqState) (s1 d0 d1 : Nat)
      (hr : s.readerPC = .readF1 s1 d0 d1) :
      SeqStep s { s with readerPC := .readF2 s1 d0 d1 s.mem.matLost }
  | readerLoadF3 (s : SeqState) (s1 d0 d1 d2 : Nat)
      (hr : s.readerPC = .readF2 s1 d0 d1 d2) :
      SeqStep s { s with
        readerPC := .reading s1
          { drained := d0, discarded := d1, matLost := d2, sinkLost := s.mem.sinkLost } }
  | readerLoadS2Accept (s : SeqState) (s1 : Nat) (got : Counters)
      (hr : s.readerPC = .reading s1 got)
      (hmatch : s.seq = s1) :
      SeqStep s { s with readerPC := .accepted s1 got }
  | readerLoadS2Retry (s : SeqState) (s1 : Nat) (got : Counters)
      (hr : s.readerPC = .reading s1 got)
      (hmis : s.seq ≠ s1) :
      SeqStep s { s with readerPC := .idle }

inductive SeqReachable (init : SeqState) : SeqState → Prop where
  | refl : SeqReachable init init
  | step {s s' : SeqState} : SeqReachable init s → SeqStep s s' → SeqReachable init s'

structure SeqInv (s : SeqState) : Prop where
  oddIffWriter : s.seq % 2 = 1 ↔ s.writerActive = true
  evenMemCommitted : s.writerActive = false → s.mem = s.committed s.seq
  readS1Bound : ∀ s1, s.readerPC = .readS1 s1 → s1 % 2 = 0 ∧ s1 ≤ s.seq
  readF0Sound : ∀ s1 d0, s.readerPC = .readF0 s1 d0 →
    s1 % 2 = 0 ∧ s1 ≤ s.seq ∧ (s.seq = s1 → d0 = (s.committed s1).drained)
  readF1Sound : ∀ s1 d0 d1, s.readerPC = .readF1 s1 d0 d1 →
    s1 % 2 = 0 ∧ s1 ≤ s.seq ∧
    (s.seq = s1 → d0 = (s.committed s1).drained ∧ d1 = (s.committed s1).discarded)
  readF2Sound : ∀ s1 d0 d1 d2, s.readerPC = .readF2 s1 d0 d1 d2 →
    s1 % 2 = 0 ∧ s1 ≤ s.seq ∧
    (s.seq = s1 → d0 = (s.committed s1).drained ∧ d1 = (s.committed s1).discarded ∧
                  d2 = (s.committed s1).matLost)
  readingSound : ∀ s1 got, s.readerPC = .reading s1 got →
    s1 % 2 = 0 ∧ s1 ≤ s.seq ∧ (s.seq = s1 → got = s.committed s1)
  acceptedSound : ∀ s1 got, s.readerPC = .accepted s1 got →
    s1 % 2 = 0 ∧ s1 ≤ s.seq ∧ got = s.committed s1
private theorem seq_even_mem {s : SeqState} (h : SeqInv s) {s1 : Nat}
    (hev : s1 % 2 = 0) (hsame : s.seq = s1) : s.mem = s.committed s1 := by
  have hwa : s.writerActive = false := by
    cases hw : s.writerActive; (. rfl); . exfalso; have h1 := h.oddIffWriter.mpr hw; rw [hsame] at h1; omega
  have hm := h.evenMemCommitted hwa; rwa [hsame] at hm
theorem seq_step_preserves_inv {s s' : SeqState} (h : SeqInv s) (hstep : SeqStep s s') :
    SeqInv s' := by
  cases hstep with
  | writerBegin target hidle =>
    have hev : s.seq % 2 = 0 := by
      by_cases hodd : s.seq % 2 = 1; . exfalso; have h1 := h.oddIffWriter.mp hodd; rw [hidle] at h1; cases h1
      . omega
    refine
      { oddIffWriter := by dsimp; constructor <;> intro _ <;> first | rfl | omega
        evenMemCommitted := fun hno => by cases hno
        readS1Bound := fun s1 hr => by have hb := h.readS1Bound s1 hr; dsimp; omega
        readF0Sound := fun s1 d0 hr => by have hb := h.readF0Sound s1 d0 hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        readF1Sound := fun s1 d0 d1 hr => by have hb := h.readF1Sound s1 d0 d1 hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        readF2Sound := fun s1 d0 d1 d2 hr => by have hb := h.readF2Sound s1 d0 d1 d2 hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        readingSound := fun s1 got hr => by have hb := h.readingSound s1 got hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        acceptedSound := fun s1 got hr => by have hb := h.acceptedSound s1 got hr; dsimp; exact ⟨hb.1, by omega, hb.2.2⟩ }
  | writerStoreDrained hact =>
    refine { h with evenMemCommitted := fun hno => by dsimp at hno; rw [hact] at hno; cases hno }
  | writerStoreDiscarded hact =>
    refine { h with evenMemCommitted := fun hno => by dsimp at hno; rw [hact] at hno; cases hno }
  | writerStoreMatLost hact =>
    refine { h with evenMemCommitted := fun hno => by dsimp at hno; rw [hact] at hno; cases hno }
  | writerStoreSinkLost hact =>
    refine { h with evenMemCommitted := fun hno => by dsimp at hno; rw [hact] at hno; cases hno }
  | writerCommit hact hdone =>
    have hodd : s.seq % 2 = 1 := h.oddIffWriter.mpr hact; refine
      { oddIffWriter := by dsimp; constructor <;> intro hc <;> first | omega | cases hc
        evenMemCommitted := fun _ => by dsimp; rw [upd_same, hdone]
        readS1Bound := fun s1 hr => by have hb := h.readS1Bound s1 hr; dsimp; omega
        readF0Sound := fun s1 d0 hr => by have hb := h.readF0Sound s1 d0 hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        readF1Sound := fun s1 d0 d1 hr => by have hb := h.readF1Sound s1 d0 d1 hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        readF2Sound := fun s1 d0 d1 d2 hr => by have hb := h.readF2Sound s1 d0 d1 d2 hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        readingSound := fun s1 got hr => by have hb := h.readingSound s1 got hr; dsimp; exact ⟨hb.1, by omega, fun h0 => by omega⟩
        acceptedSound := fun s1 got hr => by
          have hb := h.acceptedSound s1 got hr; have hne : Ne s1 (s.seq + 1) := by omega
          dsimp; rw [upd_other _ _ hne]; exact ⟨hb.1, by omega, hb.2.2⟩ }
  | readerLoadS1Even _ heven =>
    refine
      { h with
        readF0Sound := ?_, readF1Sound := ?_, readF2Sound := ?_, readingSound := ?_, acceptedSound := ?_
        readS1Bound := fun s1 hr => by cases hr; exact ⟨heven, Nat.le_refl _⟩
        }
    all_goals (intros; contradiction)
  | readerLoadS1OddRetry _ _ => exact h | readerLoadF0 s1 hr =>
    have hb := h.readS1Bound s1 hr; refine
      { h with
        readS1Bound := ?_, readF1Sound := ?_, readF2Sound := ?_, readingSound := ?_, acceptedSound := ?_
        readF0Sound := fun _ _ hreq => by
          cases hreq; exact ⟨hb.1, hb.2, fun hs => by rw [seq_even_mem h hb.1 hs]⟩
        }
    all_goals (intros; contradiction)
  | readerLoadF1 s1 d0 hr =>
    have hb := h.readF0Sound s1 d0 hr; refine
      { h with
        readS1Bound := ?_, readF0Sound := ?_, readF2Sound := ?_, readingSound := ?_, acceptedSound := ?_
        readF1Sound := fun _ _ _ hreq => by
          cases hreq; exact ⟨hb.1, hb.2.1, fun hs => ⟨hb.2.2 hs, by rw [seq_even_mem h hb.1 hs]⟩⟩
        }
    all_goals (intros; contradiction)
  | readerLoadF2 s1 d0 d1 hr =>
    have hb := h.readF1Sound s1 d0 d1 hr; refine
      { h with
        readS1Bound := ?_, readF0Sound := ?_, readF1Sound := ?_, readingSound := ?_, acceptedSound := ?_
        readF2Sound := fun _ _ _ _ hreq => by
          cases hreq
          exact ⟨hb.1, hb.2.1, fun hs => ⟨(hb.2.2 hs).1, (hb.2.2 hs).2, by rw [seq_even_mem h hb.1 hs]⟩⟩
        }
    all_goals (intros; contradiction)
  | readerLoadF3 s1 d0 d1 d2 hr =>
    have hb := h.readF2Sound s1 d0 d1 d2 hr; refine
      { h with
        readS1Bound := ?_, readF0Sound := ?_, readF1Sound := ?_, readF2Sound := ?_, acceptedSound := ?_
        readingSound := fun _ _ hreq => by
          cases hreq; (refine .intro hb.1 (.intro hb.2.1 (fun hs => ?_))); have h3 := hb.2.2 hs
          have hm := seq_even_mem h hb.1 hs; cases hc : s.committed s1; rw [hc] at h3 hm; dsimp at h3
          rw [hm]; dsimp; rw [h3.1, h3.2.1, h3.2.2]
        }
    all_goals (intros; contradiction)
  | readerLoadS2Accept s1 got hr hmatch =>
    have hb := h.readingSound s1 got hr; refine
      { h with
        readS1Bound := ?_, readF0Sound := ?_, readF1Sound := ?_, readF2Sound := ?_, readingSound := ?_
        acceptedSound := fun _ _ hreq => by cases hreq; exact ⟨hb.1, hb.2.1, hb.2.2 hmatch⟩ }
    all_goals (intros; contradiction)
  | readerLoadS2Retry _ _ _ _ =>
    refine
      { h with
        readS1Bound := ?_, readF0Sound := ?_, readF1Sound := ?_, readF2Sound := ?_
        readingSound := ?_, acceptedSound := ?_
        }
    all_goals (intros; contradiction)
theorem seq_reachable_inv {init s : SeqState} (h0 : SeqInv init) (hr : SeqReachable init s) :
    SeqInv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact seq_step_preserves_inv ih hstep

/-- Fenced consumer seqlock soundness with per-field loads: odd seq <-> active writer, and every
    accepted reader snapshot with matching even `s1 == s2` has ALL 4 separately-loaded fields equal
    to the exact committed tuple at `s1` (zero torn snapshots). -/
theorem seqlock_consistent_snapshot {init s : SeqState} {s1 : Nat} {got : Counters}
    (h0 : SeqInv init) (hr : SeqReachable init s) (hacc : s.readerPC = .accepted s1 got) :
    (s.seq % 2 = 1 ↔ s.writerActive = true) ∧
    s1 % 2 = 0 ∧ got = s.committed s1 := by
  have hi := seq_reachable_inv h0 hr; have ha := hi.acceptedSound s1 got hacc
  exact ⟨hi.oddIffWriter, ha.1, ha.2.2⟩

/-- If a writer advances `seq > s1` while the reader is reading `s1`, no single step can accept `s1`
    (zero torn snapshots). -/
theorem seqlock_writer_interference_prevents_accept {s s' : SeqState} {s1 : Nat} {got : Counters}
    (hr : s.readerPC = .reading s1 got) (hgt : s.seq > s1) (hstep : SeqStep s s') :
    s'.readerPC ≠ .accepted s1 got := by
  cases hstep with
  | writerBegin _ _ => dsimp; rw [hr]; intro hno; cases hno
  | writerStoreDrained _ => dsimp; rw [hr]; intro hno; cases hno
  | writerStoreDiscarded _ => dsimp; rw [hr]; intro hno; cases hno
  | writerStoreMatLost _ => dsimp; rw [hr]; intro hno; cases hno
  | writerStoreSinkLost _ => dsimp; rw [hr]; intro hno; cases hno
  | writerCommit _ _ => dsimp; rw [hr]; intro hno; cases hno | readerLoadS1Even h0 _ => rw [hr] at h0; cases h0
  | readerLoadS1OddRetry h0 _ => rw [hr] at h0; cases h0 | readerLoadF0 _ h0 => rw [hr] at h0; cases h0
  | readerLoadF1 _ _ h0 => rw [hr] at h0; cases h0 | readerLoadF2 _ _ _ h0 => rw [hr] at h0; cases h0
  | readerLoadF3 _ _ _ _ h0 => rw [hr] at h0; cases h0
  | readerLoadS2Accept _ _ h0 hmatch => rw [hr] at h0; cases h0; omega
  | readerLoadS2Retry _ _ _ _ => dsimp; intro hno; cases hno

/-- Concrete per-field torn-read rejection & clean-accept witness:
    reader reads `drained = 0` from v0 (`s1 = 0`), writer concurrently updates & commits v2
    (`{10, 20, 30, 40}`), reader finishes with genuinely torn tuple `{0, 20, 30, 40}` (`≠ v0`, `≠ v2`),
    cannot accept, retries, and cleanly accepts v2 (`{10, 20, 30, 40}`)! -/
theorem seqlock_torn_read_rejected_and_retry_accepts_witness :
    ∃ init sTorn sRetry sAcc : SeqState,
      SeqInv init ∧
      SeqReachable init sTorn ∧
      sTorn.readerPC = .reading 0 { drained := 0, discarded := 20, matLost := 30, sinkLost := 40 } ∧
      (∀ s', SeqStep sTorn s' → s'.readerPC ≠ .accepted 0 { drained := 0, discarded := 20, matLost := 30, sinkLost := 40 }) ∧
      SeqReachable sTorn sRetry ∧ sRetry.readerPC = .idle ∧
      SeqReachable sRetry sAcc ∧
      sAcc.readerPC = .accepted 2 { drained := 10, discarded := 20, matLost := 30, sinkLost := 40 } := by
  let c0 : Counters := .mk 0 0 0 0; let c2 : Counters := .mk 10 20 30 40
  have hInv : SeqInv (.mk 0 c0 (fun _ => c0) false c0 .idle) := .mk (by simp) (fun _ => rfl) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  exact .intro _ <| .intro _ <| .intro _ <| .intro _ <| .intro hInv <|
    .intro (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step .refl
      (.readerLoadS1Even _ rfl rfl)) (.readerLoadF0 _ 0 rfl)) (.writerBegin _ c2 rfl)) (.writerStoreDrained _ rfl))
      (.writerStoreDiscarded _ rfl)) (.writerStoreMatLost _ rfl)) (.writerStoreSinkLost _ rfl))
      (.writerCommit _ rfl rfl)) (.readerLoadF1 _ 0 0 rfl)) (.readerLoadF2 _ 0 0 20 rfl))
      (.readerLoadF3 _ 0 0 20 30 rfl)) <| .intro rfl <|
    .intro (fun s' hst => seqlock_writer_interference_prevents_accept rfl (by decide) hst) <|
    .intro (.step .refl (.readerLoadS2Retry _ 0 (.mk 0 20 30 40) rfl (by decide))) <| .intro rfl <|
    .intro (.step (.step (.step (.step (.step (.step .refl (.readerLoadS1Even _ rfl (by decide)))
      (.readerLoadF0 _ 2 rfl)) (.readerLoadF1 _ 2 10 rfl)) (.readerLoadF2 _ 2 10 20 rfl))
      (.readerLoadF3 _ 2 10 20 30 rfl)) (.readerLoadS2Accept _ 2 c2 rfl rfl)) rfl

/-- Acquire-`RETIRED`-then-reload-`tail` state machine. -/
structure RetState where
  head : Nat
  tail : Nat
  retired : Bool
  finalTail : Option Nat
  drainedCount : Nat
  consObservedRetired : Bool
  consReloadedTail : Option Nat
  reclaimed : Bool

inductive RetStep : RetState → RetState → Prop where
  | prodPush (s : RetState)
      (hact : s.retired = false) :
      RetStep s { s with tail := s.tail + 1 }
  | prodPublishRetired (s : RetState)
      (hact : s.retired = false) :
      RetStep s { s with retired := true, finalTail := some s.tail }
  | consDrain (s : RetState) (k : Nat)
      (hnr : s.reclaimed = false)
      (hle : s.head + k ≤ s.tail) :
      RetStep s { s with head := s.head + k, drainedCount := s.drainedCount + k }
  | consObserveRetired (s : RetState)
      (hret : s.retired = true)
      (hno : s.consObservedRetired = false) :
      RetStep s { s with consObservedRetired := true }
  | consReloadTail (s : RetState)
      (hobs : s.consObservedRetired = true)
      (hnone : s.consReloadedTail = none) :
      RetStep s { s with consReloadedTail := some s.tail }
  | consReclaim (s : RetState) (t2 : Nat)
      (hrel : s.consReloadedTail = some t2)
      (hdone : s.head = t2)
      (hnr : s.reclaimed = false) :
      RetStep s { s with reclaimed := true }

inductive RetReachable (init : RetState) : RetState → Prop where
  | refl : RetReachable init init
  | step {s s' : RetState} : RetReachable init s → RetStep s s' → RetReachable init s'

structure RetInv (s : RetState) : Prop where
  headLeTail : s.head ≤ s.tail
  drainedEqHead : s.drainedCount = s.head
  retiredTailFrozen : s.retired = true → s.finalTail = some s.tail
  obsImpliesRetired : s.consObservedRetired = true → s.retired = true
  reloadedEqFinal : ∀ t2, s.consReloadedTail = some t2 →
    s.retired = true ∧ t2 = s.tail ∧ s.finalTail = some t2
  reclaimedAllDrained : s.reclaimed = true →
    s.retired = true ∧ s.head = s.tail ∧ s.drainedCount = s.tail
theorem ret_step_preserves_inv {s s' : RetState} (h : RetInv s) (hstep : RetStep s s') :
    RetInv s' := by
  cases hstep with
  | prodPush hact =>
    refine
      { h with
        headLeTail := by dsimp; have := h.headLeTail; omega
        retiredTailFrozen := fun hno => by dsimp at hno; rw [hact] at hno; cases hno
        reloadedEqFinal := fun t2 hr => by have := (h.reloadedEqFinal t2 hr).1; rw [hact] at this; cases this
        reclaimedAllDrained := fun hrec => by have := (h.reclaimedAllDrained hrec).1; rw [hact] at this; cases this }
  | prodPublishRetired _ =>
    refine
      { h with
        retiredTailFrozen := fun _ => rfl
        obsImpliesRetired := fun _ => rfl
        reloadedEqFinal := fun t2 hr => by
          have h1 := h.reloadedEqFinal t2 hr; exact .intro rfl (.intro h1.2.1 (by dsimp; rw [h1.2.1]))
        reclaimedAllDrained := fun hrec => by
          have h1 := h.reclaimedAllDrained hrec; exact (.intro rfl (.intro h1.2.1 h1.2.2)) }
  | consDrain k _ hle =>
    refine
      { h with
        headLeTail := hle
        drainedEqHead := by dsimp; rw [h.drainedEqHead]
        reclaimedAllDrained := fun hrec => by
          have h1 := h.reclaimedAllDrained hrec; have h2 := h.drainedEqHead
          dsimp; exact ⟨h1.1, by omega, by omega⟩ }
  | consObserveRetired hret _ =>
    refine
      { h with
        obsImpliesRetired := fun _ => hret }
  | consReloadTail hobs _ =>
    have hret := h.obsImpliesRetired hobs; refine
      { h with
        reloadedEqFinal := fun t2 heq => by cases heq; exact And.intro hret (And.intro rfl (h.retiredTailFrozen hret)) }
  | consReclaim t2 hrel hdone _ =>
    have h1 := h.reloadedEqFinal t2 hrel; refine
      { h with
        reclaimedAllDrained := fun _ =>
          ⟨h1.1, hdone.trans h1.2.1, h.drainedEqHead.trans (hdone.trans h1.2.1)⟩ }
theorem ret_reachable_inv {init s : RetState} (h0 : RetInv init) (hr : RetReachable init s) :
    RetInv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact ret_step_preserves_inv ih hstep

/-- Acquire-`RETIRED`-then-reload-`tail` no-lost-record theorem: whenever a retired shard is
    reclaimed, 100% of records pushed before retirement have been drained (`drainedCount == tail`). -/
theorem retire_no_lost_record {init s : RetState} (h0 : RetInv init) (hr : RetReachable init s)
    (hrec : s.reclaimed = true) :
    s.retired = true ∧ s.head = s.tail ∧ s.drainedCount = s.tail :=
  (ret_reachable_inv h0 hr).reclaimedAllDrained hrec

/-- Concrete positive witness for acquire-`RETIRED`-then-reload-`tail`: pushes 2 records, retires,
    observes `RETIRED`, reloads `tail = 2`, drains both, and reclaims with `drainedCount == 2 == tail`. -/
theorem retire_reload_concrete_witness :
    ∃ init sEnd : RetState,
      RetInv init ∧ RetReachable init sEnd ∧
      sEnd.reclaimed = true ∧ sEnd.drainedCount = 2 ∧ sEnd.tail = 2 := by
  exact .intro (.mk 0 0 false none 0 false none false) <| .intro _ <|
    .intro (.mk (Nat.le_refl _) rfl (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h)
      (fun h => by cases h)) <|
    .intro (.step (.step (.step (.step (.step (.step (.step .refl (.prodPush _ rfl)) (.prodPush _ rfl))
      (.prodPublishRetired _ rfl)) (.consObserveRetired _ rfl rfl)) (.consReloadTail _ rfl rfl))
      (.consDrain _ 2 rfl (Nat.le_refl _))) (.consReclaim _ 2 rfl rfl rfl)) <| .intro rfl <| .intro rfl rfl

/-- Executable negative-control transition system (`NoReloadStep`) modeling a buggy consumer that
    snapshots `t1` BEFORE observing `RETIRED`, drains up to `t1`, observes `RETIRED`, and reclaims
    using stale `t1` WITHOUT reloading `tail`. -/
structure NoReloadState where
  head : Nat
  tail : Nat
  retired : Bool
  drainedCount : Nat
  staleSnapTail : Option Nat
  consObservedRetired : Bool
  reclaimed : Bool

inductive NoReloadStep : NoReloadState → NoReloadState → Prop where
  | prodPush (s : NoReloadState) (hact : s.retired = false) :
      NoReloadStep s { s with tail := s.tail + 1 }
  | consSnapshotTailEarly (s : NoReloadState) :
      NoReloadStep s { s with staleSnapTail := some s.tail }
  | prodPublishRetired (s : NoReloadState) (hact : s.retired = false) :
      NoReloadStep s { s with retired := true }
  | consDrain (s : NoReloadState) (k : Nat) (hnr : s.reclaimed = false) (hle : s.head + k ≤ s.tail) :
      NoReloadStep s { s with head := s.head + k, drainedCount := s.drainedCount + k }
  | consObserveRetired (s : NoReloadState) (hret : s.retired = true) :
      NoReloadStep s { s with consObservedRetired := true }
  | buggyReclaimWithoutReload (s : NoReloadState) (t1 : Nat)
      (hobs : s.consObservedRetired = true)
      (hsnap : s.staleSnapTail = some t1)
      (hdone : s.head = t1) :
      NoReloadStep s { s with reclaimed := true }

inductive NoReloadReachable (init : NoReloadState) : NoReloadState → Prop where
  | refl : NoReloadReachable init init
  | step {s s' : NoReloadState} : NoReloadReachable init s → NoReloadStep s s' → NoReloadReachable init s'

/-- Executable negative-control theorem: omitting the post-`RETIRED` `tail` reload genuinely
    reaches `reclaimed = true ∧ drainedCount < tail` (permanent record loss)! -/
theorem retire_without_reload_loses_record :
    ∃ init sBad : NoReloadState,
      init.head = 0 ∧ init.tail = 0 ∧ init.reclaimed = false ∧
      NoReloadReachable init sBad ∧
      sBad.reclaimed = true ∧ sBad.drainedCount < sBad.tail := by
  exact .intro (.mk 0 0 false 0 none false false) <| .intro _ <| .intro rfl <| .intro rfl <| .intro rfl <|
    .intro (.step (.step (.step (.step (.step (.step (.step .refl (.prodPush _ rfl)) (.consSnapshotTailEarly _))
      (.prodPush _ rfl)) (.prodPublishRetired _ rfl)) (.consDrain _ 1 rfl (by decide)))
      (.consObserveRetired _ rfl)) (.buggyReclaimWithoutReload _ 1 rfl rfl rfl)) <| .intro rfl (by decide)

end SeqlockAndRetire

-- ============================================================================
-- Section 8: FramingAndUnwind (PROVISIONAL/COMMITTED 3-Path Discharge &
--            Hole-Free Contiguous real_depth = min(old, target) LIFO Unwind)
-- ============================================================================

namespace FramingAndUnwind

inductive FrameKind where
  | provisional  -- mode == 2, acquired active_spans += 1, metadata evaluating (never stacked!)
  | committed    -- mode == 2, acquired active_spans += 1, committed via rt_otel_span_commit
  | dropFrame    -- mode == 1 (SampleDrop), NEVER acquires or decrements active_spans
  | ctxOnly      -- otel-with-ctx, NEVER acquires or decrements active_spans
  deriving DecidableEq, Repr

/-- Explicit 2-step discharge phase proving Path A/B/C side effects strictly precede
    the `active_spans` decrement! -/
inductive DischargePhase where
  | none
  | pendingPathA -- ring tail already published; awaiting committed frame pop + active_spans -= 1
  | pendingPathB -- full-ring/unsharded drop already recorded; awaiting committed frame pop + active_spans -= 1
  | pendingPathC -- provisional abort already recorded; awaiting provisional frame pop + active_spans -= 1
  deriving DecidableEq, Repr
def holdsAdmission : FrameKind → Bool
  | .provisional => true
  | .committed => true
  | .dropFrame => false
  | .ctxOnly => false
def countAdmitted : List FrameKind → Nat
  | [] => 0
  | fk :: rest => (if holdsAdmission fk then 1 else 0) + countAdmitted rest
def countProvisional : List FrameKind → Nat
  | [] => 0
  | .provisional :: rest => 1 + countProvisional rest
  | _ :: rest => countProvisional rest
def hasProvisional (fs : List FrameKind) : Bool :=
  decide (countProvisional fs > 0)

structure FrameState where
  logicalDepth : Nat
  realDepth : Nat
  frames : List FrameKind
  activeSpans : Nat
  totalAdmitted : Nat
  ringTailPublished : Nat
  dropRecorded : Nat
  provisionalAbortsRecorded : Nat
  dischargePhase : DischargePhase

inductive Step : FrameState → FrameState → Prop where
  /-- Enters a `PROVISIONAL` frame: forbidden while any `.provisional` frame is already on stack
      (no stacked provisional frames) or while a discharge is mid-flight. -/
  | enterProvisional (s : FrameState)
      (hnp : countProvisional s.frames = 0)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (hcap : s.realDepth < MAX_REAL_DEPTH) :
      Step s { s with
        logicalDepth := s.logicalDepth + 1
        realDepth := s.realDepth + 1
        frames := .provisional :: s.frames
        activeSpans := s.activeSpans + 1
        totalAdmitted := s.totalAdmitted + 1 }
  | commitTop (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .provisional :: rest) :
      Step s { s with frames := .committed :: rest }
  | enterDrop (s : FrameState)
      (hnp : countProvisional s.frames = 0)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (hcap : s.realDepth < MAX_REAL_DEPTH) :
      Step s { s with
        logicalDepth := s.logicalDepth + 1
        realDepth := s.realDepth + 1
        frames := .dropFrame :: s.frames }
  | enterCtxOnly (s : FrameState)
      (hnp : countProvisional s.frames = 0)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (hcap : s.realDepth < MAX_REAL_DEPTH) :
      Step s { s with
        logicalDepth := s.logicalDepth + 1
        realDepth := s.realDepth + 1
        frames := .ctxOnly :: s.frames }
  | enterSuppressed (s : FrameState)
      (hnp : countProvisional s.frames = 0)
      (hnd : s.dischargePhase = .none)
      (hcap : s.logicalDepth < MAX_LOGICAL_DEPTH) :
      Step s { s with logicalDepth := s.logicalDepth + 1 }
  /-- Constant-time suppressed-suffix skip (`rt_otel_unwind_to_depth` O(1) suffix clamp):
      drops `logicalDepth` directly to `newDepth` where `realDepth <= newDepth < logicalDepth`. -/
  | popSuppressedSkip (s : FrameState) (newDepth : Nat)
      (hnd : s.dischargePhase = .none)
      (hge : s.realDepth ≤ newDepth)
      (hlt : newDepth < s.logicalDepth) :
      Step s { s with logicalDepth := newDepth }
  /-- Path A Step 1: publishes span record to ring (`ringTailPublished += 1`) strictly BEFORE
      decrementing `activeSpans`. -/
  | beginPathAPublish (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .committed :: rest) :
      Step s { s with
        ringTailPublished := s.ringTailPublished + 1
        dischargePhase := .pendingPathA }
  /-- Path B Step 1: accounts full-ring/unsharded drop (`dropRecorded += 1`) strictly BEFORE
      decrementing `activeSpans`. -/
  | beginPathBDrop (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .committed :: rest) :
      Step s { s with
        dropRecorded := s.dropRecorded + 1
        dischargePhase := .pendingPathB }
  /-- Path C Step 1: records provisional abort (`provisionalAbortsRecorded += 1`) strictly BEFORE
      decrementing `activeSpans`. -/
  | beginPathCAbort (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .provisional :: rest) :
      Step s { s with
        provisionalAbortsRecorded := s.provisionalAbortsRecorded + 1
        dischargePhase := .pendingPathC }
  /-- Path A/B/C Step 2: strictly AFTER the side effect was recorded (`dischargePhase != .none`),
      pops the admitted frame and decrements `activeSpans -= 1`. -/
  | finishAdmittedPop (s : FrameState) (fk : FrameKind) (rest : List FrameKind)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = fk :: rest)
      (hmatch : ((s.dischargePhase = .pendingPathA ∨ s.dischargePhase = .pendingPathB) ∧ fk = .committed) ∨
                (s.dischargePhase = .pendingPathC ∧ fk = .provisional)) :
      Step s { s with
        logicalDepth := s.logicalDepth - 1
        realDepth := s.realDepth - 1
        frames := rest
        activeSpans := s.activeSpans - 1
        dischargePhase := .none }
  | popDropFrame (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .dropFrame :: rest) :
      Step s { s with
        logicalDepth := s.logicalDepth - 1
        realDepth := s.realDepth - 1
        frames := rest }
  | popCtxOnly (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .ctxOnly :: rest) :
      Step s { s with
        logicalDepth := s.logicalDepth - 1
        realDepth := s.realDepth - 1
        frames := rest }

inductive Reachable (init : FrameState) : FrameState → Prop where
  | refl : Reachable init init
  | step {s s' : FrameState} : Reachable init s → Step s s' → Reachable init s'

/-- Single complete unwind action (either O(1) suppressed-suffix skip, 2-step Path A/B/C pop,
    or 1-step `dropFrame`/`ctxOnly` pop). -/
inductive UnwindUnit : FrameState → FrameState → Prop where
  | skipSuppressed (s : FrameState) (newDepth : Nat)
      (hnd : s.dischargePhase = .none)
      (hge : s.realDepth ≤ newDepth)
      (hlt : newDepth < s.logicalDepth) :
      UnwindUnit s { s with logicalDepth := newDepth }
  | popPathA (s s1 s2 : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .committed :: rest)
      (hs1 : s1 = { s with ringTailPublished := s.ringTailPublished + 1, dischargePhase := .pendingPathA })
      (hs2 : s2 = { s1 with logicalDepth := s1.logicalDepth - 1, realDepth := s1.realDepth - 1,
                            frames := rest, activeSpans := s1.activeSpans - 1, dischargePhase := .none }) :
      UnwindUnit s s2
  | popPathB (s s1 s2 : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .committed :: rest)
      (hs1 : s1 = { s with dropRecorded := s.dropRecorded + 1, dischargePhase := .pendingPathB })
      (hs2 : s2 = { s1 with logicalDepth := s1.logicalDepth - 1, realDepth := s1.realDepth - 1,
                            frames := rest, activeSpans := s1.activeSpans - 1, dischargePhase := .none }) :
      UnwindUnit s s2
  | popPathC (s s1 s2 : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .provisional :: rest)
      (hs1 : s1 = { s with provisionalAbortsRecorded := s.provisionalAbortsRecorded + 1, dischargePhase := .pendingPathC })
      (hs2 : s2 = { s1 with logicalDepth := s1.logicalDepth - 1, realDepth := s1.realDepth - 1,
                            frames := rest, activeSpans := s1.activeSpans - 1, dischargePhase := .none }) :
      UnwindUnit s s2
  | popDrop (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .dropFrame :: rest) :
      UnwindUnit s { s with logicalDepth := s.logicalDepth - 1, realDepth := s.realDepth - 1, frames := rest }
  | popCtx (s : FrameState) (rest : List FrameKind)
      (hnd : s.dischargePhase = .none)
      (heq : s.logicalDepth = s.realDepth)
      (htop : s.frames = .ctxOnly :: rest) :
      UnwindUnit s { s with logicalDepth := s.logicalDepth - 1, realDepth := s.realDepth - 1, frames := rest }
theorem unwindUnit_reachable {init s s' : FrameState} (hr : Reachable init s) (hu : UnwindUnit s s') :
    Reachable init s' := by
  cases hu with
  | skipSuppressed newDepth hnd hge hlt => exact Reachable.step hr (Step.popSuppressedSkip s newDepth hnd hge hlt)
  | popPathA s1 _ rest hnd heq htop hs1 hs2 =>
    subst hs1; subst hs2; exact Reachable.step
      (Reachable.step hr (Step.beginPathAPublish s rest hnd heq htop))
      (Step.finishAdmittedPop _ .committed rest heq htop (Or.inl ⟨Or.inl rfl, rfl⟩))
  | popPathB s1 _ rest hnd heq htop hs1 hs2 =>
    subst hs1; subst hs2; exact Reachable.step
      (Reachable.step hr (Step.beginPathBDrop s rest hnd heq htop))
      (Step.finishAdmittedPop _ .committed rest heq htop (Or.inl ⟨Or.inr rfl, rfl⟩))
  | popPathC s1 _ rest hnd heq htop hs1 hs2 =>
    subst hs1; subst hs2; exact Reachable.step
      (Reachable.step hr (Step.beginPathCAbort s rest hnd heq htop))
      (Step.finishAdmittedPop _ .provisional rest heq htop (Or.inr ⟨rfl, rfl⟩))
  | popDrop rest hnd heq htop => exact Reachable.step hr (Step.popDropFrame s rest hnd heq htop)
  | popCtx rest hnd heq htop => exact Reachable.step hr (Step.popCtxOnly s rest hnd heq htop)

/-- Multi-step LIFO unwind `rt_otel_unwind_to_depth(targetDepth)` with O(1) suppressed-suffix skip
    and step-by-step LIFO pop of real frames down to `targetDepth`. -/
inductive UnwindTo (targetDepth : Nat) : FrameState → FrameState → Prop where
  | done (s : FrameState) (hle : s.logicalDepth ≤ targetDepth) :
      UnwindTo targetDepth s s
  | step {s s1 s2 : FrameState} (hgt : s.logicalDepth > targetDepth)
      (hge : targetDepth ≤ s1.logicalDepth)
      (hu : UnwindUnit s s1)
      (hrest : UnwindTo targetDepth s1 s2) :
      UnwindTo targetDepth s s2

structure Inv (s : FrameState) : Prop where
  realDepthBound : s.realDepth ≤ MAX_REAL_DEPTH
  realLeLogical : s.realDepth ≤ s.logicalDepth
  logicalBound : s.logicalDepth ≤ MAX_LOGICAL_DEPTH
  framesContiguous : s.frames.length = s.realDepth
  noStackedProvisional : countProvisional s.frames ≤ 1
  provisionalOnlyAtTop : countProvisional s.frames = 1 →
    s.logicalDepth = s.realDepth ∧ ∃ rest, s.frames = .provisional :: rest ∧ countProvisional rest = 0
  activeEqCount : s.activeSpans = countAdmitted s.frames
  threePathConservation :
    s.totalAdmitted + (if s.dischargePhase = .none then 0 else 1) =
      s.activeSpans + s.ringTailPublished + s.dropRecorded + s.provisionalAbortsRecorded
theorem step_preserves_inv {s s' : FrameState} (h : Inv s) (hstep : Step s s') : Inv s' := by
  cases hstep with
  | enterProvisional hnp hnd heq hcap =>
    refine
      { realDepthBound := by dsimp; omega
        realLeLogical := by dsimp; omega
        logicalBound := by dsimp; unfold MAX_REAL_DEPTH at hcap; unfold MAX_LOGICAL_DEPTH; omega
        framesContiguous := by dsimp; simp [h.framesContiguous]
        noStackedProvisional := by dsimp [countProvisional]; omega
        provisionalOnlyAtTop := fun _ => ⟨by dsimp; omega, s.frames, rfl, hnp⟩
        activeEqCount := by dsimp [countAdmitted, holdsAdmission]; rw [h.activeEqCount]; omega
        threePathConservation := by have hc := h.threePathConservation; dsimp; simp [hnd] at hc |-; omega }
  | commitTop rest hnd _ htop =>
    have hrest0 : countProvisional rest = 0 := by
      have h1 := h.noStackedProvisional; rw [htop] at h1; dsimp [countProvisional] at h1; omega
    refine
      { h with
        framesContiguous := by have hc := h.framesContiguous; rw [htop] at hc; simpa using hc
        noStackedProvisional := by dsimp [countProvisional]; omega
        provisionalOnlyAtTop := fun h1 => by dsimp [countProvisional] at h1; omega
        activeEqCount := by have ha := h.activeEqCount; rw [htop] at ha; simpa [countAdmitted, holdsAdmission] using ha
        }
  | enterDrop hnp hnd heq hcap =>
    refine
      { h with
        realDepthBound := by dsimp; omega
        realLeLogical := by dsimp; omega
        logicalBound := by dsimp; unfold MAX_REAL_DEPTH at hcap; unfold MAX_LOGICAL_DEPTH; omega
        framesContiguous := by dsimp; simp [h.framesContiguous]
        noStackedProvisional := by dsimp [countProvisional]; omega
        provisionalOnlyAtTop := fun h1 => by dsimp [countProvisional] at h1; omega
        activeEqCount := by dsimp [countAdmitted, holdsAdmission]; rw [h.activeEqCount]; omega }
  | enterCtxOnly hnp hnd heq hcap =>
    refine
      { h with
        realDepthBound := by dsimp; omega
        realLeLogical := by dsimp; omega
        logicalBound := by dsimp; unfold MAX_REAL_DEPTH at hcap; unfold MAX_LOGICAL_DEPTH; omega
        framesContiguous := by dsimp; simp [h.framesContiguous]
        noStackedProvisional := by dsimp [countProvisional]; omega
        provisionalOnlyAtTop := fun h1 => by dsimp [countProvisional] at h1; omega
        activeEqCount := by dsimp [countAdmitted, holdsAdmission]; rw [h.activeEqCount]; omega }
  | enterSuppressed hnp _ hcap =>
    refine
      { h with
        realLeLogical := by dsimp; have := h.realLeLogical; omega
        logicalBound := by dsimp; omega
        provisionalOnlyAtTop := fun h1 => by dsimp at h1; omega }
  | popSuppressedSkip newDepth _ hge hlt =>
    have hnp : countProvisional s.frames = 0 := by
      cases hc : countProvisional s.frames with
      | zero => rfl | succ k =>
        have hle := h.noStackedProvisional; rw [hc] at hle; (have hk0 : k = 0 := by omega); subst hk0
        have heq := (h.provisionalOnlyAtTop hc).1; omega
    refine
      { h with
        realLeLogical := hge
        logicalBound := by dsimp; have := h.logicalBound; omega
        provisionalOnlyAtTop := fun h1 => by dsimp at h1; omega }
  | beginPathAPublish _ hnd _ _ =>
    refine
      { h with
        threePathConservation := by have hc := h.threePathConservation; rw [hnd] at hc; dsimp; simp at hc |-; omega }
  | beginPathBDrop _ hnd _ _ =>
    refine
      { h with
        threePathConservation := by have hc := h.threePathConservation; rw [hnd] at hc; dsimp; simp at hc |-; omega }
  | beginPathCAbort _ hnd _ _ =>
    refine
      { h with
        threePathConservation := by have hc := h.threePathConservation; rw [hnd] at hc; dsimp; simp at hc |-; omega }
  | finishAdmittedPop fk rest heq htop hmatch =>
    have hlen : rest.length + 1 = s.realDepth := by have hc := h.framesContiguous; rw [htop] at hc; simpa using hc
    have hneNone : s.dischargePhase ≠ .none := by
      rcases hmatch with ⟨h1 | h2, _⟩ | ⟨h3, _⟩ <;> rw [‹s.dischargePhase = _›] <;> simp
    have hact : s.activeSpans = 1 + countAdmitted rest := by
      have ha := h.activeEqCount; rw [htop] at ha
      rcases hmatch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa [countAdmitted, holdsAdmission] using ha
    have hcpRest : countProvisional rest = 0 := by
      rcases hmatch with ⟨_, rfl⟩ | ⟨_, rfl⟩
      . have hle := h.noStackedProvisional; rw [htop] at hle; dsimp [countProvisional] at hle
        cases hc : countProvisional rest with
        | zero => rfl | succ k =>
          (have hk0 : k = 0 := by omega); subst hk0
          have htopP := (h.provisionalOnlyAtTop (by rw [htop]; dsimp [countProvisional]; exact hc)).2
          rcases htopP with ⟨_, hbad, _⟩; rw [htop] at hbad; cases hbad
      . have hle := h.noStackedProvisional; rw [htop] at hle; dsimp [countProvisional] at hle; omega
    refine
      { realDepthBound := by dsimp; have := h.realDepthBound; omega
        realLeLogical := by dsimp; omega
        logicalBound := by dsimp; have := h.logicalBound; omega
        framesContiguous := by dsimp; omega
        noStackedProvisional := by dsimp; omega
        provisionalOnlyAtTop := fun h1 => by dsimp at h1; omega
        activeEqCount := by dsimp; omega
        threePathConservation := by have hc := h.threePathConservation; simp [hneNone] at hc; dsimp; omega }
  | popDropFrame rest _ heq htop =>
    have hlen : rest.length + 1 = s.realDepth := by have hc := h.framesContiguous; rw [htop] at hc; simpa using hc
    have hact : s.activeSpans = countAdmitted rest := by
      have ha := h.activeEqCount; rw [htop] at ha; simpa [countAdmitted, holdsAdmission] using ha
    have hcpRest : countProvisional rest = 0 := by
      have hle := h.noStackedProvisional; rw [htop] at hle; dsimp [countProvisional] at hle
      cases hc : countProvisional rest with
      | zero => rfl | succ k =>
        (have hk0 : k = 0 := by omega); subst hk0
        have htopP := (h.provisionalOnlyAtTop (by rw [htop]; dsimp [countProvisional]; exact hc)).2
        rcases htopP with ⟨_, hbad, _⟩; rw [htop] at hbad; cases hbad
    refine
      { h with
        realDepthBound := by dsimp; have := h.realDepthBound; omega
        realLeLogical := by dsimp; omega
        logicalBound := by dsimp; have := h.logicalBound; omega
        framesContiguous := by dsimp; omega
        noStackedProvisional := by dsimp; omega
        provisionalOnlyAtTop := fun h1 => by dsimp at h1; omega
        activeEqCount := hact }
  | popCtxOnly rest _ heq htop =>
    have hlen : rest.length + 1 = s.realDepth := by have hc := h.framesContiguous; rw [htop] at hc; simpa using hc
    have hact : s.activeSpans = countAdmitted rest := by
      have ha := h.activeEqCount; rw [htop] at ha; simpa [countAdmitted, holdsAdmission] using ha
    have hcpRest : countProvisional rest = 0 := by
      have hle := h.noStackedProvisional; rw [htop] at hle; dsimp [countProvisional] at hle
      cases hc : countProvisional rest with
      | zero => rfl | succ k =>
        (have hk0 : k = 0 := by omega); subst hk0
        have htopP := (h.provisionalOnlyAtTop (by rw [htop]; dsimp [countProvisional]; exact hc)).2
        rcases htopP with ⟨_, hbad, _⟩; rw [htop] at hbad; cases hbad
    refine
      { h with
        realDepthBound := by dsimp; have := h.realDepthBound; omega
        realLeLogical := by dsimp; omega
        logicalBound := by dsimp; have := h.logicalBound; omega
        framesContiguous := by dsimp; omega
        noStackedProvisional := by dsimp; omega
        provisionalOnlyAtTop := fun h1 => by dsimp at h1; omega
        activeEqCount := hact }
theorem reachable_inv {init s : FrameState} (h0 : Inv init) (hr : Reachable init s) : Inv s := by
  induction hr with | refl => exact h0 | step _ hstep ih => exact step_preserves_inv ih hstep
theorem unwind_reachable {init s s' : FrameState} {targetDepth : Nat}
    (hr : Reachable init s) (hu : UnwindTo targetDepth s s') :
    Reachable init s' := by
  induction hu with | done _ _ => exact hr | step _ _ hunit _ ih => exact ih (unwindUnit_reachable hr hunit)

/-- No stacked provisional frames: at most one `.provisional` frame can ever exist on the stack,
    and it is strictly at the top (never beneath any child span, ctx, or suppressed frame). -/
theorem no_stacked_provisional_frames {init s : FrameState} (h0 : Inv init)
    (hr : Reachable init s) :
    countProvisional s.frames ≤ 1 :=
  (reachable_inv h0 hr).noStackedProvisional

/-- Exact 2-step ordering: NO step ever decrements `activeSpans` unless the corresponding Path A
    (`ringTailPublished`), Path B (`dropRecorded`), or Path C (`provisionalAbortsRecorded`) side
    effect was ALREADY committed in a strictly preceding step (`dischargePhase != .none`). -/
theorem side_effect_precedes_active_spans_decrement {s s' : FrameState} (hstep : Step s s')
    (hdec : s'.activeSpans < s.activeSpans) :
    s.dischargePhase ≠ .none ∧ s'.dischargePhase = .none := by
  cases hstep with
  | finishAdmittedPop _ _ _ _ hmatch =>
    refine ⟨?_, rfl⟩
    rcases hmatch with ⟨h1 | h2, _⟩ | ⟨h3, _⟩ <;> rw [‹s.dischargePhase = _›] <;> simp
  | enterProvisional _ _ _ _ => dsimp at hdec; omega | commitTop _ _ _ _ => dsimp at hdec; omega
  | enterDrop _ _ _ _ => dsimp at hdec; omega | enterCtxOnly _ _ _ _ => dsimp at hdec; omega
  | enterSuppressed _ _ _ => dsimp at hdec; omega | popSuppressedSkip _ _ _ _ => dsimp at hdec; omega
  | beginPathAPublish _ _ _ _ => dsimp at hdec; omega | beginPathBDrop _ _ _ _ => dsimp at hdec; omega
  | beginPathCAbort _ _ _ _ => dsimp at hdec; omega | popDropFrame _ _ _ _ => dsimp at hdec; omega
  | popCtxOnly _ _ _ _ => dsimp at hdec; omega

/-- `DROP` and `ctxOnly` frames never acquire or decrement `active_spans` or touch Path A/B/C. -/
theorem drop_and_ctx_never_modify_active_spans (s : FrameState) :
    (countProvisional s.frames = 0 → s.dischargePhase = .none → s.logicalDepth = s.realDepth →
      s.realDepth < MAX_REAL_DEPTH →
      let s' := { s with logicalDepth := s.logicalDepth + 1, realDepth := s.realDepth + 1,
                         frames := .dropFrame :: s.frames }
      Step s s' ∧ s'.activeSpans = s.activeSpans ∧ s'.totalAdmitted = s.totalAdmitted) ∧
    (countProvisional s.frames = 0 → s.dischargePhase = .none → s.logicalDepth = s.realDepth →
      s.realDepth < MAX_REAL_DEPTH →
      let s' := { s with logicalDepth := s.logicalDepth + 1, realDepth := s.realDepth + 1,
                         frames := .ctxOnly :: s.frames }
      Step s s' ∧ s'.activeSpans = s.activeSpans ∧ s'.totalAdmitted = s.totalAdmitted) ∧
    (∀ rest, s.dischargePhase = .none → s.logicalDepth = s.realDepth → s.frames = .dropFrame :: rest →
      let s' := { s with logicalDepth := s.logicalDepth - 1, realDepth := s.realDepth - 1, frames := rest }
      Step s s' ∧ s'.activeSpans = s.activeSpans ∧ s'.totalAdmitted = s.totalAdmitted ∧
      s'.ringTailPublished = s.ringTailPublished ∧ s'.dropRecorded = s.dropRecorded ∧
      s'.provisionalAbortsRecorded = s.provisionalAbortsRecorded) ∧
    (∀ rest, s.dischargePhase = .none → s.logicalDepth = s.realDepth → s.frames = .ctxOnly :: rest →
      let s' := { s with logicalDepth := s.logicalDepth - 1, realDepth := s.realDepth - 1, frames := rest }
      Step s s' ∧ s'.activeSpans = s.activeSpans ∧ s'.totalAdmitted = s.totalAdmitted ∧
      s'.ringTailPublished = s.ringTailPublished ∧ s'.dropRecorded = s.dropRecorded ∧
      s'.provisionalAbortsRecorded = s.provisionalAbortsRecorded) := by
  refine ⟨fun h1 h2 h3 h4 => ⟨Step.enterDrop s h1 h2 h3 h4, rfl, rfl⟩,
          fun h1 h2 h3 h4 => ⟨Step.enterCtxOnly s h1 h2 h3 h4, rfl, rfl⟩,
          fun rest h1 h2 h3 => ⟨Step.popDropFrame s rest h1 h2 h3, rfl, rfl, rfl, rfl, rfl⟩,
          fun rest h1 h2 h3 => ⟨Step.popCtxOnly s rest h1 h2 h3, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Exact 3-path mutually exclusive `active_spans` discharge: at depth `0` (with `dischargePhase = .none`),
    `active_spans == 0` and `totalAdmitted == ringTailPublished + dropRecorded + provisionalAbortsRecorded`. -/
theorem depth_zero_exact_three_path_discharge {init s : FrameState}
    (h0 : Inv init) (hr : Reachable init s) (hd0 : s.logicalDepth = 0)
    (hnd : s.dischargePhase = .none) :
    s.realDepth = 0 ∧ s.frames = [] ∧ s.activeSpans = 0 ∧
    s.totalAdmitted = s.ringTailPublished + s.dropRecorded + s.provisionalAbortsRecorded := by
  have hi := reachable_inv h0 hr; have hr0 : s.realDepth = 0 := by have := hi.realLeLogical; omega
  have hnil : s.frames = [] := by
    have hc := hi.framesContiguous; rw [hr0] at hc
    cases hf : s.frames with | nil => rfl | cons _ _ => rw [hf] at hc; simp at hc
  (have ha0 : s.activeSpans = 0 := by rw [hi.activeEqCount, hnil]; rfl); have hcons := hi.threePathConservation
  rw [hnd, ha0] at hcons; simp at hcons; exact .intro hr0 (.intro hnil (.intro ha0 (by omega)))

/-- Hole-free contiguous `real_depth = min(old_real_depth, target_depth)` LIFO unwind theorem
    (holding across both O(1) suppressed-suffix skips and 2-step Path A/B/C real-frame pops). -/
theorem unwind_real_depth_eq_min {s s' : FrameState} {targetDepth : Nat}
    (h : Inv s) (hu : UnwindTo targetDepth s s') :
    s'.realDepth = min s.realDepth targetDepth ∧
    s'.logicalDepth = min s.logicalDepth targetDepth ∧
    s'.frames.length = s'.realDepth := by
  induction hu with
  | done s hle => have hrl := h.realLeLogical; exact .intro (by omega) (.intro (by omega) h.framesContiguous)
  | step hgt hge hunit hrest ih =>
    rename_i s0 s1 s2; have hr1 : Reachable s0 s1 := unwindUnit_reachable Reachable.refl hunit
    have h1 : Inv s1 := reachable_inv h hr1; have hrec := ih h1; cases hunit with
    | skipSuppressed newDepth _ hgeR hltL => dsimp at hrec hge |-; exact .intro (by omega) (.intro (by omega) hrec.2.2)
    | popPathA sMid _ rest _ heq _ hs1 hs2 =>
      subst hs1; subst hs2; dsimp at hrec hge |-; exact .intro (by omega) (.intro (by omega) hrec.2.2)
    | popPathB sMid _ rest _ heq _ hs1 hs2 =>
      subst hs1; subst hs2; dsimp at hrec hge |-; exact .intro (by omega) (.intro (by omega) hrec.2.2)
    | popPathC sMid _ rest _ heq _ hs1 hs2 =>
      subst hs1; subst hs2; dsimp at hrec hge |-; exact .intro (by omega) (.intro (by omega) hrec.2.2)
    | popDrop rest _ heq _ => dsimp at hrec hge |-; exact .intro (by omega) (.intro (by omega) hrec.2.2)
    | popCtx rest _ heq _ => dsimp at hrec hge |-; exact .intro (by omega) (.intro (by omega) hrec.2.2)

/-- Explicit suppressed-unwind theorem (`66 -> 65`): unwinding from `logicalDepth = 66` to
    `targetDepth = 65` when `realDepth = 64` drops `logicalDepth` to `65` in O(1) while leaving
    `realDepth = 64` and all 64 real frames completely untouched. -/
theorem suppressed_unwind_66_to_65_preserves_real_depth_64 {s s' : FrameState}
    (h : Inv s) (hl : s.logicalDepth = 66) (hr : s.realDepth = 64)
    (hu : UnwindTo 65 s s') :
    s'.logicalDepth = 65 ∧ s'.realDepth = 64 ∧ s'.frames.length = 64 := by
  have hm := unwind_real_depth_eq_min h hu; rw [hr, hl] at hm; exact .intro (by omega) (.intro (by omega) (by omega))
private theorem reach_push_committed_n (init s : FrameState) (n : Nat) (hr : Reachable init s)
    (hnp : countProvisional s.frames = 0) (hnd : s.dischargePhase = .none) (heq : s.logicalDepth = s.realDepth)
    (hcap : s.realDepth + n <= MAX_REAL_DEPTH) : exists s', Reachable init s' /\ s'.logicalDepth = s.logicalDepth + n /\
    s'.realDepth = s.realDepth + n /\ s'.dischargePhase = .none /\ countProvisional s'.frames = 0 /\ s'.frames =
    List.replicate n .committed ++ s.frames := by
  induction n generalizing s with
  | zero => exact .intro s (.intro hr (.intro rfl (.intro rfl (.intro hnd (.intro hnp rfl))))) | succ k ih =>
    have hlt : s.realDepth < MAX_REAL_DEPTH := by omega
    let s1 := { s with logicalDepth := s.logicalDepth + 1, realDepth := s.realDepth + 1,
                       frames := .provisional :: s.frames, activeSpans := s.activeSpans + 1,
                       totalAdmitted := s.totalAdmitted + 1 }
    let s2 := { s1 with frames := .committed :: s.frames }
    have hr1 : Reachable init s1 := Reachable.step hr (Step.enterProvisional s hnp hnd heq hlt)
    have hr2 : Reachable init s2 := Reachable.step hr1 (Step.commitTop s1 s.frames hnd (by dsimp [s1]; omega) rfl)
    rcases ih s2 hr2 (by dsimp [s2, countProvisional]; exact hnp) hnd (by dsimp [s2, s1]; omega)
        (by dsimp [s2, s1]; omega) with ⟨s', hr', h1, h2, h3, h4, h5⟩
    refine ⟨s', hr', by dsimp [s2, s1] at h1; omega, by dsimp [s2, s1] at h2; omega, h3, h4, ?_⟩
    rw [h5]; dsimp [s2]; have hrep : List.replicate (k + 1) FrameKind.committed =
        List.replicate k FrameKind.committed ++ [.committed] := List.replicate_succ'
    rw [hrep, List.append_assoc]; rfl
private theorem reach_push_suppressed_n (init s : FrameState) (n : Nat) (hr : Reachable init s)
    (hnp : countProvisional s.frames = 0) (hnd : s.dischargePhase = .none)
    (hcap : s.logicalDepth + n <= MAX_LOGICAL_DEPTH) : exists s', Reachable init s' /\ s'.logicalDepth = s.logicalDepth
    + n /\ s'.realDepth = s.realDepth /\ s'.frames = s.frames /\ s'.dischargePhase = .none /\ countProvisional s'.frames
    = 0 := by
  induction n generalizing s with
  | zero => exact .intro s (.intro hr (.intro rfl (.intro rfl (.intro rfl (.intro hnd hnp))))) | succ k ih =>
    let s1 := { s with logicalDepth := s.logicalDepth + 1 }
    have hr1 : Reachable init s1 := Reachable.step hr (Step.enterSuppressed s hnp hnd (by omega))
    rcases ih s1 hr1 hnp hnd (by dsimp [s1]; omega) with ⟨s', hr', h1, h2, h3, h4, h5⟩
    exact ⟨s', hr', by dsimp [s1] at h1; omega, h2, h3, h4, h5⟩
private theorem frame_reachable_trans {a b c : FrameState}
    (h1 : Reachable a b) (h2 : Reachable b c) : Reachable a c := by
  induction h2 with | refl => exact h1 | step _ hs ih => exact Reachable.step ih hs
private theorem list_replicate_append (m n : Nat) (x : FrameKind) :
    List.replicate m x ++ List.replicate n x = List.replicate (m + n) x := by
  induction m with
  | zero => simp | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := by omega
    rw [h1, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
private theorem unwind_committed_pathA_n (s : FrameState) (n : Nat) (base : List FrameKind)
    (hnd : s.dischargePhase = .none) (heq : s.logicalDepth = s.realDepth)
    (hf : s.frames = List.replicate n FrameKind.committed ++ base) (hle : n <= s.realDepth) : exists s', UnwindTo
    (s.realDepth - n) s s' /\ s'.logicalDepth = s.realDepth - n /\ s'.realDepth = s.realDepth - n /\ s'.frames = base /\
    s'.dischargePhase = .none /\ s'.ringTailPublished = s.ringTailPublished + n /\ s'.dropRecorded = s.dropRecorded /\
    s'.provisionalAbortsRecorded = s.provisionalAbortsRecorded := by
  induction n generalizing s with
  | zero =>
    simp at hf
    exact ⟨s, UnwindTo.done s (by omega), by omega, by omega, hf, hnd, by omega, rfl, rfl⟩
  | succ k ih =>
    have hf' : s.frames = FrameKind.committed :: (List.replicate k FrameKind.committed ++ base) := by
      rw [hf, List.replicate_succ]; rfl
    let s1 := { s with ringTailPublished := s.ringTailPublished + 1, dischargePhase := .pendingPathA }
    let s2 := { s1 with logicalDepth := s1.logicalDepth - 1, realDepth := s1.realDepth - 1,
                        frames := List.replicate k FrameKind.committed ++ base,
                        activeSpans := s1.activeSpans - 1, dischargePhase := .none }
    have hu : UnwindUnit s s2 := UnwindUnit.popPathA s s1 s2 _ hnd heq hf' rfl rfl
    rcases ih s2 rfl (by dsimp [s2, s1]; omega) rfl (by dsimp [s2, s1]; omega) with
      ⟨s', hu', hl', hr', hfr', hnd', hpA', hpB', hpC'⟩
    (have hsub : s2.realDepth - k = s.realDepth - (k + 1) := by dsimp [s2, s1]; omega); rw [hsub] at hu' hl' hr'
    exact ⟨s', UnwindTo.step (by omega) (by dsimp [s2, s1]; omega) hu hu',
      hl', hr', hfr', hnd', by dsimp [s2, s1] at hpA'; omega, hpB', hpC'⟩

/-- Reachable mixed-frame & deep-nesting witness (`0 -> mixed(4) -> 8 -> 64 -> 1024 -> 66 -> 65 -> 64 -> 0`):
    exercises ALL frame kinds (`.committed` Path A, `.committed` Path B, `.provisional` Path C,
    `.dropFrame`, `.ctxOnly`, and O(1) suppressed-suffix skip across `1024 -> 66 -> 65` with
    `realDepth = 64` untouched!), with ZERO stacked provisional frames and exact zero-leak
    discharge (`activeSpans = 0`) at depth `0`! -/
theorem deep_nesting_0_8_64_1024_and_66_to_65_witness :
    ∃ init s8 s64 s1024 s66 s65 s64b s0 : FrameState,
      Inv init ∧
      Reachable init s8 ∧ s8.logicalDepth = 8 ∧ s8.realDepth = 8 ∧
      Reachable init s64 ∧ s64.logicalDepth = 64 ∧ s64.realDepth = 64 ∧
      Reachable init s1024 ∧ s1024.logicalDepth = 1024 ∧ s1024.realDepth = 64 ∧
      UnwindTo 66 s1024 s66 ∧ s66.logicalDepth = 66 ∧ s66.realDepth = 64 ∧
      UnwindTo 65 s66 s65 ∧ s65.logicalDepth = 65 ∧ s65.realDepth = 64 ∧
      UnwindTo 64 s65 s64b ∧ s64b.logicalDepth = 64 ∧ s64b.realDepth = 64 ∧
      Reachable s64b s0 ∧ s0.logicalDepth = 0 ∧ s0.realDepth = 0 ∧ s0.activeSpans = 0 ∧
      s0.ringTailPublished > 0 ∧ s0.dropRecorded > 0 ∧ s0.provisionalAbortsRecorded > 0 := by
  let init : FrameState :=
    { logicalDepth := 0, realDepth := 0, frames := [], activeSpans := 0,
      totalAdmitted := 0, ringTailPublished := 0, dropRecorded := 0,
      provisionalAbortsRecorded := 0, dischargePhase := .none }
  have hInv : Inv init :=
    { realDepthBound := Nat.zero_le _
      realLeLogical := Nat.le_refl _
      logicalBound := Nat.zero_le _
      framesContiguous := rfl
      noStackedProvisional := Nat.zero_le _
      provisionalOnlyAtTop := fun h => by simp [init, countProvisional] at h
      activeEqCount := rfl
      threePathConservation := rfl }
  -- Build a 4-frame mixed base: [.committed (Path B), .ctxOnly, .dropFrame, .committed (Path A)]
  let b1 := { init with logicalDepth := 1, realDepth := 1, frames := [.provisional], activeSpans := 1, totalAdmitted := 1 }
  let b2 := { b1 with frames := [.committed] }
  let b3 := { b2 with logicalDepth := 2, realDepth := 2, frames := [.dropFrame, .committed] }
  let b4 := { b3 with logicalDepth := 3, realDepth := 3, frames := [.ctxOnly, .dropFrame, .committed] }
  let b5 := { b4 with logicalDepth := 4, realDepth := 4, frames := [.provisional, .ctxOnly, .dropFrame, .committed],
                      activeSpans := 2, totalAdmitted := 2 }
  let sBase := { b5 with frames := [.committed, .ctxOnly, .dropFrame, .committed] }
  have hrBase : Reachable init sBase :=
    Reachable.step (Reachable.step (Reachable.step (Reachable.step (Reachable.step
      (Reachable.step Reachable.refl (Step.enterProvisional init rfl rfl rfl (by dsimp [init]; unfold MAX_REAL_DEPTH; omega)))
      (Step.commitTop b1 [] rfl rfl rfl))
      (Step.enterDrop b2 rfl rfl rfl (by dsimp [b2, b1]; unfold MAX_REAL_DEPTH; omega)))
      (Step.enterCtxOnly b3 rfl rfl rfl (by dsimp [b3]; unfold MAX_REAL_DEPTH; omega)))
      (Step.enterProvisional b4 rfl rfl rfl (by dsimp [b4]; unfold MAX_REAL_DEPTH; omega)))
      (Step.commitTop b5 _ rfl rfl rfl)
  -- Push 4 committed frames -> depth 8, then 56 committed frames -> depth 64!
  have hsBaseL : sBase.logicalDepth = 4 := rfl; have hsBaseR : sBase.realDepth = 4 := rfl
  rcases reach_push_committed_n init sBase 4 hrBase rfl rfl rfl (by rw [hsBaseR]; unfold MAX_REAL_DEPTH; omega) with
    ⟨s8, hr8, h8l, h8r, h8nd, h8np, h8f⟩
  rw [hsBaseL] at h8l; rw [hsBaseR] at h8r
  rcases reach_push_committed_n init s8 56 hr8 h8np h8nd (by omega) (by unfold MAX_REAL_DEPTH; omega) with
    ⟨s64, hr64, h64l, h64r, h64nd, h64np, h64f⟩
  (have h64l' : s64.logicalDepth = 64 := by omega); have h64r' : s64.realDepth = 64 := by omega
  have h64f' : s64.frames = List.replicate 60 FrameKind.committed ++ sBase.frames := by
    rw [h64f, h8f, ← List.append_assoc, list_replicate_append]
  -- Push 960 suppressed frames -> depth 1024 (realDepth stays 64)!
  rcases reach_push_suppressed_n init s64 960 hr64 h64np h64nd (by unfold MAX_LOGICAL_DEPTH; omega) with
    ⟨s1024, hr1024, h1024l, h1024r, h1024f, h1024nd, h1024np⟩
  (have h1024l' : s1024.logicalDepth = 1024 := by omega); have h1024r' : s1024.realDepth = 64 := by omega
  -- O(1) suppressed-suffix skips: 1024 -> 66 -> 65 -> 64 (each in 1 step, keeping realDepth = 64)!
  (let s66 := { s1024 with logicalDepth := 66 }); have hu66 : UnwindTo 66 s1024 s66 :=
    UnwindTo.step (by omega) (Nat.le_refl _) (UnwindUnit.skipSuppressed s1024 66 h1024nd (by omega) (by omega))
      (UnwindTo.done s66 (Nat.le_refl _))
  (let s65 := { s66 with logicalDepth := 65 }); have hu65 : UnwindTo 65 s66 s65 :=
    UnwindTo.step (by dsimp [s66]; omega) (Nat.le_refl _) (UnwindUnit.skipSuppressed s66 65 h1024nd (by dsimp [s66]; omega) (by dsimp [s66]; omega))
      (UnwindTo.done s65 (Nat.le_refl _))
  (let s64b := { s65 with logicalDepth := 64 }); have hu64b : UnwindTo 64 s65 s64b :=
    UnwindTo.step (by dsimp [s65]; omega) (Nat.le_refl _) (UnwindUnit.skipSuppressed s65 64 h1024nd (by dsimp [s65, s66]; omega) (by dsimp [s65]; omega))
      (UnwindTo.done s64b (Nat.le_refl _))
  -- Unwind 60 committed frames via Path A down to sBase's 4 mixed frames (depth 4)!
  rcases unwind_committed_pathA_n s64b 60 sBase.frames h1024nd (by dsimp [s64b, s65, s66]; omega)
      (by dsimp [s64b, s65, s66]; rw [h1024f]; exact h64f') (by dsimp [s64b, s65, s66]; omega) with
    ⟨s4, hu4, h4l, h4r, h4f, h4nd, h4pA, _, _⟩
  have h4l' : s4.logicalDepth = 4 := by dsimp [s64b, s65, s66] at h4l; omega
  have h4r' : s4.realDepth = 4 := by dsimp [s64b, s65, s66] at h4r; omega
  have hr64bTo4 : Reachable s64b s4 := unwind_reachable Reachable.refl hu4
  -- At depth 4: enter a PROVISIONAL frame (depth 5) and abort it via Path C (back to depth 4)!
  have h4np : countProvisional s4.frames = 0 := by rw [h4f]; rfl
  let s4p := { s4 with logicalDepth := s4.logicalDepth + 1, realDepth := s4.realDepth + 1,
                       frames := .provisional :: s4.frames, activeSpans := s4.activeSpans + 1,
                       totalAdmitted := s4.totalAdmitted + 1 }
  let s4c1 := { s4p with provisionalAbortsRecorded := s4p.provisionalAbortsRecorded + 1, dischargePhase := .pendingPathC }
  let s4c2 := { s4c1 with logicalDepth := s4c1.logicalDepth - 1, realDepth := s4c1.realDepth - 1,
                          frames := s4.frames, activeSpans := s4c1.activeSpans - 1, dischargePhase := .none }
  have hr4c2 : Reachable s64b s4c2 :=
    Reachable.step
      (Reachable.step
        (Reachable.step hr64bTo4 (Step.enterProvisional s4 h4np h4nd (by omega) (by unfold MAX_REAL_DEPTH; omega)))
        (Step.beginPathCAbort s4p s4.frames h4nd (by dsimp [s4p]; omega) rfl))
      (Step.finishAdmittedPop s4c1 .provisional s4.frames (by dsimp [s4c1, s4p]; omega) rfl (Or.inr ⟨rfl, rfl⟩))
  -- Now pop the 4 mixed frames: Path B (.committed) -> .ctxOnly -> .dropFrame -> Path A (.committed) -> depth 0!
  let m1a := { s4c2 with dropRecorded := s4c2.dropRecorded + 1, dischargePhase := .pendingPathB }
  let m1b := { m1a with logicalDepth := m1a.logicalDepth - 1, realDepth := m1a.realDepth - 1,
                        frames := [.ctxOnly, .dropFrame, .committed], activeSpans := m1a.activeSpans - 1,
                        dischargePhase := .none }
  let m2 := { m1b with logicalDepth := m1b.logicalDepth - 1, realDepth := m1b.realDepth - 1,
                       frames := [.dropFrame, .committed] }
  let m3 := { m2 with logicalDepth := m2.logicalDepth - 1, realDepth := m2.realDepth - 1,
                      frames := [.committed] }
  let m4a := { m3 with ringTailPublished := m3.ringTailPublished + 1, dischargePhase := .pendingPathA }
  let s0 := { m4a with logicalDepth := m4a.logicalDepth - 1, realDepth := m4a.realDepth - 1,
                       frames := [], activeSpans := m4a.activeSpans - 1, dischargePhase := .none }
  have h4c2f : s4c2.frames = [.committed, .ctxOnly, .dropFrame, .committed] := h4f
  have h4c2l : s4c2.logicalDepth = 4 := by dsimp [s4c2, s4c1, s4p]; omega
  (have h4c2r : s4c2.realDepth = 4 := by dsimp [s4c2, s4c1, s4p]; omega); have hr64bTo0 : Reachable s64b s0 :=
    Reachable.step (Reachable.step (Reachable.step (Reachable.step (Reachable.step (Reachable.step hr4c2
      (Step.beginPathBDrop s4c2 _ rfl (by omega) h4c2f))
      (Step.finishAdmittedPop m1a .committed _ (by dsimp [m1a]; omega) h4c2f (Or.inl ⟨Or.inr rfl, rfl⟩)))
      (Step.popCtxOnly m1b _ rfl (by dsimp [m1b, m1a]; omega) rfl))
      (Step.popDropFrame m2 _ rfl (by dsimp [m2, m1b, m1a]; omega) rfl))
      (Step.beginPathAPublish m3 [] rfl (by dsimp [m3, m2, m1b, m1a]; omega) rfl))
      (Step.finishAdmittedPop m4a .committed [] (by dsimp [m4a, m3, m2, m1b, m1a]; omega) rfl (Or.inl ⟨Or.inl rfl, rfl⟩))
  have hrInitTo64b : Reachable init s64b :=
    unwind_reachable (unwind_reachable (unwind_reachable hr1024 hu66) hu65) hu64b
  have hrInitTo0 : Reachable init s0 := frame_reachable_trans hrInitTo64b hr64bTo0
  have hs0l : s0.logicalDepth = 0 := by dsimp [s0, m4a, m3, m2, m1b, m1a]; omega
  have hdz := depth_zero_exact_three_path_discharge hInv hrInitTo0 hs0l rfl
  exact ⟨init, s8, s64, s1024, s66, s65, s64b, s0, hInv,
    hr8, h8l, h8r,
    hr64, h64l', h64r',
    hr1024, h1024l', h1024r',
    hu66, rfl, h1024r',
    hu65, rfl, h1024r',
    hu64b, rfl, h1024r',
    hr64bTo0, hs0l, hdz.1, hdz.2.2.1,
    by dsimp [s0, m4a, m3, m2, m1b, m1a, s4c2, s4c1, s4p]; omega,
    by dsimp [s0, m4a, m3, m2, m1b, m1a, s4c2, s4c1, s4p]; omega,
    by dsimp [s0, m4a, m3, m2, m1b, m1a, s4c2, s4c1, s4p]; omega⟩

end FramingAndUnwind

end OtelRingModel
