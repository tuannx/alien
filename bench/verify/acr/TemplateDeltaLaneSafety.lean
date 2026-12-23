/- Wave 13C ACR formal verification (Proof #15): template-delta parked images (Wave 12D `d8a53c549`),
   hint-table non-ratchet and arena-cap termination (CI hotfix `38157f8bb`), and the lock-free
   native-main fan-in lane (`rt_acr_mlane_*`).
   Dependency-free Lean 4 (core Init only, no imports, no Lake, no Mathlib). 0 sorry, 0 axiom,
   0 admit, 0 native_decide, 0 partial, 0 unsafe.

   Sources modeled (`origin/main` after Wave 12D `d8a53c549` and hotfix `38157f8bb`):
   - `src/xa_acr_runtime_sched.aln`: `rt_acr_mlane_node` (:2229), `rt_acr_mlane_free_chain` (:2250),
     `rt_acr_mlane_push` (:2265), `rt_acr_mbox_append_imm_locked` (:2312),
     `rt_acr_mlane_append_chain` (:2337), `rt_acr_mlane_reverse` (:2352),
     `rt_acr_mlane_spill_locked` (:2367), `rt_acr_mlane_take_locked` (:2390),
     `rt_acr_mlane_pop` (:2414), `rt_acr_stpl_alloc` (:2437), `rt_acr_stpl_fill` (:2466),
     `rt_acr_stpl_new` (:2491), `rt_acr_dimg_pack` (:2514), `rt_acr_dimg_relchk` (:2550),
     `rt_acr_dimg_unpack` (:2567), `rt_acr_dimg_try` (:2611), `rt_acr_dimg_store` (:2632),
     `rt_acr_dimg_scan` (:2665), `rt_acr_dimg_hint` (:2695), `rt_acr_dimg_learn` (:2705),
     `rt_acr_dimg_free_slot` (:2718), `rt_acr_dimg_restore` (:2730), `rt_acr_dimg_word` (:2747),
     `xa-acr-rt-sched-delivery-mailbox` (:75), `rt_acr_deliver_msg` (:306).
   - `src/xa_acr_runtime_core.aln`: `rt_acr_cblk_shrink` (:720), `rt_acr_stk_detach` (:1221),
     `rt_acr_stk_drop` (:1290), `rt_acr_stk_attach` (:1309).
   - `src/xa_acr_runtime.aln`: `rt_acr_park_evac` (:625; 2048 B pre-check at :670, `blk+56` at :722),
     `xa-acr-rt-abi-mailbox-empty` (:894; native-main spin and Dekker recheck at :960-976),
     `rt_acr_recv_mbox_impl` (:996; `act+224` private batch accounting at :1036-1094).

   What is proved:
   1. `DimgCodecSafety`: exact 3-kind classification (`TopRel`, `ActRel`, `Abs`) over 64-bit
      two's-complement machine words (`UInt64`), 6-range image partition (5 TC ranges + stack)
      and `rt_acr_stk_drop` index-to-TC-offset correspondence, two-pass `rt_acr_dimg_pack` +
      `rt_acr_dimg_relchk` equivalence, exact pack/unpack bijection for both `skipz = 0` and
      demand-zero `skipz = 1`, random-access `rt_acr_dimg_word` equivalence, strict `lim` bounds
      safety, zero-diff fresh template sizing (`q - blk = off + nbw * 8`), and mutation
      counterexamples (omitting `skipz` relative copies or `rt_acr_dimg_relchk` corrupts images).
   2. `DimgHintSafety`: `blk+56` bitfield non-overlap (`hkey < 2^27 < 2^40`, exact bit-40 `hinted`
      and 40-bit `hkey` projections) and `acr_dimg_hints` entry encoding, `38157f8bb` non-ratchet
      invariant across arbitrary sequences of fitting dirty-slot parks (`0` class creep), concrete
      pre-`38157f8bb` counterexample (`296 B <= 320 B` ratchets `cls 4 -> 5`, `368 B <= 384 B`
      ratchets `cls 5 -> 6`), `dend == 0` -> `-1` no-deadlock fallback, faithful delta-vs-sparse
      `rt_acr_cblk_shrink` modeling (`core.aln:1259` vs `:1269`), and the 4 MiB (64 x 64 KiB)
      template arena ceiling.
   3. `MlaneSafety`: 48-bit pointer + 16-bit depth packing in `acr_mlane_head`, iterative pointer
      reversal `rt_acr_mlane_reverse`, observational FIFO linearizability of the 4-tier native-main
      inbox (`pcur`, `queue`, `ovf`, `lane`) proving exact per-sender FIFO across mixed immediate
      and locked-heap sends, Dekker no-lost-wakeup across `mlane_push` and `mlane_spill_locked`
      for both empty and non-empty `acr_mlane_ovf` (including repeated OOM), bounded
      `ALIEN_ACR_MAX_MBOX` capacity accounting via `act+224` across the non-atomic `pushCheck` /
      `pushCas` split (`totalUnread + pending <= mcap + peakPending`, so `<= mcap + k` for `k`
      concurrent in-flight pushers, exact `<= mcap` when no pusher stalls across locked delivery,
      plus a 1-descheduled-pusher witness reaching `65537 = mcap + 1`), and two concrete Wave 12D
      R1 mutations (M1: omitting `acr_mlane_ovf` deadlocks on spill OOM; M2: omitting `act+224`
      admits `65536 + 62` unread messages even with zero descheduled pushers racing delivery).
   4. Kernel-reduced (`decide`) end-to-end traces across all three pillars and their controls.

   Modeling boundaries (see `bench/verify/acr/README.md`):
   - Sequential consistency: atomic steps represent lock-held sections, CAS/`xchg`/`xadd` full
     barriers, and acquire/release operations; general weak-memory reordering is not modeled.
   - Pillar 1 models word-level 64-bit values (`UInt64`) with exact wrapping subtraction/addition
     and unbounded bitmap/stream indexing over the `nw <= 384` image word space; raw virtual
     memory aliasing and `memcpy`/`memset` pointer arithmetic are abstracted to word lists. The
     `q0 > lim` guard in `dimgTry` stands for the caller-side check in `rt_acr_dimg_store` (`:2640`),
     which every caller of `rt_acr_dimg_try` satisfies.
   - Pillar 2 models the 64-entry hint table over an abstract slot hash `slotOf : Nat -> Nat`
     (standing for the Fibonacci shift `(key * 0x9e3779b97f4a7c15) >>> 58`) and single-word
     atomic reads/writes; racy concurrent updates to the same hint slot are serialized by atomic
     steps, compact-block freelist mechanics are abstracted to class allocation/shrink logs (with
     `hasFree = false` in `cblkShrink` covering `rt_acr_cblk_pop_free == 0` fallthrough), and each
     fresh template conservatively charges one 64 KiB arena chunk (an upper bound over real
     bump-allocation of <= 3,248 B templates; sub-cap `mmap` failure is not modeled separately).
   - Pillar 3 models native main's receive loop and concurrent green/locked senders atomically per
     synchronization step: Dekker splits `pushCas`/`pushNotify` and `mainSnapshot`/`mainPublishSleep`/
     `mainRecheckPass`/`mainRecheckAbort`/`mainFutexWait` (and omits spurious futex wakeups, which
     only aid progress and would mask the M1 deadlock counterexample); capacity accounting splits
     `rt_acr_mlane_push` into `pushCheck` / `pushCas` / `pushAbort`, while `takeOvf`/`takeLane` and
     `spillOvf`/`spillLane` move batches atomically under `mlk` (any single-batch under-count
     `<= 4096` during `take_locked` or `append_chain` is absorbed by the 8,192-message headroom). -/

namespace TemplateDeltaLaneSafety

/-- Point update on a function (shared by the state machines). -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- Reading the updated point returns the new value. -/
theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

/-- Reading any other point returns the old value. -/
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by simp_all [upd]

/-- Updating the same key twice overwrites the first value. -/
theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b c : β) :
    upd (upd f a b) a c = upd f a c := by grind [upd]

/-- Updating a key to its existing value is a no-op. -/
theorem upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) :
    upd f a (f a) = f := by grind [upd]

/-- Exact 64-bit two's-complement round trip: `(v - base) + base = v` for all `UInt64`. -/
theorem u64_sub_add_cancel (v base : UInt64) : (v - base) + base = v := by simp

/-- Exact 64-bit two's-complement cancellation: `(v + base) - base = v` for all `UInt64`. -/
theorem u64_add_sub_cancel (v base : UInt64) : (v + base) - base = v := by simp

/-- Bitwise OR of disjoint low/high fields equals addition: for `lo < 2^k`,
    `(hi <<< k) ||| lo = hi * 2^k + lo`. -/
theorem nat_shl_or_eq_add (hi lo k : Nat) (hlo : lo < 2 ^ k) :
    (hi <<< k) ||| lo = hi * 2 ^ k + lo := by
  rw [Nat.shiftLeft_eq]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  have hpow : hi * 2 ^ k + lo = 2 ^ k * hi + lo := by rw [Nat.mul_comm]
  rw [hpow, Nat.testBit_two_pow_mul_add _ hlo]
  have hmul : (hi * 2 ^ k).testBit i = if i < k then false else hi.testBit (i - k) := by
    have h0 : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
    have h := Nat.testBit_two_pow_mul_add (a := hi) (b := 0) (i := k) (j := i) h0
    simpa [Nat.mul_comm] using h
  rw [hmul]; by_cases h : i < k
  · simp [h]
  · have hge : k ≤ i := Nat.le_of_not_lt h
    have hlz : lo.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge))
    simp [h, hlz]

end TemplateDeltaLaneSafety

/-! ============================================================================
    Section 1: Template-Delta Parked Image Codec (`DimgCodecSafety`)
    Models `rt_acr_stpl_fill`, `rt_acr_stpl_new`, `rt_acr_dimg_pack`,
    `rt_acr_dimg_relchk`, `rt_acr_dimg_unpack`, `rt_acr_dimg_try`,
    `rt_acr_dimg_restore`, and `rt_acr_dimg_word` (`src/xa_acr_runtime_sched.aln`).
    ============================================================================ -/

namespace DimgCodecSafety
open TemplateDeltaLaneSafety

/-- Image layout range: `(bit0, count)` matching `rt_acr_stpl_new`, `rt_acr_dimg_try`,
    and `rt_acr_dimg_restore`. -/
structure RangeSpec where
  bit0 : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- The 5 fixed TC ranges followed by the variable stack range (`stackWords = used / 8`). -/
def imageRanges (stackWords : Nat) : List RangeSpec :=
  [ ⟨0, 14⟩,
    ⟨14, 63⟩,
    ⟨77, 4⟩,
    ⟨81, 8⟩,
    ⟨89, 21⟩,
    ⟨110, stackWords⟩ ]

/-- Total word count `nw = 110 + stackWords` (`rt_acr_stpl_new`, `rt_acr_dimg_store`). -/
def imageWordCount (stackWords : Nat) : Nat := 110 + stackWords

/-- Number of 64-bit bitmap words `nbw = (nw + 63) / 64`. -/
def bitmapWords (nw : Nat) : Nat := (nw + 63) / 64

/-- Byte offset within TC for any TC image index `idx < 110` (`rt_acr_stpl_new` / `rt_acr_dimg_try`). -/
def tcByteOffset (idx : Nat) : Option Nat :=
  if idx < 14 then some (122880 + idx * 8)
  else if idx < 77 then some (8 + (idx - 14) * 8)
  else if idx < 81 then some (63392 + (idx - 77) * 8)
  else if idx < 89 then some (65472 + (idx - 81) * 8)
  else if idx < 110 then some (69632 + (idx - 89) * 8)
  else none

/-- Sum of range lengths across all 6 ranges equals `imageWordCount stackWords`. -/
theorem imageRanges_total_len (stackWords : Nat) :
    ((imageRanges stackWords).map RangeSpec.len).sum = imageWordCount stackWords := by
  simp [imageRanges, imageWordCount] <;> omega

/-- The 6 image ranges are contiguous from `0` to `110 + stackWords` with zero gaps or overlaps. -/
def rangesContiguous : Nat → List RangeSpec → Prop
  | _, [] => True
  | cur, r :: rs => r.bit0 = cur ∧ rangesContiguous (cur + r.len) rs

theorem imageRanges_contiguous (stackWords : Nat) :
    rangesContiguous 0 (imageRanges stackWords) := by simp [imageRanges, rangesContiguous]

/-- Every image admitted by `rt_acr_dimg_store` (`nw <= 384`) needs at most 6 bitmap qwords (48 B),
    so `t+32..79` (`rtw`), `t+80..127` (`raw`), `t+128..175` (`nzw`), and `t+176..` (`vals`) never
    overlap. -/
theorem bitmapWords_le_six {nw : Nat} (h : nw ≤ 384) : bitmapWords nw ≤ 6 := by
  unfold bitmapWords; omega

/-- The 48-byte bitmap slots inside a template header (`+32`, `+80`, `+128`, values at `+176`)
    are strictly disjoint for every `nw <= 384`. -/
theorem template_header_bitmaps_disjoint {nw : Nat} (h : nw ≤ 384) :
    32 + bitmapWords nw * 8 ≤ 80 ∧
    80 + bitmapWords nw * 8 ≤ 128 ∧
    128 + bitmapWords nw * 8 ≤ 176 := by
  have h6 := bitmapWords_le_six h; omega

/-- `rt_acr_stk_drop` (`src/xa_acr_runtime_core.aln:1293-1296`) reads image words 18, 19, 20, and 36
    to recover `TC+40` (`os`), `TC+48` (`oe`), `TC+56` (`ob`), and `TC+184` (`os_split`). -/
theorem stk_drop_indices_exact :
    tcByteOffset 18 = some 40 ∧
    tcByteOffset 19 = some 48 ∧
    tcByteOffset 20 = some 56 ∧
    tcByteOffset 36 = some 184 := by decide +kernel

/-- The 5 TC ranges map to pairwise disjoint byte intervals inside the 128 KiB TC. -/
theorem tcByteOffset_injective {i j : Nat} (hi : i < 110) (hj : j < 110)
    (heq : tcByteOffset i = tcByteOffset j) : i = j := by grind [tcByteOffset]

/-- Exact 3-kind word classification in `rt_acr_stpl_fill` (`src/xa_acr_runtime_sched.aln:2474-2485`). -/
inductive WordKind where
  | topRel
  | actRel
  | abs
  deriving DecidableEq, Repr

/-- Constant 1 MiB offset window (`1048576`) and 2 MiB width (`2097152`) for `TopRel`. -/
def topRelHalf : UInt64 := 1048576
def topRelSpan : UInt64 := 2097152

/-- Constant 256-byte descriptor window for `ActRel`. -/
def actRelSpan : UInt64 := 256

/-- Exact `rt_acr_stpl_fill` classifier: `TopRel` takes precedence over `ActRel`, else `Abs`. -/
def classifyWord (v otop act : UInt64) : WordKind :=
  if (v - otop) + topRelHalf < topRelSpan then .topRel
  else if v - act < actRelSpan then .actRel
  else .abs

/-- Value stored at `t+176[idx]` by `rt_acr_stpl_fill` given its classification `k`. -/
def storedValOf (k : WordKind) (v otop act : UInt64) : UInt64 :=
  match k with
  | .topRel => v - otop
  | .actRel => v - act
  | .abs => v

/-- Value stored at `t+176[idx]` by `rt_acr_stpl_fill`. -/
def storedTemplateVal (v otop act : UInt64) : UInt64 :=
  storedValOf (classifyWord v otop act) v otop act

/-- Abstract template mirroring `rt_acr_stpl_new` (`+8 nw`, `+32 rtw`, `+80 raw`, `+128 nzw`, `+176 vals`). -/
structure Template where
  nw : Nat
  rtw : Nat → Bool
  raw : Nat → Bool
  nzw : Nat → Bool
  vals : Nat → UInt64

/-- Well-formedness invariant of every template produced by `rt_acr_stpl_fill` / `rt_acr_stpl_new`:
    the three bitmaps are pairwise disjoint, every zero `Abs` word has `nzw = false`, and every
    `nzw = false` `Abs` word stores `0` (needed for demand-zero `skipz = 1` unpack). -/
structure Template.Valid (t : Template) : Prop where
  rtw_raw_disjoint : ∀ i, i < t.nw → !(t.rtw i && t.raw i) = true
  rtw_nzw_disjoint : ∀ i, i < t.nw → !(t.rtw i && t.nzw i) = true
  raw_nzw_disjoint : ∀ i, i < t.nw → !(t.raw i && t.nzw i) = true
  abs_zero_iff_not_nzw : ∀ i, i < t.nw → t.rtw i = false → t.raw i = false →
    (t.nzw i = false ↔ t.vals i = 0)

/-- Boolean kind testers without `Decidable` overhead. -/
def WordKind.isTopRel : WordKind → Bool
  | .topRel => true
  | _ => false

def WordKind.isActRel : WordKind → Bool
  | .actRel => true
  | _ => false

def WordKind.isAbs : WordKind → Bool
  | .abs => true
  | _ => false

/-- Build a template from a full image `img` against `(otop, act)`, matching `rt_acr_stpl_new`. -/
def stplNew (img : List UInt64) (otop act : UInt64) : Template where
  nw := img.length
  rtw := fun i =>
    if h : i < img.length then (classifyWord (img[i]'h) otop act).isTopRel else false
  raw := fun i =>
    if h : i < img.length then (classifyWord (img[i]'h) otop act).isActRel else false
  nzw := fun i =>
    if h : i < img.length then
      (classifyWord (img[i]'h) otop act).isAbs && (img[i]'h != 0)
    else false
  vals := fun i =>
    if h : i < img.length then storedTemplateVal (img[i]'h) otop act else 0

/-- Helper proving `Template.Valid` for any word-classification function `cls`. -/
private theorem stplNew_valid_of (img : List UInt64) (otop act : UInt64)
    (cls : UInt64 → WordKind) :
    Template.Valid
      { nw := img.length
        rtw := fun i => if h : i < img.length then (cls (img[i]'h)).isTopRel else false
        raw := fun i => if h : i < img.length then (cls (img[i]'h)).isActRel else false
        nzw := fun i => if h : i < img.length then (cls (img[i]'h)).isAbs && (img[i]'h != 0) else false
        vals := fun i => if h : i < img.length then storedValOf (cls (img[i]'h)) (img[i]'h) otop act else 0 } := by
  constructor
  . intro i hi; have hi' : i < img.length := hi; simp only [hi', dite_true]
    cases cls (img[i]'hi') <;> rfl
  . intro i hi; have hi' : i < img.length := hi; simp only [hi', dite_true]
    cases cls (img[i]'hi') <;> simp [WordKind.isTopRel, WordKind.isAbs]
  . intro i hi; have hi' : i < img.length := hi; simp only [hi', dite_true]
    cases cls (img[i]'hi') <;> simp [WordKind.isActRel, WordKind.isAbs]
  . intro i hi hrt hro; have hi' : i < img.length := hi
    simp only [hi', dite_true] at hrt hro ⊢
    cases hc : cls (img[i]'hi') with
    | topRel => simp [hc, WordKind.isTopRel] at hrt
    | actRel => simp [hc, WordKind.isActRel] at hro
    | abs => simp [WordKind.isAbs, storedValOf]

/-- Every template created by `stplNew` satisfies `Template.Valid`. -/
theorem stplNew_valid (img : List UInt64) (otop act : UInt64) :
    (stplNew img otop act).Valid :=
  stplNew_valid_of img otop act (fun v => classifyWord v otop act)

/-- Expected word reconstructed from template `t` at index `idx` for `(otop, act)`. -/
def expectedWord (t : Template) (otop act : UInt64) (idx : Nat) : UInt64 :=
  if t.rtw idx then t.vals idx + otop
  else if t.raw idx then t.vals idx + act
  else t.vals idx

/-- Helper proving `expectedWord` exactness for any classification `k : WordKind`. -/
private theorem expected_of_kind (k : WordKind) (v otop act : UInt64) :
    (if k.isTopRel then storedValOf k v otop act + otop
     else if k.isActRel then storedValOf k v otop act + act
     else storedValOf k v otop act) = v := by
  cases k with
  | topRel => exact u64_sub_add_cancel v otop
  | actRel => exact u64_sub_add_cancel v act
  | abs => rfl

/-- Against a fresh template `stplNew img otop act`, `expectedWord` reproduces every word `img[i]`
    exactly, including wrapping 64-bit pointer deltas. -/
theorem stplNew_expected_exact (img : List UInt64) (otop act : UInt64)
    {i : Nat} (hi : i < img.length) :
    expectedWord (stplNew img otop act) otop act i = img[i]'hi := by
  unfold expectedWord stplNew storedTemplateVal; simp only [hi, dite_true]
  exact expected_of_kind (classifyWord (img[i]'hi) otop act) (img[i]'hi) otop act

/-- `rt_acr_dimg_relchk` (`src/xa_acr_runtime_sched.aln:2550`): if bit `idx` is set in `rw`,
    overwrite mismatch bit `m` with `decide (v ≠ tv + base)`; otherwise keep `m`. -/
def relchkBit (m : Bool) (rw : Bool) (v tv base : UInt64) : Bool :=
  if rw then decide (v ≠ tv + base) else m

/-- Exact 3-pass mismatch bit computed by `rt_acr_dimg_pack` (`:2531-2536`):
    pass 1 compares `v ≠ t.vals idx`, pass 2 calls `relchk` on `rtw` with `otop`,
    pass 3 calls `relchk` on `raw` with `act`. -/
def packMismatchBit (t : Template) (otop act : UInt64) (idx : Nat) (v : UInt64) : Bool :=
  let m0 := decide (v ≠ t.vals idx)
  let m1 := relchkBit m0 (t.rtw idx) v (t.vals idx) otop
  relchkBit m1 (t.raw idx) v (t.vals idx) act

/-- **Two-pass `rt_acr_dimg_pack` + `rt_acr_dimg_relchk` equivalence**:
    under `Template.Valid t`, the 3-pass mismatch bit is `true` iff `v ≠ expectedWord t otop act idx`. -/
theorem packMismatchBit_iff {t : Template} (ht : t.Valid) (otop act : UInt64)
    {idx : Nat} (hi : idx < t.nw) (v : UInt64) :
    packMismatchBit t otop act idx v = decide (v ≠ expectedWord t otop act idx) := by
  have hdisj := ht.rtw_raw_disjoint idx hi; unfold packMismatchBit relchkBit expectedWord
  cases hrt : t.rtw idx <;> cases hro : t.raw idx <;> simp_all

/-- When `v = expectedWord t otop act idx`, `packMismatchBit` is `false` (zero bytes emitted). -/
theorem packMismatchBit_match {t : Template} (ht : t.Valid) (otop act : UInt64)
    {idx : Nat} (hi : idx < t.nw) :
    packMismatchBit t otop act idx (expectedWord t otop act idx) = false := by simp_all [packMismatchBit_iff]

/-- Against a fresh template `stplNew img otop act`, `packMismatchBit` is `false` for every word. -/
theorem packMismatchBit_fresh (img : List UInt64) (otop act : UInt64)
    {idx : Nat} (hi : idx < img.length) :
    packMismatchBit (stplNew img otop act) otop act idx (img[idx]'hi) = false := by
  rw [packMismatchBit_iff (stplNew_valid img otop act) otop act hi, stplNew_expected_exact img otop act hi] <;> simp

/-- Packed delta representation: bitmap over word indices and ordered list of differing raw words. -/
structure PackedImg where
  bm : Nat → Bool
  stream : List UInt64

/-- Pack a contiguous range of words starting at index `bit0`, appending differing words to `acc`
    and advancing byte cursor `q`, failing closed (`none`, corresponding to `0`) before writing
    past `lim`. -/
def packSlice (t : Template) (otop act : UInt64) (lim : Nat) :
    Nat → List UInt64 → (Nat → Bool) → List UInt64 → Nat → Option (PackedImg × Nat)
  | _, [], bm, stream, q => some (⟨bm, stream⟩, q)
  | idx, v :: vs, bm, stream, q =>
    if packMismatchBit t otop act idx v then
      if q + 8 > lim then none
      else packSlice t otop act lim (idx + 1) vs (upd bm idx true) (stream ++ [v]) (q + 8)
    else
      packSlice t otop act lim (idx + 1) vs bm stream q

/-- Count of words in `vs` starting at `idx` where `packMismatchBit` is `true`. -/
def diffCount (t : Template) (otop act : UInt64) : Nat → List UInt64 → Nat
  | _, [] => 0
  | idx, v :: vs =>
    (if packMismatchBit t otop act idx v then 1 else 0) + diffCount t otop act (idx + 1) vs

/-- Exact list of differing words in `vs` starting at `idx`. -/
def diffStream (t : Template) (otop act : UInt64) : Nat → List UInt64 → List UInt64
  | _, [] => []
  | idx, v :: vs =>
    if packMismatchBit t otop act idx v then v :: diffStream t otop act (idx + 1) vs
    else diffStream t otop act (idx + 1) vs

/-- Exact bitmap produced on `[idx, idx + vs.length)` starting from base bitmap `bm`. -/
def diffBitmap (t : Template) (otop act : UInt64) : Nat → List UInt64 → (Nat → Bool) → Nat → Bool
  | _, [], bm => bm
  | idx, v :: vs, bm =>
    let bm' := if packMismatchBit t otop act idx v then upd bm idx true else bm
    diffBitmap t otop act (idx + 1) vs bm'

/-- Length of `diffStream` equals `diffCount`. -/
theorem diffStream_length (t : Template) (otop act : UInt64) (idx : Nat) (vs : List UInt64) :
    (diffStream t otop act idx vs).length = diffCount t otop act idx vs := by
  induction vs generalizing idx with
  | nil => rfl
  | cons v vs ih =>
    unfold diffStream diffCount
    cases packMismatchBit t otop act idx v <;> simp [ih, Nat.add_comm]

/-- `diffBitmap` preserves indices strictly below `idx`. -/
theorem diffBitmap_below (t : Template) (otop act : UInt64) (idx : Nat) (vs : List UInt64)
    (bm : Nat → Bool) {j : Nat} (hj : j < idx) :
    diffBitmap t otop act idx vs bm j = bm j := by
  induction vs generalizing idx bm with
  | nil => rfl
  | cons v vs ih =>
    unfold diffBitmap
    rw [ih (idx + 1) _ (by omega)]
    cases packMismatchBit t otop act idx v
    · rfl
    · exact upd_other bm true (by omega)

/-- `diffBitmap` preserves indices at or above `idx + vs.length`. -/
theorem diffBitmap_above (t : Template) (otop act : UInt64) (idx : Nat) (vs : List UInt64)
    (bm : Nat → Bool) {j : Nat} (hj : idx + vs.length ≤ j) :
    diffBitmap t otop act idx vs bm j = bm j := by
  induction vs generalizing idx bm with
  | nil => rfl
  | cons v vs ih =>
    unfold diffBitmap
    have h1 : idx + 1 + vs.length ≤ j := by simp at hj; omega
    rw [ih (idx + 1) _ h1]; cases packMismatchBit t otop act idx v
    · rfl
    · exact upd_other bm true (by omega)

/-- On an initially cleared bitmap inside `[idx, idx + vs.length)`, `diffBitmap` sets bit `idx + k`
    iff `packMismatchBit t otop act (idx + k) vs[k] = true`. -/
theorem diffBitmap_at (t : Template) (otop act : UInt64) (idx : Nat) (vs : List UInt64)
    (bm : Nat → Bool) (hclear : ∀ j, idx ≤ j → j < idx + vs.length → bm j = false)
    {k : Nat} (hk : k < vs.length) :
    diffBitmap t otop act idx vs bm (idx + k) = packMismatchBit t otop act (idx + k) (vs[k]'hk) := by
  induction vs generalizing idx bm k with
  | nil => simp at hk
  | cons v vs ih =>
    unfold diffBitmap
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [diffBitmap_below t otop act (idx + 1) vs _ (by omega)]
      cases hm : packMismatchBit t otop act idx v
      · simp [hclear idx (Nat.le_refl _) (by simp)]
      · simp [upd_same]
    | succ k' =>
      have hk' : k' < vs.length := by simp at hk; omega
      have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
      rw [hidx]
      have hclear' : ∀ j, idx + 1 ≤ j → j < idx + 1 + vs.length →
          (if packMismatchBit t otop act idx v then upd bm idx true else bm) j = false := by
        intro j hj1 hj2
        cases packMismatchBit t otop act idx v
        · exact hclear j (by omega) (by simp; omega)
        · simp only [↓reduceIte]
          rw [upd_other bm true (by omega)]
          exact hclear j (by omega) (by simp; omega)
      simp_all

/-- **Exact `packSlice` characterization (fits case)**: when `q + 8 * diffCount <= lim`,
    `packSlice` succeeds with exact bitmap, appended `diffStream`, and end offset `q + 8 * diffCount`. -/
theorem packSlice_ok (t : Template) (otop act : UInt64) (lim : Nat) (idx : Nat) (vs : List UInt64)
    (bm : Nat → Bool) (stream : List UInt64) (q : Nat)
    (hfit : q + 8 * diffCount t otop act idx vs ≤ lim) :
    packSlice t otop act lim idx vs bm stream q =
      some (⟨diffBitmap t otop act idx vs bm, stream ++ diffStream t otop act idx vs⟩,
            q + 8 * diffCount t otop act idx vs) := by
  induction vs generalizing idx bm stream q with
  | nil =>
    simp [packSlice, diffBitmap, diffStream, diffCount]
  | cons v vs ih =>
    unfold diffCount at hfit; unfold packSlice diffBitmap diffStream diffCount
    cases hm : packMismatchBit t otop act idx v <;> grind

/-- **Exact `packSlice` bounds safety (overflow case)**: whenever `q <= lim` and
    `q + 8 * diffCount > lim`, `packSlice` fails closed (`none`, returning `0`) without crossing `lim`. -/
theorem packSlice_overflow (t : Template) (otop act : UInt64) (lim : Nat) (idx : Nat)
    (vs : List UInt64) (bm : Nat → Bool) (stream : List UInt64) (q : Nat)
    (hq : q ≤ lim) (hovf : q + 8 * diffCount t otop act idx vs > lim) :
    packSlice t otop act lim idx vs bm stream q = none := by
  induction vs generalizing idx bm stream q with
  | nil =>
    simp [diffCount] at hovf <;> omega
  | cons v vs ih =>
    unfold diffCount at hovf; unfold packSlice; cases hm : packMismatchBit t otop act idx v
    . simp_all
    · simp only [hm, ↓reduceIte] at hovf ⊢
      by_cases hgt : q + 8 > lim
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        exact ih (idx + 1) (upd bm idx true) (stream ++ [v]) (q + 8) (by omega) (by omega)

/-- **Bounds invariant of `packSlice`**: if `q <= lim` and `packSlice` returns `some (_, qEnd)`,
    then `q <= qEnd <= lim`. -/
theorem packSlice_bounds_safe (t : Template) (otop act : UInt64) (lim : Nat) (idx : Nat)
    (vs : List UInt64) (bm : Nat → Bool) (stream : List UInt64) (q : Nat)
    (hq0 : q ≤ lim) {res : PackedImg} {qEnd : Nat}
    (hok : packSlice t otop act lim idx vs bm stream q = some (res, qEnd)) :
    q ≤ qEnd ∧ qEnd ≤ lim := by
  induction vs generalizing idx bm stream q with
  | nil =>
    simp [packSlice] at hok <;> omega
  | cons v vs ih =>
    unfold packSlice at hok; cases hm : packMismatchBit t otop act idx v
    . simp only [hm, Bool.false_eq_true, reduceIte] at hok; exact ih (idx + 1) bm stream q hq0 hok
    . simp only [hm, reduceIte] at hok; by_cases hgt : q + 8 > lim
      · simp [hgt] at hok
      · simp only [hgt, ↓reduceIte] at hok
        have hrec := ih (idx + 1) (upd bm idx true) (stream ++ [v]) (q + 8) (by omega) hok
        omega

/-- Full-image `rt_acr_dimg_try` starting at byte offset `off` with cleared bitmap and
    stream base `off + bitmapWords img.length * 8`. Note: the `q0 > lim` guard models the
    caller-side precondition checked by `rt_acr_dimg_store` (`src/xa_acr_runtime_sched.aln:2640`)
    before invoking `rt_acr_dimg_try` (every caller ensures `q0 <= lim`). -/
def dimgTry (t : Template) (img : List UInt64) (off lim : Nat) (otop act : UInt64) :
    Option (PackedImg × Nat) :=
  let q0 := off + bitmapWords img.length * 8
  if q0 > lim then none
  else packSlice t otop act lim 0 img (fun _ => false) [] q0

/-- `dimgTry` succeeds iff `off + nbw * 8 + 8 * diffCount <= lim`, with exact end pointer. -/
theorem dimgTry_ok_iff (t : Template) (img : List UInt64) (off lim : Nat) (otop act : UInt64) :
    (∃ res qEnd, dimgTry t img off lim otop act = some (res, qEnd)) ↔
      off + bitmapWords img.length * 8 + 8 * diffCount t otop act 0 img ≤ lim := by
  unfold dimgTry; constructor
  · intro ⟨res, qEnd, h⟩
    by_cases hq0 : off + bitmapWords img.length * 8 > lim
    · simp [hq0] at h
    · simp only [hq0, ↓reduceIte] at h
      by_cases hfit : off + bitmapWords img.length * 8 + 8 * diffCount t otop act 0 img ≤ lim
      · exact hfit
      · have hovf : off + bitmapWords img.length * 8 + 8 * diffCount t otop act 0 img > lim := by omega
        have hn := packSlice_overflow t otop act lim 0 img (fun _ => false) []
          (off + bitmapWords img.length * 8) (by omega) hovf
        simp_all
  · intro hfit
    have hq0 : ¬ off + bitmapWords img.length * 8 > lim := by omega
    simp only [hq0, ↓reduceIte]
    rw [packSlice_ok t otop act lim 0 img (fun _ => false) [] _ hfit] <;> simp

/-- `dimgTry` never returns an end pointer past `lim`, and stays above `off + nbw * 8`. -/
theorem dimgTry_bounds_safe (t : Template) (img : List UInt64) (off lim : Nat) (otop act : UInt64)
    {res : PackedImg} {qEnd : Nat} (hok : dimgTry t img off lim otop act = some (res, qEnd)) :
    off + bitmapWords img.length * 8 ≤ qEnd ∧ qEnd ≤ lim := by
  unfold dimgTry at hok; by_cases hq0 : off + bitmapWords img.length * 8 > lim
  · simp [hq0] at hok
  · simp only [hq0, ↓reduceIte] at hok
    exact packSlice_bounds_safe t otop act lim 0 img (fun _ => false) [] _ (by omega) hok

/-- Helper: `diffCount` on a suffix of `img` against `stplNew img otop act` is `0`. -/
private theorem diffCount_fresh_aux (img : List UInt64) (otop act : UInt64) :
    ∀ (idx : Nat) (vs : List UInt64),
      (∀ k (hk : k < vs.length), ∃ (hi : idx + k < img.length), vs[k]'hk = img[idx + k]'hi) →
      diffCount (stplNew img otop act) otop act idx vs = 0 := by
  intro idx vs
  induction vs generalizing idx with
  | nil => intro _; rfl
  | cons v vs ih =>
    intro hsub; unfold diffCount
    have ⟨hi0, hv0⟩ := hsub 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hv0 hi0
    have hm : packMismatchBit (stplNew img otop act) otop act idx v = false := by
      rw [hv0]; exact packMismatchBit_fresh img otop act hi0
    simp only [hm, Bool.false_eq_true, reduceIte, Nat.zero_add]; apply ih (idx + 1); intro k hk
    have ⟨hik, hvk⟩ := hsub (k + 1) (by simp; omega)
    have heq : idx + 1 + k = idx + (k + 1) := by omega
    refine ⟨by omega, ?_⟩
    simpa [heq, List.getElem_cons_succ] using hvk

/-- **Fresh-template zero-diff theorem**: packing `img` against `nt = stplNew img otop act`
    produces `0` differing words, so `qEnd = off + nbw * 8` (only the bitmap is stored). -/
theorem dimgTry_fresh_zero_diff (img : List UInt64) (off lim : Nat) (otop act : UInt64)
    (hfit : off + bitmapWords img.length * 8 ≤ lim) :
    dimgTry (stplNew img otop act) img off lim otop act =
      some (⟨fun _ => false, []⟩, off + bitmapWords img.length * 8) := by
  have hzero : diffCount (stplNew img otop act) otop act 0 img = 0 := by
    apply diffCount_fresh_aux img otop act 0 img <;> simp
  have hstream : diffStream (stplNew img otop act) otop act 0 img = [] := by
    have hl := diffStream_length (stplNew img otop act) otop act 0 img
    rw [hzero] at hl <;> simp_all
  have hbm : diffBitmap (stplNew img otop act) otop act 0 img (fun _ => false) = fun _ => false := by
    funext j; by_cases hj : j < img.length
    · have h1 := diffBitmap_at (stplNew img otop act) otop act 0 img (fun _ => false)
        (fun _ _ _ => rfl) hj
      simp only [Nat.zero_add] at h1; rw [h1]; exact packMismatchBit_fresh img otop act hj
    · exact diffBitmap_above (stplNew img otop act) otop act 0 img (fun _ => false) (by omega)
  unfold dimgTry
  have hq0 : ¬ off + bitmapWords img.length * 8 > lim := by omega
  simp only [hq0, ↓reduceIte]
  rw [packSlice_ok (stplNew img otop act) otop act lim 0 img (fun _ => false) [] _ (by omega)] <;> simp_all

/-- Phase 1 of `rt_acr_dimg_unpack` (`src/xa_acr_runtime_sched.aln:2572-2599`):
    populate destination word `idx` from template `t` with either `skipz = false` (`memcpy` base)
    or `skipz = true` (demand-zero TC skipping zero `Abs` words while writing `nzw`, `rtw`, `raw`),
    then apply `+ otop` on `rtw` and `+ act` on `raw`. -/
def unpackBaseWord (t : Template) (otop act : UInt64) (skipz : Bool)
    (dstInit : Nat → UInt64) (idx : Nat) : UInt64 :=
  let v0 :=
    if skipz then
      if t.nzw idx || t.rtw idx || t.raw idx then t.vals idx else dstInit idx
    else
      t.vals idx
  let v1 := if t.rtw idx then v0 + otop else v0
  if t.raw idx then v1 + act else v1

/-- Predicate recording whether `unpackBaseWord` writes to destination word `idx` when `skipz = true`. -/
def skipzWritesBase (t : Template) (idx : Nat) : Bool :=
  t.nzw idx || t.rtw idx || t.raw idx

/-- **Demand-zero base equivalence (`skipz = 0`)**: on ANY initial destination memory `dstInit`,
    `unpackBaseWord` with `skipz = false` equals `expectedWord`. -/
theorem unpackBaseWord_skipz0 {t : Template} (ht : t.Valid) (otop act : UInt64)
    (dstInit : Nat → UInt64) {idx : Nat} (hi : idx < t.nw) :
    unpackBaseWord t otop act false dstInit idx = expectedWord t otop act idx := by
  have hdisj := ht.rtw_raw_disjoint idx hi; unfold unpackBaseWord expectedWord
  cases hrt : t.rtw idx <;> cases hro : t.raw idx <;> simp_all

/-- **Demand-zero base equivalence (`skipz = 1`)**: on a zero-initialized TC (`dstInit = 0`),
    `unpackBaseWord` with `skipz = true` equals `expectedWord` at EVERY index `idx < t.nw`. -/
theorem unpackBaseWord_skipz1 {t : Template} (ht : t.Valid) (otop act : UInt64)
    {idx : Nat} (hi : idx < t.nw) :
    unpackBaseWord t otop act true (fun _ => 0) idx = expectedWord t otop act idx := by
  have hdisj := ht.rtw_raw_disjoint idx hi; unfold unpackBaseWord expectedWord
  cases hrt : t.rtw idx <;> cases hro : t.raw idx
  · cases hnz : t.nzw idx
    . have hz := (ht.abs_zero_iff_not_nzw idx hi hrt hro).mp hnz; simp [hz]
    · simp
  · simp
  · simp
  · simp [hrt, hro] at hdisj

/-- **`skipz = 1` demand-zero preservation**: on a zero `Abs` word with `bm idx = false`,
    `rt_acr_dimg_unpack` never writes to destination word `idx`, leaving untouched TC pages unfaulted. -/
theorem skipz1_untouched_zero_abs {t : Template} (ht : t.Valid) {idx : Nat} (hi : idx < t.nw)
    (hrt : t.rtw idx = false) (hro : t.raw idx = false) (hv0 : t.vals idx = 0) :
    skipzWritesBase t idx = false := by
  have hnz := (ht.abs_zero_iff_not_nzw idx hi hrt hro).mpr hv0
  simp [skipzWritesBase, hnz, hrt, hro]

/-- Full `rt_acr_dimg_unpack` over `n` words starting at `idx`, threading the stream cursor
    and writing destination `dst` in ascending index order. -/
def unpackSlice (t : Template) (bm : Nat → Bool) (otop act : UInt64) (skipz : Bool)
    (dstInit : Nat → UInt64) :
    Nat → Nat → List UInt64 → (Nat → UInt64) → (Nat → UInt64) × List UInt64
  | _, 0, stream, dst => (dst, stream)
  | idx, n + 1, stream, dst =>
    let base := unpackBaseWord t otop act skipz dstInit idx
    if bm idx then
      match stream with
      | w :: ws => unpackSlice t bm otop act skipz dstInit (idx + 1) n ws (upd dst idx w)
      | [] => unpackSlice t bm otop act skipz dstInit (idx + 1) n [] (upd dst idx base)
    else
      unpackSlice t bm otop act skipz dstInit (idx + 1) n stream (upd dst idx base)

/-- `unpackSlice` does not modify indices strictly below `idx`. -/
theorem unpackSlice_below (t : Template) (bm : Nat → Bool) (otop act : UInt64) (skipz : Bool)
    (dstInit : Nat → UInt64) (idx n : Nat) (stream : List UInt64) (dst : Nat → UInt64)
    {j : Nat} (hj : j < idx) :
    (unpackSlice t bm otop act skipz dstInit idx n stream dst).1 j = dst j := by
  induction n generalizing idx stream dst with
  | zero => rfl
  | succ n ih =>
    simp only [unpackSlice]; cases bm idx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (idx + 1) stream _ (by omega)]
      exact upd_other dst _ (by omega)
    · simp only [↓reduceIte]
      cases stream with
      | nil =>
        rw [ih (idx + 1) [] _ (by omega)]
        exact upd_other dst _ (by omega)
      | cons w ws =>
        rw [ih (idx + 1) ws _ (by omega)]
        exact upd_other dst _ (by omega)

/-- Core pack/unpack inverse lemma for any slice `vs` starting at `idx`, parameterized by
    any `skipz` mode whose base matches `expectedWord` on `[idx, idx + vs.length)`. -/
private theorem unpackSlice_pack_exact {t : Template} (ht : t.Valid) (otop act : UInt64)
    (skipz : Bool) (dstInit : Nat → UInt64) (idx : Nat) (vs : List UInt64)
    (bm : Nat → Bool) (tailStream : List UInt64) (dst : Nat → UInt64)
    (hbound : idx + vs.length ≤ t.nw)
    (hbase : ∀ j, idx ≤ j → j < idx + vs.length →
      unpackBaseWord t otop act skipz dstInit j = expectedWord t otop act j)
    (hbm : ∀ k (hk : k < vs.length), bm (idx + k) = packMismatchBit t otop act (idx + k) (vs[k]'hk)) :
    let res := unpackSlice t bm otop act skipz dstInit idx vs.length
      (diffStream t otop act idx vs ++ tailStream) dst
    res.2 = tailStream ∧
    ∀ k (hk : k < vs.length), res.1 (idx + k) = vs[k]'hk := by
  induction vs generalizing idx dst with
  | nil =>
    simp [unpackSlice, diffStream]
  | cons v vs ih =>
    have hidx_lt : idx < t.nw := by simp at hbound; omega
    have hbm0 : bm idx = packMismatchBit t otop act idx v := by
      have h0 := hbm 0 (by simp)
      simpa [Nat.add_zero, List.getElem_cons_zero] using h0
    have hbase0 : unpackBaseWord t otop act skipz dstInit idx = expectedWord t otop act idx :=
      hbase idx (Nat.le_refl _) (by simp)
    have hbm_tail : ∀ k (hk : k < vs.length),
        bm (idx + 1 + k) = packMismatchBit t otop act (idx + 1 + k) (vs[k]'hk) := by
      intro k hk
      have h1 := hbm (k + 1) (by simp; omega)
      have heq : idx + (k + 1) = idx + 1 + k := by omega
      simpa [heq, List.getElem_cons_succ] using h1
    have hbase_tail : ∀ j, idx + 1 ≤ j → j < idx + 1 + vs.length →
        unpackBaseWord t otop act skipz dstInit j = expectedWord t otop act j := by
      intro j hj1 hj2
      exact hbase j (by omega) (by simp; omega)
    have hbound_tail : idx + 1 + vs.length ≤ t.nw := by simp at hbound; omega
    dsimp only; simp only [List.length_cons, unpackSlice, diffStream, hbm0]
    cases hm : packMismatchBit t otop act idx v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hveq : v = expectedWord t otop act idx := by
        rw [packMismatchBit_iff ht otop act hidx_lt] at hm; simpa using hm
      have hrec := ih (idx + 1) (upd dst idx (unpackBaseWord t otop act skipz dstInit idx))
        hbound_tail hbase_tail hbm_tail
      refine ⟨hrec.1, ?_⟩
      intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [unpackSlice_below t bm otop act skipz dstInit (idx + 1) vs.length _ _ (by omega)]
        rw [upd_same, hbase0, hveq]
      | succ k' =>
        have hk' : k' < vs.length := by simp at hk; omega
        have heq : idx + (k' + 1) = idx + 1 + k' := by omega
        rw [heq]; simpa [List.getElem_cons_succ] using hrec.2 k' hk'
    · simp only [↓reduceIte, List.cons_append]
      have hrec := ih (idx + 1) (upd dst idx v) hbound_tail hbase_tail hbm_tail
      refine ⟨hrec.1, ?_⟩
      intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [unpackSlice_below t bm otop act skipz dstInit (idx + 1) vs.length _ _ (by omega)]
        exact upd_same dst idx v
      | succ k' =>
        have hk' : k' < vs.length := by simp at hk; omega
        have heq : idx + (k' + 1) = idx + 1 + k' := by omega
        rw [heq]; simpa [List.getElem_cons_succ] using hrec.2 k' hk'

/-- The 5 TC ranges of `rt_acr_dimg_restore` (`src/xa_acr_runtime_sched.aln:2737-2741`). -/
def restoreTc (t : Template) (bm : Nat → Bool) (otop act : UInt64)
    (fresh : Bool) (tcInit : Nat → UInt64) (stream : List UInt64) : (Nat → UInt64) × List UInt64 :=
  let p0 := unpackSlice t bm otop act fresh tcInit 0 14 stream tcInit
  let p1 := unpackSlice t bm otop act fresh tcInit 14 63 p0.2 p0.1
  let p2 := unpackSlice t bm otop act fresh tcInit 77 4 p1.2 p1.1
  let p3 := unpackSlice t bm otop act fresh tcInit 81 8 p2.2 p2.1
  unpackSlice t bm otop act fresh tcInit 89 21 p3.2 p3.1

/-- Sequential `rt_acr_dimg_restore` across all 6 image ranges: the 5 TC ranges use `fresh`
    (`skipz`), and the stack range `[110, 110 + stackWords)` always uses `skipz = false`
    (`src/xa_acr_runtime_sched.aln:2737-2742`). -/
def dimgRestore (t : Template) (packed : PackedImg) (stackWords : Nat) (otop act : UInt64)
    (fresh : Bool) (tcInit stkInit : Nat → UInt64) : (Nat → UInt64) × List UInt64 :=
  let pTc := restoreTc t packed.bm otop act fresh tcInit packed.stream
  let dstStk := fun i => if i < 110 then pTc.1 i else stkInit i
  unpackSlice t packed.bm otop act false stkInit 110 stackWords pTc.2 dstStk

/-- One-step unfolding lemma for `unpackSlice`. -/
private theorem unpackSlice_succ (t : Template) (bm : Nat → Bool) (otop act : UInt64)
    (skipz : Bool) (dstInit : Nat → UInt64) (idx n : Nat) (stream : List UInt64) (dst : Nat → UInt64) :
    unpackSlice t bm otop act skipz dstInit idx (n + 1) stream dst =
      if bm idx then
        match stream with
        | w :: ws => unpackSlice t bm otop act skipz dstInit (idx + 1) n ws (upd dst idx w)
        | [] => unpackSlice t bm otop act skipz dstInit (idx + 1) n []
            (upd dst idx (unpackBaseWord t otop act skipz dstInit idx))
      else
        unpackSlice t bm otop act skipz dstInit (idx + 1) n stream
          (upd dst idx (unpackBaseWord t otop act skipz dstInit idx)) := by rfl

/-- Helper: splitting `unpackSlice` into two adjacent contiguous slices preserves the exact result. -/
theorem unpackSlice_append (t : Template) (bm : Nat → Bool) (otop act : UInt64) (skipz : Bool)
    (dstInit : Nat → UInt64) (idx n1 n2 : Nat) (stream : List UInt64) (dst : Nat → UInt64) :
    let p := unpackSlice t bm otop act skipz dstInit idx n1 stream dst
    unpackSlice t bm otop act skipz dstInit (idx + n1) n2 p.2 p.1 =
      unpackSlice t bm otop act skipz dstInit idx (n1 + n2) stream dst := by
  induction n1 generalizing idx stream dst with
  | zero => simp [unpackSlice]
  | succ n1 ih =>
    have hadd : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [hadd, unpackSlice_succ, unpackSlice_succ]; cases bm idx
    . grind
    · simp only [↓reduceIte]
      cases stream with
      | nil => grind
      | cons w ws => grind

/-- The 5 TC unpack calls in `restoreTc` equal a single contiguous 110-word `unpackSlice`. -/
theorem restoreTc_eq_unpack110 (t : Template) (bm : Nat → Bool) (otop act : UInt64)
    (fresh : Bool) (tcInit : Nat → UInt64) (stream : List UInt64) :
    restoreTc t bm otop act fresh tcInit stream =
      unpackSlice t bm otop act fresh tcInit 0 110 stream tcInit := by
  unfold restoreTc; have a1 := unpackSlice_append t bm otop act fresh tcInit 0 14 63 stream tcInit
  have a2 := unpackSlice_append t bm otop act fresh tcInit 0 77 4 stream tcInit
  have a3 := unpackSlice_append t bm otop act fresh tcInit 0 81 8 stream tcInit
  have a4 := unpackSlice_append t bm otop act fresh tcInit 0 89 21 stream tcInit; simp_all

/-- **Pack/Unpack Bijection (`skipz = 0`, reused dirty TC)**:
    unpacking any `dimgTry`-packed image recovers every word `img[i]` and consumes the exact stream. -/
theorem pack_unpack_bijection_skipz0 {t : Template} (ht : t.Valid) (img : List UInt64)
    (off lim : Nat) (otop act : UInt64) (dstInit : Nat → UInt64)
    (hlen : img.length = t.nw) {packed : PackedImg} {qEnd : Nat}
    (hpack : dimgTry t img off lim otop act = some (packed, qEnd)) :
    let res := unpackSlice t packed.bm otop act false dstInit 0 img.length packed.stream dstInit
    res.2 = [] ∧ ∀ i (hi : i < img.length), res.1 i = img[i]'hi := by
  have hfit := (dimgTry_ok_iff t img off lim otop act).mp ⟨packed, qEnd, hpack⟩
  unfold dimgTry at hpack
  have hq0 : ¬ off + bitmapWords img.length * 8 > lim := by omega
  simp only [hq0, ↓reduceIte] at hpack
  rw [packSlice_ok t otop act lim 0 img (fun _ => false) [] _ hfit] at hpack
  rcases hpack with ⟨rfl, _⟩
  have hres := unpackSlice_pack_exact ht otop act false dstInit 0 img
    (diffBitmap t otop act 0 img (fun _ => false)) [] dstInit (by omega)
    (fun j _ hj => unpackBaseWord_skipz0 ht otop act dstInit (by omega))
    (fun k hk => diffBitmap_at t otop act 0 img (fun _ => false) (fun _ _ _ => rfl) hk)
  simpa using hres

/-- **Pack/Unpack Bijection (`skipz = 1`, demand-zero TC)**:
    unpacking any `dimgTry`-packed image onto a zero-initialized destination with `skipz = true`
    recovers every word `img[i]` and consumes the exact stream. -/
theorem pack_unpack_bijection_skipz1 {t : Template} (ht : t.Valid) (img : List UInt64)
    (off lim : Nat) (otop act : UInt64)
    (hlen : img.length = t.nw) {packed : PackedImg} {qEnd : Nat}
    (hpack : dimgTry t img off lim otop act = some (packed, qEnd)) :
    let res := unpackSlice t packed.bm otop act true (fun _ => 0) 0 img.length packed.stream (fun _ => 0)
    res.2 = [] ∧ ∀ i (hi : i < img.length), res.1 i = img[i]'hi := by
  have hfit := (dimgTry_ok_iff t img off lim otop act).mp ⟨packed, qEnd, hpack⟩
  unfold dimgTry at hpack
  have hq0 : ¬ off + bitmapWords img.length * 8 > lim := by omega
  simp only [hq0, ↓reduceIte] at hpack
  rw [packSlice_ok t otop act lim 0 img (fun _ => false) [] _ hfit] at hpack
  rcases hpack with ⟨rfl, _⟩
  have hres := unpackSlice_pack_exact ht otop act true (fun _ => 0) 0 img
    (diffBitmap t otop act 0 img (fun _ => false)) [] (fun _ => 0) (by omega)
    (fun j _ hj => unpackBaseWord_skipz1 ht otop act (by omega))
    (fun k hk => diffBitmap_at t otop act 0 img (fun _ => false) (fun _ _ _ => rfl) hk)
  simpa using hres

/-- Helper: `diffStream` splits across `l1 ++ l2`. -/
private theorem diffStream_append (t : Template) (otop act : UInt64) (idx : Nat)
    (l1 l2 : List UInt64) :
    diffStream t otop act idx (l1 ++ l2) =
      diffStream t otop act idx l1 ++ diffStream t otop act (idx + l1.length) l2 := by
  induction l1 generalizing idx with
  | nil => simp [diffStream]
  | cons v vs ih =>
    simp only [List.cons_append, List.length_cons, diffStream] <;> grind

/-- **Full 6-range `rt_acr_dimg_restore` bijection**:
    for BOTH `fresh = false` (arbitrary dirty TC) and `fresh = true` (demand-zero TC),
    restoring the 5 TC ranges followed by the stack range recovers EVERY word `img[i]`
    across `[0, 110 + stackWords)` and consumes the exact delta stream. -/
theorem dimgRestore_bijection {t : Template} (ht : t.Valid) (stackWords : Nat)
    (img : List UInt64) (off lim : Nat) (otop act : UInt64) (fresh : Bool)
    (tcInit stkInit : Nat → UInt64)
    (htcZero : fresh = true → ∀ j, j < 110 → tcInit j = 0)
    (hlen : img.length = imageWordCount stackWords) (htnw : t.nw = img.length)
    {packed : PackedImg} {qEnd : Nat}
    (hpack : dimgTry t img off lim otop act = some (packed, qEnd)) :
    let res := dimgRestore t packed stackWords otop act fresh tcInit stkInit
    res.2 = [] ∧ ∀ i (hi : i < img.length), res.1 i = img[i]'hi := by
  have hfit := (dimgTry_ok_iff t img off lim otop act).mp ⟨packed, qEnd, hpack⟩
  unfold dimgTry at hpack
  have hq0 : ¬ off + bitmapWords img.length * 8 > lim := by omega
  simp only [hq0, ↓reduceIte] at hpack
  rw [packSlice_ok t otop act lim 0 img (fun _ => false) [] _ hfit] at hpack
  rcases hpack with ⟨rfl, _⟩
  unfold dimgRestore; dsimp only; rw [restoreTc_eq_unpack110]
  have hsplit_img : img = img.take 110 ++ img.drop 110 := (List.take_append_drop 110 img).symm
  have hlen1 : (img.take 110).length = 110 := by
    rw [List.length_take, hlen, imageWordCount]; omega
  have hlen2 : (img.drop 110).length = stackWords := by
    rw [List.length_drop, hlen, imageWordCount]; omega
  have hds : diffStream t otop act 0 img =
      diffStream t otop act 0 (img.take 110) ++ diffStream t otop act 110 (img.drop 110) := by
    have h1 := diffStream_append t otop act 0 (img.take 110) (img.drop 110)
    rw [<- hsplit_img, Nat.zero_add, hlen1] at h1 <;> omega
  have htnw_ge : 110 + stackWords = t.nw := by
    rw [htnw, hlen, imageWordCount]
  have htc_base : ∀ j, 0 ≤ j → j < 0 + (img.take 110).length →
      unpackBaseWord t otop act fresh tcInit j = expectedWord t otop act j := by
    intro j _ hj
    rw [hlen1] at hj
    cases fresh with
    | false => exact unpackBaseWord_skipz0 ht otop act tcInit (by omega)
    | true =>
      have hz := htcZero rfl j hj
      have h1 := unpackBaseWord_skipz1 ht otop act (idx := j) (by omega)
      unfold unpackBaseWord at h1 ⊢
      simpa [hz] using h1
  have htc_bm : ∀ k (hk : k < (img.take 110).length),
      diffBitmap t otop act 0 img (fun _ => false) (0 + k) =
        packMismatchBit t otop act (0 + k) ((img.take 110)[k]'hk) := by
    intro k hk
    have hk' : k < img.length := by rw [hlen1] at hk; rw [hlen, imageWordCount]; omega
    have h1 := diffBitmap_at t otop act 0 img (fun _ => false) (fun _ _ _ => rfl) hk'
    simpa [List.getElem_take] using h1
  have htc_res := unpackSlice_pack_exact ht otop act fresh tcInit 0 (img.take 110)
    (diffBitmap t otop act 0 img (fun _ => false)) (diffStream t otop act 110 (img.drop 110))
    tcInit (by rw [hlen1]; omega) htc_base htc_bm
  let tcPair := unpackSlice t (diffBitmap t otop act 0 img (fun _ => false)) otop act fresh tcInit 0 110 (diffStream t otop act 0 img) tcInit
  have htc_pair_eq :
      unpackSlice t (diffBitmap t otop act 0 img (fun _ => false)) otop act fresh tcInit 0 (img.take 110).length
        (diffStream t otop act 0 (img.take 110) ++ diffStream t otop act 110 (img.drop 110)) tcInit = tcPair := by
    simp only [tcPair, hlen1, hds]
  have htc_snd : tcPair.2 = diffStream t otop act 110 (img.drop 110) := by
    rw [← htc_pair_eq]; exact htc_res.1
  have htc_fst : ∀ i (hi : i < 110), tcPair.1 i = img[i]'(by rw [hlen, imageWordCount]; omega) := by
    intro i hi; rw [<- htc_pair_eq]
    have hk : i < (img.take 110).length := by rw [hlen1]; exact hi
    have h1 := htc_res.2 i hk; simpa [List.getElem_take] using h1
  let dstStk := fun i => if i < 110 then tcPair.1 i else stkInit i
  have hstk_base : ∀ j, 110 ≤ j → j < 110 + (img.drop 110).length →
      unpackBaseWord t otop act false stkInit j = expectedWord t otop act j := by
    intro j _ hj
    exact unpackBaseWord_skipz0 ht otop act stkInit (by rw [hlen2] at hj; omega)
  have hstk_bm : ∀ k (hk : k < (img.drop 110).length),
      diffBitmap t otop act 0 img (fun _ => false) (110 + k) =
        packMismatchBit t otop act (110 + k) ((img.drop 110)[k]'hk) := by
    intro k hk
    have hk' : 110 + k < img.length := by rw [hlen2] at hk; rw [hlen, imageWordCount]; omega
    have h1 := diffBitmap_at t otop act 0 img (fun _ => false) (fun _ _ _ => rfl) hk'
    simpa [List.getElem_drop] using h1
  have hstk_res := unpackSlice_pack_exact ht otop act false stkInit 110 (img.drop 110)
    (diffBitmap t otop act 0 img (fun _ => false)) [] dstStk (by rw [hlen2]; omega) hstk_base hstk_bm
  let stkPair := unpackSlice t (diffBitmap t otop act 0 img (fun _ => false)) otop act false stkInit 110 stackWords tcPair.2 dstStk
  have hstk_pair_eq :
      unpackSlice t (diffBitmap t otop act 0 img (fun _ => false)) otop act false stkInit 110 (img.drop 110).length
        (diffStream t otop act 110 (img.drop 110) ++ []) dstStk = stkPair := by
    simp only [stkPair, hlen2, htc_snd, List.append_nil]
  change stkPair.2 = [] ∧ ∀ i (hi : i < img.length), stkPair.1 i = img[i]'hi
  refine ⟨by rw [← hstk_pair_eq]; exact hstk_res.1, ?_⟩
  intro i hi; by_cases hlt : i < 110
  · change (unpackSlice t _ otop act false stkInit 110 stackWords tcPair.2 dstStk).1 i = _
    rw [unpackSlice_below t _ otop act false stkInit 110 stackWords _ dstStk hlt]
    simp only [dstStk, hlt, reduceIte]; exact htc_fst i hlt
  · rw [← hstk_pair_eq]
    have hk : i - 110 < (img.drop 110).length := by rw [hlen2]; rw [hlen, imageWordCount] at hi; omega
    have h1 := hstk_res.2 (i - 110) hk
    have heq : 110 + (i - 110) = i := by omega
    simpa [List.getElem_drop, heq] using h1

/-- Count of set bits in `bm` strictly below `idx` (the stream rank computed by `rt_acr_dimg_word`
    at `src/xa_acr_runtime_sched.aln:2755-2758`). -/
def bitRank (bm : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitRank bm n + (if bm n then 1 else 0)

/-- Exact model of `rt_acr_dimg_word` (`src/xa_acr_runtime_sched.aln:2747-2765`):
    random-access lookup of word `idx` without unpacking the whole image. -/
def dimgWord (t : Template) (packed : PackedImg) (otop act : UInt64) (idx : Nat) : UInt64 :=
  if packed.bm idx then
    packed.stream.getD (bitRank packed.bm idx) 0
  else if t.rtw idx then
    t.vals idx + otop
  else if t.raw idx then
    t.vals idx + act
  else
    t.vals idx

/-- Helper: `bitRank` on `diffBitmap` equals `diffCount` of the prefix `img.take idx`. -/
private theorem bitRank_diffBitmap (t : Template) (otop act : UInt64) (img : List UInt64) :
    ∀ idx, idx ≤ img.length →
      bitRank (diffBitmap t otop act 0 img (fun _ => false)) idx =
        diffCount t otop act 0 (img.take idx) := by
  intro idx
  induction idx with
  | zero => intro _; rfl
  | succ n ih =>
    intro hle
    have hlt : n < img.length := by omega
    unfold bitRank
    rw [ih (by omega)]
    have htake : img.take (n + 1) = img.take n ++ [img[n]'hlt] := List.take_succ_eq_append_getElem hlt
    rw [htake]
    have hbm : diffBitmap t otop act 0 img (fun _ => false) n =
        packMismatchBit t otop act n (img[n]'hlt) := by
      simpa using diffBitmap_at t otop act 0 img (fun _ => false) (fun _ _ _ => rfl) hlt
    rw [hbm]
    have hlen : (img.take n).length = n := by rw [List.length_take]; omega
    have hds := diffStream_append t otop act 0 (img.take n) [img[n]'hlt]
    have hlen_s := diffStream_length t otop act 0 (img.take n ++ [img[n]'hlt])
    rw [hds, List.length_append, diffStream_length, diffStream_length] at hlen_s
    rw [<- hlen_s, Nat.zero_add, hlen]; simp [diffCount]

/-- **Random-access `rt_acr_dimg_word` exactness**:
    reading word `idx` from any `dimgTry`-packed image returns the exact original word `img[idx]`. -/
theorem dimgWord_eq_orig {t : Template} (ht : t.Valid) (img : List UInt64)
    (off lim : Nat) (otop act : UInt64)
    (hlen : img.length = t.nw) {packed : PackedImg} {qEnd : Nat}
    (hpack : dimgTry t img off lim otop act = some (packed, qEnd))
    {idx : Nat} (hi : idx < img.length) :
    dimgWord t packed otop act idx = img[idx]'hi := by
  have hfit := (dimgTry_ok_iff t img off lim otop act).mp ⟨packed, qEnd, hpack⟩
  unfold dimgTry at hpack
  have hq0 : ¬ off + bitmapWords img.length * 8 > lim := by omega
  simp only [hq0, ↓reduceIte] at hpack
  rw [packSlice_ok t otop act lim 0 img (fun _ => false) [] _ hfit] at hpack
  rcases hpack with ⟨rfl, _⟩
  unfold dimgWord
  have hbm : diffBitmap t otop act 0 img (fun _ => false) idx =
      packMismatchBit t otop act idx (img[idx]'hi) := by
    simpa using diffBitmap_at t otop act 0 img (fun _ => false) (fun _ _ _ => rfl) hi
  simp only [hbm]; cases hm : packMismatchBit t otop act idx (img[idx]'hi)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hveq : img[idx]'hi = expectedWord t otop act idx := by
      rw [packMismatchBit_iff ht otop act (by omega)] at hm <;> simp_all
    unfold expectedWord at hveq <;> simp_all
  · simp only [↓reduceIte]
    rw [bitRank_diffBitmap t otop act img idx (by omega)]
    have hsplit : img = img.take idx ++ img[idx]'hi :: img.drop (idx + 1) := by simp
    have hlen_t : (img.take idx).length = idx := by rw [List.length_take]; omega
    have hds_eq : diffStream t otop act 0 img =
        diffStream t otop act 0 (img.take idx) ++
          (img[idx]'hi :: diffStream t otop act (idx + 1) (img.drop (idx + 1))) := by
      have h1 := diffStream_append t otop act 0 (img.take idx) (img[idx]'hi :: img.drop (idx + 1))
      rw [← hsplit, Nat.zero_add, hlen_t] at h1
      rw [h1]
      simp [diffStream, hm]
    rw [hds_eq, <- diffStream_length t otop act 0 (img.take idx)]; simp [List.getD_eq_getElem?_getD]

/-- **`rt_acr_dimg_word` matches `rt_acr_dimg_unpack` without unpacking the whole image**:
    for every `idx < img.length`, `dimgWord` equals the word produced by `dimgRestore`. -/
theorem dimgWord_eq_restore {t : Template} (ht : t.Valid) (stackWords : Nat)
    (img : List UInt64) (off lim : Nat) (otop act : UInt64) (fresh : Bool)
    (tcInit stkInit : Nat → UInt64)
    (htcZero : fresh = true → ∀ j, j < 110 → tcInit j = 0)
    (hlen : img.length = imageWordCount stackWords) (htnw : t.nw = img.length)
    {packed : PackedImg} {qEnd : Nat}
    (hpack : dimgTry t img off lim otop act = some (packed, qEnd))
    {idx : Nat} (hi : idx < img.length) :
    dimgWord t packed otop act idx =
      (dimgRestore t packed stackWords otop act fresh tcInit stkInit).1 idx := by
  rw [dimgWord_eq_orig ht img off lim otop act htnw.symm hpack hi]
  exact ((dimgRestore_bijection ht stackWords img off lim otop act fresh tcInit stkInit htcZero
    hlen htnw hpack).2 idx hi).symm

/-- **Old-gen cleanup corollary (`rt_acr_stk_drop`)**: on a delta-coded parked block,
    `dimgWord` at indices 18, 19, 20, 36 returns the exact saved `os`, `oe`, `ob`, `os_split`. -/
theorem stk_drop_dimgWord_exact {t : Template} (ht : t.Valid) (stackWords : Nat)
    (img : List UInt64) (off lim : Nat) (otop act : UInt64)
    (hlen : img.length = imageWordCount stackWords) (htnw : t.nw = img.length)
    {packed : PackedImg} {qEnd : Nat}
    (hpack : dimgTry t img off lim otop act = some (packed, qEnd)) :
    dimgWord t packed otop act 18 = img[18]'(by rw [hlen, imageWordCount]; omega) ∧
    dimgWord t packed otop act 19 = img[19]'(by rw [hlen, imageWordCount]; omega) ∧
    dimgWord t packed otop act 20 = img[20]'(by rw [hlen, imageWordCount]; omega) ∧
    dimgWord t packed otop act 36 = img[36]'(by rw [hlen, imageWordCount]; omega) := by
  refine ⟨dimgWord_eq_orig ht img off lim otop act htnw.symm hpack _,
          dimgWord_eq_orig ht img off lim otop act htnw.symm hpack _,
          dimgWord_eq_orig ht img off lim otop act htnw.symm hpack _,
          dimgWord_eq_orig ht img off lim otop act htnw.symm hpack _⟩

/-- **Mutation 1a (buggy `skipz` omitting `rtw`/`raw` base copy)**:
    if `rt_acr_dimg_unpack` with `skipz = 1` copies only `nzw` words and skips copying `t.vals idx`
    for `rtw`/`raw` words before adding `otop`/`act`, a relocated stack pointer (`otop - 64`)
    unpacks to `otop` instead of `otop - 64`, corrupting the actor's saved stack/frame pointer. -/
def buggySkipzBaseWord (t : Template) (otop act : UInt64) (dstInit : Nat → UInt64) (idx : Nat) :
    UInt64 :=
  let v0 := if t.nzw idx then t.vals idx else dstInit idx
  let v1 := if t.rtw idx then v0 + otop else v0
  if t.raw idx then v1 + act else v1

theorem mut_skipz_omitting_rel_corrupts_toprel :
    let otop : UInt64 := 0x700000001000
    let act : UInt64 := 0x600000002000
    let savedSp : UInt64 := otop - 64
    let t := stplNew [savedSp] otop act
    buggySkipzBaseWord t otop act (fun _ => 0) 0 = otop ∧
    buggySkipzBaseWord t otop act (fun _ => 0) 0 ≠ savedSp ∧
    unpackBaseWord t otop act true (fun _ => 0) 0 = savedSp := by decide +kernel

/-- Mutation 1a also corrupts `ActRel` pointers when `t.vals idx ≠ 0` (e.g., `act + 64`). -/
theorem mut_skipz_omitting_rel_corrupts_actrel :
    let otop : UInt64 := 0x700000001000
    let act : UInt64 := 0x600000002000
    let actField : UInt64 := act + 64
    let t := stplNew [actField] otop act
    buggySkipzBaseWord t otop act (fun _ => 0) 0 = act ∧
    buggySkipzBaseWord t otop act (fun _ => 0) 0 ≠ actField ∧
    unpackBaseWord t otop act true (fun _ => 0) 0 = actField := by decide +kernel

/-- **Mutation 1b (buggy `rt_acr_dimg_pack` omitting `rt_acr_dimg_relchk`)**:
    comparing only `v ≠ t.vals idx` without rechecking `rtw`/`raw` against `otop`/`act` causes
    BOTH silent data corruption (an integer `v = dt` equals the stored offset `dt`, so the bitmap
    bit stays `0` and unpack adds `otop`, reconstructing `dt + otop ≠ v`) AND spurious diffs on
    matching `TopRel` words. -/
def buggyPackMismatchNoRelchk (t : Template) (idx : Nat) (v : UInt64) : Bool :=
  decide (v ≠ t.vals idx)

theorem mut_no_relchk_silently_corrupts_and_bloats :
    let otop1 : UInt64 := 0x700000001000
    let otop2 : UInt64 := 0x700000009000
    let act : UInt64 := 0x600000002000
    let t := stplNew [otop1 - 64] otop1 act
    let dt : UInt64 := (otop1 - 64) - otop1
    -- Silent corruption: v = dt collides with stored t.vals[0] = dt, so buggy pack drops it and unpack emits dt + otop2!
    buggyPackMismatchNoRelchk t 0 dt = false ∧
    expectedWord t otop2 act 0 ≠ dt ∧
    packMismatchBit t otop2 act 0 dt = true ∧
    -- Spurious diff: matching relocated pointer otop2 - 64 is falsely marked mismatched by buggy pack!
    buggyPackMismatchNoRelchk t 0 (otop2 - 64) = true ∧
    packMismatchBit t otop2 act 0 (otop2 - 64) = false := by decide +kernel

/-- `skipz = 0` and `skipz = 1` produce identical words everywhere on a demand-zero TC. -/
theorem unpackBaseWord_skipz_agree {t : Template} (ht : t.Valid) (otop act : UInt64)
    {idx : Nat} (hi : idx < t.nw) :
    unpackBaseWord t otop act true (fun _ => 0) idx =
      unpackBaseWord t otop act false (fun _ => 0) idx := by simp_all [unpackBaseWord_skipz0, unpackBaseWord_skipz1]

/-- `classifyWord` classifies `otop` itself and `otop - 64` as `TopRel`. -/
theorem classifyWord_otop_self (otop act : UInt64) :
    classifyWord otop otop act = .topRel := by simp [classifyWord, topRelHalf, topRelSpan]

/-- `classifyWord` classifies `act` itself as `ActRel` whenever `act` is outside the 1 MiB `TopRel`
    window around `otop`. -/
theorem classifyWord_act_self (otop act : UInt64)
    (hfar : ¬ ((act - otop) + topRelHalf < topRelSpan)) :
    classifyWord act otop act = .actRel := by
  unfold classifyWord; simp only [hfar, reduceIte]
  have hsub : act - act = 0 := by simp
  rw [hsub] <;> trivial

/-- `rt_acr_dimg_pack` over two consecutive slices equals packing their concatenation
    (justifying `rt_acr_dimg_try`'s 6 sequential `rt_acr_dimg_pack` calls). -/
theorem packSlice_append (t : Template) (otop act : UInt64) (lim : Nat)
    (idx : Nat) (l1 l2 : List UInt64) (bm : Nat → Bool) (stream : List UInt64) (q : Nat)
    (hq : q ≤ lim) :
    (match packSlice t otop act lim idx l1 bm stream q with
     | none => none
     | some (p1, q1) => packSlice t otop act lim (idx + l1.length) l2 p1.bm p1.stream q1) =
    packSlice t otop act lim idx (l1 ++ l2) bm stream q := by
  induction l1 generalizing idx bm stream q with
  | nil => simp [packSlice]
  | cons v vs ih =>
    simp only [List.cons_append, List.length_cons, packSlice]
    cases hm : packMismatchBit t otop act idx v
    . simp only [Bool.false_eq_true, reduceIte]; have h1 := ih (idx + 1) bm stream q hq
      have heq : idx + 1 + vs.length = idx + (vs.length + 1) := by omega
      simpa [heq] using h1
    . simp only [reduceIte]; by_cases hgt : q + 8 > lim
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        have h1 := ih (idx + 1) (upd bm idx true) (stream ++ [v]) (q + 8) (by omega)
        have heq : idx + 1 + vs.length = idx + (vs.length + 1) := by omega
        simpa [heq] using h1

/-- Random-access `dimgWord` on a fresh-template packed image recovers every word `img[idx]`
    with zero stream lookups. -/
theorem dimgWord_fresh_exact (img : List UInt64) (off lim : Nat) (otop act : UInt64)
    (hfit : off + bitmapWords img.length * 8 ≤ lim) {idx : Nat} (hi : idx < img.length) :
    dimgWord (stplNew img otop act) ⟨fun _ => false, []⟩ otop act idx = img[idx]'hi := by
  have hpack := dimgTry_fresh_zero_diff img off lim otop act hfit
  exact dimgWord_eq_orig (stplNew_valid img otop act) img off lim otop act rfl hpack hi

/-- When `packed.bm idx = false`, `dimgWord` directly equals `expectedWord` without touching `stream`. -/
theorem dimgWord_eq_expected_of_bm_false (t : Template) (packed : PackedImg) (otop act : UInt64)
    {idx : Nat} (hbm : packed.bm idx = false) :
    dimgWord t packed otop act idx = expectedWord t otop act idx := by simp_all [dimgWord, expectedWord]

/-- Explicit 6-call `rt_acr_dimg_try` (`src/xa_acr_runtime_sched.aln:2615-2620`) packing the
    5 TC ranges followed by the stack range `[110, 110 + stackWords)`. -/
def dimgTry6 (t : Template) (img : List UInt64) (off lim : Nat) (otop act : UInt64) :
    Option (PackedImg × Nat) :=
  let q0 := off + bitmapWords img.length * 8
  if q0 > lim then none
  else
    match packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] q0 with
    | none => none
    | some (p0, q1) =>
      match packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1 with
      | none => none
      | some (p1, q2) =>
        match packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2 with
        | none => none
        | some (p2, q3) =>
          match packSlice t otop act lim 81 ((img.drop 81).take 8) p2.bm p2.stream q3 with
          | none => none
          | some (p3, q4) =>
            match packSlice t otop act lim 89 ((img.drop 89).take 21) p3.bm p3.stream q4 with
            | none => none
            | some (p4, q5) =>
              packSlice t otop act lim 110 (img.drop 110) p4.bm p4.stream q5

/-- Helper: chaining `take a` and `drop a |>.take b` equals `take (a + b)`. -/
private theorem take_append_drop_take {α : Type} (l : List α) (a b : Nat) :
    l.take a ++ (l.drop a).take b = l.take (a + b) := by grind

/-- **6-range `rt_acr_dimg_try` equivalence**: packing the 5 TC ranges and the stack range
    sequentially produces the exact same bitmap, stream, and end pointer as single-pass `dimgTry`. -/
theorem dimgTry6_eq_dimgTry (t : Template) (stackWords : Nat) (img : List UInt64)
    (off lim : Nat) (otop act : UInt64) (hlen : img.length = imageWordCount stackWords) :
    dimgTry6 t img off lim otop act = dimgTry t img off lim otop act := by
  unfold dimgTry6 dimgTry; by_cases hq0 : off + bitmapWords img.length * 8 > lim
  · simp [hq0]
  · simp only [hq0, ↓reduceIte]
    have hqle : off + bitmapWords img.length * 8 ≤ lim := by omega
    have h110 : 110 ≤ img.length := by rw [hlen, imageWordCount]; omega
    have hl14 : (img.take 14).length = 14 := by rw [List.length_take]; omega
    have hl77 : (img.take 77).length = 77 := by rw [List.length_take]; omega
    have hl81 : (img.take 81).length = 81 := by rw [List.length_take]; omega
    have hl89 : (img.take 89).length = 89 := by rw [List.length_take]; omega
    have hl110 : (img.take 110).length = 110 := by rw [List.length_take]; omega
    have step1 : (match packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8) with
      | none => none
      | some (p0, q1) => packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1) =
      packSlice t otop act lim 0 (img.take 77) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      have ha := packSlice_append t otop act lim 0 (img.take 14) ((img.drop 14).take 63) (fun _ => false) []
        (off + bitmapWords img.length * 8) hqle
      rw [Nat.zero_add, hl14, take_append_drop_take img 14 63] at ha <;> omega
    have step2 : ∀ (p : Option (PackedImg × Nat)),
        p = packSlice t otop act lim 0 (img.take 77) (fun _ => false) [] (off + bitmapWords img.length * 8) →
        (match p with
         | none => none
         | some (p1, q2) => packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2) =
        packSlice t otop act lim 0 (img.take 81) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      intro p hp; rw [hp]
      have ha := packSlice_append t otop act lim 0 (img.take 77) ((img.drop 77).take 4) (fun _ => false) []
        (off + bitmapWords img.length * 8) hqle
      rw [Nat.zero_add, hl77, take_append_drop_take img 77 4] at ha <;> omega
    have step3 : ∀ (p : Option (PackedImg × Nat)),
        p = packSlice t otop act lim 0 (img.take 81) (fun _ => false) [] (off + bitmapWords img.length * 8) →
        (match p with
         | none => none
         | some (p2, q3) => packSlice t otop act lim 81 ((img.drop 81).take 8) p2.bm p2.stream q3) =
        packSlice t otop act lim 0 (img.take 89) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      intro p hp; rw [hp]
      have ha := packSlice_append t otop act lim 0 (img.take 81) ((img.drop 81).take 8) (fun _ => false) []
        (off + bitmapWords img.length * 8) hqle
      rw [Nat.zero_add, hl81, take_append_drop_take img 81 8] at ha <;> omega
    have step4 : ∀ (p : Option (PackedImg × Nat)),
        p = packSlice t otop act lim 0 (img.take 89) (fun _ => false) [] (off + bitmapWords img.length * 8) →
        (match p with
         | none => none
         | some (p3, q4) => packSlice t otop act lim 89 ((img.drop 89).take 21) p3.bm p3.stream q4) =
        packSlice t otop act lim 0 (img.take 110) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      intro p hp; rw [hp]
      have ha := packSlice_append t otop act lim 0 (img.take 89) ((img.drop 89).take 21) (fun _ => false) []
        (off + bitmapWords img.length * 8) hqle
      rw [Nat.zero_add, hl89, take_append_drop_take img 89 21] at ha <;> omega
    have step5 : ∀ (p : Option (PackedImg × Nat)),
        p = packSlice t otop act lim 0 (img.take 110) (fun _ => false) [] (off + bitmapWords img.length * 8) →
        (match p with
         | none => none
         | some (p4, q5) => packSlice t otop act lim 110 (img.drop 110) p4.bm p4.stream q5) =
        packSlice t otop act lim 0 img (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      intro p hp; rw [hp]
      have ha := packSlice_append t otop act lim 0 (img.take 110) (img.drop 110) (fun _ => false) []
        (off + bitmapWords img.length * 8) hqle
      rw [Nat.zero_add, hl110, List.take_append_drop] at ha <;> omega
    have m2 : (match packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8) with
      | none => none
      | some (p0, q1) =>
        match packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1 with
        | none => none
        | some (p1, q2) => packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2) =
      packSlice t otop act lim 0 (img.take 81) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      have h := step2 _ step1
      cases h0 : packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8) <;>
        (simp only [h0] at h ⊢; exact h)
    have m3 : (match packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8) with
      | none => none
      | some (p0, q1) =>
        match packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1 with
        | none => none
        | some (p1, q2) =>
          match packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2 with
          | none => none
          | some (p2, q3) => packSlice t otop act lim 81 ((img.drop 81).take 8) p2.bm p2.stream q3) =
      packSlice t otop act lim 0 (img.take 89) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      have h := step3 _ m2
      cases h0 : packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8)
      · simp only [h0] at h ⊢; exact h
      · rename_i pq0; rcases pq0 with ⟨p0, q1⟩; simp only [h0] at h ⊢
        cases h1 : packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1 <;>
          (simp only [h1] at h ⊢; exact h)
    have m4 : (match packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8) with
      | none => none
      | some (p0, q1) =>
        match packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1 with
        | none => none
        | some (p1, q2) =>
          match packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2 with
          | none => none
          | some (p2, q3) =>
            match packSlice t otop act lim 81 ((img.drop 81).take 8) p2.bm p2.stream q3 with
            | none => none
            | some (p3, q4) => packSlice t otop act lim 89 ((img.drop 89).take 21) p3.bm p3.stream q4) =
      packSlice t otop act lim 0 (img.take 110) (fun _ => false) [] (off + bitmapWords img.length * 8) := by
      have h := step4 _ m3
      cases h0 : packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8)
      · simp only [h0] at h ⊢; exact h
      · rename_i pq0; rcases pq0 with ⟨p0, q1⟩; simp only [h0] at h ⊢
        cases h1 : packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1
        · simp only [h1] at h ⊢; exact h
        · rename_i pq1; rcases pq1 with ⟨p1, q2⟩; simp only [h1] at h ⊢
          cases h2 : packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2 <;>
            (simp only [h2] at h ⊢; exact h)
    have m5 := step5 _ m4
    cases h0 : packSlice t otop act lim 0 (img.take 14) (fun _ => false) [] (off + bitmapWords img.length * 8)
    · simp only [h0] at m5 ⊢; exact m5
    · rename_i pq0; rcases pq0 with ⟨p0, q1⟩; simp only [h0] at m5 ⊢
      cases h1 : packSlice t otop act lim 14 ((img.drop 14).take 63) p0.bm p0.stream q1
      · simp only [h1] at m5 ⊢; exact m5
      · rename_i pq1; rcases pq1 with ⟨p1, q2⟩; simp only [h1] at m5 ⊢
        cases h2 : packSlice t otop act lim 77 ((img.drop 77).take 4) p1.bm p1.stream q2
        · simp only [h2] at m5 ⊢; exact m5
        · rename_i pq2; rcases pq2 with ⟨p2, q3⟩; simp only [h2] at m5 ⊢
          cases h3 : packSlice t otop act lim 81 ((img.drop 81).take 8) p2.bm p2.stream q3 <;>
            (simp only [h3] at m5 ⊢; exact m5)

/-- Precedence in `rt_acr_stpl_fill`: for EVERY 64-bit word `v` lying in BOTH the 2 MiB
    `TopRel` window around `otop` AND the 256-byte `ActRel` window around `act`, `classifyWord`
    always chooses `TopRel` (never `ActRel`). -/
theorem classifyWord_topRel_precedes_actRel (v otop act : UInt64)
    (htop : (v - otop) + topRelHalf < topRelSpan)
    (_hact : v - act < actRelSpan) :
    classifyWord v otop act = .topRel := by simp_all [classifyWord]

/-- Concrete witness of `TopRel` precedence over `ActRel` with distinct `otop ≠ act`:
    `v = act + 64` lies inside both `[otop - 1 MiB, otop + 1 MiB)` and `[act, act + 256)`,
    and `classifyWord` classifies it as `TopRel`. -/
theorem classifyWord_topRel_precedes_actRel_distinct :
    let otop : UInt64 := 0x700000200000
    let act  : UInt64 := otop - 1024
    let v    : UInt64 := act + 64
    otop ≠ act ∧
    (v - otop) + topRelHalf < topRelSpan ∧
    v - act < actRelSpan ∧
    classifyWord v otop act = .topRel := by decide +kernel

/-- Exact `TopRel` 2 MiB window boundaries (`[otop - 1048576, otop + 1048575]`). -/
theorem classifyWord_topRel_boundaries :
    let otop : UInt64 := 0x700000200000
    let act  : UInt64 := 0x600000001000
    classifyWord (otop - 1048576) otop act = .topRel ∧
    classifyWord (otop + 1048575) otop act = .topRel ∧
    classifyWord (otop + 1048576) otop act = .abs ∧
    classifyWord (otop - 1048577) otop act = .abs := by decide +kernel

/-- Exact `ActRel` 256-byte window boundaries (`[act, act + 255]`) outside `TopRel`. -/
theorem classifyWord_actRel_boundaries :
    let otop : UInt64 := 0x700000200000
    let act  : UInt64 := 0x600000001000
    classifyWord act otop act = .actRel ∧
    classifyWord (act + 255) otop act = .actRel ∧
    classifyWord (act + 256) otop act = .abs := by decide +kernel

/-- Baseline allowance in `rt_acr_dimg_scan` (`src/xa_acr_runtime_sched.aln:2675-2677`):
    `nw8 = nw / 8`; before a baseline (`base = 0`), allows `2 * nw8` (`nw/4`); once a baseline
    `base = 1 + diffs > 0` exists, allows `max(base + 15, nw8)`. -/
def scanAllow (nw base : Nat) : Nat :=
  let nw8 := nw / 8
  if base ≠ 0 ∧ base + 15 > nw8 then base + 15
  else if base = 0 then 2 * nw8 else nw8

/-- Effective scan byte limit in `rt_acr_dimg_scan` (`:2681`). -/
def scanEffLim (lim q0 nw base : Nat) (strict : Bool) : Nat :=
  let cap := q0 + scanAllow nw base * 8
  if !strict || lim < cap then lim else cap

/-- Before a slot baseline is recorded (`base = 0`), `scanAllow` grants `2 * (nw / 8)`. -/
theorem scanAllow_initial (nw : Nat) : scanAllow nw 0 = 2 * (nw / 8) := by
  simp [scanAllow]

/-- With a recorded baseline (`base > 0`), `scanAllow` is exact `max (base + 15) (nw / 8)`. -/
theorem scanAllow_with_base (nw base : Nat) (hb : base > 0) :
    scanAllow nw base = max (base + 15) (nw / 8) := by grind [scanAllow]

/-- `rt_acr_dimg_scan` never passes an effective limit above `lim` (both strict and non-strict). -/
theorem scanEffLim_le_lim (lim q0 nw base : Nat) (strict : Bool) :
    scanEffLim lim q0 nw base strict ≤ lim := by
  grind [scanAllow, scanEffLim]

/-- Non-strict `rt_acr_dimg_scan` (`strict = false`) uses the full block limit `lim`. -/
theorem scanEffLim_nonstrict (lim q0 nw base : Nat) :
    scanEffLim lim q0 nw base false = lim := by rfl

/-- MRU slot probe order `(mru + s) % 8` in `rt_acr_dimg_scan` (`:2672`) stays in `0..7` and
    is injective over `s < 8` (every one of the 8 template slots is probed once). -/
theorem scanProbe_bijective (mru : Nat) {s1 s2 : Nat} (h1 : s1 < 8) (h2 : s2 < 8)
    (heq : (mru + s1) % 8 = (mru + s2) % 8) : s1 = s2 := by omega

/-- Model of `rt_acr_dimg_free_slot` (`src/xa_acr_runtime_sched.aln:2718`): returns the first
    empty slot in `0..7` without changing `cursor`, else round-robin `cursor % 8` with `cursor + 1`. -/
def dimgFreeSlotAux (occupied : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    let idx := 7 - n
    if !occupied idx then some idx else dimgFreeSlotAux occupied n

def dimgFreeSlot (occupied : Nat → Bool) (cursor : Nat) : Nat × Nat :=
  match dimgFreeSlotAux occupied 8 with
  | some k => (k, cursor)
  | none => (cursor % 8, cursor + 1)

private theorem dimgFreeSlotAux_lt_8 (occupied : Nat → Bool) :
    ∀ n k, n ≤ 8 → dimgFreeSlotAux occupied n = some k → k < 8 := by
  intro n
  induction n with
  | zero => intro k _ h; simp [dimgFreeSlotAux] at h
  | succ n ih =>
    intro k hn h; unfold dimgFreeSlotAux at h; dsimp only at h; split at h
    · cases h; omega
    · exact ih k (by omega) h

/-- `dimgFreeSlot` always returns a valid slot index `< 8`. -/
theorem dimgFreeSlot_lt_8 (occupied : Nat → Bool) (cursor : Nat) :
    (dimgFreeSlot occupied cursor).1 < 8 := by
  unfold dimgFreeSlot
  cases h : dimgFreeSlotAux occupied 8 with
  | none => exact Nat.mod_lt cursor (by decide)
  | some k => exact dimgFreeSlotAux_lt_8 occupied 8 k (Nat.le_refl _) h

/-- When all 8 slots are occupied, `dimgFreeSlot` returns `(cursor % 8, cursor + 1)`. -/
theorem dimgFreeSlot_all_full (occupied : Nat → Bool) (cursor : Nat)
    (hfull : ∀ i, i < 8 → occupied i = true) :
    dimgFreeSlot occupied cursor = (cursor % 8, cursor + 1) := by simp_all [dimgFreeSlot, dimgFreeSlotAux]

end DimgCodecSafety

/-! ============================================================================
    Section 2: Hint Table Non-Ratchet, Bitfield Layout & Arena Termination
    (`DimgHintSafety`)
    Models `rt_acr_park_evac` (`blk+56` encoding), `rt_acr_dimg_hint`,
    `rt_acr_dimg_learn`, `rt_acr_dimg_store` (`38157f8bb` bit-40 guard),
    `rt_acr_stk_detach` (`dend == 0 -> -1` fallback), `rt_acr_cblk_shrink`,
    and `rt_acr_stpl_alloc` (4 MiB arena cap).
    ============================================================================ -/

namespace DimgHintSafety
open TemplateDeltaLaneSafety

/-- Compact block byte capacity for class `c` (`shl (+ c 1) 6` = `64 * (c + 1)`). -/
def classCap (c : Nat) : Nat := 64 * (c + 1)

/-- Learned class formula in `rt_acr_dimg_store` (`:2646`) and `rt_acr_stk_detach` (`:1259`):
    `shr (+ (- q blk) 31) 6`, giving 32 bytes of slack over `usedBytes`. -/
def learnClass (usedBytes : Nat) : Nat := (usedBytes + 31) / 64

/-- Sparse class estimate formula in `rt_acr_park_evac` (`:702`): `shr (- total 1) 6`. -/
def sparseClass (totalBytes : Nat) : Nat := (totalBytes - 1) / 64

/-- Shape key built by `rt_acr_park_evac` (`src/xa_acr_runtime.aln:699`):
    `hkey = (stk_est << 16) + hlen`. -/
def shapeKey (stkEst hlen : Nat) : Nat := (stkEst <<< 16) + hlen

/-- `blk+56` word stored by `rt_acr_park_evac` (`src/xa_acr_runtime.aln:722`):
    `hkey ||| (if hinted then 1 <<< 40 else 0)`. -/
def encodeBlk56 (hkey : Nat) (hinted : Bool) : Nat :=
  hkey ||| (if hinted then 1 <<< 40 else 0)

/-- 40-bit mask `1099511627775 = 2^40 - 1` used by `rt_acr_dimg_store` and `rt_acr_stk_detach`. -/
def hkeyMask : Nat := 1099511627775

/-- Project `hinted` flag from `blk+56` (`shr blk56 40`). -/
def decodeBlk56Hinted (w : Nat) : Nat := w >>> 40

/-- Project `hkey` from `blk+56` (`and blk56 1099511627775`). -/
def decodeBlk56Key (w : Nat) : Nat := w &&& hkeyMask

/-- Encode an `acr_dimg_hints` table entry (`or (shl key 8) (+ nc 1)`), with `nc ∈ [-1, 31]`. -/
def encodeHintEntry (key : Nat) (nc : Int) : Nat :=
  (key <<< 8) ||| (nc + 1).toNat

/-- Decode the shape key from an `acr_dimg_hints` entry (`shr e 8`). -/
def decodeHintKey (e : Nat) : Nat := e >>> 8

/-- Decode the learned class from an `acr_dimg_hints` entry (`(- (and e 255) 1)`). -/
def decodeHintClass (e : Nat) : Int := Int.ofNat (e &&& 255) - 1

/-- Constant mask check: `1099511627775 = 2^40 - 1`. -/
theorem hkeyMask_eq : hkeyMask = 2 ^ 40 - 1 := by decide +kernel

/-- **`hkey` strict 27-bit bound**: for every `rt_acr_park_evac` shape (`stkEst <= 1952`,
    `hlen <= 1024`), `hkey < 2^27 < 2^40`. -/
theorem shapeKey_lt_2pow27 {stkEst hlen : Nat} (hs : stkEst ≤ 1952) (hh : hlen ≤ 1024) :
    shapeKey stkEst hlen < 2 ^ 27 := by (simp [shapeKey] at *; omega)

/-- Every valid `rt_acr_park_evac` `hkey` fits strictly below `2^40` (bit 40 is always clear). -/
theorem shapeKey_lt_2pow40 {stkEst hlen : Nat} (hs : stkEst ≤ 1952) (hh : hlen ≤ 1024) :
    shapeKey stkEst hlen < 2 ^ 40 := by grind [shapeKey_lt_2pow27]

/-- `shapeKey` is injective on all pairs with `hlen < 2^16` (including all `hlen <= 1024`). -/
theorem shapeKey_injective {s1 h1 s2 h2 : Nat} (hh1 : h1 < 2 ^ 16) (hh2 : h2 < 2 ^ 16)
    (heq : shapeKey s1 h1 = shapeKey s2 h2) : s1 = s2 ∧ h1 = h2 := by
  simp_all [shapeKey] <;> omega

/-- `encodeBlk56` is exact addition when `hkey < 2^40`. -/
theorem encodeBlk56_eq_add {hkey : Nat} (hk : hkey < 2 ^ 40) (hinted : Bool) :
    encodeBlk56 hkey hinted = hkey + (if hinted then 2 ^ 40 else 0) := by
  unfold encodeBlk56; cases hinted
  · simp
  · simp only [↓reduceIte]
    rw [Nat.or_comm, nat_shl_or_eq_add 1 hkey 40 hk] <;> omega

/-- **`blk+56` bitfield projection (`hinted`)**: `(blk+56) >>> 40` recovers `1` iff `hinted = true`,
    `0` iff `hinted = false`, with zero interference from `hkey`. -/
theorem blk56_proj_hinted {stkEst hlen : Nat} (hs : stkEst ≤ 1952) (hh : hlen ≤ 1024)
    (hinted : Bool) :
    decodeBlk56Hinted (encodeBlk56 (shapeKey stkEst hlen) hinted) = (if hinted then 1 else 0) := by
  have hk := shapeKey_lt_2pow40 hs hh; unfold decodeBlk56Hinted
  rw [encodeBlk56_eq_add hk hinted, Nat.shiftRight_eq_div_pow]
  cases hinted <;> simp_all

/-- **`blk+56` bitfield projection (`hkey`)**: `(blk+56) &&& (2^40 - 1)` recovers `hkey` exactly,
    regardless of the bit-40 `hinted` flag. -/
theorem blk56_proj_hkey {stkEst hlen : Nat} (hs : stkEst ≤ 1952) (hh : hlen ≤ 1024)
    (hinted : Bool) :
    decodeBlk56Key (encodeBlk56 (shapeKey stkEst hlen) hinted) = shapeKey stkEst hlen := by
  have hk := shapeKey_lt_2pow40 hs hh; unfold decodeBlk56Key
  rw [encodeBlk56_eq_add hk hinted, hkeyMask_eq, Nat.and_two_pow_sub_one_eq_mod]
  cases hinted <;> simp_all

/-- **`acr_dimg_hints` entry round-trip**: for any valid key (`< 2^27`) and class `nc ∈ [-1, 31]`,
    `(key <<< 8) ||| (nc + 1)` decodes back to `(key, nc)` and fits strictly inside 64 bits. -/
theorem hintEntry_roundtrip {key : Nat} {nc : Int} (hk : key < 2 ^ 27)
    (hlo : -1 ≤ nc) (hhi : nc ≤ 31) :
    decodeHintKey (encodeHintEntry key nc) = key ∧
    decodeHintClass (encodeHintEntry key nc) = nc ∧
    encodeHintEntry key nc < 2 ^ 64 := by
  have hnat_lt : (nc + 1).toNat < 2 ^ 8 := by omega
  have hadd : encodeHintEntry key nc = key * 2 ^ 8 + (nc + 1).toNat :=
    nat_shl_or_eq_add key (nc + 1).toNat 8 hnat_lt
  refine ⟨?_, ?_, ?_⟩
  · unfold decodeHintKey
    rw [hadd, Nat.shiftRight_eq_div_pow, Nat.mul_comm key (2 ^ 8),
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt hnat_lt, Nat.add_zero]
  · unfold decodeHintClass
    rw [hadd, show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hnat_lt]
    have hto : Int.ofNat (nc + 1).toNat = nc + 1 := Int.toNat_of_nonneg (by omega)
    omega
  · rw [hadd]; omega

/-- `learnClass u` always allocates a class with at least 32 bytes of slack over `u`. -/
theorem learnClass_covers_slack (u : Nat) : u + 32 ≤ classCap (learnClass u) := by
  unfold classCap learnClass; omega

/-- `learnClass u` always covers `u` itself. -/
theorem learnClass_covers (u : Nat) : u ≤ classCap (learnClass u) := by
  grind [learnClass_covers_slack]

/-- Exact upper-32-byte threshold characterizing when `learnClass u` exceeds a fitting class `c`:
    for `u <= classCap c`, `learnClass u = c + 1` iff `u > 64 * c + 32`, and `learnClass u <= c`
    iff `u <= 64 * c + 32`. -/
theorem learnClass_exceeds_cls_iff (c u : Nat) (hfit : u ≤ classCap c) :
    (learnClass u = c + 1 ↔ 64 * c + 32 < u) ∧
    (learnClass u ≤ c ↔ u ≤ 64 * c + 32) := by
  simp_all [classCap, learnClass] <;> omega

/-- Concrete `38157f8bb` arithmetic: `296 B <= 320 B` (`classCap 4`) computes `learnClass 296 = 5`,
    and `368 B <= 384 B` (`classCap 5`) computes `learnClass 368 = 6`. -/
theorem ratchet_numbers_exact :
    296 ≤ classCap 4 ∧ learnClass 296 = 5 ∧
    368 ≤ classCap 5 ∧ learnClass 368 = 6 := by
  decide +kernel

/-- Pure model of the 64-entry `acr_dimg_hints` table (`slot -> (key, cls)` where `cls = -1` is sparse). -/
abbrev HintTable := Nat → Option (Nat × Int)

/-- Pure `rt_acr_dimg_hint(key, scls)` (`src/xa_acr_runtime_sched.aln:2695`). -/
def dimgHint (slotOf : Nat → Nat) (tbl : HintTable) (key scls : Nat) : Nat :=
  match tbl (slotOf key) with
  | some (k, hc) =>
    if k == key && hc ≥ 0 && hc < Int.ofNat scls then hc.toNat else scls
  | none => scls

/-- Pure `rt_acr_dimg_learn(key, cls)` (`src/xa_acr_runtime_sched.aln:2705`):
    only ever raises `cls` while `key` keeps its slot, or resets to `-1` (sparse). -/
def dimgLearn (slotOf : Nat → Nat) (tbl : HintTable) (key : Nat) (cls : Int) : HintTable :=
  let slot := slotOf key
  let nc : Int :=
    match tbl slot with
    | some (k, old) => if k == key && cls ≥ 0 && old > cls then old else cls
    | none => cls
  upd tbl slot (some (key, nc))

/-- `rt_acr_dimg_hint` never returns a class larger than the sparse estimate `scls`. -/
theorem dimgHint_le_sparse (slotOf : Nat → Nat) (tbl : HintTable) (key scls : Nat) :
    dimgHint slotOf tbl key scls ≤ scls := by
  grind [dimgHint]

/-- `rt_acr_dimg_learn(key, -1)` unconditionally resets `key`'s slot to `-1`. -/
theorem dimgLearn_neg1_resets (slotOf : Nat → Nat) (tbl : HintTable) (key : Nat) :
    dimgLearn slotOf tbl key (-1) (slotOf key) = some (key, -1) := by
  unfold dimgLearn; rw [upd_same]
  cases tbl (slotOf key) with
  | none => rfl
  | some p => simp

/-- After `rt_acr_dimg_learn(key, -1)`, `rt_acr_dimg_hint(key, scls)` returns `scls` (unhinted). -/
theorem dimgHint_after_learn_neg1 (slotOf : Nat → Nat) (tbl : HintTable) (key scls : Nat) :
    dimgHint slotOf (dimgLearn slotOf tbl key (-1)) key scls = scls := by simp_all [dimgHint, dimgLearn_neg1_resets]

/-- For non-negative `cls`, `rt_acr_dimg_learn` never lowers an existing hint for the same `key`. -/
theorem dimgLearn_monotone_nonneg (slotOf : Nat → Nat) (tbl : HintTable) (key : Nat)
    {old cls : Int} (hcur : tbl (slotOf key) = some (key, old)) (hcls : 0 ≤ cls) :
    dimgLearn slotOf tbl key cls (slotOf key) = some (key, max old cls) := by
  unfold dimgLearn
  rw [upd_same, hcur] <;> (simp_all; omega)

/-- After learning `0 <= c < scls` into an empty or `-1` slot for `key`, `dimgHint` returns `c`. -/
theorem dimgHint_after_learn_fresh (slotOf : Nat → Nat) (tbl : HintTable) (key c scls : Nat)
    (hprev : tbl (slotOf key) = none ∨ tbl (slotOf key) = some (key, -1)) (hlt : c < scls) :
    dimgHint slotOf (dimgLearn slotOf tbl key (Int.ofNat c)) key scls = c := by
  unfold dimgHint dimgLearn; rw [upd_same]
  rcases hprev with h | h
  . simp_all
  · rw [h]
    have hnot : ¬ ((c : Int) < -1) := by omega
    have hcond : (0 : Int) ≤ (c : Int) ∧ (c : Int) < (scls : Int) := by omega
    simp [hnot, hcond]

/-- `dimgLearn` on a key in a different slot leaves `slotOf key` untouched. -/
theorem dimgLearn_other_slot (slotOf : Nat → Nat) (tbl : HintTable) {k1 k2 : Nat} (cls : Int)
    (hdiff : slotOf k1 ≠ slotOf k2) :
    dimgLearn slotOf tbl k2 cls (slotOf k1) = tbl (slotOf k1) := by simp_all [dimgLearn, upd_other]

/-- Template arena limit constants from `rt_acr_stpl_alloc` (`src/xa_acr_runtime_sched.aln:2446`):
    64 chunks of 64 KiB = 4 MiB (`4194304` bytes). In `HintSys`, each fresh template charges one
    full 64 KiB chunk as a conservative upper bound (the real allocator bump-carves multiple
    templates of at most `176 + 384 * 8 = 3248` B per chunk; an early `mmap` failure below 4 MiB
    is not modeled separately). -/
def arenaChunkBytes : Nat := 65536
def arenaMaxBytes : Nat := 4194304
def arenaMaxChunks : Nat := 64

/-- `64 * 65536 = 4194304` (exact 4 MiB arena cap). -/
theorem arena_cap_exact : arenaMaxChunks * arenaChunkBytes = arenaMaxBytes := by decide +kernel

/-- Protocol mode distinguishing the fixed `38157f8bb` runtime from the pre-fix buggy protocol. -/
inductive HintMode where
  | faithful
  | buggyPre38157
  deriving DecidableEq, Repr

/-- Which branch of `rt_acr_stk_detach` invoked `rt_acr_cblk_shrink`:
    - `.delta`: delta-coded path (`src/xa_acr_runtime_core.aln:1259`, guarded by `hinted == 0`).
    - `.sparse`: sparse-fallback path (`src/xa_acr_runtime_core.aln:1269`, unconditional after `dend == 0`). -/
inductive ShrinkPath where
  | delta
  | sparse
  deriving DecidableEq, Repr

/-- Logged call to `rt_acr_cblk_shrink` in `rt_acr_stk_detach`. -/
structure ShrinkEvent where
  key : Nat
  targetClass : Nat
  wasHinted : Bool
  path : ShrinkPath
  deriving DecidableEq, Repr

/-- State of the hint table + template arena + compact-block park/detach telemetry. -/
structure HintSys where
  tbl : HintTable
  arenaChunks : Nat
  arenaBytes : Nat
  shrinkLog : List ShrinkEvent
  parkLog : List (Nat × Nat × Bool)    -- (key, allocatedClass, wasHinted)

/-- Initial state: empty hint table, 0 arena bytes, 0 parks, 0 shrinks. -/
def HintSys.init : HintSys where
  tbl := fun _ => none
  arenaChunks := 0
  arenaBytes := 0
  shrinkLog := []
  parkLog := []

/-- Park/detach actions for a shape `(key, scls)` with `scls <= 31`. -/
inductive HintAct where
  /-- Unhinted park (`hc = 32`), delta match fits (`usedBytes <= classCap scls`): learns `learnClass`
      and shrinks on the delta path (`core.aln:1259`). -/
  | unhintedMatch (key scls usedBytes : Nat)
  /-- Unhinted park, fresh template carved (`arenaChunks < 64`), fits with 0 diffs: no learn,
      shrinks on the delta path (`core.aln:1259`). -/
  | unhintedFreshTpl (key scls usedBytes : Nat)
  /-- Unhinted park, arena full (`arenaChunks = 64`), non-strict scan fits within `lim`: no learn,
      shrinks on the delta path (`core.aln:1259`). -/
  | unhintedArenaFullMatch (key scls usedBytes : Nat)
  /-- Unhinted park, delta store fails (`dend = 0`): learns `-1`, and if sparse fallback succeeds
      (`sparseBytes = some sb`) shrinks unconditionally on the sparse path (`core.aln:1269`). -/
  | unhintedFail (key scls : Nat) (sparseBytes : Option Nat)
  /-- Hinted park (`hc < scls <= 31`), delta match fits (`usedBytes <= classCap hc`): no delta shrink. -/
  | hintedMatch (key scls usedBytes : Nat)
  /-- Hinted park, strict scan missed so fresh template carved (`arenaChunks < 64`): fits, no learn,
      no delta shrink. -/
  | hintedFreshTpl (key scls : Nat)
  /-- Hinted park, arena full (`arenaChunks = 64`), non-strict scan (`strict = 0`) fits within `lim`:
      no delta shrink. -/
  | hintedArenaFullMatch (key scls : Nat)
  /-- Hinted park, delta store fails (`dend = 0`): `rt_acr_stk_detach` calls `rt_acr_dimg_learn(key, -1)`
      and if sparse fallback succeeds (`sparseBytes = some sb`) shrinks unconditionally on the sparse
      path (`core.aln:1269`) even though `hinted == 1`. -/
  | hintedFail (key scls : Nat) (sparseBytes : Option Nat)
  /-- Another key updates its own slot (possibly colliding with a tracked key). -/
  | otherLearn (otherKey : Nat) (cls : Int)
  deriving DecidableEq, Repr

/-- Executable step function modeling `rt_acr_park_evac` -> `rt_acr_stk_detach` -> `rt_acr_dimg_store`
    + `rt_acr_stpl_alloc` (`src/xa_acr_runtime.aln:695-725`, `src/xa_acr_runtime_core.aln:1240-1270`,
    `src/xa_acr_runtime_sched.aln:2437-2715`). -/
def stepHint (mode : HintMode) (slotOf : Nat → Nat) (s : HintSys) (a : HintAct) : Option HintSys :=
  match a with
  | .unhintedMatch key scls usedBytes =>
    if scls ≤ 31 ∧ dimgHint slotOf s.tbl key 32 = 32 ∧ usedBytes ≤ classCap scls then
      let ncls := learnClass usedBytes
      let nc := Int.ofNat ncls
      some { s with
        tbl := dimgLearn slotOf s.tbl key nc
        shrinkLog := ⟨key, ncls, false, .delta⟩ :: s.shrinkLog
        parkLog := (key, scls, false) :: s.parkLog }
    else none
  | .unhintedFreshTpl key scls usedBytes =>
    if scls ≤ 31 ∧ dimgHint slotOf s.tbl key 32 = 32 ∧ usedBytes ≤ classCap scls ∧
       s.arenaBytes < arenaMaxBytes then
      some { s with
        arenaChunks := s.arenaChunks + 1
        arenaBytes := s.arenaBytes + arenaChunkBytes
        shrinkLog := ⟨key, learnClass usedBytes, false, .delta⟩ :: s.shrinkLog
        parkLog := (key, scls, false) :: s.parkLog }
    else none
  | .unhintedArenaFullMatch key scls usedBytes =>
    if scls ≤ 31 ∧ dimgHint slotOf s.tbl key 32 = 32 ∧ usedBytes ≤ classCap scls ∧
       s.arenaBytes = arenaMaxBytes then
      some { s with
        shrinkLog := ⟨key, learnClass usedBytes, false, .delta⟩ :: s.shrinkLog
        parkLog := (key, scls, false) :: s.parkLog }
    else none
  | .unhintedFail key scls sparseBytes =>
    if scls ≤ 31 ∧ dimgHint slotOf s.tbl key 32 = 32 then
      let shrinkLog' := match sparseBytes with
        | some sb => ⟨key, sparseClass sb, false, .sparse⟩ :: s.shrinkLog
        | none => s.shrinkLog
      some { s with
        tbl := dimgLearn slotOf s.tbl key (-1)
        shrinkLog := shrinkLog'
        parkLog := (key, scls, false) :: s.parkLog }
    else none
  | .hintedMatch key scls usedBytes =>
    let hc := dimgHint slotOf s.tbl key 32
    if scls ≤ 31 ∧ hc < 32 ∧ usedBytes ≤ classCap hc then
      let tbl' := match mode with
        | .faithful => s.tbl
        | .buggyPre38157 => dimgLearn slotOf s.tbl key (Int.ofNat (learnClass usedBytes))
      some { s with
        tbl := tbl'
        parkLog := (key, hc, true) :: s.parkLog }
    else none
  | .hintedFreshTpl key scls =>
    let hc := dimgHint slotOf s.tbl key 32
    if scls ≤ 31 ∧ hc < 32 ∧ s.arenaBytes < arenaMaxBytes then
      some { s with
        arenaChunks := s.arenaChunks + 1
        arenaBytes := s.arenaBytes + arenaChunkBytes
        parkLog := (key, hc, true) :: s.parkLog }
    else none
  | .hintedArenaFullMatch key scls =>
    let hc := dimgHint slotOf s.tbl key 32
    if scls ≤ 31 ∧ hc < 32 ∧ s.arenaBytes = arenaMaxBytes then
      some { s with parkLog := (key, hc, true) :: s.parkLog }
    else none
  | .hintedFail key scls sparseBytes =>
    let hc := dimgHint slotOf s.tbl key 32
    if scls ≤ 31 ∧ hc < 32 then
      let shrinkLog' := match sparseBytes with
        | some sb => ⟨key, sparseClass sb, true, .sparse⟩ :: s.shrinkLog
        | none => s.shrinkLog
      some { s with
        tbl := dimgLearn slotOf s.tbl key (-1)
        shrinkLog := shrinkLog'
        parkLog := (key, hc, true) :: s.parkLog }
    else none
  | .otherLearn otherKey cls =>
    if -1 ≤ cls ∧ cls ≤ 31 then
      some { s with tbl := dimgLearn slotOf s.tbl otherKey cls }
    else none

/-- Reachability relation for `HintSys`. -/
inductive HintReach (mode : HintMode) (slotOf : Nat → Nat) : HintSys → Prop where
  | init : HintReach mode slotOf HintSys.init
  | step (s s' : HintSys) (a : HintAct) :
      HintReach mode slotOf s → stepHint mode slotOf s a = some s' → HintReach mode slotOf s'

/-- Global inductive invariant of `HintSys`: bounded 4 MiB template arena (at most 64 chunks of
    64 KiB), exact byte/chunk relation, and on the delta-coded path (`src/xa_acr_runtime_core.aln:1259`),
    `rt_acr_cblk_shrink` is called only when `hinted == 0`, whereas the sparse-fallback path (`:1269`)
    shrinks unconditionally after `dend == 0`. -/
structure HintInv (s : HintSys) : Prop where
  bytes_eq : s.arenaBytes = s.arenaChunks * arenaChunkBytes
  chunks_le : s.arenaChunks ≤ arenaMaxChunks
  bytes_le : s.arenaBytes ≤ arenaMaxBytes
  delta_shrink_only_unhinted : ∀ e ∈ s.shrinkLog, e.path = .delta → e.wasHinted = false

/-- Every step preserves `HintInv`. -/
theorem stepHint_preserves_inv {mode : HintMode} {slotOf : Nat → Nat} {s s' : HintSys}
    {a : HintAct} (hi : HintInv s) (hstep : stepHint mode slotOf s a = some s') :
    HintInv s' := by
  have hb := hi.bytes_eq; have hc := hi.chunks_le; have hbl := hi.bytes_le
  have hsh := hi.delta_shrink_only_unhinted
  cases a <;> dsimp only [stepHint] at hstep
  · -- unhintedMatch
    split at hstep
    · cases hstep
      refine ⟨hb, hc, hbl, ?_⟩
      intro e he hpath; simp only [List.mem_cons] at he
      rcases he with rfl | hrest
      · rfl
      · exact hsh e hrest hpath
    · simp at hstep
  · -- unhintedFreshTpl
    split at hstep
    . rename_i hcond; cases hstep
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only; unfold arenaChunkBytes at *; omega
      · dsimp only; unfold arenaChunkBytes arenaMaxBytes arenaMaxChunks at *; omega
      · dsimp only; unfold arenaChunkBytes arenaMaxBytes at *; omega
      . intro e he hpath; simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · rfl
        · exact hsh e hrest hpath
    · simp at hstep
  · -- unhintedArenaFullMatch
    split at hstep
    · cases hstep
      refine ⟨hb, hc, hbl, ?_⟩
      intro e he hpath; simp only [List.mem_cons] at he
      rcases he with rfl | hrest
      · rfl
      · exact hsh e hrest hpath
    · simp at hstep
  · -- unhintedFail
    rename_i key scls sb; split at hstep
    · cases hstep
      refine ⟨hb, hc, hbl, ?_⟩
      cases sb with
      | none => exact hsh
      | some v =>
        intro e he hpath; simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · cases hpath
        · exact hsh e hrest hpath
    · simp at hstep
  · -- hintedMatch
    split at hstep
    · cases hstep; exact ⟨hb, hc, hbl, hsh⟩
    · simp at hstep
  · -- hintedFreshTpl
    split at hstep
    . rename_i hcond; cases hstep
      refine ⟨?_, ?_, ?_, hsh⟩ <;> dsimp only <;>
        unfold arenaChunkBytes arenaMaxBytes arenaMaxChunks at * <;> omega
    · simp at hstep
  · -- hintedArenaFullMatch
    split at hstep
    · cases hstep; exact ⟨hb, hc, hbl, hsh⟩
    · simp at hstep
  · -- hintedFail
    rename_i key scls sb; split at hstep
    · cases hstep
      refine ⟨hb, hc, hbl, ?_⟩
      cases sb with
      | none => exact hsh
      | some v =>
        intro e he hpath; simp only [List.mem_cons] at he
        rcases he with rfl | hrest
        · cases hpath
        · exact hsh e hrest hpath
    · simp at hstep
  · -- otherLearn
    split at hstep
    · cases hstep; exact ⟨hb, hc, hbl, hsh⟩
    · simp at hstep

/-- **Inductive invariant**: every reachable state satisfies `HintInv`. -/
theorem hint_reachable_inv {mode : HintMode} {slotOf : Nat → Nat} {s : HintSys}
    (hr : HintReach mode slotOf s) : HintInv s := by
  induction hr with
  | init => exact ⟨by decide, by decide, by decide, fun _ h => by simp [HintSys.init] at h⟩
  | step _ _ _ _ hstep ih => exact stepHint_preserves_inv ih hstep

/-- **Bounded template arena (`acr_stpl_bytes <= 4 MiB`)**: in every reachable state,
    `arenaBytes <= 4194304` and `arenaChunks <= 64`. -/
theorem arena_bytes_bounded {mode : HintMode} {slotOf : Nat → Nat} {s : HintSys}
    (hr : HintReach mode slotOf s) :
    s.arenaBytes ≤ 4194304 ∧ s.arenaChunks ≤ 64 :=
  let hi := hint_reachable_inv hr
  ⟨hi.bytes_le, hi.chunks_le⟩

/-- Once the template arena reaches 4 MiB (`4194304` bytes), fresh template allocation fails
    closed (`none`), preventing unbounded arena growth. -/
theorem arena_full_blocks_new_tpl (mode : HintMode) (slotOf : Nat → Nat) (s : HintSys)
    (hfull : s.arenaBytes = arenaMaxBytes) (key scls usedBytes : Nat) :
    stepHint mode slotOf s (.unhintedFreshTpl key scls usedBytes) = none ∧
    stepHint mode slotOf s (.hintedFreshTpl key scls) = none := by
  unfold stepHint; simp [hfull]

/-- Predicate characterizing a fitting hinted park for `key` (match, fresh template, or
    arena-full fallback). -/
def isFittingHintedPark (key : Nat) : HintAct → Prop
  | .hintedMatch k _ _ => k = key
  | .hintedFreshTpl k _ => k = key
  | .hintedArenaFullMatch k _ => k = key
  | _ => False

/-- **`38157f8bb` Non-Ratchet Single-Step Theorem**: in `.faithful` mode, any fitting hinted
    park (`hintedMatch`, `hintedFreshTpl`, `hintedArenaFullMatch`) leaves the entire hint table
    `s.tbl` strictly unchanged, allocates exact class `hc`, and causes zero class creep! -/
theorem faithful_hinted_fit_no_ratchet {slotOf : Nat → Nat} {s s' : HintSys} {a : HintAct}
    {key : Nat} (hact : isFittingHintedPark key a)
    (hstep : stepHint .faithful slotOf s a = some s') :
    s'.tbl = s.tbl ∧
    dimgHint slotOf s'.tbl key 32 = dimgHint slotOf s.tbl key 32 ∧
    s'.parkLog = (key, dimgHint slotOf s.tbl key 32, true) :: s.parkLog := by
  cases a with
  | hintedMatch k scls u =>
    subst hact; unfold stepHint at hstep; dsimp only at hstep; split at hstep
    · cases hstep; exact ⟨rfl, rfl, rfl⟩
    · simp at hstep
  | hintedFreshTpl k scls =>
    subst hact; unfold stepHint at hstep; dsimp only at hstep; split at hstep
    · cases hstep; exact ⟨rfl, rfl, rfl⟩
    · simp at hstep
  | hintedArenaFullMatch k scls =>
    subst hact; unfold stepHint at hstep; dsimp only at hstep; split at hstep
    · cases hstep; exact ⟨rfl, rfl, rfl⟩
    · simp at hstep
  | unhintedMatch _ _ _ | unhintedFreshTpl _ _ _ | unhintedArenaFullMatch _ _ _
  | unhintedFail _ _ _ | hintedFail _ _ _ | otherLearn _ _ =>
    simp [isFittingHintedPark] at hact

/-- Run a finite sequence of actions on `HintSys`. -/
def runHint (mode : HintMode) (slotOf : Nat → Nat) : HintSys → List HintAct → Option HintSys
  | s, [] => some s
  | s, a :: as =>
    match stepHint mode slotOf s a with
    | none => none
    | some s' => runHint mode slotOf s' as

/-- Lifting a successful `runHint` trace to `HintReach`. -/
theorem runHint_reach {mode : HintMode} {slotOf : Nat → Nat} :
    ∀ (s s' : HintSys) (as : List HintAct),
      HintReach mode slotOf s → runHint mode slotOf s as = some s' → HintReach mode slotOf s'
  | s, s', [], hr, hrun => by
    simp [runHint] at hrun; subst hrun; exact hr
  | s, s', a :: as, hr, hrun => by
    unfold runHint at hrun
    cases hs : stepHint mode slotOf s a with
    | none => simp [hs] at hrun
    | some sm =>
      simp only [hs] at hrun
      exact runHint_reach sm s' as (HintReach.step s sm a hr hs) hrun

/-- **`38157f8bb` Non-Ratchet Sequence Theorem**: across ANY arbitrary sequence of fitting
    hinted parks (even with dirty-slot sizes in the upper 32 bytes `(64*hc+32, 64*(hc+1)]`),
    `.faithful` preserves `dimgHint key 32 = hc` identically and every single parked block
    uses exact class `hc` (`0` class creep across fitting delta parks). -/
theorem faithful_hinted_seq_no_ratchet {slotOf : Nat → Nat} (key : Nat)
    (as : List HintAct) (hall : ∀ a ∈ as, isFittingHintedPark key a) :
    ∀ {s s' : HintSys},
      runHint .faithful slotOf s as = some s' →
      s'.tbl = s.tbl ∧
      dimgHint slotOf s'.tbl key 32 = dimgHint slotOf s.tbl key 32 ∧
      ∀ e ∈ s'.parkLog, e ∈ s.parkLog ∨ e = (key, dimgHint slotOf s.tbl key 32, true) := by
  induction as with
  | nil =>
    intro s s' hrun
    simp [runHint] at hrun <;> simp_all
  | cons a as ih =>
    intro s s' hrun; unfold runHint at hrun
    cases hs : stepHint .faithful slotOf s a with
    | none => simp [hs] at hrun
    | some sm =>
      simp only [hs] at hrun
      have ha : isFittingHintedPark key a := hall a (by simp)
      have h1 := faithful_hinted_fit_no_ratchet ha hs
      have hrest := ih (fun x hx => hall x (by simp [hx])) hrun
      refine ⟨hrest.1.trans h1.1, hrest.2.1.trans h1.2.1, ?_⟩
      intro e he
      rcases hrest.2.2 e he with hm | hnew
      . rw [h1.2.2] at hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | hold
        · exact Or.inr rfl
        · exact Or.inl hold
      . rw [h1.2.1] at hnew; exact Or.inr hnew

/-- **No hint deadlock (`dend == 0` -> `-1` fallback)**: when a hinted park fails to fit
    (`hintedFail`, e.g., arena full and delta overflows `lim`), `rt_acr_stk_detach` resets
    `key`'s hint to `-1` so the next `rt_acr_dimg_hint(key, 32)` returns `32` (unhinted sparse),
    allowing the next park to re-learn a larger class. -/
theorem hintedFail_clears_hint_and_allows_relearn {mode : HintMode} {slotOf : Nat → Nat}
    {s s1 : HintSys} {key scls : Nat} {sb : Option Nat}
    (hfail : stepHint mode slotOf s (.hintedFail key scls sb) = some s1) :
    dimgHint slotOf s1.tbl key 32 = 32 ∧
    ∀ u, u ≤ classCap scls → learnClass u < 32 →
      ∃ s2, stepHint mode slotOf s1 (.unhintedMatch key scls u) = some s2 ∧
        dimgHint slotOf s2.tbl key 32 = learnClass u := by
  unfold stepHint at hfail; dsimp only at hfail; split at hfail
  . rename_i hcond; cases hfail
    have hclr : dimgHint slotOf (dimgLearn slotOf s.tbl key (-1)) key 32 = 32 :=
      dimgHint_after_learn_neg1 slotOf s.tbl key 32
    refine ⟨hclr, ?_⟩
    intro u hu hlt
    let shrinkLog1 : List ShrinkEvent := match sb with
      | some v => ⟨key, sparseClass v, true, .sparse⟩ :: s.shrinkLog
      | none => s.shrinkLog
    let s1' : HintSys := { s with
      tbl := dimgLearn slotOf s.tbl key (-1)
      shrinkLog := shrinkLog1
      parkLog := (key, dimgHint slotOf s.tbl key 32, true) :: s.parkLog }
    let s2 : HintSys := { s1' with
      tbl := dimgLearn slotOf s1'.tbl key (Int.ofNat (learnClass u))
      shrinkLog := ⟨key, learnClass u, false, .delta⟩ :: s1'.shrinkLog
      parkLog := (key, scls, false) :: s1'.parkLog }
    refine ⟨s2, ?_, ?_⟩
    . unfold stepHint; simp [s1', s2, shrinkLog1, hcond.1, hclr, hu]
    · exact dimgHint_after_learn_fresh slotOf (dimgLearn slotOf s.tbl key (-1)) key
        (learnClass u) 32 (Or.inr (dimgLearn_neg1_resets slotOf s.tbl key)) hlt
  · simp at hfail

/-- **Sparse-fallback unconditional shrink (`core.aln:1269`)**: unlike the delta-coded path
    (`core.aln:1259`, guarded by `hinted == 0`), a hinted park that falls back to the sparse
    format (`dend == 0`, `send != 0`) DOES invoke `rt_acr_cblk_shrink` even with `wasHinted = true`. -/
theorem hintedFail_sparse_fallback_shrinks_hinted :
    let slotOf := fun k => k % 64
    let key := shapeKey 320 64
    ∃ s, HintReach .faithful slotOf s ∧
      ⟨key, sparseClass 512, true, .sparse⟩ ∈ s.shrinkLog := by
  cases h : runHint .faithful (fun k => k % 64) HintSys.init
      [ .unhintedMatch (shapeKey 320 64) 18 256, .hintedFail (shapeKey 320 64) 18 (some 512) ] with
  | none => trivial
  | some s =>
    refine ⟨s, runHint_reach HintSys.init s _ HintReach.init h, ?_⟩
    have hmem : (match runHint .faithful (fun k => k % 64) HintSys.init
        [ .unhintedMatch (shapeKey 320 64) 18 256, .hintedFail (shapeKey 320 64) 18 (some 512) ] with
      | some st => decide (⟨shapeKey 320 64, sparseClass 512, true, .sparse⟩ ∈ st.shrinkLog)
      | none => false) = true := by decide +kernel
    simp_all

/-- **Pre-`38157f8bb` concrete ratchet counterexample**:
    without the `hinted == 0` guard in `rt_acr_dimg_store`, starting from an unhinted park
    learning `cls = 4` (`256 B -> learnClass 256 = 4`, `cap = 320 B`), a fitting dirty-slot park
    of `296 B <= 320 B` ratchets `cls 4 -> 5` (`cap = 384 B`), and a second fitting dirty-slot park
    of `368 B <= 384 B` ratchets `cls 5 -> 6`! On the EXACT same trace, `.faithful` stays locked
    at `cls = 4` (the second park of `368 B` exceeds `cap = 320 B`, taking fresh-template/fallback
    or a `312 B` dirty park keeps `cls = 4` forever). -/
def ratchetTrace (key : Nat) : List HintAct :=
  [ .unhintedMatch key 18 256,
    .hintedMatch key 18 296,
    .hintedMatch key 18 368 ]

theorem mut_pre38157_ratchets_4_to_5_to_6 :
    let slotOf := fun k => k % 64
    let key := shapeKey 296 0
    (match runHint .buggyPre38157 slotOf HintSys.init (ratchetTrace key |>.take 1) with
     | some s => dimgHint slotOf s.tbl key 32 | none => 99) = 4 ∧
    (match runHint .buggyPre38157 slotOf HintSys.init (ratchetTrace key |>.take 2) with
     | some s => dimgHint slotOf s.tbl key 32 | none => 99) = 5 ∧
    (match runHint .buggyPre38157 slotOf HintSys.init (ratchetTrace key) with
     | some s => dimgHint slotOf s.tbl key 32 | none => 99) = 6 := by decide +kernel

/-- Faithful control on the `296 B <= 320 B` dirty-slot park: `.faithful` (`38157f8bb`) keeps
    `cls = 4` across repeated fitting dirty-slot parks (`296 B`, `312 B`, `320 B`). -/
theorem faithful_control_stays_at_class_4 :
    let slotOf := fun k => k % 64
    let key := shapeKey 296 0
    let tr : List HintAct :=
      [ .unhintedMatch key 18 256,
        .hintedMatch key 18 296,
        .hintedMatch key 18 312,
        .hintedMatch key 18 320 ]
    (match runHint .faithful slotOf HintSys.init tr with
     | some s => (dimgHint slotOf s.tbl key 32, s.parkLog.map (fun x => x.2.1))
     | none => (99, [])) = (4, [4, 4, 4, 18]) := by rfl

/-- Lifting the buggy ratchet trace to reachability: there exists a reachable `.buggyPre38157`
    state where fitting parks ratcheted `cls` from `4` to `6`. -/
theorem mut_pre38157_ratchet_reachable :
    let slotOf := fun k => k % 64
    let key := shapeKey 296 0
    ∃ s, HintReach .buggyPre38157 slotOf s ∧ dimgHint slotOf s.tbl key 32 = 6 := by
  cases h : runHint .buggyPre38157 (fun k => k % 64) HintSys.init (ratchetTrace (shapeKey 296 0)) with
  | none =>
    have hc := mut_pre38157_ratchets_4_to_5_to_6.2.2; simp [h] at hc
  | some s =>
    refine ⟨s, runHint_reach HintSys.init s _ HintReach.init h, ?_⟩
    have hc := mut_pre38157_ratchets_4_to_5_to_6.2.2; simpa [h] using hc

/-- Derivation of `stk_est <= 1952` directly from `rt_acr_park_evac`'s pre-check
    (`src/xa_acr_runtime.aln:670`: `96 + (top - fpv) + sw_sz <= 2048`). -/
theorem parkEvac_stkEst_le_1952 {depth swSz : Nat} (hpre : 96 + depth + swSz ≤ 2048) :
    depth + swSz ≤ 1952 := by
  omega

/-- Snapshot offset `soff = 64 + ((hlen + 15) / 16) * 16` (`rt_acr_park_evac:697`,
    `rt_acr_stk_detach:1240`) is 16-byte aligned and tightly encloses `[64, 64 + hlen)`. -/
def snapOff (hlen : Nat) : Nat := 64 + ((hlen + 15) / 16) * 16

theorem snapOff_aligned_and_bounds (hlen : Nat) :
    snapOff hlen % 16 = 0 ∧ 64 + hlen ≤ snapOff hlen ∧ snapOff hlen ≤ 64 + hlen + 15 := by
  unfold snapOff; omega

/-- `sparseClass total` (`(total - 1) / 64`) is the tightest 64-byte block class covering `total > 0`. -/
theorem sparseClass_tight {total : Nat} (hpos : total > 0) :
    total ≤ classCap (sparseClass total) ∧ classCap (sparseClass total) < total + 64 := by
  unfold classCap sparseClass; omega

/-- Top-6-bit Fibonacci hash index `(w >>> 58)` on any 64-bit word (`w < 2^64`) lands in `0..63`. -/
theorem hintSlot_lt_64 {w : Nat} (hw : w < 2 ^ 64) : w >>> 58 < 64 := by omega

/-- Outcome of `rt_acr_cblk_shrink` (`src/xa_acr_runtime_core.aln:720-748`). -/
inductive ShrinkOutcome where
  | noop (cls : Nat)
  | relocate (ncls : Nat)
  | shrinkInPlace (ncls : Nat)
  | keep (cls : Nat)
  deriving DecidableEq, Repr

/-- Resulting block class of a `ShrinkOutcome`. -/
def ShrinkOutcome.resultClass : ShrinkOutcome → Nat
  | .noop c | .relocate c | .shrinkInPlace c | .keep c => c

/-- Exact decision core of `rt_acr_cblk_shrink`. Here `hasFree` represents whether
    `rt_acr_cblk_pop_free(ncls)` returned a non-null smaller block (`!= 0`); when
    `rt_acr_cblk_pop_free` returns `0` (`hasFree = false`), the routine falls through to
    `shrinkInPlace` (if `newest`) or `keep`. -/
def cblkShrink (cls ncls hlen : Nat) (newest hasFree : Bool) : ShrinkOutcome :=
  if ncls ≥ cls then .noop cls
  else if hasFree && hlen == 0 then .relocate ncls
  else if newest then .shrinkInPlace ncls
  else .keep cls

/-- `rt_acr_cblk_shrink` is a no-op whenever `ncls >= cls` (never grows a block). -/
theorem cblkShrink_noop_of_ge {cls ncls : Nat} (hge : ncls ≥ cls) (hlen : Nat)
    (newest hasFree : Bool) :
    cblkShrink cls ncls hlen newest hasFree = .noop cls := by simp_all [cblkShrink]

/-- `rt_acr_cblk_shrink` relocates a block ONLY when `hlen == 0` (zero evacuated heap pointers,
    so no live stack root points into `blk+64`). -/
theorem cblkShrink_relocate_requires_zero_hlen {cls ncls hlen : Nat} {newest hasFree : Bool}
    {c : Nat} (hrel : cblkShrink cls ncls hlen newest hasFree = .relocate c) :
    hlen = 0 ∧ hasFree = true ∧ c = ncls ∧ ncls < cls := by
  grind [cblkShrink]

/-- When `hlen > 0`, `rt_acr_cblk_shrink` NEVER relocates the compact block. -/
theorem cblkShrink_nonzero_hlen_no_relocate {cls ncls hlen : Nat} (hh : hlen > 0)
    (newest hasFree : Bool) (c : Nat) :
    cblkShrink cls ncls hlen newest hasFree ≠ .relocate c := by
  intro hrel; have hz := (cblkShrink_relocate_requires_zero_hlen hrel).1; omega

/-- `rt_acr_cblk_shrink` never increases the block's class (`resultClass <= cls`). -/
theorem cblkShrink_class_le (cls ncls hlen : Nat) (newest hasFree : Bool) :
    (cblkShrink cls ncls hlen newest hasFree).resultClass ≤ cls := by
  grind [ShrinkOutcome.resultClass, cblkShrink]

/-- Unhinted fresh-template creation never modifies the hint table (a fresh template stores
    zero differing words and must not teach an artificially tiny class). -/
theorem unhintedFreshTpl_preserves_tbl {mode : HintMode} {slotOf : Nat → Nat} {s s' : HintSys}
    {key scls usedBytes : Nat}
    (hstep : stepHint mode slotOf s (.unhintedFreshTpl key scls usedBytes) = some s') :
    s'.tbl = s.tbl := by
  dsimp only [stepHint] at hstep; split at hstep
  · cases hstep; rfl
  · simp at hstep

end DimgHintSafety

/-! ============================================================================
    Section 3: Lock-Free Native-Main Fan-In Lane (`MlaneSafety`)
    Models `rt_acr_mlane_push`, `rt_acr_mlane_reverse`, `rt_acr_mlane_append_chain`,
    `rt_acr_mlane_spill_locked`, `rt_acr_mlane_take_locked`, `rt_acr_mlane_pop`
    (`src/xa_acr_runtime_sched.aln`), `rt_acr_deliver_msg` main branch, and
    native-main's spin/Dekker wakeup & `act+224` accounting (`src/xa_acr_runtime.aln`).
    ============================================================================ -/

namespace MlaneSafety
open TemplateDeltaLaneSafety

/-- 48-bit pointer mask `281474976710655 = 2^48 - 1` used in `acr_mlane_head`. -/
def mlanePtrMask : Nat := 281474976710655

/-- Maximum depth admitted by `rt_acr_mlane_push` (`src/xa_acr_runtime_sched.aln:2283, 2295`). -/
def mlaneMaxDepth : Nat := 4096

/-- Encode `acr_mlane_head` word: `(depth <<< 48) ||| ptr`. -/
def encodeHead (ptr depth : Nat) : Nat := (depth <<< 48) ||| ptr

/-- Decode depth (`shr h 48`). -/
def decodeDepth (h : Nat) : Nat := h >>> 48

/-- Decode node pointer (`and h 281474976710655`). -/
def decodePtr (h : Nat) : Nat := h &&& mlanePtrMask

/-- Constant mask check: `281474976710655 = 2^48 - 1`. -/
theorem mlanePtrMask_eq : mlanePtrMask = 2 ^ 48 - 1 := by decide +kernel

/-- For any 48-bit pointer (`ptr < 2^48`) and depth (`depth <= 4096`), `encodeHead` equals
    `depth * 2^48 + ptr`, decodes both fields exactly, and fits in 64 bits. -/
theorem mlaneHead_roundtrip {ptr depth : Nat} (hp : ptr < 2 ^ 48) (hd : depth ≤ mlaneMaxDepth) :
    decodeDepth (encodeHead ptr depth) = depth ∧
    decodePtr (encodeHead ptr depth) = ptr ∧
    encodeHead ptr depth < 2 ^ 64 := by
  have hadd : encodeHead ptr depth = depth * 2 ^ 48 + ptr :=
    nat_shl_or_eq_add depth ptr 48 hp
  refine ⟨?_, ?_, ?_⟩
  . unfold decodeDepth; omega
  · unfold decodePtr
    rw [hadd, mlanePtrMask_eq, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
  . unfold mlaneMaxDepth at hd; omega

/-- `encodeHead ptr depth = 0` iff `ptr = 0 ∧ depth = 0` (when `ptr < 2^48`). -/
theorem mlaneHead_zero_iff {ptr depth : Nat} (hp : ptr < 2 ^ 48) :
    encodeHead ptr depth = 0 ↔ ptr = 0 ∧ depth = 0 := by
  (simp_all [encodeHead, nat_shl_or_eq_add]; omega)

/-- A CAS increment `depth + 1` from `depth < 4096` stays strictly below `2^16`, so the 16-bit
    depth counter in `acr_mlane_head` can never wrap or overflow. -/
theorem mlaneHead_depth_no_wrap {depth : Nat} (h : depth < mlaneMaxDepth) :
    depth + 1 ≤ mlaneMaxDepth ∧ depth + 1 < 2 ^ 16 := by
  simp_all [mlaneMaxDepth] <;> omega

/-- Because 16-byte-aligned lane nodes have `ptr % 16 = 0` (`ptr % 2 = 0`), every open head word
    `encodeHead ptr depth` is even and strictly distinct from the empty frozen sentinel `1`,
    while `decodeDepth 1 = 0` so depth-based emptiness checks treat `1` as empty. -/
theorem mlaneHead_freeze_bit_disjoint {ptr depth : Nat} (hp : ptr < 2 ^ 48) (halign : ptr % 16 = 0) :
    encodeHead ptr depth % 2 = 0 ∧ encodeHead ptr depth ≠ 1 ∧ decodeDepth 1 = 0 := by
  have hadd : encodeHead ptr depth = depth * 2 ^ 48 + ptr :=
    nat_shl_or_eq_add depth ptr 48 hp
  refine ⟨?_, ?_, by decide⟩
  all_goals omega

/-- Iterative pointer-reversal loop of `rt_acr_mlane_reverse` (`src/xa_acr_runtime_sched.aln:2352`). -/
def revLoop {α : Type} : List α → List α → List α
  | prev, [] => prev
  | prev, x :: xs => revLoop (x :: prev) xs

/-- `rt_acr_mlane_reverse` entrypoint: `revLoop [] c`. -/
def mlaneReverse {α : Type} (c : List α) : List α := revLoop [] c

/-- Loop invariant of `rt_acr_mlane_reverse`: `revLoop prev cur = cur.reverse ++ prev`. -/
theorem revLoop_spec {α : Type} (prev cur : List α) :
    revLoop prev cur = cur.reverse ++ prev := by
  induction cur generalizing prev with
  | nil => simp [revLoop]
  | cons x xs ih => simp_all [revLoop]

/-- `mlaneReverse` computes exact list reversal `c.reverse`. -/
theorem mlaneReverse_eq_reverse {α : Type} (c : List α) :
    mlaneReverse c = c.reverse := by simp [mlaneReverse, revLoop_spec]

/-- `mlaneReverse` preserves length (exact node count). -/
theorem mlaneReverse_length {α : Type} (c : List α) :
    (mlaneReverse c).length = c.length := by simp_all [mlaneReverse_eq_reverse]

/-- `mlaneReverse` is involutive. -/
theorem mlaneReverse_involutive {α : Type} (c : List α) :
    mlaneReverse (mlaneReverse c) = c := by simp [mlaneReverse_eq_reverse]

/-! ### 3.1 Per-Sender FIFO Preservation Across 4-Tier Native-Main Inbox (`MlaneFifo`) -/

/-- A message carrying its sender ID, per-sender sequence number, and immediate-word flag. -/
structure LaneMsg where
  sender : Nat
  seq : Nat
  isImm : Bool
  deriving DecidableEq, Repr

/-- 4-tier native-main inbox state:
    - `pcur`: main's private batch (`act+232` or `acr_mlane_pcur`, oldest at head)
    - `queue`: locked FIFO mailbox (`act+72..80` / `act+200`, oldest at head)
    - `ovf`: overflow chain (`acr_mlane_ovf`, already reversed FIFO, oldest at head)
    - `lane`: lock-free Treiber LIFO stack (`acr_mlane_head`, NEWEST at head)
    plus ghost logs `delivered` (oldest first) and `sent` (oldest first). -/
structure FifoSys where
  pcur : List LaneMsg
  queue : List LaneMsg
  ovf : List LaneMsg
  lane : List LaneMsg
  delivered : List LaneMsg
  sent : List LaneMsg
  deriving DecidableEq, Repr

/-- Initial empty inbox. -/
def FifoSys.init : FifoSys := ⟨[], [], [], [], [], []⟩

/-- Abstract single-FIFO view of the 4-tier inbox: oldest to youngest. -/
def logicalInbox (s : FifoSys) : List LaneMsg :=
  s.pcur ++ s.queue ++ s.ovf ++ mlaneReverse s.lane

/-- Transitions of the 4-tier inbox matching `rt_acr_mlane_push`, `rt_acr_mlane_spill_locked`,
    `rt_acr_deliver_msg`, `rt_acr_mlane_take_locked`, `rt_acr_mlane_pop`, and `rt_acr_recv_mbox_impl`. -/
inductive FifoAct where
  /-- Green sender pushes an immediate message onto the Treiber LIFO `lane`. -/
  | mlanePush (m : LaneMsg)
  /-- `rt_acr_mlane_spill_locked` drains `k` words from `ovf` into `queue` (partial on OOM). -/
  | spillOvf (k : Nat)
  /-- `rt_acr_mlane_spill_locked` drains all of `ovf` and `k` words of reversed `lane` into `queue`,
      leaving any OOM remainder in `ovf`. -/
  | spillLane (k : Nat)
  /-- `rt_acr_deliver_msg` (main branch): spills `ovf` and `lane` completely, then appends `m`
      (heap or immediate) to `queue`. -/
  | deliverLocked (m : LaneMsg)
  /-- `rt_acr_mlane_take_locked` with empty `pcur` & `queue` takes non-empty `ovf` into `pcur`. -/
  | takeOvf
  /-- `rt_acr_mlane_take_locked` with empty `pcur`, `queue`, & `ovf` takes reversed `lane` into `pcur`. -/
  | takeLane
  /-- `rt_acr_recv_mbox_impl` with empty `pcur` pops head of `queue` and optionally detaches `k`
      following immediate words into `pcur` (`act+232`). -/
  | queuePop (k : Nat)
  /-- `rt_acr_mlane_pop` / `act+232` lock-free pop from head of `pcur`. -/
  | pcurPop
  deriving DecidableEq, Repr

/-- Executable step function for `FifoSys`. -/
def stepFifo (s : FifoSys) (a : FifoAct) : Option FifoSys :=
  match a with
  | .mlanePush m =>
    if m.isImm then
      some { s with lane := m :: s.lane, sent := s.sent ++ [m] }
    else none
  | .spillOvf k =>
    if k ≤ s.ovf.length then
      some { s with queue := s.queue ++ s.ovf.take k, ovf := s.ovf.drop k }
    else none
  | .spillLane k =>
    let rev := mlaneReverse s.lane
    if k ≤ rev.length then
      some { s with
        queue := s.queue ++ s.ovf ++ rev.take k
        ovf := rev.drop k
        lane := [] }
    else none
  | .deliverLocked m =>
    some { s with
      queue := s.queue ++ s.ovf ++ mlaneReverse s.lane ++ [m]
      ovf := []
      lane := []
      sent := s.sent ++ [m] }
  | .takeOvf =>
    if s.pcur = [] ∧ s.queue = [] ∧ s.ovf ≠ [] then
      some { s with pcur := s.ovf, ovf := [] }
    else none
  | .takeLane =>
    if s.pcur = [] ∧ s.queue = [] ∧ s.ovf = [] ∧ s.lane ≠ [] then
      some { s with pcur := mlaneReverse s.lane, lane := [] }
    else none
  | .queuePop k =>
    if s.pcur = [] then
      match s.queue with
      | m :: rest =>
        if k ≤ rest.length then
          some { s with
            pcur := rest.take k
            queue := rest.drop k
            delivered := s.delivered ++ [m] }
        else none
      | [] => none
    else none
  | .pcurPop =>
    match s.pcur with
    | m :: rest => some { s with pcur := rest, delivered := s.delivered ++ [m] }
    | [] => none

/-- Reachability for `FifoSys`. -/
inductive FifoReach : FifoSys → Prop where
  | init : FifoReach FifoSys.init
  | step (s s' : FifoSys) (a : FifoAct) :
      FifoReach s → stepFifo s a = some s' → FifoReach s'

/-- Every `FifoSys` step preserves the exact linearizability equation
    `s.delivered ++ logicalInbox s = s.sent`. -/
theorem stepFifo_preserves_linearizability {s s' : FifoSys} {a : FifoAct}
    (hinv : s.delivered ++ logicalInbox s = s.sent)
    (hstep : stepFifo s a = some s') :
    s'.delivered ++ logicalInbox s' = s'.sent := by
  cases a with
  | mlanePush m =>
    dsimp only [stepFifo] at hstep; split at hstep
    · cases hstep
      unfold logicalInbox at hinv ⊢
      rw [mlaneReverse_eq_reverse, List.reverse_cons, ← mlaneReverse_eq_reverse]
      rw [<- hinv] <;> simp
    · simp at hstep
  | spillOvf k =>
    dsimp only [stepFifo] at hstep; split at hstep
    · cases hstep
      unfold logicalInbox at hinv ⊢
      simp_all
    · simp at hstep
  | spillLane k =>
    dsimp only [stepFifo] at hstep; split at hstep
    · cases hstep
      unfold logicalInbox at hinv ⊢
      have hnil : mlaneReverse ([] : List LaneMsg) = [] := rfl; simp_all
    · simp at hstep
  | deliverLocked m =>
    cases hstep
    unfold logicalInbox at hinv ⊢
    have hnil : mlaneReverse ([] : List LaneMsg) = [] := rfl
    rw [hnil, <- hinv] <;> simp
  | takeOvf =>
    dsimp only [stepFifo] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hp, hq, _⟩
      unfold logicalInbox at hinv ⊢
      simp_all
    · simp at hstep
  | takeLane =>
    dsimp only [stepFifo] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hp, hq, ho, _⟩
      unfold logicalInbox at hinv ⊢
      have hnil : mlaneReverse ([] : List LaneMsg) = [] := rfl
      rw [hp, hq, ho] at hinv <;> simp_all
    · simp at hstep
  | queuePop k =>
    dsimp only [stepFifo] at hstep; split at hstep
    · rename_i hp
      cases hq : s.queue with
      | nil => simp [hq] at hstep
      | cons m rest =>
        simp only [hq] at hstep; split at hstep
        · cases hstep
          unfold logicalInbox at hinv ⊢
          simp_all
        · simp at hstep
    · simp at hstep
  | pcurPop =>
    dsimp only [stepFifo] at hstep
    cases hp : s.pcur with
    | nil => simp [hp] at hstep
    | cons m rest =>
      simp only [hp, Option.some.injEq] at hstep; cases hstep
      unfold logicalInbox at hinv ⊢
      simp_all

/-- **Global FIFO linearizability invariant**: in every reachable state,
    `s.delivered ++ logicalInbox s = s.sent`. -/
theorem fifo_reachable_linearizable {s : FifoSys} (hr : FifoReach s) :
    s.delivered ++ logicalInbox s = s.sent := by
  induction hr with
  | init => rfl
  | step _ _ _ _ hstep ih => exact stepFifo_preserves_linearizability ih hstep

/-- Delivered messages are always an exact prefix of sent messages. -/
theorem delivered_prefix_of_sent {s : FifoSys} (hr : FifoReach s) :
    ∃ rem, s.delivered ++ rem = s.sent :=
  ⟨logicalInbox s, fifo_reachable_linearizable hr⟩

/-- **Per-sender FIFO preservation**: for EVERY sender `sid`, the messages delivered from `sid`
    are an exact prefix of the messages sent by `sid`, across all concurrent lane pushes,
    reversals, OOM spills, private batch pops, and mixed immediate+heap deliveries! -/
theorem perSender_fifo_preserved {s : FifoSys} (hr : FifoReach s) (sid : Nat) :
    ∃ rem, s.delivered.filter (fun m => m.sender == sid) ++ rem =
      s.sent.filter (fun m => m.sender == sid) := by
  refine ⟨(logicalInbox s).filter (fun m => m.sender == sid), ?_⟩
  rw [← List.filter_append, fifo_reachable_linearizable hr]

/-- Helper: any prefix of a pairwise-ordered list is pairwise-ordered. -/
theorem pairwise_of_append_left {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h : List.Pairwise R (l1 ++ l2)) : List.Pairwise R l1 := by grind

/-- **Per-sender strict sequence-number monotonicity**: if sender `sid`'s sent messages have
    strictly increasing sequence numbers, then native main receives sender `sid`'s messages in
    strictly increasing sequence order (zero reordering across mixed lane + heap sends). -/
theorem perSender_strict_order {s : FifoSys} (hr : FifoReach s) (sid : Nat)
    (hmono : List.Pairwise (· < ·) ((s.sent.filter (fun m => m.sender == sid)).map LaneMsg.seq)) :
    List.Pairwise (· < ·) ((s.delivered.filter (fun m => m.sender == sid)).map LaneMsg.seq) := by
  obtain ⟨rem, hpref⟩ := perSender_fifo_preserved hr sid
  rw [<- hpref, List.map_append] at hmono; exact pairwise_of_append_left hmono

/-- Exact message count conservation: `delivered.length + (logicalInbox s).length = sent.length`. -/
theorem fifo_count_conservation {s : FifoSys} (hr : FifoReach s) :
    s.delivered.length + (logicalInbox s).length = s.sent.length := by grind [fifo_reachable_linearizable]

/-- Length of `logicalInbox` equals the exact sum of all 4 tier lengths. -/
theorem logicalInbox_length (s : FifoSys) :
    (logicalInbox s).length = s.pcur.length + s.queue.length + s.ovf.length + s.lane.length := by
  unfold logicalInbox
  simp [List.length_append, mlaneReverse_length] <;> omega

/-- Every message in `lane` and `ovf` is an immediate word (`isImm = true`): non-immediate heap
    messages never enter the lock-free lane or its overflow chain. -/
theorem fifo_lane_and_ovf_all_imm {s : FifoSys} (hr : FifoReach s) :
    (∀ m ∈ s.lane, m.isImm = true) ∧ (∀ m ∈ s.ovf, m.isImm = true) := by
  induction hr with
  | init => exact ⟨fun _ h => by simp [FifoSys.init] at h, fun _ h => by simp [FifoSys.init] at h⟩
  | step s s' a _ hstep ih =>
    rcases ih with ⟨hlane, hovf⟩
    cases a with
    | mlanePush m =>
      dsimp only [stepFifo] at hstep; split at hstep
      . rename_i himm; cases hstep
        refine ⟨?_, hovf⟩
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact himm
        · exact hlane x hrest
      · simp at hstep
    | spillOvf k =>
      dsimp only [stepFifo] at hstep; split at hstep
      · cases hstep
        exact ⟨hlane, fun x hx => hovf x (List.mem_of_mem_drop hx)⟩
      · simp at hstep
    | spillLane k =>
      dsimp only [stepFifo] at hstep; split at hstep
      · cases hstep
        refine ⟨fun _ h => by simp at h, ?_⟩
        intro x hx; have hmem := List.mem_of_mem_drop hx
        rw [mlaneReverse_eq_reverse, List.mem_reverse] at hmem; exact hlane x hmem
      · simp at hstep
    | deliverLocked m =>
      dsimp only [stepFifo] at hstep; cases hstep
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    | takeOvf =>
      dsimp only [stepFifo] at hstep; split at hstep
      · cases hstep; exact ⟨hlane, fun _ h => by simp at h⟩
      · simp at hstep
    | takeLane =>
      dsimp only [stepFifo] at hstep; split at hstep
      · cases hstep; exact ⟨fun _ h => by simp at h, hovf⟩
      · simp at hstep
    | queuePop k =>
      dsimp only [stepFifo] at hstep; split at hstep
      · cases hq : s.queue with
        | nil => simp [hq] at hstep
        | cons m rest =>
          simp only [hq] at hstep; split at hstep
          · cases hstep; exact ⟨hlane, hovf⟩
          · simp at hstep
      · simp at hstep
    | pcurPop =>
      dsimp only [stepFifo] at hstep
      cases hp : s.pcur with
      | nil => simp [hp] at hstep
      | cons m rest =>
        simp only [hp, Option.some.injEq] at hstep; cases hstep
        exact ⟨hlane, hovf⟩

/-- Private batch precedence: while `pcur ≠ []`, `takeOvf`, `takeLane`, and `queuePop` are all
    disabled, ensuring older private-batch messages are always drained before newer tiers. -/
theorem fifo_pcur_precedence (s : FifoSys) (hne : s.pcur ≠ []) (k : Nat) :
    stepFifo s .takeOvf = none ∧
    stepFifo s .takeLane = none ∧
    stepFifo s (.queuePop k) = none := by simp_all [stepFifo]

/-- **Mutation (skipping `rt_acr_mlane_spill_locked` before locked heap delivery)**:
    if `rt_acr_deliver_msg` appends a heap message to `queue` without first spilling `lane`,
    sender 1's second (heap) message overtakes its first (immediate lane) message! -/
def buggyDeliverNoSpill (s : FifoSys) (m : LaneMsg) : FifoSys :=
  { s with queue := s.queue ++ [m], sent := s.sent ++ [m] }

theorem mut_deliver_without_spill_reorders :
    let m1 : LaneMsg := ⟨1, 1, true⟩
    let m2 : LaneMsg := ⟨1, 2, false⟩
    let s1 : FifoSys := { FifoSys.init with lane := [m1], sent := [m1] }
    let sBug := buggyDeliverNoSpill s1 m2
    logicalInbox sBug = [m2, m1] ∧
    logicalInbox sBug ≠ sBug.sent ∧
    (stepFifo s1 (.deliverLocked m2)).map (fun sOk => (logicalInbox sOk, sOk.sent)) =
      some ([m1, m2], [m1, m2]) := by decide +kernel

/-! ### 3.2 Dekker No-Lost-Wakeup Protocol (`MlaneDekker`) -/

/-- Dekker protocol mode: `.faithful` models Wave 12D (`acr_mlane_ovf` checked in main's pre-sleep
    recheck AND `rt_acr_mlane_spill_locked` wakes sleeping main on OOM `ovf != 0`); `.brokenM1`
    models Wave 12D R1 M1 (omitting both). -/
inductive DekkerMode where
  | faithful
  | brokenM1
  deriving DecidableEq, Repr

/-- Native-main sleep-protocol phase (`src/xa_acr_runtime.aln:894-985`). -/
inductive MainPh where
  | active      -- running / checking mailbox
  | prePublish  -- unlocked mlk after snapshot mseq, spinning before xchg(act+120, 1)
  | recheck     -- published sleeping=1 via xchg, about to recheck lane & ovf
  | preFutex    -- passed recheck, about to invoke futex_wait(act+152, mseq)
  | asleep      -- blocked inside kernel futex_wait(act+152, mseq)
  deriving DecidableEq, Repr

/-- State of the native-main Dekker wakeup protocol. -/
structure DekSys where
  ph : MainPh
  sleeping : Bool
  wakeSeq : Nat
  mseq : Nat
  qLen : Nat
  ovfLen : Nat
  laneLen : Nat
  pushOwed : Nat
  deriving DecidableEq, Repr

/-- Initial state: main active, not sleeping, zero messages, zero owed notifies. -/
def DekSys.init : DekSys := ⟨.active, false, 0, 0, 0, 0, 0, 0⟩

/-- Transitions of the Dekker wakeup protocol (covering `rt_acr_mlane_spill_locked` for BOTH
    empty and non-empty `acr_mlane_ovf`, including repeated OOM on an existing overflow chain). -/
inductive DekAct where
  /-- Main under `mlk` finds `queue`, `ovf`, and `lane` all empty, snapshots `mseq := wakeSeq`, unlocks. -/
  | mainSnapshot
  /-- Main publishes `act+120 := 1` via `xchg` (full StoreLoad barrier). -/
  | mainPublishSleep
  /-- Main's post-`xchg` recheck observes empty lane (and empty `ovf` in `.faithful`) and proceeds to futex. -/
  | mainRecheckPass
  /-- Main's post-`xchg` recheck observes non-empty lane (or `ovf` in `.faithful`), clears `sleeping`, returns active. -/
  | mainRecheckAbort
  /-- Main enters `futex_wait(act+152, mseq)`: blocks if `wakeSeq == mseq`, else `EAGAIN` back to active. -/
  | mainFutexWait
  /-- Main drains messages while active (abstracting `rt_acr_mlane_take_locked` / queue pop). -/
  | mainConsume (dq dovf dlane : Nat)
  /-- Sender executes `rt_acr_mlane_push` CAS onto `lane`: if `lane` was empty (`laneLen = 0`),
      this sender owes a `pushNotify` check of `act+120`. -/
  | pushCas
  /-- An empty-lane pusher executes `if (load-acq act+120 != 0) { xadd +152 1; futex_wake }`. -/
  | pushNotify
  /-- `rt_acr_mlane_spill_locked` under `mlk` with empty `ovf`: drains `lane` into `qAdd` queue
      words + `ovfAdd` overflow words (`qAdd + ovfAdd = laneLen > 0`). In `.faithful`, bumps
      `wakeSeq` and wakes sleeping main whenever `qLen == 0 ∧ (qAdd > 0 ∨ ovfAdd > 0)`; in
      `.brokenM1`, only when `qLen == 0 ∧ qAdd > 0`. -/
  | spillFromLane (qAdd ovfAdd : Nat)
  /-- `rt_acr_mlane_spill_locked` under `mlk` with non-empty `ovf` (`ovfLen > 0`) hitting repeated
      OOM while draining `ovf -> queue` (`ovfQAdd < ovfLen`, leaving `ovfLen - ovfQAdd > 0` in
      `ovf` and skipping the `lane` drain). In `.faithful`, bumps `wakeSeq` when `qLen == 0`
      (because `ovf != 0`); in `.brokenM1`, only when `qLen == 0 ∧ ovfQAdd > 0`. -/
  | spillFromOvf (ovfQAdd : Nat)
  /-- `rt_acr_mlane_spill_locked` under `mlk` with non-empty `ovf` (`ovfLen > 0`) that drains
      ALL of `ovf` into `queue` (`r == 0`) and then drains `lane` into `laneQAdd` queue words +
      `ovfAdd` overflow words (`laneQAdd + ovfAdd = laneLen`). Because `ovfLen > 0`, `qLen'` is
      strictly positive, so both modes bump `wakeSeq` when `qLen == 0`. -/
  | spillOvfThenLane (laneQAdd ovfAdd : Nat)
  /-- `rt_acr_deliver_msg` under `mlk` appends a message to `queue`: bumps `wakeSeq` and wakes
      sleeping main when `qLen == 0`. -/
  | deliverLocked
  deriving DecidableEq, Repr

/-- Executable step function for `MlaneDekker`. -/
def stepDek (mode : DekkerMode) (s : DekSys) (a : DekAct) : Option DekSys :=
  match a with
  | .mainSnapshot =>
    if s.ph = .active ∧ s.qLen = 0 ∧ s.ovfLen = 0 ∧ s.laneLen = 0 then
      some { s with ph := .prePublish, mseq := s.wakeSeq }
    else none
  | .mainPublishSleep =>
    if s.ph = .prePublish then
      some { s with ph := .recheck, sleeping := true }
    else none
  | .mainRecheckPass =>
    let cond : Bool := match mode with
      | .faithful => (s.laneLen == 0) && (s.ovfLen == 0)
      | .brokenM1 => s.laneLen == 0
    if s.ph = .recheck ∧ cond = true then
      some { s with ph := .preFutex }
    else none
  | .mainRecheckAbort =>
    let cond : Bool := match mode with
      | .faithful => (s.laneLen != 0) || (s.ovfLen != 0)
      | .brokenM1 => s.laneLen != 0
    if s.ph = .recheck ∧ cond = true then
      some { s with ph := .active, sleeping := false }
    else none
  | .mainFutexWait =>
    if s.ph = .preFutex then
      if s.wakeSeq = s.mseq then
        some { s with ph := .asleep }
      else
        some { s with ph := .active, sleeping := false }
    else none
  | .mainConsume dq dovf dlane =>
    if s.ph = .active ∧ dq ≤ s.qLen ∧ dovf ≤ s.ovfLen ∧ dlane ≤ s.laneLen then
      some { s with qLen := s.qLen - dq, ovfLen := s.ovfLen - dovf, laneLen := s.laneLen - dlane }
    else none
  | .pushCas =>
    let owed' := if s.laneLen = 0 then s.pushOwed + 1 else s.pushOwed
    some { s with laneLen := s.laneLen + 1, pushOwed := owed' }
  | .pushNotify =>
    if s.pushOwed > 0 then
      if s.sleeping then
        let ph' := if s.ph = .asleep then MainPh.active else s.ph
        let sl' := if s.ph = .asleep then false else s.sleeping
        some { s with
          wakeSeq := s.wakeSeq + 1
          pushOwed := s.pushOwed - 1
          ph := ph'
          sleeping := sl' }
      else
        some { s with pushOwed := s.pushOwed - 1 }
    else none
  | .spillFromLane qAdd ovfAdd =>
    if s.ovfLen = 0 ∧ s.laneLen > 0 ∧ qAdd + ovfAdd = s.laneLen then
      let shouldBump : Bool := match mode with
        | .faithful => (s.qLen == 0) && ((qAdd != 0) || (ovfAdd != 0))
        | .brokenM1 => (s.qLen == 0) && (qAdd != 0)
      let wseq' := if shouldBump then s.wakeSeq + 1 else s.wakeSeq
      let wakeNow : Bool := shouldBump && s.sleeping && (s.ph == .asleep)
      some { s with
        qLen := s.qLen + qAdd
        ovfLen := ovfAdd
        laneLen := 0
        wakeSeq := wseq'
        ph := if wakeNow then .active else s.ph
        sleeping := if wakeNow then false else s.sleeping }
    else none
  | .spillFromOvf ovfQAdd =>
    if s.ovfLen > 0 ∧ ovfQAdd < s.ovfLen then
      let qLen' := s.qLen + ovfQAdd
      let ovfLen' := s.ovfLen - ovfQAdd
      let shouldBump : Bool := match mode with
        | .faithful => (s.qLen == 0) && ((qLen' != 0) || (ovfLen' != 0))
        | .brokenM1 => (s.qLen == 0) && (qLen' != 0)
      let wseq' := if shouldBump then s.wakeSeq + 1 else s.wakeSeq
      let wakeNow : Bool := shouldBump && s.sleeping && (s.ph == .asleep)
      some { s with
        qLen := qLen'
        ovfLen := ovfLen'
        wakeSeq := wseq'
        ph := if wakeNow then .active else s.ph
        sleeping := if wakeNow then false else s.sleeping }
    else none
  | .spillOvfThenLane laneQAdd ovfAdd =>
    if s.ovfLen > 0 ∧ laneQAdd + ovfAdd = s.laneLen then
      let qLen' := s.qLen + s.ovfLen + laneQAdd
      let shouldBump : Bool := (s.qLen == 0) && (qLen' != 0)
      let wseq' := if shouldBump then s.wakeSeq + 1 else s.wakeSeq
      let wakeNow : Bool := shouldBump && s.sleeping && (s.ph == .asleep)
      some { s with
        qLen := qLen'
        ovfLen := ovfAdd
        laneLen := 0
        wakeSeq := wseq'
        ph := if wakeNow then .active else s.ph
        sleeping := if wakeNow then false else s.sleeping }
    else none
  | .deliverLocked =>
    let shouldBump : Bool := s.qLen == 0
    let wseq' := if shouldBump then s.wakeSeq + 1 else s.wakeSeq
    let wakeNow : Bool := shouldBump && s.sleeping && (s.ph == .asleep)
    some { s with
      qLen := s.qLen + 1
      wakeSeq := wseq'
      ph := if wakeNow then .active else s.ph
      sleeping := if wakeNow then false else s.sleeping }

/-- Reachability for `MlaneDekker`. -/
inductive DekReach (mode : DekkerMode) : DekSys → Prop where
  | init : DekReach mode DekSys.init
  | step (s s' : DekSys) (a : DekAct) :
      DekReach mode s → stepDek mode s a = some s' → DekReach mode s'

/-- Run a finite action trace on `MlaneDekker`. -/
def runDek (mode : DekkerMode) : DekSys → List DekAct → Option DekSys
  | s, [] => some s
  | s, a :: as =>
    match stepDek mode s a with
    | none => none
    | some s' => runDek mode s' as

/-- Lifting a successful `runDek` trace to `DekReach`. -/
theorem runDek_reach {mode : DekkerMode} :
    ∀ (s s' : DekSys) (as : List DekAct),
      DekReach mode s → runDek mode s as = some s' → DekReach mode s'
  | s, s', [], hr, hrun => by simp [runDek] at hrun; subst hrun; exact hr
  | s, s', a :: as, hr, hrun => by
    unfold runDek at hrun
    cases hs : stepDek mode s a with
    | none => simp [hs] at hrun
    | some sm =>
      simp only [hs] at hrun
      exact runDek_reach sm s' as (DekReach.step s sm a hr hs) hrun

/-- Inductive invariant of `.faithful` `MlaneDekker`. -/
structure DekInv (s : DekSys) : Prop where
  sleeping_iff : s.sleeping = (s.ph == .recheck || s.ph == .preFutex || s.ph == .asleep)
  mseq_le : s.ph ≠ .active → s.mseq ≤ s.wakeSeq
  same_seq_no_q_ovf : s.ph ≠ .active → s.wakeSeq = s.mseq → s.qLen = 0 ∧ s.ovfLen = 0
  preFutex_or_asleep_lane_owed :
    (s.ph = .preFutex ∨ s.ph = .asleep) → s.wakeSeq = s.mseq → s.laneLen > 0 → s.pushOwed > 0
  asleep_same_seq : s.ph = .asleep → s.wakeSeq = s.mseq

/-- Helper: any `.active` state with `sleeping = false` trivially satisfies `DekInv`. -/
private theorem dekInv_of_active {s : DekSys} (hph : s.ph = .active) (hsl : s.sleeping = false) :
    DekInv s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsl, hph]; rfl
  · intro h; exact absurd hph h
  · intro h; exact absurd hph h
  · intro h; rw [hph] at h; rcases h with h | h <;> cases h
  · intro h; rw [hph] at h; cases h

/-- Every `.faithful` step preserves `DekInv`. -/
theorem stepDek_faithful_preserves_inv {s s' : DekSys} {a : DekAct}
    (hi : DekInv s) (hstep : stepDek .faithful s a = some s') : DekInv s' := by
  have hsl := hi.sleeping_iff; have hml := hi.mseq_le; have hqo := hi.same_seq_no_q_ovf
  have hlo := hi.preFutex_or_asleep_lane_owed; have has := hi.asleep_same_seq
  cases a with
  | mainSnapshot =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hph, hq, ho, _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [hsl, hph]; rfl
      · intro _; exact Nat.le_refl _
      · intro _ _; exact ⟨hq, ho⟩
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
    · simp at hstep
  | mainPublishSleep =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hph; cases hstep
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro _; exact hml (by simp [hph])
      · intro _ hseq; exact hqo (by simp [hph]) hseq
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
    · simp at hstep
  | mainRecheckPass =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hph, hbool⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hbool
      rcases hbool with ⟨hl, ho⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [hsl, hph]; rfl
      · intro _; exact hml (by simp [hph])
      · intro _ hseq; exact hqo (by simp [hph]) hseq
      · intro _ _ hlpos; dsimp only at hlpos; omega
      · intro h; cases h
    · simp at hstep
  | mainRecheckAbort =>
    dsimp only [stepDek] at hstep; split at hstep
    . cases hstep; exact dekInv_of_active rfl rfl
    · simp at hstep
  | mainFutexWait =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hph; split at hstep
      . rename_i hseq; cases hstep
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hsl, hph]; rfl
        · intro _; dsimp only; omega
        · intro _ _; exact hqo (by simp [hph]) hseq
        · intro _ _ hlpos; exact hlo (Or.inl hph) hseq hlpos
        · intro _; exact hseq
      . cases hstep; exact dekInv_of_active rfl rfl
    · simp at hstep
  | mainConsume dq dovf dlane =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hph, _, _, _⟩
      exact dekInv_of_active hph (by rw [hsl, hph]; rfl)
    · simp at hstep
  | pushCas =>
    dsimp only [stepDek] at hstep; cases hstep
    refine ⟨hsl, hml, hqo, ?_, has⟩
    intro hph hseq _
    dsimp only at hph hseq ⊢
    by_cases hl0 : s.laneLen = 0
    · simp [hl0]
    · simp only [hl0, ↓reduceIte]
      exact hlo hph hseq (by omega)
  | pushNotify =>
    dsimp only [stepDek] at hstep; split at hstep
    · split at hstep
      . rename_i hpow hsl_true; cases hstep; by_cases hasl : s.ph = .asleep
        · exact dekInv_of_active (by simp [hasl]) (by simp [hasl])
        · simp only [hasl, ↓reduceIte]
          have hne : s.ph ≠ .active := by
            intro hact; rw [hact] at hsl; simp [hsl_true] at hsl
          have hle := hml hne
          refine ⟨hsl, fun _ => by dsimp only; omega, fun _ hseq => by dsimp only at hseq; omega,
                  fun _ hseq _ => by dsimp only at hseq; omega, fun h => absurd h hasl⟩
      . rename_i hpow hsl_false; cases hstep
        have hnot_pre : s.ph ≠ .preFutex ∧ s.ph ≠ .asleep := by
          constructor <;> intro h <;> rw [h] at hsl <;> simp [hsl_false] at hsl
        refine ⟨hsl, hml, hqo, ?_, fun h => absurd h hnot_pre.2⟩
        intro hph _ _
        rcases hph with h1 | h2
        · exact absurd h1 hnot_pre.1
        · exact absurd h2 hnot_pre.2
    · simp at hstep
  | spillFromLane qAdd ovfAdd =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨ho0, hlpos, hsum⟩
      by_cases hq0 : s.qLen = 0
      · have hbump : ((s.qLen == 0) && ((qAdd != 0) || (ovfAdd != 0))) = true := by
          have hnz : qAdd ≠ 0 ∨ ovfAdd ≠ 0 := by omega
          rcases hnz with h1 | h2
          · simp [hq0, h1]
          · simp [hq0, h2]
        by_cases hasl : s.ph = .asleep
        · have hslt : s.sleeping = true := by rw [hsl, hasl]; rfl
          exact dekInv_of_active (by simp [hbump, hslt, hasl]) (by simp [hbump, hslt, hasl])
        · have hbeqf : (s.ph == .asleep) = false := beq_false_of_ne hasl
          simp only [hbump, hbeqf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hsl, ?_, ?_, ?_, fun h => absurd h hasl⟩
          · intro hne; dsimp only at hne ⊢; have := hml hne; omega
          · intro hne hseq; dsimp only at hne hseq ⊢; have := hml hne; omega
          · intro _ _ h0; dsimp only at h0; omega
      · have hbeqf : (s.qLen == 0) = false := beq_false_of_ne hq0
        simp only [hbeqf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hnot_as : s.ph ≠ .asleep := by
          intro hasl
          exact hq0 (hqo (by simp [hasl]) (has hasl)).1
        refine ⟨hsl, hml, ?_, ?_, fun h => absurd h hnot_as⟩
        · intro hne hseq; dsimp only at hne hseq ⊢; exact absurd (hqo hne hseq).1 hq0
        · intro _ _ h0; dsimp only at h0; omega
    · simp at hstep
  | spillFromOvf ovfQAdd =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hovfpos, hlt⟩
      have hnot_as : s.ph ≠ .asleep := by
        intro hasl
        have ho0 := (hqo (by simp [hasl]) (has hasl)).2
        omega
      have hbeqf_as : (s.ph == .asleep) = false := beq_false_of_ne hnot_as
      by_cases hq0 : s.qLen = 0
      · have hovf_rem : s.ovfLen - ovfQAdd ≠ 0 := by omega
        have hbump : ((s.qLen == 0) && ((s.qLen + ovfQAdd != 0) || (s.ovfLen - ovfQAdd != 0))) = true := by
          simp [hq0, hovf_rem]
        simp only [hbump, hbeqf_as, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hsl, ?_, ?_, ?_, fun h => absurd h hnot_as⟩
        · intro hne; dsimp only at hne ⊢; have := hml hne; omega
        · intro hne hseq; dsimp only at hne hseq ⊢; have := hml hne; omega
        . intro hph hseq _; dsimp only at hph hseq
          have hne : s.ph ≠ .active := by rcases hph with h | h <;> rw [h] <;> decide
          have := hml hne; omega
      · have hbeqf : (s.qLen == 0) = false := beq_false_of_ne hq0
        simp only [hbeqf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hsl, hml, ?_, ?_, fun h => absurd h hnot_as⟩
        · intro hne hseq; dsimp only at hne hseq ⊢; exact absurd (hqo hne hseq).1 hq0
        . intro hph hseq _; dsimp only at hph hseq
          have hne : s.ph ≠ .active := by rcases hph with h | h <;> rw [h] <;> decide
          exact absurd (hqo hne hseq).1 hq0
    · simp at hstep
  | spillOvfThenLane laneQAdd ovfAdd =>
    dsimp only [stepDek] at hstep; split at hstep
    . rename_i hcond; cases hstep
      rcases hcond with ⟨hovfpos, hsum⟩
      have hnot_as : s.ph ≠ .asleep := by
        intro hasl
        have ho0 := (hqo (by simp [hasl]) (has hasl)).2
        omega
      have hbeqf_as : (s.ph == .asleep) = false := beq_false_of_ne hnot_as
      by_cases hq0 : s.qLen = 0
      · have hbump : ((s.qLen == 0) && (s.qLen + s.ovfLen + laneQAdd != 0)) = true := by
          simp [hq0]; omega
        simp only [hbump, hbeqf_as, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hsl, ?_, ?_, ?_, fun h => absurd h hnot_as⟩
        · intro hne; dsimp only at hne ⊢; have := hml hne; omega
        · intro hne hseq; dsimp only at hne hseq ⊢; have := hml hne; omega
        · intro _ _ h0; dsimp only at h0; omega
      · have hbeqf : (s.qLen == 0) = false := beq_false_of_ne hq0
        simp only [hbeqf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hsl, hml, ?_, ?_, fun h => absurd h hnot_as⟩
        · intro hne hseq; dsimp only at hne hseq ⊢; exact absurd (hqo hne hseq).1 hq0
        · intro _ _ h0; dsimp only at h0; omega
    · simp at hstep
  | deliverLocked =>
    dsimp only [stepDek] at hstep; cases hstep; by_cases hq0 : s.qLen = 0
    · by_cases hasl : s.ph = .asleep
      · have hslt : s.sleeping = true := by rw [hsl, hasl]; rfl
        exact dekInv_of_active (by simp [hq0, hslt, hasl]) (by simp [hq0, hslt, hasl])
      · have hbeqf : (s.ph == .asleep) = false := beq_false_of_ne hasl
        have hbump : (s.qLen == 0) = true := by simp [hq0]
        simp only [hbump, hbeqf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hsl, ?_, ?_, ?_, fun h => absurd h hasl⟩
        · intro hne; dsimp only at hne ⊢; have := hml hne; omega
        · intro hne hseq; dsimp only at hne hseq ⊢; have := hml hne; omega
        . intro hph hseq _; dsimp only at hph hseq
          have hne : s.ph ≠ .active := by rcases hph with h | h <;> rw [h] <;> decide
          have := hml hne; omega
    · have hbeqf : (s.qLen == 0) = false := beq_false_of_ne hq0
      simp only [hbeqf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hnotas : s.ph ≠ .asleep := by
        intro hasl
        exact hq0 (hqo (by simp [hasl]) (has hasl)).1
      refine ⟨hsl, hml, ?_, ?_, fun h => absurd h hnotas⟩
      · intro hne hseq; dsimp only at hne hseq ⊢; exact absurd (hqo hne hseq).1 hq0
      . intro hph hseq _; dsimp only at hph hseq
        have hne : s.ph ≠ .active := by rcases hph with h | h <;> rw [h] <;> decide
        exact absurd (hqo hne hseq).1 hq0

/-- **Dekker inductive invariant**: every reachable `.faithful` state satisfies `DekInv`. -/
theorem dekker_reachable_inv {s : DekSys} (hr : DekReach .faithful s) : DekInv s := by
  induction hr with
  | init => exact dekInv_of_active rfl rfl
  | step _ _ _ _ hstep ih => exact stepDek_faithful_preserves_inv ih hstep

/-- **No-lost-wakeup (queue & overflow)**: native main NEVER sleeps in `futex_wait` with a
    non-empty locked mailbox queue (`act+168 > 0`) or non-empty overflow chain (`acr_mlane_ovf > 0`). -/
theorem dekker_asleep_implies_empty_queue_and_ovf {s : DekSys} (hr : DekReach .faithful s)
    (hasl : s.ph = .asleep) : s.qLen = 0 ∧ s.ovfLen = 0 := by
  have hi := dekker_reachable_inv hr
  exact hi.same_seq_no_q_ovf (by simp [hasl]) (hi.asleep_same_seq hasl)

/-- **Dekker no-lost-wakeup (full theorem)**: whenever native main is blocked in `futex_wait`
    (`ph = .asleep`) and ANY unread message exists (`qLen > 0 ∨ ovfLen > 0 ∨ laneLen > 0`),
    an in-flight `pushNotify` step is enabled and immediately wakes main to `.active`! -/
theorem dekker_no_lost_wakeup {s : DekSys} (hr : DekReach .faithful s)
    (hasl : s.ph = .asleep) (hwork : s.qLen > 0 ∨ s.ovfLen > 0 ∨ s.laneLen > 0) :
    s.pushOwed > 0 ∧ ∃ s', stepDek .faithful s .pushNotify = some s' ∧ s'.ph = .active := by
  have hi := dekker_reachable_inv hr
  have ⟨hq0, ho0⟩ := dekker_asleep_implies_empty_queue_and_ovf hr hasl
  have hlpos : s.laneLen > 0 := by omega
  have hpow : s.pushOwed > 0 := hi.preFutex_or_asleep_lane_owed (Or.inr hasl) (hi.asleep_same_seq hasl) hlpos
  have hsl : s.sleeping = true := by rw [hi.sleeping_iff, hasl]; rfl
  let s' : DekSys := { s with wakeSeq := s.wakeSeq + 1, pushOwed := s.pushOwed - 1, ph := .active, sleeping := false }
  refine ⟨hpow, s', ?_, rfl⟩
  unfold stepDek; simp [s', hpow, hsl, hasl]

/-- **Quiescent sleep implies zero unread messages**: if native main is asleep and no pusher is
    mid-notify (`pushOwed = 0`), then `queue`, `ovf`, and `lane` are ALL empty. -/
theorem dekker_quiescent_asleep_empty {s : DekSys} (hr : DekReach .faithful s)
    (hasl : s.ph = .asleep) (hquies : s.pushOwed = 0) :
    s.qLen = 0 ∧ s.ovfLen = 0 ∧ s.laneLen = 0 := by
  have ⟨hq0, ho0⟩ := dekker_asleep_implies_empty_queue_and_ovf hr hasl
  refine ⟨hq0, ho0, ?_⟩
  by_cases h0 : s.laneLen = 0
  · exact h0
  · have hpow := (dekker_no_lost_wakeup hr hasl (Or.inr (Or.inr (by omega)))).1
    omega

/-- **Pre-sleep recheck rejects non-empty `acr_mlane_ovf`**: in `.faithful` mode, main can never
    pass recheck into `preFutex` while `ovfLen > 0`. -/
theorem dekker_recheck_blocks_on_ovf (s : DekSys) (hovf : s.ovfLen > 0) :
    stepDek .faithful s .mainRecheckPass = none := by
  unfold stepDek
  have hbeqf : (s.ovfLen == 0) = false := beq_false_of_ne (by omega)
  simp [hbeqf]

/-- **Spill OOM wakes sleeping main**: if main is `.asleep` and `rt_acr_mlane_spill_locked` drains
    `lane` into `ovf` under OOM (`qAdd = 0, ovfAdd = laneLen > 0`), main is woken to `.active`. -/
theorem dekker_spill_oom_wakes_asleep {s s' : DekSys} (hr : DekReach .faithful s)
    (hasl : s.ph = .asleep) (hstep : stepDek .faithful s (.spillFromLane 0 s.laneLen) = some s') :
    s'.ph = .active ∧ s'.sleeping = false ∧ s'.wakeSeq = s.wakeSeq + 1 := by
  have hi := dekker_reachable_inv hr
  have ⟨hq0, _⟩ := dekker_asleep_implies_empty_queue_and_ovf hr hasl
  have hsl : s.sleeping = true := by rw [hi.sleeping_iff, hasl]; rfl
  dsimp only [stepDek] at hstep; split at hstep
  · rename_i hcond
    have hlpos : s.laneLen ≠ 0 := by omega
    cases hstep <;> simp_all
  · simp at hstep

/-- **Mutation M1 (Wave 12D R1 M1: omitting `acr_mlane_ovf` check & spill OOM wakeup)**:
    concrete 7-step trace where main snapshots `mseq = 0`, a sender pushes onto `lane` before
    main sets `sleeping = 1`, `spill_locked` hits OOM moving the word to `ovf` without bumping
    `wakeSeq`, and main enters `futex_wait(mseq = 0)` and **deadlocks forever** with `ovfLen = 1`
    and `pushOwed = 0`! -/
def m1DeadlockTrace : List DekAct :=
  [ .mainSnapshot,
    .pushCas,
    .pushNotify,
    .spillFromLane 0 1,
    .mainPublishSleep,
    .mainRecheckPass,
    .mainFutexWait ]

theorem mut_m1_oom_spill_deadlocks :
    ∃ s, DekReach .brokenM1 s ∧ s.ph = .asleep ∧ s.ovfLen = 1 ∧ s.pushOwed = 0 := by
  have hrun : runDek .brokenM1 DekSys.init m1DeadlockTrace =
      some ⟨.asleep, true, 0, 0, 0, 1, 0, 0⟩ := by decide
  exact ⟨_, runDek_reach DekSys.init _ m1DeadlockTrace DekReach.init hrun, rfl, rfl, rfl⟩

/-- **Faithful control on the M1 trace**: on the exact same first 5 steps, `.faithful` rejects
    `mainRecheckPass` (because `ovfLen = 1 > 0` AND `wakeSeq = 1 ≠ 0`), forcing `mainRecheckAbort`
    back to `.active` with zero deadlock! -/
theorem faithful_m1_control_no_deadlock :
    runDek .faithful DekSys.init m1DeadlockTrace = none ∧
    runDek .faithful DekSys.init (m1DeadlockTrace.take 5 ++ [.mainRecheckAbort]) =
      some ⟨.active, false, 1, 0, 0, 1, 0, 0⟩ := by
  decide +kernel

/-- `wakeSeq` (`act+152`) is monotonically non-decreasing across every step of `MlaneDekker`. -/
theorem dekker_wakeSeq_monotone {mode : DekkerMode} {s s' : DekSys} {a : DekAct}
    (hstep : stepDek mode s a = some s') : s.wakeSeq ≤ s'.wakeSeq := by
  cases a <;> dsimp only [stepDek] at hstep
  · split at hstep
    · cases hstep; exact Nat.le_refl _
    · simp at hstep
  · split at hstep
    · cases hstep; exact Nat.le_refl _
    · simp at hstep
  · cases mode <;> (dsimp only at hstep; split at hstep) <;> (try simp at hstep) <;> (cases hstep; exact Nat.le_refl _)
  · cases mode <;> (dsimp only at hstep; split at hstep) <;> (try simp at hstep) <;> (cases hstep; exact Nat.le_refl _)
  · split at hstep
    · split at hstep <;> (cases hstep; exact Nat.le_refl _)
    · simp at hstep
  · split at hstep
    · cases hstep; exact Nat.le_refl _
    · simp at hstep
  · cases hstep; exact Nat.le_refl _
  · split at hstep
    · split at hstep <;> (cases hstep; dsimp only; omega)
    · simp at hstep
  · split at hstep
    · cases hstep
      cases mode <;> (dsimp only; split <;> omega)
    · simp at hstep
  · split at hstep
    · cases hstep
      cases mode <;> (dsimp only; split <;> omega)
    · simp at hstep
  · split at hstep
    . cases hstep; dsimp only
      split <;> omega
    · simp at hstep
  . cases hstep; dsimp only
    split <;> omega

/-- **Repeated OOM on non-empty overflow chain (`spillFromOvf 0`)**: when `qLen == 0` and
    `ovfLen > 0`, even a 0-progress repeated OOM during `rt_acr_mlane_spill_locked` bumps
    `wakeSeq` in `.faithful` mode (matching `mlen0 == 0 && (act+168 != 0 || ovf != 0)`). -/
theorem dekker_spill_ovf_repeated_oom_bumps_seq {s s' : DekSys}
    (hq0 : s.qLen = 0) (hstep : stepDek .faithful s (.spillFromOvf 0) = some s') :
    s'.wakeSeq = s.wakeSeq + 1 ∧ s'.ovfLen = s.ovfLen ∧ s'.ovfLen > 0 := by
  dsimp only [stepDek] at hstep; split at hstep
  · rename_i hcond
    have hovf : s.ovfLen ≠ 0 := by omega
    cases hstep <;> simp_all
  · simp at hstep

/-- `mainSnapshot` rejects whenever any tier (`queue`, `ovf`, or `lane`) holds unread messages. -/
theorem dekker_snapshot_requires_all_empty (mode : DekkerMode) (s : DekSys)
    (hwork : s.qLen > 0 ∨ s.ovfLen > 0 ∨ s.laneLen > 0) :
    stepDek mode s .mainSnapshot = none := by simp [stepDek] <;> omega

/-- A locked delivery while main is `.asleep` always bumps `wakeSeq` and wakes main to `.active`. -/
theorem dekker_deliverLocked_wakes_asleep {s s' : DekSys} (hr : DekReach .faithful s)
    (hasl : s.ph = .asleep) (hstep : stepDek .faithful s .deliverLocked = some s') :
    s'.ph = .active ∧ s'.sleeping = false ∧ s'.wakeSeq = s.wakeSeq + 1 := by
  have hi := dekker_reachable_inv hr
  have ⟨hq0, _⟩ := dekker_asleep_implies_empty_queue_and_ovf hr hasl
  have hsl : s.sleeping = true := by rw [hi.sleeping_iff, hasl]; rfl
  cases hstep <;> simp_all

/-- Whenever main is `.asleep` and `pushOwed > 0`, `pushNotify` wakes main to `.active` with
    `sleeping = false` and `wakeSeq = s.wakeSeq + 1`. -/
theorem dekker_pushNotify_wakes_asleep {s s' : DekSys} (hr : DekReach .faithful s)
    (hasl : s.ph = .asleep) (hstep : stepDek .faithful s .pushNotify = some s') :
    s'.ph = .active ∧ s'.sleeping = false ∧ s'.wakeSeq = s.wakeSeq + 1 := by
  have hi := dekker_reachable_inv hr
  have hsl : s.sleeping = true := by rw [hi.sleeping_iff, hasl]; rfl
  dsimp only [stepDek] at hstep; split at hstep
  · cases hstep
    exact ⟨rfl, rfl, rfl⟩
  · simp at hstep

/-! ### 3.3 Bounded `ALIEN_ACR_MAX_MBOX` Capacity Accounting (`MlaneCap`) -/

/-- Capacity mode: `.faithful` publishes `act+224 := cnt` AND atomically freezes the fan-in lane
    (`acr_mlane_head` bit 0 / `act+152` bit 1 cleared) whenever `spillLane` sees
    `mlen + plen + laneLen + 8192 >= mcap` (with `deliverAccept` requiring a frozen lane once
    `mlen + plen + 8192 >= mcap`);
    `.brokenNoFreeze` omits near-cap lane freezing (showing the split-CAS `+1` overshoot);
    `.brokenM2` omits `act+224` accounting. -/
inductive CapMode where
  | faithful
  | brokenNoFreeze
  | brokenM2
  deriving DecidableEq, Repr

/-- Runtime fail-closed ceiling on packed `act+168 >>> 32` (`sig_cnt <= 2^31 - 1 < 2^31`),
    matching `(u>= (shr (@l act 168) 32) 2147483647)` in `rt_acr_deliver_msg`
    (`src/xa_acr_runtime_sched.aln`). -/
def sigCountMax : Nat := 2147483647

/-- Mailbox + fan-in lane capacity state covering both native-main `mlane` (`acr_mlane_head`) and
    green-actor `glane` (`act+152`), splitting lane push into non-atomic `pushCheck` (cap check)
    and `pushCas` (CAS loop checking `laneFrozen = false ∧ depth < 4096`), together with
    `directSlot` data accounting (`TC+122960`) and single-page mixed data/tag-2 batch detachment. -/
structure CapSys where
  mlen : Nat        -- act+168 & 0xFFFFFFFF (locked ordinary data queue length)
  sigLen : Nat      -- act+168 >>> 32 (locked cap-exempt runtime lifecycle signal count)
  pcurLen : Nat     -- actual unread ordinary data messages in private batch (act+232 or acr_mlane_pcur)
  pcurSigLen : Nat  -- actual unread tag-2 local_down signals in detached shared immediate page (act+232)
  plen : Nat        -- act+224 (published data-only private batch count read by cap check)
  ovfLen : Nat      -- acr_mlane_ovf length
  laneLen : Nat     -- acr_mlane_head / act+152 depth
  directData : Nat  -- unconsumed ordinary data immediate in TC+122960 (0 or 1)
  laneFrozen : Bool -- acr_mlane_head bit 0 (frozen) / act+152 bit 1 cleared (disarmed)
  pending : Nat     -- concurrent threads in flight between pushCheck and pushCas/pushAbort
  peakPending : Nat -- high-water mark of concurrent in-flight pushers
  rejected : Nat    -- number of -1 (mbox full) rejections
  deriving DecidableEq, Repr

/-- Initial empty mailbox state. -/
def CapSys.init : CapSys := ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 0, 0, 0⟩

/-- Exact total unread ordinary data messages held across all mailbox tiers (`queue`, `pcur`, `ovf`,
    `lane`, and `directSlot`). -/
def totalUnread (s : CapSys) : Nat := s.mlen + s.pcurLen + s.ovfLen + s.laneLen + s.directData

/-- Actions affecting mailbox capacity accounting (`rt_acr_mlane_push`/`rt_acr_glane_push`,
    `rt_acr_mlane_spill_locked`/`rt_acr_glane_spill_locked`, `rt_acr_deliver_msg`,
    `rt_acr_mlane_take_locked`, `rt_acr_mlane_pop`, `rt_acr_recv`, `rt_acr_recv_mbox_impl`). -/
inductive CapAct where
  /-- Pre-CAS cap check of `rt_acr_mlane_push` / `rt_acr_glane_push`: checks `mcap >= 65536`,
      `laneFrozen = false`, `laneLen + mlen + plen + 8192 < mcap`, and `laneLen < 4096`, then
      enters the in-flight node-allocation / CAS-retry window (`pending += 1`). -/
  | pushCheck
  /-- Atomic CAS commit of `rt_acr_mlane_push` / `rt_acr_glane_push`: decrements `pending`
      (`pending > 0`) and pushes onto `lane` iff `laneFrozen = false ∧ laneLen < 4096`. -/
  | pushCas
  /-- Abort of an in-flight lane push (`rt_acr_mlane_node == 0`, frozen lane observed on CAS
      retry, or `depth >= 4096`): decrements `pending` and falls back to locked admission. -/
  | pushAbort
  /-- `rt_acr_mlane_spill_locked`: drains `k <= ovfLen` from `ovf` into `queue`. -/
  | spillOvf (k : Nat)
  /-- `rt_acr_mlane_spill_locked` / `rt_acr_glane_spill_locked`: when `ovf = 0`, drains `lane`
      into `k` queue words + `laneLen - k` ovf words and atomically sets `laneFrozen := true`
      whenever `mcap >= 65536 ∧ mlen + plen + laneLen + 8192 >= mcap` (in `.faithful`). -/
  | spillLane (k : Nat)
  /-- `rt_acr_deliver_msg` (after spilling `ovf` & `lane` to 0 and freezing when near cap):
      admits 1 ordinary data message (or trapped user `exit-actor`) if `mlen + plen + directData < mcap`. -/
  | deliverAccept
  /-- `rt_acr_deliver_msg` (after spilling `ovf` & `lane` to 0): rejects `-1` if
      `mlen + plen + directData >= mcap`. -/
  | deliverReject
  /-- `rt_acr_deliver_msg` direct immediate handoff into `TC+122960` when empty and `mcap > 1`. -/
  | deliverDirect
  /-- Receiver pops an ordinary data immediate from `TC+122960`. -/
  | directPop
  /-- `rt_acr_mlane_take_locked` / glane re-arm unfreezing an empty lane when the mailbox is empty. -/
  | unfreezeLane
  /-- `rt_acr_deliver_msg` with `is_sig != 0` (linked trapped `EXIT`, local/remote `DOWN`, `noproc`):
      bypasses `mcap` after spilling `ovf` & `lane` to 0 while `sigLen < sigCountMax`, incrementing `sigLen`. -/
  | deliverSignal
  /-- Fail-closed signal drop (`ret -2`) at the `sigLen >= sigCountMax` ceiling or host OOM. -/
  | deliverSignalReject
  /-- `rt_acr_recv` / `rt_acr_recv_mbox_impl` pops 1 lifecycle signal from `act+200` / `act+72`. -/
  | signalPop
  /-- `rt_acr_mlane_take_locked` taking `ovf` into `pcur` (when `pcur = 0, mlen = 0, sigLen = 0, directData = 0, ovf > 0`). -/
  | takeOvf
  /-- `rt_acr_mlane_take_locked` taking `lane` into `pcur` (when `pcur = 0, mlen = 0, sigLen = 0, directData = 0, ovf = 0, lane > 0`). -/
  | takeLane
  /-- `rt_acr_mlane_pop` / private batch data pop (decrements `pcurLen` and `plen`). -/
  | pcurPop
  /-- Private batch tag-2 signal pop (`xa-acr-rt-abi-mailbox-pop-batch`): decrements `pcurSigLen`, leaving `plen` unchanged. -/
  | pcurPopSignal
  /-- `rt_acr_recv_mbox_impl` pops 1 ordinary data message from `queue` and detaches `k` data words to `pcur`. -/
  | queuePop (k : Nat)
  /-- `rt_acr_recv_mbox_impl` pops 1 item (`popIsSig`) from a shared immediate page and detaches `kData` data
      words + `kSig` tag-2 signal words into `act+232`, publishing only `kData` into `act+224`. -/
  | queuePopMixed (popIsSig : Bool) (kData kSig : Nat)
  deriving DecidableEq, Repr

/-- Executable step function for `MlaneCap`. -/
def stepCap (mode : CapMode) (mcap : Nat) (s : CapSys) (a : CapAct) : Option CapSys :=
  match a with
  | .pushCheck =>
    if mcap ≥ 65536 ∧ s.laneFrozen = false ∧ s.laneLen + s.mlen + s.plen + 8192 < mcap ∧ s.laneLen < mlaneMaxDepth then
      let pend' := s.pending + 1
      some { s with pending := pend', peakPending := max s.peakPending pend' }
    else none
  | .pushCas =>
    if s.pending > 0 ∧ s.laneFrozen = false ∧ s.laneLen < mlaneMaxDepth then
      some { s with laneLen := s.laneLen + 1, pending := s.pending - 1 }
    else none
  | .pushAbort =>
    if s.pending > 0 then
      some { s with pending := s.pending - 1 }
    else none
  | .spillOvf k =>
    if s.ovfLen > 0 ∧ k ≤ s.ovfLen then
      some { s with mlen := s.mlen + k, ovfLen := s.ovfLen - k }
    else none
  | .spillLane k =>
    let nearCap : Bool := decide (mcap ≥ 65536 ∧ s.mlen + s.plen + s.laneLen + 8192 ≥ mcap)
    let doFreeze : Bool := match mode with | .faithful => nearCap | .brokenNoFreeze => false | .brokenM2 => false
    if s.ovfLen = 0 ∧ k ≤ s.laneLen ∧ (s.laneLen > 0 ∨ (doFreeze = true ∧ s.laneFrozen = false)) then
      some { s with mlen := s.mlen + k, ovfLen := s.laneLen - k, laneLen := 0,
                    laneFrozen := if doFreeze then true else s.laneFrozen }
    else none
  | .deliverAccept =>
    let nearCap : Bool := decide (mcap ≥ 65536 ∧ s.mlen + s.plen + 8192 ≥ mcap)
    let laneOk : Bool := match mode with | .faithful => (!nearCap) || s.laneFrozen | _ => true
    if s.ovfLen = 0 ∧ s.laneLen = 0 ∧ laneOk = true ∧ s.mlen + s.plen + s.directData < mcap then
      some { s with mlen := s.mlen + 1 }
    else none
  | .deliverReject =>
    if s.ovfLen = 0 ∧ s.laneLen = 0 ∧ s.mlen + s.plen + s.directData ≥ mcap then
      some { s with rejected := s.rejected + 1 }
    else none
  | .deliverDirect =>
    if s.mlen = 0 ∧ s.sigLen = 0 ∧ s.pcurLen = 0 ∧ s.pcurSigLen = 0 ∧
       s.ovfLen = 0 ∧ s.laneLen = 0 ∧ s.directData = 0 ∧ mcap > 1 then
      some { s with directData := 1 }
    else none
  | .directPop =>
    if s.directData > 0 then
      some { s with directData := s.directData - 1 }
    else none
  | .unfreezeLane =>
    if s.pcurLen = 0 ∧ s.pcurSigLen = 0 ∧ s.mlen = 0 ∧ s.sigLen = 0 ∧
       s.ovfLen = 0 ∧ s.laneLen = 0 ∧ s.directData = 0 ∧ s.laneFrozen = true then
      some { s with laneFrozen := false }
    else none
  | .deliverSignal =>
    if s.ovfLen = 0 ∧ s.laneLen = 0 ∧ s.sigLen < sigCountMax then
      some { s with sigLen := s.sigLen + 1 }
    else none
  | .deliverSignalReject =>
    some s
  | .signalPop =>
    if s.pcurLen = 0 ∧ s.pcurSigLen = 0 ∧ s.sigLen > 0 then
      some { s with sigLen := s.sigLen - 1 }
    else none
  | .takeOvf =>
    if s.pcurLen = 0 ∧ s.pcurSigLen = 0 ∧ s.mlen = 0 ∧ s.sigLen = 0 ∧ s.directData = 0 ∧ s.ovfLen > 0 then
      let plen' := match mode with | .brokenM2 => 0 | _ => s.ovfLen
      some { s with pcurLen := s.ovfLen, plen := plen', ovfLen := 0 }
    else none
  | .takeLane =>
    if s.pcurLen = 0 ∧ s.pcurSigLen = 0 ∧ s.mlen = 0 ∧ s.sigLen = 0 ∧ s.directData = 0 ∧ s.ovfLen = 0 ∧ s.laneLen > 0 then
      let plen' := match mode with | .brokenM2 => 0 | _ => s.laneLen
      some { s with pcurLen := s.laneLen, plen := plen', laneLen := 0 }
    else none
  | .pcurPop =>
    if s.pcurLen > 0 then
      let plen' := match mode with | .brokenM2 => 0 | _ => s.pcurLen - 1
      some { s with pcurLen := s.pcurLen - 1, plen := plen' }
    else none
  | .pcurPopSignal =>
    if s.pcurSigLen > 0 then
      some { s with pcurSigLen := s.pcurSigLen - 1 }
    else none
  | .queuePop k =>
    if s.pcurLen = 0 ∧ s.pcurSigLen = 0 ∧ s.mlen > 0 ∧ k < s.mlen then
      some { s with mlen := s.mlen - 1 - k, pcurLen := k, plen := k }
    else none
  | .queuePopMixed popIsSig kData kSig =>
    if s.pcurLen = 0 ∧ s.pcurSigLen = 0 then
      match popIsSig with
      | false =>
        if s.mlen > 0 ∧ kData < s.mlen ∧ kSig ≤ s.sigLen then
          some { s with mlen := s.mlen - 1 - kData, sigLen := s.sigLen - kSig,
                        pcurLen := kData, pcurSigLen := kSig, plen := kData }
        else none
      | true =>
        if s.sigLen > 0 ∧ kData ≤ s.mlen ∧ kSig < s.sigLen then
          some { s with mlen := s.mlen - kData, sigLen := s.sigLen - 1 - kSig,
                        pcurLen := kData, pcurSigLen := kSig, plen := kData }
        else none
    else none

/-- Reachability for `MlaneCap`. -/
inductive CapReach (mode : CapMode) (mcap : Nat) : CapSys → Prop where
  | init : CapReach mode mcap CapSys.init
  | step (s s' : CapSys) (a : CapAct) :
      CapReach mode mcap s → stepCap mode mcap s a = some s' → CapReach mode mcap s'

/-- Inductive invariant of `.faithful` `MlaneCap` under arbitrary concurrent `pushCheck`/`pushCas`
    interleavings: `act+224` equals `pcurLen` (data-only), `lane` and `ovf` stay `<= 4096`,
    `sigLen <= sigCountMax (< 2^31)`, `directData <= 1`, a frozen lane is always empty, an open
    lane at `mcap >= 65536` always preserves at least `mlaneMaxDepth` (`4096`) headroom below
    `mcap`, and **`totalUnread s <= mcap`** holds strictly with zero concurrent overshoot. -/
structure CapInv (mcap : Nat) (s : CapSys) : Prop where
  plen_exact : s.plen = s.pcurLen
  lane_le : s.laneLen ≤ mlaneMaxDepth
  ovf_le : s.ovfLen ≤ mlaneMaxDepth
  sig_le : s.sigLen ≤ sigCountMax
  direct_le : s.directData ≤ 1
  frozen_empty : s.laneFrozen = true → s.laneLen = 0
  small_cap_no_lane : mcap < 65536 → s.laneLen = 0 ∧ s.ovfLen = 0 ∧ s.pending = 0
  open_headroom : mcap ≥ 65536 → s.laneFrozen = false →
    s.mlen + s.pcurLen + s.ovfLen + s.directData ≤ mcap - mlaneMaxDepth
  pending_le_peak : s.pending ≤ s.peakPending
  total_le_mcap : totalUnread s ≤ mcap

/-- Every `.faithful` step preserves `CapInv`. -/
theorem stepCap_faithful_preserves_inv {mcap : Nat} {s s' : CapSys} {a : CapAct}
    (hi : CapInv mcap s) (hstep : stepCap .faithful mcap s a = some s') : CapInv mcap s' := by
  have hp := hi.plen_exact; have hl := hi.lane_le; have ho := hi.ovf_le; have hsig := hi.sig_le
  have hd := hi.direct_le; have hfe := hi.frozen_empty; have hsc := hi.small_cap_no_lane
  have hoh := hi.open_headroom; have hpp := hi.pending_le_peak; have ht := hi.total_le_mcap
  cases a <;> dsimp only [stepCap] at hstep
  · -- pushCheck
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ho, hsig, hd, hfe, ?_, hoh, ?_, ht⟩
      · intro hlt; omega
      · dsimp only; omega
    · simp at hstep
  · -- pushCas
    split at hstep
    · rename_i hcond; cases hstep
      have hge : mcap ≥ 65536 := by
        rcases Nat.lt_or_ge mcap 65536 with hlt | hge
        · have ⟨_, _, hp0⟩ := hsc hlt; omega
        · exact hge
      have hhr := hoh hge hcond.2.1
      refine ⟨hp, ?_, ho, hsig, hd, ?_, ?_, hoh, ?_, ?_⟩
      · dsimp only; unfold mlaneMaxDepth at *; omega
      · intro hfr; simp [hcond.2.1] at hfr
      · intro hlt; omega
      · dsimp only; omega
      · unfold totalUnread mlaneMaxDepth at *; dsimp only; omega
    · simp at hstep
  · -- pushAbort
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ho, hsig, hd, hfe, ?_, hoh, ?_, ht⟩
      · intro hlt; have ⟨h1, h2, h3⟩ := hsc hlt; exact ⟨h1, h2, by dsimp only; omega⟩
      · dsimp only; omega
    · simp at hstep
  · -- spillOvf
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ?_, hsig, hd, hfe, ?_, ?_, hpp, ?_⟩
      · dsimp only; omega
      · intro hlt; have ⟨_, h2, _⟩ := hsc hlt; omega
      · intro hge hopen; have hhr := hoh hge hopen; dsimp only; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- spillLane
    split at hstep
    · rename_i hcond; cases hstep
      by_cases hnc : mcap ≥ 65536 ∧ s.mlen + s.plen + s.laneLen + 8192 ≥ mcap
      · have hdec : decide (mcap ≥ 65536 ∧ s.mlen + s.plen + s.laneLen + 8192 ≥ mcap) = true := decide_eq_true hnc
        refine ⟨hp, by unfold mlaneMaxDepth; dsimp only; omega, ?_, hsig, hd, ?_, ?_, ?_, hpp, ?_⟩
        · dsimp only; omega
        · intro _; rfl
        · intro hlt; omega
        · intro _ hopen; simp [hdec] at hopen
        · unfold totalUnread at *; dsimp only; omega
      · have hdec : decide (mcap ≥ 65536 ∧ s.mlen + s.plen + s.laneLen + 8192 ≥ mcap) = false := decide_eq_false hnc
        have hlp : s.laneLen > 0 := by rcases hcond.2.2 with h1 | ⟨h2, _⟩; exact h1; simp [hdec] at h2
        have hge : mcap ≥ 65536 := by
          rcases Nat.lt_or_ge mcap 65536 with hlt | hge
          · have ⟨h1, _, _⟩ := hsc hlt; omega
          · exact hge
        refine ⟨hp, by unfold mlaneMaxDepth; dsimp only; omega, ?_, hsig, hd, ?_, ?_, ?_, hpp, ?_⟩
        · dsimp only; omega
        · intro _; rfl
        · intro hlt; omega
        · intro _ _; dsimp only; unfold mlaneMaxDepth at *; omega
        · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- deliverAccept
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ho, hsig, hd, hfe, hsc, ?_, hpp, ?_⟩
      · intro hge hopen
        have hlt_near : s.mlen + s.plen + 8192 < mcap := by
          rcases Nat.lt_or_ge (s.mlen + s.plen + 8192) mcap with hlt | hge_near
          · exact hlt
          · have hdec : decide (mcap ≥ 65536 ∧ s.mlen + s.plen + 8192 ≥ mcap) = true :=
              decide_eq_true ⟨hge, hge_near⟩
            have hok := hcond.2.2.1; dsimp only at hopen; simp [hdec, hopen] at hok
        dsimp only; unfold mlaneMaxDepth at *; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- deliverReject
    split at hstep
    · cases hstep; exact ⟨hp, hl, ho, hsig, hd, hfe, hsc, hoh, hpp, ht⟩
    · simp at hstep
  · -- deliverDirect
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ho, hsig, by dsimp only; omega, hfe, hsc, ?_, hpp, ?_⟩
      · intro hge _; dsimp only; unfold mlaneMaxDepth at *; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- directPop
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ho, hsig, by dsimp only; omega, hfe, hsc, ?_, hpp, ?_⟩
      · intro hge hopen; have hhr := hoh hge hopen; dsimp only; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- unfreezeLane
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨hp, hl, ho, hsig, hd, ?_, hsc, ?_, hpp, ht⟩
      · intro hfr; simp at hfr
      · intro hge _; dsimp only; unfold mlaneMaxDepth at *; omega
    · simp at hstep
  · -- deliverSignal
    split at hstep
    · rename_i hcond; cases hstep
      exact ⟨hp, hl, ho, by dsimp only; omega, hd, hfe, hsc, hoh, hpp, ht⟩
    · simp at hstep
  · -- deliverSignalReject
    cases hstep; exact ⟨hp, hl, ho, hsig, hd, hfe, hsc, hoh, hpp, ht⟩
  · -- signalPop
    split at hstep
    · rename_i hcond; cases hstep
      exact ⟨hp, hl, ho, by dsimp only; omega, hd, hfe, hsc, hoh, hpp, ht⟩
    · simp at hstep
  · -- takeOvf
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨rfl, hl, by unfold mlaneMaxDepth; dsimp only; omega, hsig, hd, hfe, ?_, ?_, hpp, ?_⟩
      · intro hlt; have ⟨_, h2, _⟩ := hsc hlt; omega
      · intro hge _; dsimp only; unfold mlaneMaxDepth at *; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- takeLane
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨rfl, by unfold mlaneMaxDepth; dsimp only; omega, ho, hsig, hd, ?_, ?_, ?_, hpp, ?_⟩
      · intro _; rfl
      · intro hlt; have ⟨h1, _, _⟩ := hsc hlt; omega
      · intro hge _; dsimp only; unfold mlaneMaxDepth at *; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- pcurPop
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨rfl, hl, ho, hsig, hd, hfe, hsc, ?_, hpp, ?_⟩
      · intro hge hopen; have hhr := hoh hge hopen; dsimp only; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- pcurPopSignal
    split at hstep
    · cases hstep; exact ⟨hp, hl, ho, hsig, hd, hfe, hsc, hoh, hpp, ht⟩
    · simp at hstep
  · -- queuePop
    split at hstep
    · rename_i hcond; cases hstep
      refine ⟨rfl, hl, ho, hsig, hd, hfe, hsc, ?_, hpp, ?_⟩
      · intro hge hopen; have hhr := hoh hge hopen; dsimp only; omega
      · unfold totalUnread at *; dsimp only; omega
    · simp at hstep
  · -- queuePopMixed
    split at hstep
    . rename_i popIsSig kData kSig hcond; cases popIsSig
      . dsimp only at hstep; split at hstep
        · rename_i h2; cases hstep
          refine ⟨rfl, hl, ho, by dsimp only; omega, hd, hfe, hsc, ?_, hpp, ?_⟩
          · intro hge hopen; have hhr := hoh hge hopen; dsimp only; omega
          · unfold totalUnread at *; dsimp only; omega
        · simp at hstep
      . dsimp only at hstep; split at hstep
        · rename_i h2; cases hstep
          refine ⟨rfl, hl, ho, by dsimp only; omega, hd, hfe, hsc, ?_, hpp, ?_⟩
          · intro hge hopen; have hhr := hoh hge hopen; dsimp only; omega
          · unfold totalUnread at *; dsimp only; omega
        · simp at hstep
    · simp at hstep

/-- **Capacity inductive invariant**: every reachable `.faithful` state satisfies `CapInv`. -/
theorem cap_reachable_inv {mcap : Nat} {s : CapSys} (hr : CapReach .faithful mcap s) :
    CapInv mcap s := by
  induction hr with
  | init =>
    refine ⟨rfl, by decide, by decide, by decide, by decide, ?_, ?_, ?_, Nat.le_refl _, Nat.zero_le _⟩
    · intro h; cases h
    · intro _; exact ⟨rfl, rfl, rfl⟩
    · intro hge _; unfold CapSys.init mlaneMaxDepth; dsimp only; omega
  | step _ _ _ _ hstep ih => exact stepCap_faithful_preserves_inv ih hstep

/-- **Strict concurrent `ALIEN_ACR_MAX_MBOX` bound**: across arbitrary non-atomic `pushCheck` /
    `pushCas` interleavings, arbitrarily many concurrent descheduled pushers (`pending`),
    trapped user `exit-actor` calls, and `directSlot` data words, `totalUnread s <= mcap` holds
    strictly with zero concurrent overshoot. -/
theorem cap_strict_total_unread_le_mcap {mcap : Nat} {s : CapSys}
    (hr : CapReach .faithful mcap s) :
    totalUnread s ≤ mcap :=
  (cap_reachable_inv hr).total_le_mcap

/-- **Frozen lane blocks every descheduled CAS**: once `laneFrozen = true` (set atomically by
    `spillLane` at `mlen + plen + laneLen + 8192 >= mcap`, required by `deliverAccept` once
    `mlen + plen + 8192 >= mcap`), `pushCas` returns `none`, forcing every in-flight pusher to
    abort and enter locked admission. -/
theorem cap_frozen_blocks_pushCas (mode : CapMode) (mcap : Nat) (s : CapSys)
    (hfr : s.laneFrozen = true) :
    stepCap mode mcap s .pushCas = none := by
  unfold stepCap; simp [hfr]

/-- **`act+224` exactness**: in every reachable `.faithful` state, `act+224` equals `pcurLen`. -/
theorem cap_act224_exact {mcap : Nat} {s : CapSys} (hr : CapReach .faithful mcap s) :
    s.plen = s.pcurLen :=
  (cap_reachable_inv hr).plen_exact

/-- Both `laneLen` and `ovfLen` stay bounded by `4096` in every reachable `.faithful` state. -/
theorem cap_lane_and_ovf_bounded {mcap : Nat} {s : CapSys} (hr : CapReach .faithful mcap s) :
    s.laneLen ≤ 4096 ∧ s.ovfLen ≤ 4096 :=
  let hi := cap_reachable_inv hr
  ⟨hi.lane_le, hi.ovf_le⟩

/-- **Exact locked-path rejection at cap `65536`**: when `mcap = 65536`, `ovf` and `lane` are
    drained, and `totalUnread s >= 65536`, locked delivery rejects (`deliverAccept = none`,
    `deliverReject = some _`) regardless of how messages are split across `queue`, `pcur`, and
    `directSlot`. -/
theorem cap_65536_exact_reject {s : CapSys} (hr : CapReach .faithful 65536 s)
    (hovf : s.ovfLen = 0) (hlane : s.laneLen = 0) (hfull : totalUnread s ≥ 65536) :
    stepCap .faithful 65536 s .deliverAccept = none ∧
    ∃ s', stepCap .faithful 65536 s .deliverReject = some s' ∧ s'.rejected = s.rejected + 1 := by
  have hp := cap_act224_exact hr; unfold totalUnread at hfull
  have hge : s.mlen + s.plen + s.directData ≥ 65536 := by omega
  have hnotlt : ¬ (s.mlen + s.plen + s.directData < 65536) := by omega
  let s' : CapSys := { s with rejected := s.rejected + 1 }
  refine ⟨?_, s', ?_, rfl⟩
  · unfold stepCap; simp [hnotlt]
  · unfold stepCap; simp [s', hovf, hlane, hge]

/-- `rt_acr_mlane_push` pre-CAS check is disabled whenever `mcap < 65536`. -/
theorem mlane_push_disabled_below_65536 (mode : CapMode) {mcap : Nat} (hlt : mcap < 65536)
    (s : CapSys) : stepCap mode mcap s .pushCheck = none := by simp [stepCap] <;> omega

/-- `rt_acr_mlane_push` pre-CAS check declines whenever `laneLen + mlen + plen` enters the
    8,192-message headroom window below `mcap`, sending near-cap sends to the locked path. -/
theorem mlane_push_headroom_8192 (mode : CapMode) (mcap : Nat) (s : CapSys)
    (hnear : s.laneLen + s.mlen + s.plen + 8192 ≥ mcap) :
    stepCap mode mcap s .pushCheck = none := by simp [stepCap] <;> omega

/-- Repeat sequential `pushCheck; pushCas` `n` times starting from `CapSys.init` (`peakPending = 1`
    for `n >= 1`, `pending = 0` after each push). -/
private theorem repeat_mlanePush_reach (mode : CapMode) (n : Nat) (hn : n ≤ 64) :
    CapReach mode 65536 ⟨0, 0, 0, 0, 0, 0, n, 0, false, 0, if n = 0 then 0 else 1, 0⟩ := by
  induction n with
  | zero => exact CapReach.init
  | succ k ih =>
    have hr := ih (by omega)
    have hchk : stepCap mode 65536 ⟨0, 0, 0, 0, 0, 0, k, 0, false, 0, if k = 0 then 0 else 1, 0⟩ .pushCheck =
        some ⟨0, 0, 0, 0, 0, 0, k, 0, false, 1, 1, 0⟩ := by
      unfold stepCap mlaneMaxDepth
      have hc : (65536 : Nat) ≥ 65536 ∧ k + 0 + 0 + 8192 < 65536 ∧ k < 4096 := by omega
      have hmax : max (if k = 0 then 0 else 1) 1 = 1 := by split <;> decide
      simp [hc, hmax]
    have hcas : stepCap mode 65536 ⟨0, 0, 0, 0, 0, 0, k, 0, false, 1, 1, 0⟩ .pushCas =
        some ⟨0, 0, 0, 0, 0, 0, k + 1, 0, false, 0, 1, 0⟩ := by
      unfold stepCap mlaneMaxDepth
      have hc : (1 : Nat) > 0 ∧ k < 4096 := by omega
      simp [hc]
    have hstep := CapReach.step _ _ .pushCas (CapReach.step _ _ .pushCheck hr hchk) hcas
    simpa using hstep

/-- Repeat `deliverAccept` `n` times in `.brokenNoFreeze` while 1 pusher is descheduled (`pending = 1`). -/
private theorem repeat_deliver_brokenNoFreeze (n : Nat) (hn : n ≤ 65536)
    (h0 : CapReach .brokenNoFreeze 65536 ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩) :
    CapReach .brokenNoFreeze 65536 ⟨n, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hr := ih (by omega)
    have hstep : stepCap .brokenNoFreeze 65536 ⟨k, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ .deliverAccept =
        some ⟨k + 1, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ := by
      unfold stepCap
      have hk : k < 65536 := by omega
      simp [hk]
    exact CapReach.step _ _ .deliverAccept hr hstep

/-- Repeat `deliverAccept` `n` times in `.faithful` before freezing (`n <= 57344`, `pending = 1`). -/
private theorem repeat_deliver_faithful_open (n : Nat) (hn : n ≤ 57344)
    (h0 : CapReach .faithful 65536 ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩) :
    CapReach .faithful 65536 ⟨n, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hr := ih (by omega)
    have hstep : stepCap .faithful 65536 ⟨k, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ .deliverAccept =
        some ⟨k + 1, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ := by
      unfold stepCap
      have hk1 : k + 0 + 0 < 65536 := by omega
      have hnc : ¬ (65536 ≥ 65536 ∧ k + 0 + 8192 ≥ 65536) := by omega
      simp only [decide_eq_false hnc, Bool.not_false, Bool.true_or, hk1, and_self, ↓reduceIte]
    exact CapReach.step _ _ .deliverAccept hr hstep

/-- Repeat `deliverAccept` `n` times in `.faithful` after freezing (`57344 + n <= 65536`, `pending = 1`). -/
private theorem repeat_deliver_faithful_frozen (n : Nat) (hn : 57344 + n ≤ 65536)
    (h0 : CapReach .faithful 65536 ⟨57344, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩) :
    CapReach .faithful 65536 ⟨57344 + n, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩ := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hr := ih (by omega)
    have hstep : stepCap .faithful 65536 ⟨57344 + k, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩ .deliverAccept =
        some ⟨57344 + k + 1, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩ := by
      unfold stepCap
      have hk : 57344 + k + 0 + 0 < 65536 := by omega
      simp only [Bool.or_true, and_self, hk, ↓reduceIte]
    exact CapReach.step _ _ .deliverAccept hr hstep

/-- **Negative control (omitting near-cap lane freeze overshoots cap by 1)**:
    without atomically freezing the lane head when `spillLane` sees
    `mlen + plen + laneLen + 8192 >= mcap` (`.brokenNoFreeze`),
    a single pusher descheduled between `pushCheck` and `pushCas` commits onto an open lane after
    locked senders fill `queue` to `65536`, reaching `totalUnread = 65536 + 1 = 65537`. -/
theorem mut_no_freeze_overshoots_by_one :
    ∃ s, CapReach .brokenNoFreeze 65536 s ∧
      s.peakPending = 1 ∧ s.pending = 0 ∧ totalUnread s = 65536 + 1 := by
  have hchk : stepCap .brokenNoFreeze 65536 CapSys.init .pushCheck =
      some ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ := by decide
  have hr1 : CapReach .brokenNoFreeze 65536 ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ :=
    CapReach.step _ _ .pushCheck CapReach.init hchk
  have hrFull := repeat_deliver_brokenNoFreeze 65536 (Nat.le_refl _) hr1
  have hcas : stepCap .brokenNoFreeze 65536 ⟨65536, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ .pushCas =
      some ⟨65536, 0, 0, 0, 0, 0, 1, 0, false, 0, 1, 0⟩ := by decide
  have hrOver := CapReach.step _ _ .pushCas hrFull hcas
  exact ⟨⟨65536, 0, 0, 0, 0, 0, 1, 0, false, 0, 1, 0⟩, hrOver, rfl, rfl, by decide⟩

/-- **Faithful freeze control on the exact same interleaving**:
    with `.faithful`, locked admission freezes the lane at `57344` (`spillLane 0` sets
    `laneFrozen = true`), reaches exact cap `65536`, and rejects BOTH the descheduled pusher's
    `pushCas = none` AND its locked fallback `deliverAccept = none`, keeping `totalUnread = 65536`. -/
theorem wit_freeze_blocks_descheduled_pusher :
    ∃ s, CapReach .faithful 65536 s ∧ s.laneFrozen = true ∧ s.pending = 1 ∧
      totalUnread s = 65536 ∧
      stepCap .faithful 65536 s .pushCas = none ∧
      stepCap .faithful 65536 s .deliverAccept = none := by
  have hchk : stepCap .faithful 65536 CapSys.init .pushCheck =
      some ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ := by decide
  have hr1 := CapReach.step _ _ .pushCheck CapReach.init hchk
  have hrEdge := repeat_deliver_faithful_open 57344 (Nat.le_refl _) hr1
  have hfrz : stepCap .faithful 65536 ⟨57344, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ (.spillLane 0) =
      some ⟨57344, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩ := by decide
  have hrFrz := CapReach.step _ _ (.spillLane 0) hrEdge hfrz
  have hrFull := repeat_deliver_faithful_frozen 8192 (by omega) hrFrz
  have heq : (57344 : Nat) + 8192 = 65536 := by omega
  exact ⟨⟨65536, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩, hrFull, rfl, rfl, by decide, by decide, by decide⟩

/-- Repeat `deliverAccept` `n` times in `.brokenM2` when `plen = 0`, `pcurLen = 62`, `pending = 0`. -/
private theorem repeat_deliver_brokenM2 (n : Nat) (hn : n ≤ 65536)
    (h0 : CapReach .brokenM2 65536 ⟨0, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩) :
    CapReach .brokenM2 65536 ⟨n, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hr := ih (by omega)
    have hstep : stepCap .brokenM2 65536 ⟨k, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ .deliverAccept =
        some ⟨k + 1, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ := by
      unfold stepCap
      have hk : k < 65536 := by omega
      simp [hk]
    exact CapReach.step _ _ .deliverAccept hr hstep

/-- Repeat `deliverAccept` `n` times in `.faithful` before freezing when `plen = 62, pcurLen = 62`. -/
private theorem repeat_deliver_faithful_m2_open (n : Nat) (hn : n ≤ 57282)
    (h0 : CapReach .faithful 65536 ⟨0, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩) :
    CapReach .faithful 65536 ⟨n, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩ := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hr := ih (by omega)
    have hstep : stepCap .faithful 65536 ⟨k, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩ .deliverAccept =
        some ⟨k + 1, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩ := by
      unfold stepCap
      have hk : k + 62 + 0 < 65536 := by omega
      have hnc : ¬ (65536 ≥ 65536 ∧ k + 62 + 8192 ≥ 65536) := by omega
      simp only [decide_eq_false hnc, Bool.not_false, Bool.true_or, hk, and_self, ↓reduceIte]
    exact CapReach.step _ _ .deliverAccept hr hstep

/-- Repeat `deliverAccept` `n` times in `.faithful` after freezing when `plen = 62, pcurLen = 62`. -/
private theorem repeat_deliver_faithful_m2_frozen (n : Nat) (hn : 57282 + n ≤ 65474)
    (h0 : CapReach .faithful 65536 ⟨57282, 0, 62, 0, 62, 0, 0, 0, true, 0, 1, 0⟩) :
    CapReach .faithful 65536 ⟨57282 + n, 0, 62, 0, 62, 0, 0, 0, true, 0, 1, 0⟩ := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hr := ih (by omega)
    have hstep : stepCap .faithful 65536 ⟨57282 + k, 0, 62, 0, 62, 0, 0, 0, true, 0, 1, 0⟩ .deliverAccept =
        some ⟨57282 + k + 1, 0, 62, 0, 62, 0, 0, 0, true, 0, 1, 0⟩ := by
      unfold stepCap
      have hk : 57282 + k + 62 + 0 < 65536 := by omega
      simp only [Bool.or_true, and_self, hk, ↓reduceIte]
    exact CapReach.step _ _ .deliverAccept hr hstep

/-- **Mutation M2 (omitting `act+224` (`pcurLen`) from the cap check)**:
    pushing 64 words sequentially (`pushCheck; pushCas`, so `pending = 0` throughout delivery!),
    taking the lane batch (`pcurLen = 64`), popping 2 words (`pcurLen = 62`), and sending `65536`
    locked messages reaches `totalUnread = 65536 + 62 = 65598` under `.brokenM2` (exceeding
    `mcap = 65536` by 62 even with `pending = 0`)! -/
theorem mut_m2_omitting_act224_admits_65536_plus_62 :
    ∃ s, CapReach .brokenM2 65536 s ∧ s.pending = 0 ∧
      totalUnread s = 65536 + 62 ∧ totalUnread s > 65536 + s.peakPending := by
  have h64 := repeat_mlanePush_reach .brokenM2 64 (Nat.le_refl _)
  have htake : stepCap .brokenM2 65536 ⟨0, 0, 0, 0, 0, 0, 64, 0, false, 0, 1, 0⟩ .takeLane =
      some ⟨0, 0, 64, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ := by decide
  have hpop1 : stepCap .brokenM2 65536 ⟨0, 0, 64, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ .pcurPop =
      some ⟨0, 0, 63, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ := by decide
  have hpop2 : stepCap .brokenM2 65536 ⟨0, 0, 63, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ .pcurPop =
      some ⟨0, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ := by decide
  have hr62 : CapReach .brokenM2 65536 ⟨0, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩ :=
    CapReach.step _ _ .pcurPop
      (CapReach.step _ _ .pcurPop
        (CapReach.step _ _ .takeLane h64 htake) hpop1) hpop2
  have hfinal := repeat_deliver_brokenM2 65536 (Nat.le_refl _) hr62
  exact ⟨⟨65536, 0, 62, 0, 0, 0, 0, 0, false, 0, 1, 0⟩, hfinal, rfl, by decide, by decide⟩

/-- **Faithful control on the M2 trace**: with `act+224 = 62` and `pending = 0`, `.faithful`
    freezes at `57282 + 62 = 57344`, reaches exact cap `65474 + 62 = 65536`, and rejects the very
    next (`65537`-th) message! -/
theorem faithful_m2_control_stops_at_65536 :
    ∃ s, CapReach .faithful 65536 s ∧ s.pcurLen = 62 ∧ s.pending = 0 ∧
      totalUnread s = 65536 ∧ stepCap .faithful 65536 s .deliverAccept = none := by
  have h64 := repeat_mlanePush_reach .faithful 64 (Nat.le_refl _)
  have htake : stepCap .faithful 65536 ⟨0, 0, 0, 0, 0, 0, 64, 0, false, 0, 1, 0⟩ .takeLane =
      some ⟨0, 0, 64, 0, 64, 0, 0, 0, false, 0, 1, 0⟩ := by decide
  have hpop1 : stepCap .faithful 65536 ⟨0, 0, 64, 0, 64, 0, 0, 0, false, 0, 1, 0⟩ .pcurPop =
      some ⟨0, 0, 63, 0, 63, 0, 0, 0, false, 0, 1, 0⟩ := by decide
  have hpop2 : stepCap .faithful 65536 ⟨0, 0, 63, 0, 63, 0, 0, 0, false, 0, 1, 0⟩ .pcurPop =
      some ⟨0, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩ := by decide
  have hr62 : CapReach .faithful 65536 ⟨0, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩ :=
    CapReach.step _ _ .pcurPop
      (CapReach.step _ _ .pcurPop
        (CapReach.step _ _ .takeLane h64 htake) hpop1) hpop2
  have hrEdge := repeat_deliver_faithful_m2_open 57282 (Nat.le_refl _) hr62
  have hfrz : stepCap .faithful 65536 ⟨57282, 0, 62, 0, 62, 0, 0, 0, false, 0, 1, 0⟩ (.spillLane 0) =
      some ⟨57282, 0, 62, 0, 62, 0, 0, 0, true, 0, 1, 0⟩ := by decide
  have hrFrz := CapReach.step _ _ (.spillLane 0) hrEdge hfrz
  have hfinal := repeat_deliver_faithful_m2_frozen 8192 (by omega) hrFrz
  have heq : (57282 : Nat) + 8192 = 65474 := by omega
  exact ⟨⟨65474, 0, 62, 0, 62, 0, 0, 0, true, 0, 1, 0⟩, hfinal, rfl, rfl, by decide, by decide⟩

/-- `spillOvf` and `spillLane` conserve `totalUnread` identically (moving messages between tiers). -/
theorem cap_spill_conserves_total {mode : CapMode} {mcap : Nat} {s s' : CapSys} {k : Nat}
    (hstep : stepCap mode mcap s (.spillOvf k) = some s' ∨
             stepCap mode mcap s (.spillLane k) = some s') :
    totalUnread s' = totalUnread s := by
  rcases hstep with h | h
  · dsimp only [stepCap] at h; split at h
    · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
    · simp at h
  · cases mode <;> dsimp only [stepCap] at h <;> split at h
    · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
    · simp at h
    · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
    · simp at h
    · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
    · simp at h

/-- `takeOvf` and `takeLane` conserve `totalUnread` identically. -/
theorem cap_take_conserves_total {mode : CapMode} {mcap : Nat} {s s' : CapSys}
    (hstep : stepCap mode mcap s .takeOvf = some s' ∨
             stepCap mode mcap s .takeLane = some s') :
    totalUnread s' = totalUnread s := by
  rcases hstep with h | h <;> dsimp only [stepCap] at h <;> split at h
  · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
  · simp at h
  · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
  · simp at h

/-- `pcurPop` and `queuePop` each decrement `totalUnread` by exactly `1`. -/
theorem cap_pop_decrements_total {mode : CapMode} {mcap : Nat} {s s' : CapSys} {k : Nat}
    (hstep : stepCap mode mcap s .pcurPop = some s' ∨
             stepCap mode mcap s (.queuePop k) = some s') :
    totalUnread s' + 1 = totalUnread s := by
  rcases hstep with h | h <;> dsimp only [stepCap] at h <;> split at h
  · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
  · simp at h
  · rename_i hcond; cases h; unfold totalUnread; dsimp only; omega
  · simp at h

/-- `deliverReject` leaves `totalUnread` unchanged while incrementing `rejected`. -/
theorem cap_deliverReject_preserves_total {mode : CapMode} {mcap : Nat} {s s' : CapSys}
    (hstep : stepCap mode mcap s .deliverReject = some s') :
    totalUnread s' = totalUnread s ∧ s'.rejected = s.rejected + 1 := by
  dsimp only [stepCap] at hstep; split at hstep
  · cases hstep; exact ⟨rfl, rfl⟩
  · simp at hstep

/-- **GH #7 cap-exempt runtime lifecycle signal delivery (model-level below `sigCountMax`, excluding host OOM)**:
    once `ovf` and `lane` are drained under `mlk` and `s.sigLen < sigCountMax`, `deliverSignal` (`is_sig != 0`)
    succeeds regardless of whether `mlen + plen >= mcap`, incrementing `sigLen` while leaving ordinary data
    `totalUnread` unchanged. -/
theorem cap_signal_never_dropped_at_full (mode : CapMode) (mcap : Nat) (s : CapSys)
    (hovf : s.ovfLen = 0) (hlane : s.laneLen = 0) (hsig : s.sigLen < sigCountMax) :
    ∃ s', stepCap mode mcap s .deliverSignal = some s' ∧
      s'.sigLen = s.sigLen + 1 ∧ totalUnread s' = totalUnread s := by
  refine ⟨{ s with sigLen := s.sigLen + 1 }, ?_, rfl, rfl⟩
  unfold stepCap <;> simp_all

/-- `signalPop` decrements `sigLen` by 1 while preserving ordinary data `totalUnread`. -/
theorem cap_signalPop_preserves_total {mode : CapMode} {mcap : Nat} {s s' : CapSys}
    (hstep : stepCap mode mcap s .signalPop = some s') :
    s'.sigLen + 1 = s.sigLen ∧ totalUnread s' = totalUnread s := by
  dsimp only [stepCap] at hstep; split at hstep
  · rename_i hcond; cases hstep; exact ⟨by dsimp only; omega, rfl⟩
  · simp at hstep

/-- **Reachable `sigLen < 2^31` bound (enforced at runtime by
    `(u>= (shr (@l act 168) 32) 2147483647)` in `rt_acr_deliver_msg`)**:
    every reachable `.faithful` state satisfies `s.sigLen <= sigCountMax < 2^31`, so the packed
    `act+168` upper 32-bit counter can never wrap or set bit 63. -/
theorem cap_sigLen_lt_2pow31 {mcap : Nat} {s : CapSys} (hr : CapReach .faithful mcap s) :
    s.sigLen < 2 ^ 31 := by
  have hle := (cap_reachable_inv hr).sig_le
  unfold sigCountMax at hle <;> omega

/-- **GH #7 single-page mixed immediate batch accounting**: detaching a shared immediate page
    with `kData` data words and `kSig` tag-2 signals publishes ONLY `kData` into `act+224`,
    decrements `totalUnread` by `1` iff the popped item was data (`0` if tag-2), and popping a
    tag-2 signal from `act+232` (`pcurPopSignal`) leaves `act+224` and `totalUnread` unchanged. -/
theorem cap_mixed_page_detach_and_sig_pop_exact {mode : CapMode} {mcap : Nat} {s s' : CapSys} :
    (∀ popIsSig kData kSig,
      stepCap mode mcap s (.queuePopMixed popIsSig kData kSig) = some s' →
      s'.plen = kData ∧ s'.pcurLen = kData ∧ s'.pcurSigLen = kSig ∧
      totalUnread s' + (if popIsSig then 0 else 1) = totalUnread s) ∧
    (stepCap mode mcap s .pcurPopSignal = some s' →
      s'.pcurSigLen + 1 = s.pcurSigLen ∧ s'.plen = s.plen ∧ totalUnread s' = totalUnread s) := by
  constructor
  . intro popIsSig kData kSig hstep; dsimp only [stepCap] at hstep; split at hstep
    . rename_i h0; cases popIsSig
      . dsimp only at hstep; split at hstep
        · rename_i h1; cases hstep
          refine ⟨rfl, rfl, rfl, ?_⟩
          unfold totalUnread; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp at hstep
      . dsimp only at hstep; split at hstep
        · rename_i h1; cases hstep
          refine ⟨rfl, rfl, rfl, ?_⟩
          unfold totalUnread; simp only [↓reduceIte]; omega
        · simp at hstep
    · simp at hstep
  . intro hstep; dsimp only [stepCap] at hstep; split at hstep
    · rename_i h1; cases hstep
      exact ⟨by dsimp only; omega, rfl, rfl⟩
    · simp at hstep

/-- Packed `act+168` layout `(sigLen << 32) | dataLen`: for `dataLen < 2^32` (covering the
    runtime's `ALIEN_ACR_MAX_MBOX <= 100,000,000`) and `sigLen < 2^31`, both fields round-trip
    exactly without carry, and the packed word is zero iff both counts are zero. -/
theorem cap_packed_act168_roundtrip (dataLen sigLen : Nat)
    (hd : dataLen < 2 ^ 32) (_hs : sigLen < 2 ^ 31) :
    let w := sigLen * 2 ^ 32 + dataLen
    w % 2 ^ 32 = dataLen ∧ w / 2 ^ 32 = sigLen ∧ (w = 0 ↔ dataLen = 0 ∧ sigLen = 0) := by
  omega

end MlaneSafety

/-! ============================================================================
    Section 4: Concrete Kernel-Reduced End-to-End Witnesses (`decide`)
    ============================================================================ -/

namespace TemplateDeltaLaneWitnesses
open TemplateDeltaLaneSafety DimgCodecSafety DimgHintSafety MlaneSafety

/-- Witness 1: concrete 5-word image mixing `TopRel` (`otop - 64`), `ActRel` (`act + 40`),
    zero `Abs`, nonzero `Abs`, and a differing word at a relocated `(otop2, act2)`: exact
    round-trip under BOTH `skipz = false` (dirty TC) and `skipz = true` (demand-zero TC), plus
    random-access `dimgWord` exactness on every index! -/
theorem wit_codec_mixed_roundtrip_and_dimgWord :
    let otop1 : UInt64 := 0x700000002000
    let act1  : UInt64 := 0x600000001000
    let otop2 : UInt64 := 0x700000008000
    let act2  : UInt64 := 0x600000005000
    let baseImg : List UInt64 := [otop1 - 64, act1 + 40, 0, 0x12345678, 99]
    let t := stplNew baseImg otop1 act1
    let img2 : List UInt64 := [otop2 - 64, act2 + 40, 0, 0x12345678, 777]
    (dimgTry t img2 64 256 otop2 act2).map (fun pq =>
      let packed := pq.1
      let qEnd := pq.2
      let dirtyInit : Nat → UInt64 := fun _ => 0xDEADBEEF
      let r0 := unpackSlice t packed.bm otop2 act2 false dirtyInit 0 5 packed.stream dirtyInit
      let r1 := unpackSlice t packed.bm otop2 act2 true (fun _ => 0) 0 5 packed.stream (fun _ => 0)
      (qEnd, r0.2, r1.2,
       [r0.1 0, r0.1 1, r0.1 2, r0.1 3, r0.1 4],
       [r1.1 0, r1.1 1, r1.1 2, r1.1 3, r1.1 4],
       [dimgWord t packed otop2 act2 0, dimgWord t packed otop2 act2 1,
        dimgWord t packed otop2 act2 2, dimgWord t packed otop2 act2 3,
        dimgWord t packed otop2 act2 4],
       skipzWritesBase t 2)) =
      some (80, [], [], img2, img2, img2, false) := by
  rfl

/-- Witness 2: `dimgTry` returns `none` (`0`) when a single differing word would cross `lim`,
    while succeeding with exact `qEnd = lim` when `lim` has room for that 8-byte word. -/
theorem wit_codec_lim_boundary :
    let otop : UInt64 := 0x700000002000
    let act  : UInt64 := 0x600000001000
    let t := stplNew [1, 2] otop act
    (dimgTry t [1, 9] 64 79 otop act).isNone = true ∧
    (dimgTry t [1, 9] 64 80 otop act).isSome = true ∧
    (dimgTry t [1, 2] 64 72 otop act).map Prod.snd = some 72 := by decide +kernel

/-- Witness 3: `blk+56` encoding and `acr_dimg_hints` entry round-trip at maximum `rt_acr_park_evac`
    bounds (`stkEst = 1952`, `hlen = 1024`, `hinted = true`, `nc = 31`). -/
theorem wit_blk56_and_hint_entry_max :
    let key := shapeKey 1952 1024
    let w0 := encodeBlk56 key false
    let w1 := encodeBlk56 key true
    let e := encodeHintEntry key 31
    let eNeg := encodeHintEntry key (-1)
    decodeBlk56Key w0 = key ∧ decodeBlk56Hinted w0 = 0 ∧
    decodeBlk56Key w1 = key ∧ decodeBlk56Hinted w1 = 1 ∧
    decodeHintKey e = key ∧ decodeHintClass e = 31 ∧
    decodeHintKey eNeg = key ∧ decodeHintClass eNeg = -1 := by
  decide +kernel

/-- Witness 4: arena-full fallback recovery: when a hinted park at class `4` hits `dend == 0`
    (`hintedFail` with sparse fallback `some 512`), the hint resets to `-1` (and logs the sparse
    shrink at `core.aln:1269`), allowing the next unhinted park to re-learn class `6`
    (`368 B -> learnClass 368 = 6`). -/
theorem wit_hint_fail_fallback_relearns :
    let slotOf := fun k => k % 64
    let key := shapeKey 320 64
    let tr : List HintAct :=
      [ .unhintedMatch key 18 256,
        .hintedFail key 18 (some 512),
        .unhintedMatch key 18 368 ]
    (match runHint .faithful slotOf HintSys.init (tr.take 1) with
     | some s => dimgHint slotOf s.tbl key 32 | none => 99) = 4 ∧
    (match runHint .faithful slotOf HintSys.init (tr.take 2) with
     | some s => dimgHint slotOf s.tbl key 32 | none => 99) = 32 ∧
    (match runHint .faithful slotOf HintSys.init tr with
     | some s => dimgHint slotOf s.tbl key 32 | none => 99) = 6 := by decide +kernel

/-- Witness 5: multi-sender mixed immediate-lane + OOM-spill + locked-heap + private-batch FIFO
    trace: two senders interleave immediate and heap messages; after draining, every sender's
    messages arrive in exact send order! -/
def runFifo : FifoSys → List FifoAct → Option FifoSys
  | s, [] => some s
  | s, a :: as =>
    match stepFifo s a with
    | none => none
    | some s' => runFifo s' as

theorem wit_mlane_mixed_multisender_fifo :
    let a1 : LaneMsg := ⟨1, 1, true⟩
    let b1 : LaneMsg := ⟨2, 1, true⟩
    let a2 : LaneMsg := ⟨1, 2, false⟩
    let b2 : LaneMsg := ⟨2, 2, true⟩
    let a3 : LaneMsg := ⟨1, 3, true⟩
    let tr : List FifoAct :=
      [ .mlanePush a1,
        .mlanePush b1,
        .spillLane 1,          -- partial spill: a1 -> queue, b1 -> ovf (OOM!)
        .queuePop 0,           -- main pops a1
        .takeOvf,              -- main takes ovf [b1] -> pcur
        .mlanePush b2,         -- sender 2 pushes b2 to lane
        .deliverLocked a2,     -- sender 1 sends heap a2 (spills b2 first!)
        .mlanePush a3,         -- sender 1 pushes a3 to lane
        .pcurPop,              -- main pops b1 from pcur
        .queuePop 1,           -- main pops b2, detaches a2 into pcur
        .pcurPop,              -- main pops a2
        .takeLane,             -- main takes [a3] from lane -> pcur
        .pcurPop ]             -- main pops a3
    (runFifo FifoSys.init tr).map (fun s =>
      (s.delivered,
       s.delivered.filter (fun m => m.sender == 1),
       s.delivered.filter (fun m => m.sender == 2),
       logicalInbox s)) =
      some ([a1, b1, b2, a2, a3], [a1, a2, a3], [b1, b2], []) := by rfl

/-- Witness 6: Dekker normal empty-lane push wakeup while main is asleep in `futex_wait`. -/
theorem wit_dekker_push_wakes_sleeping_main :
    let tr : List DekAct :=
      [ .mainSnapshot,
        .mainPublishSleep,
        .mainRecheckPass,
        .mainFutexWait,
        .pushCas,
        .pushNotify ]
    runDek .faithful DekSys.init (tr.take 4) = some ⟨.asleep, true, 0, 0, 0, 0, 0, 0⟩ ∧
    runDek .faithful DekSys.init (tr.take 5) = some ⟨.asleep, true, 0, 0, 0, 0, 1, 1⟩ ∧
    runDek .faithful DekSys.init tr = some ⟨.active, false, 1, 0, 0, 0, 1, 0⟩ := by
  decide +kernel

/-- Witness 7: Dekker spill-OOM wakeup while main is asleep with an in-flight lane push:
    even before `pushNotify` runs, `spillFromLane 0 1` (OOM leaving word in `ovf`) bumps
    `wakeSeq` and immediately wakes sleeping main! -/
theorem wit_dekker_spill_oom_wakes_sleeping_main :
    let tr : List DekAct :=
      [ .mainSnapshot,
        .mainPublishSleep,
        .mainRecheckPass,
        .mainFutexWait,
        .pushCas,
        .spillFromLane 0 1 ]
    runDek .faithful DekSys.init tr = some ⟨.active, false, 1, 0, 0, 1, 0, 1⟩ := by
  rfl

/-- Witness 8: Dekker `EAGAIN` fast return: a locked delivery arriving between `mainSnapshot`
    and `mainFutexWait` increments `wakeSeq`, so `futex_wait(mseq)` immediately returns to `.active`
    without sleeping. -/
theorem wit_dekker_futex_eagain_on_concurrent_deliver :
    let tr : List DekAct :=
      [ .mainSnapshot,
        .mainPublishSleep,
        .mainRecheckPass,
        .deliverLocked,
        .mainFutexWait ]
    runDek .faithful DekSys.init tr = some ⟨.active, false, 1, 0, 1, 0, 0, 0⟩ := by
  decide +kernel

/-- Witness 9: `rt_acr_cblk_shrink` relocates a free smaller block only when `hlen == 0`,
    and falls back to in-place shrink or keep when `hlen > 0`. -/
theorem wit_cblkShrink_outcomes :
    cblkShrink 18 4 0 false true = .relocate 4 ∧
    cblkShrink 18 4 64 true true = .shrinkInPlace 4 ∧
    cblkShrink 18 4 64 false true = .keep 18 ∧
    cblkShrink 4 5 0 true true = .noop 4 := by decide +kernel

/-- Witness 10: `rt_acr_dimg_scan` probe wrap-around from `mru = 5` and `rt_acr_dimg_free_slot`
    empty-first vs round-robin victim selection. -/
theorem wit_scan_mru_and_freeSlot :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun s => (5 + s) % 8)) = [5, 6, 7, 0, 1, 2, 3, 4] ∧
    dimgFreeSlot (fun i => i != 3) 6 = (3, 6) ∧
    dimgFreeSlot (fun _ => true) 13 = (5, 14) := by decide +kernel

/-- Witness 11: `ALIEN_ACR_MAX_MBOX = 65535` disables `rt_acr_mlane_push` (`pushCheck`)
    completely, while `65536` enables `pushCheck` + `pushCas` until the 8,192-message headroom
    boundary (`57344`). -/
theorem wit_mlane_cap_threshold_65536 :
    stepCap .faithful 65535 CapSys.init .pushCheck = none ∧
    stepCap .faithful 65536 CapSys.init .pushCheck = some ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ ∧
    stepCap .faithful 65536 ⟨0, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ .pushCas =
      some ⟨0, 0, 0, 0, 0, 0, 1, 0, false, 0, 1, 0⟩ ∧
    stepCap .faithful 65536 ⟨57343, 0, 0, 0, 0, 0, 0, 0, false, 0, 0, 0⟩ .pushCheck =
      some ⟨57343, 0, 0, 0, 0, 0, 0, 0, false, 1, 1, 0⟩ ∧
    stepCap .faithful 65536 ⟨57344, 0, 0, 0, 0, 0, 0, 0, false, 0, 0, 0⟩ .pushCheck = none := by
  decide +kernel

/-- Witness 13 (GH #7): at saturated `ALIEN_ACR_MAX_MBOX = 65536`, ordinary `deliverAccept`
    is rejected (`none`) while `deliverReject` records `-1` and cap-exempt `deliverSignal`
    delivers `EXIT`/`DOWN` (`sigLen = 1`) without perturbing ordinary data `totalUnread = 65536`. -/
theorem wit_signal_delivered_at_cap_65536 :
    let sFull : CapSys := ⟨65536, 0, 0, 0, 0, 0, 0, 0, true, 0, 0, 0⟩
    stepCap .faithful 65536 sFull .deliverAccept = none ∧
    stepCap .faithful 65536 sFull .deliverReject = some ⟨65536, 0, 0, 0, 0, 0, 0, 0, true, 0, 0, 1⟩ ∧
    stepCap .faithful 65536 sFull .deliverSignal = some ⟨65536, 1, 0, 0, 0, 0, 0, 0, true, 0, 0, 0⟩ ∧
    totalUnread ⟨65536, 1, 0, 0, 0, 0, 0, 0, true, 0, 0, 0⟩ = 65536 := by
  decide +kernel

/-- Witness 14 (GH #7 single-page mixed batch & signal ceiling): detaching a shared mixed
    immediate page (`2` data + `2` tag-2 signals) publishes data-only `plen = 1` (`act+224`),
    `pcurPopSignal` leaves `plen = 1` unchanged, and `deliverSignal` fails closed at
    `sigLen = 2147483647` (`2^31 - 1`). -/
theorem wit_mixed_page_detach_and_sig_ceiling :
    let sMixed : CapSys := ⟨2, 2, 0, 0, 0, 0, 0, 0, false, 0, 0, 0⟩
    let sDet   : CapSys := ⟨0, 0, 1, 2, 1, 0, 0, 0, false, 0, 0, 0⟩
    let sCeil  : CapSys := ⟨4, sigCountMax, 0, 0, 0, 0, 0, 0, false, 0, 0, 0⟩
    stepCap .faithful 4 sMixed (.queuePopMixed false 1 2) = some sDet ∧
    stepCap .faithful 4 sDet .pcurPopSignal = some ⟨0, 0, 1, 1, 1, 0, 0, 0, false, 0, 0, 0⟩ ∧
    stepCap .faithful 4 sCeil .deliverSignal = none ∧
    stepCap .faithful 4 sCeil .deliverSignalReject = some sCeil := by decide +kernel

/-- Witness 15 (threshold-crossing lane spill & armed-lane `-2` reject): spilling `1` lane word
    from `mlen = 57343` (`mcap - 8193`) crosses `mcap - 8192`, atomically freezes the lane in one
    step, and immediately enables `deliverAccept`; meanwhile `deliverSignalReject` on an armed
    lane (`laneLen = 1`, `laneFrozen = false`, at `mlen = 57344`) leaves the lane and counts
    byte-identical without spilling or freezing. -/
theorem wit_spill_crosses_freeze_and_armed_reject :
    let sCross : CapSys := ⟨57343, 0, 0, 0, 0, 0, 1, 0, false, 1, 1, 0⟩
    let sFrz   : CapSys := ⟨57344, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩
    let sArmed : CapSys := ⟨57344, sigCountMax, 0, 0, 0, 0, 1, 0, false, 0, 0, 0⟩
    stepCap .faithful 65536 sCross (.spillLane 1) = some sFrz ∧
    stepCap .faithful 65536 sFrz .deliverAccept = some ⟨57345, 0, 0, 0, 0, 0, 0, 0, true, 1, 1, 0⟩ ∧
    stepCap .faithful 65536 sArmed .deliverSignalReject = some sArmed := by decide +kernel

/-- Witness 12: Dekker repeated-OOM drain on a non-empty overflow chain (`spillFromOvf 0` then
    `spillOvfThenLane 1 0`): `.faithful` bumps `wakeSeq` on both empty-queue spills, preventing
    any missed wakeup across repeated OOM followed by recovery. -/
theorem wit_dekker_spill_ovf_repeated_oom :
    let tr : List DekAct :=
      [ .pushCas,
        .pushCas,
        .spillFromLane 0 2,    -- OOM: lane [2] -> ovf [2], wakeSeq 0 -> 1
        .spillFromOvf 0,       -- repeated OOM on non-empty ovf: wakeSeq 1 -> 2, ovf stays 2
        .pushCas,              -- new lane push while ovf is still 2
        .spillOvfThenLane 1 0 ] -- recovery: ovf [2] + lane [1] -> queue [3], wakeSeq 2 -> 3
    runDek .faithful DekSys.init (tr.take 4) = some ⟨.active, false, 2, 0, 0, 2, 0, 1⟩ ∧
    runDek .faithful DekSys.init tr = some ⟨.active, false, 3, 0, 3, 0, 0, 2⟩ := by
  decide +kernel

end TemplateDeltaLaneWitnesses


