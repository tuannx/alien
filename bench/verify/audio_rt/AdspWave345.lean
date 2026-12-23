-- @alien-proof: design-spec
/-
  AdspWave345.lean -- Machine-checked Lean 4.36.0 transition-system and bounds proofs for Alien Audio DSP
  (docs/ALIEN-AUDIO-DSP-DESIGN.md sections 6.2, 6.4, 7.4, 8.5, and 9).
  Zero `sorry`, zero `sorryAx`, Init-only, frozen by AdspWave345Contract.txt, every public theorem axiom-audited.
  Covers:
    1. AArch64 `a64_regalloc` bitmask linear-scan register & spill-slot disjointness, architectural register
       range containment (`v8..v27`, `x9..x14`), monotonic high-water marks, and zero-extra-spill pinning.
    2. Mixed-radix SIMD128 FFT butterfly bounds/distinctness, W4 transposed FDL/H bounds, 48 kHz 3-band
       polyphase DCT `ext[1+sh]` alignment/staging bounds, and Freeverb shared cursor wrap bounds.
    3. `adsp_fifo` SPSC u32-wrapping push/pop trace invariant & power-of-two bitmask equivalence,
       `adsp_aaudio_duplex` operational callback frame-accounting conservation & bounded xrun drain loop,
       and W9 PFDAF AEC rotating tail-partition projection + bounded double-talk/divergence counters.
-/

namespace AdspWave345

-- ============================================================================
-- Part 1: AArch64 `a64_regalloc` Bitmask Register & Spill-Slot Soundness
-- ============================================================================

/-- Test bit `k` in bitmask `m` (`true` iff allocated). -/
def bitSet (m : Nat) (k : Nat) : Bool := (m / (2 ^ k)) % 2 == 1

/-- Set bit `k` in bitmask `m` when bit `k` is currently clear. -/
def setBit (m : Nat) (k : Nat) : Nat := m + 2 ^ k

/-- Clear bit `k` in bitmask `m` when bit `k` is currently set. -/
def clearBit (m : Nat) (k : Nat) : Nat := m - 2 ^ k

/-- First clear bit index in `[i, limit)`, or `none` if all bits in `[i, limit)` are set. -/
def firstFreeBit (m : Nat) (i : Nat) (limit : Nat) : Option Nat :=
  if h : i < limit then
    if bitSet m i then firstFreeBit m (i + 1) limit else some i
  else none
  termination_by limit - i

/-- Mirror of `audio_rt.a64_regalloc.LocPool` high-water + bitmask state. -/
structure PoolState where
  usedG : Nat
  usedV : Nat
  maxS  : Nat
  maxV  : Nat

/-- `lp_reset_to`: restore live bitmasks to `base` while preserving monotonic high-water marks. -/
def lpResetTo (base cur : PoolState) : PoolState :=
  { usedG := base.usedG
    usedV := base.usedV
    maxS  := Nat.max base.maxS cur.maxS
    maxV  := Nat.max base.maxV cur.maxV }

/-- Helper lemma: `firstFreeBit` returns an index strictly within `[i, limit)` whose bit is clear. -/
theorem firstFreeBit_spec (m i limit k : Nat)
    (h : firstFreeBit m i limit = some k) :
    i ≤ k ∧ k < limit ∧ bitSet m k = false := by
  unfold firstFreeBit at h
  split at h
  · rename_i hlt
    split at h
    · have ⟨hle, hlt', hclr⟩ := firstFreeBit_spec m (i + 1) limit k h
      exact .intro (by omega) (.intro hlt' hclr)
    · rename_i hclear
      injection h with heq; subst heq; exact .intro (Nat.le_refl _) (.intro hlt (Bool.eq_false_iff.mpr hclear))
  . cases h
  termination_by limit - i

/-- Allocated NEON local register `8 + k` (with `cap ≤ 20`, enforced by `lp-alloc-cap`) always lies in
    `[8, 27]`, disjoint from scratch `v0..v7` and `v28..v31`. -/
theorem lp_alloc_v_range (m cap k : Nat) (hcap : cap ≤ 20)
    (h : firstFreeBit m 0 cap = some k) :
    8 ≤ 8 + k ∧ 8 + k ≤ 27 := by
  have ⟨_, hlt, _⟩ := firstFreeBit_spec m 0 cap k h
  omega

/-- Allocated GPR local register `9 + k` (`limit = 6`) always lies in `[9, 14]`, never touching `x18`
    (platform register), `sp`, `x29`, `x30`, callee-saved `x19..x28`, or scratch `x0..x8`/`x15..x17`. -/
theorem lp_alloc_g_range (m k : Nat)
    (h : firstFreeBit m 0 6 = some k) :
    9 ≤ 9 + k ∧ 9 + k ≤ 14 ∧ 9 + k ≠ 18 ∧ 9 + k ≠ 29 ∧ 9 + k ≠ 30 := by
  have ⟨_, hlt, _⟩ := firstFreeBit_spec m 0 6 k h
  omega

/-- Setting a clear bit `k` marks bit `k` allocated (`true`). -/
theorem bitSet_setBit_self (m k : Nat) (hc : bitSet m k = false) :
    bitSet (setBit m k) k = true := by
  unfold bitSet setBit at *; have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h0 : (m / 2 ^ k) % 2 = 0 := by
    cases hmod : (m / 2 ^ k) % 2 with
    | zero => rfl
    | succ n =>
      have : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega); have h1 : (m / 2 ^ k) % 2 = 1 := by omega
      simp [h1] at hc
  have hdiv : (m + 2 ^ k) / 2 ^ k = m / 2 ^ k + 1 := Nat.add_div_right m hpos; rw [hdiv]; simp [Nat.add_mod, h0]

/-- Setting a clear bit `k` preserves every other bit `j ≠ k` (no aliasing between register allocations). -/
theorem bitSet_setBit_other (m k j : Nat) (hc : bitSet m k = false) (hne : j ≠ k) :
    bitSet (setBit m k) j = bitSet m j := by
  unfold bitSet setBit at *
  have h0 : (m / 2 ^ k) % 2 = 0 := by
    cases hmod : (m / 2 ^ k) % 2 with
    | zero => rfl
    | succ n =>
      have : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega); have h1 : (m / 2 ^ k) % 2 = 1 := by omega
      simp [h1] at hc
  by_cases hjk : j < k
  · obtain ⟨d, hd⟩ : ∃ d, k = j + (d + 1) := ⟨k - j - 1, by omega⟩
    rw [hd, Nat.pow_add, Nat.pow_succ]; have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hdiv : (m + 2 ^ j * (2 ^ d * 2)) / 2 ^ j = m / 2 ^ j + 2 ^ d * 2 := by
      rw [Nat.mul_comm (2 ^ j) (2 ^ d * 2)]; exact Nat.add_mul_div_right m (2 ^ d * 2) hpos
    rw [hdiv]; have hm : (m / 2 ^ j + 2 ^ d * 2) % 2 = (m / 2 ^ j) % 2 := by omega
    rw [hm]
  · have hkj : k < j := by omega
    obtain ⟨d, hd⟩ : ∃ d, j = k + (d + 1) := ⟨j - k - 1, by omega⟩
    have hm_lt : m % 2 ^ k + 2 ^ k < 2 * 2 ^ k := by have := Nat.mod_lt m (Nat.two_pow_pos k); omega
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hm_even : m / 2 ^ k = 2 * (m / 2 ^ (k + 1)) := by
      have hdiv2 : m / 2 ^ (k + 1) = (m / 2 ^ k) / 2 := by rw [Nat.pow_succ, <- Nat.div_div_eq_div_mul]
      omega
    have hrem : m % 2 ^ (k + 1) = m % 2 ^ k := by
      have h1 := Nat.div_add_mod m (2 ^ (k + 1))
      have h2 := Nat.div_add_mod m (2 ^ k)
      have hmul : 2 ^ (k + 1) * (m / 2 ^ (k + 1)) = 2 ^ k * (m / 2 ^ k) := by
        calc 2 ^ (k + 1) * (m / 2 ^ (k + 1))
            = (2 ^ k * 2) * (m / 2 ^ (k + 1)) := by rw [Nat.pow_succ]
          _ = 2 ^ k * (2 * (m / 2 ^ (k + 1))) := Nat.mul_assoc _ _ _
          _ = 2 ^ k * (m / 2 ^ k) := by rw [hm_even]
      omega
    have hdiv_kp1 : (m + 2 ^ k) / 2 ^ (k + 1) = m / 2 ^ (k + 1) := by
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1); have hq := Nat.div_add_mod m (2 ^ (k + 1))
      have hlt : m % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by rw [hrem, hpow2]; omega
      have : m + 2 ^ k = 2 ^ (k + 1) * (m / 2 ^ (k + 1)) + (m % 2 ^ (k + 1) + 2 ^ k) := by omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [hd, show k + (d + 1) = (k + 1) + d by omega, Nat.pow_add,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_kp1]

/-- Clearing a set bit `k` after setting it restores the exact original bitmask. -/
theorem clearBit_setBit (m k : Nat) : clearBit (setBit m k) k = m := by
  unfold clearBit setBit; omega

/-- `lpResetTo` never decreases the stack-spill high-water mark `maxS`. -/
theorem lp_reset_to_mono_s (base cur : PoolState) :
    base.maxS ≤ (lpResetTo base cur).maxS ∧ cur.maxS ≤ (lpResetTo base cur).maxS := by
  unfold lpResetTo; exact .intro (Nat.le_max_left _ _) (Nat.le_max_right _ _)

/-- `lpResetTo` never decreases the NEON register high-water mark `maxV`. -/
theorem lp_reset_to_mono_v (base cur : PoolState) :
    base.maxV ≤ (lpResetTo base cur).maxV ∧ cur.maxV ≤ (lpResetTo base cur).maxV := by
  unfold lpResetTo; exact .intro (Nat.le_max_left _ _) (Nat.le_max_right _ _)

/-- Constant pinning budget safety: pinning `pin ≤ free - peak` registers leaves at least `peak` free
    registers for the loop body (`0` extra stack spills). -/
theorem vconst_pin_zero_extra_spills (free peak pin : Nat)
    (h1 : peak ≤ free) (h2 : pin ≤ free - peak) :
    peak ≤ free - pin := by omega

-- ============================================================================
-- Part 2: Mixed-Radix FFT, Partitioned Convolution, 3-Band DCT & Freeverb Bounds
-- ============================================================================

/-- Radix-4 FFT butterfly index bounds: for every stage with `m = 4 * quarter`, block `k < N / m`,
    lane offset `j < quarter`, and radix leg `r < 4`, `k * m + j + r * quarter < N`. -/
theorem fft_radix4_idx_lt (N quarter k j r : Nat)
    (hq : 0 < quarter) (hdiv : 4 * quarter ∣ N)
    (hk : k < N / (4 * quarter)) (hj : j < quarter) (hr : r < 4) :
    k * (4 * quarter) + j + r * quarter < N := by
  have hm_pos : 0 < 4 * quarter := by omega
  have hmul : (N / (4 * quarter)) * (4 * quarter) = N := Nat.div_mul_cancel hdiv
  have h1 : (k + 1) * (4 * quarter) <= N := by rw [<- hmul]; exact Nat.mul_le_mul_right (4 * quarter) hk
  have h2 : r * quarter <= 3 * quarter := Nat.mul_le_mul_right quarter (by omega)
  have h3 : (k + 1) * (4 * quarter) = k * (4 * quarter) + 4 * quarter := Nat.succ_mul k (4 * quarter); omega

/-- All 4 legs `r1 ≠ r2` of a radix-4 butterfly touch strictly distinct array elements (no aliasing). -/
theorem fft_radix4_legs_distinct (base quarter j r1 r2 : Nat)
    (hq : 0 < quarter) (hne : r1 ≠ r2) :
    base + j + r1 * quarter ≠ base + j + r2 * quarter := by
  intro heq; have : r1 * quarter = r2 * quarter := by omega
  exact hne (Nat.eq_of_mul_eq_mul_right hq this)

/-- Radix-2 FFT butterfly index bounds: for `m = 2 * half`, `k < N / m`, `j < half`, `k * m + j + half < N`. -/
theorem fft_radix2_idx_lt (N half k j : Nat)
    (hdiv : 2 * half ∣ N)
    (hk : k < N / (2 * half)) (hj : j < half) :
    k * (2 * half) + j + half < N := by
  have hmul : (N / (2 * half)) * (2 * half) = N := Nat.div_mul_cancel hdiv
  have h1 : (k + 1) * (2 * half) <= N := by rw [<- hmul]; exact Nat.mul_le_mul_right (2 * half) hk
  have h2 : (k + 1) * (2 * half) = k * (2 * half) + 2 * half := Nat.succ_mul k (2 * half); omega

/-- W4 transposed FDL vector access bounds: for any bin quad `j < 33` and masked slot `slot < cap`,
    the 4-lane `TF32x4` load/store `[4*(j*cap + slot) .. +4)` fits strictly within `132 * cap`. -/
theorem w4_fdl_vec_bounds (cap j slot : Nat) (hj : j < 33) (hs : slot < cap) :
    4 * (j * cap + slot) + 4 ≤ 132 * cap := by
  have h1 : j * cap + slot + 1 <= (j + 1) * cap := by rw [Nat.succ_mul]; omega
  have h2 : (j + 1) * cap <= 33 * cap := Nat.mul_le_mul_right cap hj; omega

/-- W4 transposed IR spectrum `H` vector access bounds: for `j < 33` and `p < n_parts`,
    the 4-lane `TF32x4` load `[4*(j*n_parts + p) .. +4)` fits strictly within `132 * n_parts`. -/
theorem w4_h_vec_bounds (nParts j p : Nat) (hj : j < 33) (hp : p < nParts) :
    4 * (j * nParts + p) + 4 ≤ 132 * nParts := by
  have h1 : j * nParts + p + 1 <= (j + 1) * nParts := by rw [Nat.succ_mul]; omega
  have h2 : (j + 1) * nParts <= 33 * nParts := Nat.mul_le_mul_right nParts hj; omega

/-- 48 kHz 3-band polyphase DCT `ext[1 + sh]` alignment trick: for shift `sh < 4`, tap `i < 4`, and
    quad `q < 40`, staging 15 state floats at `1 + sh` lands adjacent to `16 + sh` (`1 + sh + 15 = 16 + sh`,
    staying strictly inside `ext[0..179]` with `16 + sh + 160 ≤ 180`), and every tap index `4 * q + (16 - 4 * i)`
    is 4-element aligned within the 180-float `ext` buffer. -/
theorem w4_3band_ext_align_and_bounds (sh q i : Nat) (hsh : sh < 4) (hq : q < 40) (hi : i < 4) :
    1 + sh + 15 = 16 + sh ∧ 16 + sh + 160 ≤ 180 ∧
    (4 * q + (16 - 4 * i)) % 4 = 0 ∧ 4 * q + (16 - 4 * i) + 4 ≤ 180 := by
  omega

/-- 48 kHz 3-band staging bounds: copying 15 state floats to `ext[1+sh..15+sh]` and 160 input floats
    to `ext[16+sh..175+sh]` for any `sh < 4` stays strictly within `180`. -/
theorem w4_3band_stage_bounds (sh k15 k160 : Nat) (hsh : sh < 4) (h15 : k15 < 15) (h160 : k160 < 160) :
    1 + sh + k15 < 180 ∧ 16 + sh + k160 < 180 := by
  omega

/-- Freeverb shared 2048-slot comb / 1024-slot allpass cursor wrap bounds: for any delay `d ∈ [1, 2047]`
    and `da ∈ [1, 1023]`, `(wp + 2048 - d) % 2048` indexes 4 interleaved lanes within `8192` and
    `(wp + 1024 - da) % 1024` fits within `1024`. -/
theorem freeverb_shared_cursor_bounds (wp d da lane : Nat) (hl : lane < 4) :
    4 * ((wp + (2048 - d)) % 2048) + lane < 8192 ∧ (wp + (1024 - da)) % 1024 < 1024 := by
  have h1 : (wp + (2048 - d)) % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have h2 : (wp + (1024 - da)) % 1024 < 1024 := Nat.mod_lt _ (by omega); omega

-- ============================================================================
-- Part 3: SPSC FIFO u32-Wrap Transitions, Duplex Conservation & W9 AEC States
-- ============================================================================

/-- 32-bit unsigned modulus `2^32`. -/
def u32Mod : Nat := 4294967296

/-- 32-bit unsigned modular difference `(a - b) mod 2^32` matching `uint32_t` subtraction in `adsp_fifo.c`. -/
def u32Sub (a b : Nat) : Nat := (a % u32Mod + u32Mod - (b % u32Mod)) % u32Mod

/-- SPSC FIFO cursor state (`wr`, `rd` in `0 .. 2^32 - 1`). -/
structure FifoState where
  wr : Nat
  rd : Nat

/-- Operational SPSC FIFO events (`Push req` or `Pop req` matching `adsp_fifo_push`/`adsp_fifo_pop`). -/
inductive FifoOp where
  | push (req : Nat)
  | pop  (req : Nat)

/-- Single operational SPSC FIFO transition with u32-wrapping cursor updates. -/
def fifoStep (cap : Nat) (st : FifoState) (op : FifoOp) : FifoState :=
  let avail := u32Sub st.wr st.rd
  match op with
  | FifoOp.push req =>
    let take := Nat.min req (cap - avail)
    { wr := (st.wr + take) % u32Mod, rd := st.rd }
  | FifoOp.pop req =>
    let take := Nat.min req avail
    { wr := st.wr, rd := (st.rd + take) % u32Mod }

/-- Multi-step operational trace execution for SPSC FIFO. -/
def fifoRun (cap : Nat) : List FifoOp → FifoState → FifoState
  | [], st      => st
  | o :: os, st => fifoRun cap os (fifoStep cap st o)

/-- Pushing `take ≤ cap - avail` with u32 wraparound updates occupancy to exact `avail + take ≤ cap`. -/
theorem u32_wrap_push_preserves_inv (wr rd cap take : Nat)
    (hcap : cap < u32Mod) (hinv : u32Sub wr rd ≤ cap) (ht : take ≤ cap - u32Sub wr rd) :
    u32Sub ((wr + take) % u32Mod) rd = u32Sub wr rd + take ∧
    u32Sub ((wr + take) % u32Mod) rd ≤ cap := by
  unfold u32Sub u32Mod at *; have hw : wr % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
  have hr : rd % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
  have htk : take % 4294967296 = take := Nat.mod_eq_of_lt (by omega)
  have hwm : (wr + take) % 4294967296 = (wr % 4294967296 + take) % 4294967296 := by rw [Nat.add_mod, htk]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), hwm]; omega

/-- Popping `take ≤ avail` with u32 wraparound updates occupancy to exact `avail - take ≤ cap`. -/
theorem u32_wrap_pop_preserves_inv (wr rd cap take : Nat)
    (hcap : cap < u32Mod) (hinv : u32Sub wr rd ≤ cap) (ht : take ≤ u32Sub wr rd) :
    u32Sub wr ((rd + take) % u32Mod) = u32Sub wr rd - take ∧
    u32Sub wr ((rd + take) % u32Mod) ≤ cap := by
  unfold u32Sub u32Mod at *; have hw : wr % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
  have hr : rd % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
  have htk : take % 4294967296 = take := Nat.mod_eq_of_lt (by omega)
  have hrm : (rd + take) % 4294967296 = (rd % 4294967296 + take) % 4294967296 := by rw [Nat.add_mod, htk]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), hrm]; omega

/-- Inductive SPSC trace safety: across ANY sequence of `push`/`pop` ops from empty state `(0, 0)`,
    u32-wrapping occupancy `u32Sub wr rd` stays bounded by `cap` (and `avail + free = cap`). -/
theorem fifo_trace_preserves_inv (cap : Nat) (ops : List FifoOp) (st : FifoState)
    (hcap : cap < u32Mod) (hinv : u32Sub st.wr st.rd ≤ cap) :
    u32Sub (fifoRun cap ops st).wr (fifoRun cap ops st).rd ≤ cap := by
  induction ops generalizing st with
  | nil => exact hinv
  | cons o rest ih =>
    apply ih; cases o with
    | push req =>
      simp only [fifoStep]
      exact (u32_wrap_push_preserves_inv st.wr st.rd cap (Nat.min req (cap - u32Sub st.wr st.rd))
        hcap hinv (Nat.min_le_right _ _)).2
    | pop req =>
      simp only [fifoStep]
      exact (u32_wrap_pop_preserves_inv st.wr st.rd cap (Nat.min req (u32Sub st.wr st.rd))
        hcap hinv (Nat.min_le_right _ _)).2

/-- Power-of-two ring slot masking: C bitwise `idx & (2^k - 1)` equals `idx % 2^k` and stays `< 2^k`. -/
theorem bitmask_eq_mod_pow2 (idx k : Nat) :
    idx &&& (2 ^ k - 1) = idx % (2 ^ k) ∧ idx &&& (2 ^ k - 1) < 2 ^ k := by
  have heq : idx &&& (2 ^ k - 1) = idx % (2 ^ k) := Nat.and_two_pow_sub_one_eq_mod idx k
  exact .intro heq (by rw [heq]; exact Nat.mod_lt idx (Nat.two_pow_pos k))

/-- Operational callback input for `adsp_aaudio_duplex` / `adsp_coreaudio_duplex` frame accounting. -/
structure DuplexIn where
  frames   : Nat
  avail    : Nat
  driftDup : Bool

/-- Operational callback accounting output (derived from `duplexStep`, no pre-assumed invariant). -/
structure DuplexOut where
  repeated   : Nat
  got        : Nat
  zeroFilled : Nat

/-- Mirror of `adsp_aaudio_duplex.c` render callback frame accounting (`repeated + got + zeroFilled`). -/
def duplexStep (inp : DuplexIn) : DuplexOut :=
  let rep := if inp.driftDup && (inp.avail == 0) then Nat.min 1 inp.frames else 0
  let rem := inp.frames - rep
  let got := Nat.min rem inp.avail
  let zf  := rem - got
  { repeated := rep, got := got, zeroFilled := zf }

/-- Cumulative requested render frames over a sequence of callbacks. -/
def sumDuplexFrames : List DuplexIn → Nat
  | []      => 0
  | x :: xs => x.frames + sumDuplexFrames xs

/-- Cumulative accounted source frames (`repeated + got + zeroFilled`) over `duplexStep` outputs. -/
def sumDuplexAccounted : List DuplexIn → Nat
  | []      => 0
  | x :: xs =>
    let o := duplexStep x
    (o.repeated + o.got + o.zeroFilled) + sumDuplexAccounted xs

/-- Single-callback conservation derived from `duplexStep` (`repeated + got + zeroFilled = frames`). -/
theorem duplex_step_conserves (inp : DuplexIn) :
    (duplexStep inp).repeated + (duplexStep inp).got + (duplexStep inp).zeroFilled = inp.frames := by
  unfold duplexStep; dsimp only; split
  · have h1 : Nat.min 1 inp.frames ≤ inp.frames := Nat.min_le_right 1 inp.frames
    have h2 : Nat.min (inp.frames - Nat.min 1 inp.frames) inp.avail ≤ inp.frames - Nat.min 1 inp.frames :=
      Nat.min_le_left _ _
    omega
  . have h3 : Nat.min (inp.frames - 0) inp.avail <= inp.frames - 0 := Nat.min_le_left _ _; omega

/-- Full-duplex trace conservation: across any sequence of callbacks with arbitrary drift repeats,
    short reads, and zero-fill gaps, cumulative accounted frames equal cumulative rendered frames. -/
theorem duplex_trace_conserves (xs : List DuplexIn) :
    sumDuplexAccounted xs = sumDuplexFrames xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [sumDuplexAccounted, sumDuplexFrames, duplex_step_conserves x, ih]

/-- Result of operational xrun recovery drain loop (`reads` executed and total `drained` frames). -/
structure DrainRes where
  reads   : Nat
  drained : Nat

/-- Mirror of the bounded non-blocking xrun drain loop in `adsp_aaudio_duplex.c` (`maxReads = 16`). -/
def xrunDrain (maxReads chunk : Nat) (stream : List Nat) : DrainRes :=
  match maxReads, stream with
  | 0, _         => { reads := 0, drained := 0 }
  | _, []        => { reads := 0, drained := 0 }
  | r + 1, a :: rest =>
    let got := Nat.min a chunk
    if got == 0 then { reads := 0, drained := 0 }
    else
      let sub := xrunDrain r chunk rest
      { reads := sub.reads + 1, drained := got + sub.drained }

/-- Operational xrun recovery drain bound: `xrunDrain` terminates in `≤ maxReads` calls and drains
    at most `reads * chunk ≤ maxReads * chunk` frames for any input stream. -/
theorem xrunDrain_bounded (maxReads chunk : Nat) (stream : List Nat) :
    (xrunDrain maxReads chunk stream).reads ≤ maxReads ∧
    (xrunDrain maxReads chunk stream).drained ≤ (xrunDrain maxReads chunk stream).reads * chunk ∧
    (xrunDrain maxReads chunk stream).drained ≤ maxReads * chunk := by
  induction maxReads generalizing stream with
  | zero => simp [xrunDrain]
  | succ r ih =>
    cases stream with
    | nil => simp [xrunDrain]
    | cons a rest =>
      simp only [xrunDrain]; split; . simp
      · have ⟨hr, hd1, hd2⟩ := ih rest
        have hgot : Nat.min a chunk <= chunk := Nat.min_le_right a chunk
        have hmul1 : ((xrunDrain r chunk rest).reads + 1) * chunk =
            (xrunDrain r chunk rest).reads * chunk + chunk := Nat.succ_mul _ _
        have hmul2 : (r + 1) * chunk = r * chunk + chunk := Nat.succ_mul _ _; dsimp only; omega

/-- W9 PFDAF rotating 2-in-1 tail partition projection bounds (`lib/audio_rt/nodes_aec.aln`): for any
    rotation index `prot < 11` and bin quad `j < 33`, `p1 = prot + 1 ∈ [1, 11]`, the next rotation
    state `prot' < 11`, and the 4-lane weight address `48 * j + 4 * p1` is 4-element aligned and
    fits strictly inside the 1584-float transposed `aec_wr`/`aec_wm` buffer. -/
theorem aec_proj_rot_bounds (prot j : Nat) (hp : prot < 11) (hj : j < 33) :
    1 ≤ prot + 1 ∧ prot + 1 ≤ 11 ∧
    (if prot < 10 then prot + 1 else 0) < 11 ∧
    (48 * j + 4 * (prot + 1)) % 4 = 0 ∧
    48 * j + 4 * (prot + 1) + 4 ≤ 1584 := by
  split <;> omega

/-- W9 PFDAF double-talk freeze counter transition (`aec_meta[2]`): clamps on load to `[0, 24]`,
    holds on invalid capture (`capOk = false`), and saturates at `24` (zero i32 overflow). -/
def aecDtNext (rawCnt : Nat) (capOk farAct dtRaw divP : Bool) : Nat :=
  let c0 := Nat.min rawCnt 24
  let inc := if c0 < 24 then c0 + 1 else 24
  let hold := if divP then false else dtRaw
  let cn := if farAct && hold then inc else 0
  if capOk then cn else c0

/-- W9 PFDAF double-talk freeze counter invariant: `aecDtNext` always produces a value `≤ 24`. -/
theorem aec_dt_cnt_bounded (rawCnt : Nat) (capOk farAct dtRaw divP : Bool) :
    aecDtNext rawCnt capOk farAct dtRaw divP ≤ 24 := by
  unfold aecDtNext; dsimp only; have hle : Nat.min rawCnt 24 <= 24 := Nat.min_le_right rawCnt 24
  cases capOk <;> cases farAct <;> cases dtRaw <;> cases divP <;> simp <;> first | omega | (split <;> omega)

/-- W9 PFDAF leaky echo-path divergence counter transition (`aec_meta[4]`): clamps on load to `[0, 6]`,
    latches at `6`, steps `+2` on `badCan` / `-1` otherwise, and holds when `capOk = false`. -/
def aecDivNext (rawCnt : Nat) (capOk farAct dtRaw badCan : Bool) : Nat :=
  let c0 := Nat.min rawCnt 6
  let step := decide (6 ≤ c0) || badCan
  let inc := if c0 < 4 then c0 + 2 else 6
  let dec := if 0 < c0 then c0 - 1 else 0
  let cn := if farAct && dtRaw then (if step then inc else dec) else 0
  if capOk then cn else c0

/-- W9 PFDAF divergence counter invariant: `aecDivNext` always produces a value `≤ 6`. -/
theorem aec_div_cnt_bounded (rawCnt : Nat) (capOk farAct dtRaw badCan : Bool) :
    aecDivNext rawCnt capOk farAct dtRaw badCan ≤ 6 := by
  unfold aecDivNext; dsimp only; have hle : Nat.min rawCnt 6 <= 6 := Nat.min_le_right rawCnt 6
  cases capOk <;> cases farAct <;> cases dtRaw <;> cases badCan <;> simp <;> repeat (first | omega | split)

end AdspWave345

-- Axiom audit: one report for every public theorem above.
#print axioms AdspWave345.firstFreeBit_spec
#print axioms AdspWave345.lp_alloc_v_range
#print axioms AdspWave345.lp_alloc_g_range
#print axioms AdspWave345.bitSet_setBit_self
#print axioms AdspWave345.bitSet_setBit_other
#print axioms AdspWave345.clearBit_setBit
#print axioms AdspWave345.lp_reset_to_mono_s
#print axioms AdspWave345.lp_reset_to_mono_v
#print axioms AdspWave345.vconst_pin_zero_extra_spills
#print axioms AdspWave345.fft_radix4_idx_lt
#print axioms AdspWave345.fft_radix4_legs_distinct
#print axioms AdspWave345.fft_radix2_idx_lt
#print axioms AdspWave345.w4_fdl_vec_bounds
#print axioms AdspWave345.w4_h_vec_bounds
#print axioms AdspWave345.w4_3band_ext_align_and_bounds
#print axioms AdspWave345.w4_3band_stage_bounds
#print axioms AdspWave345.freeverb_shared_cursor_bounds
#print axioms AdspWave345.u32_wrap_push_preserves_inv
#print axioms AdspWave345.u32_wrap_pop_preserves_inv
#print axioms AdspWave345.fifo_trace_preserves_inv
#print axioms AdspWave345.bitmask_eq_mod_pow2
#print axioms AdspWave345.duplex_step_conserves
#print axioms AdspWave345.duplex_trace_conserves
#print axioms AdspWave345.xrunDrain_bounded
#print axioms AdspWave345.aec_proj_rot_bounds
#print axioms AdspWave345.aec_dt_cnt_bounded
#print axioms AdspWave345.aec_div_cnt_bounded
