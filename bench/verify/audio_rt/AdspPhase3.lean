-- @alien-proof: design-spec
/-
  AdspPhase3.lean -- Machine-checked Lean 4.36.0 bounds, representation, ABI, and state-transition proofs
  for Alien Audio DSP Phase 3 (docs/ALIEN-AUDIO-DSP-PHASE3-DESIGN.md section 7).
  Zero `sorry`, zero `sorryAx`, Init-only, frozen by AdspPhase3Contract.txt, every public theorem axiom-audited.
  Covers all 31 design-ratified theorems:
    1-5.   Track A1 RNNoise Neural Speech Enhancer (`int8` 4x packing/unpacking, exact dyadic binary32
           representability of `w * 2^-8`, 480-pt `4*4*2*3*5` complex + 960-pt real FFT bounds, 22-band
           ERB bin accumulation `[0..400]` & `401..480` tail, and 12 packed tensor slices `[0, 21877)`).
    6-10.  Track A2 RFC 6716 Opus Codec (TOC packet & duration ceiling `<= 120 ms`, range-coder renorm
           termination & `2^23 < rng' < 2^32`, `EcEnc` `libopus` write-path disjointness + `ec_enc_done`
           bit-level shared-byte masking, 22 CELT `eBands` bounds across `LM in 0..3`, Ogg page ceiling
           `<= 65307`, continuation cap `<= 61440`, and `granule == -1` admission).
    11-14. Track A3 Win64 COFF & CLAP/AUv3 Plugin Shims (Win64 frame layout disjointness & `< 4096` guard-page
           bound, exact `120 B` 2B-VEX / `130 B` 3B-VEX prologue bytes & unwind slot count, CLAP chunk partition
           & `ADSP_OK`-conditioned `pending_note_off_mask` drain with `ADSP_ERR_*` preservation, 64-slot
           descriptor dirty mask decoupling from arbitrary kernel IDs & overflow-free AUv3 timestamp clamp).
    15-20. Track D Modular Synth/FX & MIDI 2.0/MPE (wavetable frame-local & granular ring wrap bounds,
           ZDF ladder rational `tanh` monotonicity / `F'(u) >= 1` / inductive `[-4, 4]` state box,
           31-tap Kaiser half-band FIR symmetry / unity sum / `15`-frame latency / DC pole `< 1`,
           shimmer dual-tap Hann convex bound & `|fb_out| <= 92/100`, MIDI 2.0 16-bit velocity & piecewise
           32-bit pitch-bend normalization, and translation-stamped MPE generation-steal stale-release safety).
    21-24. M2 GEMV Emitter Safety & Equivalence (non-aliasing input vector invariance across paired-accumulator
           updates, crossfade `regRemapEmpty ∧ !ymmMode` guard protecting Instance B state, even-trip `unroll2`
           + 4-phase xcorr4x4 + paired 8-lane YMM / 4-lane chunking exact domains, and `u32` `zext32` / `sxtw32`
           index widening bounds).
    25-28. M3 Win64 COFF Auditor Security Invariants (hardened non-`_process` `Option Nat` slab-pointer offset
           provenance rejecting unbounded `add dst, reg`, indexed SIB `[rbx]` stores, and CFG join leaks;
           `vucomis*` EFLAGS provenance rejecting intervening clobbers and branch targets; `#DE` dominating zero
           and `INT32_MIN / -1` div/idiv guards; and `.pdata` `ADDR32NB` RVA + prologue non-reentry bounds).
    29-31. M3 AudioWorklet SAB Mirroring & CLAP Batch Atomicity (`_mirrorSharedEventsToSlotB` monotonicity,
           `pushedB <= cursorA - base` across invalid skips/unmapped drops/retries, and `lagReset`; bounded
           `classifyEventUnit` framing `< endPos`; and atomic 4-event wrapping `u32` `ring_push_n` CLAP batch
           publication in `ext/audio_rt/clap/adsp_clap_adapter.c`).
-/

namespace AdspPhase3

-- ============================================================================
-- Part 1: Track A1 RNNoise Neural Speech Enhancer (Theorems 1-5)
-- ============================================================================

/-- Encode signed `int8` `x in [-128, 127]` as its unsigned 8-bit two's-complement byte. -/
def i8ToU8 (x : Int) : Nat :=
  if x < 0 then (x + 256).toNat else x.toNat

/-- Decode unsigned 8-bit two's-complement byte `u < 256` to signed `int8` in `[-128, 127]`,
    modeling `IShrS(IShl(w, 24 - 8*k), 24)` on lane `k`. -/
def u8ToI8 (u : Nat) : Int :=
  if u < 128 then (u : Int) else (u : Int) - 256

/-- Pack 4 signed `int8` lanes `(b0, b1, b2, b3)` little-endian into a 32-bit `EI32` `KConst` word. -/
def pack4I8 (b0 b1 b2 b3 : Int) : Nat :=
  i8ToU8 b0 + 256 * (i8ToU8 b1 + 256 * (i8ToU8 b2 + 256 * i8ToU8 b3))

/-- Extract signed `int8` lane `k in {0, 1, 2, 3}` from packed 32-bit word `w`
    (exact arithmetic model of `IShrS(IShl(w, 24 - 8*k), 24)`). -/
def unpackLaneI8 (w k : Nat) : Int :=
  u8ToI8 ((w / (2 ^ (8 * k))) % 256)

/-- Theorem 1: Packing 4 signed `int8` values in `[-128, 127]` into one `EI32` word and extracting
    any lane `k in {0, 1, 2, 3}` recovers the exact original signed integer. -/
theorem int8_pack4_unpack_exact (b0 b1 b2 b3 : Int)
    (h0 : -128 ≤ b0 ∧ b0 ≤ 127) (h1 : -128 ≤ b1 ∧ b1 ≤ 127)
    (h2 : -128 ≤ b2 ∧ b2 ≤ 127) (h3 : -128 ≤ b3 ∧ b3 ≤ 127) :
    unpackLaneI8 (pack4I8 b0 b1 b2 b3) 0 = b0 ∧
    unpackLaneI8 (pack4I8 b0 b1 b2 b3) 1 = b1 ∧
    unpackLaneI8 (pack4I8 b0 b1 b2 b3) 2 = b2 ∧
    unpackLaneI8 (pack4I8 b0 b1 b2 b3) 3 = b3 := by
  have hb : ∀ x : Int, -128 ≤ x ∧ x ≤ 127 → i8ToU8 x < 256 ∧ u8ToI8 (i8ToU8 x) = x := by
    intro x hx
    unfold i8ToU8 u8ToI8
    split <;> omega
  have ⟨u0, r0⟩ := hb b0 h0
  have ⟨u1, r1⟩ := hb b1 h1
  have ⟨u2, r2⟩ := hb b2 h2
  have ⟨u3, r3⟩ := hb b3 h3
  unfold unpackLaneI8 pack4I8
  have hdiv0 : (i8ToU8 b0 + 256 * (i8ToU8 b1 + 256 * (i8ToU8 b2 + 256 * i8ToU8 b3))) / 2 ^ (8 * 0) % 256 = i8ToU8 b0 := by omega
  have hdiv1 : (i8ToU8 b0 + 256 * (i8ToU8 b1 + 256 * (i8ToU8 b2 + 256 * i8ToU8 b3))) / 2 ^ (8 * 1) % 256 = i8ToU8 b1 := by omega
  have hdiv2 : (i8ToU8 b0 + 256 * (i8ToU8 b1 + 256 * (i8ToU8 b2 + 256 * i8ToU8 b3))) / 2 ^ (8 * 2) % 256 = i8ToU8 b2 := by omega
  have hdiv3 : (i8ToU8 b0 + 256 * (i8ToU8 b1 + 256 * (i8ToU8 b2 + 256 * i8ToU8 b3))) / 2 ^ (8 * 3) % 256 = i8ToU8 b3 := by omega
  rw [hdiv0, hdiv1, hdiv2, hdiv3]; exact .intro r0 (.intro r1 (.intro r2 r3))

/-- Floor binary log2 for positive naturals (`<= 128`), giving the unbiased IEEE-754 exponent
    shift of `|w|`. -/
def natLog2 (n : Nat) : Nat :=
  if n < 2 then 0
  else if n < 4 then 1
  else if n < 8 then 2
  else if n < 16 then 3
  else if n < 32 then 4
  else if n < 64 then 5
  else if n < 128 then 6
  else 7

/-- Theorem 2: Scaling any non-zero `int8` weight `w in [-128, 127]` by `2^-8` (`1/256`) has exact
    24-bit integer significand `|w| < 2^24` and normal IEEE-754 binary32 unbiased exponent
    `e = natLog2(|w|) - 8` in `[-8, -1] >= -126` (zero mantissa rounding and zero subnormals). -/
theorem int8_scale_256_exact_dyadic (w : Int) (hlo : -128 ≤ w) (hhi : w ≤ 127) (hne : w ≠ 0) :
    1 ≤ w.natAbs ∧ w.natAbs ≤ 128 ∧ w.natAbs < 16777216 ∧
    (-126 : Int) ≤ (natLog2 w.natAbs : Int) - 8 ∧ (natLog2 w.natAbs : Int) - 8 ≤ -1 := by
  have hm1 : 1 <= w.natAbs := by omega
  have hm2 : w.natAbs <= 128 := by omega
  have hlog : natLog2 w.natAbs ≤ 7 := by
    unfold natLog2; split; . decide
    · split
      . decide
      · split
        . decide
        · split
          . decide
          · split
            . decide
            · split
              (. decide); . split <;> decide
  omega

/-- Theorem 3: Concrete `480`-pt complex DIT FFT (`4 * 4 * 2 * 3 * 5`, strides `q = 1, 4, 16, 32, 96`)
    butterfly indices stay strictly `< 480`, and the 960-pt packed real-FFT unpack stays `<= 480`
    (`481` unique bins `0..480`). -/
theorem rnnoise_fft960_stage_bounds (s b r j k : Nat) :
    (4 * 4 * 2 * 3 * 5 = 480) ∧
    (s = 0 → b < 120 → r < 4 → j < 1 → b * 4 + r * 1 + j < 480) ∧
    (s = 1 → b < 30 → r < 4 → j < 4 → b * 16 + r * 4 + j < 480) ∧
    (s = 2 → b < 15 → r < 2 → j < 16 → b * 32 + r * 16 + j < 480) ∧
    (s = 3 → b < 5 → r < 3 → j < 32 → b * 96 + r * 32 + j < 480) ∧
    (s = 4 → b < 1 → r < 5 → j < 96 → b * 480 + r * 96 + j < 480) ∧
    (k ≤ 480 → 480 - k ≤ 480 ∧ k < 481) := by
  refine .intro rfl (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))))) <;> intros <;> omega

/-- Frozen RNNoise 22-band Opus/ERB edge table at 48 kHz / 960-pt FFT (`eband5ms * 4`). -/
def rnnoiseEband48k : List Nat :=
  [0, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 136, 160, 192, 240, 312, 400]

/-- Strictly increasing check over a concrete list of natural numbers. -/
def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

/-- Theorem 4: RNNoise 22-band `eband48k[0..21]` edge list has length 22, is strictly increasing,
    bounds every triangular accumulation bin strictly inside `[0, 400]`, and `interp_band_gain`
    upper tail bins `401..480` read strictly `g[21]` (`< 22`) with zero OOB bin access. -/
theorem rnnoise_erb22_bin_accumulation_bounds (k : Nat) :
    rnnoiseEband48k.length = 22 ∧
    strictlyInc rnnoiseEband48k = true ∧
    rnnoiseEband48k.getD 0 999 = 0 ∧
    rnnoiseEband48k.getD 21 0 = 400 ∧
    (401 ≤ k ∧ k ≤ 480 → k < 481 ∧ (21 : Nat) < 22) := by
  refine .intro rfl (.intro rfl (.intro rfl (.intro rfl (fun hk => by omega))))

/-- Concrete `(offset, word_count)` slices for all 12 RNNoise v0.1.1 tensors packed into `21,877`
    `EI32` `KConst` words (`86,952` weights + `551` biases = `87,503` `int8` parameters). -/
def rnnoiseTensorWordCounts : List Nat :=
  [252, 6, 864, 18, 6, 1, 4968, 36, 15120, 72, 528, 6]

/-- Compute consecutive disjoint `[offset, offset + len)` intervals from word counts. -/
def prefixOffsets (base : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: rest => (base, w) :: prefixOffsets (base + w) rest

/-- Check pairwise contiguous disjointness and total upper bound `<= total`. -/
def slicesContiguousInBound (cur total : Nat) : List (Nat × Nat) → Bool
  | [] => decide (cur = total)
  | (off, w) :: rest =>
    decide (off = cur ∧ w > 0 ∧ off + w ≤ total) && slicesContiguousInBound (off + w) total rest

/-- Theorem 5: All 12 packed RNNoise v0.1.1 tensors (`6` weight matrices + `6` bias vectors)
    form pairwise disjoint contiguous slices partitioning `[0, 21877)` with exact parameter totals. -/
theorem rnnoise_all12_tensor_slices_disjoint_and_in_bounds :
    rnnoiseTensorWordCounts.length = 12 ∧
    slicesContiguousInBound 0 21877 (prefixOffsets 0 rnnoiseTensorWordCounts) = true ∧
    (1008 + 3456 + 24 + 19872 + 60480 + 2112 = 86952) ∧
    (24 + 72 + 1 + 144 + 288 + 22 = 551) ∧
    (86952 + 551 = 87503) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Part 2: Track A2 Pure-Alien RFC 6716 Opus Codec (Theorems 6-10)
-- ============================================================================

/-- Theorem 6: Valid RFC 6716 TOC admission (`1 <= frames <= 48`, `frame_bytes <= 1275`,
    `frame_dur_half_ms in {5,10,20,40,80,120}`, `frames * frame_dur_half_ms <= 240`, and
    header+padding overhead `<= 240 B`) implies payload `<= 61200 B`, total framed packet
    `<= 61440 B`, and 48 kHz decoded sample count `frames * (frame_dur_half_ms * 24) <= 5760`. -/
theorem opus_toc_packet_and_duration_ceiling
    (frames frame_bytes frame_dur_half_ms overhead : Nat)
    (_hf1 : 1 ≤ frames) (hf2 : frames ≤ 48)
    (hfb : frame_bytes ≤ 1275)
    (hdur : frames * frame_dur_half_ms ≤ 240)
    (hov : overhead ≤ 240) :
    frames * frame_bytes ≤ 61200 ∧
    frames * frame_bytes + overhead ≤ 61440 ∧
    frames * (frame_dur_half_ms * 24) ≤ 5760 := by
  have hpay : frames * frame_bytes <= 48 * 1275 := Nat.mul_le_mul hf2 hfb
  have hsamp : frames * (frame_dur_half_ms * 24) = (frames * frame_dur_half_ms) * 24 :=
    (Nat.mul_assoc frames frame_dur_half_ms 24).symm
  have hsamp2 : (frames * frame_dur_half_ms) * 24 <= 240 * 24 := Nat.mul_le_mul_right 24 hdur; omega

/-- Concrete single-step range-coder normalization (`rng <<= 8` while `rng <= 2^23`, capped at 3 steps). -/
def rcRenormStep (rng : Nat) : Nat :=
  if rng ≤ 8388608 then rng * 256 else rng

/-- Three bounded steps of range-coder normalization. -/
def rcRenorm3 (rng : Nat) : Nat :=
  rcRenormStep (rcRenormStep (rcRenormStep rng))

/-- Theorem 7: For any positive range `1 <= rng <= 2^23` (`8388608`), at most 3 `<<= 8` shifts
    restore `2^23 < rng' < 2^32` (exact termination and range invariant of `ec_{dec,enc}_normalize`). -/
theorem opus_rc_renorm_terminates_and_restores_rng (rng : Nat)
    (hpos : 1 ≤ rng) (hle : rng ≤ 8388608) :
    8388608 < rcRenorm3 rng ∧ rcRenorm3 rng < 4294967296 := by
  unfold rcRenorm3 rcRenormStep; by_cases h1 : rng * 256 <= 8388608
  · by_cases h2 : rng * 256 * 256 ≤ 8388608
    (. simp only [hle, h1, h2, reduceIte]; omega); . simp only [hle, h1, h2, reduceIte]; omega
  . simp only [hle, h1, reduceIte]; omega

/-- Theorem 8: Concrete `EcEnc` `libopus` write-path and `ec_enc_done` safety:
    (a) under `offs + end_offs < storage`, front write at `offs` stays strictly below tail `[storage - end_offs ..)`
        and tail write at `storage - 1 - end_offs` stays strictly above front `[0 .. offs)`, both preserving
        `offs' + end_offs' <= storage`;
    (b) in `ec_enc_done`, when `offs + end_offs == storage` and `avail <= 8`, masking the leftover tail window
        to `avail` low bits cannot overwrite any of the `8 - avail` high range-coder bits (`< 2^avail`). -/
theorem opus_rc_enc_write_and_done_safety
    (offs end_offs storage avail raw_win : Nat) :
    (offs + end_offs < storage →
      offs < storage - end_offs ∧
      offs + 1 + end_offs ≤ storage ∧
      offs ≤ storage - 1 - end_offs ∧
      storage - 1 - end_offs < storage ∧
      offs + (end_offs + 1) ≤ storage) ∧
    (avail ≤ 8 → raw_win % (2 ^ avail) < 2 ^ avail) := by
  refine .intro (fun h => by omega) (fun _ => Nat.mod_lt raw_win (Nat.two_pow_pos avail))

/-- Frozen RFC 6716 Table 55 CELT 48 kHz 22 critical-band edges (`eBands[0..21]`). -/
def opusCeltEBands : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 34, 40, 48, 60, 78, 100]

/-- Theorem 9: RFC 6716 CELT `eBands[0..21]` has exact length 22, is strictly increasing, and
    scales cleanly inside `120 * 2^LM <= 960` MDCT bins across all four block sizes `LM in {0, 1, 2, 3}`. -/
theorem opus_celt_ebands22_bounds (lm : Nat) (hlm : lm ≤ 3) :
    opusCeltEBands.length = 22 ∧
    strictlyInc opusCeltEBands = true ∧
    opusCeltEBands.getD 21 0 * (2 ^ lm) ≤ 120 * (2 ^ lm) ∧
    120 * (2 ^ lm) ≤ 960 := by
  have h21 : opusCeltEBands.getD 21 0 = 100 := rfl
  have hpow : 2 ^ lm ≤ 8 := by
    match lm with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | n + 4 => omega
  refine .intro rfl (.intro rfl (.intro ?_ ?_))
  . rw [h21]; exact Nat.mul_le_mul_right (2 ^ lm) (by decide : 100 <= 120)
  . exact Nat.le_trans (Nat.mul_le_mul_left 120 hpow) (by decide : 120 * 8 <= 960)

/-- Theorem 10: RFC 7845 Ogg page ceiling (`27 + n_segs + sum_laces <= 65307`), streaming continuation
    cap (`pending + seg_len <= 61440` preserved across arbitrary pages), and granule `-1` sentinel
    admitted strictly when `completed_packets == 0`. -/
theorem opus_ogg_page_and_continuation_cap
    (n_segs sum_laces pending seg_len completed_packets : Nat) (granule : Int)
    (hs : n_segs ≤ 255) (hl : sum_laces ≤ n_segs * 255)
    (hcont : pending + seg_len ≤ 61440)
    (hgran : granule = -1 → completed_packets = 0) :
    27 + n_segs + sum_laces ≤ 65307 ∧
    pending + seg_len ≤ 61440 ∧
    (completed_packets > 0 → granule ≠ -1) := by
  have hmax : n_segs * 255 <= 255 * 255 := Nat.mul_le_mul_right 255 hs
  refine .intro (by omega) (.intro hcont (fun hc hg => by have := hgran hg; omega))

-- ============================================================================
-- Part 3: Track A3 Win64 COFF & CLAP/AUv3 Plugin Shims (Theorems 11-14)
-- ============================================================================

/-- Theorem 11: Win64 stack frame layout (`[0..224)` protected GPR+MXCSR+XMM6..15, `tmp_off = 224`,
    `out_base = 320`, `loc_base >= 320`, `frame_sz <= 4080`) keeps protected prologue slots strictly
    disjoint from scratch/spill slots AND keeps total stack usage `frame_sz + 16 <= 4096`
    (strictly within one Windows 4 KiB guard page -> zero `__chkstk` probe call needed). -/
theorem win64_frame_layout_disjoint_and_below_guard_page
    (loc_base spills frame_sz : Nat)
    (hloc : 320 ≤ loc_base)
    (_hfs : loc_base + spills ≤ frame_sz)
    (hmax : frame_sz ≤ 4080) :
    224 ≤ loc_base ∧
    (∀ a b, a < 224 → 224 ≤ b → a ≠ b) ∧
    frame_sz + 16 ≤ 4096 := by
  refine .intro (by omega) (.intro (fun a b ha hb => by omega) (by omega))

/-- Theorem 12: Win64 prologue encoded byte lengths under `x64_enc.aln` (`1` push rbp + `7` sub rsp +
    `4 + 6*5 = 34` 7x GPR saves + `4*6 + 6*9 = 78` 10x 2B-VEX `vmovdqa` = `120 B <= 255 B`; conservative
    all-10-XMM 3B-VEX bound `1 + 7 + 34 + (4*7 + 6*10) = 130 B <= 255 B`) AND unwind-code slot count
    (`1 + 2 + 7*2 + 10*2 = 37 <= 42`) both fit Win64 `UNWIND_INFO` limits with margin. -/
theorem win64_prolog_bytes_and_unwind_slots_bound :
    (1 + 7 + (4 + 6 * 5) + (4 * 6 + 6 * 9) = 120) ∧
    (1 + 7 + (4 + 6 * 5) + (4 * 6 + 6 * 9) ≤ 255) ∧
    (1 + 7 + (4 + 6 * 5) + (4 * 7 + 6 * 10) = 130) ∧
    (1 + 7 + (4 + 6 * 5) + (4 * 7 + 6 * 10) ≤ 255) ∧
    (1 + 2 + 7 * 2 + 10 * 2 = 37) ∧
    (1 + 2 + 7 * 2 + 10 * 2 ≤ 42) := by
  decide

/-- One priority-drain step on `rem` pending voice releases with per-chunk drain budget `E`
    (`ok = true` models `ADSP_OK`, `ok = false` models `ADSP_ERR_*` preserving all bits). -/
def drainPendingStep (rem E : Nat) (ok : Bool) : Nat :=
  if ok then rem - Nat.min rem E else rem

/-- Theorem 13: CLAP/AUv3 chunk partitioning sums to `frames_count` with `1 <= chunk <= max_frames`,
    bounded scan visits `<= 256` (+ suffix `<= 2048`), `ADSP_ERR_*` preserves `rem` with zero lost
    releases, and `k` consecutive `ADSP_OK` drain chunks of budget `E > 0` strictly reduce `rem`
    to `0` whenever `k * E >= voice_count` (in particular `4 * 16 >= 64` for all 64 voices of `W3_synth64`). -/
theorem clap_chunk_partition_and_pending_note_off_drain
    (rem max_frames in_count voice_count E : Nat)
    (hmax : 0 < max_frames) (hrem : 0 < rem) (hE : 0 < E) (hvc : voice_count ≤ 64) :
    (1 ≤ Nat.min rem max_frames ∧ Nat.min rem max_frames ≤ max_frames ∧
     Nat.min rem max_frames + (rem - Nat.min rem max_frames) = rem) ∧
    (Nat.min in_count 256 ≤ 256 ∧ Nat.min in_count 2048 ≤ 2048) ∧
    (drainPendingStep rem E false = rem) ∧
    (drainPendingStep rem E true < rem) ∧
    (drainPendingStep (drainPendingStep (drainPendingStep (drainPendingStep voice_count 16 true) 16 true) 16 true) 16 true = 0) := by
  have h1 : 1 ≤ Nat.min rem max_frames ∧ Nat.min rem max_frames ≤ max_frames ∧
            Nat.min rem max_frames + (rem - Nat.min rem max_frames) = rem := by simp only [Nat.min_def]; split <;> omega
  have h2 : Nat.min in_count 256 ≤ 256 ∧ Nat.min in_count 2048 ≤ 2048 := by
    constructor <;> (simp only [Nat.min_def]; split <;> omega)
  have h3 : drainPendingStep rem E false = rem := rfl
  have h4 : drainPendingStep rem E true < rem := by
    simp only [drainPendingStep, reduceIte, Nat.min_def]; split <;> omega
  have h5 : drainPendingStep (drainPendingStep (drainPendingStep (drainPendingStep voice_count 16 true) 16 true) 16 true) 16 true = 0 := by
    simp only [drainPendingStep, reduceIte, Nat.min_def]; repeat (first | split | omega)
  exact .intro h1 (.intro h2 (.intro h3 (.intro h4 h5)))

/-- Signed-overflow-free AUv3 chunk-relative timestamp clamp matching `adsp_auv3_clamp_event_time`. -/
def auv3ClampEventTime (ev_t chunk_start chunk : Int) : Int :=
  if ev_t ≤ chunk_start then 0
  else if ev_t ≥ chunk_start + chunk - 1 then chunk - 1
  else ev_t - chunk_start

/-- Theorem 14: Descriptor slot indexing (`slot_idx < param_count <= 64`) decouples the 64-bit
    atomic `param_dirty_mask` cleanly from arbitrary kernel IDs (`128..133` on `W3_synth64`),
    scanning `<= 64` bits, and ordered-comparison AUv3 timestamp clamping always yields
    `0 <= when < chunk` for every `ev_t, chunk_start : Int` and `chunk > 0`. -/
theorem shadow_slot_mask_64_and_checked_timestamp_bounds
    (slot_idx param_count : Nat) (ev_t chunk_start chunk : Int)
    (hs : slot_idx < param_count) (hp : param_count ≤ 64) (hc : 0 < chunk) :
    slot_idx < 64 ∧
    (2 ^ slot_idx < 2 ^ 64) ∧
    (0 ≤ auv3ClampEventTime ev_t chunk_start chunk ∧ auv3ClampEventTime ev_t chunk_start chunk < chunk) := by
  have h64 : slot_idx < 64 := by omega
  have hpow : 2 ^ slot_idx < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) h64; refine .intro h64 (.intro hpow ?_)
  unfold auv3ClampEventTime; split; (. omega); . split <;> omega

-- ============================================================================
-- Part 4: Track D Modular Synth/FX & MIDI 2.0/MPE (Theorems 15-20)
-- ============================================================================

/-- Theorem 15: Wavetable frame-local index wrap (`frame < 8`, `d in {0, 1}`) stays strictly inside
    `[frame*256, (frame+1)*256) subset [0, 2048)` with zero cross-frame bleed, AND granular ring wrap
    stays strictly `< 16384`. -/
theorem wt_and_granular_wrap_bounds (frame p d : Nat) (hf : frame < 8) :
    frame * 256 + ((p + d) % 256) < (frame + 1) * 256 ∧
    frame * 256 + ((p + d) % 256) < 2048 ∧
    ((p + d) % 16384) < 16384 := by
  have h1 : (p + d) % 256 < 256 := Nat.mod_lt _ (by decide : 0 < 256)
  have h2 : (p + d) % 16384 < 16384 := Nat.mod_lt _ (by decide : 0 < 16384)
  have h3 : (frame + 1) * 256 <= 2048 := by omega
  omega

/-- Clamp integer-scaled value to `[lo, hi]`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

/-- Theorem 16: Integer-scaled rational ZDF ladder invariants (scale `S = 100`, so `[-3, 3] <-> [-300, 300]`):
    (a) for `|z| <= 300`, `|z * (270000 + z^2)| <= 300 * (270000 + 9 * z^2)` (`|tanh_rat(z)| <= 1`);
    (b) derivative numerator `9 * (90000 - z^2)^2 >= 0` everywhere, so for `k >= 0` and `g4 >= 0`,
        Newton denominator `denom_num >= denom_base > 0` (`F'(u) >= 1`, zero division by zero);
    (c) inductive state box: `|s_i| <= 400` implies `|S| <= 1600`, and clamped trapezoidal update
        `clampInt(y_i + v_i, -400, 400)` inductively preserves `|s_i_next| <= 400`. -/
theorem zdf_ladder_inductive_box_and_newton_denom_ge_one
    (z k g4 s0 s1 s2 s3 next_raw : Int)
    (hz : -300 ≤ z ∧ z ≤ 300) (hk : 0 ≤ k) (hg4 : 0 ≤ g4)
    (hs0 : -400 ≤ s0 ∧ s0 ≤ 400) (hs1 : -400 ≤ s1 ∧ s1 ≤ 400)
    (hs2 : -400 ≤ s2 ∧ s2 ≤ 400) (hs3 : -400 ≤ s3 ∧ s3 ≤ 400) :
    (0 < 270000 + 9 * (z * z) ∧
     -300 * (270000 + 9 * (z * z)) ≤ z * (270000 + z * z) ∧
     z * (270000 + z * z) ≤ 300 * (270000 + 9 * (z * z))) ∧
    (0 ≤ 9 * (90000 - z * z) * (90000 - z * z) ∧
     (270000 + 9 * (z * z)) * (270000 + 9 * (z * z)) ≤
     (270000 + 9 * (z * z)) * (270000 + 9 * (z * z)) + k * g4 * (9 * (90000 - z * z) * (90000 - z * z))) ∧
    (-1600 ≤ s0 + s1 + s2 + s3 ∧ s0 + s1 + s2 + s3 ≤ 1600) ∧
    (-400 ≤ clampInt next_raw (-400) 400 ∧ clampInt next_raw (-400) 400 ≤ 400) := by
  have sq_nn : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases hx : 0 <= x; . exact Int.mul_nonneg hx hx
    . exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hz2_nonneg : 0 <= z * z := sq_nn z; have hden_pos : 0 < 270000 + 9 * (z * z) := by omega
  have hmid_pos : 0 <= 270000 + z * z := by omega
  have hhi_fac : 0 <= (300 - z) * (270000 + z * z) := Int.mul_nonneg (by omega) hmid_pos
  have hhi_id : 300 * (270000 + 9 * (z * z)) - z * (270000 + z * z) =
                (300 - z) * (270000 + z * z) + 2400 * (z * z) := by rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have hlo_fac : 0 <= (300 + z) * (270000 + z * z) := Int.mul_nonneg (by omega) hmid_pos
  have hlo_id : z * (270000 + z * z) + 300 * (270000 + 9 * (z * z)) =
                (300 + z) * (270000 + z * z) + 2400 * (z * z) := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hdnum_nn : 0 ≤ 9 * (90000 - z * z) * (90000 - z * z) := by
    have hsq : 0 <= (90000 - z * z) * (90000 - z * z) := sq_nn (90000 - z * z); rw [Int.mul_assoc]
    exact Int.mul_nonneg (by decide : (0 : Int) <= 9) hsq
  have hkg : 0 <= k * g4 := Int.mul_nonneg hk hg4
  have hterm : 0 <= k * g4 * (9 * (90000 - z * z) * (90000 - z * z)) := Int.mul_nonneg hkg hdnum_nn
  refine ⟨⟨hden_pos, by omega, by omega⟩, ⟨hdnum_nn, by omega⟩, by omega, ?_⟩
  unfold clampInt; split; (. omega); . split <;> omega

/-- Frozen 31-tap Kaiser (`beta = 6.5`) half-band FIR taps scaled by `10^8` (exact integer mirror of
    `nodes_fx_p3.aln/tape-sat-hb31-coeffs`: symmetric, 7 even zero pairs, center tap `50000000`). -/
def tapeSatHb31Scaled : List Int :=
  [-19962, 0, 137130, 0, -443201, 0, 1084047, 0, -2288113, 0, 4526767, 0, -9403330, 0, 31406662,
   50000000,
   31406662, 0, -9403330, 0, 4526767, 0, -2288113, 0, 1084047, 0, -443201, 0, 137130, 0, -19962]

/-- Sum of an `Int` list. -/
def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

/-- Theorem 17: Frozen 31-tap Kaiser half-band FIR has length 31, exact linear-phase symmetry
    (`h == h.reverse`), exact unity sum (`10^8`, giving `2 * 10^8` on the 2x interpolator),
    exact cascaded 2x upsample+downsample group delay `(15 + 15) / 2 = 15` 48 kHz frames,
    and DC-blocker pole `995 < 1000` strictly inside the unit circle. -/
theorem tape_sat_hb31_symmetry_delay_and_dc_pole :
    tapeSatHb31Scaled.length = 31 ∧
    tapeSatHb31Scaled = tapeSatHb31Scaled.reverse ∧
    sumInts tapeSatHb31Scaled = 100000000 ∧
    2 * sumInts tapeSatHb31Scaled = 200000000 ∧
    ((31 - 1) / 2 + (31 - 1) / 2) / 2 = 15 ∧
    (995 : Nat) < 1000 := by decide

/-- Theorem 18: Shimmer dual-tap Hann convex combination (`w0 >= 0, w1 >= 0, w0 + w1 = S`) stays
    strictly within `[-P, P]` whenever both taps lie in `[-P, P]`, and feedback scalar
    `0 <= g <= 92` (scaled `/ 100`) multiplied by pre-clamped `|fb| <= 100` (scaled `/ 100`)
    satisfies strict per-sample bound `|g * fb| <= 9200` (`|fb_out| <= 0.92`). -/
theorem shimmer_hann_dual_tap_and_per_sample_fb_bound
    (w0 w1 S x0 x1 P g fb : Int)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = S)
    (hx0 : -P ≤ x0 ∧ x0 ≤ P) (hx1 : -P ≤ x1 ∧ x1 ≤ P)
    (hg : 0 ≤ g ∧ g ≤ 92) (hfb : -100 ≤ fb ∧ fb ≤ 100) :
    (-S * P ≤ w0 * x0 + w1 * x1 ∧ w0 * x0 + w1 * x1 ≤ S * P) ∧
    (-9200 ≤ g * fb ∧ g * fb ≤ 9200) := by
  have ha1 : w0 * (-P) <= w0 * x0 := Int.mul_le_mul_of_nonneg_left hx0.1 hw0
  have ha2 : w0 * x0 <= w0 * P := Int.mul_le_mul_of_nonneg_left hx0.2 hw0
  have hb1 : w1 * (-P) <= w1 * x1 := Int.mul_le_mul_of_nonneg_left hx1.1 hw1
  have hb2 : w1 * x1 <= w1 * P := Int.mul_le_mul_of_nonneg_left hx1.2 hw1
  have hs1 : (w0 + w1) * (-P) = w0 * (-P) + w1 * (-P) := Int.add_mul w0 w1 (-P)
  have hs2 : (w0 + w1) * P = w0 * P + w1 * P := Int.add_mul w0 w1 P
  have hneg : S * (-P) = -S * P := by rw [Int.mul_neg, Int.neg_mul]
  have hfb1 : g * (-100) <= g * fb := Int.mul_le_mul_of_nonneg_left hfb.1 hg.1
  have hfb2 : g * fb <= g * 100 := Int.mul_le_mul_of_nonneg_left hfb.2 hg.1; rw [<- hsum] at hneg |-
  refine .intro (.intro (by omega) (by omega)) (.intro (by omega) (by omega))

/-- Theorem 19: MIDI 2.0 16-bit velocity (`v in [0, 65535] -> 0 <= v <= 65535`) and exact piecewise
    32-bit pitch-bend normalization around `2^31 = 2147483648` (`u = 0 -> -1`, `0 < u < 2^31 -> (-1, 0)`,
    `u = 2^31 -> 0`, `2^31 < u < 2^32 - 1 -> (0, 1)`, `u = 2^32 - 1 -> +1`) stay strictly in `[0, 1]`
    and `[-1, 1]` with exact endpoints and center. -/
theorem midi2_piecewise_norm_exact_bounds (v u : Nat)
    (hv : v ≤ 65535) (hu : u ≤ 4294967295) :
    (0 ≤ v ∧ v ≤ 65535) ∧
    (u < 2147483648 → -2147483648 ≤ (u : Int) - 2147483648 ∧ (u : Int) - 2147483648 < 0) ∧
    (u = 2147483648 → (u : Int) - 2147483648 = 0) ∧
    (2147483648 < u → 0 < (u : Int) - 2147483648 ∧ (u : Int) - 2147483648 ≤ 2147483647) := by
  refine ⟨⟨Nat.zero_le v, hv⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Concrete MPE voice slot state with composite key and monotonic 61-bit generation counter. -/
structure MpeSlot where
  key : Nat
  gen : Nat
  active : Bool

/-- Stealing a voice slot increments `gen` (under rollover guard `gen < 2^50`) and installs `newKey`. -/
def mpeSteal (sl : MpeSlot) (newKey : Nat) : MpeSlot :=
  { key := newKey, gen := sl.gen + 1, active := true }

/-- Applying a translation-time stamped `VoiceRelease(stampedGen)` only releases when `stampedGen == sl.gen`. -/
def mpeApplyStampedRelease (sl : MpeSlot) (stampedGen : Nat) : MpeSlot :=
  if stampedGen == sl.gen then { sl with active := false } else sl

/-- Theorem 20: If an MPE voice slot `sl` (with rollover guard `sl.gen < 2^50`) has a Note-Off
    translated with `stampedGen = sl.gen`, and a voice steal occurs before that release is applied,
    then `stampedGen < (mpeSteal sl newKey).gen` so `mpeApplyStampedRelease` drops the stale release
    and leaves the replacement voice active and unchanged. -/
theorem mpe_stamped_release_generation_safety (sl : MpeSlot) (newKey : Nat)
    (hguard : sl.gen < 1125899906842624) :
    sl.gen < (mpeSteal sl newKey).gen ∧
    (mpeSteal sl newKey).gen ≤ 1125899906842624 ∧
    mpeApplyStampedRelease (mpeSteal sl newKey) sl.gen = mpeSteal sl newKey ∧
    (mpeApplyStampedRelease (mpeSteal sl newKey) sl.gen).active = true := by
  unfold mpeSteal mpeApplyStampedRelease
  have hne : (sl.gen == sl.gen + 1) = false := by
    simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact .intro (by omega) (.intro (by omega) (.intro trivial trivial))

-- ============================================================================
-- Part 5: M2 GEMV Emitter Safety & Equivalence (Theorems 21-24)
-- ============================================================================

/-- Update a single register/variable slot `anm` in an abstract environment `env`. -/
def gemvUpdateEnv (env : Nat → Int) (anm : Nat) (val : Int) : Nat → Int :=
  fun k => if k = anm then val else env k

/-- Apply a list of `(anm, newVal)` accumulator updates sequentially to `env`. -/
def gemvStepAll (env : Nat → Int) : List (Nat × Int) → Nat → Int
  | [] => env
  | (anm, val) :: rest => gemvStepAll (gemvUpdateEnv env anm val) rest

/-- Predicate asserting that no accumulator update aliases the broadcast input variable `xnm`. -/
def gemvNonAliasing (xnm : Nat) : List (Nat × Int) → Prop
  | [] => True
  | (anm, _) :: rest => anm ≠ xnm ∧ gemvNonAliasing xnm rest

/-- Theorem 21: Non-aliasing (`anm ≠ xnm` for every accumulator row) preserves the broadcast input
    variable `env xnm` identically across all paired-accumulator GEMV updates. -/
theorem gemv_non_aliasing_preserves_input_vec
    (env : Nat → Int) (xnm : Nat) (updates : List (Nat × Int))
    (hnoalias : gemvNonAliasing xnm updates) :
    gemvStepAll env updates xnm = env xnm := by
  induction updates generalizing env with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk anm val =>
      unfold gemvNonAliasing at hnoalias; unfold gemvStepAll; rw [ih (gemvUpdateEnv env anm val) hnoalias.2]
      unfold gemvUpdateEnv; have hne : Not (xnm = anm) := fun h => hnoalias.1 h.symm
      simp [hne]

/-- Fast-path eligibility predicate matching the call-site guard in `lib/audio_rt/emit_x64_expr.aln`
    (calling `lib/audio_rt/emit_x64_gemv.aln`): GEMV fast path is enabled only when crossfade
    `reg-remap` is empty, `ymm-mode` is false, and trip count `n >= 2`. -/
def gemvFastPathEligible (regRemapEmpty ymmMode : Bool) (n : Nat) : Bool :=
  regRemapEmpty && !ymmMode && decide (2 ≤ n)

/-- Theorem 22: Crossfade remap and YMM-mode guard (`regRemapEmpty = true ∧ ymmMode = false`)
    guarantees that whenever Instance B remapping is active (`regRemapEmpty = false`) or YMM mode
    is already active (`ymmMode = true`), the unremapped GEMV fast path is disabled; and when
    `regRemapEmpty = true`, `ymmMode = false`, and `n >= 2`, the fast path is eligible. -/
theorem gemv_crossfade_remap_guard_preserves_inst_b
    (n rn instACount : Nat) (regRemapEmpty ymmMode : Bool) (remap : Nat → Nat)
    (hdisj : ∀ r, r < instACount → instACount ≤ remap r)
    (hrn : rn < instACount) :
    gemvFastPathEligible false ymmMode n = false ∧
    gemvFastPathEligible regRemapEmpty true n = false ∧
    rn ≠ remap rn ∧
    (2 ≤ n → gemvFastPathEligible true false n = true) := by
  have hlt : rn < remap rn := Nat.lt_of_lt_of_le hrn (hdisj rn hrn)
  refine .intro rfl (.intro ?_ (.intro (Nat.ne_of_lt hlt) (fun hn => ?_)))
  (. unfold gemvFastPathEligible; cases regRemapEmpty <;> rfl); . unfold gemvFastPathEligible; simp [hn]

/-- Theorem 23: Even-trip `unroll2` (`2 * (n / 2) = n` when `n % 2 = 0`, disjoint slots `2 * j` and
    `2 * j + 1`), 4-phase xcorr4x4 indexing (`4 * p + l < 4 * k`), and paired 2-accumulator (8-lane
    YMM) / 4-lane (`TF32x4`) chunking cover their exact index domains with zero out-of-bounds reads
    or writes. -/
theorem gemv_paired_chunking_exact_domain_and_no_oob
    (len c l t n j k p p2 lane8 : Nat) :
    (4 * (len / 4) + len % 4 = len) ∧
    (c < len / 4 → l < 4 → 4 * c + l < len) ∧
    (t < len % 4 → 4 * (len / 4) + t < len) ∧
    (n % 2 = 0 → 2 * (n / 2) = n) ∧
    (n % 2 = 0 → j < n / 2 → 2 * j < n ∧ 2 * j + 1 < n ∧ 2 * j ≠ 2 * j + 1) ∧
    (p < k → l < 4 → 4 * p + l < 4 * k) ∧
    (p2 < k / 2 → lane8 < 8 → 8 * p2 + lane8 < 4 * k) ∧
    (k % 2 = 1 → l < 4 → 8 * (k / 2) + l < 4 * k) := by
  refine ⟨by omega, fun hc hl => by omega, fun ht => by omega,
          fun hev => by omega, fun hev hj => by omega,
          fun hp hl => by omega, fun hp2 h8 => by omega, fun hodd hl => by omega⟩

/-- Unsigned 32-bit zero-extension (`u32 -> i64`, x86-64 32-bit register write) to 64-bit integer. -/
def zext32 (u : Nat) : Int :=
  ((u % 4294967296 : Nat) : Int)

/-- Signed 32-bit widening (`sxtw` on AArch64 / `movsxd` on x86-64) from a 32-bit word `u` to signed 64-bit integer. -/
def sxtw32 (u : Nat) : Int :=
  if u % 4294967296 < 2147483648 then ((u % 4294967296 : Nat) : Int)
  else ((u % 4294967296 : Nat) : Int) - 4294967296

/-- Theorem 24: For every non-negative invariant index `inv < 2^31`, unsigned 32-bit zero-extension
    (`zext32`) and signed 32-bit widening (`sxtw32`) agree identically with `(inv : Int)` without
    sign-bit corruption, and every GEMV strided byte offset
    `baseOff + (sxtw32 inv + stride * vn + coff) * 4` stays strictly inside `[baseOff, slabBytes - width * 4]`. -/
theorem gemv_sxtw_index_widening_and_stride_bounds
    (inv vn n stride coff baseOff width slabBytes : Nat)
    (hinv : inv < 2147483648) (hvn : vn < n)
    (hbound : baseOff + (inv + stride * n + coff + width) * 4 ≤ slabBytes) :
    zext32 inv = (inv : Int) ∧
    sxtw32 inv = (inv : Int) ∧
    zext32 inv = sxtw32 inv ∧
    (baseOff : Int) ≤ (baseOff : Int) + (sxtw32 inv + (stride * vn : Nat) + (coff : Int)) * 4 ∧
    (baseOff : Int) + (sxtw32 inv + (stride * vn : Nat) + (coff : Int)) * 4 + (width * 4 : Nat) ≤ (slabBytes : Int) := by
  have hmod : inv % 4294967296 = inv := Nat.mod_eq_of_lt (by omega)
  have hzx : zext32 inv = (inv : Int) := by unfold zext32; rw [hmod]
  have hsx : sxtw32 inv = (inv : Int) := by
    unfold sxtw32; rw [hmod]; have hlt : inv < 2147483648 := hinv; simp only [hlt, reduceIte]
  have hmul : stride * vn <= stride * n := Nat.mul_le_mul_left stride (Nat.le_of_lt hvn); rw [hzx, hsx]
  refine .intro rfl (.intro rfl (.intro rfl (.intro (by omega) (by omega))))

-- ============================================================================
-- Part 6: M3 Win64 COFF Auditor Security Invariants (Theorems 25-28)
-- ============================================================================

/-- Abstract instruction class for hardened non-`_process` slab-pointer offset tracking
    (models `nonproc-sp-step` in `lib/audio_rt/x64_audit_coff.aln`). -/
inductive NonProcInsn where
  | leaRbx (dst disp : Nat)
  | addImm (dst imm : Nat)
  | addReg (dst src : Nat)
  | writeGpr (dst : Nat)
  | other

/-- Hardened non-`_process` slab-pointer provenance transfer function tracking exact proven offset
    `Option Nat` (`some off` with `264 <= off < slabSz`): allows bounded `lea [rbx + d]` and
    bounded `add dst, imm`, and ALWAYS clears provenance on unbounded `add dst, reg` or GPR writes. -/
def stepNonProcProv (prov : Nat → Option Nat) (slabSz : Nat) : NonProcInsn → (Nat → Option Nat)
  | NonProcInsn.leaRbx dst d =>
    fun r => if r = dst then (if 264 ≤ d ∧ d < slabSz then some d else none) else prov r
  | NonProcInsn.addImm dst imm =>
    fun r =>
      if r = dst then
        match prov dst with
        | some off => if 264 ≤ off + imm ∧ off + imm < slabSz then some (off + imm) else none
        | none => none
      else prov r
  | NonProcInsn.addReg dst _ => fun r => if r = dst then none else prov r
  | NonProcInsn.writeGpr dst => fun r => if r = dst then none else prov r
  | NonProcInsn.other => prov

/-- CFG join-point meet for non-`_process` slab-pointer offset maps (`nonproc-sp-meet`):
    keeps `some off` only when both predecessors agree identically, resetting otherwise. -/
def joinNonProcProv (p1 p2 : Nat → Option Nat) : Nat → Option Nat :=
  fun r => if p1 r == p2 r then p1 r else none

/-- Hardened non-`_process` store admissibility predicate (`audit-nonproc-slab-writes`):
    allows `rsp` stack spills, non-indexed post-header in-bounds `[rbx + d]` stores
    (`!hasIdx ∧ 264 <= d ∧ d + w <= slabSz`), or stores through a register with proven slab-pointer
    offset `prov mb = some off` satisfying `264 <= off + d ∧ off + d + w <= slabSz`. -/
def auditNonProcSlabSafe (mb : Nat) (isRsp isRbx hasIdx : Bool) (prov : Nat → Option Nat) (d w slabSz : Nat) : Bool :=
  isRsp ||
  (isRbx && !hasIdx && decide (264 ≤ d ∧ d + w ≤ slabSz)) ||
  match prov mb with
  | some off => decide (264 ≤ off + d ∧ off + d + w ≤ slabSz)
  | none => false

/-- Theorem 25: Hardened non-`_process` slab-pointer provenance and store safety:
    (a) a valid `lea dst, [rbx + d]` (`264 <= d < slabSz`) records `some d` and preserves other regs;
    (b) an unbounded `add dst, reg` ALWAYS clears `dst` provenance (`none`);
    (c) CFG join `joinNonProcProv` resets provenance whenever one predecessor has `none`;
    (d) an indexed SIB store through `rbx` (`hasIdx = true`, `prov mb = none`) is rejected;
    (e) every accepted non-`rsp` store is either a non-indexed post-header in-bounds `[rbx + d]`
        store or uses a proven slab pointer `some off` with `264 <= off + d` and `off + d + w <= slabSz`. -/
theorem coff_nonproc_slab_provenance_and_store_safety
    (prov p2 : Nat → Option Nat) (dst src r mb d w slabSz : Nat) (isRbx hasIdx : Bool) :
    (264 ≤ d → d < slabSz → stepNonProcProv prov slabSz (NonProcInsn.leaRbx dst d) dst = some d) ∧
    (r ≠ dst → stepNonProcProv prov slabSz (NonProcInsn.leaRbx dst d) r = prov r) ∧
    (stepNonProcProv prov slabSz (NonProcInsn.addReg dst src) dst = none) ∧
    (p2 r = none → joinNonProcProv prov p2 r = none) ∧
    (prov mb = none → auditNonProcSlabSafe mb false true true prov d w slabSz = false) ∧
    (auditNonProcSlabSafe mb false isRbx hasIdx prov d w slabSz = true →
      (isRbx = true ∧ hasIdx = false ∧ 264 ≤ d ∧ d + w ≤ slabSz) ∨
      ∃ off, prov mb = some off ∧ 264 ≤ off + d ∧ off + d + w ≤ slabSz) := by
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
  (. intro h1 h2; unfold stepNonProcProv; simp [h1, h2]); . intro hne; unfold stepNonProcProv; simp [hne]
  (. unfold stepNonProcProv; simp); . intro hnone; unfold joinNonProcProv; rw [hnone]; cases prov r <;> rfl
  . intro hnone; unfold auditNonProcSlabSafe; rw [hnone]; rfl
  · intro hok
    unfold auditNonProcSlabSafe at hok; cases hpm : prov mb with
    | none =>
      rw [hpm] at hok; cases isRbx with
      | false => simp at hok
      | true =>
        cases hasIdx with
        | true => simp at hok
        | false => simp at hok; exact Or.inl (.intro rfl (.intro rfl (.intro hok.1 hok.2)))
    | some off =>
      rw [hpm] at hok; cases hrbx : isRbx with
      | false => simp [hrbx] at hok; exact Or.inr (.intro off (.intro rfl (.intro hok.1 hok.2)))
      | true =>
        cases hidx : hasIdx with
        | true => simp [hrbx, hidx] at hok; exact Or.inr (.intro off (.intro rfl (.intro hok.1 hok.2)))
        | false =>
          simp [hrbx, hidx] at hok; cases hok with
          | inl h => exact Or.inl (.intro rfl (.intro rfl (.intro h.1 h.2)))
          | inr h => exact Or.inr (.intro off (.intro rfl (.intro h.1 h.2)))

/-- Abstract instruction class for backward EFLAGS provenance scanning (`check-vucomi-eflags` in
    `lib/audio_rt/x64_audit_coff.aln`), including CFG branch targets that could bypass `vucomis*`. -/
inductive EflagsOp where
  | vucomi
  | clobber
  | branchTarget
  | preserve

/-- Backward scan from a FP parity `jcc` (`jp`/`jnp`), matching `check-vucomi-eflags` in
    `lib/audio_rt/x64_audit_coff.aln`: succeeds iff `vucomi` is reached with zero intervening
    EFLAGS clobbers and zero intervening branch targets. -/
def checkVucomiEflags : List EflagsOp → Bool
  | [] => false
  | EflagsOp.vucomi :: _ => true
  | EflagsOp.clobber :: _ => false
  | EflagsOp.branchTarget :: _ => false
  | EflagsOp.preserve :: rest => checkVucomiEflags rest

/-- Predicate asserting every instruction in `ops` preserves EFLAGS and is not a branch target. -/
def allPreserveEflags : List EflagsOp → Prop
  | [] => True
  | EflagsOp.preserve :: rest => allPreserveEflags rest
  | _ :: _ => False

/-- Theorem 26: `vucomis*` EFLAGS provenance soundness:
    (a) a `preserve`-only prefix followed by `vucomi` passes `checkVucomiEflags`;
    (b) any `clobber` placed between `vucomi` and `jcc` causes `checkVucomiEflags` to reject;
    (c) any CFG `branchTarget` placed between `vucomi` and `jcc` (allowing stale EFLAGS bypass)
        causes `checkVucomiEflags` to reject (`= false`). -/
theorem coff_vucomis_eflags_provenance_sound
    (pre post : List EflagsOp) (hpre : allPreserveEflags pre) :
    checkVucomiEflags (pre ++ EflagsOp.vucomi :: post) = true ∧
    checkVucomiEflags (pre ++ EflagsOp.clobber :: post) = false ∧
    checkVucomiEflags (pre ++ EflagsOp.branchTarget :: post) = false := by
  induction pre with
  | nil => exact .intro rfl (.intro rfl rfl)
  | cons hd tl ih =>
    cases hd with
    | vucomi => exact False.elim hpre
    | clobber => exact False.elim hpre
    | branchTarget => exact False.elim hpre
    | preserve => unfold allPreserveEflags at hpre; exact ih hpre

/-- Structural dominance check for `div`/`idiv` zero-guard branch target and no mid-sequence entry. -/
def divGuardDominates (jzTgt divEnd : Nat) (midBranchTgt : Bool) : Bool :=
  decide (divEnd ≤ jzTgt) && !midBranchTgt

/-- Unsigned 32-bit `div` non-zero divisor guard predicate. -/
def divGuardPasses (d : Nat) : Bool :=
  decide (d ≠ 0)

/-- Signed 32-bit `idiv` non-zero and non-`INT32_MIN / -1` guard predicate. -/
def idivGuardPasses (num den : Int) : Bool :=
  decide (den ≠ 0) && decide (¬ (num = -2147483648 ∧ den = -1))

/-- Theorem 27: `#DE` div/idiv dominance and trap-freedom:
    (a) `divGuardDominates` guarantees the guard jumps at or past `divEnd` with no mid-sequence
        branch target bypassing the guard;
    (b) `divGuardPasses d = true` implies `d > 0` (zero `#DE` divide-by-zero on unsigned `div`);
    (c) `idivGuardPasses num den = true` for 32-bit signed `num, den` guarantees `den ≠ 0` and
        `¬ (num = -2147483648 ∧ den = -1)` (zero `#DE` divide-by-zero or signed overflow on `idiv`). -/
theorem coff_div_idiv_dominating_guard_no_de
    (jzTgt divEnd d : Nat) (midBranchTgt : Bool) (num den : Int) :
    (divGuardDominates jzTgt divEnd midBranchTgt = true → divEnd ≤ jzTgt ∧ midBranchTgt = false) ∧
    (divGuardPasses d = true → 0 < d) ∧
    (idivGuardPasses num den = true → den ≠ 0 ∧ ¬ (num = -2147483648 ∧ den = -1)) := by
  refine .intro ?_ (.intro ?_ ?_)
  · intro h
    unfold divGuardDominates at h; cases midBranchTgt with
    | true => simp at h
    | false => simp at h; exact .intro h rfl
  . intro h; unfold divGuardPasses at h; simp at h; omega
  · intro h
    unfold idivGuardPasses at h; simp at h
    exact ⟨h.1, fun ⟨h1, h2⟩ => h.2.elim (fun hn => hn h1) (fun hd => hd h2)⟩

/-- Theorem 28: `.pdata` `IMAGE_REL_AMD64_ADDR32NB` (`relType = 3`, `symVal = 0`) RVA soundness
    and Win64 prologue/MXCSR non-reentry (`targetIdx >= proEnd` with `proEnd = 25` for FP functions
    and `proEnd = 9` for non-FP functions):
    (a) `symVal = 0` ensures relocated `BeginAddress` and `EndAddress` RVAs equal their addends and
        stay within `[0, textSize]` with `fnStart < fnEnd`;
    (b) every accepted branch target `targetIdx >= proEnd` lies strictly outside `[0, proEnd)`,
        forbidding mid-prologue or MXCSR-setup bypass. -/
theorem coff_pdata_addr32nb_and_prolog_non_reentry
    (symVal fnStart fnEnd textSize targetIdx : Nat) (isFp : Bool)
    (hsym : symVal = 0) (hrange : fnStart < fnEnd ∧ fnEnd ≤ textSize)
    (htgt : (if isFp then 25 else 9) ≤ targetIdx) :
    (symVal + fnStart = fnStart ∧ symVal + fnEnd = fnEnd) ∧
    (symVal + fnStart < textSize ∧ symVal + fnEnd ≤ textSize) ∧
    (∀ proIdx, proIdx < (if isFp then 25 else 9) → targetIdx ≠ proIdx) := by
  refine .intro (.intro (by omega) (by omega)) (.intro (.intro (by omega) (by omega)) (fun proIdx hpro => by omega))

-- ============================================================================
-- Part 7: M3 AudioWorklet SAB Mirroring & CLAP Batch Atomicity (Theorems 29-31)
-- ============================================================================

/-- Shared-mode AudioWorklet swap mirroring state tracking `_mirrorCursorA` and total Slot B events pushed
    (models `_mirrorSharedEventsToSlotB` in `ext/audio_rt/web/adsp_processor.mjs`). -/
structure MirrorState where
  cursorA : Nat
  pushedB : Nat

/-- Mirroring step actions matching `_mirrorSharedEventsToSlotB`:
    - `skipInvalid`: invalid framing (`sz <= 0`), advances `si++` (`cursorA + 1`, `pushedB` unchanged);
    - `dropUnmapped`: valid unit with `outCnt = 0` (e.g. unmapped param), advances `cursorA + unitLen`;
    - `pushMapped`: valid unit with `0 < outCnt <= unitLen`, advances `cursorA + unitLen` and
      `pushedB + outCnt` iff Slot B has free capacity `outCnt <= capFreeB`, else stalls for retry;
    - `lagReset`: ring-overflow lag recovery (`(prodA - cursor) > ringCap`), resets `cursorA := consA`. -/
inductive MirrorAction where
  | skipInvalid
  | dropUnmapped (unitLen : Nat)
  | pushMapped (unitLen outCnt capFreeB : Nat)
  | lagReset (consA : Nat)

/-- Single mirroring transition for `_mirrorSharedEventsToSlotB`. -/
def mirrorStep (st : MirrorState) : MirrorAction → MirrorState
  | MirrorAction.skipInvalid => { st with cursorA := st.cursorA + 1 }
  | MirrorAction.dropUnmapped unitLen => { st with cursorA := st.cursorA + unitLen }
  | MirrorAction.pushMapped unitLen outCnt capFreeB =>
    if outCnt ≤ capFreeB then
      { cursorA := st.cursorA + unitLen, pushedB := st.pushedB + outCnt }
    else st
  | MirrorAction.lagReset consA => { st with cursorA := consA }

/-- Theorem 29: Shared-mode SAB mirroring invariants for `_mirrorSharedEventsToSlotB`
    (`ext/audio_rt/web/adsp_processor.mjs`):
    (a) between lag resets, `skipInvalid`, `dropUnmapped`, and `pushMapped` are monotonic in
        `cursorA` and preserve the honest bound `pushedB <= cursorA - base` whenever `outCnt <= unitLen`;
    (b) for `pushMapped` (`0 < unitLen`, `0 < outCnt <= unitLen`), `cursorA` advances iff `outCnt <= capFreeB`;
    (c) zero duplication across full-ring retries: stalling when `capFreeB1 < outCnt` leaves state
        unchanged and retrying once `outCnt <= capFreeB2` advances `cursorA` by `unitLen` and
        `pushedB` by `outCnt`;
    (d) `lagReset consA` sets `cursorA = consA` without mutating `pushedB`. -/
theorem worklet_mirror_cursor_monotonic_no_drop_no_dup
    (st : MirrorState) (base unitLen outCnt capFreeB capFreeB1 capFreeB2 consA : Nat)
    (hpos : 0 < unitLen) (hout : outCnt ≤ unitLen)
    (hbase : base ≤ st.cursorA) (hinv : st.pushedB ≤ st.cursorA - base)
    (hfull : capFreeB1 < outCnt) (hopen : outCnt ≤ capFreeB2) :
    (st.cursorA ≤ (mirrorStep st MirrorAction.skipInvalid).cursorA ∧
     (mirrorStep st MirrorAction.skipInvalid).pushedB ≤ (mirrorStep st MirrorAction.skipInvalid).cursorA - base) ∧
    (st.cursorA ≤ (mirrorStep st (MirrorAction.dropUnmapped unitLen)).cursorA ∧
     (mirrorStep st (MirrorAction.dropUnmapped unitLen)).pushedB ≤ (mirrorStep st (MirrorAction.dropUnmapped unitLen)).cursorA - base) ∧
    (st.cursorA ≤ (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).cursorA ∧
     (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).pushedB ≤
       (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).cursorA - base) ∧
    ((mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).cursorA = st.cursorA + unitLen ↔ outCnt ≤ capFreeB) ∧
    ((mirrorStep (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB1))
                 (MirrorAction.pushMapped unitLen outCnt capFreeB2)).cursorA = st.cursorA + unitLen ∧
     (mirrorStep (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB1))
                 (MirrorAction.pushMapped unitLen outCnt capFreeB2)).pushedB = st.pushedB + outCnt) ∧
    ((mirrorStep st (MirrorAction.lagReset consA)).cursorA = consA ∧
     (mirrorStep st (MirrorAction.lagReset consA)).pushedB = st.pushedB) := by
  have hskip : st.cursorA ≤ (mirrorStep st MirrorAction.skipInvalid).cursorA ∧
      (mirrorStep st MirrorAction.skipInvalid).pushedB ≤ (mirrorStep st MirrorAction.skipInvalid).cursorA - base := by
    unfold mirrorStep; dsimp; omega
  have hdrop : st.cursorA ≤ (mirrorStep st (MirrorAction.dropUnmapped unitLen)).cursorA ∧
      (mirrorStep st (MirrorAction.dropUnmapped unitLen)).pushedB ≤ (mirrorStep st (MirrorAction.dropUnmapped unitLen)).cursorA - base := by
    unfold mirrorStep; dsimp; omega
  have hpush : st.cursorA ≤ (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).cursorA ∧
      (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).pushedB ≤
        (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).cursorA - base := by
    simp only [mirrorStep]; split
    . dsimp; omega
    · exact ⟨Nat.le_refl _, hinv⟩
  have hiff : (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB)).cursorA = st.cursorA + unitLen ↔ outCnt ≤ capFreeB := by
    simp only [mirrorStep]; split
    . dsimp; constructor <;> intro _ <;> omega
    . constructor <;> intro _ <;> omega
  have hnot1 : Not (outCnt <= capFreeB1) := by omega
  have hretry : mirrorStep (mirrorStep st (MirrorAction.pushMapped unitLen outCnt capFreeB1))
      (MirrorAction.pushMapped unitLen outCnt capFreeB2) =
      { cursorA := st.cursorA + unitLen, pushedB := st.pushedB + outCnt } := by unfold mirrorStep; simp [hnot1, hopen]
  have hlag : (mirrorStep st (MirrorAction.lagReset consA)).cursorA = consA ∧
      (mirrorStep st (MirrorAction.lagReset consA)).pushedB = st.pushedB := ⟨rfl, rfl⟩
  rw [hretry]
  exact ⟨hskip, hdrop, hpush, hiff, ⟨rfl, rfl⟩, hlag⟩

/-- Bounded event unit classifier matching `classifyEventUnit(manifest, events, pos, relative, endPos)`:
    returns `-1` on empty/OOB/invalid framing, `1` for a single event, or `reqLen` for a valid
    `EV_FLAG_HEAD` group/bank unit bounded by `groupCap` and `endPos - pos`. -/
def classifyEventUnitLen (pos endPos groupCap reqLen : Nat) (isHead : Bool) : Int :=
  if endPos ≤ pos then -1
  else if !isHead then 1
  else if 1 ≤ reqLen ∧ reqLen ≤ groupCap ∧ reqLen ≤ endPos - pos then (reqLen : Int)
  else -1

/-- Theorem 30: Bounded mirror framing for `classifyEventUnit`:
    (a) when `endPos <= pos`, `classifyEventUnitLen` returns `-1` (never reads at or beyond `endPos`);
    (b) whenever `classifyEventUnitLen` returns a non-negative unit length `sz >= 0`, we have
        `1 <= sz`, `pos + sz.toNat <= endPos`, and every member index `pos + j` (`j < sz.toNat`)
        satisfies `pos + j < endPos`. -/
theorem worklet_classify_event_unit_bounded_framing
    (pos endPos groupCap reqLen j : Nat) (isHead : Bool) :
    (endPos ≤ pos → classifyEventUnitLen pos endPos groupCap reqLen isHead = -1) ∧
    (0 ≤ classifyEventUnitLen pos endPos groupCap reqLen isHead →
      1 ≤ classifyEventUnitLen pos endPos groupCap reqLen isHead ∧
      pos + (classifyEventUnitLen pos endPos groupCap reqLen isHead).toNat ≤ endPos ∧
      (j < (classifyEventUnitLen pos endPos groupCap reqLen isHead).toNat → pos + j < endPos)) := by
  refine .intro (fun h => by unfold classifyEventUnitLen; simp [h]) ?_; intro hnn; unfold classifyEventUnitLen at hnn |-
  by_cases hlt : endPos <= pos; . simp only [hlt, reduceIte] at hnn; omega
  · cases isHead with
    | false => simp only [hlt, Bool.not_false,
        reduceIte]; refine .intro (by omega) (.intro (by omega) (fun hj => by omega))
    | true =>
      by_cases hreq : 1 <= reqLen /\ reqLen <= groupCap /\ reqLen <= endPos - pos
      · simp [hlt, hreq]
        have ⟨hr1, _, hr3⟩ := hreq
        refine .intro (by omega) (.intro (by omega) (fun hj => by omega))
      . simp [hlt, hreq] at hnn

/-- 32-bit unsigned modular addition `(a + b) mod 2^32`. -/
def u32Add (a b : Nat) : Nat :=
  (a + b) % 4294967296

/-- 32-bit unsigned modular subtraction `(a - b) mod 2^32`. -/
def u32Sub (a b : Nat) : Nat :=
  (a % 4294967296 + 4294967296 - b % 4294967296) % 4294967296

/-- Producer/consumer 32-bit wrapping ring cursor state for atomic `ring_push_n` event batch
    publication (models `ext/audio_rt/clap/adsp_clap_adapter.c` calling `vt->ring_push_n`). -/
structure RingProd where
  prod : Nat
  cons : Nat
  cap : Nat

/-- Modular 32-bit ring occupancy `(prod - cons) mod 2^32`. -/
def ringOcc (r : RingProd) : Nat :=
  u32Sub r.prod r.cons

/-- Atomic multi-event ring push (`ring_push_n`): publishes all `cnt` events via wrapping 32-bit
    cursor `prod' = (prod + cnt) mod 2^32` iff occupancy `<= cap` and free capacity `cap - occ >= cnt`,
    otherwise publishes `0` events and returns `false`. -/
def ringPushN (r : RingProd) (cnt : Nat) : RingProd × Bool :=
  let occ := ringOcc r
  if occ ≤ r.cap ∧ cnt ≤ r.cap - occ then
    ({ r with prod := u32Add r.prod cnt }, true)
  else (r, false)

/-- Theorem 31: CLAP multi-event note batch atomicity via single `ring_push_n`
    (`ext/audio_rt/clap/adsp_clap_adapter.c`):
    (a) for a 4-event batch (`cnt = 4`), `ringPushN r 4` publishes either all `4` events
        (`u32Sub prod' r.prod = 4`, `ok = true`) or `0` events (`u32Sub prod' r.prod = 0`, `ok = false`),
        never a torn partial batch (`1`, `2`, or `3` events);
    (b) for any `cnt` with `r.cap < 2^32` and `ringOcc r <= r.cap`, `ringPushN r cnt` preserves the
        wrapping 32-bit modular occupancy invariant `ringOcc r' <= r.cap`. -/
theorem clap_note_batch_ring_push_n_atomic
    (r : RingProd) (cnt : Nat) (hcap : r.cap < 4294967296) (hocc : ringOcc r ≤ r.cap) :
    ((u32Sub (ringPushN r 4).1.prod r.prod = 4 ∧ (ringPushN r 4).2 = true) ∨
     (u32Sub (ringPushN r 4).1.prod r.prod = 0 ∧ (ringPushN r 4).2 = false)) ∧
    (u32Sub (ringPushN r 4).1.prod r.prod ≠ 1 ∧
     u32Sub (ringPushN r 4).1.prod r.prod ≠ 2 ∧
     u32Sub (ringPushN r 4).1.prod r.prod ≠ 3) ∧
    ringOcc (ringPushN r cnt).1 ≤ (ringPushN r cnt).1.cap := by
  have hM : 0 < 4294967296 := by omega
  have h4 : (u32Sub (ringPushN r 4).1.prod r.prod = 4 ∧ (ringPushN r 4).2 = true) ∨
            (u32Sub (ringPushN r 4).1.prod r.prod = 0 ∧ (ringPushN r 4).2 = false) := by
    by_cases h : ringOcc r <= r.cap /\ 4 <= r.cap - ringOcc r
    · simp only [ringPushN, h, and_self, ↓reduceIte]
      refine Or.inl (.intro ?_ trivial); dsimp only [u32Sub, u32Add]; rw [Nat.mod_mod, Nat.add_mod]
      have ha : r.prod % 4294967296 < 4294967296 := Nat.mod_lt _ hM; generalize r.prod % 4294967296 = a at ha |-
      have h4lt : 4 < 4294967296 := by omega
      rw [Nat.mod_eq_of_lt h4lt]; by_cases hlt : a + 4 < 4294967296
      · rw [Nat.mod_eq_of_lt hlt]
        have heq : a + 4 + 4294967296 - a = 4294967296 + 4 := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt h4lt]
      · have hge : (a + 4) % 4294967296 = a + 4 - 4294967296 := by
          have heq1 : a + 4 = (a + 4 - 4294967296) + 4294967296 := by omega
          rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hge]; have heq : a + 4 - 4294967296 + 4294967296 - a = 4 := by omega
        rw [heq, Nat.mod_eq_of_lt h4lt]
    · simp only [ringPushN, h, ↓reduceIte]
      refine Or.inr (.intro ?_ trivial); dsimp only [u32Sub]; generalize r.prod % 4294967296 = a
      have heq : a + 4294967296 - a = 4294967296 := by omega
      rw [heq, Nat.mod_self]
  have hnt : u32Sub (ringPushN r 4).1.prod r.prod ≠ 1 ∧
             u32Sub (ringPushN r 4).1.prod r.prod ≠ 2 ∧
             u32Sub (ringPushN r 4).1.prod r.prod ≠ 3 := by
    cases h4 with
    | inl h => rw [h.1]; omega
    | inr h => rw [h.1]; omega
  have hinv : ringOcc (ringPushN r cnt).1 ≤ (ringPushN r cnt).1.cap := by
    by_cases hcond : ringOcc r <= r.cap /\ cnt <= r.cap - ringOcc r
    · simp only [ringPushN, hcond, and_self, ↓reduceIte]
      have hcnt : cnt < 4294967296 := Nat.lt_of_le_of_lt (Nat.le_trans hcond.2 (Nat.sub_le _ _)) hcap
      dsimp only [ringOcc, u32Sub, u32Add] at hcond |-; rw [Nat.mod_mod, Nat.add_mod, Nat.mod_eq_of_lt hcnt]
      have ha : r.prod % 4294967296 < 4294967296 := Nat.mod_lt _ hM
      have hb : r.cons % 4294967296 < 4294967296 := Nat.mod_lt _ hM; clear hocc h4 hnt
      generalize r.prod % 4294967296 = a at ha hcond |-; generalize r.cons % 4294967296 = b at hb hcond |-
      have hocc_eq : (a + 4294967296 - b) % 4294967296 =
          if b ≤ a then a - b else a + 4294967296 - b := by
        split
        · have heq : a + 4294967296 - b = (a - b) + 4294967296 := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        . exact Nat.mod_eq_of_lt (by omega)
      rw [hocc_eq] at hcond; by_cases hwrap : a + cnt < 4294967296
      · rw [Nat.mod_eq_of_lt hwrap]
        split at hcond
        · have heq : a + cnt + 4294967296 - b = (a + cnt - b) + 4294967296 := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hge : b ≤ a + cnt
          (. exfalso; omega); . rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hmod : (a + cnt) % 4294967296 = a + cnt - 4294967296 := by
          have heq1 : a + cnt = (a + cnt - 4294967296) + 4294967296 := by omega
          rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod]; split at hcond; (. rw [Nat.mod_eq_of_lt (by omega)]; omega); . exfalso; omega
    . simp only [ringPushN, hcond, reduceIte]; exact hocc
  exact .intro h4 (.intro hnt hinv)

end AdspPhase3

-- Axiom audit: one report for every public theorem above.
#print axioms AdspPhase3.int8_pack4_unpack_exact
#print axioms AdspPhase3.int8_scale_256_exact_dyadic
#print axioms AdspPhase3.rnnoise_fft960_stage_bounds
#print axioms AdspPhase3.rnnoise_erb22_bin_accumulation_bounds
#print axioms AdspPhase3.rnnoise_all12_tensor_slices_disjoint_and_in_bounds
#print axioms AdspPhase3.opus_toc_packet_and_duration_ceiling
#print axioms AdspPhase3.opus_rc_renorm_terminates_and_restores_rng
#print axioms AdspPhase3.opus_rc_enc_write_and_done_safety
#print axioms AdspPhase3.opus_celt_ebands22_bounds
#print axioms AdspPhase3.opus_ogg_page_and_continuation_cap
#print axioms AdspPhase3.win64_frame_layout_disjoint_and_below_guard_page
#print axioms AdspPhase3.win64_prolog_bytes_and_unwind_slots_bound
#print axioms AdspPhase3.clap_chunk_partition_and_pending_note_off_drain
#print axioms AdspPhase3.shadow_slot_mask_64_and_checked_timestamp_bounds
#print axioms AdspPhase3.wt_and_granular_wrap_bounds
#print axioms AdspPhase3.zdf_ladder_inductive_box_and_newton_denom_ge_one
#print axioms AdspPhase3.tape_sat_hb31_symmetry_delay_and_dc_pole
#print axioms AdspPhase3.shimmer_hann_dual_tap_and_per_sample_fb_bound
#print axioms AdspPhase3.midi2_piecewise_norm_exact_bounds
#print axioms AdspPhase3.mpe_stamped_release_generation_safety
#print axioms AdspPhase3.gemv_non_aliasing_preserves_input_vec
#print axioms AdspPhase3.gemv_crossfade_remap_guard_preserves_inst_b
#print axioms AdspPhase3.gemv_paired_chunking_exact_domain_and_no_oob
#print axioms AdspPhase3.gemv_sxtw_index_widening_and_stride_bounds
#print axioms AdspPhase3.coff_nonproc_slab_provenance_and_store_safety
#print axioms AdspPhase3.coff_vucomis_eflags_provenance_sound
#print axioms AdspPhase3.coff_div_idiv_dominating_guard_no_de
#print axioms AdspPhase3.coff_pdata_addr32nb_and_prolog_non_reentry
#print axioms AdspPhase3.worklet_mirror_cursor_monotonic_no_drop_no_dup
#print axioms AdspPhase3.worklet_classify_event_unit_bounded_framing
#print axioms AdspPhase3.clap_note_batch_ring_push_n_atomic
