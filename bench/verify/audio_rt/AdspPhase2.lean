-- @alien-proof: design-spec
/-
  AdspPhase2.lean -- Machine-checked Lean 4.36.0 transition-system and bounds proofs for Alien Audio DSP
  Phase 2 (docs/ALIEN-AUDIO-DSP-PHASE2-DESIGN.md sections 1-6).
  Zero `sorry`, zero `sorryAx`, Init-only, frozen by AdspPhase2Contract.txt, every public theorem axiom-audited.
  Covers:
    1. Wave P2-1 whole-step `SFor` interchange iteration conservation and disjoint linear `KState` indexing.
    2. Wave P2-2 x86-64 AVX2/FMA register allocator bounds (`xmm4..13`), 16-byte stack frame alignment
       (`<= 4080 + 16 = 4096`), ordered CPUID->OSXSAVE->XGETBV ISA probe soundness (zero `#UD` before OSXSAVE),
       canonical `MXCSR = 0x1F80`, and exact RIP-relative relocation target calculation.
    3. Wave P2-3 RNN-VAD 480-pt mixed-radix FFT (`2 * (4 * 4 * 3 * 5)`, `q = 1/4/16/48`, 472-float twiddles),
       `TansigApproximated` 201-entry LUT clamp bounds, 4-wide tiled Dense (`1008`) & split GRU (`1728` x 2 at
       `g * 576`) weight bounds, and 8-frame cepstral ring wrap.
    4. Wave P2-4 Binaural HRTF `M * P * 528` atlas bounds, Phase-Vocoder `fftshift` involution, `mod 4`
       nominal advance table, 4-hop reversible `0..1024` unity handoff trace invariant, F77 ROI tie-break
       antisymmetry/determinism, and 3-band LR4 multiband compressor equal 32-frame path latency.
-/

namespace AdspPhase2

-- ============================================================================
-- Part 1: Wave P2-1 `SFor` Interchange & Disjoint Linear `KState` Indexing
-- ============================================================================

/-- Exchanging independent nested loops `SFor g G (SFor j B ...)` and `SFor j B (SFor g G ...)`
    preserves exact total iteration count. -/
theorem sfor_interchange_work_eq (G B : Nat) : G * B = B * G :=
  Nat.mul_comm G B

/-- Linear strided indexing `g * S + j` with `j < S` is injective across `(g, j)` pairs
    (zero aliasing between distinct outer groups or inner frames). -/
theorem sfor_interchange_slot_disjoint (S g1 g2 j1 j2 : Nat)
    (hj1 : j1 < S) (hj2 : j2 < S) (heq : g1 * S + j1 = g2 * S + j2) :
    g1 = g2 ∧ j1 = j2 := by
  have hq : g1 = g2 := by
    by_cases hlt : g1 < g2
    · have : (g1 + 1) * S ≤ g2 * S := Nat.mul_le_mul_right S hlt
      have : g1 * S + S ≤ g2 * S := by simpa [Nat.add_mul, Nat.one_mul] using this
      omega
    · by_cases hgt : g2 < g1
      · have : (g2 + 1) * S ≤ g1 * S := Nat.mul_le_mul_right S hgt
        have : g2 * S + S ≤ g1 * S := by simpa [Nat.add_mul, Nat.one_mul] using this
        omega
      · omega
  subst hq; exact .intro rfl (by omega)

/-- Linear strided slot `g * S + j` stays strictly below `G * S` for `g < G` and `j < S`. -/
theorem sfor_interchange_slot_bounds (G S g j : Nat)
    (hg : g < G) (hj : j < S) :
    g * S + j < G * S := by
  have h1 : (g + 1) * S <= G * S := Nat.mul_le_mul_right S hg
  have h2 : g * S + S <= G * S := by simpa [Nat.add_mul, Nat.one_mul] using h1
  omega

-- ============================================================================
-- Part 2: Wave P2-2 Direct x86-64 AVX2/FMA Regalloc, Stack, ISA Gate & MXCSR
-- ============================================================================

/-- x86-64 local XMM allocation `4 + k` (`k < cap ≤ 10`) stays within `[4, 13]`, strictly disjoint
    from scratch registers `xmm0..xmm3` and pinned safe32 constants `xmm14..xmm15`. -/
theorem x64_alloc_xmm_range (cap k : Nat) (hcap : cap ≤ 10) (hk : k < cap) :
    4 ≤ 4 + k ∧ 4 + k ≤ 13 ∧ 4 + k ≠ 14 ∧ 4 + k ≠ 15 := by
  omega

/-- Round stack spill size up to a 16-byte System V ABI boundary. -/
def x64FrameAligned (raw : Nat) : Nat := ((raw + 15) / 16) * 16

/-- Stack frame rounding preserves 16-byte alignment, monotonicity, and the 4096-byte page ceiling
    including the 16-byte `push rbp` + return-address ABI overhead (`raw ≤ 4080`, matching `emit_x64.aln`). -/
theorem x64_frame_align_16 (raw : Nat) (hraw : raw ≤ 4080) :
    raw ≤ x64FrameAligned raw ∧ x64FrameAligned raw % 16 = 0 ∧ x64FrameAligned raw + 16 ≤ 4096 := by
  unfold x64FrameAligned; omega

/-- Ordered baseline-SSE2 CPUID -> OSXSAVE -> XGETBV -> AVX2 probe trace (`(executedXgetbv, usable)`).
    Matches `adsp_x64_has_usable_avx2_fma()` short-circuiting so `xgetbv` never runs before `osxsave`. -/
def x64IsaProbe (maxLeaf : Nat) (avx fma osxsave avx2 : Bool) (xcr0 : Nat) : Bool × Bool :=
  if 7 ≤ maxLeaf then
    if avx && fma && osxsave then
      (true, decide ((xcr0 &&& 6) == 6) && avx2)
    else
      (false, false)
  else
    (false, false)

/-- Ordered ISA probe returns `usable = true` iff all CPUID/XCR0 flags hold, AND executes `xgetbv`
    only when `7 ≤ maxLeaf ∧ avx ∧ fma ∧ osxsave` (eliminating `#UD` when OSXSAVE is absent). -/
theorem x64_isa_gate_iff (maxLeaf : Nat) (avx fma osxsave avx2 : Bool) (xcr0 : Nat) :
    ((x64IsaProbe maxLeaf avx fma osxsave avx2 xcr0).2 = true ↔
      7 ≤ maxLeaf ∧ avx = true ∧ fma = true ∧ osxsave = true ∧ (xcr0 &&& 6) = 6 ∧ avx2 = true) ∧
      ((x64IsaProbe maxLeaf avx fma osxsave avx2 xcr0).1 = true → osxsave = true) := by
  unfold x64IsaProbe; by_cases h7 : 7 <= maxLeaf
  · simp only [h7, ↓reduceIte]
    cases avx <;> cases fma <;> cases osxsave <;> simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  · simp only [h7, ↓reduceIte]
    constructor
    · constructor
      (. intro h; cases h); . intro h; exact False.elim h.1
    . intro h; cases h

/-- Canonical MXCSR value `0x1F80` (8064) masks all 6 IEEE-754 exceptions, sets RNE, clears FTZ/DAZ
    and clears all sticky exception flags (`0x1F80 &&& 0xFFC0 = 0x1F80`). -/
theorem x64_mxcsr_canonical :
    (8064 &&& 65472) = 8064 ∧ (8064 &&& 63) = 0 ∧ (8064 &&& 32768) = 0 ∧ (8064 &&& 64) = 0 := by
  decide

/-- RIP-relative relocation displacement `disp = target + addend - relocOff` lands exactly on `target`
    from `nextPC = relocOff + 4 + tailImm` when `addend = -4 - tailImm` (0 for plain, 1 for `imm8`/`is4`). -/
theorem x64_rip_reloc_addends (target relocOff tailImm : Int) :
    (relocOff + 4 + tailImm) + (target + (-4 - tailImm) - relocOff) = target := by omega

-- ============================================================================
-- Part 3: Wave P2-3 Certified Neural RNN-VAD (480-pt FFT, LUT, Tiled GEMV)
-- ============================================================================

/-- Exact 480-pt real FFT factorization via 240-pt complex mixed-radix `4 * 4 * 3 * 5` FFT
    and exact 472-float twiddle table size (`2 * ((4-1)*4 + (3-1)*16 + (5-1)*48)`, `nodes_rnn_vad_fft.aln`). -/
theorem rnn_vad_fft480_factor :
    2 * (4 * 4 * 3 * 5) = 480 ∧ 4 * 4 * 3 * 5 = 240 ∧ 2 * (3 * 4 + 2 * 16 + 4 * 48) = 472 := by
  omega

/-- Mixed-radix `4 * 4 * 3 * 5` stage indices (`q = 1/4/16/48`) for the 240-pt complex FFT all stay `< 240`
    (matching `lib/audio_rt/nodes_rnn_vad_fft.aln`). -/
theorem rnn_vad_fft240_stage_bounds (g1 r1 g2 r2 j2 g3 r3 j3 r4 j4 : Nat)
    (hg1 : g1 < 60) (hr1 : r1 < 4)
    (hg2 : g2 < 15) (hr2 : r2 < 4) (hj2 : j2 < 4)
    (hg3 : g3 < 5) (hr3 : r3 < 3) (hj3 : j3 < 16)
    (hr4 : r4 < 5) (hj4 : j4 < 48) :
    4 * g1 + r1 < 240 ∧ 16 * g2 + 4 * r2 + j2 < 240 ∧
      48 * g3 + 16 * r3 + j3 < 240 ∧ 48 * r4 + j4 < 240 := by
  omega

/-- Signed integer clamp matching `IClamp lo hi x`. -/
def clampInt (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- Clamping the `TansigApproximated` LUT index to `[0, 200]` always yields a valid 201-entry index. -/
theorem rnn_vad_tansig_lut_bounds (idx : Int) :
    0 ≤ clampInt 0 200 idx ∧ clampInt 0 200 idx ≤ 200 ∧ clampInt 0 200 idx < 201 := by
  unfold clampInt; split; (. omega); . split <;> omega

/-- 4-wide SIMD128 tiled `42 -> 24` Dense layer weight access (`6` tiles x `42` cols x `4` lanes)
    stays strictly within `1008 = 24 * 42` floats. -/
theorem rnn_vad_dense_tile_bounds (tile k lane : Nat)
    (ht : tile < 6) (hk : k < 42) (hl : lane < 4) :
    4 * (tile * 42 + k) + lane < 1008 := by omega

/-- 4-wide SIMD128 tiled `24 -> 24` GRU split weight regions (`rv_wgru_w` and `rv_wgru_u`, each `1728 = 3 * 576`
    floats with `3` gates x `6` tiles x `24` cols x `4` lanes, matching `nodes_rnn_vad.aln:956,1076-1077`)
    stay strictly within `1728` floats per region and `3456` combined. -/
theorem rnn_vad_gru_tile_bounds (gate tile k lane : Nat)
    (hg : gate < 3) (ht : tile < 6) (hk : k < 24) (hl : lane < 4) :
    gate * 576 + 4 * (tile * 24 + k) + lane < 1728 ∧ 1728 + 1728 = 3456 := by
  omega

/-- 8-frame cepstral ring buffer `(head + d) % 8` with `22` features per frame stays within `176` slots. -/
theorem rnn_vad_cepstral_ring_bounds (head d f : Nat) (hf : f < 22) :
    ((head + d) % 8) * 22 + f < 176 := by have hm : (head + d) % 8 < 8 := Nat.mod_lt _ (by omega); omega

/-- Model of RNN-VAD silence-gate transition on `(ringHead, gruNonZero)` state. -/
structure RnnVadState where
  ringHead : Nat
  gruActive : Bool

/-- Advance one 10 ms frame: silence resets GRU state and preserves `ringHead`; speech advances ring mod 8. -/
def rnnVadStep (st : RnnVadState) (isSilence : Bool) : RnnVadState :=
  if isSilence then
    { ringHead := st.ringHead % 8, gruActive := false }
  else
    { ringHead := (st.ringHead + 1) % 8, gruActive := true }

/-- Every RNN-VAD frame transition preserves `ringHead < 8`, and silence strictly clears `gruActive`. -/
theorem rnn_vad_step_sound (st : RnnVadState) (isSilence : Bool) :
    (rnnVadStep st isSilence).ringHead < 8 ∧
      (isSilence = true → (rnnVadStep st isSilence).gruActive = false) := by
  unfold rnnVadStep; cases isSilence <;> simp <;> exact Nat.mod_lt _ (by omega)

-- ============================================================================
-- Part 4: Wave P2-4 Spatial HRTF, STFT Phase-Vocoder & Multiband Compressor
-- ============================================================================

/-- Binaural HRTF `M * P * 528` atlas index for direction `dir < M`, partition `part < P`,
    packed 4-wide stereo frequency group `j < 33` stays within `M * P * 528` floats and 4-float aligned. -/
theorem hrtf_atlas_bounds (M P dir part j : Nat)
    (hd : dir < M) (hp : part < P) (hj : j < 33) :
    (dir * (P * 528) + part * 528 + 16 * j) % 4 = 0 ∧
      dir * (P * 528) + part * 528 + 16 * j + 16 ≤ M * P * 528 := by
  have hmul : dir * (P * 528) + part * 528 + 16 * j = 4 * (dir * (P * 132) + part * 132 + 4 * j) := by
    have h1 : dir * (P * 528) = 4 * (dir * (P * 132)) := by
      have : P * 528 = 4 * (P * 132) := by omega
      rw [this, <- Nat.mul_assoc, Nat.mul_comm dir 4, Nat.mul_assoc]
    have h2 : part * 528 = 4 * (part * 132) := by omega
    omega
  have h1 : (dir * (P * 528) + part * 528 + 16 * j) % 4 = 0 := by rw [hmul]; exact Nat.mul_mod_right 4 _
  have hpart : part * 528 + 16 * j + 16 ≤ P * 528 := by
    have hp1 : (part + 1) * 528 <= P * 528 := Nat.mul_le_mul_right 528 hp
    have hp2 : part * 528 + 528 <= P * 528 := by simpa [Nat.add_mul, Nat.one_mul] using hp1
    omega
  have hdir : dir * (P * 528) + P * 528 ≤ M * (P * 528) := by
    have hd1 : (dir + 1) * (P * 528) <= M * (P * 528) := Nat.mul_le_mul_right (P * 528) hd
    simpa [Nat.add_mul, Nat.one_mul] using hd1
  have hassoc : M * (P * 528) = M * P * 528 := (Nat.mul_assoc M P 528).symm; exact .intro h1 (by omega)

/-- Circular `fftshift` on `N = 1024` (`(k + 512) % 1024`) is an exact involution. -/
theorem pv_fftshift_involution (k : Nat) (hk : k < 1024) :
    ((k + 512) % 1024 + 512) % 1024 = k := by omega

/-- Nominal phase advance lookup index `k % 4` is bounded by `< 4` for every bin `k ≤ 512`. -/
theorem pv_nom_adv_period4 (k : Nat) : k % 4 < 4 := Nat.mod_lt k (by omega)

/-- 4-hop reversible dry-delay unity handoff position `dry_mix_pos ∈ [0, 1024]`. -/
def pvDryNext (pos : Nat) (isUnity : Bool) : Nat :=
  if isUnity then Nat.min 1024 (pos + 256)
  else if 256 ≤ pos then pos - 256 else 0

/-- Iterate `pvDryNext` over an arbitrary sequence of hop modes. -/
def pvDryRun : List Bool → Nat → Nat
  | [], pos => pos
  | u :: us, pos => pvDryRun us (pvDryNext pos u)

/-- Single hop preserves `0 ≤ dry_mix_pos ≤ 1024`. -/
theorem pv_dry_step_bounded (pos : Nat) (isUnity : Bool) (h : pos ≤ 1024) :
    pvDryNext pos isUnity ≤ 1024 := by
  unfold pvDryNext; cases isUnity
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  · simp only [↓reduceIte, Nat.min_def]
    split <;> omega

/-- Arbitrary trace of hops preserves `dry_mix_pos ≤ 1024`. -/
theorem pv_dry_trace_bounded (hops : List Bool) (pos : Nat) (h : pos ≤ 1024) :
    pvDryRun hops pos ≤ 1024 := by
  induction hops generalizing pos with
  | nil => exact h
  | cons u us ih => exact ih (pvDryNext pos u) (pv_dry_step_bounded pos u h)

/-- Four consecutive unity hops from any valid position reach exact full dry bypass (`1024`),
    and four consecutive non-unity hops reach exact full wet synthesis (`0`). -/
theorem pv_dry_four_hop_exact (pos : Nat) (h : pos ≤ 1024) :
    pvDryRun [true, true, true, true] pos = 1024 ∧
      pvDryRun [false, false, false, false] pos = 0 := by
  have hadd : forall p, pvDryNext p true = Nat.min 1024 (p + 256) := fun _ => rfl
  have hsub : forall p, pvDryNext p false = if 256 <= p then p - 256 else 0 := fun _ => rfl
  constructor; . simp only [pvDryRun, hadd, Nat.min_def]; repeat (first | omega | split)
  . simp only [pvDryRun, hsub]; repeat (first | omega | split)

/-- F77 deterministic ROI winner predicate: strictly prefer smaller distance `d`, then strictly
    higher peak energy `e`, then strictly lower source bin index `src`. -/
def pvRoiBetter (d1 e1 src1 d2 e2 src2 : Nat) : Prop :=
  d1 < d2 ∨ (d1 = d2 ∧ e1 > e2) ∨ (d1 = d2 ∧ e1 = e2 ∧ src1 < src2)

/-- F77 ROI tie-break is strictly asymmetric and total on distinct source bins (`src1 ≠ src2`),
    guaranteeing zero ambiguity on equal-distance, equal-energy peaks. -/
theorem pv_roi_tiebreak_total_det (d1 e1 src1 d2 e2 src2 : Nat) :
    (pvRoiBetter d1 e1 src1 d2 e2 src2 → ¬ pvRoiBetter d2 e2 src2 d1 e1 src1) ∧
      (src1 ≠ src2 → pvRoiBetter d1 e1 src1 d2 e2 src2 ∨ pvRoiBetter d2 e2 src2 d1 e1 src1) := by
  unfold pvRoiBetter; constructor <;> omega

/-- 3-band LR4 multiband compressor path latency function (`0=low`, `1=mid`, `2=high`):
    zero-sample IIR `Split1(250 Hz) -> Split2(2500 Hz) + AP2(2500 Hz)` crossover + `16`-frame per-band
    lookahead compressor + `16`-frame brickwall limiter. -/
def mbcomp3BandLatency (band : Nat) (compLa limLa : Nat) : Nat :=
  match band with
  | 0 => 0 + compLa + limLa
  | 1 => 0 + 0 + compLa + limLa
  | _ => 0 + 0 + compLa + limLa

/-- All three crossover branches (`low`, `mid`, `high`) have identical latency equal to `compLa + limLa`
    (`32` frames at the `16 + 16` multiband compressor tuning). -/
theorem mbcomp3_latency_equal (b1 b2 : Nat) :
    mbcomp3BandLatency b1 16 16 = mbcomp3BandLatency b2 16 16 ∧ mbcomp3BandLatency b1 16 16 = 32 := by
  have hval : ∀ b, mbcomp3BandLatency b 16 16 = 32 := by
    intro b; unfold mbcomp3BandLatency; cases b with
    | zero => rfl
    | succ n => cases n <;> rfl
  rw [hval b1, hval b2]; exact .intro rfl rfl

end AdspPhase2

-- Axiom audit: one report for every public theorem above.
#print axioms AdspPhase2.sfor_interchange_work_eq
#print axioms AdspPhase2.sfor_interchange_slot_disjoint
#print axioms AdspPhase2.sfor_interchange_slot_bounds
#print axioms AdspPhase2.x64_alloc_xmm_range
#print axioms AdspPhase2.x64_frame_align_16
#print axioms AdspPhase2.x64_isa_gate_iff
#print axioms AdspPhase2.x64_mxcsr_canonical
#print axioms AdspPhase2.x64_rip_reloc_addends
#print axioms AdspPhase2.rnn_vad_fft480_factor
#print axioms AdspPhase2.rnn_vad_fft240_stage_bounds
#print axioms AdspPhase2.rnn_vad_tansig_lut_bounds
#print axioms AdspPhase2.rnn_vad_dense_tile_bounds
#print axioms AdspPhase2.rnn_vad_gru_tile_bounds
#print axioms AdspPhase2.rnn_vad_cepstral_ring_bounds
#print axioms AdspPhase2.rnn_vad_step_sound
#print axioms AdspPhase2.hrtf_atlas_bounds
#print axioms AdspPhase2.pv_fftshift_involution
#print axioms AdspPhase2.pv_nom_adv_period4
#print axioms AdspPhase2.pv_dry_step_bounded
#print axioms AdspPhase2.pv_dry_trace_bounded
#print axioms AdspPhase2.pv_dry_four_hop_exact
#print axioms AdspPhase2.pv_roi_tiebreak_total_det
#print axioms AdspPhase2.mbcomp3_latency_equal
