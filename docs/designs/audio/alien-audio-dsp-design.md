# Alien Audio DSP Design: Real-Time-Safe Audio Kernels

[Docs Index](../../README.md) | [Multi-Target Guide](../../multi-target.md) | [AlienTouch Wave 3 (AOT precedent)](../touch/touch-wave3.md) | [Verification & Security](../../verification-and-security.md) | [DSP benchmark](../../../bench/dsp/README.md)

Status: Approved (v49, unanimous 3-way adversarial review, `0C/0H/0M`).

## 1. Summary

Adds real-time-safe audio kernels for iOS/macOS (CoreAudio), Android (AAudio), and Web (AudioWorklet on `wasm32` SIMD128). The audio thread never runs the Alien runtime: a pure Alien compiler (`--caps none`) lowers a static DSP graph into ADSP IR and emits:

- Direct AArch64 NEON relocatable objects (Mach-O for Apple, ELF64 for Android).
- Direct `wasm32` SIMD128 AudioWorklet modules (shared & unshared variants).
- A C11 fallback & second oracle.

Control threads run ordinary Alien; the audio thread runs only generated kernel code plus a small host shim, benchmarked against JUCE `juce_dsp`, Oboe C++, WebRTC APM, and matched C++ references.

## 2. Goals, non-goals, evidence, and metrics

- **2.1 Goals (`G1..G5`):** Bounded allocation-/lock-/syscall-/trap-free kernels (`G1`); iOS 17+/macOS 14+, Android 10+ (API 29), Chromium/Firefox/Safari AudioWorklet (`G2`); lower median buffer-time fraction & p99.99 compute duration (native) and lower offline RTF / engine p99.99 (web) vs fastest C++ arm (`G3`, backed by an iterative performance-gap loop per
  [`docs/writing-style-guide.md`](../../writing-style-guide.md#2-timelessness--big-picture-developer-metrics) and [`AGENTS.md`](../../../AGENTS.md) ); Lean 4 IR proofs (`0 sorry`, `#print axioms` ) + direct-object audits + bit-exact differential parity (`G4`); reuse [`lib/dsp*.aln`](../../../lib/dsp.aln) , [`lib/num/fft.aln`](../../../lib/num/fft.aln) , [`lib/audio_pcm.aln`](../../../lib/audio_pcm.aln) ,
  [`lib/wav.aln`](../../../lib/wav.aln) , and [`lib/acoust_room.aln`](https://github.com/alienlang/alien-sci/blob/main/lib/acoust_room.aln) on control/oracle paths (`G5`).
- **2.2 Non-goals (v1):** General Alien on audio thread, AUv3/VST3/CLAP/MIDI hosting, live topology changes, cycle-accurate WCET proofs, x86-64 SIMD backend (C11 CI oracle only), or edits to shared `lib/dsp*`, `src/`, `lib/touch/`, `ext/touch/`, or crypto files.
- **2.3-2.4 Evidence classes & metrics:** Strictly separates (1) Lean 4 IR theorems, (2) direct AArch64/`wasm32` object symbol/ISA/access/structure audits, (3) weaker C11 audits + sanitizers, (4) RealtimeSanitizer/interposer shim tests, (5) platform assumptions, (6) host obligations (valid slab, quiescence, `mlock` ), and (7) measured-only runtime metrics (compute duration, buffer-time fraction, thread CPU time, release jitter, completion
  lateness, p99.99 over `>= 10^6` calls x `>= 3` runs, browser RTF, and non-interchangeable platform glitch counters).

## 3. Starting point

- **3.1-3.2 Existing DSP & why ordinary Alien stays off the audio thread:** Offline `f64-vec` modules ([`lib/dsp_filter.aln`](../../../lib/dsp_filter.aln), [`lib/dsp_spectral.aln`](../../../lib/dsp_spectral.aln) , [`lib/dsp_core.aln`](../../../lib/dsp_core.aln) , [`lib/num/fft_plan.aln`](../../../lib/num/fft_plan.aln) , [`bench/dsp/README.md`](../../../bench/dsp/README.md#results) ) serve as control-thread/oracle code. Live probes
  ([`bench/audio_rt/probe/`](../../../bench/audio_rt/probe/README.md)) showed `--lib` thread attach maps a `128 KiB` TC + `4 MiB` nursery ([`rt_lib_alloc_tc_raw`](../../../src/xa_air_rt_pal_lib.aln#L32), [`docs/multi-target.md`](../../multi-target.md#c-abi-lifecycle-functions--dlclose-quiescence-contract) ), per-call `f64` boxing triggers ~985 faults over `10^6` calls, error paths emit `syscall`, `--lib` forbids mutable globals,
  auto-vectorization lacks `f32` ([`docs/air.md`](../../air.md#10-passes)), `alien-lean` rejects floats ([Model-Fidelity Policy](../../verification-and-security.md#model-fidelity-policy)), and [Typed Alien-S](../../alien-s.md) is integer-only.
- **3.3 Precedent:** Direct AOT emitters in [`lib/touch/aot_arm64.aln`](../../../lib/touch/aot_arm64.aln), [`lib/touch/aot_wasm32.aln`](../../../lib/touch/aot_wasm32.aln), and [`lib/touch/aot_c11.aln`](../../../lib/touch/aot_c11.aln) ([TOUCH-WAVE3 Section B](../touch/touch-wave3.md#b-direct-native-arm64-codegen-libtouchaot_arm64aln)).

## 4. Architecture

- **Pure compiler pipeline (`--caps none --strict-types`):** (1) `audio_rt.graph` (immutable typed nodes/buses/params/tables; cycles only via `>= 1` -sample delay), (2) `audio_rt.lower` (scheduling, SIMD lane packing, fusion, fixed layout), (3) `audio_rt.{check,bounds,work}` (fail-closed validation), (4) `audio_rt.cert` (Lean 4 generator), (5) `audio_rt.{eval,emit_c11,emit_wasm,emit_a64,audit}`, (6) thin driver
  `examples/audio_rt/emit_kernel.aln` (like [`examples/touch/emit_arm64.aln`](../../../examples/touch/emit_arm64.aln) ), (7) shims `ext/audio_rt/{apple,android,web,linux}`.
- **Runtime flow:** Allocate + zero-fill slab -> `<p>_init`, `<p>_param_set`/`table_set`/`bank_set` -> `<p>_prefault` + scratch warm-up -> replay `init` & setters -> start stream (audio thread calls `<p>_process`, one producer calls `<p>_ring_push_n`) -> stop stream, close callback gate & quiesce producer before re-init or free.

## 5. ADSP IR

- **5.1-5.2 Types & memory (no pointers):** Scalars `f32` /`f64`/`i32`/`i64`/masks; vectors `f32x4` /`f64x2`/`i32x4`/`i16x8`; `i16` region elements (`sat16`). Slab starts with a 128-byte-aligned header (magic, layout hash, size, init flag; `prod` on its own 128 B cache line; `cons` + `pos` on another -- the sole 3 atomic `u32` words), followed by disjoint `>= 16 B` -aligned named regions (`state`, `param`, `table`, `bank`, `stage`,
  `table_stage` /`bank_stage`, `scratch`, `event_stage`, `io`, `ring`, `mailbox`, `stats` ) plus immutable `.rodata` `const` tables. Every word has one writer at a time; host buffers copy strictly through audited `io` prologues/epilogues.
- **5.3 Operations:** IEEE float ops (`fma` on `f32` /`f32x4` only in `fused` profile), deterministic `pmin` /`pmax` (matching [AIR Section 5](../../air.md#5-operations) ), NaN canonicalizer `canon` (`0x7FC00000`/`0x7FF8000000000000`), denormal `flush` (`2^-100`), finite-state recurrence `guard` over every cycle in the cross-invocation dependence graph (with typed reset images, linked reset units, and strictly positive
  floors), total wrapping/saturating integer ops (`div_s`/`rem_s` total, `mask k`, `clamp_s lo hi` ), fixed-order horizontal add, and header-only acquire/release `u32` atomics. No transcendental primitives (library expansions only).
- **5.4 Steps & fixed scheduler template:** Frame, block (`B`), control, and event steps (no recursion, no raw frame/cursor visibility; time-indexed access only via `delay_write` /`delay_read[_frac]` and `fdl_write` /`fdl_read`). Fixed scheduler drains events, partitions `[0, frames)` at event/block/control/crossfade boundaries, runs fused frame/block/control/event/bank/crossfade templates, and advances `pos`.
  Time-vectorization allowed only with no self-dependence and valid delay margins; split-invariant (`split_invariant`).
- **5.5 Events, lock-free SPSC ring & coefficient banks:** 24-byte `adsp_event { kind, flags, target, when, group, value }`; power-of-two ring (`2^c`, `4 <= c <= 12`, free-running `u32` counters). Strict batch grammar (single event, `PARAM_GROUP`, `BANK` + `BANK_COEF` covering whole joint-check units `<= G` ); acquire-load admission point + bounded `<= E` -step drain. Recursive filter coefficients validate in final `f32`
  against Jury stability (`|a2| < 1`, `|a1| < 1 + a2` ) and apply via history-warmed crossfades.
- **5.6-5.7 Entry ABI & FP profiles:** Prefixed C entries (`abi_version`, `layout_hash`, `slab_{bytes,align}`, `max_frames`, `channels_{in,out}`, `init`, `param_set`, `table_set`, `bank_set`, `prefault`, `position`, `ring_push_n`, `process`, `process_interleaved`; scalar-only `wasm32` offsets + `table_commit` /`bank_commit`). Every entry checks preconditions before writing. `fused` (AArch64 default) vs `unfused`
  (`wasm32`); bit-exact determinism within profile under saved/cleared/restored `FPCR` /`FPSR` or `MXCSR` (exact subnormals, no FTZ/estimates).

## 6. Safety by construction, and how each fact is checked

- **6.1-6.3 Structure, bounds & work:** Rejects non-step-dialect ops, invalid region permissions, unguarded cycles, un-canonicalized float-to-int bitcasts, undominated `scratch` reads, bad resets/floors, frames `> 4 KiB`. Two-domain index grammar (exact linear `Int` + modular `BitVec 32` `mask k` /`clamp_s`), external ints gated by `mask` /`clamp_s`, non-straddling vector accesses (with mirrored tails where needed), byte
  offsets `< 2^27`, proven alignments, and shared linear work cost (`A_seg * frames + K_seg * segments`).

### 6.4 Lean 4 theorems

- **Files & gate:** `audio_rt.cert` emits self-contained Init-only `bench/verify/audio_rt/AdspCertificates.lean`; extracted pure helpers (starting with the voice allocator) live in `bench/verify/audio_rt/AdspHelpers.lean` (`AlienPrelude` only). `make verify-audio-rt` verifies byte-exact regeneration and passes both through [`bench/verify/run_verify.aln`](../../../bench/verify/run_verify.aln) `--verify-acr-file` (`0 sorry`,
  `#print axioms` on every public theorem).
- **Theorems:** Shared model (`exact_eval_eq_word_eval`, `mask_range`, `segments_partition`, `blocks_partition`, `cost_segments_le`, `cost_blocks_le`, `split_invariant` ), per-kernel (`<k>_layout_ok`, `<k>_access_in_bounds`, `<k>_work_bound` ), ring/event template (`ring_no_overflow`, `ring_fifo`, `ring_wrap_ok`, `drain_within_prefix`, `malformed_skipped`, `group_atomic`, `applied_frames_monotone`, `when_delta_ok` ), and
  extracted helpers (`voice_alloc_unique`, `voice_alloc_bounded` ).
- **Stated limits:** Proves IR-level facts & sequential ring model; emitted code fidelity, arithmetic accuracy, and concurrent memory ordering are covered by audits, differential runs, and stress tests.

- **6.5-6.7 Direct-object, access/structure & runtime audits:**
  - Object audits: `0` UND symbols, closed ISA allowlist (no `svc`/`brk`/`udf`/`x18`/W+X/unwind tables; no Wasm `unreachable`/`memory.grow`/imports), two-tier hidden symbol scope ([TOUCH-WAVE3 Section B.2](../touch/touch-wave3.md#b2-native-object-symbol-scope)), stack `<= 4 KiB`.
  - `audio_rt.audit`: decodes every direct AArch64 and `wasm32` object, verifying every memory access (slab/const/stack/header/host template), reaching-definition dataflow, ring templates, bound/guard branches, exact IR loop-nest control flow, and closed relocation list, with comprehensive negative tamper fixtures.
  - Runtime evidence: Clang 20+ RealtimeSanitizer (`-fsanitize=realtime`, `[[clang::nonblocking]]`) + `LD_PRELOAD`/`DYLD_INSERT_LIBRARIES` interposer.

## 7. Backends

- **7.1 Reference evaluator (`audio_rt.eval`):** Pure Alien `f64` -> RNE `f32` oracle with Boldo-Melquiond round-to-odd `fma(a, b, c)` and exact integer-to-float rounding, dynamically bounds-checking every access.
- **7.2 C11 (`audio_rt.emit_c11`):** Clang 18+ / Apple Clang 16+ (`-ffreestanding -fno-fast-math -ffp-contract=off -fno-unwind-tables`, `FLT_EVAL_METHOD == 0`) emitting freestanding AArch64 fallback objects and x86-64 CI oracle (+ ASan/UBSan test builds).
- **7.3 `wasm32` SIMD128 (`audio_rt.emit_wasm`):** Self-contained fixed-memory module (shared `SharedArrayBuffer` atomics vs unshared private-ring variant) with guarded `i32.div_s`/`rem_s`, validated on Node/Bun and browsers.
- **7.4 AArch64 NEON (`audio_rt.emit_a64`):** AAPCS64 leaf functions, linear-scan RA, direct Mach-O (`LC_BUILD_VERSION` macOS 14 / iOS 17 / iOS Sim 17) & ELF64 (Android API 29, 16 KiB `LOAD` & `zipalign -c -P 16`), golden encoding tests against Clang ([TOUCH-WAVE3 Section B.5](../touch/touch-wave3.md#b5-assembly-object-writers-and-release-link)).
- **7.5 Differential matrix:** Bit-exact parity across `eval`, C11 (x86-64 & `qemu-aarch64`), `wasm32` (Node & Bun), and NEON freestanding ELF tests over random graphs, wraparound/malformed events, split calls, and NaN/Inf/subnormal signals.

## 8. Host integration

- **8.1 CoreAudio (iOS/macOS):** RemoteIO / HAL output unit (`.measurement` mode on iOS, never voice-processing I/O), `H_max = 4096` admission ceiling, chunked `<= max_frames` calls, zero ObjC/Swift sends in callback, XCFramework packaging ([`docs/multi-target.md`](../../multi-target.md)).
- **8.2 AAudio & Oboe (Android):** Float exclusive/low-latency stream, `H_max` ceiling (`AAUDIO_CALLBACK_RESULT_STOP` on overshoot), shared Oboe callback host for matched C++ benchmarks, `-Wl,-z,max-page-size=16384`.
- **8.3 AudioWorklet (Web):** Shared (`SharedArrayBuffer` `Atomics`) and unshared (bounded single-grant `G`-slot `postMessage` fallback, excluded from zero-alloc claims) variants; zero allocations in `process()`, pre-allocated views, clean async dispose handshake.
- **8.4-8.6 Linux periodic harness, full duplex & quiescence:** `SCHED_FIFO` `clock_nanosleep` CI harness; 3-in/2-out duplex voice bus model (capture, far-end, host-generated capture-validity bus -> speaker, send) with speaker-tap echo reference; lock-free atomic callback gate (`B`/`C`/`GAP` bits) guaranteeing complete quiescence before `init`/`param_set`/`table_set`/`bank_set` or teardown.

## 9. Node library

- Core (W1): gain, mix, pan, DC blocker, smoother, TDF-II biquad, closed-form SVF, delay lines.
- Synthesis & Dynamics (W2): PolyBLEP oscillators, poly sine, xorshift noise, ADSR, waveshapers, `4k`-lane voice bank; lookahead compressor, limiter, peak/RMS meters.
- Spectral (W4): mixed-radix FFT (`64..4096`), uniformly partitioned convolution, STFT, log-mel.
- Voice (W4-W5): bit-exact WebRTC VAD port, WebRTC NS + 3-band split/merge port, WebRTC AGC2 components port, and partitioned frequency-domain AEC + residual suppression.

## 10. Benchmarks

- **10.1 Workloads (`W1..W10b`):** Biquad cascade (`W1`), 16x SVF (`W2`), 64-voice synth (`W3`), 1 s stereo partitioned convolution (`W4`), Freeverb (`W5`), compressor+limiter (`W6`), VAD (`W7`), NS (`W8`), AEC (`W9`), music chain (`W10a`), 10 ms voice chain (`W10b`).
- **10.2-10.3 Cohorts & method:** Strictly separated matched-algorithm (`clang -O3` scalar & NEON/SIMD128 intrinsics), product (JUCE, WebRTC, Oboe), and `-ffast-math` cohorts; parity first; `10^4` warmup + `10^6` interleaved calls.
- **10.4 Quality & claim thresholds:** VAD `100%` decision parity; NS & AGC2 `>= 60 dB` segmental SNR vs WebRTC; AEC median ERLE within `3 dB` & double-talk SI-SDR within `1 dB` of AEC3; spectral FFT/convolution error vs the `f64` references within wave-4 per-size tolerances (pinned corpus & upstream revision; thresholds gate public claims, not merges).
- **10.5-10.6 Platform tiers & publication:** `[LINUX]`, `[MAC]`, `[SIM]`, `[EMU]`, `[BROWSER]`, `[DEVICE]` recorded in `bench/audio_rt/results.json` + responsive SVGs (`bench/audio_rt/gen_charts.aln`; headlines only from `[MAC]`/`[DEVICE]`/`[BROWSER]`, synced to [`docs/benchmarks.md`](../../benchmarks.md)).

## 11. Repository layout, wiring, ownership, and licenses

- **New directories:** `{lib,ext,examples,tests,bench,bench/verify}/audio_rt/` (`<= 2,000` LOC/file, `<= 150` LOC/fn, zero ratchet entries).
- **Shared wiring:** `Makefile` (`test-audio-rt`, `verify-audio-rt` in `verify:` and `check:` ), [`tests/run_pkg_test.aln`](../../../tests/run_pkg_test.aln) , [`tools/xa_run_tests_lib.aln`](../../../tools/xa_run_tests_lib.aln) , [`tools/scripts/check-test-hygiene.aln`](../../../tools/scripts/check-test-hygiene.aln) , [`docs/cli-and-tooling.md`](../../cli-and-tooling.md) ,
  [`docs/verification-and-security.md`](../../verification-and-security.md) , [`docs/README.md`](../../README.md) , [`docs/internals.md`](../../internals.md) , and later [`tools/scripts/update-bench-docs.aln`](../../../tools/scripts/update-bench-docs.aln) . Untouched: `src/`, [`tools/xa_run_tests.aln`](../../../tools/xa_run_tests.aln) , `bench/verify/run_verify.aln`, `lib/dsp*`, crypto.
- **Runner & licenses:** Parallel isolated `tests/audio_rt/run_audio_rt_tests.aln` (`--fast`/`--full`, `[SKIP]` preserved); WebRTC BSD-3 attribution preserved; JUCE/Oboe/WebRTC fetched locally by SHA-256, never committed.

## 12. Waves, gates, and exit criteria

- **Gates:** Repo pre-push hygiene, Phase 0, `alien-fmt --check`, `make test-audio-rt`, `make test-lib-fast`, `make verify-audio-rt`, `make check`, platform link/render/duplex certification, and Sections 10.4-10.6 headline thresholds.
- **Waves 0-6:** W0 (approved design), W1 (Lean gate + IR core + `eval` + C11 + core nodes + ring + probe reproducer), W2 (direct `wasm32` + audits + AudioWorklet + synth/dyn + C++ matched arms), W3 (direct NEON ELF64/Mach-O + audits + CoreAudio/AAudio/Oboe/JUCE), W4 (spectral + VAD/NS + WebRTC), W5 (full duplex + AEC + AGC2 + W10b), W6 (performance-gap loop, IR fuzzing, `[DEVICE]` certification, guide).

## 13. Alternatives considered

Rejected: ordinary `export-c` Alien on audio thread (attach/boxing/syscalls/no `f32` SIMD), extending Typed Alien-S in `src/` (deferred to avoid core compiler scope), delegating codegen solely to C/C++ (Faust-style, weaker audits), reusing AlienTouch tagged-int IR/AOT, and runtime graph interpretation (unbounded branchy dispatch).

## 14. Risks

NEON encoding bugs (mitigated by Clang golden tests + `qemu-aarch64` + audits); unaudited arithmetic (differential fuzzing); comparator speed gaps (performance-gap loop); CI hardware limits (tiered labels); page faults (prefault + warm-up); variable host slices (`H_max` chunking); AudioWorklet JS GC (pre-allocated views + `--trace-gc`); license hygiene; AEC scope landing last.
