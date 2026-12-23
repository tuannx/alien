# Alien Fast GPU Inference by Default (`ml.fast_infer` & `ml.gpu_dsp`)

Status: **Shipped / Archived Historical Design Record** (landed on `main`; see live user documentation in [`docs/ml.md`](../../ml.md) and [`docs/ml-internals.md`](../../ml-internals.md)).

Scope: Opt-in Alien-ML Extension ([`lib/ml/`](../../../lib/ml/), [`ext/ml/`](../../../ext/ml/), [`bench/verify/ml/`](../../../bench/verify/ml/), [`tests/ml/`](../../../tests/ml/), `examples/ml/`, [`bench/ml/`](../../../bench/ml/)). Zero bytes added to core compiler (`src/xa_*.aln`), embedded stdlib, or default static ELF64 binaries.

---

## 1. Problem Statement: Why Naive High-Level GPU Paths Lose

Eliminates five default performance traps in high-level `.aln` GPU inference models without requiring hand-written CUDA:
1. Subprocess daemon SHM-IPC round-trips (replaced by direct in-process `libalien_ml_rt.so` FFI default).
2. Host CPU DSP preprocessing/postprocessing bounces (`rfft`/`irfft`/`stft`/`istft`/resampling moved onto GPU stream).
3. Unfused HBM memory traffic across Transformer sub-blocks (`ADD_RMSNORM`, QKV+RoPE, FlashAttention, SwiGLU).
4. Un-graphed eager launches and per-step allocation churn (single static-workspace `RtCompiledPlan` CUDA Graph capture/replay).
5. Untuned BF16 GEMM heuristics and redundant split/concat copies (`cuBLASLt` sweep + 256B `<handle>+<elem_off>` sub-slicing).

Explicit non-goals: zero PyTorch runtime interop, zero `src/` edits, zero breaking changes to legacy daemon APIs, and no training/autograd capture (covered by [`alien-train-gpu-design.md`](alien-train-gpu-design.md)).

---

## 2. Wave 1 Foundation (Already Landed on `origin/main`)

Built on three landed Wave 1 foundations:
- `9a0d9531f`: validated 256B-aligned `cuBLASLt` `<handle>+<elem_off>` sub-slicing (`rt_lt_parse_handle_off`), opt-in BF16 sweep (`ALIEN_ML_LT_BF16_SWEEP=1`), and stream-ordered pinned async DMA FFI.
- `0e7e73d3f`: per-session `RtState`/`RtCudaCtx` scratch ownership and `O(n log n)` graph-patch overlap/segment-tree engine (`rt_cuda_cg_patch.h`).
- `71cbeacfd8` -> Wave 2B Pure-Alien port: hardened Hopper `sm_90a` Batch 1 kernels (`lib/ml/h100_b1_{qkv_rope,swiglu,flash_decode,fp8,fp8_wgmma,kvq}.aln`) with fail-closed `h100_cu_check_sm90a` guards.

---

## 3. Wave 2 Architecture & Public API

Modular C build rule: new C runtime code compiles as separate `.c`/`.o` translation units (`rt_cuda_arch.c`, `rt_gpu_dsp.c`, `rt_fast_ops.c` in both binaries; `rt_fast_infer.c` strictly in `libalien_ml_rt.so`, zero monolith `#include` growth in `alien_ml_rt.c`).

### 3.1 In-Process FFI Default, Session Registry, Exact-Shape Contract & Public API (`lib/ml/fast_infer.aln`)

- `lib/ml/fast_infer.aln` is pure `!ffi` in-process zero-IPC FFI (up to `RT_FFI_MAX_CONTEXTS = 64` concurrent sessions, non-reusable monotonic 60-bit handle/model/ring IDs, `g_ffi_mu` serialization, exact-shape caching by default plus opt-in `lib/ml/graph_bucket.aln` bucketing).
- Drops `ml.cuda_graph_pool` to avoid daemon/socket/RecSys bloat; subprocess daemon execution lives in separate opt-in `lib/ml/fast_infer_daemon.aln` (`FastDaemonCtx`). Adds additive `rt-open-fast` / `ml-plan-*-fast!` to `lib/ml/exec_rt.aln`.

### 3.2 Single `RtCompiledPlan` Capture Transaction, Unique Boundary Storage, `REUSE_OUTS` Firewall & Closed Op Table

Compiles graphs into one immutable `RtCompiledPlan` (`RT_FFI_PLAN_FAST_INFER`) with private non-reused internal boundary buffers (`is_plan_internal`), `O(V log V)` 256B-aligned static liveness workspace (`lib/ml/cuda_mem_{slots,plan}.aln`), and fail-closed `RT_FFI_E_ALIAS` overlap checks before launch.

### 3.3 Non-Draining `FastDmaRing` & GPU-Resident DSP (`lib/ml/gpu_dsp.aln` & `ext/ml/rt_gpu_dsp.c`)

- Non-draining `FastDmaRing` pipelines pinned H2D/launch/D2H slots along a strict checked state machine (`Free -> Acquired -> InFlight -> Waiting -> Ready -> Free`, with `Cleaning` and `Quarantined` fail-closed error recovery and 4-outcome context-switched fences).
- GPU-resident `POP_DSP_OP` (`rfft`, `irfft`, `stft`, `istft` with strict NOLA precheck and zero-atomic gather OLA, window synthesis, polyphase resampling) backed by 0-spill `sm_80` PTX Stockham/Bluestein kernels (Tier A) and static-workspace `libcufft` (`cufftSetAutoAllocation(0)`, Tier B).

### 3.4 Automatic `cuBLASLt` Autotune, Pinned Bucket Routes, Stream-Serialized Workspace & Sub-Slicing

Runs Phase-1 `cuBLASLt` autotuning with isolated stream-serialized 32 MiB `lt_plan_ws` and 256B-aligned `fi/pack-weights-256!` QKV / Gate+Up weight packing.

### 3.5 Composable Fused High-Level Ops, End-to-End Big-O & Auto-Fusion Pass (`lib/ml/fast_infer_fuse.aln`)

Pure `--caps none` single-pass `O(V + E)` auto-fusion pass (Rules F1-F3: `ADD_RMSNORM`, packed QKV+RoPE, FlashAttention `D in {32, 64, 128}`, fused SwiGLU/GEGLU) plus formal per-op symbolic row-identity batch-axis transfer analysis.

### 3.6 Centralized Multi-Arch SM Gate (`ext/ml/rt_cuda_arch.c` / `.h`) & Exact Dispatch Matrix

Single startup probe using strictly lexicographic `(cc_major, cc_minor)` comparison (`rt_arch_may_load`) governing `sm_80` (Ampere), `sm_89` (Ada), `sm_90a` (Hopper exact `9.0`), `sm_100f` (Blackwell `10.x`), and portable fallbacks fail-closed.

---

## 4. Safety Argument, Formal Invariants & Verification Plan

### 4.1 Core Safety Invariants

- **`FGI-1` (Alignment, Strided Injectivity & Alias Firewall):** 256B arena alignment, natural element alignment on views, empty-view bounds, non-overlapping writable strided injectivity, private capture slots, and pre-launch `RT_FFI_E_ALIAS` firewall.
- **`FGI-2` (Static Workspace & Authoritative-cuFFT-First VRAM):** queries `libcufft` `workSize` before packing the private `DT_U8` arena slab; propagates view liveness strictly so external I/O never aliases transients.
- **`FGI-3` (Home-Stream Ordering, `FastDmaRing` Automaton & Weight Snapshots):** immutable home stream, two-tier capture guard (`O(1)` hot vs `O(S_reg)` cold), single-owner `ring_slot.write_active` / `waiter_active`, `Cleaning -> Quarantined` poisoning on fence/restore failures, and pre-validated all-or-nothing weight snapshots.
- **`FGI-4` (Multi-Arch Dispatch Totality):** lexicographic `(maj, min)` ordering never mis-dispatches `sm_90a` or `sm_100f`.
- **`FGI-5` (Fusion & NOLA Structural Safety):** structural use-count/alias/attribute preservation, batch-axis row-identity transfer, and `O(n_fft + out_len)` NOLA bounds.

### 4.2 Lean 4 Formal Proof & Wave-Split Executable C + Alien Proof-to-Code Bridge (`bench/verify/ml/FastGpuInferProofs.lean`)

Init-only Lean 4.36.0 module (`>= 42` public theorems, `0 sorry`, wired into `Makefile` `verify-ml` and `make verify`) paired with fail-closed executable differential bridge `bench/verify/ml/run_fast_infer_bridge.aln`.
The bridge compares Lean `#eval` tables directly against compiled C (`rt_arch_may_load`, `rt_plan_resolve_view`) and compiled `.aln` (`cuda_mem_slots`, `fast_infer_fuse`), plus a deliberate mismatch negative control and generation-keyed `mock_libcuda.c` runtime automaton conformance families A-F.

### 4.3 Numerical Parity, Non-Vacuous 10-Profile Mock-CUDA, & Dedicated ML Sanitizer Gates

Scale-invariant FP32 DSP parity (`<= 1e-5` vs PyTorch/SciPy/`lib/num/fft`), BF16 Transformer parity (`cosine >= 0.9999`), non-vacuous 10-profile BF16+FP8 mock-CUDA dispatch matrix (`cc=(7,5)` through `(12,0)` with failure injection), `make check-ml-sanitizers` (ASan/UBSan + `-Werror`), `ptxas -v` `0` stack / `0` spills, and 4-tool `compute-sanitizer` `0/0/0/0`.

---

## 5. OSS Benchmark Methodology & Pinned Reference Audio-Spectrogram Architecture

### 5.1 Pure-OSS Pinned Reference Architecture (`examples/ml/audio_spectrogram_infer.aln`)

~75-95 line pure-`.aln` Dual-Axis Audio-Spectrogram Transformer: stereo 44.1 kHz GPU `dsp/stft` (`n_fft=2048, hop=512`), 16-band zero-copy `fi/split-bands`, 6 Dual-Axis BF16 Transformer blocks (Small `D=256, d=64`; Large `D=512, d=128`), complex mask head, and GPU `dsp/istft`.

### 5.2 Honest Counterbalanced Benchmark Protocol & Strict Endpoint-Specific Decision Rules

Pure-Alien orchestrator (`bench/ml/run_fast_gpu_infer_bench.aln`) recording hardware/driver/SONAME/precision provenance, Stage-1 parity verification across all PyTorch eager and `torch.compile(mode="max-autotune", fullgraph=True)` rivals on matched serial (`queue_depth = 1`) and pipelined (`queue_depth = 2`) endpoints.

---

## 6. Developer Quickstart & `alien docs` Handoff Plan

### 6.1 The 5 Golden Rules for Fast GPU Inference Out of the Box

1. Use in-process FFI `(fi/open (fi/cfg-default))`, never daemon IPC.
2. Keep STFT/iSTFT/resampling on GPU inside the same `RtCompiledPlan` graph via `ml.gpu_dsp`.
3. Compile once at startup (`fi/compile-graph!` + `fi/warm-shape!`) and reclaim original weight handles.
4. Pack adjacent projections with `fi/pack-weights-256!` for 256B sub-slicing and Phase-1 `cuBLASLt` autotune.
5. Compose high-level fused blocks (`add-rmsnorm`, `qkv-proj`, `flash-attn`, `gated-mlp`) so `fast_infer_fuse` and `rt_cuda_arch` target `sm_80`/`sm_89`/`sm_90a`/`sm_100f` automatically.

### 6.2 Wave-2 Target API Pseudocode (Compile Once at Startup, Replay Per Request)

See the live verified implementation in `examples/ml/audio_spectrogram_infer.aln` and developer quickstart in [`docs/ml.md`](../../ml.md).

---

## 7. Phased Implementation Wave Plan

Landed across Waves 2A (`rt_cuda_arch`, `rt_fast_infer`, `FastDmaRing`, `FastGpuInferProofs.lean`, 10-profile mock-CUDA, sanitizers), 2B (Pure-Alien `.aln -> PTX` GPU DSP + `fast_infer_fuse`), and 2C (pinned Audio-Spectrogram Transformer example, A100/H100 benchmarks, and `docs/ml.md` handoff). Wave 3 (`'sequence` bucketing, masked/varlen FlashAttention) tracked as future scope.

---

## 8. Integration Invariants Deferred to Implementation Waves

Verified modular `.o` translation unit builds (`ML_RT_PACK_PTX=0/1`, GCC + Clang `-Werror`) and compile-time `FastGraphSpec` op exhaustiveness tests during Waves 2A/2B.

---

## 9. Review Resolution Changelog (R1 -> R2 -> R3 -> R4 -> R5 -> R6 -> R7 -> R8 -> R9 -> R10 -> R11 -> R12 -> R13 -> R14 -> R15 -> v16 Approved)

### Round 15 Settlement & Final Approval Decision (`v16`, per `docs/design-review.md` Section 2)

All review findings (`v2` through `v16`) are folded into the specification above; round-by-round history lives in git.
