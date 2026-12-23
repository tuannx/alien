# Pure-Alien Tier P1-B Dual-Arch A100 (`sm_80`) + Hopper H100 (`sm_90a`) Design

## 1. Objective and Scope

Pure-Alien (`.aln -> PTX`, zero non-`.aln` LOC growth) dual-architecture GPU closure for Tier P1-B Batch 1 across all 5 suites (54 benchmark cells) on both Ampere A100 (`sm_80`) and Hopper H100 (`sm_90a`):

- **PR1 Ops (24 cells):** [`lib/ml/cuda_pr1_ops.aln`](../../../lib/ml/cuda_pr1_ops.aln), [`lib/ml/cuda_pr1_ptx_elem.aln`](../../../lib/ml/cuda_pr1_ptx_elem.aln), [`lib/ml/cuda_pr1_ptx_f32.aln`](../../../lib/ml/cuda_pr1_ptx_f32.aln), [`lib/ml/cuda_pr1_ptx_tc.aln`](../../../lib/ml/cuda_pr1_ptx_tc.aln), and new [`lib/ml/cuda_pr1_ptx_sm90a.aln`](../../../lib/ml/cuda_pr1_ptx_sm90a.aln).
  Custom kernels are emitted directly as `.aln -> PTX`, while non-eligible PR1 GEMM and Conv GEMM stages dispatch through [`lib/ml/cuda_cublaslt.aln`](../../../lib/ml/cuda_cublaslt.aln) (cuBLASLt) and are tagged per row in `kernel_backend`.
- **RecSys HSTU (8 cells):** [`lib/ml/cuda_recsys_hstu.aln`](../../../lib/ml/cuda_recsys_hstu.aln) (`sm_80` / `sm_90`) and [`lib/ml/cuda_hstu_sm90a.aln`](../../../lib/ml/cuda_hstu_sm90a.aln) (Hopper `sm_90a` WGMMA 4-stage SW128 + Warp-Specialized `cp.async.bulk` + `mbarrier` on packed `[T, H, D]` buffers).
- **RecSys FusedLN (7 cells):** [`lib/ml/cuda_recsys_fused_ln.aln`](../../../lib/ml/cuda_recsys_fused_ln.aln) (`sm_80` / `sm_90`).
- **RecSys AdamW Fused (8 cells):** [`lib/ml/cuda_recsys_adamw_fused.aln`](../../../lib/ml/cuda_recsys_adamw_fused.aln) (`sm_80` / `sm_90`).
- **RecSys SparseEmb (7 cells):** [`lib/ml/cuda_recsys_sparse_emb.aln`](../../../lib/ml/cuda_recsys_sparse_emb.aln) (`sm_80` / `sm_90` / `sm_90a` with Hopper 128-bit `red.global.add.v4.f32`).

All new kernels, dispatchers, unit tests ([`tests/ml/m42_pr1_cuda_ops_test.aln`](../../../tests/ml/m42_pr1_cuda_ops_test.aln)), and certification tests ([`bench/ml/test_p1b_pure_aln_cert.aln`](../../../bench/ml/test_p1b_pure_aln_cert.aln)) are written in Pure Alien (`.aln`).
So are the RecSys/PR1 benchmark drivers ([`bench/ml/bench_p1b_recsys_pure_aln.aln`](../../../bench/ml/bench_p1b_recsys_pure_aln.aln), [`bench/ml/bench_a100_pr1_ops.aln`](../../../bench/ml/bench_a100_pr1_ops.aln)).
Together they add **0 lines** of non-`.aln` code under [`ext/ml/`](../../../ext/ml/), `src/`, or `tools/` (respecting the non-`.aln` LOC freeze on `ext/ml/`).

## 2. Hopper `sm_90a` Pure-Alien PTX Upgrades

### 2.1 `lib/ml/cuda_pr1_ptx_sm90a.aln`

Two new pure (`--caps none`, `.version 8.4`, `.target sm_90a`) Hopper WGMMA kernels are emitted directly from Alien and auto-dispatched by `lib/ml/cuda_pr1_ops.aln` when `rt/rt-info` reports `sm_90` or `sm_90a` (failing closed on `INFO` errors, missing `sm_arch`, or Hopper load failure, while keeping the existing `sm_80` kernels untouched on Ampere):

- **`pr1_sdpa_full_bf16_d128_sm90a`:** 1-warpgroup (`128` threads, `Br=Bc=64, D=128`, `80 KiB` dynamic SMEM, `0` spills) non-causal BF16 FlashAttention-2 kernel.
  It uses SW128 `cp.async.cg` double-buffered `sK[2]` and `sV[2]`, with `fence.proxy.async.shared::cta` before CTA `bar.sync 0` at every generic-to-async proxy handoff (verified as `FENCE.VIEW.ASYNC.S` in Hopper SASS).
  `S = Q @ K^T` uses ss-form `wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16`; `O += P @ V` uses rs-form `wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16` with `trans_b=1` (zero `sP` SMEM round-trip).
  Register-resident online softmax has equality guards on both the online rescale (`old_max == new_max -> 0.0f`) and score subtraction (`s == m -> 0.0f`).
  It follows the standard FlashAttention-2 numerical contract: accumulates unnormalized FP32 `O = sum(exp((S - m) * scale) * V)` and divides by `l` in the epilogue (finite for finite scores and `Sk * max|V| <= FLT_MAX`).
- **`pr1_gemm_acc_k128_bf16_sm90a`:** 2-warpgroup (`256` threads, `128x128` tile, `100 KiB` dynamic SMEM, `0` spills) accumulating BF16 GEMM (`D = A @ B^T + C` for `K = 128`, `M % 128 == 0`, `N % 128 == 0`, `0 < M, N <= 2^31 - 1`, strict non-aliasing on `a, b, c` vs `d`).
  It overlaps `C` `cp.async.cg` loads directly with 16 WGMMA instructions (ordered by `fence.proxy.async.shared::cta` + `bar.sync 0`) into a 272-byte-strided zero-bank-conflict SMEM epilogue buffer and emits coalesced 128-bit `st.global.cs.v4.b32` streaming stores.
- Both kernels enforce fail-closed PTX prologue traps on `%ntid.{x,y,z}`, `%nctaid.{x,y,z}`, 16-byte pointer alignment, tile divisibility, 31-bit dimension bounds, and 64-bit element length bounds (`p_*_len`).

### 2.2 Hopper `sm_90`/`sm_90a` 128-Bit Vector Atomics in `lib/ml/cuda_recsys_sparse_emb.aln`

- Upgrades `ptx-hdr` to emit `.version 8.1` when targeting `sm_90` or `sm_90a`, and switches `bwd-scatter-adds` on Hopper+ (`sm_90`, `sm_90a`, `sm_100`, `sm_120`) from 4/8 scalar `red.global.add.f32` instructions to 1/2 128-bit `red.global.add.v4.f32` instructions (`REDG.E.ADD.F32x4` in SASS) guarded by a fail-closed 16-byte alignment trap on `d_weights`.
- Exports `rse-fwd-plan-compile-for!` and `rse-bwd-scatter-plan-compile-for!` for explicit architecture dispatch while preserving the existing `sm_80` wrappers.
- On H100, `dlrm_t26_b4096_d64_bf16_train` measures `177.082 us` vs `486.317 us` for single-call packed `F.embedding_bag` (`2.746x` WIN; `dlrm_t64_b1024_d64_bf16_train` measures `134.669 us` vs `411.909 us`, `3.059x` WIN).

## 3. Certification and Verification Contracts

- **Unit Test Gate (`tests/ml/m42_pr1_cuda_ops_test.aln`):** Wired into [`tests/ml/run_ml_tests.aln`](../../../tests/ml/run_ml_tests.aln), verifies structural PTX pins (including `fence.proxy.async.shared::cta`, `%nctaid.z == 1` traps, rescale and score `setp.eq.f32` guards, and `sm_90`/`sm_90a` `red.global.add.v4.f32`), 31-bit dimension guards, and `Pr1Ctx` contracts (`M42_PR1_CUDA_OPS_CPU_PASS`).
- **PTXAS Zero-Spill Gate (`ptxas 12.8 -O3`):** All 274 emitted PTX kernels (`147` `sm_80` + `116` `sm_90` + `11` `sm_90a` WGMMA) assemble with `0` bytes stack frame, `0` bytes spill stores, and `0` bytes spill loads.
- **4-Tool `compute-sanitizer` and Finite-Checked Sampled CPU FP64 Oracle Gate:** `bench/ml/test_p1b_pure_aln_cert.aln` exercises every Pure-Alien PTX kernel family across all 5 suites (fail-closed on Hopper if either `cuda_pr1_ptx_sm90a` kernel fails to load).
  It validates non-constant patterned outputs against finite-checked sampled CPU FP64 oracles (`sdpa_full_bf16_d128 rel_l2=0.006376`, `gemm_acc_k128_sm90a rel_l2=0.003913`, packed `[T,H,D]` `hstu_sm90a` pipe4 and WS `mbarrier rel_l2=0.007509`) and checks `active_handles=0`.
  It passes eager-mode `memcheck`, `racecheck`, `initcheck`, and `synccheck` with `0/0/0/0` errors/hazards on both A100 and H100.
  It separately passes native `ALIEN_CERT_CG_PATCH=1` scratch-captured `PLAN_CG_PATCH` AdamW verification (`s1=1, s2=2, s3=3`, `replays=3`, `cg_patch_live=1`, bit-identical to eager) on both A100 and H100 (excluding the runtime's intentional `cuFuncGetParamInfo` end-of-parameter API probe from sanitizer `memcheck`).
- **Matched Queued Async On-Device CUDA-Event Timing and Whole-Tensor Live Parity Gate:** Both Alien (`rt-plan-run-async` + scratch-captured `PLAN_CG_PATCH` + exact `PLAN_INFO` `dcap=0` and `drep = reps * trials` assertions + alternating SparseEmb fwd/bwd per rep + `ml.cuda_streams`) and PyTorch (`torch.cuda.Event`) queue all `reps` CUDA-Graph replays on-device before synchronizing.
  `trials`, `reps`, and `kernel_backend` are recorded per row.
  [`bench/ml/bench_p1b_pure_aln_pt.py`](../../../bench/ml/bench_p1b_pure_aln_pt.py) (`--mode run_full`) is the standalone hashed orchestrator and scorecard generator:
  - Validates the manifest (`runner_sha256`, recomputed `source_manifest_sha256` and `closure_manifest_sha256`, plus disk hashes when in-tree), and symmetrically validates both Alien and PyTorch canonical cell sets before parity lookup or scoring.
  - Verifies dtypes, declared trial counts, positive finite timing samples (including Hopper supplemental WGMMA timings with `allow_nan=False` serialization), and finite parity.
  - Verifies whole-tensor float64 relative-L2 parity (including exact `f16` decode for `lt_acc_mlp_f16`) across all 54 cells plus the 3 Hopper packed `[T,H,D]` `hstu_sm90a` WGMMA outputs on identical binary inputs.
  - FusedLN parity uses native `F.layer_norm` / `F.rms_norm` on FP32 `h` with FP32 `dh_skip` addition.
  - AdamW parity covers step-1 + exact `step == 3.0` scratch-captured `PLAN_CG_PATCH` replay update-delta, negative control vs step 2, full `m`/`v`/finite `state` beta-power, and FP32-exact `amax` + `next_inv_scale` verification.
- **Non-`.aln` LOC Freeze Gate:** Zero edits under `ext/ml/`, `src/`, `tools/`, or `README.md`.

## 4. Measured Dual-Arch Summary (Provisional Offline-Host PyTorch)

- **H100 (`NVIDIA H100`, `sm_90`, `95.07 GiB`):** `53/54 (98.1%) WIN, 1 TIE, 0 ACTIVE_WIP` (`54/54 = 100.0%` WIN/TIE, `0` losses; `PR1 Ops`: `23/24 WIN, 1 TIE, 0 WIP`; `RecSys`: `30/30 WIN`).
- **A100 (`NVIDIA PG509-210`, `sm_80`, `79.25 GiB`):** `51/54 (94.4%) WIN, 1 TIE, 2 ACTIVE_WIP` (`PR1 Ops`: `22/24 WIN, 1 TIE, 1 WIP`; `RecSys`: `29/30 WIN, 0 TIE, 1 WIP`).

## 5. Active WIP and Open External Items

- **A100 `sdpa_full_bf16` (`0.937x`) and `dlrm_t26_b4096_d64_bf16_train` (`0.868x`):** Tracked as Active WIP on Ampere `sm_80` (both win on Hopper `sm_90a`: `1.084x` and `2.746x`).
- **Pinned Public PyTorch Rerun:** All 6 verified JSONs are marked `"benchmark_status": "provisional_offline_host_pytorch"` until re-run against a pinned public PyPI PyTorch wheel on an internet-connected GPU host.
- **Fused Open-Source HSTU Comparator:** Comparing against fused external HSTU implementations remains tracked as Active WIP alongside the PyTorch eager CUDA-Graph reference.
- **Root `README.md:318` Module Count Sync:** Adding `lib/ml/cuda_pr1_ptx_sm90a.aln` increments live [`lib/ml/`](../../../lib/ml/) modules from `325` to `326`; root `README.md` stays untouched per PR scope and should be synced upstream when landing.
