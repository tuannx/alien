# Pure-Alien Tier P1-B Batch 2A: Dual-Arch A100 (sm_80) and Hopper H100 (sm_90) RecSys Core Closure

Pure-Alien (`.aln -> PTX`, zero non-`.aln` LOC growth under [`ext/ml/`](../../../ext/ml/), [`src/`](../../../src/), [`tools/`](../../../tools/), or root `README.md`) dual-architecture certification and benchmark closure for the four core RecSys suites (29 canonical cells): `recsys_cross` (7), `recsys_mmoe` (8), `recsys_loss` (6), and `listwise_attn` (8).

## 1. Architecture and Pure-Alien Changes

- **Explicit Multi-Arch Plan Compilers ([`lib/ml/cuda_recsys_cross.aln`](../../../lib/ml/cuda_recsys_cross.aln), [`lib/ml/cuda_recsys_mmoe.aln`](../../../lib/ml/cuda_recsys_mmoe.aln), [`lib/ml/cuda_recsys_loss.aln`](../../../lib/ml/cuda_recsys_loss.aln)):**
  Added explicit target-architecture plan compilers (`rc-dcn-lr-fwd-plan-compile-for!`, `rc-dcn-lr-train-plan-compile-for!`, `rc-bfm-fwd-plan-compile-for!`, `rc-bfm-train-plan-compile-for!`, `rmmoe-fwd-plan-compile-for!`, `rmmoe-train-plan-compile-for!`, `rl-bce-plan-compile-for!`, and `rl-focal-plan-compile-for!`), including `"sm_90a"` support in `cuda_recsys_mmoe.aln`.
  They enable native `sm_90` PTX emission on Hopper H100 while preserving backward-compatible `sm_80` defaults.
- **Zero-Spill Listwise Attention Backward ([`lib/ml/cuda_listwise_attn_tc.aln`](../../../lib/ml/cuda_listwise_attn_tc.aln)):** Removed overly restrictive `.maxnreg` caps (`104`, `192`, `240`) on `lw-tc-bwd-dkv`, deferred epilogue row-index setup (`%r31`/`%r32`/`%p10`/`%p11`) past `L_kvq_done:` for `d in {64, 128}`, and recomputed `%r7` (`%ctaid.z << 5`) at `L_kvq_done:` for `d = 64`.
  This eliminates all register spills across `sm_80`, `sm_86`, `sm_90`, `sm_100`, and `sm_120` under both toolchains (see the PTXAS Zero-Spill Gate in Section 2).
  `pma_32x256_d128_bf16_train` reaches `1506.50 us` (`1.327x` WIN) on H100 and `2232.97 us` (`1.489x` WIN) on A100.
- **Unified Dual-Arch Benchmark, Parity, and Certification Suite ([`bench/ml/bench_p1b_b2a_pure_aln.aln`](../../../bench/ml/bench_p1b_b2a_pure_aln.aln), [`bench/ml/test_p1b_b2a_pure_aln_cert.aln`](../../../bench/ml/test_p1b_b2a_pure_aln_cert.aln), [`bench/ml/bench_p1b_b2a_pure_aln_pt.py`](../../../bench/ml/bench_p1b_b2a_pure_aln_pt.py)):** Exercises all 29 canonical cells with:
  - strict CLI parsing before CUDA init, O(1) amortized content-hashed PTX loading via `rt/rt-kernel-load-ptx`, and `PLAN_CG_PATCH` + queued async `rt-plan-run-async` CUDA-Graph replay timing via `ml.cuda_streams`;
  - exact `PLAN_INFO` `dcap=0` and `drep = reps * trials` assertions, finite positive sample guards, unified linear-interpolated `p95` matching `numpy.percentile(xs, 95)`, and `allow_nan=False` serialization;
  - strict checkout and bundle manifest verification (`\A[0-9a-f]{64}\Z` `fullmatch` SHA-256 validation, all 6 canonical sources, all 9 canonical closure files, and executable binary SHA-256 hashes for `alien-ml-rt` and `bench_p1b_b2a_pure_aln`);
  - explicit `pt_backend` logging per row (`aten._scaled_dot_product_efficient_attention` with stride-8-aligned mask on all 8 `listwise_attn` cells with zero math fallback, and `eager_cudagraph` on the remaining 21 cells);
  - whole-tensor float64 relative-L2 parity against all 104 post-replay zeroed-buffer eager PyTorch CUDA-Graph outputs on identical binary inputs (no `torch.compile`, verifying in-graph FP32 `lse` by `rel_l2 <= 0.005`, `max_abs <= 0.05`, and independent FP32 `logsumexp` oracle).

## 2. Certification and Verification Contracts

- **Unit Tests:** These existing tests all pass cleanly:
  - [`tests/ml/recsys/m24_cuda_recsys_cross_test.aln`](../../../tests/ml/recsys/m24_cuda_recsys_cross_test.aln) (`M24_CUDA_RECSYS_CROSS_PASS`).
  - [`tests/ml/recsys/m25_cuda_listwise_attn_test.aln`](../../../tests/ml/recsys/m25_cuda_listwise_attn_test.aln) (`M25_CUDA_LISTWISE_ATTN_PASS`, verified under both `ptxas 12.8` and `ptxas 13.0`: `972/972` zero-spill compiles across `sm_80..sm_120`, live GPU FP64 parity, NaN-poison masking, A/B/A CUDA Graph replay, and 719 traps).
  - [`tests/ml/recsys/m27_cuda_recsys_loss_test.aln`](../../../tests/ml/recsys/m27_cuda_recsys_loss_test.aln) (`M27_CUDA_RECSYS_LOSS_PASS`, `28/28` `ptxas`).
  - [`tests/ml/recsys/m29_cuda_recsys_mmoe_test.aln`](../../../tests/ml/recsys/m29_cuda_recsys_mmoe_test.aln) (`M29_CUDA_RECSYS_MMOE_PASS`, `48/48` `ptxas`).
- **PTXAS Zero-Spill Gate (`ptxas 12.8 -O3` and `ptxas 13.0 -O3`):** All `972/972` `m25` listwise attention compiles across `sm_80`, `sm_86`, `sm_90`, `sm_100`, and `sm_120`, plus `48/48` `recsys_mmoe` and `28/28` `recsys_loss` compiles for their target architectures, assemble with `0` bytes stack frame, `0` bytes spill stores, and `0` bytes spill loads.
- **4-Tool `compute-sanitizer` and Finite-Checked Sampled CPU FP64 Oracle Gate:** `bench/ml/test_p1b_b2a_pure_aln_cert.aln` launches and CPU-FP64-oracle-verifies all four families: TensorCore BFM BF16 train plus directly launched DCN-v2 `rc-cross-fwd`/`rc-cross-bwd`/`rc-colsum-s2` kernels, MMoE BF16 fwd+bwd, BCE F32 + Focal BF16 loss, and Listwise Self D=64 + variable-length masked PMA D=128 TensorCore train.
  It asserts `active_handles=0` and passes `memcheck`, `racecheck`, `initcheck`, and `synccheck` (`--error-exitcode 1`) with `0/0/0/0` errors and hazards on both A100 and H100.
- **Live Whole-Tensor Parity Gate:** All 29 cells and all 104 dumped output tensors pass float64 relative-L2 parity (`<= 0.03` BF16, `<= 0.005` FP32; measured max `0.005310` on BF16 outputs, `0.000000` on FP32 outputs inside BF16 cells, and `0.000001` on pure FP32 cells across both A100 and H100).
  The gate checks exact equality between dumped `alien_*.bin` files and reference keys.
  All 104 references come directly from post-replay zeroed-buffer PyTorch CUDA-Graph outputs, including matched FP32 `gate_probs`, in-graph `task_stats`, and in-graph FP32 `lse` from fused `aten._scaled_dot_product_efficient_attention` (checked as in Section 1).

## 3. Measured Dual-Arch Summary (Provisional Offline-Host PyTorch)

- **Protocol:** `15 trials x 25 reps` (`50 reps` for `recsys_loss`) queued async on-device CUDA-event CUDA-Graph replay timing against eager PyTorch CUDA Graphs (without `torch.compile`, using fused `aten._scaled_dot_product_efficient_attention` with stride-8-aligned mask on all 8 `listwise_attn` cells); `1000`-sample bootstrap 95% CI (`WIN` iff `ci95_lo > 1.0`, `TIE` iff `ci95_lo <= 1.0 <= ci95_hi`, `ACTIVE_WIP` iff `ci95_hi < 1.0`).
- **H100 (`NVIDIA H100`, `sm_90`, `95.07 GiB`):** `29/29 (100.0%) WIN, 0 TIE, 0 ACTIVE_WIP` (`recsys_cross`: `7/7 WIN`, `1.104x` to `1.493x`; `recsys_mmoe`: `8/8 WIN`, `1.027x` to `3.756x`; `recsys_loss`: `6/6 WIN`, `2.227x` to `3.870x`; `listwise_attn`: `8/8 WIN`, `1.303x` to `2.478x`).
- **A100 (`NVIDIA PG509-210`, `sm_80`, `79.25 GiB`):** `29/29 (100.0%) WIN, 0 TIE, 0 ACTIVE_WIP` (`recsys_cross`: `7/7 WIN`, `1.032x` to `1.672x`; `recsys_mmoe`: `8/8 WIN`, `1.146x` to `2.912x`; `recsys_loss`: `6/6 WIN`, `2.298x` to `3.638x`; `listwise_attn`: `8/8 WIN`, `1.416x` to `2.411x`).

## 4. Benchmark Artifacts and Release Boundary

- **H100 Suite JSONs:** [`bench/ml/results/results_h100_recsys_cross.json`](../../../bench/ml/results/results_h100_recsys_cross.json), [`bench/ml/results/results_h100_recsys_mmoe.json`](../../../bench/ml/results/results_h100_recsys_mmoe.json), [`bench/ml/results/results_h100_recsys_loss.json`](../../../bench/ml/results/results_h100_recsys_loss.json), [`bench/ml/results/results_h100_listwise_attn.json`](../../../bench/ml/results/results_h100_listwise_attn.json).
- **A100 Combined JSON (verbatim runner output):** [`bench/ml/results/results_a100_p1b_b2a_pure_aln.json`](../../../bench/ml/results/results_a100_p1b_b2a_pure_aln.json).
- **Provisional Offline-Host PyTorch Note:** All five JSON artifacts carry `"benchmark_status": "provisional_offline_host_pytorch"` (offline host PyTorch `2.17.0a0` build). Before external or upstream publication, re-run on an internet-connected GPU host against a pinned public PyPI PyTorch wheel.
