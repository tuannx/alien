# Pure-Alien Tier P1-B Batch 2B: Dual-Arch A100 (sm_80) and Hopper H100 (sm_90) RecSys E2E and Fullstack Closure

Pure-Alien (`.aln -> PTX`, zero non-`.aln` LOC growth under `ext/ml/`, `src/`, `tools/`, or root `README.md`, and zero `lib/ml/` LOC growth for Batch 2B) dual-architecture certification and benchmark closure for the five end-to-end and fullstack RecSys suites:
`recsys_e2e` (5 cells), `recsys_fullstack` (5 cells), `recsys_fullstack_v2` (5 cells), `recsys_realworld_e2e` (Stages A DLRM-V2 GPU, A HSTU-seq GPU, B GPU checkpoint/resume, C host-CPU INT8/INT4 quantization eval, and D host-CPU 2048-request HTTP serving soak with atomic hot reload), and `recsys` (43 cells: 10 interleaved plan + 33 fused RecSys/seq_ops).

## 1. Architecture and Pure-Alien Changes

- **Unified Dual-Arch Composed Pipeline Harness (`bench/ml/bench_p1b_b2b_pipelines_pure_aln.aln`, `bench/ml/bench_p1b_b2b_pipelines_pt.py`, `bench/ml/test_p1b_b2b_pure_aln_cert.aln`):** Driver covering all 15 cells of three suites.
  `recsys_e2e` is 4-module (PLE + 2L low-rank DCN-V2 + Listwise Self-Attention + Masked BCE); `recsys_fullstack` is 6-module (26-table EmbeddingBag + PLE + 2L DCN-V2 + Listwise Self-Attention + 8x6 MMoE + Masked BCE).
  `recsys_fullstack_v2` is 9-module (26-table EmbeddingBag + PLE + 2L DCN-V2 + Causal HSTU+RAB + Fused RMSNorm+SiLU + Packed SwiGLU + 8x6 MMoE + Masked BCE + Fused AdamW).
  - Auto-detects `sm_80` vs `sm_90` from runtime `INFO` (`sm_arch`), loads PTX kernels in O(1) amortized time via `rt/rt-kernel-load-ptx`, and uses an O(L) zero-suffix-copy single-pass plan tokenizer (`scan-space` / `split-spaces`).
    It eliminates redundant forward recomputation during backward (`rebase-tail` on DCN-V2 and HSTU, saved `h`/`rstd` with `fln-bwd-plan-build` on FLN, saved `gate_probs` on MMoE, fused `LT_GEMM_ACC` gradient accumulation, and exact residual gradient `d_q_tot = d_q_hstu + o_dhstu` for `fullstack_v2`).
    It asserts exact `PLAN_INFO` `dcap=0` / `drep = trials * reps` and `active_handles=0`, and computes O(n) BFPRT median and linear-interpolated `p95`.
  - Shares deterministic non-constant binary inputs between Alien and eager PyTorch CUDA Graphs (no `torch.compile`).
    The PyTorch side uses a pre-built stride-8-aligned fused `aten._scaled_dot_product_efficient_attention` mask with zero math fallback on all 10 `recsys_e2e` and `recsys_fullstack` cells, explicit producer-to-warmup CUDA stream synchronization `s.wait_stream(torch.cuda.current_stream())` before every side-stream warmup, and `torch.optim.AdamW(fused=True, capturable=True)` on `recsys_fullstack_v2` train.
    It records explicit `pt_backend` on every row and enforces strict `\A[0-9a-f]{64}\Z` `fullmatch` manifest verification across all 11 canonical `lib/ml/` sources, 14 closure files, and 3 pinned executables (`alien-ml-rt`, `bench_p1b_b2b_pipelines_pure_aln`, `test_p1b_b2b_pure_aln_cert`).
  - **Dedicated Post-Capture Single-Replay Parity (`15/15` cells):** After warmup and timed trials complete, every cell executes one dedicated post-capture CUDA-Graph replay (`dcap=0`, `drep=1`) into brand-new output buffers.
    On both stateful `recsys_fullstack_v2` train cells, Alien first resets bound optimizer state (`w_gu`, `p_m`, `m_m`, `v_m`, `state`) in-place to exact `t=0` via `COPY_INTO`, executes exactly one replay, and asserts `state.t == 1.0`.
    It then verifies whole-tensor float64 relative-L2 parity on `loss`, `d_wh`, `d_w_emb`, `d_wgu`, `w_gu_updated`, `p_m_updated`, `m_m_updated`, and non-zero step-1 master-weight delta `delta_p_m = p_m_updated - p_m_init`.
- **Dual-Arch Realworld E2E Harness (`bench/ml/bench_recsys_realworld_e2e.aln`, `bench/ml/bench_recsys_realworld_e2e_pt.py`):** Validates `ALIEN_ML_RT_BIN` before creating any temporary workdir, and validates `ALIEN_SERVE_BIN`, `ALIEN_SOAK_CLIENT_BIN`, and `ALIEN_RW_PT_SCRIPT` overrides fail-closed when set to a missing file.
  It passes `--rt-bin` and `--enable-admin` to `serve_recsys` and launches Stage D via positional `argv` to `/bin/sh -c 'echo $$ > "$1"; shift; exec "$@"' _` (zero shell string interpolation).
  It POSIX-quotes and JSON-encodes `repro_cmd` with the actual `backend` and output path, and records GPU hardware metadata, resolved `git_commit` (`3df374e3`), 6-file SHA-256 provenance, and `"benchmark_status": "provisional_offline_host_pytorch"`.
- **Dual-Arch 43-Cell `recsys` In-Process Harness (`bench/ml/bench_gpu_recsys_inproc.aln`, `bench/ml/bench_a100_recsys_inproc.aln`, `bench/ml/recsys/bench_gpu_recsys_plan.aln`, `bench/ml/bench_a100_recsys.aln`):** Fixed `detect-arch!` in `bench_a100_recsys_inproc.aln` to recognize `sm_arch=sm_90`/`sm_100`/`sm_120` from runtime `INFO`, added `--ref-pt` CLI override to `bench_gpu_recsys_inproc.aln`, and honored `ALIEN_ML_RT_BIN` in the RPC drivers.

## 2. Certification and Verification Contracts

- **Dual-Toolchain PTXAS Zero-Spill Gate (`ptxas 12.8 -O3` and `ptxas 13.0 -O3`):** `tests/ml/recsys/m23_cuda_ple_test.aln` (`M23_CUDA_PLE_PASS`) and `tests/ml/gpu/m36_cuda_fused_swiglu_test.aln` (`M36_CUDA_FUSED_SWIGLU_PASS`) each pass `48/48` compiles across `sm_80/86/90/100` with `0` bytes stack frame, `0` bytes spill stores/loads, and `0` warnings under both toolchains.
  They join the previously certified Batch 1 and Batch 2A zero-spill modules (`cuda_recsys_sparse_emb`, `cuda_recsys_cross`, `cuda_listwise_attn_tc`, `cuda_recsys_hstu`, `cuda_recsys_fused_ln`, `cuda_recsys_mmoe`, `cuda_recsys_loss`, `cuda_recsys_adamw_fused`).
- **4-Tool `compute-sanitizer` Gate:** `bench/ml/test_p1b_b2b_pure_aln_cert.aln` passes `memcheck`, `racecheck`, `initcheck`, and `synccheck` (`--error-exitcode 1`) with `0/0/0/0` errors and hazards on both A100 and H100.
  It exercises all 10 composed Pure-Alien PTX modules plus `rc_add2`, with finite non-zero output assertions and `active_handles=0`:
  - `ple_fwd`, `swiglu_train`, `sparse_emb` fwd + bwd scatter, `hstu` causal train with variable `seq_lens`, `fln` RMSNorm+SiLU train, and `adamw_fused`;
  - `recsys_cross` ungated `'none` `rc-cross-fwd` plus `rc-cross-bwd` under BOTH `acc_mode=0` and `acc_mode=3` plus `rc-colsum-s2` and `rc-add2`;
  - `listwise_attn` train at pipeline `l=20` with masked keys, `recsys_mmoe` train checking `mmoe_out`, `mmoe_out1`, and `mmoe_dexp`, and `recsys_loss` BCE.
- **Live Parity Gate:**
  - All 15/15 composed pipeline cells pass whole-tensor float64 relative-L2 parity on both A100 and H100:
    - `<= 0.03` BF16 tensors; `<= 0.005` scalar/weight FP32 tensors.
    - `<= 0.03` for the FP32 `d_w_emb` scatter-gradient buffer accumulating 6 to 9 upstream BF16 layers (measured max `0.011136` A100 / `0.011019` H100).
    - `<= 0.015` for FP32 AdamW step-1 `m_m_updated` and `delta_p_m` derived from BF16 `d_wgu` (measured max `m_m_updated = 0.005018` A100 / `0.004921` H100 and `delta_p_m = 0.004872` A100 / `0.004760` H100).
    - `p_m_updated = 0.000000` rounded to 6 decimals, with `state.t == 1.0` asserted on every train cell.
  - `recsys_realworld_e2e` passes GPU convergence parity (`logloss_diff <= 1.1e-8`, `auc_diff <= 6.1e-8`, `ndcg10_diff = 2.22e-16`), GPU `0.0/0.0` checkpoint resume, host-CPU INT8/INT4 quantization AUC gates, and host-CPU `2048/2048` zero-failure HTTP serving soak with atomic hot reload on both the A100 and H100 hosts.
  - All `43/43` H100 `recsys` cells pass live binary output parity (`<= 3.54e-7` across all 10 interleaved cells against `1e-4` / `1e-2` int8 tolerances; `33/33` PASS on fused cells).

## 3. Measured Dual-Arch Summary (Provisional Offline-Host PyTorch)

- **15-Cell Composed Pipelines (`15 trials x 20 reps`, `1000`-sample independent bootstrap 95% CI, eager PyTorch CUDA Graph baselines as in Section 1):**
  - **H100 (`NVIDIA H100`, `sm_90`, `95.07 GiB`):** `15/15 (100.0%) WIN, 0 TIE, 0 ACTIVE_WIP` (`recsys_e2e`: `5/5 WIN`, `1.127x` to `1.444x`; `recsys_fullstack`: `5/5 WIN`, `1.195x` to `1.823x`; `recsys_fullstack_v2`: `5/5 WIN`, `1.547x` to `2.206x`).
  - **A100 (`NVIDIA PG509-210`, `sm_80`, `79.25 GiB`):** `15/15 (100.0%) WIN, 0 TIE, 0 ACTIVE_WIP` (`recsys_e2e`: `5/5 WIN`, `1.256x` to `1.941x`; `recsys_fullstack`: `5/5 WIN`, `1.255x` to `1.917x`; `recsys_fullstack_v2`: `5/5 WIN`, `1.547x` to `2.333x`).
- **Real-World E2E (`recsys_realworld_e2e`, Stages A-B GPU, Stages C-D host CPU):**
  - **H100 host (`sm_90`):** Stage A DLRM-V2 GPU `5.144x` WIN (`19.36 ms` vs `99.59 ms`, `ll_diff = 3.06e-11`, `auc_diff = 0.0`), Stage A HSTU-seq GPU `2.583x` WIN (`22.92 ms` vs `59.20 ms`, `ll_diff = 3.01e-9`, `auc_diff = 6.10e-8`), Stage B GPU `0.0/0.0` resume, Stage C CPU INT8/INT4 AUC delta `4.51e-5`/`8.09e-6`, Stage D CPU `2048/2048` HTTP soak (`0` failed, `5557.0 rps`, `p99 = 3.80 ms`, hot reload OK).
  - **A100 host (`sm_80`):** Stage A DLRM-V2 GPU `8.371x` WIN (`30.51 ms` vs `255.38 ms`, `ll_diff = 2.02e-9`, `auc_diff = 0.0`), Stage A HSTU-seq GPU `3.492x` WIN (`41.98 ms` vs `146.61 ms`, `ll_diff = 1.09e-8`, `auc_diff = 0.0`), Stages B and C identical to H100, Stage D CPU `2048/2048` HTTP soak (`0` failed, `3301.8 rps`, `p99 = 7.80 ms`, hot reload OK).
- **43-Cell `recsys` Suite (H100 `results_h100_recsys.json`; legacy single-median `> 1.0x` threshold, no bootstrap CI):**
  - **PyTorch Baseline Scope per Family:**
    - Fused `dlrm`, `dcnv2`, `mmoe`, `hstu`, and `seq_ops` (30 cells) compare best-of-6 PyTorch CUDA modes (`eager`, manual CUDAGraph, `torch.compile` default, `max-autotune-no-cudagraphs`, `reduce-overhead`, `max-autotune-no-cudagraphs+CUDAGraph`).
    - `sparse_moe` (3 cells) compares best of 15 PyTorch/Triton candidate modes per cell.
    - Interleaved DLRM inference and HSTU (8 cells) compare best-of-6 modes, while the 2 interleaved DLRM training cells (`dlrm_train_b32`, `dlrm_train_b256`) compare eager mode only (per `bench_gpu_recsys_ref_pt.py`).
  - **H100 (`sm_90`):** `33/43 (76.7%) WIN` (`22/43` unrounded `>= 1.030x`, `11/43` in `(1.000x, 1.030x)` covering unrounded `1.0036x` to `1.02955x`, where `mmoe_b4096_d512_e8_t4_train_f16` is `329.16 / 327.98 = 1.003598x`, displayed rounded as `1.004x`, and `sparse_moe_t4096_e8_k2_infer_f16` is `116.72 / 113.37 = 1.02955x`, displayed rounded as `1.030x`), `10 ACTIVE_WIP`, `43/43 LIVE PARITY PASS`:
    - Interleaved Plan: `10/10 (100.0%) WIN` (`1.029x` to `9.605x`, `max_rel <= 3.54e-7`).
    - Fused RecSys/seq_ops: `23/33 WIN` (`mmoe` `6/6`, `sparse_moe` `3/3`, `dlrm` `5/6`, `seq_ops` `7/10`, `hstu` `1/2`, `dcnv2` `1/6`).
    - Trailing 10 cells labeled `ACTIVE_WIP` (9 vs `torch.compile(max-autotune-no-cudagraphs)+cudagraph`, plus 1 FP32 cell vs `cudagraph`), deferred to a dedicated Hopper `sm_90a` optimization follow-up wave so `lib/` stays strictly frozen for Batch 2B:
      - 5 `dcnv2` cells: `infer_bf16` `42.32 vs 32.19 us`, `train_bf16` `131.63 vs 116.89 us`, `infer_f16` `42.96 vs 32.16 us`, `train_f16` `133.50 vs 118.27 us`, and `infer_f32` `269.75 vs 245.99 us` vs `cudagraph`.
      - 5 near-parity cells: `dlrm_b4096_train_bf16` `0.974x`, `hstu_jagged_b64_s128_l4_infer_bf16` `0.953x`, `seq_bar_silu_bf16` `0.986x`, `seq_bar_silu_f16` `0.989x`, `seq_colsum_f16` `0.975x`.
  - **A100 (`sm_80`, `results_a100_recsys.json`):** Preserved intact from HEAD (`43/43` parity PASS; HEAD records `26 WIN, 4 TIE` across the 30 fused `dlrm`/`dcnv2`/`mmoe`/`hstu`/`seq_ops` rows; live A100 spot-rerun measured `30/30` with `speedup > 1.0x` and `10/10` interleaved parity PASS).

## 4. Benchmark Artifacts and Release Boundary

- **H100 JSONs:** `bench/ml/results/results_h100_recsys_e2e.json`, `bench/ml/results/results_h100_recsys_fullstack.json`, `bench/ml/results/results_h100_recsys_fullstack_v2.json`, `bench/ml/results/results_h100_recsys_realworld_e2e.json`, `bench/ml/results/results_h100_recsys.json`.
- **A100 JSONs:** `bench/ml/results/results_a100_p1b_b2b_pipelines_pure_aln.json` (verbatim combined), `bench/ml/results/results_a100_recsys_e2e_pure_aln.json`, `bench/ml/results/results_a100_recsys_fullstack_pure_aln.json`, `bench/ml/results/results_a100_recsys_fullstack_v2_pure_aln.json`, `bench/ml/results/results_a100_recsys_realworld_e2e.json`, `bench/ml/results/results_a100_recsys.json`.
- **Provisional Offline-Host PyTorch Note:** All new/updated JSON artifacts carry `"benchmark_status": "provisional_offline_host_pytorch"` (offline host PyTorch `2.17.0a0` build). Re-run against a pinned public PyPI PyTorch wheel on an internet-connected GPU host before external or upstream publication.
