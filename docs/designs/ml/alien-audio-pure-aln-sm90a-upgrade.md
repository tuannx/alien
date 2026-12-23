# AlienAudio-GPU Deep Hopper (`sm_90a`) Pure-Alien Upgrade & Dual-Arch Re-Certification

- Status: Approved
- Target Branch: `alien-audio-pure-aln` (local snapshot `b9c0c1f21b07591c4b493448f21b5f50c49ed2f6` of `origin/main` `662aae8aaa6e822cf7ce2954bf89368ea444cf03`)
- Scope: 100% Pure-Alien (`.aln -> PTX`) upgrades limited to:
  - `lib/audio_gpu_ptx_*.aln` and `ext/ml/audio_gpu/{audio_drv.aln,audio_layout.aln,audio_lt_cache.aln,audio_pipeline.aln,audio_engine.aln,audio_ptx_mod.aln}`.
  - Pure-Alien certification/differential tests in `bench/ml/audio_gpu/` and `tests/ml/llm/m34_audio_gpu_ptx_test.aln`.
  - A minimal `<= 902` LOC and `<= 48,562` B update to `bench/ml/audio_gpu/bench_whisper_v3_e2e.py`.
  - Refreshed scorecards `bench/ml/audio_gpu/certified_{a100_sm80,h100_sm90a}.json` and `docs/ml-audio-gpu.md`.
- Zero edits to `src/`, `tools/`, `lib/ml/`, `README.md`, `docs/README.md`, `bench/perf_guard/budgets.json`, or any `.c`/`.h`/`.cu`/`.cuh` files.
- `docs/designs/README.md` keeps its existing `22 docs` heading anchor: `docs/README.md:93` links `#alien-ml--gpu-docsdesignsml-22-docs`, and `docs/README.md` stays untouched so `sync-doc-links --check` remains 0-error.

## 1. Motivation & Baseline Gap Analysis

`origin/main` already ships a 100% Pure-Alien `AlienAudio-GPU` Whisper-large-v3 engine (`ext/ml/audio_gpu/*.aln` + `lib/audio_gpu_ptx_*.aln`, zero `.cu`/`.cuh`/`.c`/`.h`) that beats HuggingFace PyTorch Eager and CTranslate2. Four concrete gaps remain before full dual-architecture certification:

1. **Historical H100 Scorecard Caveat:** `docs/ml-audio-gpu.md` explicitly flags `bench/ml/audio_gpu/certified_h100_sm90a.json` as an un-revalidated "Historical Pre-Upgrade Snapshot" captured before the 4-call counterbalanced A-B-B-A, exact paired sign-test, feature-matched HF boundary, and `gate_b_status` schema upgrade (its HF rows timed Alien from host PCM rather than feature-matched input).
2. **Historical Hopper Target Gap vs External `.cu` Certification Snapshot:** The external read-only `.cu` certification snapshot (`../ref_cu_spec/certified_h100_sm90a.json`, SHA-256 `ae4d439ad797d3ef1a0710d0a077819b1423dff4b21aea467a73ad80b6abf21b`) records `W1 = 192.5 ms`, `W2 = 266.1 ms`, `W3 = 464.5 ms`, `W4 = 906.5 ms`.
   The historical Pure-Alien H100 snapshot (`209.2 / 275.7 / 505.3 / 1035.9 ms`) shows raw deltas of `+8.67%`, `+3.61%`, `+8.78%`, and `+14.27%`.
   These historical `.cu` latencies are explicit engineering targets; each optimization is validated empirically via matched per-change profiling and Pareto speed-vs-size reporting.
3. **Incomplete A100 Coverage & Missing `torch.compile` / Parity Rigor:** `bench/ml/audio_gpu/certified_a100_sm80.json` ran on a 40 GiB A100 (skipping `W4 B=32`), passed with `58/64` Beam-5 tokens without verifying Alien's native length-normalized `seq_scores_f32`, ran no live all-row `W3`/`W4` token parity on the exact timed execs, lacked a live `torch.compile` baseline, and lacked on-disk SHA-256 provenance plus observed exec-launch verification.
4. **Fresh Dual-Arch Gate S and Gate Z Evidence:** Both A100-80GB and Hopper H100 `sm_90a` require fresh fail-closed 4-tool `compute-sanitizer` (Gate S) AND fresh 2-layer zero-post-`READY`-allocation (Gate Z) sweeps matching the upgraded Pure-Alien build and mechanically covering every reachable READY-path execution mode and `AgPlanCache` key independently in each instrumentation layer and sanitizer tool.

## 2. Static Bottleneck Hypotheses (To Be Validated Empirically Per Change)

Static PTX and pipeline inspection identifies five candidate optimization levers (each treated as a hypothesis validated with matched before/after profiling and Pareto size-vs-speed deltas):

1. **Eager CPU Dispatch of Encoder + Cross-KV (~391 ops for W1-W3, ~409 ops for W4):** Only the autoregressive decoder step loop is captured in a CUDA Graph today; Conv1, Conv2, 32 encoder layers, final encoder LN, and 32 cross-KV projection + scatter pairs launch eagerly per call.
2. **Rolled K-Loops & Barrier-Heavy MR-LN in Decode Multi-Row GEMV (`R in {1, 2, 4, 5, 8}`, affecting W1-W3, not W4 `R=32`):** `ag_dec_ln_gemv_mr_*`, `ag_dec_res_gemv_mr_*`, `ag_lm_head_mr_*`, and `ag_dec_fc2_mr_*` execute rolled 5-step (`K=1280`) and 10-step (`K=5120`) loops with default `.ca` weight loads (zero software-pipelined prefetch).
   `ag_dec_ln_gemv_mr_*` additionally performs 15 scalar `b16` loads and 6 `bar.sync` barriers per row (`48` barriers at `R=8`) into `40,960 B` FP32 SMEM (`ag_lm_head_mr_*` already stores `s_x` as packed FP16 `u32`).
3. **Scalar Multi-Barrier Elementwise/Norm Kernels on W3/W4:** `ag_layernorm_kernel_{0,1}` processes 1 row per 256-thread CTA using 30 scalar `b16` memory ops, 6 `bar.sync` barriers, and `atom.shared.or`, across **3.12M** encoder LN rows in W4 (`(32 * 2 + 1) * 1500 * 32`) plus ~6,144 decoder LN launches.
   `ag_residual_add_kernel_{0,1}`, `ag_gelu_pos_kernel`, `ag_qkv_split_kernel`, `ag_cross_kv_scatter_kernel`, and `ag_f16_to_f32_logits_kernel` likewise issue scalar 16-bit loads/stores instead of 128-bit `v4.u32` vector ops.
4. **Fixed `split_k = 32` Cross-Attention & Unpipelined KV Loops on W4 (`R_phys = 32`):** At `R_phys = 32`, `split_k = 32` launches 20,480 one-warp CTAs per layer (grid size divided by the theoretical `132 * 32 = 4,224` CTA residency ceiling on H100 is `4.85`, requesting ~10.90 GB of partial stores alone across 63 decode steps x 32 layers before merge reads) with a rolled 1-step-at-a-time KV loop.
5. **Un-Autotuned cuBLASLt Heuristics & Redundant FA3/FA2 Boundary Predicates:** `audio_lt_cache.aln` queries only 4 heuristics and picks the first valid candidate without empirical timing; `ag_fa3_sm90a_encoder_kernel` runs 32 bounds comparisons (`setp.lt.s32`) and 64 mask selects (`selp.f32`) per tile on all 12 KV tiles even though tiles `0..10` (`0..1407`) are strictly interior.

## 3. Pure-Alien Optimization Architecture & Exact Contracts

All upgrades preserve the exact public C11 ABI in `ext/ml/audio_gpu/audio_c_abi.aln` (`AgConfig` 64 B, `AudioArenaPlan` 256 B with digest over bytes `0..223`, `AgTranscribeReq` 120 B, `AgFeatureBenchReq` 80 B, **`AgTranscribeOut`** 80 B), exact Class 1b `!isfinite` fault propagation, exact Class 3 fatal-latch custody, and zero post-`READY` C-heap/CUDA allocations (Gate Z).

### 3.1 Software-Pipelined Unrolled Decode MR-GEMV & Warp-Per-Row Fused LN (`lib/audio_gpu_ptx_decode_gemv.aln`)
- **Upfront 5x-MLP Streaming Weight Loads (`W` only) & 3-Stage Pipelined `fc2`:** Fully unroll all 5 K-steps (`K=1280`) in `ag_dec_ln_gemv_mr_*`, `ag_dec_res_gemv_mr_*`, and `ag_lm_head_mr_*`, issuing all 5 `ld.global.cs.v4.u32` streaming weight loads upfront (5x memory-level parallelism, reusing dead LN registers).
  Fully unroll the 10-step `K=5120` loop in `ag_dec_fc2_mr_*` with a 3-stage software-pipelined ring buffer.
  Use `.cs` strictly on large weight matrices `W` and the LM-head table (never `.cs` on activations `X` or KV caches), preserving exact per-lane FMA accumulation order.
- **Parallel Warp-Per-Row 128-bit Fused LayerNorm in `ag_dec_ln_gemv_mr_<R>_<MODE>` (`R in {1, 2, 4, 5, 8}`):**
  - Assign warps `0..R-1` to normalize rows `0..R-1` in parallel (`D=1280 = 32 lanes * 40 elements = 5 * ld.global.v4.u32` per lane, held as 20 packed-FP16 `u32` registers). Each active warp computes mean and variance via butterfly warp shuffles (`shfl.sync.bfly.b32`, zero inter-warp barriers), uses `rsqrt.approx.f32` (consistent with `ag_layernorm_kernel_{0,1}`), rounds to FP16, and writes packed FP16 `s_x` via `st.shared.v4.u32` (`20,480 B` at `R=8`, halving SMEM from `40,960 B`).
  - **Barrier Convergence (`synccheck`):** Warps `R..7` skip normalization and **all 8 warps unconditionally reach the single `bar.sync 0` BEFORE any `n >= N` early exit**, guaranteeing zero barrier divergence.
  - **Numerical Contract:** Changing from 256-thread strided accumulation to 32-lane warp-butterfly accumulation changes FP32 reduction order (not bit-identical to the prior build). We verify against an output-FP16-rounded FP32 reference oracle (`<= 1 ULP` in FP16 for normalized outputs, plus exact end-to-end 64/64 greedy token parity and Beam-5 token + bounded length-normalized score parity).

### 3.2 Per-Kernel 128-bit Vectorization Contracts & Exact Launch Grids (`lib/audio_gpu_ptx_mel_conv.aln`, `lib/audio_gpu_ptx_decode_gemv.aln`, `ext/ml/audio_gpu/audio_pipeline.aln`)
All 6 vectorized kernels preserve exact 16-byte alignment (Whisper hidden/projection widths 1280, 2560, 3840, 5120, 51968 and `Dh=64` are exact multiples of 8 FP16 = 16 B), exact per-kernel existing semantics, and updated launch grids in `audio_pipeline.aln`:
- `ag_layernorm_kernel_{0,1}`: 8 rows per 256-thread CTA (1 warp = 1 row of `D=1280`), 5x `ld.global.v4.u32` / `st.global.v4.u32` held as 20 packed-FP16 `u32` registers, 0 SMEM, 0 `bar.sync`, `vote.sync.any.pred` + lane-0 `atom.global.exch` fault reporting, consistent `rsqrt.approx.f32`.
  Clamp selection (`_0` = **unclamped**, `_1` = **clamped**) and residual-delta fusion (`p_del != 0`) are strictly **independent** across both variants (`audio_gpu_ptx_mel_conv.aln:541-688`, `audio_pipeline.aln:467,479,690,700`):
  - When `p_del == 0` (either `_0` or `_1`): dead row (`row_live == 0`) zeros output; checks input elements for `!isfinite` before stats, and checks final FP16-rounded LN output for `!isfinite`.
  - When `p_del != 0` (either `_0` or `_1`): dead row (`row_live == 0`) zeros output; checks **delta** for `!isfinite` BEFORE clamping; adds `x + delta` plus optional delta bias `p_db` when non-null (before clamping, matching `audio_gpu_ptx_mel_conv.aln:607-617`); applies `clamp-enc` iff `_1`.
    It then rounds the residual to FP16 and checks the **rounded residual** for `!isfinite` (writing `0.0` to the residual slot when nonfinite, matching live PTX).
    It writes the rounded residual back before stats, computes LN stats over the rounded residual, and checks the **final FP16-rounded LN output** for `!isfinite`.
  - Differential test matrix explicitly tests **both `_0` and `_1` with `p_del == 0` AND `p_del != 0`** (including a nonzero `p_db` delta-bias case), verifying exact fault flags AND exact residual writes (including `0.0` writeback on nonfinite rounded residual, NaN/Inf in each input, finite overflow under clamping, and dead rows), plus output-FP16-rounded FP32 oracle (`<= 1 ULP` FP16). Launch grid: `cdiv(nr, 8)` CTAs x `256` threads.
- `ag_residual_add_kernel_{0,1}`: 8-FP16 `v4.u32` vector loads/stores (1 warp = 1 row of 160 vectors, 8 rows/CTA = 256 threads). Preserves exact existing semantics (`audio_gpu_ptx_mel_conv.aln:693-752`): dead rows return **without storing** (NOT zeroing!), and the clamped variant checks delta and rounded output for `!isfinite` exactly as the scalar kernel does. Verified via **bit-exact** differential test (`0` differing bits vs scalar kernel). Launch grid: `cdiv(nr, 8)` CTAs x `256` threads.
- `ag_gelu_pos_kernel`: 8-FP16 `v4.u32` per thread (`cols in {1280, 5120}`), preserving exact per-lane input-nonfinite zeroing before GELU/pos and exact erf GELU polynomial. Verified via **bit-exact** differential test (`0` differing bits). Launch grid: `cdiv((nr * cols) / 8, 256)` CTAs x `256` threads.
- `ag_qkv_split_kernel`: 8-FP16 `v4.u32` per thread (8 vectors per `Dh=64` head, never crossing Q/K/V boundaries at 1280/2560). Verified via **bit-exact** differential test (`0` differing bits). Launch grid: `cdiv(b * s * 480, 256)` CTAs x `256` threads.
- `ag_cross_kv_scatter_kernel`: 8-FP16 `v4.u32` per thread (8 vectors per `Dh=64` head, never crossing K/V boundary at 1280). Verified via **bit-exact** differential test (`0` differing bits). Launch grid: `cdiv(b * 480000, 256)` CTAs x `256` threads.
- `ag_f16_to_f32_logits_kernel`: `ld.global.v4.u32` (8 FP16) -> 2x `st.global.v4.f32` (8 FP32, `51968` divisible by 8). Preserves exact existing semantics (`audio_gpu_ptx_decode_gemv.aln:479-491`): no `row_live` or fault parameter, widens FP16->FP32 preserving nonfinite bit semantics unchanged. Verified via **bit-exact** differential test (`0` differing bits). Launch grid: `cdiv(r_phys * 6496, 256)` CTAs x `256` threads.

### 3.3 Bounds-Safe Software-Pipelined Flash-Decode & Architecture-Aware Adaptive Split-K (`lib/audio_gpu_ptx_flash_decode.aln`, `ext/ml/audio_gpu/audio_pipeline.aln`)
- **L2-Friendly Cache Policy (No `.cs` on KV Cache):** Keep default `.ca` loads for both Cross-KV (shared across all 5 beams in `W2`) and Self-KV (re-read every step). Reserve `.cs` exclusively for streaming GEMV/LM-head weight reads in Section 3.1.
- **Bounds-Safe 4x-Batched Block-of-4 Software Pipeline & 4-Warp/CTA Packing (`memcheck=0`):**
  - Pack 4 warps per 128-thread CTA in `ag_dec_cross_attn_splitk_kernel`, `ag_dec_self_attn_splitk_kernel`, and `ag_dec_splitk_merge_kernel` (doubling hardware SM warp occupancy from 32 to 64 warps/SM on A100 and H100).
  - In `ag_dec_cross_attn_splitk_kernel`, execute a bounds-safe 4x-batched block-of-4 loop strictly while `t + 4 <= t1` (issuing 8 KV loads upfront and performing 1 shared online-softmax rescale per 4 timesteps), followed by a clean scalar tail for the remaining `0..3` timesteps (zero OOB reads at `t = 1499` or `t1 - t0 < 4`).
  - In `ag_dec_self_attn_splitk_kernel`, guard the 4x-batched path strictly to `beam == 1` (contiguous single-lane layout) and preserve exact `anc[r * 448 + t]` ancestry lookup for `beam > 1`.
  - Vectorize `ag_dec_splitk_merge_kernel` with warp-coalesced `ld.global.v2.f32` and 4x-batched `split_o` loads.
- **Adaptive Cross-Attention `split_k` by `R_phys` (Self-Attention `sk = 4` Unchanged):**
  - Compute `sk` via a single shared `cross-splitk-for-r` helper in `audio_pipeline.aln` (`sk = 32` for `R_phys <= 5`, `16` for `R_phys <= 8`, `8` for `R_phys > 8`) passed identically to BOTH `launch-cross-splitk!` and `launch-splitk-merge!` on both MR and general decoder paths (always `sk <= 32`, fitting within the unchanged pre-allocated `so`/`sml` arena).

### 3.4 Hopper `sm_90a` FA3 & Ampere `sm_80` FA2 Interior-Tile Fast Paths (`lib/audio_gpu_ptx_fa3_sm90a.aln`, `lib/audio_gpu_ptx_fa2_sm80.aln`)
- **Hopper FA3 (`ag_fa3_sm90a_encoder_kernel`, `S = 1500, Bc = 128`):**
  - Constant interior-tile fast path applies **strictly to FA3**: for `t < 11` (`col_base <= 1280`, `col_base + 127 <= 1407 < 1500`), skip the 32 bounds comparisons (`setp.lt.s32 1500`) and 64 mask selects (`selp.f32`) while **keeping Class 1b `!isfinite` checks active on all 64 interior elements** (un-ANDed from bounds predicates). Execute the masked tail block strictly on `t = 11` (`cols 1408..1535`).
  - Tile-0 rescale skip: `%o0..%o31` are explicitly zero-initialized at the start of every persistent work item; on `t == 0`, skip the redundant `O *= 0` rescale loop while preserving identical first-tile softmax and fault state.
  - **Strict Two-Sided Register-Pool & Gate P Invariants (NO `.maxnreg` Workaround):** Do NOT add `.maxnreg` (which `lib/gpu_verify_sm90a.aln:136-140` forbids alongside `setmaxnreg.dec`/`.inc`).
    Require BOTH `ptxas` 12.8 AND `ptxas` 13.0 to compile the modified FA3 kernel spill-free (`0` stack, `0` spills) with exact `round_up_8(raw_regs) == 168` (`161 <= raw_regs <= 168`), zero `bra.uni`, `384` threads, and `114,752 B` dynamic SMEM.
    Keep exact `60` (`sm_80`) / `61` (`sm_90a`) entry counts, `--caps none` purity, every `lib/*.aln <= 2,000` LOC, and exact SASS thresholds (`>= 64 HMMA.168 + 11 LDGSTS` per `ag_fa2_sm80_{0,1}`; `>= 12 HGMMA + 3 UTMALDG + 2 USETMAXREG` in `ag_fa3_sm90a_encoder_kernel`).
    If either toolkit fails `round_up_8(raw_regs) == 168` or spills, retain the existing certified FA3 PTX path unchanged rather than landing the fast path.
- **Ampere FA2 (`ag_fa2_sm80_0` non-causal & `ag_fa2_sm80_1` causal, `Bc = 64`, dynamic `S_kv_real`):**
  - Never apply Hopper's static `t < 11` predicate to FA2.
  - In `ag_fa2_sm80_0` (non-causal): interior iff `(tk * 64 + 64) <= S_kv_real` (at `S = 1500`, tiles `0..22` interior, tile `23` tail).
  - In `ag_fa2_sm80_1` (causal): interior iff `(tk * 64 + 64) <= S_kv_real` AND `(tk * 64 + 63) <= (q_base + warp * 16)`; all diagonal and tail tiles run the full causal+bounds mask unchanged. Keep valid-lane `!isfinite` checks on all interior tiles.

### 3.5 Pre-READY Encoder + Cross-KV CUDA Graph Capture & Deterministic cuBLASLt Selection (`ext/ml/audio_gpu/{audio_drv.aln,audio_layout.aln,audio_lt_cache.aln,audio_engine.aln,audio_pipeline.aln}`)
- **Disjoint Off-Heap Engine Layout inside `ENG-SIZE = 16,384` (`audio_layout.aln`, `AgPlanCache` header UNCHANGED):**
  - `ENG-NUM-ENC-GRAPHS` at `+200` (u64, free scalar header slot inside `+0..+255`).
  - `ENG-EV-START` at `+208` and `ENG-EV-STOP` at `+216` (u64, free disjoint scalar slots inside `AgEngine` `+0..+255`; **zero overlap with `AgPlanCache` `+32` `htab[1024]`**, leaving `AgPlanCache` layout untouched and asserting all 4 initial hash slots stay uncorrupted).
  - `ENG-ENC-GRAPHS-OFF` at `+4800` (`7 * 32 = 224 B`, occupying `+4800..+5023`, strictly disjoint from `Graphs[14]` `+1536..+1983`, `TMAP-BKT[7]` `+2048..+2103`, `TMAPS[7]` `+2112..+4799`, and `WEIGHTS` `+5120..+13399`). Each 32-byte entry stores `+0 b_bkt`, `+4 reserved`, `+8 valid`, `+16 graph`, `+24 exec`.
  - Buckets come directly from `collect-batch-buckets(max_b)` (covering power-of-2 buckets plus any non-power-of-2 `max_b`, `<= 7` entries).
- **Exact Pre-READY Initialization Order (`audio_engine.aln`, zero `initcheck` reads, zero Mel/TMA clobber, zero capture-time lazy allocs):**
  1. Allocate `slab`, `host_stage`, `stream`, `lt_handle`, load PTX module, bind weight/persist pointers.
  2. Zero-initialize `A_slab` via `cuMemsetD8Async(slab, 0, slab_b, st)` and drain via `cuStreamSynchronize(st)` (so `A_slab` is 100% initialized BEFORE `lt-cache-build!` and BEFORE Mel/TMA device tables are uploaded).
  3. Run `lt-cache-build!` with scratch buffer `sc >= 4,096 B` (`hres` at `sc + 64` for `16 * 96 = 1,536 B` ending at `sc + 1600`, completely disjoint from `chk` at `sc + 2048`), performing inline empirical autotuning over the live `hres[0..ret_cnt-1]` array before `sc` is freed:
     - Add `cuEventCreate`, `cuEventDestroy_v2`, `cuEventRecord`, `cuEventSynchronize`, `cuEventElapsedTime` externs in `audio_drv.aln`.
     - Create `(ev_start, ev_stop)` immediately into `ENG-EV-START (+208)` and `ENG-EV-STOP (+216)`. On the success path, drain the stream and destroy both events immediately at the end of `lt-cache-build!` BEFORE graph capture (clearing each slot strictly when `cuEventDestroy_v2 == 0`); on any failure, retain custody in `unwind-engine!` until destroyed or promoted to Class 3 quarantine (preserving the strongest fatal scope). Test partial event creation and teardown.
     - Validate every candidate `i in 0..ret_cnt-1` via `cublasLtMatmulAlgoCheck` against the existing 32 MiB workspace cap (`AG-CUBLAS-WS-BYTES`), production-compatible operand alignment, and exact epilogue (`LT-EPILOGUE-DEFAULT` vs `LT-EPILOGUE-BIAS`), establishing the actual first valid cached fallback (`best_idx`, which need not be `#0`).
     - **Deterministic Hot-Key Selection Rule (`<= 12` keys):** Autotune strictly the engine's largest-M hot keys with `> 1` valid candidate: the `max_b` encoder bucket (`QKV`, `O`, `FC1`, `FC2`, `Cross-KV` = 5 keys), `conv1`/`conv2` (2 keys), and if `max_b > 8` the `r_phys = max_b` decode GEMMs (`<= 5` keys).
       That yields strictly `<= 12` deterministic keys total, evaluating at most the top `<= 6` valid candidates per hot key (`1` warmup + `3` timed runs = `<= 288` timed launches).
       The measured target is `< 0.5 s` normal, empirically verified on both A100 and H100 and feasible under `compute-sanitizer` using the exact same code path.
     - **Fixture Smoke Check, Disjoint Host Reference Slice & Cross-Process Equivalence:** Reuse the exact bounds-checked production operand buffers from `lt-cache-warmup!` (`A/B/C` inside `slab` work/weights regions, plus valid aligned `LT-DESC-BIAS-PTR = slab + PL-WEIGHTS-OFF` for biased keys).
       Fill them by generating one `4 MiB` deterministic hash-derived FP16 tile in `host_stage` (mixed signs and mixed exponents exposing summation-order divergence), copying it once to GPU, and replicating across operand spans via `cuMemcpyDtoDAsync`.
       Re-zero reused `host_stage` ranges only after completion is proven, so `host_stage` remains 100% zero-initialized before READY.
       Copy the fallback output's checked prefix slice (`min(c_bytes, 4 MiB)`) to `host_stage + 0` (`4 MiB`), run each candidate into `C`, copy its `min(c_bytes, 4 MiB)` slice to `host_stage + 4 MiB` (zero `C == D` aliasing conflict, zero new kernel entries), and `memcmp` against the fallback slice as a numeric smoke check.
       Any CUDA error during timing or D2H/sync is classified immediately via `drv-classify-cu-err` and propagated cleanly without touching staging.
       Verify exact end-to-end token and score equivalence across two fresh independently tuned processes.
     - Set `ENG-DMA-STATE = AG-DMA-IN-FLIGHT` before timed launches and mark `AG-DMA-DRAINED` ONLY after `cuStreamSynchronize` returns `0`; distinguish invalid/rejected Lt candidates from CUDA/async failures and propagate exact positive `CUresult` codes via `drv-classify-cu-err` to `fail-create-pushed!`.
  4. **Final Full-Slab Zero Clear AFTER Autotuning:** Run `cuMemsetD8Async(slab, 0, slab_b, st)` and `cuStreamSynchronize(st)` to erase all tuning pattern bytes cleanly.
  5. **Upload Persistent Device Tables AFTER Final Slab Clear:** Run `init-mel-tables!` and `encode-tmaps-loop!` (uploading Hann/DFT/Mel tables and device `P-TMAPS`) and drain via `cuStreamSynchronize(st)`. Because Step 5 runs strictly AFTER Step 4's final full-slab clear, Mel tables and Hopper TensorMaps are NEVER wiped (verified by first-call PCM + Hopper encoder replay tests with autotuning enabled).
  6. Run `lt-cache-warmup!` and `cuStreamSynchronize(st)` BEFORE capturing any CUDA Graph (preventing lazy cuBLASLt initialization inside stream capture).
  7. Capture decode graphs AND encoder graphs (`capture -> publish CUgraph custody -> recursive node-type audit + stage-coverage audit BEFORE instantiation -> instantiate/publish CUgraphExec -> warmup launch & drain -> reset P-FAULT/P-ROW-LIVE/P-ACTIVE & drain -> context pop -> READY`). Clear `sc[0]` before `cuStreamEndCapture` on both decode and encoder captures.
  8. **Stage-Coverage Encoder Graph Audit (`audio_pipeline.aln`, `audio_drv.aln`):** Separate stage-coverage verification from the recursive node-type audit.
     Add `cuGraphKernelNodeGetParams_v2` in `audio_drv.aln` and inspect every captured kernel node BEFORE instantiation, requiring:
     - (a) exact `32` launches of `ag_cross_kv_scatter_kernel` covering **all 32 distinct layer destinations** `kvc_base + l * kvc_lbytes` (`l in 0..31`, verified via a 32-bit bitmask `== 0xFFFFFFFF` so duplicate destinations fail closed);
     - (b) exact expected Conv1 + Conv2 stage launches (`conv1_im2col`, `conv2_im2col`, and `gelu_pos` for the bucket);
     - (c) exact `32` encoder attention launches (`ag_fa3_sm90a_encoder_kernel` on `sm_90a`, `ag_fa2_sm80_0` on `sm_80`).
     - Reject any empty, missing-stage, or duplicate-destination graph fail-closed BEFORE instantiation (tested with a count-preserving duplicate-destination Cross-KV graph of 32 scatter nodes, verifying clean unwind).
- **Runtime Dispatch, Fault Custody & Hot-Reload Safety:**
  - When `b_real == b_bkt`, `run-decode-from-h0!` looks up the exact-bucket encoder graph (`missing exec` is a fail-closed `AG-ERR-CUDA` invariant error), sets `ENG-DMA-STATE = AG-DMA-IN-FLIGHT`, and dispatches via `cuGraphLaunch(enc_exec, st)`. When `b_real != b_bkt`, it executes eager `run-encoder-and-cross-kv!`. Never clear `P-FAULT` inside the encoder graph so prior PCM Mel faults survive.
  - Because `ag_engine_load_model` writes weights in-place at fixed `slab + PL-WEIGHTS-OFF` addresses, captured encoder and decoder graphs automatically consume hot-reloaded weights without recapture (explicitly tested in Gate C/S/Z).
  - `unwind-engine!` includes `(fx> n-enc-g 0)` and live `(ev_start, ev_stop)` handles in `has-gpu` and destroys `enc_graphs` in reverse order (exec before graph, fatal-latch-guarded, clearing slots only on `rc == 0`) BEFORE `lt-cache-destroy!` and `lt-destroy`.

## 4. Benchmark, Parity & Mandatory Certification Plan

- **Strict Zero Non-`.aln` Growth (Both LOC AND Bytes):** Keep `bench/ml/audio_gpu/bench_whisper_v3_e2e.py <= 902` LOC AND `<= 48,562` bytes (zero code growth in Python; place SHA-256 provenance hashing, dual-`ptxas` verification, and scorecard schema/gate auditing in Pure-Alien `.aln` under `bench/ml/audio_gpu/`).
  The header's zero-edit path list applies.
  All `lib/*.aln` files stay `<= 2,000` LOC and total `lib/` stays within `size.lib.loc = 1,850,000` (`1,832,019` baseline = `17,981` LOC headroom).
  Report before/after source LOC, generated PTX/CUBIN sizes, and stripped CLI/SO binary sizes (Pareto ROI).
- **Predeclared Dual-Arch Benchmark Matrix (`certified_a100_sm80.json` on A100-80GB & `certified_h100_sm90a.json` on H100 `sm_90a`):**
  - Identical modern protocol on BOTH GPUs: 4-call counterbalanced A-B-B-A blocks, feature-matched but residency-asymmetric boundary (conservatively favoring HF, explicitly labeled in `protocol`), 10,000-resample block-paired bootstrap 95% CIs (`ci95_lo > 1.02`), exact one-sided paired sign test with Holm-Bonferroni adjustment (`p_adj < 0.05`) over the full predeclared family, and `gate_b_status.pass == true`.
  - **Predeclared Required Pairs on BOTH A100-80GB and H100 `sm_90a`:**
    - `W1 (B=1 beam=1)`, `W2 (B=1 beam=5)`, `W3 (B=8 beam=1)`, `W4 (B=32 beam=1)` vs HuggingFace PyTorch Eager (`4` pairs).
    - `W1`, `W2`, `W3`, `W4` vs CTranslate2 (`4` pairs).
    - PyTorch `torch.compile` on `W1`, `W3`, `W4` (and `W2` if supported by `transformers 4.57.1`) with `mode="reduce-overhead"`, `warmup >= 5`, and a zero-recompile check.
      It requires **CUDA-level graph launch/replay evidence** via `torch.profiler` CUDA activity / `cudagraph_trees` replay counters proving `cuGraphLaunch` / `cudaGraphLaunch` replay > 0 on the timed calls.
      Any unsupported cell is pre-decided BEFORE timing with a pinned-version reproducer and recorded as `N/A` (excluded from wins and `ACTIVE_WIP`); missing CUDA-Graph replay is NEVER an `N/A`.
  - **Fail-Closed Parity, Bounded Length-Normalized Beam-5 Oracle, All-Row W3/W4 Parity & Provenance:**
    - Greedy-64 features (`64/64`), Greedy-64 raw PCM (`64/64`), and all-row live **W3 (`8 x 64`)** and **W4 (`32 x 64`)** parity on the exact timed engine/graph execs.
      **Beam-5 realized 64-token / zero-EOT + bounded native length-normalized score parity** requires exact length `64` (zero EOT), both scores finite, and `|score_alien - score_hf_on_al_seq| <= 5e-3`.
      It compares Alien's native length-normalized `seq_scores_f32` (`audio_gpu_ptx_logits_beam.aln:775-799`) against HF's length-normalized score computed from the same processed log-probabilities, generated-length convention, and `length_penalty = 1.0`.
      A negative control proves the gate rejects a corrupted native score perturbed by `0.1` or `NaN`.
      Exact token match vs HF is tracked: `64/64` on H100 `sm_90a`, `58/64` on A100 `sm_80` (seeded random weights matching base `origin/main`).
    - Bind every scorecard to:
      1. Per-call hardware CUPTI `graph id > 0` audit across two separate W4 (`B=32, 64 tok`) profiler scopes on the live engine, proving same-instance `CUgraphExec` replay for BOTH encoder (`enc_graph_launches == 2`, `same_enc_graph_id == true`, `eager_enc_conv1 == 0`) and decoder (`dec_graph_launches == 30`, `same_dec_graph_id == true`, `eager_dec_cross_attn_max <= 96`).
         Timed ABBA blocks stay free of profiler overhead.
         Per-workload `torch.compile` telemetry verifies CUDA-device Inductor Triton kernel execution (`triton_kernels > 0` filtered to `DeviceType.CUDA` on all 4 workloads including Beam-5, `cuda_graph_launches > 0` on W1/W3/W4) and zero recompiles across the entire timed measurement (`recompiles == 0` checked post-timing).
      2. **Actual bound `cublasLtMatmul` target verification** for BOTH `libalien_audio_gpu.so` and PyTorch (`libtorch_cuda.so`) observed via dynamic-linker binding trace (`LD_DEBUG=bindings` / `LD_AUDIT` `la_symbind64` on `cublasLtMatmul`), matching the two resolved DSOs by BOTH ELF `NT_GNU_BUILD_ID` AND file SHA-256 digest.
      3. On-disk SHA-256 digests of `.aln`/`.so`/PTX/harness plus pinned SHA-256 of `../ref_cu_spec/certified_h100_sm90a.json` (`ae4d439ad797d3ef1a0710d0a077819b1423dff4b21aea467a73ad80b6abf21b`), verified by checked-in Pure-Alien `bench/ml/audio_gpu/certify_audio_provenance.aln`.
      4. Checked native teardown (`active_handles: 0`), while keeping seeded 1.55B regression evidence clearly distinct from held-out official-weight speech-corpus certification.
- **Mandatory Certification Gates (All Required Before Merge):**
  1. **Gate C & Dual-Toolkit Gate P (`bench/ml/audio_gpu/run_gate_c.aln` + `tests/ml/llm/m34_audio_gpu_ptx_test.aln` + `bench/ml/audio_gpu/test_audio_gpu_contracts.aln`):** Explicit dual-toolkit `ptxas -O3 --verbose` under BOTH CUDA 12.8 AND CUDA 13.0 on `sm_80` (60/60) and `sm_90a` (61/61), rejecting any stderr warnings.
     It verifies `0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`, `round_up_8(fa3_regs) == 168`, zero `bra.uni`, and exact SASS counts.
     Live GPU contract verification covers empty-graph rejection, real encoder-graph positive control, bucket-mismatch rejection, count-preserving duplicate-destination Cross-KV scatter mutation rejection, non-vacuous mixed-lane `-0.0h` Residual-Add bit-exactness, `max_batch=3,4`, full 1024-slot `AgPlanCache` hash-table integrity, and cleared `ENG-EV-START`/`ENG-EV-STOP`.
  2. **Shared Mechanically Enumerated READY-Path + `AgPlanCache`-Key Manifest (Used Identically by BOTH Gate Z Layers on BOTH A100-80GB and H100 `sm_90a`):** Mechanically enumerate the full 47-op READY-path manifest:
     - `eng8` 40 ops covering all 35 `(B in {1, 2, 3, 4, 8}) x (prompt in {4, 8, 16, 32, 64, 128, 224})` requests spanning all 28 `(batch_bucket in {1, 2, 4, 8}) x (prompt_bucket)` bucket pairs, plus `beam=2, 5`, raw PCM, fail-closed hot reload, and post-reload verify.
     - `AgPlanCache` keys on `(M, N, K, wb)` with `M = batch_bucket * prompt_bucket`, including `B=2, prompt=224 -> M=448`, `B=3` rounding into bucket `4`, and `B=8, prompt=224 -> M=1792`.
     - `eng32` 7 ops covering `B=32 x all 7 prompt buckets` (including `B=32, prompt=224 -> M=7168`).
     - Layer 1 (`LD_PRELOAD`) hooks `malloc`/`calloc`/`realloc`/`posix_memalign`/`aligned_alloc`/`mmap`/`cuMemAlloc*`/`cuMemHostAlloc` with positive controls for every family.
     - Layer 2 subscribes directly to hardware CUPTI `CUPTI_CB_DOMAIN_DRIVER_API` + `CUPTI_CB_DOMAIN_RUNTIME_API` with positive controls proving capture of `cuMemAlloc_v2`, `cuMemHostAlloc`, and `cudaMalloc`.
  3. **Gate S (Fresh Fail-Closed `compute-sanitizer` on BOTH A100-80GB and H100 `sm_90a`):** Execute the bounded kernel differential matrix under all 4 tools (`memcheck`, `racecheck --racecheck-report all`, `initcheck`, `synccheck`) with `--error-exitcode 1` returning `0/0/0/0`.
     E2E 1.55B Whisper (`B=1/3`, `beam=1/2/5`) must likewise return `0/0/0` under `memcheck`, `initcheck`, and `synccheck` on BOTH GPUs (including Hopper FA3 TMA + WGMMA; full-model 32-layer `racecheck` is excluded per host-memory safety bounds).
  4. **Gate Z (Fresh 2-Layer Zero-Post-`READY`-Allocation on BOTH A100-80GB and H100 `sm_90a`):** Execute the **entire shared manifest independently inside EACH fresh process** (Process A `LD_PRELOAD` executes 100% of the manifest; Process B CUPTI independently executes 100% of the manifest, never a union).
     Arm both immediately at `READY` with zero intervening warmup and all positive controls (fail-closed on dropped/overflow events).
     Keep the Pure-Alien SHA-256 `with-arena` bump-arena observation strictly distinct from what C-allocator `LD_PRELOAD` / CUPTI prove.
  5. **Repo & Audit Gates:** `alien-fmt --check`, `check-pure-aln-gpu`, `sync-doc-links --check`, `certify_audio_provenance.aln`, `STRICT_IP_HITS=0`, and a unanimous 3/3 adversarial audit (`0C/0H/0M`).

## 5. Risks & Mitigations

- **Register Pressure & FA3 `rpool == 168` Bound:** Upfront 5x-MLP MR-GEMV reuses dead LN registers; `ag_layernorm_kernel_{0,1}` uses 20 packed-FP16 `u32` registers; FA3 requires both `ptxas` 12.8 and 13.0 to produce spill-free `round_up_8(raw_regs) == 168` without `.maxnreg` (retaining the certified FA3 path if either toolkit violates this).
- **Pre-READY Ordering, Event Custody & Autotuning Determinism:**
  - Disjoint `ENG-EV-START (+208)` / `ENG-EV-STOP (+216)` slots avoid `AgPlanCache` `+32` `htab[1024]`; events are destroyed in reverse order (`eve` then `evs`) before capture on success and fatal-latch-guarded in `unwind-engine!` on failure.
  - Any autotune CUDA error stops fallback/insertion and propagates the raw `CUresult` to `fail-create-pushed!`.
  - Mel tables and Hopper TensorMaps upload strictly AFTER the post-autotune full-slab clear, so nothing clobbers them.
  - The stage-complete encoder graph audit checks exact per-bucket counts, `b-bkt` launch params, and 32 distinct Cross-KV layer destinations before instantiation.
