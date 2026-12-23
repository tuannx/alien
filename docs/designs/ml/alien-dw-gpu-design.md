# AlienDW-GPU: Standalone Pure-Alien and Direct CUDA Dual-Arch Columnar Analytics and Vector Search Engine

Status: approved.

## 1. Mission, Scope, Repository Layout, and Non-Goals

AlienDW-GPU is a standalone, zero-Python, single-binary GPU-accelerated columnar analytics and vector search engine written in compiled Pure Alien (`.aln`) linked to a dual-architecture (`sm_80` / `sm_90a`) direct CUDA backend.

- **Repository Layout and Zero Core Bloat:**
  - Engine source: [`ext/ml/dw_gpu/`](../../../ext/ml/dw_gpu/) (alongside [`ext/ml/train/`](../../../ext/ml/train/), [`ext/ml/serve/`](../../../ext/ml/serve/), [`ext/ml/embed/`](../../../ext/ml/embed/), [`ext/ml/diffusion/`](../../../ext/ml/diffusion/)).
  - Formal Lean 4 proofs: [`bench/verify/dw_gpu/`](../../../bench/verify/dw_gpu/) (alongside [`bench/verify/dw/`](../../../bench/verify/dw/) and [`bench/verify/train/`](../../../bench/verify/train/)).
  - Parity harnesses and A-B-B-A benchmarks: [`bench/dw/gpu/`](../../../bench/dw/gpu/).
  - Zero edits to [`src/`](../../../src/), [`lib/`](../../../lib/) (including [`lib/dw/`](../../../lib/dw/)), [`ext/ml/alien_ml_rt.c`](../../../ext/ml/alien_ml_rt.c), or root `README.md`.
- **Strict Modularity (`<= 350` LOC/file):** Every `.h`, `.cuh`, `.cu` under `ext/ml/dw_gpu/` is capped at `<= 350` physical lines (`make -C ext/ml/dw_gpu line-check`).
  - C11/CUDA modules: `alien_dw_gpu_cuda.h` (ABI), `dw_arena_manifest.h` (static planner), `dw_guards.h` (checked arithmetic/admission), `dw_arch_common.cuh` + `dw_hopper_sync.cuh` (`cp.async`/TMA/WGMMA/`mbarrier`), `dw_scan_filter.cuh`, `dw_radix_sort_{sm80,sm90}.cuh`, `dw_hash_join*.cuh`, `dw_hash_agg*.cuh`, `dw_tpch_{fused,q9}.cuh`, `dw_vec_exact_{sm80,sm90,fp32}.cuh`, `dw_vec_ivfpq*.cuh`, `dw_vec_graph.cuh`,
    `dw_engine_{core,ops_rel,ops_vec,ffi}.cu`.
  - Pure-Alien control plane: `dw_gpu_planner.aln` (`--caps none`, byte-identical to C & Lean), `dw_gpu_ffi.aln` (bounded exclusive staging, zero raw `c-ptr` escape), `dw_gpu_query.aln`, `dw_gpu_vec.aln`, `alien_dw_gpu.aln`, `test_dw_gpu_aln.aln`.
- **Non-Goals (v1):** No SQL parser inside `ext/ml/dw_gpu/` (SQL stays in [`lib/dw/sql_render.aln`](../../../lib/dw/sql_render.aln)); no variable-length GPU strings/regex (dictionary-encoded `u32` IDs only); no multi-GPU NCCL or host-spilling joins (static VRAM admission via `DW_ERR_VRAM_BUDGET` / `DW_ERR_OUT_CAPACITY`).

## 2. Columnar SoA Layout, Gate Z Static Arena Manifest, and C11/Alien ABI

### 2.1 Columnar SoA Layout, Admission Width Matrix, and Dictionary Metadata

- **SoA & Physical Types:** All `R0` column slots are `alignUp256`-aligned (`slot_data_bytes + slot_valid_bytes`), supporting `DW_TYPE_I32 (1)`, `DW_TYPE_U32 (2)`, `DW_TYPE_I64 (3)`, `DW_TYPE_U64 (4)`, `DW_TYPE_F32 (5)`, `DW_TYPE_F64 (6)`, `DW_TYPE_F16`, `DW_TYPE_BF16`, `DW_TYPE_I8`, `DW_TYPE_FP8_E4M3` (`uint32_t`, no C `enum` in ABI structs).
- **Admission bounds (`dw_guards.h`):** `1 <= max_col_slots <= 256`, `max_col_elem_bytes in {1,2,4,8}`, `0 <= max_hash_tables <= 6`, `max_hash_key_bytes in {4,8}`, `max_hash_partitions` power of 2 in `[1, 512]`, `0 <= n_rows <= DW_MAX_ROWS (2^31 - 2)`, `0 <= n_build <= DW_MAX_BUILD_ROWS (2^29 - 1)`. Explicit `uint32_t vec_dtype` (`0` skips all vector carving before division; `rerank_fp32_enabled`, `ivfpq_build_enabled` strictly
  `{0,1}` ).
- **Scoped vector admission:** Base/query uploads check `vec_dtype` and record active extents; IVF-PQ/Graph imports support base-only plans (`max_queries == max_k == 0`); searches bind strictly to active uploaded shapes, `base_vec_gen`/`query_gen`, and `rerank_fp32_valid` when `rerank == 1` on non-FP32 base. Every index multiplication casts the first factor to `uint64_t`.
- **Alignment, tail safety & validity bitmasks:** Vector rows pad to `D_pad = alignUp(D, 16 / elem_bytes)`. Every `R0` data/validity buffer carries `+64 B` zero tail padding; 1D TMA checks 16B alignment and skips `remaining_bytes == 0`; 2D WGMMA TMA uses hardware zero OOB fill. Packed LSB-first `valid_words` masks trailing partial word bits (`rem = n_rows & 31`).
- **Dictionary-encoded strings:** `dw_col_set_dict_meta` tracks `(dict_id, is_sorted_dict, dict_cardinality)` on `DW_TYPE_U32`. Joins enforce `left.dict_id == right.dict_id`; range filters/ordered sorts require `is_sorted_dict == 1`.

### 2.2 Gate Z Single-Slab Static VRAM Arena & Pure Closed-Form Manifest (`dw_arena_manifest.h`)

All planner formulas are pure hardware-independent functions of `DwConfig` shared identically across `dw_arena_manifest.h`, `dw_gpu_planner.aln`, and `DwArenaProofs.lean`:

- **Constants & grid invariant:** `DW_PLAN_MAX_CTAS = 512`, `DW_PLAN_MAX_GRAPH_CTAS = 512`, `DW_PLAN_MAX_DENSE_SMEM = 212,992` (`208 KiB`), `DW_PLAN_AGG_ENTRY_BYTES = 224`, `DW_PLAN_Q1_CTA_BYTES = 384`, `DW_PLAN_Q9_CTA_BYTES = 2,800`, `DW_PLAN_FILTER_TILE = DW_PLAN_SORT_TILE_MIN = 4,096`, `DW_PLAN_IVF_COARSE_SPLIT_N = 8`, `DW_PLAN_IVF_MAX_TRAIN_N = 262,144`. Every launcher enforces `gridDim.x <= DW_PLAN_MAX_CTAS` and
  `gridDim.x * slice_stride <= carved_bytes`.
- **Five monotonic `alignUp256` regions (`R0..R4`):**
  - `R0: A_persist_tables`: `max_col_slots * (slot_data_bytes + slot_valid_bytes)`.
  - `R1: A_persist_hash`: per-table `bucket_slots`, keys/counts/offsets, and `max_build_rows` CSR entries + partition bounds.
  - `R2: A_persist_vec`: query/output (`Q, K`, optional FP32 rerank, `norm`/`scale`/`norm2_f64`), base dataset (`N`, optional FP32 rerank, norms), IVF-PQ (centroids, codebooks, 32-interleaved codes/IDs, list offsets/lengths), and Graph ANN (Layer-0 adjacency `N * DEG * 4` + optional HNSW upper-layer CSR).
  - `R3: A_persist_ctrl`: fixed control region (`tile_counter`, `device_err_word`, `device_required_cap`, `null_group_slot`, `InSlot`/`OutSlot` descriptors).
  - `R4: A_work`: `max(sz_filter_work, sz_sort_work, sz_join_work, sz_agg_work, sz_tpch_work, sz_vec_work)` where `sz_vec_work = max(sz_vec_exact, sz_vec_ivf_search, sz_vec_ivf_build, sz_vec_graph)`.
- **Admission, warmup & Gate Z:** `total_slab_bytes <= vram_budget_bytes` (or `85%` of free VRAM). `dw_engine_create` preloads all active-arch kernels via `cudaFuncGetAttributes` + legal-geometry guarded no-op launches. Gate Z proves `0` post-create host/device allocs via CUPTI (`dropped == 0`) + `LD_PRELOAD`. Sanitizer builds support `-DDW_GPU_SANITIZER_SPLIT_ALLOC=1`.

### 2.3 Typed Zero-Padding C11 ABI, Operation Serialization, Multi-Stream Fences, Generation Binding, and Safe FFI

- **Zero-padding structs (`DW_GPU_ABI_VERSION = 1`):** Every struct starts with `(abi_version, struct_size == sizeof(T))` verified by `_Static_assert` (`DwConfig 176 B`, `DwArenaPlan 216 B`, `DwOpMetrics 64 B`, `DwVramStats 72 B`).
- **Validated vector uploads & scales:** Quantized uploads (`FP16`/`BF16`/`FP8`/`INT8`) reject nonfinite elements with `DW_ERR_INVALID_ARG` before mutating `R2`; `INT8`/`FP8` require finite scales in `[1e-12f, 1e12f]`. `dw_vec_upload_{base,queries}_fp32` upload original FP32 rerank vectors bound to `base_vec_gen`/`query_gen`.
- **Serialization, fences & generations:** `eng->op_mu` serializes all engine ops. Every resource tracks `(ev_write_done, ev_last_read_compute, ev_last_read_d2h)` for WAW/WAR/RAW synchronization across streams. Every in-place mutation clears `valid = 0` and bumps `gen++` BEFORE writes; `R1` hash tables and `R2` indices stamp `bound_build_col_gen` / `bound_base_vec_gen`. `dw_graph_prepare` whitelists only fixed-shape value-independent
  ops.
- **Error tiers:** Pre-launch errors leave engine clean; recoverable device errors (`DUPLICATE_KEY`, `OUT_CAPACITY`, `OVERFLOW`, `INVALID_ARG`) abort before committing `valid = 1`; fatal CUDA errors set sticky `eng->poisoned = 1` (and `g_device_poisoned[d] = 1`).
- **Safe FFI registry (`dw_engine_ffi.cu`):** Global `reg_mu` + `reg_cv` table with monotonic 64-bit `gen`, `refcount`, `closing`, and disjoint `PinnedLease` staging. `COL_UPLOADING` holds an exclusive lease-token writer lock; `dw_ffi_destroy` publishes `closing = 1`, drains `refcount` and `lease_copy_active` deadlock-free, and destroys the engine.

## 3. Core Relational Operators: Exact Semantics, Algorithms, and Complexity

### 3.1 Per-Operator Complexity & Complete Reset Ledger

- **Complexity:** Filter `O(N + num_tiles)` (zero-spin 3-step default); Radix Sort `O(P*N + P*num_tiles*2^b)`; Hash Join expected `O(|R| + |S| + |Out|)` (`O(|R|*cap_q)` / `O(|S|*cap_q)` bounded probe worst-case); Hash Group-By Tier 1 `O(N + CTAs*span)`, Tier 2/3 expected `O(N + G)` (deterministic `O(P*N)` radix-segmented).
- **Pre-launch resets (ordered on `S_compute`):** Reset `tile_counter`/`lookback.status` (`STATUS_INVALID`) before Filter/Radix; zero `global_hist` before Radix histogram; clear `valid_flag`, bump `hash_gen`, fill `DW_EMPTY_KEY_{32|64}`, zero `bucket_counts`/`device_err_word` before Join/Agg; zero IVF posting bitset on import and Graph visited `(id, epoch)` table at CTA startup.

### 3.2 Vectorized Filter / Scan & Universal Decoupled-Lookback Progress Contract (`dw_scan_filter.cuh`)

- **Kleene 3VL:** Exact `(is_true, is_unknown)` truth tables for `AND`/`OR`/`NOT`/`IS NULL`; root keeps iff `is_true && !is_unknown`.
- **Zero-spin default vs opt-in lookback:** Default runs the 3-step zero-spin scan (safe on all shared/multi-context GPUs).
  Single-pass decoupled lookback (`DW_FLAG_ENABLE_LOOKBACK`) runs only when opted in, `out_cap >= n_rows`, and `cuOccupancyMaxActiveBlocksPerMultiprocessor >= 1`.
  Each launched CTA (`gridDim.x = ceil(n_rows / 8192)`) claims a strictly monotonic tile ticket via `atom.global.add.u32` at kernel entry so every predecessor `j < tile` is already executing on a resident SM (deadlock-free under any legal CUDA CTA schedule).
- **Warp-32 unchanged-`cur` retry rule (proved in `DwRelSemanticsProofs.lean`):** Tiles publish `agg` (`st.release -> STATUS_AGGREGATE`) then inclusive `pref` (`st.release -> STATUS_PREFIX`) in a single 64-bit packed `(val << 2) | status` descriptor word.
  Warp 0 reads 32 predecessor descriptors with `ld.acquire.gpu.global.u64`; if any invalid precedes the first prefix, it retries from unchanged `cur` with zero mutation to `exclusive_prefix` (spinning directly on the L2-cached descriptor word since all predecessors hold lower monotonic tickets and are resident).

### 3.3 Dual-Arch Onesweep Radix Sort (`dw_radix_sort_sm80.cuh`, `dw_radix_sort_sm90.cuh`)

- **Float modes & stability:** `DW_SORT_IEEE_TOTAL_ORDER` (bijective sign-bit transform) vs `DW_SORT_SQL_CANONICAL` (`-0.0 -> +0.0`, all NaNs -> `+qNaN > +Inf`; `DW_SORT_CANONICAL_OUTPUT` legal only with SQL canonical float keys). Stable scatter rank `dst = global_prefix[p][d] + tile_prefix[p][d] + local_rank`.
- **Nullable pre-pass & single-writer packed validity:** Stable compaction splits `(n_valid, n_null)` into `valid_off`/`null_off`. Non-nullable direct modes decode directly; canonical raw-preserving or nullable-payload sorts sort `(enc_key, orig_row_id)` and gather payloads, followed by a single trailing warp-ballot bit-pack pass writing `out_val_valid` with one writer per `u32` word and exact tail masking.
- **SMEM budgets (`T >= 4096`):** `sm_80` (`<= 144 KiB < 163 KiB`): `T = 8,192` for `(4B, none/4B)` and `T = 4,096` for `8B` tuples. `sm_90a` 8-bit TMA (`<= 208 KiB < 227 KiB`): `T = 16,384` for `(4B, none)`, `8,192` for `(4B,4B)/(8B,none)`, `4,096` for larger tuples; 11-bit 3-step scatter `T = 4,096` (`<= 140 KiB`).

### 3.4 Adaptive Partitioned Key-Deduplicated GPU Hash Join (`dw_hash_join.cuh`, `dw_hash_join_tierb.cuh`)

- **Modes & seeded hashing:** `INNER`, `LEFT_OUTER` (writes `0` data and `0` validity on `DW_NULL_ROW`), `LEFT_SEMI`, `LEFT_ANTI`; per-engine 64-bit SplitMix64 `hash_seed`.
- **Tier dispatch:** Tier A when table working set `<= 0.75 * L2_bytes` (or `max_hash_partitions == 1`); Tier B partitions into `P_eff = min(arch_target_P, max_hash_partitions)` (`256` A100 / `512` H100) using `4*B_t + 17*P` in `R1`.
- **Sentinels & CSR order:** `DW_EMPTY_KEY_{32|64}` route to sentinel bucket `cap`. Build Pass 1 checks `unique_keys` (`DW_ERR_DUPLICATE_KEY`), computes CSR offsets, and writes `(slot, build_row)` sorted when `DW_FLAG_DETERMINISTIC`. Probe Phase 1 scans per-row `match_count` into `out_offsets[n_probe]u64` (checking `total <= out_cap`), then Phase 2 emits `(probe_row, build_row)`.

### 3.5 Three-Tier Cardinality-Adaptive Hash Group-By (`dw_hash_agg.cuh`, `dw_hash_agg_det.cuh`)

- **NULL, 128-bit `SUM(i64)` & NaN semantics:** Tracks `group_row_count` (`COUNT(*)`) and per-agg `non_null_count[a]`; `COUNT(col)` emits `0` valid when all-NULL, while `SUM`/`MIN`/`MAX`/`AVG` emit `NULL`. `SUM(i64)` uses two-limb `(uint64_t lo, int64_t hi)` carry-propagated atomics. FP `MIN`/`MAX` support `DW_AGG_SQL_NAN` and `DW_AGG_SKIP_NAN`; `NULL` key group lives in `R3.null_group_slot`.
- **Tier 1/2/3 & 3-phase commit:** Dense Tier 1 admits only when `dense_cap > 0 && hint_min <= hint_max && ((uint64_t)hint_max - (uint64_t)hint_min) < (uint64_t)dense_cap` (overflow-free unsigned diff, proved in Lean). Tiers 2/3 use global `A_work` tables (`entry_bytes <= 224 B`). Phase B validates `total_groups <= out_cap` and `INT64` sum range before committing caller outputs.
- **Deterministic mode (`DW_FLAG_DETERMINISTIC`):** Warp-privatized SMEM slices when `span <= 64 && num_warps * span * entry_bytes <= 32,768`; all other cases use deterministic radix-segmented reduction.

### 3.6 End-to-End Fused Analytical Pipelines (`dw_tpch_fused.cuh`, `dw_tpch_q9.cuh`)

IEEE-754 `f64` prices/discounts and `i32` epoch-day dates with unfused rounding (`__dmul_rn`/`__dadd_rn`/`__dsub_rn`, `-ffp-contract=off` ): TPC-H Q6 (filtered CTA slices -> warp tree), TPC-H Q1 (`returnflag`/`linestatus` two-sided unsigned domain `< 3` /`< 2` -> 6 groups), TPC-H Q9 (6-table join across `Part` /`Supplier`/`Partsupp`/`Orders`/`Nation`/`Lineitem` using `R1[0..4]` with `unique_keys = 1` ), and ClickBench-style `Q_CB1`
(`100K` groups) / `Q_CB2` (`100M -> 10M` groups + Top-K).

## 4. Vector Search Operators: Exact, IVF-PQ, and Graph ANN (CAGRA / HNSW)

### 4.1 Metrics, Canonical Per-Metric FP32 Oracle, Cancellation-Safe FP64 Bounds, and 5-Rank Total Comparator

- **Canonical IEEE-754 FP32 recipe (`dw_vec_exact_fp32.cuh`):** Compiled with `-ftz=false -prec-div=true -prec-sqrt=true` (no `--use_fast_math`). 32-lane strided `fmaf` reduction + warp tree for `L2`, `IP`, and `COSINE` (`dot / fmaxf(norm_q * norm_x, 1e-12f)` unless `DW_VEC_PRENORMALIZED == 1`). NaNs canonicalize to `+qNaN` (`0x7FC00000u`).
- **Cancellation- & underflow-safe FP64 ranking bounds:** Exact gap conditions using `FLT_TRUE_MIN = 2^-149` and `S = sum |q_i * x_i|` for `L2`, `IP`, and non-degenerate `COSINE` (`||q||, ||x|| >= 1e-6`).
- **Quantized epilogues (`FP16`/`BF16`/`INT8`/`FP8`):** `norm2_q`/`norm2_x` stored in FP64 (`R2`); whenever `d_d < eps_term * (norm2_q + norm2_x)` (using dtype-specific `eps_term`, with `FP8` promoting ~14-bit accumulators to FP32 every `BK = 128` tile), recompute `L2` directly in FP64 before Top-K selection.
- **5-rank total comparator on `(score, id)`:** `L2`: `-Inf < finite(asc) < +Inf < NaN < DW_NULL_ROW`; `IP`/`COSINE`: `+Inf > finite(desc) > -Inf > NaN > DW_NULL_ROW`; ties break by ascending `id`.

### 4.2 Exact Batched Distance + Split-N Fused TensorCore / WGMMA Top-K/R (`dw_vec_exact_*.cuh`)

- **Split-N persistent Top-`K_eff` (`K_eff = rerank ? R : K`):** Splits `N` across `split_n = min(64, ceil(N / BN))`, followed by CTA-per-query merge into `[Q, K_eff]` (and optional canonical FP32 rerank to `[Q, K]`).
- **Zero-overflow SMEM ledger (`K_eff in [1, 256]`):**
  - `sm_80` (2-stage `mma`, cap `144 KiB`): `K_eff <= 64` (`BM=64, 108 KiB`), `65..128` (`BM=32, 88 KiB`), `129..256` (`BM=16, 78 KiB`).
  - `sm_90a` (3-stage TMA WGMMA, cap `208 KiB`): `K_eff <= 64` (`wgmma.m64n128k*`, `153 KiB`), `65..128` (swapped `wgmma.m64n32k*`, `93 KiB`), `129..256` (swapped `wgmma.m64n16k*`, `83 KiB`).

### 4.3 GPU IVF-PQ Search and Build (`dw_vec_ivfpq.cuh`, `dw_vec_ivfpq_build.cuh`)

- **32-interleaved import & fail-closed validation:** Canonical wire order (`centroids`, `codebooks`, 32-interleaved `postings`). Clears `ivf_valid = 0` + `ivf_gen++` before writes; verifies `D % M_sub == 0`, exact 32-row group alignment, byte spans, live ID bounds `< N`, tail pad sentinels, and global live-ID uniqueness via `A_work` bitset.
- **ADC scoring & LUT admission:** Supports `IVF_PQ_DIRECT` and `IVF_PQ_RESIDUAL` (explicitly adding `<q, centroid_c>` for `IP`/`COSINE`). Default `FP32` LUT (whitelisted for graphs); opt-in `FP16` LUT validates `max(|lut|) <= 65504`. Falls back to L2 LUT slices if SMEM exceeds budget.
- **4-step search & 4-phase build (`K <= R <= 256`):** Coarse `dw_vec_exact_fp32` -> group `(list_c, query_q, probe_ord)` -> grouped ADC scan -> per-query merge + optional FP32 rerank. Build runs coarse k-means (`<= 25` iters), subspace PQ k-means, assignment, and 32-interleaved packing in `sz_vec_ivf_build`.

### 4.4 GPU Graph ANN Search: CAGRA & HNSW (`dw_vec_graph.cuh`)

- **Atomic graph load (`dw_vec_graph_load`):** Clears `graph_valid = 0` + `graph_gen++` before writes; checks `deg == max_graph_deg`, Layer-0 bounds `< N`. Flat CAGRA (`L_max == 0`) needs zero upper-layer arrays. HNSW (`L_max > 0`) validates 0-indexed upper slices `ul in [0, L_max - 1]`, CSR slice containment, `entry_node`, and same-base-vertex `down_ptr` descent (`node_ids[down_ptr[u]] == node_ids[u]`).
- **Visited table & Hopper cluster mode:** `V_cap = next_pow2(max(64, 4 * (seeds + steps*width*deg)))` zeroed once at CTA startup (`epoch = 0`), incremented per query with `<= 16` bounded probes (sequential in `DW_FLAG_DETERMINISTIC`) and `O((T+B) log(T+B))` sorted-merge dedup. Hopper cluster mode (`Q <= 16`, `cluster_dim in {2,4}`) scores neighbors into rank-0 DSMEM.

## 5. Dual-Architecture Hardware Specialization & Hopper Sync Contract

- **Device dispatch (`dw_engine_core.cu`):** `sm_90a` iff `9.0` + `max_optin_smem >= 232448` + `cudaFuncGetAttributes`; `sm_80` iff `8.0` + `max_optin_smem >= 166912` + `cudaFuncGetAttributes`; else fail closed `DW_ERR_UNSUPPORTED`.
- **Hopper `mbarrier` ring & Ampere 2-stage `cp.async` (`dw_hopper_sync.cuh`):** Hopper pairs `mbar_full[S]` /`mbar_empty[S]` with `fence.mbarrier_init.release.cluster`, `mbarrier.arrive.expect_tx`, and WGMMA `fence -> mma_async -> commit_group -> wait_group<0>`. Ampere uses 2-stage `cp.async.cg` with both CTA barriers in steady state and tail drain. Logs detected SKU bandwidth ceilings (`A100 PCIe 1,935` / `SXM4 2,039`,
  `H100 PCIe 2,000` / `SXM5 3,350` / `NVL 3,900 GB/s` ).

## 6. Formal Verification Plan (Lean 4, `bench/verify/dw_gpu/`, `0 sorry`)

Pure Lean 4 (`Init`-only, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, elaborated `.olean` `Environment` audit permitting only `propext`, `Classical.choice`, `Quot.sound`) run by [`bench/verify/dw_gpu/verify_lean.sh`](../../../bench/verify/dw_gpu/verify_lean.sh) and cross-checked with `diff_planner_check.lean` / `dw_lean_correspondence_test`:

- [`bench/verify/dw_gpu/DwArenaProofs.lean`](../../../bench/verify/dw_gpu/DwArenaProofs.lean): `alignUp256` alignment/monotonicity, overflow-free `u64` carving across `R0..R4`, and grid-to-slice bounds.
- [`bench/verify/dw_gpu/DwRelSemanticsProofs.lean`](../../../bench/verify/dw_gpu/DwRelSemanticsProofs.lean): Kleene 3VL soundness, unchanged-`cur` warp-32 lookback safety, overflow-free Dense Tier 1 slot bounds, `LEFT_OUTER` `DW_NULL_ROW` validity.
- [`bench/verify/dw_gpu/DwRadixBoundsProofs.lean`](../../../bench/verify/dw_gpu/DwRadixBoundsProofs.lean): `radix_digit_lt` (`8/9/10/11` bits), scatter bounds, and IEEE-754 float bijection/order preservation.
- [`bench/verify/dw_gpu/DwHashJoinProofs.lean`](../../../bench/verify/dw_gpu/DwHashJoinProofs.lean): `pow2_mask_in_bounds`, `linear_probe_visits_all`, sentinel bucket `cap`, and Tier B `4*B_t + 17*P` partition sizing.
- [`bench/verify/dw_gpu/DwPqQuantProofs.lean`](../../../bench/verify/dw_gpu/DwPqQuantProofs.lean): `pq_subspace_partition`, `pq_lut_index_in_bounds`, integer Cauchy-Schwarz, and 5-rank total comparator totality/transitivity.

## 7. Certification Gates and Paired Interleaved A-B-B-A Benchmark Protocol

### 7.1 Mandatory Verification Gates

- **Gate C (C11 & Line-Count):** `-std=c11 -Wall -Wextra -Werror -pedantic`, `_Static_assert` zero-padding, `<= 350` lines/file.
- **Gate S (`ptxas` 0-Spill):** `0` spills across `EXPECTED_KERNELS` on both `sm_80` and `sm_90a`.
- **Gate M (`compute-sanitizer` 0/0/0/0 + Split-Alloc + TSan):** `memcheck`/`racecheck`/`initcheck`/`synccheck` `0/0/0/0` across boundary sizes (`N = 0,1,31,32,33,63,64,65,1023,1024,1025`, odd `D`, `K > N`, `UINT32/64_MAX`, `INT64_MIN/MAX`) in single-slab and split-alloc modes, plus concurrent FFI/destroy TSan stress.
- **Gate Z (Zero Runtime Alloc):** CUPTI (`dropped == 0`) + `LD_PRELOAD` with positive control.
- **Gate A (CPU Oracle Parity & Recall):** Dedicated C11 CPU oracle certifying Filter, Radix Sort (all float/nullable modes), Hash Join, Group-By, TPC-H Q6/Q1/Q9 (nonfinite-first + `8*N*eps64*ref_abs_sum + 1e-12`), Exact Top-K (`FP32` `max_delta = 0`, quantized `FP16`/`BF16` `recall@10 >= 0.999`, nonfinite upload rejection), and IVF-PQ/Graph ANN recall on pinned datasets.
- **Gate P (Lean 4 Proofs):** All 5 Lean modules (78 public theorem identities / 157 elaborated theorems) + planner correspondence test pass `verify_lean.sh`.
- **Gate R (3-LLM Audit & OSS Hygiene):** `3/3 APPROVE (0C/0H/0M)`, `STRICT_IP_HITS = 0`, zero em dashes/tables, zero edits to `src/`/`lib/`/`README.md`.

### 7.2 Gate B: Paired Interleaved A-B-B-A Benchmark Suite (BOTH A100 and H100)

- **Protocol & stats:** Single-tenant A100-80GB and exclusive H100, isolated process per arm, fixed `B = 20` balanced `ABBA`/`BAAB` blocks (`>= 10` warmup `< 2%` CV, `M = 30` timed iters, BCa 95% CI, `#1` iff `CI_low > 1.000`), cold-L2 (`>= 256 MB` flush verified `< 5%` L2 hit via `ncu`) and warm-L2 regimes, eager-vs-eager primary rows. Missing rivals labeled `UNVERIFIED_MISSING_RIVAL`.
- **Pinned datasets (`bench/dw/gpu/datasets.json`):** `SIFT1M` (`1M x 128`), `GIST1M` (`1M x 960`), `Deep10M` (`10M x 96`), `DBpedia-OpenAI-980K-768` (HF commit `4a9731217921bc476a0f03544f11f22ae490...`, `980K` base / `10K` eval / `10K` tune), and seeded clustered `10M x 128` & `10M x 768`.
- **Workload rows (`R1..R5`, `V1..V3`, `bench/dw/gpu/rivals.json` ):** `R1` Filter (`100M` vs `cuDF` /`CUB`/`PyTorch`), `R2` Radix Sort (`50M`/`100M` vs `cuDF` /`CUB`/`PyTorch`), `R3` Hash Join (`60M x 1M` & `60M x 15M` vs `cuDF` /`PyTorch`), `R4` Group-By (`100M x 16/100K/10M` vs `cuDF` /`CUB`/`PyTorch`), `R5` TPC-H Q6/Q1/Q9 & `Q_CB1` /`Q_CB2`, `V1` Exact Top-K (`SIFT1M`/`DBpedia` vs `FAISS-GPU` /`PyTorch`), `V2` IVF-PQ (exact-divisor
  `M_sub` vs `FAISS-GPU` /`cuVS`), `V3` CAGRA Graph ANN (`deg in {32,64}` vs `cuVS` ).

## 8. Wave Implementation Plan

- **Wave 0:** Unanimous `3/3 APPROVE (0C/0H/0M)` design gate.
- **Wave 1:** Core static arena, relational kernels, Pure-Alien control plane, and Lean 4 proofs (`<= 350` lines/file).
- **Wave 2:** Dual-arch Exact, IVF-PQ, and CAGRA/HNSW vector search kernels + full Gate C/S/M/Z/A/P certification.
- **Wave 3:** A100 + H100 iterative tuning and paired A-B-B-A benchmarks.
- **Wave 4:** Unanimous `3/3 APPROVE (0C/0H/0M)` code audit, OSS hygiene (`STRICT_IP_HITS = 0`), and `SHA256SUMS`.

## 9. v1 Implementation Scope and Deferred Features

- **Implemented and Certified in v1 (`ext/ml/dw_gpu/`):**
  - 5-region static VRAM arena (`R0..R4`) with 3-way C / Pure-Alien / Lean 4 exact byte parity.
  - Thread-safe FFI registry and bounded-copy staging lease (`dw_engine_ffi.cu`, `dw_engine_ffi_tx.cu`, `dw_gpu_ffi.aln`, `alien_dw_gpu.aln`).
  - GPU relational ops: Filter/Scan (parallel wave scan + opt-in lookback), 8-bit 4B/8B Radix Sort, Tier A Hash Join (`INNER`/`LEFT_OUTER`/`LEFT_SEMI`/`LEFT_ANTI`), general Hash Group-By (`COUNT`/`SUM`/`MIN`/`MAX`/`AVG`, `DW_AGG_SKIP_NAN`/`DW_AGG_SQL_NAN`), and fused TPC-H Q6 (`dw_tpch_q6_partials_kernel`).
  - Dual-arch Vector Search: Exact Top-K (`FP32`/`FP16`/`BF16`/`INT8`/`FP8 E4M3`; L2/IP/Cosine; Split-N + binary-heap merge), IVF-PQ prebuilt import + FP32 ADC search, and CAGRA/HNSW graph search (`L_max >= 0`, `dw_vec_graph.cuh`), plus `dw_rel_fast.cuh` and `dw_vec_fast.cuh` fast paths.
  - Full Gate P (`78` public / `157` elaborated Lean theorems + planner correspondence), Gate C/S/M/Z (`0` spills, `0/0/0/0` sanitizer, `dropped == 0`), and Gate B (`B = 20, M = 30, 256 MiB` L2 flush).
- **Deferred to v2 (explicitly returning `DW_ERR_UNSUPPORTED` or scoped out in v1):**
  - Fused TPC-H Q1/Q9 and ClickBench `Q_CB1` /`Q_CB2`; `DW_COMBINE_EXPR_TREE` filters (`AND`/`OR` supported); `DW_FLAG_DETERMINISTIC` on Hash Group-By; `< 4B` keys / 11-bit / multi-CTA radix passes; Tier B partitioned Hash Join and Dense Group-By; on-GPU IVF-PQ build (`dw_vec_ivfpq_build`) and FP16 LUT opt-in; `dw_graph_prepare` and Hopper TMA/WGMMA/mbarrier specialization. Local hosts without `cuDF` /`cuVS` record those rows as
    `UNVERIFIED_MISSING_RIVAL`.

## 10. Pure-Alien PTX 7.8/8.5 Engine Retirement Update

All 29 `.cu`/`.cuh` files in `ext/ml/dw_gpu/` (`-7,251` CUDA LOC; `0` `.cu`/`.cuh` remain) have been retired in favor of a Pure-Alien PTX 7.8/8.5 and host engine:

- **Pure `--caps none` PTX 7.8/8.5 Kernels (`lib/dw_gpu_engine_ptx_*.aln`):** All 38 engine kernels are emitted from 16 modular pure `--caps none` files (`lib/dw_gpu_engine_ptx_{core,filter,filter_lb,sort_prep,sort_radix,join,join_b,agg_a,agg_q6,q6,vec_score,vec_merge,ivf,graph,graph_b,all}.aln`):
  - Scan/filter: 2-barrier warp-shuffle wave parallel scan, vector norm computation, and Kleene 3VL Filter/Scan with opt-in non-persistent 1-tile/CTA 8,192-element warp-32 decoupled lookback using monotonic `atom.global.add.u32` ticket assignment for deadlock-free progress under any CUDA CTA schedule.
    Lookback uses single-word 64-bit packed `(val << 2) | status` descriptors with one 256B-aligned `cuMemsetD8Async`, Warp-0 shuffle block prefix scan, 2x ping-pong software-pipelined 128-bit `v4.s32` non-null `I32 BETWEEN` evaluation with signed 64-bit round-trip + unsigned span guards, branch-free `uint16_t` SMEM scatter overlapped with Warp-0 lookback, and 16B-aligned `st.global.v4.u32` burst stores.
  - Sort: 8-bit WLMS stable LSD Radix Sort with 128-bit `v4.u32`/`v2.u64` non-null prep, 128-bit `v2.u64` `match.any.sync` tile histogram, 4x-unrolled block histogram scan, single-bin 128-bit coalesced tile fast path + register-held `my_cur` 4-barrier scatter, and `ld.global.nc` gather.
  - Join: Tier A Hash Join with inlined integer key/probe hot paths, PTX-relaxed `ld.relaxed.gpu.global` + CAS build, `cnt == 1` inner-join straight-line fast path, and deterministic 4-pass radix CSR grouping across all 4 join modes.
  - Group-by: 128-bit overflow-checked Hash Group-By with atomic-only shared-memory block combiner for `cap_groups <= 256` + `ld.relaxed.gpu.global`/CAS global merge, inline `COUNT_STAR`, and `SQL_NAN`/`SKIP_NAN`.
  - Q6: fused TPC-H Q6 with 128-bit `v4.s32` shipdate vector load, short-circuit predicate evaluation, and 256-thread parallel finalize.
  - Exact vector search: canonical FP32 & FP64-fallback quantized search with SM-adaptive split-N up to `1024` splits (`6` CTAs/SM for `mps >= 32`: `252` splits on A100 MIG `3g.20gb`, `792` on H100), barrier-free inner scoring loop software-pipelined 2x-unrolled canonical 32-lane strided `D=128` register-cached query fast path (`max_delta == 0` bit-exact with canonical `fmaf` oracle) + interleaved dual warp reduction + inlined 5-rank total-order warp merge.
    Top-K uses an `O(N log K)` binary max-heap + `O(K log K)` heapsort + `O(S + K log S)` binary tournament merge (`n_groups <= 1024` with finite L2 fast compare) and FP32 rerank.
  - ANN: IVF-PQ posting validation/coarse/ADC search, and CAGRA/HNSW graph beam search with `O(B log B + itopk)` batch heapsort + linear two-pointer deduplicating merge.
  - Every file is mechanically enforced `<= 16,384 B` total decoded string literals by `tools/scripts/check-pure-aln-gpu.aln` over top-level `lib/` (with an over-cap `ld.param`/`cvt`/`call` negative fixture in `m38`), and every function is `<= 140` lines.
  - Verified at `76/76` `ptxas -O3 --verbose` builds across `sm_80` (PTX 7.8) and `sm_90a` (PTX 8.5) with `0` bytes stack frame, `0` spill stores, `0` spill loads, and `0` warnings.
- **Pure-Alien Host Engine (`ext/ml/dw_gpu/dw_*.aln`, `dw_exports.map`):** The entire host engine is ported to Pure Alien (`dw_{cuda_ffi,state,ops_rel,ops_vec,ffi_reg,engine}.aln`):
  - Header-first validated closed-form arena planner (mutating `out_plan` only on `DW_OK`) and stream/event fence coordinator.
  - Gate-M split-allocation mode (`DW_SPLIT_ALLOC_MODE=1` checked via Pure-Alien `getenv`, allocating `R0..R4` as 5 independent `cuMemAlloc_v2` blocks for cross-region `compute-sanitizer` memcheck).
  - C11 atomic acquire/release health flags (`ENG_POISONED`/`ENG_QUARANTINED`) and a `clock_gettime`-mixed hash seed.
  - Per-engine `cuModuleLoadData`/`cuModuleUnload` + O(1) pre-resolved 38-slot `CUfunction` direct `cuLaunchKernel` table (zero mixed `sm_80`/`sm_90a` process collisions, zero per-launch mutex/strcmp/context overhead).
  - Ordered disjoint eager warmup (38 kernels incl. 2D grid launch + `smem=6168` dynamic-SMEM Phase-A warmup + all-fence pre-warming across column, hash-table, and 5 vector resource fences + 64-deep cross-stream event/wait pool pre-warming + `cuMemcpyHtoDAsync_v2`/`cuMemcpyDtoHAsync_v2`/`cuEventElapsedTime` + 256B/2048B `cuMemsetD8Async`).
  - 32-bit-half BigInt-free filter predicate packing, and a unified 64-slot zero-alloc FFI handle/lease registry (`5,184 B <= 8,192 B` shared `g_reg_buf`, shared post-increment token generator + pinned staging zeroing across C-ABI and `_aln` exports).
  - C boundary: reuses `ext/ml/hopper/h100_cu_driver.c` (`-DALIEN_H100_DRV_ONLY`) plus the existing `ext/ml/dw_gpu/dw_gate_z_preload.c` (`-DDW_ABI18_SHIM_ONLY` 18-arg C11 ABI adapter + Layer-1/2 Gate-Z interposer with `dladdr` caller attribution, `210 <= 220` LOC).
    Net effect: `-10` net C LOC and `+0` net H LOC across `ext/ml/`, with zero new non-`.aln` files.
  - Zero `nvcc`, zero `libcudart`, exact `46` exported `dw_*` C-ABI v1 symbols, `DF_1_NODELETE`, and empty default `CUDA_RPATH_FLAGS` (zero `DT_RPATH`/`DT_RUNPATH` on `libalien_dw_gpu_cuda.so`).
  - `make live-test`/`gate-z`/`sanitize`/`run-aln-ffi` pass `LD_LIBRARY_PATH=$(CUDA_LIB)`; direct DSO/CLI users on hosts where `$(CUDA_LIB)` is not in `ldconfig` should set `LD_LIBRARY_PATH=<CUDA_LIB>` or pass `CUDA_RPATH_FLAGS=-Wl,-rpath,<CUDA_LIB>` at build time.
- **Gate-Z Per-Thread Pre-READY Attachment Contract:** As a Pure-Alien `--lib` shared library, `libalien_dw_gpu_cuda.so` initializes a 128 KiB per-thread context once per OS thread on that thread's first `dw_*` call.
  Any worker thread participating in a zero-allocation Gate-Z steady-state window must attach once before arming (for example by calling `dw_compute_plan(NULL, NULL)`; the thread calling `dw_engine_create` is already attached).
  Once attached, `dw_*` engine code performs `0` engine-origin libc/CUDA allocations and `0` persistent `/proc/self/maps` anonymous-mapping growth in steady-state calls (verified in `m38` via `LD_PRELOAD=libdw_gate_z_preload.so` plus `/proc/self/maps` fail-closed snapshots with a `>= 128 KiB` positive control on an unattached worker thread).
  On A100 MIG `1g.5gb` with driver `libcuda.so.580.126.20`, `libcuda.so.1` itself still intermittently allocates a single `72 B` driver-internal host node (`dladdr` caller `.so` = `libcuda.so.1`, `0` engine-origin allocations, `0` CUDA/CUPTI allocations) on the same pinned warmed DSO.
  Across repeated runs on the pinned binary, H100 (`libcuda.so.580.82.07`) passed `6/6` Pure-Alien and `2/2` C++ CUPTI oracle Gate-Z trials (`0/0/0/0/0`), while A100 MIG `1g.5gb` (`libcuda.so.580.126.20`) passed `12/13` Pure-Alien Gate-Z trials and `1/4` C++ CUPTI oracle trials (`0/0/0/0` in the unified `7/7` A100 run; the remaining runs each recorded one `72 B` `libcuda.so.1` host allocation).
  All Gate-Z zero-allocation counts below report the passing unified `7/7` trials.
- **GPU-Free & In-Tree Live / Gate-Z Verification (`tests/ml/llm/m38_dw_gpu_cuda_pure_aln_test.aln`, `ext/ml/dw_gpu/test_dw_gpu_{live,gate_z}.aln`, `make test-ml-dw-gpu`, `make -C ext/ml/dw_gpu line-gate c11-check host-test aln-test aln-ffi-check spill-gate`):** Verified:
  - `0` `.cu`/`.cuh`, `0` `nvcc`/`libcudart`, zero `python3` in `line-gate`, `16/16` `--caps none` files within the string-literal cap above, and native `.o` compilation of `test_dw_gpu_{live,gate_z}.aln`.
  - `76/76` `ptxas -O3` 0-stack/0-spill/0-warning, exact `46` `dw_*` exports, `DF_1_NODELETE`, guard-page short-config (`struct_size=8`) rejection, and byte-for-byte `dw_compute_plan` parity vs C11 `dw_compute_plan_inline`.
  - Gate-M `DW_SPLIT_ALLOC_MODE=1` 5-alloc/5-free vs 1-slab default, and mixed `sm_90a`/`sm_80` creation in both orders.
  - Negative C-ABI tests (`sort` out-of-range `in_val_col`, `cuLaunchKernel` `700`/`999` poison injection), interleaved `_aln` <-> C-ABI lease token non-collision + stale-token rejection, concurrent atomic poison + lease race, all 3 DMA quarantine cases, and 64-slot registry + 8192B canary + pending `pthread_cancel`.
  - Isolated armed `valloc`/`pvalloc` host-allocator hook checks + fail-closed CUPTI arm/disarm flush/drop fault-injection checks via production `ag_gatez_cupti_arm(1)` & `ag_gatez_cupti_arm(0)`.
  - Real `LD_PRELOAD=libdw_gate_z_preload.so` DSO-observing allocation check: positive control on `dw_ffi_engine_create` `> 0`, then `0` host/CUDA/`/proc/self/maps` allocs across `50` reps = `450` op calls (including negative `i64` bounds + `_aln` lease/write/read on main and pre-attached worker threads).
  - In-tree `make -C ext/ml/dw_gpu gate-z` defaults `DW_GATE_Z_REQUIRE_CUPTI ?= 1`.
    It runs isolated Layer-1 `malloc`/`valloc`/`pvalloc` positive controls (`host>=1 cuda=0`) followed by Layer-1 + Layer-2 CUPTI CUDA positive controls (`cuMemAlloc_v2` + `cuModuleLoadData`) inside a destroyed temporary `CUcontext` BEFORE `dw_engine_create`.
    It checks non-zero `cuptiActivityFlushAll` and `cuptiActivityGetNumDroppedRecords` return codes, and prints `GATE_Z_PURE_ALN_CERTIFIED_PASS` only when `cupti_active == 1 && cupti_errs == 0` (distinct `GATE_Z_PURE_ALN_LAYER1_ONLY_PASS` if CUPTI is explicitly disabled).
    It certifies all 10 steady-state operator dispatch replays (rep 0..9 across all 9 operator families + `out_cap=1` rejection) immediately after input/index staging with zero hidden pre-arm operator warmup.
- **Live Dual-Arch GPU Certification (default-`make` zero-RPATH `libalien_dw_gpu_cuda.so` SHA-256 `c2b9661767f28b9e942a5bf5b44d69f12a5081da15a812498f0091a4877d868a`):**
  - **NVIDIA A100 (`sm_80`, MIG `1g.5gb` 14 SMs for live/Gate-Z/Gate-M/migration ABBA; MIG `3g.20gb` 42 SMs, `20,096 MiB` reported VRAM for CUB ABBA):** `7/7` PASS in one unified run (plus follow-up A100 verification of the updated `test_dw_gpu_live` reused-`%x*`/`%y*` regression passing live, all 4 split-alloc sanitizers, 3/3 Pure-Alien Gate-Z, 6/6 migration ABBA, and 4/4 CUB ABBA on the identical pinned DSO):
    - Full C++ oracle (`LIVE_DW_GPU_ALL_TESTS_PASS`) and Pure-Alien CLI `alien-dw-gpu` (`ffi_smoke_rc = 0`).
    - In-tree Pure-Alien `test_dw_gpu_live` (`PURE_ALIEN_DW_GPU_LIVE_PASS`), verifying wave==lookback including out-of-`i32` signed 64-bit `BETWEEN` bounds, `[INT32_MIN, INT32_MAX]`, inverted empty `[10, 5]`, full `8192` tile, partial `8197` tail, unaligned cross-tile `8209` `v4.u32` store burst, and 34-tile `270,341`-row ordered wave==lookback parity.
      It also verifies sort monotonicity, all 4 join modes + 100x exact-row-order stability loop, ordered NaN-failing float checks for `MIN`/`MAX` `SKIP_NAN` + `AVG` NaN propagation + finite `AVG`, and Q6 exact.
      Vector checks: FP32/INT8 exact including bit-exact `D=128` canonical `fmaf` score `0x3d4ccccd` + `K=1`/`K=16` NaN-first/+Inf/ascending-ID tie-break regressions + `32,768x128` 32-split `L_VD_LP2_B` prefetch-reuse (`30` consecutive taken backedges/split with bit-exact `0x3d4ccccd` winners at reused `%x*` offset `512` and reused `%y*` offset `520`).
      ANN checks: IVF-PQ, flat CAGRA including `itopk=256` saturated-visited merge, empty exact search beyond `staging_bytes`, and 2-level HNSW bad-CSR reject + improving hop to node 5 with `rerank=1`.
      Regressions: 40K wave-scan join, 4K deterministic duplicate-key ascending order, 4-split `Q=2, K=256` tournament merge oracle, 16K high-contention 32-bit & 64-bit join pair-membership/multiplicity + unique 8-group regressions, and `_aln` FFI.
    - **3/3 consecutive cold-process** in-tree `test_dw_gpu_gate_z` runs on MIG `1g.5gb` with `DW_GATE_Z_REQUIRE_CUPTI=1` (`host_allocs=0 cuda_allocs=0 cupti_cbs=0 cupti_mem2=0 cupti_errs=0`, `GATE_Z_PURE_ALN_CERTIFIED_PASS`).
    - CUPTI Gate-Z oracle on MIG `1g.5gb` (`0/0/0/0`, `GATE_Z_ZERO_ALLOC_CERTIFIED_PASS` in the unified `7/7` run; `1/4` across repeated `libcuda.so.580.126.20` runs as documented above), and all 4 Gate-M `DW_SPLIT_ALLOC_MODE=1` `compute-sanitizer` tools clean on BOTH C++ oracle and `test_dw_gpu_live` (8/8 runs: `memcheck=0`, `synccheck=0`, `racecheck=0 hazards`, `initcheck=0`).
    - 10-block balanced pre-port CUDA C++ migration ABBA/BAAB on `NVIDIA A100-PG509-200 MIG 1g.5gb (SMs=14)` (`20+20` samples vs pre-port DSO `37a597b5...`): **6/6 sweep, `CI_lo >= 1.0277x`, `1.397x` 5-row general / `1.400x` 6-row geomean**.
      Rows: `vec 2.8373x [2.8012, 2.8577]`, `filter 1.3243x [1.2219, 1.4089]`, `join 1.1472x [1.0780, 1.2241]`, `sort 1.1251x [1.1143, 1.1368]`, `agg 1.0953x [1.0277, 1.1519]`, fused `q6 1.4155x [1.3447, 1.4656]`.
    - Live CUB rival ABBA on `NVIDIA A100-PG509-200 MIG 3g.20gb (SMs=42)` (`bench/dw/gpu/bench_dw_gpu_abba.cu`, `B=20`, `ITERS=30`, **4/4 sweep `BEATS_RIVAL_CI95`**):
      - `R1_Filter_100M_50pct 1.16x [1.16, 1.16]` [`0.931` vs `1.084 ms`]
      - `R4_GroupBy_100M_16g 4.05x [4.05, 4.05]` [`4.874` vs `19.735 ms`; `3.01x-4.81x` across reruns]
      - `R5_TPCH_Q6_60M 1.50x [1.50, 1.50]` [`0.875` vs `1.314 ms`]
      - `V1_Exact_FP32_1Mx128_Q1 1.15x [1.15, 1.15]` [`0.830` vs `0.953 ms`; exact IDs and `<= 1e-4` normalized score parity in CUB harness, `max_delta == 0` verified in `test_dw_gpu_live`]
  - **NVIDIA Hopper H100 (`sm_90`, 132 SMs, `97,356 MiB` reported VRAM):** `7/7` PASS in one unified run:
    - Full C++ oracle (`LIVE_DW_GPU_ALL_TESTS_PASS`), Pure-Alien CLI `alien-dw-gpu` (`ffi_smoke_rc = 0`), and in-tree Pure-Alien `test_dw_gpu_live` (`PURE_ALIEN_DW_GPU_LIVE_PASS`).
      In addition to the A100 checks, H100 executes the `811,008x128` `792`-split `P=1024` `L_VM_BG` tournament merge + `L_VD_LP2_B` reused-`%x*` (`512`, `810496`) and reused-`%y*` (`524808`) bit-exact `0x3d4ccccd` `max_delta == 0` fixture natively and under all 4 split-alloc `compute-sanitizer` tools.
    - **3/3 consecutive cold-process** in-tree `test_dw_gpu_gate_z` runs with `DW_GATE_Z_REQUIRE_CUPTI=1` (`host_allocs=0 cuda_allocs=0 cupti_cbs=0 cupti_mem2=0 cupti_errs=0`, `GATE_Z_PURE_ALN_CERTIFIED_PASS`), CUPTI Gate-Z oracle (`0/0/0/0`, `GATE_Z_ZERO_ALLOC_CERTIFIED_PASS`), and all 4 Gate-M H100 `compute-sanitizer` tools clean on BOTH C++ oracle and `test_dw_gpu_live` (8/8 runs, all `0`).
    - 10-block balanced pre-port CUDA C++ migration ABBA/BAAB on `NVIDIA H100 (SMs=132)` (`20+20` samples vs pre-port DSO `37a597b5...`): **6/6 sweep, `CI_lo >= 1.0106x`, `1.393x` 5-row general / `1.401x` 6-row geomean**.
      Rows: `vec 2.6223x [2.6197, 2.6257]`, `sort 1.7633x [1.7581, 1.7669]`, `agg 1.0681x [1.0590, 1.0775]`, `filter 1.0316x [1.0249, 1.0389]`, `join 1.0301x [1.0106, 1.0467]`, fused `q6 1.4381x [1.4334, 1.4429]`.
    - Live CUB rival ABBA on `NVIDIA H100 (SMs=132)` (`bench/dw/gpu/bench_dw_gpu_abba.cu`, `B=20`, `ITERS=30`, **4/4 sweep `BEATS_RIVAL_CI95`**):
      - `R1_Filter_100M_50pct 1.02x [1.02, 1.03]` [`0.324` vs `0.332 ms`]
      - `R4_GroupBy_100M_16g 3.78x [3.78, 3.78]` [`1.582` vs `5.982 ms`; `3.78x-4.48x` across reruns]
      - `R5_TPCH_Q6_60M 1.50x [1.50, 1.50]` [`0.277` vs `0.417 ms`]
      - `V1_Exact_FP32_1Mx128_Q1 1.07x [1.07, 1.07]` [`0.311` vs `0.332 ms`; exact IDs and `<= 1e-4` normalized score parity in CUB harness, `max_delta == 0` verified in `test_dw_gpu_live`]
  - FAISS-GPU rival rerun (`bench/dw/gpu/bench_dw_gpu_vs_faiss.cu`, rewired to `alien_dw_gpu_cuda.h` with strict both-side finite parity checks) is tracked as follow-up on hosts with FAISS-GPU installed; pre-port FAISS-GPU numbers remain in `bench/dw/gpu/results_{a100_sm80,h100_sm90a}.json`.
