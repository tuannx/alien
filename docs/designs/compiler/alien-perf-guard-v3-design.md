# Alien Perf-Guard v3.0 Architecture and Contract Design

## 1. Overview and Goals

Alien Perf-Guard v3.0 (`tools/scripts/check_perf_guard.aln` plus modular sub-libraries under `tools/scripts/perf_guard/`) replaces the v2.2 monolith with a fail-closed, multi-target, multi-pillar performance, size, memory, and microarchitectural regression gate.

Design principles:
- **Zero silent creep and zero silent weakening:** Budgets tighten deterministically via compare-and-swap ratcheting (`--ratchet`), never widen silently, and are checked against a baseline commit via `--check-budget-diff <base-ref>` and a two-gate verdict (`--baseline <report.json>`).
- **Real runtime residency, not just GC counters:** Measure actual Linux process residency (`VmHWM`, `VmRSS`, `smaps_rollup` `Rss` and `Private_Dirty`) across streaming arenas, 12MP JPEG decode+resize pipelines, `--lib` C-FFI exit/slab-pool trimming, and multi-worker ACR actor churn.
- **Close the `rep movs` and microarchitectural blind spots:** Collect `instructions:u`, `cycles:u`, `branches:u`, and `branch-misses:u` in a single unmultiplexed `perf stat` pass.
  Gate deterministically on `instructions:u` and `branches:u`; keep noisy `cycles:u`, `branch-misses:u`, and `wall` advisory (`WARN`-only) when `perf` instruction counts are active (v3.0.1: prevents 32-way parallel self-load false reds, reserving quiet-core 3-rep `wall` FAIL for non-`perf` fallback hosts).
  Run a deterministic `valgrind --tool=cachegrind --cache-sim=yes` lane (`Ir` and `D1 misses`) on copy/hot kernels so `rep movsb` copy explosions fail loudly.
- **Complete cross-target, single-codec, and multi-pillar coverage:** Validate and budget ELF64, Mach-O64, COFF/PE64, Wasm32 (per-section lists in Section 6), and AMBC outputs.
  Enforce 5 isolated single-codec `--lib -Os` tree-shaking builds with zero forbidden cross-codec symbol leaks, and cover every major Alien pillar plus developer-loop latency.
- **Fast parallel execution with isolated `stage2_self`:** Replace the coarse 16-job wave barrier with a dynamic up-to-32-core per-CPU pinned actor work queue for Phase-1 measured compiles (Band 2) plus lower-priority idle-core backfill (Bands 1 and 0, conditions in Section 7).
  Targets: `<= 30 s` for `--quick`, `<= 1.5 min` for `--full`, and `<= 3 min` for `--full --heavy`.
  Run `stage2_self` in its own dedicated quiet phase (3 dedicated pinned physical cores, re-confirming strictly solo on FAIL/IMPROVED, or strict solo; see Section 7) so Phase-1 contention never inflates `mem.stage2_self.max_rss_kb`.

## 2. Module Layout (Under `tools/size_ratchet.sexp` Caps)

Every module stays well below the 3,000-line `tools-file` cap and 150-line function cap enforced by `tools/size_ratchet.sexp`:
- `tools/scripts/check_perf_guard.aln`: thin CLI entrypoint, argument parsing, orchestration, and exit-code handling.
- `tools/scripts/perf_guard/catalog.aln`: declarative catalogs for compiles, cross-targets, isolated codecs, multi-pillar apps, runtime benchmarks, memory/RSS scenarios, cachegrind copy kernels, developer-loop targets, and invariants.
- `tools/scripts/perf_guard/formats.aln`: pure-Alien structural validators and section extractors for ELF64 (4-bucket `.text`/`.rodata`/`.data`/`.bss` + `.rela` + dirty pages), Mach-O64, COFF/PE64, Wasm32 (`.code`/`.data`/`.custom` + `gz9`), AMBC, single-codec symbol-table leak audit, disassembly hygiene, and source/lib/tools file-cap invariants.
- `tools/scripts/perf_guard/measure.aln`: dynamic per-CPU actor work queue (up to 32 quiet physical cores), multi-counter PMU runner (`instructions:u,cycles:u,branches:u,branch-misses:u`), `maxrss` wrapper, `env -i` compile and runtime isolation, extended x86/AArch64 `host-id`, cachegrind runner, and developer-loop/unpinned-parallel runners.
- `lib/devtools/perf_guard_verdict.aln`: `alien-perf-guard/v3` schema loader (backward-compatible v2 reader), hard-coded category ceiling checks, two-gate verdict (`--baseline` per-commit delta + tight cumulative cap + `debts` and `raises` ledgers), `--check-budget-diff <base-ref>`, fail-closed `--strict-new`/`--strict-profile` enforcement, unconditional `sizes` orphan check, and flock-CAS ratcheting (never writing on failed runs).
- `tools/scripts/perf_guard/report.aln`: report rendering (apps first, microbenchmarks second, `once-wall-p` as `[INFO]`), fractional goal formatting, JSON report v2 with full provenance, stale-report cleanup/error overwrite on exit 2, and `--compare <base.json> <head.json>`.
- `tools/scripts/perf_guard/selftest.aln`: comprehensive unit and contract tests for parsers, binary formats, verdict rules, budget-diff tampering, cachegrind/RSS parsing, and provenance.
- `tools/scripts/bisect_perf_guard.aln`: clean `git bisect` helper using `make -B build/alien-compiler` per commit so stale mtimes never hide compiler changes.

## 3. Schema v3 Contract (`bench/perf_guard/budgets.json`)

Schema identifier: `"schema": "alien-perf-guard/v3"` (v1 and v2 files remain readable for backward compatibility).

Top-level keys (unknown keys rejected in v3):
- `schema`: `"alien-perf-guard/v3"`.
- `notes`: array of short documentation strings.
- `tolerance_bp`: integer tolerances per category, hard-capped in code:
  - `compile_insns`: `<= 500` (default `500`, two-gate cumulative cap tighter when `--baseline` is active)
  - `runtime_insns`: `<= 300` (default `300`)
  - `cycles`: `<= 800` (default `800`, WARN-only when `perf` instruction counts are active; quiet-core 3-rep median ratchet)
  - `branches`: `<= 500` (default `500`)
  - `branch_misses`: `<= 1500` (default `1500`, 50,000-miss floor; WARN-only when `perf` instruction counts are active; quiet-core 3-rep median ratchet)
  - `cachegrind`: `<= 300` (default `300`, exact `Ir` and `D1` miss simulation)
  - `size`: `<= 200` (default `200`, with tight absolute byte overrides for isolated single-codec libs)
  - `mem`: `<= 1000` (default `500` for runtime RSS/GC)
  - `rss`: `<= 1000` (default `1000` tolerance and `1000` ratchet floor for compiler peak RSS `mem.*.max_rss_kb`; requires `n >= 3` samples to FAIL, report IMPROVED, or ratchet, except multi-threaded `mem.deltablue_o2_x64_par.max_rss_kb` which is advisory WARN-only and never auto-tightened on existing budgets)
  - `wall`: `<= 2500` (default `1000`; FAILs only on quiet-core 3-rep medians when `perf` is unavailable, WARN-only when `perf` instruction counts are active)
  - `invariant`: strictly `0`
- `ratchet_floor_bp`: minimum win in basis points before `--ratchet` lowers a budget (`25` for instructions/cachegrind, `0` for sizes/invariants, `300` for runtime mem, `1000` for compiler RSS/wall).
- `abs_limit_bytes`: optional map of exact maximum byte growth overrides for tiny/tree-shaken targets (for example, each single-codec `--lib -Os` target caps growth at `+4096 B`, catching any `+8.1 KB` cross-codec leak regardless of percentage).
- `workloads`: map from workload path to expected SHA-256 hex digest (flags unintentional workload edits).
- `debts`: array of `{metric, since, owner, reason, expires}` tracking acknowledged temporary over-budget rows.
- `raises`: array of `{metric, old, new, reason, approver}` documenting reviewed budget raises.
- `goals`: informational north-star targets.
- `sizes`: host-independent sizes and invariants (all invariant budgets must be `0`).
- `profiles`: array of `{host, metrics}` keyed by architecture, CPU model, and ISA feature subset (never hostnames).

## 4. Verdict, Fail-Closed Rules, and `--check-budget-diff`

- **Fail-closed defaults on required runs:**
  - `make check-perf-guard` and `make check-perf-guard-quick` pass `--strict-profile` (which enables `--strict-new`, requires matching host profile, forbids skipped measurements, and fails on any unbudgeted non-`[INFO]` metric).
  - Deleting a budget, emptying a host profile, widening `tolerance_bp`, or removing a workload exits non-zero.
  - `check-orphans` ALWAYS validates `sizes` in unfiltered `--full` runs, even when `perf` is unavailable.
  - `once-wall-p` wall rows (`stage2_self`, `full1`, and `deltablue_o2_x64_{par,warm}` compiles) are classified as `[INFO]` by workload ID instead of `[NEW]`, eliminating alert fatigue.
- **Two-gate verdict (`--baseline <report.json>`):**
  - Gate 1 (per-commit delta): compares each measured metric against the baseline report value using tight per-commit delta bounds (`+0.5%` compile insns, `+0.3%` runtime insns, `+0.2%` size or `abs_limit_bytes`, `+1%` Cachegrind/branches, `+5%` runtime RSS/GC, `+10%` compiler peak RSS when both baseline and head have `n >= 3` samples, warning if either side has `n < 3` or for multi-threaded `mem.deltablue_o2_x64_par.max_rss_kb`).
    Any jump exceeding Gate 1 fails even if cumulative budget headroom remains. Noisy `wall`/`cycles`/`branch_misses` do not hard-fail Gate 1 when `perf` instruction counts are active.
  - Gate 2 (cumulative budget): compares against `budgets.json` (plus `debts` tracking for acknowledged temporary overages).
- **`--check-budget-diff <base-ref>` (`make check-perf-guard-diff`):**
  - Reads `<base-ref>:bench/perf_guard/budgets.json` via `git show` and compares against the working tree's `bench/perf_guard/budgets.json`.
  - Hard-fails (exit 1; exit 2 on git/JSON harness errors) if `schema` downgraded, any `tolerance_bp` or `ratchet_floor_bp` value increased, any `sizes`, `abs_limit_bytes`, or profile metric was deleted, any host profile was removed or emptied, any `workloads` entry was deleted or altered, or any metric budget increased.
    Each such change passes only if `<base-ref>..HEAD` carries an exact per-item trailer (`Perf-Budget-Raise: <key> <old>-><new> <reason>`, `Perf-Budget-Delete: <key> <reason>`, `Perf-Workload-Update: <path> <old-sha>-><new-sha> <reason>`, or `Perf-Profile-Rename: <old-host> -> <new-host> :: <reason>`). Blanket waivers are rejected.
- **Provenance and stale-report hygiene:**
  - Report JSON (`"schema": "alien-perf-guard-report/v2"`) includes `run_id`, `git_sha`, `git_dirty`, `compiler_sha256`, `tool_versions`, `host`, `flags`, `expected_count`, `measured_count`, `status`, `errors`, and `rows`.
  - On exit 2 (harness/config error) with `--json-out <path>`, the guard ALWAYS writes an `"status":"ERROR"` JSON report (never leaving a stale `"status":"PASS"` file behind).
  - `--ratchet` NEVER writes when `rc != 0` (any regression or harness error blocks ratcheting).

## 5. Runtime Memory, RSS, and Copy-Volume Guards

- **Real Runtime RSS (`bench/perf_guard/mem_rss.aln` + `bench/perf_guard/lib_rss_mod.aln` + `bench/perf_guard/lib_rss_host.c`):**
  - Reads Linux `/proc/self/status` (`VmHWM:`, `VmRSS:`) and `/proc/self/smaps_rollup` (`Rss:`, `Private_Dirty:`) directly inside the measured process, avoiding Linux 6.16 `ru_maxrss` per-CPU counter rounding.
  - Scenario 1 (`rss_arena_stream`): 64 MiB streaming loop in 1 MiB `with-arena` chunks, reporting `peak_hwm_kb` and `steady_rss_kb` (catches `39 -> 141 MB` arena balloons).
  - Scenario 2 (`rss_jpeg_12mp`): real 12MP (`4000x3000`) JPEG decode + resize through a persistent `--lib` C host, reporting `peak_hwm_kb`, `mid_rss_kb`, and `idle_rss_kb` (catches `+118 MB` mid-call LOS and post-call retention leaks).
  - Scenario 3 (`rss_lib_trim`): `--lib` C-FFI 48 MiB transient + cross-thread `rt_slab_pool` exit trim, reporting `peak_hwm_kb` and `post_exit_rss_kb`.
  - Scenario 4 (`rss_acr_churn`): multi-worker ACR actor-churn steady-state `VmRSS` (`steady_rss_kb` and `peak_hwm_kb`).
  - Existing `mem.*.peak_live_bytes` (from `ALIEN_GC_STATS` `TC+168`) stays actively budgeted at `+5%` in Wave 1 so existing memory regression gates never loosen (the counter reflects last-GC survivor bytes without LOS). A separate Wave 2 `src/` topic branch (`perfguard/true-peak-gc-stats`) upgrades `PEAK_LIVE` to a true monotonic high-water mark and adds `PEAK_LOS` and `ARENA_PEAK` telemetry in `src/xa_air_rt_w1_sys_gc_b.aln`.
- **Copy-Volume Cachegrind Guard (`bench/perf_guard/copy_kern.aln`):**
  - Runs deterministic `valgrind --tool=cachegrind --cache-sim=yes` with pinned cache geometry (`--I1=32768,8,64 --D1=32768,8,64 --LL=8388608,16,64`) and private per-task `--cachegrind-out-file` on core copy and hot kernels (`copy_concat`, `copy_slice`, `hot_json`), parsing exact `Ir` (`runtime.<id>.cg_ir`) and `D1mr + D1mw` (`runtime.<id>.cg_d1m`).
  - A 200 MiB `rep movsb` copy regression that moves `instructions:u` by only `+0.68%` explodes `D1 misses` by >300x and fails cleanly.
  - Hard-fails under `--strict-profile` if `valgrind` is absent (optional skip only without `--strict-profile`).

## 6. Multi-Target Formats, Single-Codec Tree-Shaking, Pillars, and Dev Loop

- **Multi-target formats (`tools/scripts/perf_guard/formats.aln`):**
  - Cross-target compiles: `aarch64-apple-ios -Os --lib`, `aarch64-apple-darwin -O2`, `aarch64-linux-android -Os --lib`, `x86-64-pc-windows-msvc -O2 --lib`, `wasm32-wasi -O1`.
  - Leaf-promoted C-ABI anti-bloat targets (`bench/leaf_cabi/kernels.aln`, frozen in `workloads`): `leaf_cabi_x64` (`quick`, `gs` TLS TC), `leaf_cabi_x64_r15` (`full1`, `--lib-tc=r15`), `leaf_cabi_a64` (`full1`), and `leaf_cabi_win64` (`full1`, `--win64-leaf-tier2`) with full ELF64 and COFF/PE64 section budgets (`.bytes`, `.text`, `.rodata`/`.rdata`, `.data`, `.bss`, `.rela`, `.pdata`, `.xdata`, `.dirty_pages`).
  - Source and template volume anti-bloat budgets (`+2%`): `size.src.loc` (hand-written `src/*.aln`), `size.lib.loc` (all `lib/**/*.aln`), and `size.rt_templates.bytes` (all generator-owned `src/xa_air_rt_x64_tmpl_*.aln` shards).
  - Pure-Alien structural validators and section extractors for ELF64 (`.text`, `.rodata`, `.data`, `.bss`, `.rela`, dirty pages), Mach-O64 (`__TEXT,__text`, `__TEXT,__const`, `__DATA,__data`, `__DATA_CONST`), COFF/PE64 (`.text`, `.rdata`, `.data`, `.pdata`, `.xdata`, `.bss`), and Wasm32 (`.code`, `.data`, `.custom`, `gz9`).
- **5 isolated single-codec `--lib -Os` tree-shaking targets (`bench/perf_guard/codecs/`):**
  - `codec_webp_only_a64`, `codec_jpeg_only_a64`, `codec_png_only_a64`, `codec_gif_only_a64`, `codec_yuv_only_a64` targeting `aarch64-linux-android -Os --lib`.
  - Budgeted with tight absolute byte growth caps (`+4096 B`, catching `< 8.1 KB` leaks) PLUS `invariant.codec_shake_leaks = 0` auditing symbol tables for forbidden cross-codec `rt_w1r5_*` / `rt_r5_*` symbols.
- **Multi-pillar coverage:**
  - All 11/11 AWFY benchmarks run from vendored frozen copies under `bench/perf_guard/awfy/` (pinned at pre-`f7fa337ac` and hash-frozen in `budgets.json` `workloads` alongside `examples/hello_pure.aln`, `bench/perf_guard/mini_alien.aln` (vendored at pre-`52f2f5a7b`), and `tests/multi_target/fixtures/leaf_cabi/pc.aln`) so benchmark-repo tuning under `bench/awfy/aln/` never shifts compiler/runtime budgets, while live app and pillar entrypoints remain unfrozen to guard real app bloat.
  - `AlienDW` (`bench/dw/bench_dw.aln`), `AlienAudio DSP` (`examples/audio_rt/studio/opus_audition_wasm.aln`), `AlienOS/AlienFS` (`examples/alien_os/fs_wasm.aln`, `bench/alien_os/alienfs_bench.aln`), and `AlienGames` (`examples/games/hyperion_3d/hyperion_3d_wasm.aln`).
  - `AlienBrowser Full` and `_slim` (`examples/alien_browser/browser_wasm.aln`, `browser_wasm_slim.aln`), `Alien-ML Mobile` (`lib/ml_mobile/kernels_q8.aln`), and `AlienTouch Swift/Kotlin codegen` (`examples/touch/emit_swift.aln`, `emit_kotlin.aln`).
  - `SciComp` (`bench/scicomp/bench_scicomp.aln` + `bench/perf_guard/scicomp.aln`), Wasm32 media (`lib/media_ffi_decode_wasm.aln`, `lib/media_ffi_full_wasm.aln`), and multi-worker ACR (`ALIEN_ACR_WORKERS=4` in `bench/perf_guard/actors.aln`).
- **Developer-loop metrics:**
  - `-O0` compiles (`hello_o0_x64`, `deltablue_o0_x64`).
  - Warm incremental compile (reusing macro/module cache on `deltablue_o2_x64`, pinned 1-core with `ALIEN_POOL_MAX_WORKERS=1` / `ALIEN_PAR_WORKERS=1`).
  - `alien-ir-verify` timing (`tools.ir_verify_richards`).
  - Live `AMDP v1` patch-to-apply latency (`bench/perf_guard/amdp_guard.aln`).
  - Solo unpinned parallel compiler speed and peak RSS (`compile.deltablue_o2_x64_par`, capped to at most 8 total threads via `ALIEN_POOL_MAX_WORKERS=8` / `ALIEN_PAR_WORKERS=8` to reduce high-core worker wake-up RSS variance).
    - `mem.deltablue_o2_x64_par.max_rss_kb` is advisory WARN-only and never auto-tightened on existing budgets across Gate 1, Gate 2, `--ratchet`, and `--compare` due to ~10-12% non-deterministic 8-worker scheduling/arena overlap.
    - Single-threaded `mem.deltablue_o2_x64.max_rss_kb` and bit-for-bit ELF SHA-256 parity across all 3 `--full` parallel repetitions stay hard-gating.
    - All taskset-pinned 1-core measured compiles use `single-compile-env` (`ALIEN_POOL_MAX_WORKERS=1` / `ALIEN_PAR_WORKERS=1`) so 1-CPU pinned compiles do not spawn a background worker thread on the same core, keeping run-to-run RSS variance under ~1% without serializing Phase 1.
  - Enforced startup latency (`startup.hello`, `startup.eval`).

## 7. Scheduler, Timing Targets, and Verification Acceptance Criteria

- **32-core dynamic per-CPU actor work queue:**
  - Picks up to 32 quiet physical cores (1 thread per physical core, excluding CPU 0).
  - Phase 1: measured compiles sorted longest-first in Band 2 on the 32-core dynamic pool.
    - Idle cores are backfilled with non-RSS compile repetitions 2..3 (Band 1, when `maxrss` and `>= 32 GiB` headroom are active) and pinned cost-0 unmeasured runtime builds (Band 0, when pinning is active; else separate build-before-compile barrier), never sharing a core with any measured compile.
    - `deltablue_o2_x64` remains in `extra-reps` (zero full-vs-solo RSS inflation).
    - `pc_lib_os` runs all repetitions strictly solo pinned to one quiet physical core in Phase 2 (`[INFO] solo RSS pc_lib_os (reps: ... KiB)`) so Phase-1 parallel load cannot inflate its peak RSS.
      It fails closed when `maxrss` is active without CPU pinning, and records `pc_lib_os_rss_solo: true` in JSON reports so `--baseline` / `--compare` reject legacy parallel vs solo comparisons.
  - Phase 2: runtime benchmarks, `extra-reps`, live `/proc/self` RSS scenarios, Cachegrind kernels, solo RSS compiles (`pc_lib_os`), solo dev-loop probes, and a dedicated isolated `stage2_self` phase:
    - `stage2 RSS: 3-core` on normal budgeted runs with `>= 32 GiB`, `>= 3` cores, and `maxrss`.
    - Automatic verified cleanup + `stage2 RSS: solo-confirm` if the 3-core median would FAIL, beat the `-10%` RSS ratchet floor, or has `max/min > 1.10` bimodal spread, while preserving any fixed-point or deterministic PMU violation.
    - Strict `stage2 RSS: solo` directly under `--ratchet`, `--baseline`, `--stage2-solo`, unbudgeted hosts, low RAM, `< 3` cores, or 1 solo rep without `maxrss`.
    - Solo / `solo-confirm` paths adaptively expand 3 -> 5 reps when `max/min > 1.10`, never ratchet/seed `mem.stage2_self.max_rss_kb` unless all reps agree within 5%, and print every rep KiB in the `[INFO] stage2 RSS:` line.
    - JSON reports record `stage2_rss_mode` and `stage2_rss_ratchet_ok` so `--baseline`/`--compare` reject mixed `3-core` vs `solo` comparisons and suppress unstable `IMPROVED` rows.
  - Phase 3: binary size matrix, multi-target ELF64/Mach-O64/COFF/Wasm32 format validation, source/template anti-bloat scans, and invariants (including `stage2_fixed_point`).
  - Target wall times: `make check-perf-guard-quick <= 30 s`, `make check-perf-guard` (`--full --heavy`) `<= 3 min`.
- **Mandatory fault-injection acceptance suite (all 5 MUST exit non-zero):**
  1. `with-arena` RSS balloon injection fails `mem.rss_arena_stream.peak_hwm_kb` / `steady_rss_kb`.
  2. 12MP JPEG retention leak injection fails `mem.rss_jpeg_12mp.idle_rss_kb`.
  3. `+8.1 KB` WebP-to-PNG codec leak injection fails `invariant.codec_shake_leaks` and `size.codec_webp_only_a64.bytes`.
  4. 200 MiB `rep movsb` copy regression injection fails `runtime.copy_concat.cg_d1m` / `cg_ir`.
  5. Budget tampering (deleting a budget, emptying a host profile, widening `tolerance_bp`, or raising a budget by `+5%`) fails `--check-budget-diff` and `--strict-profile`.
