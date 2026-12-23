# Rational Non-Pareto Tradeoff Framework: Formal Normative Specification

> **Developer quick guide:** Start with [`docs/tradeoff-framework.md`](../../tradeoff-framework.md) for the 2-minute summary, hurdle rates, compiler code-size policy, and trailer cookbook.

Status: frozen v1 (Wave 1 approved; amended 2026-12-20 and clarified 2026-12-21 for compiler-code-size re-baselining).

- **Maintainer Policy Amendment (2026-12-20, clarified 2026-12-21; live now for `budgets.json`, mirrored in `tradeoff.json` when Wave 2 lands):** Compiler code size (`size.src.loc`, `size.compiler.text`, `size.compiler.bytes`) may grow and be re-baselined in [`bench/perf_guard/budgets.json`](../../../bench/perf_guard/budgets.json)
  via a metric-scoped `Perf-Budget-Raise: <m> <old>-><new> compiler-size-policy: <evidence for conditions 1-3>` trailer reviewed under the `src/` 3-LLM tier (rebasing `eff_best` through the standard reviewed metric-scoped rebase path).
  - **Pre-growth baseline:** for each re-baselined metric `m`, the commit where `m`'s budget in `budgets.json` was last re-baselined. When unrelated commits landed in between, conditions (1)-(2) may be verified across the matched per-commit before/after deltas of the commits being re-baselined since that commit.
  - **(1) Compile time not compromised:** ZERO `-O0`/`-O1` compile-time regression (Rule 3 guards hold); the `epsilon_bp` `+0.10%` tolerance applies ONLY to `-O2` compile time, measured against the pre-growth baseline. Pre-existing unrelated compile-speed debt (such as `compile.stage2_self.insns`, `compile.app_scicomp_x64.insns`) never deadlocks a re-baseline and stays untouched as visible `FAIL`s on its own budgets.
  - **(2) Runtime not compromised:** ZERO `runtime.o2_geomean.insns` or `runtime.*.insns` regression against the pre-growth baseline (the `epsilon_bp` tolerance does not apply), with zero `#1` surrenders.
  - **(3) Zero mindless copy-pasta & verified self-hosting:** every modular `src/*.aln` file stays `<= 3,000` LOC, every function `<= 150` LOC per [`AGENTS.md`](../../../AGENTS.md), and the exact `Stage-2 == Stage-3` fixed point holds.
  - **Not eligible:** emitted user-program sizes (`-Os`, mobile `*_a64`, Wasm32 `*_wasm32`, `hello_*`, `deltablue_*`, `symbolic_lisp_*`, `app_*`, `size.rt_templates.bytes`) and all compile-time and runtime budgets. `-Os`/mobile/Wasm32/`hello_*` and `-O0`/`-O1` compile rows stay strictly downward-only (`+0` raises); `-O2` compile-time, runtime, and `-O2` emitted-size rows stay zero-budget-raise outside a reviewed Layer 3 Tradeoff gate.
  - **Final-gate carve-out:** on a standalone re-baselining commit (raising only these 3 metrics), a pre-existing unrelated Gate 2 `FAIL` stays reported and does not block it iff the row is outside `size.src.loc`/`size.compiler.*`, its budget is unchanged from the parent, and Gate 1 holds with no regression against the matched pre-growth baseline (3-LLM reviewers attest this until `universal-final-gate` filters it mechanically).
- **Related docs:** [`AGENTS.md`](../../../AGENTS.md), [`docs/README.md`](../../README.md), [`docs/design-review.md`](../../design-review.md), [`bench/perf_guard/README.md`](../../../bench/perf_guard/README.md).
- **Implementation waves:** **Wave 1** (this frozen spec); **Wave 2** (`bench/perf_guard/tradeoff.json`, `--score-tradeoff` inside [`tools/scripts/check_perf_guard.aln`](../../../tools/scripts/check_perf_guard.aln) / [`tools/scripts/perf_guard/`](../../../tools/scripts/perf_guard/) , and [`tools/scripts/check_pre_push.aln`](../../../tools/scripts/check_pre_push.aln) enforcement); **Wave 3** (`schema: 2` live history in
  [`bench/history/perf_guard.jsonl`](../../../bench/history/perf_guard.jsonl) / [`tools/scripts/bench_history.aln`](../../../tools/scripts/bench_history.aln) and isolated base-controlled CI authority).

## Core Principle: Strictly Additive Log-Ratio Accounting

All tradeoff math uses natural log ratios over exact positive ratios (`before > 0`, `after > 0`) for exact telescoping additivity (`sum ln(v_k / v_{k-1}) == ln(v_n / v_0)`):

- **Signed improvement (gain):** `g = -ln(after / before)`; **signed regression (cost):** `c = +ln(after / before) = -g`.
- **Per-family zero & transition domains (exact JSON integer tokens; float/exponent tokens fail closed):**
  - `exact_zero` (Rule 1 `invariant.*`): `0` passes; `> 0` immediately returns `REJECT_RED_LINE`.
  - `nonneg_num` (`mem.*.{alloc_bytes,peak_live_bytes}`, `runtime.leaf_cabi.insns`, Rule 5 `.loc` rows): `0 -> 0` and `positive -> 0` always pass (`c_eff = 0`, latching `zero_locked = true` on `mem.*` byte metrics); `0 -> positive` on zero-locked/sticky-zero `mem.*` returns `REJECT_RED_LINE`.
  - `nonneg_int_ceiling` (`mem.*.gc_count`, Rule 2a/2b `.loc` rows, Rule 4 rows): enforced strictly by `budgets.json` integer ceilings and Gate 1 (never log-priced or placed in Debt-Bank `eff_best`; `sticky_zero: true` on `gc_count` rejects `0 -> positive` via `REJECT_RED_LINE`).
  - `pos_num`: all remaining instruction/byte/RSS metrics (`<= 0` fails closed).
- **Deadbands & full PMU cohort:** Cost deadband `epsilon_bp`: `10` bp (`0.10%`) for `compile_insns`/`runtime_insns`, `0` bp for `size`, `50` bp (`0.50%`) for `mem`. Gain deadband `epsilon_gain_bp`: `10` bp across the 4 canonical profile aggregates. Authoritative scoring requires a full PMU-capable `make check-perf-guard` cohort (never `--quick`).

## Total Exhaustive Semantic Metric Partitioning (`bench/perf_guard/tradeoff.json`)

Every canonical metric ID in [`bench/perf_guard/budgets.json`](../../../bench/perf_guard/budgets.json) (all 961 live IDs) maps to **exactly one** rule with 100% parity against [`tools/scripts/perf_guard/catalog.aln`](../../../tools/scripts/perf_guard/catalog.aln):

1. **Rule 1 (`invariant`, `exact_zero`, non-waivable Red Line, 11 IDs):** `invariant.*`.
2. **Rule 2 (`frozen_or_target_size_redline`, 101 IDs):**
   - **Rule 2a (non-waivable `abs_limit_bytes` ceilings, 11 IDs):** `size.{examples,tests,tools}_non_aln.loc` (`+0`), `size.ext_ml_{c,cu,h}.loc` (`+1`), `size.codec_*_only_a64.bytes` (`+4096 B` capped by `min` with `2%` tol); Step 3 forbids spending any Rule 2a metric (`0 bp`).
   - **Rule 2b (waivable `-Os` / Mobile / Wasm32 / `hello_*` / `ext_*` Red Lines, 90 IDs):** whole-binary `.bytes`/`.code`/`.gz9` for `-Os`, `aarch64*`, `wasm32*`/`wasi`, `hello_*`, `ext_*` (format-verified `<= 256 B` `section-transfer` padding allowed on whole-binary ELF/Mach-O/Wasm `.bytes`).
3. **Rule 3 (`fast_dev_compile_redline`, waivable Red Line, `epsilon_bp = 10`, 23 IDs):** all 23 `-O0`/`-O1` `compile.<w>.insns` rows.
4. **Rule 4 (`excluded_from_tradeoff_pricing`, 656 IDs):** excluded from ROI/Debt-Bank only while retaining live `verdict.aln` semantics (`size.tests.loc`, `*.{wall_us,cycles,branches,branch_misses}`, secondary section breakdowns, `mem.deltablue_o2_x64_par.max_rss_kb`).
5. **Rule 5 (`priced`, 6 buckets covering all remaining 170 IDs):** `o2_compile_time` (57 IDs, Debt Bank), `compiler_size` (3 compiled artifacts + 15 source `.loc` rows excluded from 8% Debt Bank), `o2_emitted_size` (37 IDs, Debt Bank), `peak_rss` (21 IDs, Debt Bank), `gc_alloc` (12 IDs: byte metrics in Debt Bank, `.gc_count` ceiling-only), `runtime_tail` (25 IDs, not in Debt Bank).
6. **Rule 6 (`unmapped_fail_closed`):** any unmapped metric fails closed.

### Reserved Aggregate Gain IDs (1-to-1 with Canonical Profiles)

- `runtime.o2_geomean.insns` (`profile=o2`), `compile.o2_geomean.insns` (`profile=o2-paydown`), `compile.o1_geomean.insns` (`profile=fast-dev`), `size.os_geomean.bytes` (`profile=footprint`).

## Layer 1: Pareto Purification Gate (Mandatory First Step)

Before scoring any non-Pareto tradeoff, exhaust: (1) **profile separation** (never leak `-O2` cost into `-O0`/`-O1`/`-Os`/mobile/Wasm32); (2) **algorithmic & prescan hygiene** (zero avoidable `O(N^2)` walks or redundant CFG/dominator/liveness rebuilds); (3) **cost-model tuning** (thresholds/inline/spill guards). Reviewers reject proposals skipping Layer 1.

## Layer 2: Non-Negotiable Red Lines (Infinite Cost)

- **Absolute non-waivable invariants:** Zero correctness/memory/proof regressions, Rule 1 `invariant.* == 0`, zero `0 -> positive` transitions on `zero_locked`/`sticky_zero` metrics, `Stage-2 == Stage-3`, `STRICT_IP_HITS = 0`, zero avoidable Big-O regressions, zero `#1`-lead surrenders in `rival_roster`, Rule 2a ceilings, and modular file/function LOC caps.
- **Waivable cross-profile Red Lines (scoped Tier C `Maintainer-Approval:` only):** Rule 3 fast-dev `-O0`/`-O1` compile speed (`10 bp`) and Rule 2b target/profile footprint (`0 bp` beyond verified `<= 256 B` `section-transfer` padding). Waiving excludes only that named metric from `ROI_norm` while keeping Gate 2 (`budgets.json`) binding.

## Layer 3: Canonical Profiles, Strictly Monotone Eligibility & Approval, and Material Runtime-Win Floor

- **Generality multiplier (`M`):** `scope=general` (`1.0`, multi-workload & cross-target), `scope=single-target` (`0.5`, tracked parity follow-up), `scope=narrow` (`0.2`, lawful threshold tuning or [`lib/`](../../../lib/)/[`ext/`](../../../ext/) optimization; never benchmark hacks in [`src/`](../../../src/)).
- **Composite utility:** Per bucket `c_B = max_{m in B} c_eff(m)`. Effective hurdle `H_eff_B(p) = H_B(p) * D_mult_B` (`D_mult_B = 2.0` if bucket `B` is in Pay-Down Mode or has projected drift `>= 6.0%`, else `1.0`). `U_cost(p) = sum_B (H_eff_B(p) * c_B)` and `ROI_norm(p) = (M * g_p) / U_cost(p)` (`>= 1.0` to pass, `>= 1.5` for Tier A).
- **`-O2` compile-time ownership & material runtime-win floor:** Only `profile=o2` may spend `o2_compile_time > +0.10%` (requiring `ROI_norm(o2) >= 1.0`, `runtime.o2_geomean.insns` reduction `>= 1.00%` or `#1` flip `>= 10.00%`, plus Wave 3 external `ext_wall_us` confirmation `>= 0.50%` with non-overlapping IQR `Q3(head) < Q1(base)`).
- **Strictly monotone multi-profile selection:** Evaluate every profile `p in S` (separately evaluating unbonused `o2` at `H = 4.0` vs `#1`-flip bonused `o2` at `H = 3.0` so a bonus never downgrades Tier A to Tier B). Pick the passing candidate with least-restrictive tier (`Tier A` before `Tier B`), then highest `ROI_norm`, then fixed tie-break `o2 (unbonused) > o2 (bonused) > footprint > fast-dev > o2-paydown`.
- **Hurdles & normal caps:**
  - `profile=o2`: `o2_compile_time` `H=4.0` (`<= +3.00%`, borderline `(+3..+4%]` requires `>= 15%` runtime gain), `o2_emitted_size` `H=2.0` (`<= +8%`), `compiler_size` `H=0.5` (`<= +2%`), `peak_rss` `H=2.0` (`<= +3%`), `gc_alloc` `H=2.0` (`<= +5%`), `runtime_tail` `H=2.0` (`<= +2%`, borderline `(+2..+4%]`).
  - `profile=o2-paydown` (Tier B): `o2_compile_time` reject, `runtime_tail` `H=4.0` (`<= +1%`, zero `#1` surrenders), `o2_emitted_size` `H=2.0` (`<= +4%`), `compiler_size` `H=0.5` (`<= +2%`), `peak_rss` `H=2.0` (`<= +3%`), `gc_alloc` `H=2.0` (`<= +5%`).
  - `profile=fast-dev` / `profile=footprint`: `o2_compile_time` reject, `runtime_tail` `H=5.0` (`<= +3%`) / `H=4.0` (`<= +5%`), `o2_emitted_size` `H=2.0` (`<= +4%`), `compiler_size` `H=0.5` (`<= +2%`).
- **Universal Final Gate Check & per-commit DAG policy:** Every accepting exit requires Gate 2 (`budgets.json`) PASS on all 961 rows (never masked, except for the standalone compiler-size re-baseline carve-out in the Maintainer Policy Amendment above, where an unrelated pre-existing Gate 2 `FAIL` outside `size.src.loc`/`size.compiler.*` with unchanged parent budget stays visible and non-blocking).
  It also requires Gate 1 PASS (masking only the winning profile's scored metrics + same-workload companion rows, verified `section-transfer`, or scoped exemptions).
  Octopus merges (`> 2` parents) fail closed; 2-parent merges normalize each parent's ceilings to `M`'s `workload_sha`, lock Rule 2a (`<= min`) and Rule 2b/3 (`Maintainer-Approval:` if `> lo`), and require `Perf-Budget-Reconcile:` when resolving conflicting `lo < B_M <= hi`.
- **Incumbent `#1` roster (`rival_roster`):** Tracks `#1` incumbents across [`bench/awfy/`](../../../bench/awfy/) , [`bench/rattle/`](../../../bench/rattle/) , [`bench/slam/`](https://github.com/alienlang/alien-sci/tree/main/bench/slam) , [`bench/media/`](../../../bench/media/) ([`bench/media/README.md`](../../../bench/media/README.md)), [`bench/perf_guard/codecs/`](../../../bench/perf_guard/codecs/) , and [`bench/ml/`](../../../bench/ml/) . Triggered conservatively on
  commits touching `src/`, `lib/`, `ext/`, [`bench/`](../../../bench/) , [`tools/`](../../../tools/) , [`tests/multi_target/fixtures/`](../../../tests/multi_target/fixtures/) .

## Layer 4: Anti-Boiling-Frog Cumulative Debt Bank, DAG Ledger Replay & Workload Migration

- **Trusted `schema: 2` history & DAG replay:** Excludes legacy `budgets_backfill` and `dirty: true` records. Replays per-commit provisional ledger across linear commits and 2-parent merges (propagating `zero_locked` via OR first, deduplicating `rebase_id`s to prevent double-counting, and propagating `pay_down_mode` via OR).
- **Authenticated cohort rollover (`source: "cohort_bridge"`):** Measures `new_val` on the new cohort against the exact last authenticated `main` tree SHA, preserving `pre_drift_old(m)` (`eff_best_new = new_val / exp(pre_drift_old)`).
- **Atomic per-metric `transitions` (`rebase` / `migrate`):** Default updates `eff_best = min(eff_best, val)`; verified non-tradeoff metric-scoped rebase scales `eff_best * r_m`; `Perf-Workload-Update:` / `redefinition` computes `bridged_floor = eff_best_old * (new_base / old_base)` (forbidding `0 -> positive` under the same metric ID).
- **Unified hard cumulative cap (`+8.0%`, `ln(1.08)` ) & hysteresis:** Checked in Step 1 across all 5 compiled/runtime debt buckets (`o2_compile_time`, compiled `compiler_size`, `o2_emitted_size`, `peak_rss`, byte `gc_alloc` ); escalates `ESCALATE_DEBT_CAP` iff `proj_drift_adj >= ln(1.08)` AND `proj_drift_adj > max_parent_pre_drift`. Pay-Down Mode enters at `>= 6.0%` (`D_mult = 2.0`) and exits below `< 2.0%`. Shared Debt-Bank JSON
  (`schema: 1`) records per-metric and per-bucket baselines.

## Layer 5: Unified Monotone Decision Procedure & Additive 3-Tier Governance

Every commit runs one ordered pipeline:

1. **Step 0:** Load `tradeoff.json` strictly from protected `<base>` (`origin/main`) and derive `policy(C)` and `rival_roster` trigger.
2. **Step 1 (Unfiltered all-commits invariants & raw debt cap):** Check `zero_locked`, Rule 1, Rule 2a, `0 -> positive`, `#1` surrenders, and `+8.0%` Debt Cap (`REJECT_RED_LINE` / `ESCALATE_DEBT_CAP`).
3. **Step 2 (Gain-independent, subject-independent non-tradeoff fast path):** Succeeds iff (a) no `Tradeoff:` trailer, (b) zero unexempted `o2_compile_time > +0.10%` or other priced-bucket cap violations (`Perf-Exempt:` is routing-only and never rebases `eff_best`), and (c) Universal Final Gate Check passes. Emits `ADVISORY_REVIEW_FLAG` if an unexempted gain-with-regression occurs; labels `PARETO`, `PARETO_PADDED`, or `NON_TRADEOFF_OK`.
4. **Step 3 (Tradeoff path):** Enforces Rule 2a/2b/3 Red Lines (honoring scoped `tier=C` `Maintainer-Approval:` ), requires non-empty `S` (else `REJECT_LOW_ROI` ), evaluates all candidates `(p in S)` against their own `(H_B, cap_B)` and candidate-specific Universal Final Gate Check, selects monotonically (`Tier A` -> `Tier B`, highest `ROI_norm` ), and returns `MAINTAINER_OVERRIDE`, `PARETO` /`PARETO_PADDED`, `AUTO_APPROVE` (Tier A),
   or `REVIEW_BORDERLINE` (Tier B).

## Two-Phase Enforcement, Full-Isolation External-Measurement Wave 3 CI & Trailer Protocol

- **Wave 2 local vs Wave 3 isolated CI:** Wave 2 validates `tradeoff.json` from `<base>` across every commit in `<base>..<head>` in `check_pre_push.aln` (exact-artifact cache reuse across clean rebases). Wave 3 runs a hash-pinned trusted outer runner (zero candidate code in authority imports), executes candidate builds/runs inside an isolated sandbox mounting pinned benchmark fixtures read-only
  ([`bench/db/bench_aliendb.aln`](../../../bench/db/bench_aliendb.aln), [`bench/dw/bench_dw.aln`](../../../bench/dw/bench_dw.aln) , [`bench/scicomp/bench_scicomp.aln`](../../../bench/scicomp/bench_scicomp.aln) , [`bench/leaf_cabi/kernels.aln`](../../../bench/leaf_cabi/kernels.aln) , [`bench/symbolic_lisp/symbolic_lisp.aln`](../../../bench/symbolic_lisp/symbolic_lisp.aln) ,
  [`tests/multi_target/fixtures/leaf_cabi/pc.aln`](../../../tests/multi_target/fixtures/leaf_cabi/pc.aln) ) while keeping product inputs like [`lib/db_mobile/profile_core_native.aln`](../../../lib/db_mobile/profile_core_native.aln) unmasked, measures blocking metrics externally (honestly labeling `ALIEN_GC_STATS` as `authority: "runtime_instrumented"` ), authenticates approvals against ordered parent+tree SHAs, and enforces Merge Queue
  `checked_base_sha == live_origin_main_sha`.
- **Non-circular `Tradeoff:` trailer grammar:** Required on Step 3 `AUTO_APPROVE`/`REVIEW_BORDERLINE`/`MAINTAINER_OVERRIDE`:
  ```text
  Tradeoff: profile=o2 | gain=runtime.o2_geomean.insns:-8.40% | cost=compile.mini_o2_x64.insns:+1.20% | roi=1.84n | scope=general | dmult=o2_compile_time:1 | debt=o2_compile_time:1.200% | subject=28f6f37a0412:9c1d4b8a77e1 | tier=A
  ```
  Supports `profile=override` + `roi=override` for waiver-only `tier=C`, exact `before->after` rational ratios near `2%/6%/8%` boundaries, decoupled `:pd`/`:down` ledger markers, `bonus=flip:...`, `band=...`, and variable-precision rounding-interval verification in `check_pre_push.aln`.
- **Canonical auxiliary trailers:** `Perf-Exempt:`, `Perf-Budget-Raise:`, `Perf-Budget-Reconcile:`, `Perf-Policy-Change: <promote|loosen>`, and `Maintainer-Approval: <handle> scope=... subject=... ref=...`.
