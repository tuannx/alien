# Rational Non-Pareto Tradeoff Framework

> **Related docs:** [Full Normative Spec Appendix](designs/compiler/tradeoff-framework-spec.md) | [Policy Config (`tradeoff.json`)](../bench/perf_guard/tradeoff.json) | [Perf-Guard](../bench/perf_guard/README.md) | [Bench History](../bench/history/README.md) | [Design Review](design-review.md)

Most strong compiler and runtime changes are **strictly Pareto**: they improve at least one metric without hurting any other. When a genuine optimization conflict remains after exhausting Pareto improvements, Alien enforces this deterministic 5-layer policy through `make score-tradeoff`, `bench_history.aln`, and `check_pre_push.aln`.

## 60-Second Summary

- **Layer 1 (Pareto First):** Remove avoidable compiler overhead (`O(N^2)` walks, redundant CFG/HAMT rebuilds, ungated prescans) before pricing any regression.
- **Layer 2 (Hard Red Lines):** Never break correctness, determinism, Rule 2a invariants, authoritative `#1` leads, fast-dev (`-O0`/`-O1`) compile speed, or strict footprint (`-Os`, mobile, Wasm32, `hello_*`).
- **Layer 3 (Log-Ratio ROI):** Score genuine positive-ratio tradeoffs on an additive log-ratio scale against profile hurdles; passing requires `ROI_norm >= 1.00n` (`>= 1.50n` for Tier A).
- **Layer 4 (Debt Bank):** Track cumulative drift against each metric's effective best across 5 buckets; `>= +6.0%` triggers `2x` Pay-Down Mode until paid under `< +2.0%`, and worsening a metric to `>= +8.0%` hits the hard Debt Cap (`ESCALATE_DEBT_CAP`).
- **Layer 5 (3-Tier Governance):** Route accepted tradeoffs to Tier A (Auto-Approve), Tier B (3-LLM Review + `Tradeoff-Rationale:`), or Tier C (Scoped `Maintainer-Approval:`).

## Layer 1: Exhaust Pareto Wins First

- Audit and eliminate avoidable compiler/runtime costs before claiming a tradeoff:
  - Replace `O(N^2)` block/instruction scans with linear dirty-set fixpoints.
  - Gate `-O2`-only passes completely off `-O0`/`-O1` and skip prescans when a function cannot benefit.
  - Reuse existing CFG, dominator, and HAMT structures rather than rebuilding them per pass.
- Genuine single-pass tradeoffs (for example a linear `-O2` loop pass improving runtime `-8%` while adding `+1%` `-O2` compile instructions) proceed to Layers 2-5.

## Layer 2: Non-Negotiable Red Lines

- **Absolute (never waivable, never exemptible):**
  - Correctness, IR/translation verification, Lean proofs, constant-time checks, and `Stage-2 == Stage-3` determinism.
  - Rule 2a ceiling invariants (zero regression at `0 bp` in Step 3, and Gate 2 ceiling `min(tolerance_adjusted_budget, budget + allowance)` where `rule2a_abs_limits` allowances above protected budget are `0` for `size.examples_non_aln.loc` / `size.tests_non_aln.loc` / `size.tools_non_aln.loc`, `1` for `size.ext_ml_{c,cu,h}.loc`, and `4096` for `size.codec_*_only_a64.bytes`).
  - Authoritative Wave 3 surrender of any incumbent `#1` lead in `rival_roster` (local Wave 2 instruction-only margin checks apply an advisory/blocking split; see [Full Normative Spec](designs/compiler/tradeoff-framework-spec.md)).
  - No workload-specific hacks, no bogus `Perf-Exempt:` claims, and no octopus merges (`> 2` parents).
- **Cross-profile red lines (waivable only via Tier C scoped `Maintainer-Approval:`):**
  - All `-O0`/`-O1` fast-dev compile guards (`Rule 3`, 23 metrics in `tradeoff.json`).
  - Strict downward-only footprint targets (`-Os`, mobile `*_a64`, Wasm32 `*_wasm32`, `hello_*`, `size.pc_lib_os.bytes`, `size.app_media_full_x64.bytes`, `size.ext_*.loc`).

## Layer 3: Profiles, Log-Ratio ROI & Hurdle Rates

Changes on positive ratio metrics are scored with exact additive log ratios (`g = ln(before / after)` for gains, `c = ln(after / before)` for positive unwaived effective costs; zero effective cost takes `roi=inf`). Effective cost ignores noise inside `epsilon_bp` (`0.10%` compile/runtime insns, `0.50%` memory, `0%` exact bytes), aggregate gain requires a strict `> 0.10%` (`epsilon_gain_bp = 10`) threshold, and raw drift still counts toward Debt-Bank replay. Wave 3 isolated CI additionally requires wall-time confirmation.

- **Formula:** `ROI_norm = (M * g_primary) / sum_B(H_B * dmult_B * max_cost_in_bucket_B)`
  - Scope multiplier `M`:
    - `general`: `1.0` (multi-target / broad workloads)
    - `single-target`: `0.5` (one backend or narrow domain)
    - `narrow`: `0.2` (single niche workload)
  - Pass threshold: `ROI_norm >= 1.00n` (`>= 1.50n` for Tier A).
- **Material `-O2` runtime-win floor:** Paying `-O2` compile time requires either:
  - At least `-1.0%` aggregate reduction on `runtime.o2_geomean.insns`, OR
  - A verified `-10.0%` single-row reduction that flips a benchmark to `#1` (Tier B minimum when relied on to clear the floor; when `scope=general` and `-O2` compile cost is `<= +1.5%`, it also adds a separate Tier B candidate at a `3.0x` compile hurdle without preempting an otherwise Tier A `4.0x` candidate).
- **Canonical profiles (`bench/perf_guard/tradeoff.json`):**
  - **`o2` (gain: `runtime.o2_geomean.insns`, Tier A allowed):**
    - `o2_compile_time`: `4.0x` hurdle, `3.0%` cap (`4.0%` borderline only with `>= 15.0%` aggregate runtime reduction or a verified `#1`-flip)
    - `o2_emitted_size`: `2.0x` hurdle, `8.0%` cap
    - `compiler_size`: `0.5x` hurdle, `2.0%` cap
    - `peak_rss`: `2.0x` hurdle, `3.0%` cap
    - `gc_alloc`: `2.0x` hurdle, `5.0%` cap
    - `runtime_tail`: `2.0x` hurdle, `2.0%` cap (`4.0%` borderline only when `M * g >= 3 * c_worst` and zero `#1` surrender)
  - **`fast-dev` (gain: `compile.o1_geomean.insns`, Tier A allowed):**
    - `o2_compile_time`: disallowed (`0%` cap)
    - `o2_emitted_size`: `2.0x` hurdle, `4.0%` cap
    - `compiler_size`: `0.5x` hurdle, `2.0%` cap
    - `peak_rss` / `gc_alloc`: `2.0x` hurdle, `3.0%` / `5.0%` caps
    - `runtime_tail`: `5.0x` hurdle, `3.0%` cap
  - **`footprint` (gain: `size.os_geomean.bytes`, Tier A allowed):**
    - `o2_compile_time`: disallowed (`0%` cap)
    - `o2_emitted_size`: `2.0x` hurdle, `4.0%` cap
    - `compiler_size`: `0.5x` hurdle, `2.0%` cap
    - `peak_rss` / `gc_alloc`: `4.0x` hurdle, `2.0%` / `3.0%` caps
    - `runtime_tail`: `4.0x` hurdle, `5.0%` cap
  - **`o2-paydown` (gain: `compile.o2_geomean.insns`, Tier B minimum):**
    - `o2_compile_time`: disallowed (`0%` cap)
    - `o2_emitted_size`: `2.0x` hurdle, `4.0%` cap
    - `compiler_size`: `0.5x` hurdle, `2.0%` cap
    - `peak_rss` / `gc_alloc`: `2.0x` hurdle, `3.0%` / `5.0%` caps
    - `runtime_tail`: `4.0x` hurdle, `1.0%` cap
- **Worked example (`o2` profile, `general` scope `M = 1.0`):**
  - Gain: `runtime.o2_geomean.insns` improves `-8.40%` (`g = ln(1 / 0.916) = 0.08774`).
  - Cost: `compile.mini_o2_x64.insns` grows `+1.20%` (`c = ln(1.012) = 0.01193`, hurdle `H = 4.0`, `dmult = 1`).
  - Score: `ROI_norm = 0.08774 / (4.0 * 0.01193) = 1.84n`. Because `1.84n >= 1.50n`, with zero budget raises, zero red-line waivers, `dmult = 1`, and final Gate 1/2 green, this qualifies for **Tier A (`AUTO_APPROVE`)**.

- **Metric domains and zero-capable rows:**
  - Report counts are exact JSON integer tokens. A fraction or exponent token (`1e-400`, `1000.00000000000001`, `1000.5`, `-0.0`) fails closed with exit `2` in the `--score-tradeoff` report loader, in Step 0, and in the compiler-size amendment.
  - `runtime.leaf_cabi.insns` is `nonneg_num` (zero-capable, because it records `max(0, Alien - C)`), so `0` is a valid value; every other `runtime_tail` row (`runtime.*.insns`) stays `pos_num`.
  - A zero-capable Rule 5 row rising from `0` has no finite log ratio and is never priced. `runtime.leaf_cabi.insns` `0 -> positive` is rejected in Step 2 and Step 3, even with a confirmed metric- or `runtime_tail`-scoped `Perf-Exempt:` (`0 -> 0` and `positive -> 0` pass). `mem.*.alloc_bytes` and `mem.*.peak_live_bytes` `0 -> positive` is a Step 1 Layer 2 `REJECT_RED_LINE`, exempted or not, and Step 3 rejects it too. Only `0 -> positive` `.loc` creation may pass Step 2, and only with a confirmed exemption.

## Layer 4: Cumulative Debt Bank (Anti-Boiling-Frog)

Small individually rational regressions cannot silently compound forever. `bench_history.aln` replays cumulative drift against each metric's effective best (`eff_best`) across 5 buckets (`o2_compile_time`, `compiler_size`, `o2_emitted_size`, `peak_rss`, `gc_alloc`):

- **Normal (`dmult = 1`):** No parent in Pay-Down Mode for that bucket and projected bucket drift stays `< +6.0%`.
- **Pay-Down Mode (`dmult = 2`, hysteretic `6% / 2%`):** Applies whenever any parent was already in Pay-Down Mode (stays active until dropping `< +2.0%`, including on the exit commit itself) OR any metric in the bucket projects `>= +6.0%`. Only buckets with **positive priced cost** (`c_B > 0`) trigger `dmult = 2` and block Tier A; a cost-free paying-down bucket never downgrades Tier A.
- **Hard Debt Cap (`>= +8.0%`, `ESCALATE_DEBT_CAP`):** Rejects any metric whose projected drift is `>= +8.0%` AND strictly worse than `max(parent_drifts)` (flat or improving over-cap rows may still pass). The live scorer stops at `ESCALATE_DEBT_CAP` before Step 3; pay down debt before adding cost (do not expect a Tier C `Tradeoff:` trailer to bypass `ESCALATE_DEBT_CAP`).

## Layer 5: 3-Tier Governance

- **Tier A (`AUTO_APPROVE`):** `ROI_norm >= 1.50n`, within standard caps, zero budget raises, zero red-line waivers, no priced bucket with `dmult = 2`, and final Gate 1 + Gate 2 checks pass. Standard commit review applies.
- **Tier B (`REVIEW_BORDERLINE`):** `1.00n <= ROI_norm < 1.50n`, or raising a budget, using borderline caps, relying on a verified `#1`-flip (for the material-win floor, reduced `3.0x` hurdle, or compile borderline), using `o2-paydown`, or touching a priced bucket with `dmult = 2`. Requires unanimous 3-LLM `Reviewed-By:` **and** a `Tradeoff-Rationale:` trailer tied to `subject=`.
- **Tier C (`MAINTAINER_OVERRIDE`):** Waiving a cross-profile red line (requires scoped `Maintainer-Approval:` plus any applicable Tier B obligations without forcing Tier B on waiver-only overrides). Policy loosening in `tradeoff.json` separately requires `Perf-Policy-Change: loosen`, 3-LLM `Reviewed-By:`, and scoped `Maintainer-Approval:`.

## Compiler Code-Size Re-Baselining Policy (`compiler-size-policy`)

Live now for [`bench/perf_guard/budgets.json`](../bench/perf_guard/budgets.json) (to be mirrored in `tradeoff.json`): **only** the three compiler-size metrics (`size.src.loc`, `size.compiler.text`, `size.compiler.bytes`) may grow and be re-baselined in a **standalone re-baselining commit** (raising only those three metrics) via a 3-LLM-reviewed `Perf-Budget-Raise: <metric> <old>-><new> compiler-size-policy: <evidence>` trailer when all three conditions hold against each metric's **pre-growth baseline** (the commit where its budget was last re-baselined, or matched per-commit deltas for the commits being re-baselined since then when unrelated commits intervened):

- **No compile-time regression:** Zero `-O0`/`-O1` regression (Rule 3 holds) and `<= +0.10%` `-O2` compile-time regression introduced by those commits. Pre-existing unrelated Gate 2 compile-speed `FAIL`s stay untouched as visible `FAIL`s on their own budgets (provided their budgets are unchanged, Gate 1 passes, and they did not regress vs the matched baseline).
- **No runtime regression:** Zero `runtime.*.insns` regression and zero `#1` surrenders introduced by those commits.
- **No copy-pasta bloat:** Every `src/*.aln` module stays `<= 3,000` LOC, every function stays `<= 150` LOC, and `Stage-2 == Stage-3` holds.
- **Mechanical enforcement (`--score-tradeoff --budget-raise`):** A `compiler-size-policy:` raise fails closed with exit `2` unless `--reviewed-by` carries the designated 3-LLM panel (the `check_pre_push.aln` seat rule, so a same-family substitute such as `claude-sonnet-5-5` fills no seat), the raise set contains no ordinary raise, and the full protected-to-head `budgets.json` diff loosens nothing else: every other `sizes`, `abs_limit_bytes`, `tolerance_bp`, and host-profile ceiling on every registered host (WARN-only rows included) stays present and does not rise, no key or profile is added or dropped (a duplicate host entry fails closed), and no effective `ratchet_floor_bp` rises (an omitted key counts as its category default). The amendment then requires the host profile's runtime, Rule 3, and `-O2` compile rows as exact integer counts in both reports and compares every valid pair, zeros included.
- **Strictly excluded from this carve-out:** All emitted user-program sizes (`-Os`, mobile `*_a64`, Wasm32 `*_wasm32`, `hello_*`, `-Os` `app_media_full_x64`, `-O2` `deltablue_*`/`symbolic_lisp_*`/`app_*_x64`, `size.rt_templates.bytes`) and all compile-time and runtime budgets (`-Os`/mobile/Wasm32/`hello_*`/`app_media_full_x64` and `-O0`/`-O1` compile remain strictly downward-only `+0`; `-O2` compile/runtime/emitted-size require an explicitly reviewed Layer 3 Tradeoff gate).

## Practical Developer Cheatsheet

### Commands

```sh
# 1. Run Perf-Guard and inspect budget status:
make check-perf-guard

# 2. Check Debt-Bank bucket drift (or emit JSON for --debt-json):
make check-bench-regressions
build/alien-run --lib-dir lib tools/scripts/bench_history.aln --check --json > /tmp/debt.json

# 3. Score two matched full v2 reports and print the canonical Tradeoff: trailer
#    (pass --debt-json for ledger replay, and --subject for a single-parent staged tree;
#     for a 2-parent merge pass "<p1_12>,<p2_12>:<tree12>"; without --subject it binds HEAD):
SUBJECT="$(git rev-parse HEAD | cut -c1-12):$(git write-tree | cut -c1-12)"
make score-tradeoff PERF_GUARD_ARGS="--tradeoff-base base.json --tradeoff-head head.json --debt-json /tmp/debt.json --subject $SUBJECT --scope general"

# 4. Validate trailers, policy-tamper checks, and all pre-push gates:
make check-pre-push
```

### Copy-Paste Commit Trailer Examples

- **Accepted Layer 3 tradeoff** (non-circular `subject=<parent12>:<tree12>`):
  ```text
  Tradeoff: profile=o2 | gain=runtime.o2_geomean.insns:-8.40% | cost=compile.mini_o2_x64.insns:+1.20% | roi=1.84n | scope=general | dmult=o2_compile_time:1 | debt=o2_compile_time:2.100% | subject=28f6f37a0411:9f8e7d6c5b4a | tier=A
  ```
- **Compiler code-size re-baselining in `budgets.json`** (hypothetical target above live `31600000` budget):
  ```text
  Perf-Budget-Raise: size.compiler.text 31600000->31900000 compiler-size-policy: 0 O0/O1 reg, <=+0.10% O2 reg, 0 runtime reg, 0 #1 surrenders, src<=3000 & fns<=150 LOC, S2==S3
  ```
- **Non-optimization exemption** (Gate 1 only, never masks Gate 2; `Perf-Exempt-Confirmed:` must match the commit's `Reviewed-By:` tier):
  ```text
  Perf-Exempt: size.hello_o1_x64.bytes correctness: bounds check added for malformed input header (+24 B)
  Perf-Exempt-Confirmed: size.hello_o1_x64.bytes gemini-4-neon, claude-opus-5-5, gpt-6.2-sol
  Reviewed-By: gemini-4-neon, claude-opus-5-5, gpt-6.2-sol (0C/0H/0M)
  ```

## Full Normative Specification & Implementation

- **Complete formal specification (exact formulas, 961-metric partitioning, zero transitions, DAG ledger replay, and full trailer grammar):** [`docs/designs/compiler/tradeoff-framework-spec.md`](designs/compiler/tradeoff-framework-spec.md)
- **Live implementation & tests:** [`bench/perf_guard/tradeoff.json`](../bench/perf_guard/tradeoff.json) | [`lib/devtools/perf_guard_tradeoff.aln`](../lib/devtools/perf_guard_tradeoff.aln) | [`tools/scripts/perf_guard/tradeoff_score.aln`](../tools/scripts/perf_guard/tradeoff_score.aln) | [`tools/scripts/perf_guard/tradeoff_selftest.aln`](../tools/scripts/perf_guard/tradeoff_selftest.aln) | [`tools/scripts/bench_history_debt.aln`](../tools/scripts/bench_history_debt.aln)
