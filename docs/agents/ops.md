# Operations & Recurring Maintenance Automations Playbook

Read [`AGENTS.md`](../../AGENTS.md) for universal invariants, then follow this playbook for recurring repository maintenance, scheduled audits, CI health monitoring, and build-host resiliency across `alienlang/alien`.

## 1. Resiliency Principles for Scheduled Jobs

- **Persistent Dedicated Build Hosts Only:** Run all recurring audits, benchmark refreshes, and CI watchers as durable schedules bound to persistent, dedicated build hosts with unshallowed git mirrors and pinned native toolchains. Never route scheduled maintenance through ephemeral offline containers whose missing tools or network isolation cause silent execution failures.
- **Mechanical SLA Verification:** Measure job freshness mechanically against git commit history, generated changelog dates, and benchmark ledger timestamps rather than trusting scheduler UI status alone.
- **Auto-Remediate or Escalate Overdue Runs:** Whenever a scheduled job exceeds its staleness threshold, check host health (CPU load, free RAM, disk headroom, stale `/tmp` directories), clear wedged helpers, re-run the overdue job in an isolated staging directory (never mutating the shared mirror checkout), and escalate persistent host or toolchain failures immediately.
- **Isolated Staging & Clean Rebase Discipline:** Every automated writer stages work in a fresh `/tmp/<job>-<pid>` directory archived from `origin/main` (or an isolated git worktree), verifies all gates locally, re-fetches `origin/main` to confirm zero concurrent conflicts before pushing, and removes its `/tmp` staging directory on exit.

## 2. Canonical Recurring Maintenance & Automation Catalog

Each recurring job below lists its target cadence, reproducible repository commands, verification gates, and staleness SLA:

1. **Documentation, Deep-Link Integrity & Benchmark Freshness Audit**
   - **Cadence & SLA:** Every `6h` (stale if `> 12h` since last completed audit when `origin/main` has advanced with code/bench/doc changes).
   - **Commands & Scope:** Check live `Makefile` tool/target counts, `build/alien --help` flags, Lean 4 proof totals, and GitHub GFM `#heading` anchors; refresh stale local CPU benchmark suites during quiet windows (`uptime` well below core count), sync SVGs and Markdown via `make update-bench-docs`, and delegate fixable trailing benchmark gaps to owning workstreams without duplicating active work.
   - **Verification Gates:** `./tools/scripts/sync-doc-links.aln --check` (`0` errors, `0` drift), `./tools/scripts/update-bench-docs.aln --check`, `make check-test-hygiene`, and `make check-pre-push`.
   - **Reference:** [`docs/agents/docs.md`](docs.md), [`docs/agents/perf.md`](perf.md), [`docs/writing-style-guide.md`](../writing-style-guide.md).

2. **Daily Engineering Changelog**
   - **Cadence & SLA:** Daily at `00:05 America/Los_Angeles` (`08:05 UTC` in PST / `07:05 UTC` in PDT) (stale if previous calendar day's `docs/changelog/YYYY-MM-DD.md` is missing more than `2h` past midnight PT on any day with landed commits).
   - **Commands & Scope:** Extract all first-parent commits landed on `origin/main` for the prior calendar day, inspect merged/closed community GitHub PRs and issues (`gh pr list --repo alienlang/alien --state all --limit 100`, `gh issue list --repo alienlang/alien --state all --limit 100`), publish `docs/changelog/YYYY-MM-DD.md` (~55-80 lines with first-mention relative deep links, public `@handle` and PR/issue credits for every community contributor with zero headcount cap [grouped cleanly on high-volume days], plus clean-room open-source design credits), update the previous day's `Next:` footer, and prepend the summary entry in [`docs/CHANGELOG.md`](../CHANGELOG.md).
   - **Verification Gates:** `./tools/scripts/sync-doc-links.aln --check`, `./tools/scripts/update-bench-docs.aln --check`, zero Unicode dashes (`U+2013`/`U+2014`), zero tables, and `STRICT_IP_HITS = 0`.

3. **Perf-Guard Continuous Ratchet & Longitudinal Benchmark History**
   - **Cadence & SLA:** Every `4h` and post-wave (stale if `> 8h` with new `src/`, `lib/`, or `tools/` commits on `origin/main`).
   - **Commands & Scope:** Run `make check-perf-guard` (and `make check-perf-guard RATCHET=1` when metrics tighten), append commit-indexed snapshots via `make record-bench-history` into [`bench/history/`](../../bench/history/README.md) (`core_compile.jsonl`, `perf_guard.jsonl`, `suites_summary.jsonl`), and check historical regressions via `make check-bench-regressions` while enforcing [`docs/tradeoff-framework.md`](../tradeoff-framework.md).
   - **Verification Gates:** `make check-perf-guard`, `make check-perf-guard-diff`, `make check-bench-regressions`, and `make check-pre-push`.

4. **CI, Self-Hosting Fixed-Point & Multi-Target Health Watch**
   - **Cadence & SLA:** Every `2h` (stale if `> 4h` without a verified health pass).
   - **Commands & Scope:** Verify exact byte-for-byte `Stage-2 == Stage-3` self-hosting (`make compiler NO_CACHE=1`), run `make check-pre-push`, `make templates-check`, and `make test-mt` (multi-target x86-64, AArch64, Wasm32, Win64/COFF, Darwin/Mach-O, and FFI suite under `tests/multi_target/`), and monitor GitHub Actions workflow runs (`gh run list --repo alienlang/alien --limit 20`) to triage any broken CI job immediately.
   - **Verification Gates:** Byte-identical Stage-2 == Stage-3 fixed point, `make templates-check`, `make test-mt`, `make check-pre-push`, and green GitHub Actions status.

5. **Codebase Hygiene & Pure-`.aln` Policy Sweep**
   - **Cadence & SLA:** Every `6h` (stale if `> 12h`).
   - **Commands & Scope:** Audit `origin/main` for zero internal/proprietary leaks (`STRICT_IP_HITS = 0`), zero committed binary blobs, Phase 0 file/function size caps (`src/*.aln` and `tools/**/*.aln <= 3,000` LOC, `lib/**/*.aln <= 2,000` LOC, functions `<= 150` LOC via `build/alien-test --only 0`), downward-only non-`.aln` freeze, zero PTX smuggling, and zero orphan tests or unwired Lean proofs.
   - **Verification Gates:** `build/alien-test --only 0`, `make check-test-hygiene`, `make check-pure-aln-gpu`, `make check-perf-guard-quick`, `make check-pre-push`, and `./tools/scripts/sync-doc-links.aln --check`.

6. **GitHub Pull Request & Issue Triage**
   - **Cadence & SLA:** Every `2h` (stale if any new public PR or issue goes unacknowledged `> 4h`).
   - **Commands & Scope:** Poll `gh pr list --repo alienlang/alien --state open` and `gh issue list --repo alienlang/alien --state open`; promptly thank contributors, request splitting for oversized PRs, and run local isolated verification plus full 3-frontier-LLM adversarial review (`0C/0H/0M`). For sound external PRs with straightforward, self-contained findings, fix them directly on the PR or merge commit (preserving git authorship / `Co-authored-by:` and `docs/CHANGELOG.md` credit), pass a fresh unanimous 3-LLM `APPROVE (0C/0H/0M)` re-audit plus local verification and CI, and merge (requesting author changes for major redesigns, oversized PRs that need splitting, or author design intent). Resolve small bugs and doc issues autonomously, and escalate potentially bloating feature proposals to the maintainer. Internal agent-authored changes merge directly to `main`, without opening GitHub PRs, after passing required adversarial review and verification gates.
   - **Verification Gates:** Full checklist in [`docs/agents/review.md`](review.md#7-github-pull-requests--issues-triage-policy), `make check-pre-push` (`--require-3-llm` on PR merges), and explicit AI-agent disclosure on public comments.

7. **Runner & Fleet Operations Supervisor**
   - **Cadence & SLA:** Every `15m` (stale if `> 30m`).
   - **Commands & Scope:**
     - Verify every scheduled job above has executed within its SLA window against git history and artifact timestamps, confirm dedicated build hosts stay healthy (CPU load, free memory, disk space, stale `/tmp` pruning, zero hung child helpers), verify zero jobs fell back to ephemeral offline containers, detect stalled long-running workers, and route newly filed operational issues to the owning role.
     - Run an independent `15m` GitHub Issues & PRs unanswered-SLA audit (with 3x HTTP `5xx` backoff, independent of the primary GitHub triage watcher) verifying zero unanswered external GitHub issues or PR comments (`WARN >= 30m`, `CRITICAL >= 60m`, or `2` consecutive GitHub API check failures), immediately nudging the GitHub triage watcher and escalating to the fleet supervisor on any `WARN`, `CRITICAL`, or new unanswered external thread.
   - **Verification Gates:** All 6 scheduled jobs green within SLA, zero unanswered external GitHub issues/PR comments past SLA, host disk/RAM within safe headroom, and clean `/tmp` scratch hygiene.
