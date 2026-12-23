# Alien Proof-Safe Profile-Guided Optimization (`--pgo-profile`) Design

**Status:** Approved (v15 with Round-15 fixes folded under [`docs/design-review.md`](../../design-review.md) Section 2; reviewed baseline commit `64bfd0e82c`).
**Attribution:** 100% clean-room pure-Alien (`.aln`) engineering, inspired by [`anthropics/rattle`](https://github.com/anthropics/rattle) (Apache-2.0); zero external code copied.
**Scope:** Deterministic, fail-closed `--pgo-profile` ingestion (`ALNPGO1` text + direct `alien --profile-json` + pure-Alien converter) and out-of-band `-O2` optimization consumers (inlining, RA spill weights, Pettis-Hansen function & block layout) across x86-64, AArch64, ACR, and Wasm32.

---

## 1. Executive Summary, v1 Scope Boundary & Architectural Invariants

Builds on Alien's existing `--profile`/`--profile-json` (`rdtsc` / `CNTVCT_EL0`), `BTBL`, [`lib/devtools/prof.aln`](../../../lib/devtools/prof.aln), and [`tools/scripts/alien-flamegraph.aln`](../../../tools/scripts/alien-flamegraph.aln):

- **v1 producers vs forward schema:** Real v1 producers (`alien --profile-json`, `--profile`, `--trace`, folded stacks, `perf record -g` / `perf script` via `tools/scripts/alien-pgo-profile.aln`) emit flat function (`f`) and call-edge (`c`) records with zero runtime template changes. `ALNPGO1` cleanly decouples flat `f` heat from anchor-gated block (`b`) and branch-edge (`e`) records emitted by `--pgo-emit-marks`.
- **Hard invariants (`I1..I5`):**
  - `I1` (Proof-safety): Profiles are untrusted bounded out-of-band hints; malformed/hostile inputs fail closed; valid adversarial profiles preserve semantics and pass `--verify-ir` / `alien-ir-verify`.
  - `I2` (Zero unused cost): Omitting `--pgo-profile` executes ZERO profile I/O, zero version probes, and zero profile-table allocation (only outer `nil` checks in opt/RA/codegen loops). Supplying an inactive profile (`{"profile":[]}`, all-zero, or unmeasured-only records) IS read and validated by the bounded loader to determine inactivity, then sets `xa-pgo-active-p = nil` and takes the exact stock lane.
    Both cases emit byte-for-byte identical output (`0 B` binary delta vs the reviewed baseline on every target and existing dump entry), preserving the Stage-2 == Stage-3 fixed point.
  - `I3` (Drift tolerance): Log2 buckets (`0..60`) and unit-independent scale-relative hot/cold thresholds tolerate code drift.
  - `I4` (Bounded complexity & `src/` budget): `O(bytes)` parse, `O(F + 61)` / `O(E + 1024)` radix scheduling, `O((V + E) alpha(V))` Pettis-Hansen union-find, `O((B + E) log B)` Wasm32 SCFG Kahn heap; total `src/` delta `<= 1,350` LOC (reconciled `1,329` LOC).
  - `I5` (Zero runtime template churn): `rt_print_profile` and all `src/xa_air_rt_x64_tmpl_*.aln` shards remain untouched (`0 B` drift).

---

## 2. Proof-Safety Argument & Verification Boundaries

- **Threat model:** Class A (hostile/malformed/non-regular/symlink/FIFO/`> 4 MiB` files, mixed-version compiler mismatch) defeated by pre-staging `--raw` probe + PGO-checked compile entries + single-descriptor `(fd-open path 448 0)` (`O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC`, `S_IFREG`, bounded `<= 4,194,304 B` read via `sys-fd-read-bytes`, exact `total == sz`, guaranteed `fd-close` ). Class B (adversarial/inverted valid profiles)
  defeated by out-of-band isolation, saturating math, and user-only scope.
- **Strict out-of-band isolation & slot-13 survival:** PGO never mutates `air-fn-attrs`, `air-blk-attrs`, or `mfn` attrs (`src/xa_air_fmt.aln` and `src/xa_air_verify.aln` stay `+0` LOC). The immutable `pgo` sidecar lives in `cflags` slot 13 (`xa-cmod-pgo`), preserved across all `cflags` /`xcmo2` rebuilds (`xa-cflags-keep11` etc.), and stripped via `(xa-cmod-without-pgo cmod)` on all runtime/post-user boundaries (preserving user
  continuation on pre-user builders, plus belt-and-suspenders `rt_` /`noguard` guard). Profile heat never synthesizes structural `"cold"` /`"handler"`/`"noguard"` attrs (`cold-call-wrap`, `[A-CSP]` unchanged). Block profiles bind once on pre-legalization post-opt AIR-L via stable `(xa-air-blk-name blk)`.
- **Four independent verification layers:**
  - Layer 1 (`--verify-ir`): Production x86-64, AArch64, and Wasm32 in-compiler AIR/RA/CFG checks.
  - Layer 2A (x86-64): `xa-dump-air-m4b-image-to` + `alien-ir-verify --image` proving PGO ELF RX re-encoding.
  - Layer 2B (AArch64): `xa-dump-air-a64-mir-o2-to` + `alien-ir-verify --arch aarch64 --strict-binding` (`[A-CSP]`).
  - Layer 3 (Wasm32): `--verify-ir` + `scfg-cert-{edges,loops}` + `WebAssembly.validate` + Node execution. (Layer 4 `--verify-compile` in [`alien-tv-design.md`](alien-tv-design.md) explicitly excludes `--pgo-profile` in v1.)

---

## 3. Profile Format (`ALNPGO1`), Live `--profile-json` & Portable Bounded Loader

- **Log2 bucketing & thresholds:** `bucket(0) = 0`; `bucket(n) = min(60, 1 + floor(log2(n)))` (`>= 2^59 -> 60`). Active predicate `xa-pgo-active-p` requires `cap != nil` or any positive bucket. Hot fn: `max_fn >= 2 && fn_bkt >= max(2, max_fn - 4)`; very-hot fn: `max_fn >= 3 && fn_bkt >= max(3, max_fn - 2)`; hot edge: `edge_scale >= 2 && edge_bkt >= max(2, edge_scale - 4)`; explicitly cold fn: present in `fn-map` with
  `fn_bkt == 0 && max_fn >= 4`; absent keys stay neutral.
- **`ALNPGO1` text grammar:** Strict printable ASCII, no NUL. Header `alnpgo 1 [unit=<cycles|samples|calls|ns|buckets>] [anchor=<x64-m4b|a64|wasm32>]`. Minimal uppercase `%XX` percent-encoded symbols (`1..256` decoded / `<= 768` encoded B). Records (duplicate keys fail closed):
  - `f <name> <fn_bkt>` (flat heat only).
  - `b <name> <shape_hex> <nb> <b0,...> <m0,...>` (requires `anchor=`; slots `-` unmeasured or `0..60`; decoupled from `fn-map`).
  - `c <caller> <callee> <edge_bkt>`.
  - `e <fn_name> <src_mark_hex> <dst_mark_hex> <edge_bkt>` (requires `anchor=`).
- **Direct `--profile-json` ingestion:** Linear `O(bytes)` scan requiring exactly 1 `{"profile":[...]}` line (`0..32,768` objects, no duplicate keys/`fn`, full UTF-8/`\uXXXX` decoding, overflow-safe `u64` saturation before `* 10`, single-unit priority `cycles > ns > calls`).
- **Bounded load-once loader (`xa-pgo-load-file`, `(!io !fs-ro !fs-rw !try)`):** Runs once per compile before compilation. Hard caps: `4,194,304 B`, `65,536` lines, `32,768` `f`/`b`, `65,536` `c`/`e`, `nb <= 4,096`.

---

## 4. Authoritative Symbol Resolution, Normative Block Marks & Indexed Matching

- **Owner resolution & edge precedence:** Attaches immutable `user-funs-set` snapshot onto `pgo` before skinny workers. Exact `(str (xa-air-fn-name fn))` lookup first; flat `fn_bkt`-only fallback (`<= 4` steps via `ipa-owner` / `bt-owner` / `ipa-origin-name` / `wleaf-rev`, never for `b`/`e`). Mixed-endpoint call-edge precedence: `(u0, v0) -> (u0, v_own) -> (u_own, v0) -> (u_own, v_own)`.
- **Normative block mark (`xa-pgo-blk-mark`) & guaranteed capture taps (`--pgo-emit-marks` -> `xa-pgo-emit-marks-cli`):**
  - Frontend prep runs strictly outside `xa-try` (preventing `TC[320] = 3` macro-sandbox abort); per-invocation 128-bit CSPRNG hex nonce authenticates bounded (`<= 4 MiB` / row-capped) capture transport across `< 64` single-wave, `>= 64` sequential single-budget chunked (unifying `<= 128`, `> 128` streaming, `pre-jit-p`, and `:968` late-JIT retry), AArch64 (`a64`), and Wasm32 (`wasm32`) active `-O2` materialized routes.
  - Exclusive `0700`/`0600` same-filesystem staging via `xac-build-staging-dir` with absent-or-regular destination checks and single-resolver import-alias rejection.
  - Block mark `M(b)` = FNV-1a-32 over role byte, canonical terminator + `n_succs`, 8-bucket AIR-L opcode histogram (`arith_bit`, `cmp_select`, `load`, `store_atomic`, `alloc_arena`, `call_direct`, `call_rt_ext`, `fp_simd`), and ordered direct-call targets. `xa-pgo-fn-shape` hashes RPO `n_rpo`, marks, and successor RPO indices.
- **Unconditional endpoint-unique matching (`O(insts + name_bytes + B + B_prof + E_cfg + E_prof)`):**
  - Activates `b`/`e` only when `pgo.anchor == route-anchor` and `pb` exists. Both Tier 1 (exact shape match) and Tier 2 (drifted unique mark) bind `bw-name-map[blk_name]` strictly for measured slots with `prof_cnt[m] == 1 && comp_cnt[m] == 1`.
  - Explicit `exp-edge-map` requires `count == 1` and both endpoints unique in BOTH compiled and producer CFGs (blocking twin/deletion swaps).
  - Tier 3 synthesizes conservative cold-callee demotion (when `bw-name-map` is empty) and two-sided `br` callee asymmetry in a separate `syn-edge-map`. Projected onto post-rewrite candidate CFGs via exact `(xa-air-blk-name blk)` lookup (`O(B + E_prof)`).

---

## 5. `-O2` Optimization Consumers & Complete Out-of-Band Threading

- **Consumer 1: Inlining priority (`xa_air_opt_airh.aln`, `xa_comp_mod_m4b*.aln`):** Uses only `f`/`c` heat (`cold` overrides `hot`), scheduled via shared `O(F + 61)` 61-bucket radix pass.
  - Hook 1 (AIR-H generic `-pgo` siblings keeping stock arities untouched): cached callee summaries, `orig-bid` site keys, single conservative charge unit, zero perturbation on neutral callers, and multi-round cumulative `+10%` debit ledger across both parallel & sequential paths.
  - Hook 2 (M4b `-O2` thin & private inliner): snapshots pre-thin state, prioritizes hot callers/filters cold callers in thin phase, expands very-hot private candidates (`35 -> 55` insts, `3 -> 6` blocks) without exceeding `+10%`.
- **Consumer 2: RA spill weights (`xa_air_ra_{alloc,emit}.aln`):** User-only `pgo-bw-pair` (`nil` for runtime) scales block weights (`0.25x` cold, `2x`/`4x` hot capped at `200,000`; structural cold stays `1`), with `W_CAP = 536,870,912` saturating adds strictly on active PGO paths.
- **Consumer 3: Pettis-Hansen function & block layout (`x64`, `a64`, `wasm32`):**
  - Function ordering (`xa-pgo-order-fns`): 3-class partition (`'hot`, `'unprof`, `'cold` ), undirected edge weights (`1..361`), 5-pass `O(E + 1024)` base-1024 radix sort, `O((V + E) alpha(V))` union-find chain merging, exhaustive 3-band output (`hot/linked` -> `unprof` -> `cold` ) with checked bijection postcondition. Wired across x86-64 ELF (`< 64` & `>= 64` contiguous slices), `--out-obj` /`--lib`, AArch64 ELF/`--out-obj`/`--lib`
    (`+0` LOC in 150-line `xa-obj-a64-build-ir` ), IPRA loops, ACR ELF64, and Wasm32 3-tier shake/ICF ordering (preserving `< 128` 1-byte ULEB128 hot calls).
  - Native block layout (`O(B + E_cfg)`): Two-step provenance-banded priority (`exp > syn > blk`, bands `2 positive > 1 neutral > 0 explicit zero`), frozen structural `cold-ord` suffix, mutually-disjoint loop triple `(head, body, exit)` reservation, greedy hot-trace chaining, single `xa-air-opt-loop-layout` rotation before appending `cold-ord`, and `O(B)` verified permutation postcondition (`+0` LOC in 2,999-line `xa_be_x64_api.aln`).
  - Wasm32 SCFG (`O((B + E) log B)`): User-only banded dual-provenance binary min-heap in `xa-be-wasm-scfg-kahn-pgo` with full stock retry if any SCFG stage returns `nil`.

---

## 6. CLI Contract, Flag Threading & Converter Tool

- **CLI contract (`build/alien` & `build/alien-compiler`):**
  - Accepts `--pgo-profile <path>` / `--pgo-profile=<path>` (canonical `=`-form forwarded after `--verify-ir`). Two-layer mixed-version defense: pre-staging `--call xa-pgo-cli-probe --raw` + rollback-safe dedicated PGO compile entries (`xa-pgo-compile-elf-dispatch`, `xa-pgo-compile-obj-cli`, `xa-pgo-emit-air-l-text`).
  - Positive matrix (exact `-O2` required): `--bin`, `--out-elf`, `--run`, `--out-obj`, `--lib`, `--link-*`, `--emit-air-l`, `--pgo-emit-marks` across `x86-64-linux`, `aarch64-linux`, hosted Apple/Android/Windows `--out-obj`/`--lib`, and `wasm32-{unknown-unknown,wasi}` (incl. Linux `--acr` preemptive).
  - Fail-closed rejections (exit `1`, zero published output): non-`-O2`, duplicate/missing/option-like values, misordered `--verify-ir`, `--profile`/`--profile-json`/`--trace`, `--acr-coop`, freestanding `*-none`, `--verify-compile`, daemon/eval, `--xao-cache`/`--auto-xao`, and unsupported dump entries (via 5 shared rejection guards + Adapters A/B).
- **Converter & merger (`tools/scripts/alien-pgo-profile.aln`):** Ingests `--profile-json`, `--profile`, `--trace`, folded stacks, `perf script` (`BTBL`), and `.alnpgo`; universal `pgo-write-checked` all-caps gate; saturating same-unit sums, overflow-safe positive-preserving `--allow-mixed-units` scaling, commutative zero-preserving `--approx-merge` bucket-max (keeping `b` /`e` only on matching anchor+shape+marks), and direct
  delegation of `--emit-marks` to `build/alien --pgo-emit-marks`.

---

## 7. Benchmark Methodology & Verification Plan

- **Pinned interleaved ABBA benchmark (`bench/pgo_bench_runner.aln`, `>= 5` rounds):** Three controls (absent-flag `0 B`, neutral `{"profile":[]}` `0 B`, and paired 2-contrast ABBA separating Contrast A end-to-end vs Contrast B pure hint isolation via inert `__pgo_route_only_sentinel__` ). Workloads: `stage2_self` (held-out `mini_alien` + `xa_cli_all` primary, self-trained secondary), `bench/mini_alien.aln` (held-out `parse-audit` ),
  12 AWFY benchmarks (self-profiled), `examples/web/starter_api.aln --acr` (real HTTP oracle), `aarch64-linux` (`qemu-aarch64`), and `wasm32-wasi` (`node`). Reports wall median/IQR, `perf stat` I-cache/iTLB/branch misses, compile time, and `.text` delta.
- **Test matrix (`tests/pgo_profile_test.aln`, wired in `tools/xa_run_tests.aln` ):** `T1` zero-delta controls; `T2` `>= 40` Class A hostile inputs; `T3` Class B adversarial profiles across Layers 1/2A/2B/3 + `>= 64` worker differential + runtime exclusion; `T4` inlining/RA/layout/radix/IPRA/Wasm32 behavioral tests; `T5` producer-vs-consumer mark parity across all 3 anchors (incl. `>= 64` chunks, late-JIT retry, `defmacro`,
  spoofed-error rejection); `T6` converter/merger/cap/rollback/alias tests; `T7` Phase 0, `make templates-check`, `Stage-2 == Stage-3`, `make check`, `make check-perf-guard` (`0` raises).

---

## 8. Wave Implementation Plan & Reconciled `src/` LOC Budget

- **Reconciled `src/` budget (`<= 1,350` LOC ceiling; itemized `1,329` LOC; `> 2,097` LOC Perf-Guard headroom):** New Stage-0 `src/xa_air_pgo.aln` (all fns `<= 100` LOC) + surgical call-site hooks across `comp_mod*`, `ffi_abi`, `air_opt_airh`, `air_ra_{alloc,emit}`, `be_{x64,a64,wasm}*`, `obj_wasm`, `dwarf*`, `acr_*` (keeping every file `<= 2,990 / 3,000`, with `+0` net LOC in `xa_be_x64_api.aln` `2,999` and `xa_be_wasm.aln`
  `3,000`, and `+0` LOC in `xa_air_{fmt,verify}.aln` ).
- **3-wave delivery:**
  - **Wave 1:** `src/xa_air_pgo.aln`, 6-manifest `COMPILER_MODULES` sync, loader/parser/marks/probe/checked entries, full CLI contract & hard footprint stop-check.
  - **Wave 2:** Consumers 1-3 across x86-64/AArch64/ACR/Wasm32 + Layer 2A/2B independent verifier hooks & footprint stop-check.
  - **Wave 3:** `alien-pgo-profile.aln`, `pgo_bench_runner.aln`, `tests/pgo_profile_test.aln`, ABBA benchmarks, docs, `make check` + `make check-perf-guard`, and 3-LLM audit (`0C/0H/0M`).
