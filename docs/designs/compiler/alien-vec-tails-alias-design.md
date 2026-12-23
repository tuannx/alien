# Overlapping-Lap Vector Tails, Alias-Guarded Cell Register Promotion, and Heuristic-vs-Checked-Emitter Verification Split

Status: approved and implemented (unanimous 3-reviewer adversarial design review `APPROVE` with `0C / 0H / 0M` on v6; exact single-source `-O1`/`-O2 --strict-types` [`lib/codec_emit.aln`](../../../lib/codec_emit.aln) compiled with full byte-for-byte `lz4/block-decompress` round-trip at 8 MiB AND all 22 roots extracted via `--expand-macros` + `alien-lean` and kernel-checked on pinned Lean 4.36.0 with `EXTRACT_RC=0`, `LEAN_436_RC=0`, 0 errors, 0 warnings, 0 `sorryAx`).

*Attribution: The three clean-room architectural patterns specified in this document were inspired by `anthropics/rattle` (`https://github.com/anthropics/rattle`, Anthropic PBC, Apache-2.0): overlapping-lap vector tails, alias-guarded cell register promotion, and the heuristic-vs-checked-emitter proof split. All Alien code, AIR transformations, libraries, tests, and Lean 4 proofs are authored 100% clean-room in pure Alien (`.aln`) and Lean 4 with zero copied source code.*

## Revision History (v5 to v6)

- **Pillar 3 (`R5-1`, `R5-2`):**
  - **Single-Source Extraction + Full Byte-for-Byte Round-Trip Verification (`R5-1`):** Updated the pre-implementation spike so the exact same module file (with private `def-` workers behind public `checked-emit-lz4-block`, zero renamed copies) is both expanded/extracted via the canonical `./build/alien --expand-macros --lib-dir` + `./build/alien-lean` pipeline (22/22 `_typed` definitions, `LEAN_436_RC=0`, 0 `sorryAx`) AND compiled under `-O1 --strict-types` and `-O2 --strict-types` with a fail-closed full byte-for-byte (`0 <= i < n`) comparison across `64 KiB`, `1 MiB`, and `8 MiB` for both literal-only (`8 ms` at `-O2`) and match plans (`11 ms` at `-O2`), and documented the exact `--expand-macros --lib-dir lib` pipeline in Section 5.2.
  - **Revision History Consistency (`R5-2`):** Removed the stale v3-to-v4 `M12` wording in favor of the authoritative 14-mutant list (`M1` through `M14`) in Section 5.3.

- **Pillar 3 (`O4-1`, `R3-2`, `R4-1`):**
  - **Compiling Affine Uniqueness + Extraction Invariant (`O4-1`):** Explicitly required in Section 5.2 and Gate 8 that `lib/codec_emit.aln` compiles cleanly under `./build/alien -O1`, `-O2`, and `--strict-types` (including Alien's affine uniqueness checker, annotating intermediate `let*` `!u8-vec` bindings such as `((o1 !u8-vec) ...)`), and that the drift-checked Lean 4.36.0 extraction comes directly from that exact compiling source (empirically verified: `-O1` and `-O2 --strict-types` compile cleanly, 8 MiB plan validation + emission runs in 11 ms and round-trips through live `lz4/block-decompress`, and `alien-lean` + `lean +leanprover/lean4:v4.36.0` pass with `0` errors / `0` `sorryAx`).
  - **Exact Non-Equivalent Mutant Witnesses (`R3-2`, `R4-1`):** Expanded the semantic mutation gate from 13 to **14** strictly distinct, non-equivalent mutants:
    - Fixed `M11` (`R4-1`) to mutate `lz4-write-ext` to emit continuation byte `254` instead of `255` when `rem >= 255` (directly observable at the wire boundary and killed by `lz4_wire_roundtrip_exact` at `rem = 255`, never masked by zero-filled buffer preallocation), AND retained a direct `_typed` nonzero-buffer `lz4-write-ext` theorem (`[42, 42] -> [255, 0]`) covering the terminating zero write.
    - Split `M12` (`R3-2`) cleanly into `M12` (replacing `blk-cap = min(win, 131072)` with constant `131072`, killed by `win = 1024, rem-blk = 1025, rem-lits = 1, pos = 0, ll = 1, ml = 3, off-val = 4`, history `(1, 4, 8)`, 4 identical source bytes: original rejects on `rem-blk <= blk-cap`, mutant accepts with `pos = 4`) and `M14` (deleting `ml <= rem-blk - rem-lits`, killed by `win = 1024, rem-blk = 1024, rem-lits = 1, pos = 0, ll = 1, ml = 1024`).

- **Pillar 1 (`R3-1`, `S1-5`, `O3-2`):**
  - **Exclude x86-64 `v.fma` (`'fused` and SLP `v.fma`) from Overlapping-Lap Tails:** Historically (v5-v6) [`xa-be-x64-v-fast-fma`](../../../src/xa_be_x64_isel_b.aln#L2227) could swap multiplicand NaN priority when tied to `ax`; Wave-4D updated `xa-be-x64-v-fast-fma` to emit `vfmadd132` (`dx == ax`), `vfmadd213` (`dx == bx`), and `vfmadd231` (`dx == cx`) preserving strict `(a, b, c)` NaN order, while overlapping-lap tails conservatively keep `v.fma` excluded (and Gate 7 pins raw-byte NaN identity at `N = W + 1`). Binary FP ops in [`xa-be-x64-v-fast-binop`](../../../src/xa_be_x64_isel_b.aln#L2175) also refuse operand swapping on floating-point lanes so their NaN priority is fixed across x86-64 and AArch64.
  - **Hot-Loop Liveness & AArch64 `xa-be-a64-fq-pre-id` Return Contract (`S1-5`, `O3-2`):** Recomputes `ml_end = lim_W + W*S` and `iv_end` inside the cold 1-block tail `_vtb` (avoiding explicit `ml` threading into `_vtb`, while noting [`xa-air-opt-l-sr-binop`](../../../src/xa_air_opt_airl_a.aln#L1099) may fold `(ml - W*S) + W*S` back to `ml` on plain `l.sub` arms). Fixed [`xa-be-a64-fq-pre-id`](../../../src/xa_be_a64_abi.aln#L2730) so it checks whether the **returned hoist target** (not `(car ps)`) is a `"loop-header"` and returns **`b` (the current block ID, never `-1`)** for local quieting in `_vtb` while preserving `vbody_W -> pre_W` hoisting.
- **Pillar 2 (`N3-1`, `O3-1`, `S2-5`):**
  - Corrected the writability-probe builder citation from `xa-air-opt-lv-mat-srcs` to [`xa-air-opt-lv-map-wr-chks`](../../../src/xa_air_opt_loop_vec.aln#L1090).
- **Pillar 3 (`O2-2`, `R2-2`, `S3-5`, `R3-2`, `O3-3`, `R2-4`):**
  - **True O(N) Affine `!u8-vec` Writers (`O2-2`, `R2-2`):** Typed all 6 LZ4 writer workers (`lz4-write-ext`, `lz4-write-lits`, `lz4-write-seq`, `lz4-write-plan-loop`, `lz4-emit-lit-only-u8`, `checked-emit-lz4-u8`) with affine **`!u8-vec`** parameters and return types so `u8-vec-set` lowers to in-place FBIP `rt_fbip_u8_vec_set` (and PWF-hoisted direct `l.storex i8`), verified in a pre-v4 benchmark (8 MiB filled in **7 ms**, > 1.1 GB/s, zero buffer copies under standard/non-sandbox modes where `rt_w1d_vec_writable` returns `1` for freshly allocated nursery/old-gen/unique-large vectors) AND verified on pinned Lean 4.36.0 (`EXTRACT_RC=0`, `LEAN_436_RC=0`, 0 errors, 0 warnings, 0 `sorryAx`). Explicitly noted the non-sandbox/standard runtime mode scope for O(1) in-place writes and added GC allocation/copy-count assertions to Gate 8.
  - **Atomic Checked Zstd Transition & Exact `min(win, 131072)` + `rem-lits` Budget (`S3-5`, `R3-2`):** Replaced separate unguarded `zstd-step-r1/r2/r3` steppers with a single extracted ADT-returning atomic transition `(zstd-check-and-step-repeat src pos ll off-val ml r1 r2 r3 win rem-blk rem-lits) -> ZstdSeqStep`, enforcing `blk-cap = min(win, 131072)` (matching [`lib/zstd.aln`](../../../lib/zstd.aln#L74)), `1 <= rem-blk <= blk-cap`, `0 <= rem-lits <= rem-blk` (matching [`lib/zstd_seq.aln`](../../../lib/zstd_seq.aln#L228)), `ll <= rem-lits`, and `ml <= rem-blk - rem-lits` (preserving the exact invariant `0 <= rem-lits' <= rem-blk' <= blk-cap` across every sequence!), and returning `(ZstdSeqStep -1 r1 r2 r3)` atomically on any failure. Split the Zstd budget/sentinel mutants cleanly into `M12` (constant cap `131072`), `M13` (`zstd-resolve-dist` `off-val <= 0` sentinel), and `M14` (dropped `ml <= rem-blk - rem-lits` reservation) per the authoritative 14-mutant list in Section 5.3.
  - **Portable Paths (`O3-3`, `R2-4`):** Replaced session scratch paths in Section 5.2 with portable in-repo paths (`lib/codec_emit.aln`, [`bench/verify/codec/CodecEmitExtracted.lean`](../../../bench/verify/codec/CodecEmitExtracted.lean)).

---

## 1. Executive Summary & Goals

This design specifies three general-purpose, size-disciplined improvements across Alien's AIR-L loop optimizer, multi-target SIMD backends (x86-64 SSE2/AVX2/AVX-512, AArch64 NEON, and `wasm32` SIMD128), and opt-in formal codec verification stack:

- **Pillar 1 (Overlapping-Lap Vector Tails):** For provably idempotent, write-only-destination elementwise vectorizable loops (Path 1A `map` excluding `v.fma`, and Path 1B direct-IV write-only single-latch `slp` excluding `v.fma`) with `N >= W`, replace the scalar remainder tail loop (`N % W` elements) with a single straight-line overlapping final vector lap covering `[L - W*S, L)`. The canonical 2-block hot loop (`vhdr_W -> vbody_W -> vhdr_W`) is preserved unchanged, protecting register allocation, `wasm32` VLH hoisted bounds-check elision, AArch64 `f32` sNaN quieting, and x86-64 MIR loop passes.
- **Pillar 2 (Alias-Guarded Cell Register Promotion):** Version compact, call-free, safepoint-free, trap-free mode-0 counted loops over packed typed vectors (`f64-vec`, `f32-vec`, `i64-vec`, `i32-vec`, `u8-vec`) behind runtime pointer-disjointness guards (`val_bits(a) != val_bits(b)`), explicit full-span bounds checks for both promoted and retained accesses, and untagged writability checks. Promotes loop-invariant read-only cells (Mode RO, unlocking downstream SIMD vectorization) and mutable loop-carried cells (Mode RMW, eliminating per-iteration load-hit-store stalls and writing back once on each logical loop exit edge).
- **Pillar 3 (Heuristic-vs-Checked-Emitter Proof Split Pattern):** Introduce an opt-in, pure (`--caps none --strict-types`), true-O(N) affine `!u8-vec`, mechanically Lean-4.36.0-extracted checked codec token validator, preallocated in-place LZ4 wire-byte emitter, and atomic Zstd repeat-offset stepper (proposed `lib/codec_emit.aln` and [`bench/verify/codec/`](../../../bench/verify/codec/)) whose entire **22-root** core extracts directly to typed Lean 4 definitions (`EXTRACT_RC=0`, `LEAN_436_RC=0`, 0 errors, 0 warnings, 0 `sorryAx`, zero `[AValModel]` fallbacks, verified on pinned Lean 4.36.0). Decouples fast unproved search heuristics (using compact `i32-vec` token plans) from a formally proved checked emitter guaranteeing wire-level lossless round-trip semantics (`lz4WireDecode(checked_emit_lz4_u8(src, plan, n_toks)) = some src`) for every `src` within the 66,844,990-byte LZ4 block input cap and every arbitrary unproved `plan`.

### Non-Goals & Strict Invariants

- **Zero AIR Opcode Growth:** Zero new AIR opcodes; all transformations emit only existing verified AIR-L instructions (`v.load`, `v.store`, `v.broadcast`, `v.zeroupper`, `l.add`, `l.sub`, `l.sub.ovf`, `l.add.ovf`, `l.shl`, `l.sar`, `l.lt`, `l.le`, `l.ge`, `l.gt`, `l.ne`, `l.eq`, `l.and`, `l.or`, `l.select`, `l.val.bits`, `l.fix.word`, `l.cvt.f32.f64`, `l.cpu.has`, `l.load`, `l.store`, `l.loadx`, `l.storex`, `call.rt`) verified by [`src/xa_air_verify.aln`](../../../src/xa_air_verify.aln).
- **Budget & Size Discipline:** Target neutral or improved user code size (capped via `ninsts(vbody_W) <= 16` for Pillar 1 and tight loop/size/trip budgets for Pillar 2) and strictly `0` Perf-Guard failures and `0` budget raises in [`bench/perf_guard/budgets.json`](../../../bench/perf_guard/budgets.json) (including `compile_insns`, `size.compiler.bytes`, `size.compiler.text`, and `size.src.loc`); every `src/*.aln` file remains strictly `<= 3,000` LOC and every function `<= 150` LOC (target `<= 80-100` LOC). Final code-size and performance numbers are empirical deliverables measured in Wave 2/4 rather than pre-assumed.
- **Strict Stage-0 & Cross-Target Parity:** 100% Stage-0 compliant compiler code (`def`, `let`/`let*`, `cond`, `if`, `->>`, zero non-tail self-recursion, `xa-` namespace), fresh `NO_CACHE=1` exact byte-for-byte Stage-2 == Stage-3 fixed point, `-O1 == -O2 == GC64K` value and trap parity across x86-64, AArch64, and `wasm32` (both SIMD128 and `--wasm-no-simd`), and full ACR (`--acr`) preemption and revocation safety.
- **Accepted Future Extensions (Explicitly Out of Scope for This Spec):**
  - Raw `ptr` alias-guarded cell promotion (requires privileged-module scoping or a verified `(cap ffi)` `l.ptr.to.i64` design plus unsigned 64-bit pointer-interval proofs).
  - Overlapping-lap vector tails for reductions, `'self` read-modify-write loops, `'i32t`, `ovf-k`, `'fmsub`, `v.fma` (`'fused` and SLP `v.fma`; [`xa-be-x64-v-fast-fma`](../../../src/xa_be_x64_isel_b.aln#L2227) already preserves `(a, b, c)` NaN priority via `vfmadd132`/`vfmadd213`/`vfmadd231`, while enabling overlapping-lap tails for `v.fma` remains a future extension), `no-w2` (`i64` `v.mul`), two-latch unrolled trace loops (`u-try`), SLP shifted streams (`idx = i + c` with `c != 0`), SLP guarded-store blocks (`need-g`), and `wasm32` potentially NaN-producing floating-point arithmetic.
  - Zstd window sizes exceeding `2^30` bytes (`1 GiB`) and external Zstd dictionary repeat-offset history.

---

## 2. Architecture & Compiler Pipeline Placement

### 2.1 AIR-L Loop Pipeline Order

Inside [`xa-air-opt-loop-phases`](../../../src/xa_air_opt_loop.aln#L2537), the `-O2` loop pipeline executes in this exact order:

1. Nested fact propagation (`xa-air-opt-loop-prop-facts-fx`).
2. Counted-loop affine BCE + writability hoisting (`bce`), followed by `xa-air-opt-l-fn-core` and `xa-word-l-bce-sar-fn` when `bce` changed the function.
3. **NEW: Early `f64` loop-accumulator unboxing + Alias-Guarded Cell Register Promotion (`cell-prom`):**
   - Explicitly gated on `(not (or sz-p no-vec (xa-air-opt-licm-tag-p attrs "wasm-compact") (xa-air-opt-licm-tag-p attrs "acr-preempt")))` (explicit flags; never assumes inheritance from later phases).
   - Runs [`xa-air-opt-lv-unbox-f64-fn`](../../../src/xa_air_opt_loop_vec_u8.aln#L2712) once before `cell-prom` (recording `"ubx"` in `done` so [`xa-air-opt-loop-vec-phase`](../../../src/xa_air_opt_loop_vec.aln#L2695) does not re-run it). If unboxing changed the function, immediately runs `xa-air-opt-l-fn-core` and increments `ubx-cnt` (`1`), ensuring BOTH `--pwf` unboxed loops and polymorphic boxed-`f64` loops are `l.alloc`-free before `cell-prom` AND an unboxing-only rewrite is NEVER discarded by the outer driver (`xa-air-opt-loop-fn`).
   - Runs `xa-air-opt-cp-phase` with its own change counter `cp-cnt` and fresh `fx = (xa-air-opt-loop-fcx fn)` whenever `fn` changed. If `cp-cnt > 0`, runs `xa-air-opt-l-fn-core`. Both `ubx-cnt` and `cp-cnt` are added into the returned total phase change count WITHOUT setting the vectorizer flag `vd` (so neither unboxing-only nor cell-only rewrites are discarded and neither falsely suppresses `mbce`).
4. SIMD auto-vectorization (`xa-air-opt-loop-vec-phase-all`, skipped when `no-vec`), now emitting **Overlapping-Lap Vector Tails** on eligible Path 1A `map` and Path 1B single-latch `slp` loops, followed by `xa-air-opt-l-fn-core` when `vd` is true.
5. Multi-latch BCE (`mbce`, skipped when `vd`), `wbce` (skipping `lv-wfh`, `lv-bce-fh`, and `lv-cp-fh`), strength reduction (`lsr`), and unrolling (`unroll`, skipped when `wasm-compact`).

### 2.2 Module Layout & File-Size Headroom

Every touched compiler file stays at or below the 3,000-LOC per-file cap (`src/xa_air_opt_vec_alias.aln` 2,993, `src/xa_air_opt_loop_vec.aln` 2,992, `src/xa_air_opt_loop_slp.aln` 2,990, `src/xa_air_opt_r6.aln` 2,999, `src/xa_air_opt_loop.aln` 2,995, `src/xa_comp_rec.aln` 2,987, `src/xa_be_a64_api_a.aln` 2,982, `src/xa_be_a64_api_b.aln` 2,690):

- **Stage-0 module [`src/xa_air_opt_vec_alias.aln`](../../../src/xa_air_opt_vec_alias.aln) (2,993 LOC):**
  - Overlapping-lap eligibility predicates and branchless 1-block tail builders (`xa-air-opt-lv-ovl-*`) shared by Path 1A (`map`) and Path 1B (`slp`).
  - Alias-guarded cell promotion analysis, strict positive instruction allowlist, retained-access full-span checker, guard builder, logical-exit write-back cloning, and phase driver (`xa-air-opt-cp-*`).
- **Surgical hooks in existing files:**
  - [`src/xa_air_opt_loop_vec.aln`](../../../src/xa_air_opt_loop_vec.aln) (2,999 LOC): wire overlapping-lap tail emission into [`xa-air-opt-lv-emit-map-w2`](../../../src/xa_air_opt_loop_vec.aln#L1366) and [`xa-air-opt-lv-emit-map-dual`](../../../src/xa_air_opt_loop_vec.aln#L1290) (adding `chk256` before `pre_256` and passing `ml` cleanly).
  - [`src/xa_air_opt_loop_slp.aln`](../../../src/xa_air_opt_loop_slp.aln) (2,990 LOC): wire Path 1B overlapping-lap into [`xa-air-opt-lv-s-try`](../../../src/xa_air_opt_loop_slp.aln#L2022), `xa-air-opt-lv-u-d1`, [`xa-air-opt-lv-u-arm`](../../../src/xa_air_opt_loop_slp.aln#L1675), [`xa-air-opt-lv-u-build`](../../../src/xa_air_opt_loop_slp.aln#L1602), and [`xa-air-opt-lv-u-dual`](../../../src/xa_air_opt_loop_slp.aln#L1705).
  - [`src/xa_air_opt_r6.aln`](../../../src/xa_air_opt_r6.aln) (2,999 LOC): pass `ml` directly into BOTH [`xa-air-opt-lv-map-avx512`](../../../src/xa_air_opt_r6.aln#L2639) AND [`xa-air-opt-lv-u-avx512`](../../../src/xa_air_opt_r6.aln#L2664) so post-D1 `chk512` computes overflow-free `lim_512 = ml - W512*S` via plain `l.sub` (`xa-air-opt-lv-ovl-sub`) with valid SSA dominance and attaches the shared branchless 1-block tail; also hosts [`xa-air-ptw-finish-wdisp`](../../../src/xa_air_opt_r6.aln#L2993) and `xa-air-ptw-rev-reach` for partial PTW `lv-wfh` cleanup.
  - [`src/xa_air_opt_loop.aln`](../../../src/xa_air_opt_loop.aln) (2,996 LOC): export [`xa-air-opt-loop-lcssa`](../../../src/xa_air_opt_loop.aln#L1351), add `"lv-cp-fh"` to the BCE/WBCE/domtree skip checks, and wire `ubx + cell-prom` into [`xa-air-opt-loop-phases`](../../../src/xa_air_opt_loop.aln#L2537).
  - [`src/xa_air_opt_pwf.aln`](../../../src/xa_air_opt_pwf.aln): recognize `"lv-cp-fh"` alongside `"lv-wfh"` in [`xa-air-pwf-versioned-p`](../../../src/xa_air_opt_pwf.aln#L607).
  - [`src/xa_be_a64_api_b.aln`](../../../src/xa_be_a64_api_b.aln) + [`src/xa_be_a64_api_a.aln`](../../../src/xa_be_a64_api_a.aln) + [`src/xa_be_a64_abi.aln`](../../../src/xa_be_a64_abi.aln): place the `'overlap` 256-bit recognizer/rewriter helper in `xa_be_a64_api_b.aln` and `xa-be-a64-fq-*` helpers in `xa_be_a64_abi.aln`, dispatch from [`xa-be-a64-w256-one-sel`](../../../src/xa_be_a64_api_a.aln#L2291) and [`xa-be-a64-w256-apply-cfg`](../../../src/xa_be_a64_api_a.aln#L2374), and guard [`xa-be-a64-fq-pre-id`](../../../src/xa_be_a64_abi.aln#L2730) so a `"loop-header"` hoist target returns `b` (local quieting) instead of hoisting into `vhdr_W`.
- Sync `COMPILER_MODULES` across all six Phase-0-checked locations (`Makefile`, [`tools/xa_cli.aln`](../../../tools/xa_cli.aln), [`tools/self_test/xa_st_core.aln`](../../../tools/self_test/xa_st_core.aln), [`tools/xa_run_tests.aln`](../../../tools/xa_run_tests.aln), [`tests/air/run_air_m5b_selftest.aln`](../../../tests/air/run_air_m5b_selftest.aln), [`tests/alien_s/run_alien_s_num_selftest.aln`](../../../tests/alien_s/run_alien_s_num_selftest.aln)) and verify via `./build/alien-test --only 0` and `./tools/scripts/sync-doc-links.aln --check`.

---

## 3. Pillar 1: Overlapping-Lap Vector Tails

### 3.1 Motivation & Scope Across Vectorizers

In the baseline vectorizers ([`src/xa_air_opt_loop_vec.aln`](../../../src/xa_air_opt_loop_vec.aln) and [`src/xa_air_opt_loop_slp.aln`](../../../src/xa_air_opt_loop_slp.aln)), every vectorized elementwise loop runs a 2-block vector loop (`vhdr_W -> vbody_W -> vhdr_W`) and exits to the original scalar loop `H` for the remaining `N % W` elements (up to 63 bytes on AVX-512 `u8-vec`, 31 on AVX2, 15 on 128-bit SSE2/NEON/`wasm32` SIMD128). Additionally, in dual/triple-width maps, when `W128 <= N < W256` on an AVX2 host, `sel256` enters `vhdr256`, executes 0 vector iterations, pays `v.zeroupper`, and drops directly into scalar `H`, bypassing the 128-bit arm.

Pillar 1 applies a unified 1-shot overlapping-lap tail across TWO write-only elementwise paths without duplicating copy/fill matchers:

- **Path 1A (Map Vectorizer):** [`xa-air-opt-lv-emit-map-w2`](../../../src/xa_air_opt_loop_vec.aln#L1366), [`xa-air-opt-lv-emit-map-dual`](../../../src/xa_air_opt_loop_vec.aln#L1290), and [`xa-air-opt-lv-map-avx512`](../../../src/xa_air_opt_r6.aln#L2639) for `'bin`, `'axpy`, `'mmt`, `'sh`, and non-`'self` `'u8-sat`/`'u8-rng` (excluding `'fused` / `v.fma`).
- **Path 1B (Direct-IV Single-Latch Write-Only SLP `s-try`):** [`xa-air-opt-lv-s-try`](../../../src/xa_air_opt_loop_slp.aln#L2022) -> `xa-air-opt-lv-u-build` / `xa-air-opt-lv-u-dual` / `xa-air-opt-lv-u-avx512`, covering pure `copy`, `fill`, widened `f32` copy (retaining SLP's `v.add x -0.0f` sNaN quieting), and contiguous direct-IV multi-op elementwise maps (excluding any plan containing `v.fma`) across 128/256/512-bit widths.

Explicitly excluded from overlapping-lap tails (they retain their exact baseline scalar tail): reductions (Families 1, 2, 4, 4b, 5), `'self` read-modify-write maps, `'i32t`, `ovf-k != nil`, `'fused` (`v.fma` / `'fmsub`) and any SLP plan containing `v.fma`, `no-w2` (`i64` `v.mul`), two-latch unrolled trace loops (`u-try`), SLP guarded-store bodies (`need-g` / `imeta != nil` / `vbst != nil`), SLP shifted streams (`idx = i + c` with `c != 0`), multi-store groups targeting the same SSA destination, any vector body exceeding 16 AIR instructions, and potentially NaN-producing FP arithmetic on `wasm32` (`"tgt-wasm"`).

### 3.2 Fail-Closed Eligibility Predicate (`xa-air-opt-lv-overlap-ok-p`)

An arm at width `W` is eligible for an overlapping-lap tail **if and only if every condition below holds**:

- **Original Loop IV (Unit Stride & Mode-0 Strict `<`):** Verified against the **original** loop IV record `iv0` (never relying solely on SLP's synthetic IV): `step = (vec-ref iv0 5)` equals `8` when `pval` (`(vec-ref iv0 2)`) is true or `1` when `pval` is false, with `incl = nil`, `k = 0`, `eq = nil` ([`xa-air-opt-loop-iv`](../../../src/xa_air_opt_loop.aln#L632)).
- **Single-Write-Per-Element, Write-Only Destination & Complete Alias Disjointness:**
  - At most **one store per destination vector per iteration** at a direct unit-stride IV-affine index (`idx == i`, zero constant offset `c == 0`), so each destination element is written by at most one iteration and re-running the final lap preserves that unique iteration's value.
  - Every written destination base `dst_a` MUST be strictly distinct across store groups (rejecting multi-store groups writing the same SSA destination base, such as `dst[i] = a[i]; dst[i + 1] = b[i]`) and MUST NOT appear in the loop body's read set (`'self` / `lds`).
  - Dispatch MUST guard `(l.ne (l.val.bits dst_a) (l.val.bits src_j))` against every distinct source vector `src_j`, plus pairwise `(l.ne (l.val.bits dst_a) (l.val.bits dst_b))` when Path 1B writes multiple distinct destination vectors of the same kind.
  - Writability vs ownership: `rt_w1d_vec_writable` proves mutable storage (nursery or uniquely-owned old-gen/refcounted buffer; `sandbox != 2`). Combined with `dst_a != src_j` and single-threaded call-free/safepoint-free execution, overwriting overlapped lanes `[L/S - W, xv/S)` with identical deterministic values has zero observable effect on any external alias.
- **Path 1B SLP Additional Direct-Stream & Guard Restrictions:**
  - Reject `need-g` (`imeta != nil` / `vbst != nil`, so `vbody_W` is strictly one unguarded straight-line block with no `v.movemask` early exit).
  - Require EVERY load and store stream in `plan` to have **zero constant element offset** (`idx == i`, rejecting `src[i + c]` with `c != 0`), so every stream's physical footprint for `[b0/S, ml/S)` is identically `[b0/S, ml/S)` and covered by D1/D2's exact bounds checks `0 <= b0` and `(ml - 1)/S < len(v)`.
- **Exact Tag Alignment (When `pval` Is True):**
  - `b0` is guaranteed 8-byte aligned `(b0 & 7) == 0` via header IV `"fix"` fact (and guarded explicitly in `xa-air-opt-lv-ovl-align-chks`).
  - In `dblk` (Path 1A) and `D1` (Path 1B), emit `(l.eq (l.and ml 7) 0)` and `(l.eq (l.and b0 7) 0)` whenever `pval` is true, plus overflow-checked `lim_128 = ml - W128*S` (or `lim_256 = ml - 2*W128*S` with `m = 2` for `f64`/`i64` dual-width SLP so tiny `n = 1..3` calls stay in the fast BCE scalar loop and AVX2/AArch64/Wasm32 skip `chk256` entirely), `0 <= b0 <= lim`, and `lim >= 0` (so negative constant bounds prune unreachable arms). Both direct (`i < n`, `iv[11] = nil`) and inverted base-case-first (`(if (fx>= i n) done ...)` / `(if (fx<= n i) done ...)`, `iv[11] = t`) mode-0 loops are eligible. Since `0 <= b0 <= ml - m*W128*S` guarantees `ml >= W128*S >= 2 > 0`, downstream `chk256` (when emitted) and `chk512` compute `ml - W*S` with overflow-free plain `l.sub`.
- **Body-Size Cap & Target-Specific FP/NaN Determinism:**
  - `xa-air-v-ninsts(vbody_W) <= 16` (caps per-arm tail code size tightly).
  - Zero `ovf-k`, zero accumulators, zero `'i32t`, zero `'fused` (`v.fma` / `'fmsub`), zero SLP `v.fma`, zero `no-w2` (`i64` `v.mul`), and zero `"acr-preempt"`.
  - **x86-64 and AArch64 Fixed-Priority FP Determinism:** [`xa-be-x64-v-fast-fma`](../../../src/xa_be_x64_isel_b.aln#L2227) emits `vfmadd132` (`dx == ax`), `vfmadd213` (`dx == bx`), and `vfmadd231` (`dx == cx`) preserving strict `(a, b, c)` NaN payload priority, while overlapping-lap tails conservatively retain the historical `v.fma` exclusion. All remaining eligible binary FP ops (`v.add`, `v.sub`, `v.mul`, `v.div`, `v.min`, `v.max`, `v.sqrt`) already refuse operand swapping on floating-point lanes in [`xa-be-x64-v-fast-binop`](../../../src/xa_be_x64_isel_b.aln#L2175) and preserve fixed operand order on AArch64 NEON, guaranteeing bit-identical results between `vbody_W`, `vtail_body_W`, and the scalar reference (with Path 1B widened `f32` copy retaining SLP's `v.add x -0.0f` sNaN quieting).
  - **`wasm32` (`"tgt-wasm"`):** Overlapping-lap tails apply strictly to deterministic integer ops (`i64`, `i32`, `u8`) and pure bit-preserving `f64` copy/fill; potentially NaN-producing floating-point arithmetic (`f32`/`f64` arithmetic ops, including widened `f32` `v.add x -0.0f`) keeps the baseline scalar tail on `wasm32`, guaranteeing 100% formal WebAssembly specification compliance without assuming engine-specific canonical NaN payload determinism.

### 3.3 Canonical 2-Block Hot Loop + Branchless 1-Block Overlapping-Lap CFG & Formal Proof

We preserve the exact canonical 2-block hot loop (`vhdr_W -> vbody_W -> vhdr_W`) with strict continuation test `(l.lt xv lim_W)` and emit a **branchless 1-block** cold tail `_vtb` (`vtail_body_W`) that runs the final lap at `lim_W`, reconstructs `ml_end = lim_W + W*S` and `iv_end`, emits `(v.zeroupper)` when `W in {W256, W512}`, and jumps directly to `H(hvars[iv := iv_end])`. For every exact multiple `N = k*W`, `vbody_W` runs `k - 1` iterations and `_vtb` runs the final chunk with zero redundant store, zero tail branch, and zero branch misprediction; for `N = k*W + r` (`1 <= r < W`), `vbody_W` runs `k` iterations and `_vtb` overlaps `[L - W*S, L)`:

```
dispatch (dblk for Path 1A; D1+D2 for Path 1B):
  Path 1A: b0 >= 0, lim_128 = ml - W128*S < ml, b0 <= lim_128, lim_128 >= 0, ml + S > ml,
           [if pval: (ml & 7) == 0 and (b0 & 7) == 0], writability, bounds, disjointness, scalar guards
  Path 1B: m = 2 for dual-width f64/i64 (w128 <= 2) else 1;
           lim_m = l.sub.ovf(ml, m*W128*S), !ovf, b0 >= 0, b0 <= lim_m, lim_m >= 0,
           [if pval: (ml & 7) == 0 and (b0 & 7) == 0], D2 writability/bounds/disjointness
  br ok -> tier_entry, false -> H(dps)

tier_entry (dual/triple width; ml is defined in dblk/D1 and dominates all tiers):
  [sel512 (lv-avx512): br (l.cpu.has avx512vl-dq) -> chk512 else sel256]
  [chk512: lim_512 = l.sub(ml, W512*S); br (lim_512 >= 0 && b0 <= lim_512) -> pre_512 else sel256]
  sel256 (lv-avx2): br (l.cpu.has avx2-fma) -> (chk256 if m == 1 else pre_256) else pre_128
  [chk256 (omitted when Path 1B uses m = 2): lim_256 = l.sub(ml, W256*S);
   br (lim_256 >= 0 && b0 <= lim_256) -> pre_256 else pre_128]

arm at width W (W in {W128, W256, W512}; precondition: 0 <= b0 <= lim_W = ml - W*S):
  pre_W():
    broadcast invariant scalars at width W
    jump vhdr_W(vh_args)

  vhdr_W(hvars...) [attr: loop-header, optional lv-wfh]:
    xv = (if pval (l.val.bits iv) iv)
    c = (l.lt xv lim_W)
    br c -> vbody_W(), false -> vtail_body_W()

  vbody_W():
    ;; Path 1A: xa-air-opt-lv-byte-off(xv, iv, sc, boff) + vector body
    ;; Path 1B: xa-air-opt-lv-u-run + xa-air-opt-lv-slp-groups with header iv
    iv_next = xa-air-opt-lv-step-iv(xv, iv, W)
    jump vhdr_W(hvars[iv := iv_next])

  vtail_body_W():
    ;; Path 1A: xa-air-opt-lv-byte-off(lim_W, iv, sc, boff) + exact same vector body
    ;; Path 1B: iv_lim = (if pval (l.fix.word lim_W) lim_W);
    ;;          xa-air-opt-lv-u-run + xa-air-opt-lv-slp-groups with iv bound to iv_lim
    ml_end = (l.add lim_W (W * S))
    iv_end = (if pval (l.fix.word ml_end) ml_end)
    [v.zeroupper if W in {W256, W512}]
    jump H(hvars[iv := iv_end])
```

**Formal Bounds, Physical Byte-Span & Termination Proof:**

- **Exact Byte-Offset Unit Consistency:**
  - For Path 1A, [`xa-air-opt-lv-byte-off`](../../../src/xa_air_opt_loop_vec.aln#L163) maps aligned `idx in {xv, lim_W}` (`i = idx / S`) to exact byte offset `boff + i*sc` (`sc = 8`: `boff + idx` if `pval`, `boff + (idx << 3)` if untagged; `sc = 4`: `boff + (idx >> 1)` if `pval`, `boff + (idx << 2)` if untagged; `sc = 1`: `boff + (idx >> 3)` if `pval`, `boff + idx` if untagged).
  - For Path 1B, because every stream is verified direct-IV with zero constant offset (`idx == i`), re-instantiating `xa-air-opt-lv-u-run` + `xa-air-opt-lv-slp-groups` with `iv := (if pval (l.fix.word lim_W) lim_W)` emits the exact byte offset `boff + (lim_W/S)*sc` for every load and store stream.
  - In BOTH paths, the access spans physical bytes `[boff + i*sc, boff + (i + W)*sc)` (`16`, `32`, or `64` bytes). Under AArch64/Wasm32 2x128-bit splitting, the two halves span `[boff + i*sc, boff + i*sc + 16)` and `[boff + i*sc + 16, boff + i*sc + 32)`, covering the exact 32-byte span with zero overhang.
- **In-Bounds Guarantee & Exact Signed 64-Bit Overflow Safety (Path 1A vs Path 1B):**
  - **Path 1A (`dblk`):** Proves `0 <= b0 <= lim_128 = ml - W128*S < ml`, `lim_128 >= 0`, `ml + S > ml`, `(ml & (S - 1)) == 0`, `(b0 & (S - 1)) == 0`, and `(ml - 1)/S < len(v)` for every vector `v`. Notice `l4 = l.sub(ml, W256*S)` is computed in `dblk` and only consumed on admitted paths where `ml >= W128*S >= 2 > 0`; on rejected inputs (e.g. `INT64_MIN`), `dblk` branches straight to `H` without reaching any vector arm.
  - **Path 1B (`D1`):** Proves `lim_m = l.sub.ovf(ml, m*W128*S)` does not overflow, `0 <= b0 <= lim_m`, `lim_m >= 0`, `(ml & (S - 1)) == 0`, `(b0 & (S - 1)) == 0`, and D2 proves `0 <= b0/S` and `(ml - 1)/S < len(v)` via `xs = (ml - W128*S) + (W128 - 1)*S = ml - S`. No `ml + S > ml` check is required because `vbody_W` only enters when `xv < lim_W = ml - W*S`, so `xv + W*S < ml <= INT64_MAX`, and `_vtb` computes `ml_end = lim_W + W*S = ml <= INT64_MAX` without ever forming `ml + S`.
  - **Downstream `chk256` and `chk512`:** Both are dominated by `dblk`/`D1` where `ml >= W128*S >= 2 > 0` and `W*S <= 512`, so plain `l.sub(ml, W*S) >= -510 > INT64_MIN` is unconditionally overflow-free; guarding `lim_W >= 0 && b0 <= lim_W` rejects negative limits and prunes unreachable wider arms on constant/IPA-specialized bounds.
  - **In `vtail_body_W`:** `ml_end = lim_W + W*S = (ml - W*S) + W*S = ml` is exact with zero overflow and exact 8-byte alignment when `pval`, so `iv_end = (if pval (l.fix.word ml_end) ml_end)` is a valid fixnum equal to `ml`, and `[lim_W/S, lim_W/S + W) = [ml/S - W, ml/S)` satisfies `0 <= b0/S <= ml/S - W` and `ml/S <= len(v)`.
- **Exact Coverage & Termination:**
  - If `N = k*W` (`k >= 1`): `vbody_W` executes `k - 1` iterations covering `[b0/S, (ml - W*S)/S)`, exits at `xv == lim_W`, and `vtail_body_W` covers `[ml/S - W, ml/S)` with zero overlap and zero wasted vector op.
  - If `N = k*W + r` (`k >= 1, 1 <= r < W`): `vbody_W` executes `k` iterations covering `[b0/S, b0/S + k*W)`, exits at `lim_W < xv < ml`, and `vtail_body_W` covers `[ml/S - W, ml/S)`; `[b0/S, xv/S) U [ml/S - W, ml/S) = [b0/S, ml/S)`.
  - `vtail_body_W` jumps straight to `H(hvars[iv := iv_end])`, where both direct (`ml < ml` = false) and inverted (`ml >= ml` = true / `ml <= ml` = true) mode-0 guards exit `H` immediately with 0 scalar iterations and exact LCSSA/PWF state.

### 3.4 Opcode-by-Target Width Support Matrix & Multi-Target Lowering

- **x86-64 (SSE2 `W128`, AVX2 `W256`, AVX-512 `W512`):**
  - Reuses existing CPUID/OSXSAVE/XGETBV gates (`l.cpu.has avx512vl-dq`, `l.cpu.has avx2-fma`).
  - `_vtb` (`vtail_body_W`) emits `v.zeroupper` inline on BOTH `W256` and `W512` arms (`W128` emits none).
  - Spill fallback ([`src/xa_be_x64_api_b.aln`](../../../src/xa_be_x64_api_b.aln#L646)) strips `lv-avx512` first, then `lv-avx2` via [`xa-air-opt-lv-avx2-strip-fn`](../../../src/xa_air_opt_loop_vec.aln#L293) (rewriting `sel256` to `jump pre_128` for map/SLP/u8 loops, or directly to the scalar loop for `xa-lvf` f32-pass loops with `min_dc >= w256`). Fast RA continues to bypass wide allocation cleanly.
  - Downstream MIR passes (`xa-be-x64-opts-a` MIR AVX upgrade, `xa-be-x64-opts-a2` backedge optimization) see the canonical 2-block `vhdr_W -> vbody_W -> vhdr_W` loop unchanged.
- **AArch64 NEON (`W128` native + `W256` 2x128-bit unrolled via [`xa-be-a64-neon-w256-fn`](../../../src/xa_be_a64_api_a.aln#L2636)):**
  - Strips `lv-avx512`.
  - Helper [`xa-be-a64-w256-one-sel-ovl`](../../../src/xa_be_a64_api_b.aln#L2703) in [`src/xa_be_a64_api_b.aln`](../../../src/xa_be_a64_api_b.aln) extends [`xa-be-a64-w256-one-sel`](../../../src/xa_be_a64_api_a.aln#L2291) to recognize BOTH baseline shapes AND all overlapping-lap shapes:
    - 0..4 short-circuit `chk256` blocks (`sel256 -> chk1 -> [ll0#and2 -> ...] -> (p4, t2)`), including `m = 2` direct selects (0 `chk` blocks), `ll0#and2`-split 2-block `chk256` chains, and `R1-u` per-edge `_r1u_*` unboxing trampolines targeting the same 128-bit `loop-header`.
    - Both normal loop exits (`vhdr_256` with `loop-header` + `br` exiting `--false--> _vtb` carrying `v.zeroupper` and jumping to `H`) and constant-folded straight-line 1-shot tails (`N == W256`, where the folded block retains `loop-header` or merges into `pre_256`, carries the 256-bit ops + `v.zeroupper`, and ends in `jump H`).
    - [`xa-be-a64-w256-drop-vzu`](../../../src/xa_be_a64_api_b.aln#L2622) strips only `v.zeroupper` from `_vtb` while preserving its 256-bit vector ops and scalar exit `ml_end`/`iv_end`, and [`xa-be-a64-w256-walk-rpo`](../../../src/xa_be_a64_api_a.aln#L2555) splits BOTH `vbody_256` and `_vtb` into 2x128-bit NEON (`off` and `off + 16`).
  - Ops unsupported by `xa-be-a64-w256-inst-ok-p` (`'sh`, `'u8-sat`, `'u8-rng`) strip cleanly to the 128-bit overlapping-lap arm; `no-w2` (`i64` `v.mul`) and `v.fma` stay excluded from overlap.
  - **AArch64 `f32` sNaN Quieting (`xa-be-a64-fq-pre-id`):** [`xa-be-a64-fq-pre-id`](../../../src/xa_be_a64_abi.aln#L2730) returns **`b` (the current block ID, never `-1`)** whenever `b`'s sole predecessor has multiple outside predecessors (for `_vtb`, `preds(_vtb) = {vhdr_W}` and `preds(vhdr_W) = {pre_W, vbody_W}` has length 2) OR whenever the candidate hoist target itself carries `"loop-header"`. This keeps `(vec-ref blocks pid)` in [`xa-be-a64-fq-apply`](../../../src/xa_be_a64_abi.aln#L2865) valid, preserves `vbody_W -> pre_W` hoisting, and keeps tail-only `-0.0f` quieting strictly inside cold `_vtb`.
- **`wasm32` SIMD128 ([`xa-be-wasm-w256-fn`](../../../src/xa_be_wasm_vec_b.aln#L581)):**
  - Delegates to `xa-be-a64-neon-w256-fn` for ops accepted by [`src/xa_be_wasm_vec_b.aln`](../../../src/xa_be_wasm_vec_b.aln#L535) (`v.add`/`v.sub`/`v.mul`/`v.min`/`v.max`/`v.and`/`v.or`/`v.xor` per lane type; `v.div`/`v.sqrt` floating-lane only; `--wasm-no-simd` skips vectorization completely). As specified in Section 3.2, overlapping-lap on `"tgt-wasm"` activates strictly on deterministic integer maps (`i64`, `i32`, `u8`) and pure bit-preserving `f64` copy/fill.
  - **VLH Hoisted Bounds-Check Preservation:** `vhdr_W -> vbody_W -> vhdr_W` preserves `le == lh + 1` and `vbody_W` ending in `jump vhdr_W`, so [`xa-be-wasm-vlh-one-loop`](../../../src/xa_be_wasm_media_leaf.aln#L2051) continues to hoist linear-memory bounds checks out of the hot steady-state loop unchanged.
  - **Structured CFG Reducibility:** Within any function accepted by [`src/xa_be_wasm_cfg.aln`](../../../src/xa_be_wasm_cfg.aln), the transformed loop region has single-entry natural loop header `vhdr_W`, introducing zero irreducible cycles (and zero `br_table` fallback when structured lowering is selected).

---

## 4. Pillar 2: Alias-Guarded Cell Register Promotion

### 4.1 Motivation & Scope

In loops operating on multiple packed typed vectors of the same kind (for example `acc[0] = acc[0] + v` alongside `out[i] = v * 2.0`, or `out[i] = coeff[0] * x[i] + coeff[1]`), LICM's disjoint-subtag write mask ([`xa-air-licm-wmask-blks`](../../../src/xa_comp_vecn.aln#L2969)) cannot prove `&acc != &out` or `&coeff != &out`. Consequently, `coeff[0]`/`coeff[1]` are reloaded every iteration (AND block downstream SIMD auto-vectorization), while `acc[0]` suffers per-iteration load-hit-store stalls.

**Wave-2 Scope (Fail-Closed & Verifier-Clean):**

- **Packed-Vector `val` Bases Only (`f64-vec`, `f32-vec`, `i64-vec`, `i32-vec`, `u8-vec`):** Every memory access in `lp[1]` MUST target a dispatch-dominating loop-invariant `val` with a dispatch-dominating proven packed-vector `kind` fact. Any loop containing ANY raw `ptr` memory instruction is rejected. This statically prevents mixed `val`/`ptr` aliasing, avoids privileged `l.ptr.to.i64` (flag `1024`, forbidden in user/`--lib` modules by [`src/xa_air_verify.aln`](../../../src/xa_air_verify.aln#L2388)), and ensures `val_bits(a) != val_bits(b)` proves complete payload disjointness.
- **Mode-0 Strict `<` Unit-Stride Upward IVs Only:** `step = 8` (`pval = t`) or `1` (`pval = nil`), `incl = nil`, `k = 0`, `eq = nil`, single-latch natural loop `lp` (`<= 8` blocks, `<= 64` instructions, `<= 2` promoted loops per function, `max_cells = 2` promoted cells per loop).
- **Profitability & Size Gate:**
  - Mode RO requires `trip >= 2` (`0 <= b0`, `b0 + S < ml`, overflow-checked); Mode RMW requires `trip >= 4` (`0 <= b0`, `b0 + 3*S < ml`, overflow-checked).
  - Only promote when at least one cell load/store actually conflicts with a same-kind memory op in `lp[1]` (never version loops LICM already hoisted).

### 4.2 Strict Positive Instruction Allowlist & Retained-Access Full-Span Proof

Reject the entire loop `lp` if ANY instruction or terminator in ANY block of `lp[1]` is NOT on this positive allowlist:

- **Allowed Terminators:** `jump`, `br` only (reject `switch`, `ret`, `trap`, `tailcall*`).
- **Allowed Non-Memory Pure Instructions:**
  - Pure integer/FP ALU, comparisons, bitwise, shifts, conversions, bitcasts, `l.select`, `l.val.bits`, `l.fix.word`, and pure vector ALU ops (`v.*` excluding `v.load`/`v.store`).
  - Integer division/remainder (`l.sdiv`, `l.udiv`, `l.srem`, `l.urem`) ONLY when the divisor is a compile-time integer constant `d >= 1` (excluding `0`, `-1`, and all variable divisors).
  - **Everything else is rejected** by construction: all calls (`call`, `call.rt`, `call.ext`, `call.u`, `call.clo`, `call.ind`), allocations (`l.alloc*`, `l.alloca`), bulk memory ops (`l.memcpy`, `l.memset`), write barriers (`l.store.wb`), atomics/ordered/volatile ops (`l.cas`, `l.xchg`, `l.xadd`, `l.load.acq`, `l.load.sc`, `l.load.vol`, `l.store.rel`, `l.store.sc`, `l.store.vol`, `l.fence`, `l.tc.store`), syscalls/arenas/exceptions/traps (`l.sys`, `h.arena.*`, `h.catch.*`, `h.mv.call`, `trap`, `l.isa`).
- **Allowed Memory Instructions (Promoted AND Retained; Full-Span Non-Faulting Proof Mandatory):**
  - Every `l.load`, `l.loadx`, `l.store`, `l.storex` in `lp[1]` MUST target a **dispatch-dominating loop-invariant `val`** `b` with a **dispatch-dominating packed-vector `kind` fact** (`f64-vec`, `f32-vec`, `i64-vec`, `i32-vec`, `u8-vec`), exact scalar type match (`store operand type == load result type == ety`, with `sc` matching `kind`), and MUST fall into ONE of three dispatch-certifiable span classes (any `v.load`/`v.store`, arbitrary non-IV indexed `loadx`/`storex`, or uncertifiable offset FAILS CLOSED and rejects the loop):
    1. **Immutable length load:** `(l.load i64 b 3)` (always in-bounds, never aliases payload offsets `>= 11`).
    2. **Constant payload cell access:** `(l.load|l.store ety b K)` with `K >= 11` and `((K - 11) mod sc) == 0`; dispatch explicitly checks `0 <= (K - 11)/sc < len(b)` (and for any invariant `l.loadx`/`l.storex` with `disp = 11`, `scale = sc`, dispatch explicitly checks `0 <= idx < len(b)`).
    3. **Direct mode-0 IV-indexed scalar access:** `(l.loadx|l.storex ety b idx sc 11)` where `idx` equals the untagged mode-0 IV `i = xv/S` (zero offset); dispatch explicitly checks `0 <= b0` and `(ml - 1)/S < len(b)` (matching [`xa-air-opt-lv-chk-len`](../../../src/xa_air_opt_loop_vec.aln#L153)).
  - Because EVERY retained access is explicitly proved in-bounds inside its own packed-vector payload for all `i in [b0/S, ml/S)` at `dblk`, NO retained access can fault mid-loop or reach past its object boundary into another object.
  - Every use of any promoted cell's `base` inside `lp[1]` is strictly limited to matching cell loads/stores, immutable offset-`3` length loads, and `l.val.bits` (zero escaping uses).

### 4.3 Mode RO & Mode RMW Guard Construction, Logical-Exit Write-Back & ACR Safety

- **Mode RO (Alias-Guarded Invariant Cell Hoisting):**
  - Promoted cell `(base, off_spec, ety, kind, sc)` has `>= 1` invariant load and `0` stores in `lp[1]`, while at least one store in `lp[1]` targets a same-kind base `other_j != base`.
  - **Dispatch Guards (`dblk`):**
    1. `trip >= 2` (`0 <= b0`, `b0 + S < ml`, overflow-checked) plus full-span bounds checks for all retained accesses (Section 4.2).
    2. Explicit bounds check `0 <= elem_idx < len(base)` for every promoted cell (ALWAYS emitted; never assumed from `lv-bce-fh`), making preheader `load(base, off_spec)` 100% non-faulting even for conditional in-loop loads.
    3. `(l.ne (l.val.bits base) (l.val.bits other_j))` against every distinct same-kind stored SSA base `other_j` in `lp[1]` (two Mode RO cells on the same base at different offsets share one `base != other_j` guard).
  - **Fast Clone Rewrite:** Load `v_c` once in `fast_pre`, replace all matching loads in cloned `lp[1]` with `v_c`, and run `xa-air-opt-l-fn-core`. Downstream `xa-air-opt-loop-vec-phase-all` then sees `v_c` as a loop-invariant scalar and vectorizes `ro-coeff` with overlapping-lap tails.

- **Mode RMW (Alias-Guarded Mutable Cell Register Promotion):**
  - Promoted cell(s) on `base` have `>= 1` store in `lp[1]`; **every** payload access to `base` in `lp[1]` belongs to one of the promoted cells on `base` (zero loop-variant-indexed accesses and zero unpromoted accesses to `base`, excluding immutable offset-`3` length loads). When `max_cells = 2` promotes two cells on the same `base`, both MUST have distinct constant payload offsets `K_0, K_1 >= 11` with `((K_i - 11) mod sc) == 0` and `|K_0 - K_1| >= sc`.
  - **Dispatch Guards (`dblk`):**
    1. `trip >= 4` (`0 <= b0`, `b0 + 3*S < ml`, overflow-checked) plus full-span bounds checks for all retained accesses (Section 4.2).
    2. Explicit bounds check `0 <= elem_idx < len(base)` for every promoted cell AND writability check reusing [`xa-air-opt-lv-map-wr-chks`](../../../src/xa_air_opt_loop_vec.aln#L1090)'s exact probe builder (`sandbox != 2` and `rt_w1d_vec_writable((l.sub (l.val.bits base) 5))`, passing the **untagged object address**).
    3. Complete disjointness `(l.ne (l.val.bits base) (l.val.bits other_j))` against **every** distinct same-kind SSA base `other_j` touched by ANY load OR store in `lp[1]`, plus `(l.ne (l.val.bits base_0) (l.val.bits base_1))` when `max_cells = 2` promotes two distinct same-kind SSA bases.
  - **Cloning ONLY Loop Body `lp[1]` & Logical-Exit Write-Back:**
    - Run exported [`xa-air-opt-loop-lcssa`](../../../src/xa_air_opt_loop.aln#L1351) FIRST; if LCSSA returns `'no` (such as an unrepairable shared join), fail closed cleanly and skip the loop. Apply LCSSA replacements before cloning and forward repaired edge arguments.
    - Clone **ONLY the natural loop body blocks `(lp[1] . lp[2])`** (NEVER post-loop continuations from `xa-air-opt-loop-domtree`).
    - Preheader `fast_pre` loads `v0 = load(base, off_spec)` once (always safe and non-faulting since `0 <= elem_idx < len(base)` passed at `dblk` on a proven packed vector).
    - Thread `(v_cell ety)` across the fast header and fast-clone body blocks; walk each block in program order deleting matching loads (substituting `cur_val`) and deleting matching stores (updating `cur_val := new_v`), repairing any live-out uses of deleted loads via LCSSA.
    - **Conditional-Store Safety:** If at least one store to `(base, off_spec)` executes unconditionally on iteration 0 (single-block body or store block dominates latch with no prior early exit), write back unconditionally. Otherwise (conditional store inside `if/else`), thread a 1-bit `b1` `dirty` SSA param initialized to `0`, set `dirty := 1` on each store, and guard exit write-back on `br dirty -> cp_wb_do_k, false -> t(orig_args)` so a never-taken conditional store performs zero writes.
    - **Logical Loop Exit Edges:** For **every** edge `(b_clone -> t)` where `b in lp[1]` and `t not in lp[1]`, redirect that edge in the fast clone to a dedicated write-back landing block `cp_wb_k` that executes the final store(s) `(base, off_spec, cur_val_at_b)` BEFORE jumping to the uncloned continuation block `t(orig_args)`.
  - **ACR Revocation & Marker Consistency:**
    - Whenever Mode RMW emits a hoisted `rt_w1d_vec_writable` probe in `dblk`, stamp `dblk` with `"lv-wdisp"` (preserving `br ok -> fast, false -> orig_H` through cleanup) and stamp the fast header with `"lv-cp-fh"` plus `"lv-wfh"` (without duplicating `"lv-wfh"` when versioning a BCE fast clone `H_lf0`), so [`xa-air-opt-loop-unforce-fn`](../../../src/xa_air_opt_loop.aln#L2047) revokes the fast clone automatically whenever ACR revocation runs, while [`xa-air-ptw-elide-lv-wdisp`](../../../src/xa_comp_rec.aln#L2230) on `<fn>__pwf` proven-unique twins elides proven `rt_w1d_vec_writable` probes and strips stale `"lv-wfh"` from all blocks when zero `"lv-wdisp"` remain, or (on partial nested elision via [`xa-air-ptw-finish-wdisp`](../../../src/xa_air_opt_r6.aln#L2993)) from every block reachable from entry once retained `"lv-wdisp"` true terminator edges are cut (preserving both false terminator edges and instruction-level `h.catch.enter` / `h.case` successors). Mode RO stamps `"lv-cp-fh"` on its fast header. Both direct (`i < n`) and inverted base-case-first (`(if (fx>= i n) done ...)` / `(if (fx<= n i) done ...)`, `iv[11] = t`) mode-0 loops are eligible. Add `"lv-cp-fh"` to the BCE/WBCE/domtree/PWF skip lists.
  - **IEEE-754 Bit Exactness:** `f64`/`f32` cell loads/stores transfer raw SSA register values with zero conversions, preserving `-0.0` and all NaN payloads bit-for-bit.

---

## 5. Pillar 3: Heuristic-vs-Checked-Emitter Proof Split Pattern

### 5.1 Design Philosophy

Aggressive compression planners (hash chains, lazy/optimal matching, skip acceleration, SIMD match search) evolve frequently and are fragile to verify directly. The heuristic-vs-checked-emitter split isolates ALL safety and round-trip guarantees inside a small, pure (`--caps none --strict-types`, O(1) stack on `wasm32`), **true-O(N) affine `!u8-vec`**, mechanically Lean-4.36.0-extracted checked emitter (proposed `lib/codec_emit.aln` and `bench/verify/codec/`):

- **Untrusted Heuristic Planner (Zero Proof Burden):** Arbitrary fast Alien code (such as `plan-lz4-greedy` in `lib/codec_emit.aln`, leaving [`lib/lz4_encode.aln`](../../../lib/lz4_encode.aln) untouched) produces a flat **`i32-vec`** plan of `(lit-len, dist, match-len)` triples (`3 * n_toks` slots, 12 bytes/token). Using `i32-vec` guarantees every lane lies in `[-2^31, 2^31 - 1]`, strictly inside Alien's 61-bit fixnum domain `[-2^60, 2^60 - 1]` with **zero BigInt allocation and zero narrowing traps**.
- **Mechanically Extracted True-O(N) Affine `!u8-vec` Validator & Preallocated Wire Serializer (`lib/codec_emit.aln`):** ALL 22 production validation, exact-size calculation, affine `!u8-vec` preallocated in-place `u8-vec-set` LZ4 wire serialization, and atomic Zstd repeat-offset transition functions are extracted directly via `./build/alien-lean` into Lean 4 (`bench/verify/codec/CodecEmitExtracted.lean`). Production calls ONLY extracted functions (zero unextracted fast-path bypass).
- **Runtime O(N) In-Place Ownership Contract:** Every writer worker (`lz4-write-*`, `lz4-emit-lit-only-u8`, `checked-emit-lz4-u8`) carries affine **`!u8-vec`** parameter and return types, threading the freshly created `(u8-vec-make sz 0)` buffer linearly so Alien lowers `u8-vec-set` to `rt_fbip_u8_vec_set` ([`src/xa_air_rt_w1_data_pvec.aln`](../../../src/xa_air_rt_w1_data_pvec.aln#L1430)) and PWF-hoisted in-place `l.storex i8`. Under standard (`sandbox == 0`) and `sandbox == 3` modes without active outer arenas, [`rt_w1d_vec_writable`](../../../src/xa_air_rt_w1_data.aln#L483) returns `1` for freshly allocated nursery, old-gen, and unique large (`rc == 1`, `hdr & 4 != 0`) objects, giving O(1) in-place writes with zero buffer copies (verified empirically before v4: 8 MiB written in 7 ms, > 1.1 GB/s). Under `sandbox == 1`/`2` or non-nursery arena modes (on native x86-64/AArch64; single-threaded Wasm32 allows old-space scalar packed-vector writes under `with-arena`) where `rt_w1d_vec_writable` disables old-gen mutation, fallback copying applies and linear-time scaling is explicitly scoped to standard/non-sandbox mode.

### 5.2 Empirically Verified 22-Root Extraction Manifest & API (`lib/codec_emit.aln`)

**Compilation & Drift Invariant (`O4-1`):** `lib/codec_emit.aln` MUST compile cleanly under `./build/alien -O1`, `-O2`, and `--strict-types` (including Alien's affine uniqueness checker, annotating every intermediate `!u8-vec` `let*` binding such as `((o1 !u8-vec) ...)` and `((next-out !u8-vec) ...)`), and the drift-checked Lean 4.36.0 extraction MUST be generated directly from that exact compiling source (enforced end-to-end by Gate 8: compilation, live `lz4/block-decompress` fuzzing, and full-emitter 8 MiB scaling + zero-copy allocation check).

All **22 roots** below (including affine `!u8-vec` writers with annotated `let*` bindings and the atomic `ZstdSeqStep` ADT, with private `def-` workers kept behind the public `checked-emit-lz4-block` wrapper in the exact same module file) were empirically expanded, extracted, and kernel-checked on the repository's **pinned Lean 4.36.0 toolchain** (`leanprover/lean4:v4.36.0`), and the LZ4 emitter path from that exact same file was compiled and executed under both `./build/alien -O1 --strict-types` and `-O2 --strict-types` (8 MiB literal-only emission in 8 ms and match-plan validation + emission in 11 ms at `-O2`, with fail-closed full byte-for-byte `0 <= i < n` round-trip verification through live `lz4/block-decompress`) using `set -euo pipefail`:

```
./build/alien --expand-macros --file lib/codec_emit.aln --lib-dir lib --out <expanded.aln>
./build/alien-lean --file <expanded.aln> --roots <22 roots> --out bench/verify/codec/CodecEmitExtracted.lean
# Verified on pinned toolchain: EXTRACT_RC=0
lean +leanprover/lean4:v4.36.0 bench/verify/codec/CodecEmitExtracted.lean
# Verified on pinned toolchain: LEAN_436_RC=0 (0 errors, 0 warnings, 0 sorryAx, 22/22 _typed defs, 0 [AValModel])
```

All bounds checks use overflow-free subtraction/division arithmetic (`0 <= pos <= n`, `0 <= lit-len <= n - pos`, `0 <= ml <= n - mpos`, `0 <= n-toks <= plen / 3`, `n-toks * 3 == plen`), every `u8-vec-ref`/`i32-vec-ref`/`u8-vec-set` carries explicit bare-symbol in-bounds guards directly enclosing the access, and all 10 low-level loop/writer workers are **private (`def-`)** so external callers cannot bypass the public input cap:

- **Generic Token-Plan Checker (7 extracted `_typed` roots: 6 public `def`, 1 private `def-`):**
  1. `valid-bounds? (max-win min-match max-match max-out : i64) -> bool` (public): verifies `1 <= max-win <= 2^30`, `1 <= min-match <= max-match <= 2^30`, `0 <= max-out <= 2^30`.
  2. `check-lit-span (n pos lit-len : i64) -> bool` (public): verifies `n >= 0`, `0 <= pos <= n`, `0 <= lit-len <= n - pos`.
  3. `check-match-meta (n pos dist ml max-win min-match max-match : i64) -> bool` (public): verifies `n >= 0`, `0 <= pos <= n`, `1 <= dist <= pos`, `dist <= max-win`, `min-match <= ml <= max-match`, `ml <= n - pos`.
  4. `bytes-match-at? (src : u8-vec) (pos dist rem : i64) -> bool` (public, `(requires (>= rem 0)) (decreases rem)`): tail-recursive exact byte verifier checking `src[pos + k] == src[pos + k - dist]` for `0 <= k < rem` (handles overlapping RLE matches `1 <= dist < rem` natively).
  5. `check-seq-token (src : u8-vec) (pos lit-len dist ml max-win min-match max-match : i64) -> i64` (public): checks `check-lit-span (u8-vec-len src) pos lit-len`; if `ml == 0`, requires `dist == 0` and returns `pos + lit-len`; else requires `check-match-meta`, `ml >= 0`, and `bytes-match-at?`, returning `pos + lit-len + ml`; returns `-1` on any failure.
  6. `validate-plan-loop` (private `def-`, `(requires (and (>= idx 0) (<= idx n-toks))) (decreases (- n-toks idx))`): reads `(ll, dist, ml)` from `plan : i32-vec`, enforces non-final progress (`not (ll == 0 && ml == 0)`), forbids mid-plan `ml == 0` and enforces final `ml == 0 && dist == 0` when `lz4-mode = true`, validates via `check-seq-token`, and requires `pos == n` at termination.
  7. `checked-plan-valid? (src : u8-vec) (plan : i32-vec) (n-toks max-win min-match max-match max-out : i64) -> bool` (public): enforces `valid-bounds?`, `0 <= n-toks <= plen / 3`, `n-toks * 3 == plen` (exact slot count, zero ignored trailing slots), `u8-vec-len(src) <= max-out`, and `validate-plan-loop ... == u8-vec-len(src)`.
- **LZ4 Wire-Validity & True-O(N) Affine `!u8-vec` Preallocated Wire Serializer (10 extracted `_typed` roots: 1 public `def`, 9 private `def-`):**
  8. `lz4-plan-valid? (src : u8-vec) (plan : i32-vec) (n-toks : i64) -> bool` (public): enforces EVERY [`lib/lz4.aln`](../../../lib/lz4.aln#L141) block wire rule (`n <= 66,844,990`, `n-toks >= 1`, `n-toks * 3 == plen`, terminal `last-dist == 0 && last-ml == 0`; if `n-toks == 1`, `last-ll == n`; if `n-toks >= 2`, `last-ll >= 5`, `prev-ml >= 4`, `prev-ml <= n - last-ll`, `last-ll + prev-ml >= 12`, and `validate-plan-loop ... 65535 4 66844990 t == n`).
  9. `lz4-ext-bytes` (private `def-`): exact extension byte count `if rem < 0 then 0 else rem / 255 + 1`.
  10. `lz4-seq-size` (private `def-`): exact encoded wire size of one sequence `(ll, ml)`.
  11. `lz4-plan-size-loop` (private `def-`, `(requires (and (>= idx 0) (<= idx n-toks))) (decreases (- n-toks idx))`): computes exact total encoded byte size across `plan : i32-vec` in one O(`n_toks`) pass.
  12. `lz4-write-ext ((out !u8-vec) (wp i64) (rem i64)) -> !u8-vec` (private `def-`, `(requires (>= rem 0)) (decreases rem)`): writes `255` extension bytes + final `< 255` byte in-place via affine `u8-vec-set`.
  13. `lz4-write-lits ((out !u8-vec) (wp i64) (src u8-vec) (pos i64) (rem i64)) -> !u8-vec` (private `def-`, `(requires (>= rem 0)) (decreases rem)`): copies `src[pos .. pos + rem)` in-place via affine `u8-vec-set`.
  14. `lz4-write-seq ((out !u8-vec) (wp i64) (src u8-vec) (pos i64) (ll i64) (dist i64) (ml i64)) -> !u8-vec` (private `def-`): writes token byte, literal length extensions, literals, little-endian 16-bit offset `(dist mod 256, dist / 256)`, and match length extensions in-place starting at `wp`.
  15. `lz4-write-plan-loop ((out !u8-vec) (wp i64) (src u8-vec) (plan i32-vec) (idx i64) (n-toks i64) (pos i64)) -> !u8-vec` (private `def-`, `(requires (and (>= idx 0) (<= idx n-toks))) (decreases (- n-toks idx))`): advances `wp` by `lz4-seq-size ll ml` per token in O(N) time with zero reallocations.
  16. `lz4-emit-lit-only-u8 ((src u8-vec)) -> !u8-vec` (private `def-`): preallocates exact `sz = lz4-seq-size n 0` via `(u8-vec-make sz 0)` and writes 1-token literal-only LZ4 block (`[0x00]` for empty `src`; returns `(u8-vec-make 0 0)` sentinel ONLY if `n > 66,844,990`).
  17. `checked-emit-lz4-u8 ((src u8-vec) (plan i32-vec) (n-toks i64)) -> !u8-vec` (private `def-`): enforces `(<= (u8-vec-len src) 66844990)` (returning empty `u8-vec` sentinel `(u8-vec-make 0 0)` ONLY on out-of-cap input); when `n-toks >= 1 && lz4-plan-valid? src plan n-toks`, preallocates exact `sz = lz4-plan-size-loop` and runs `lz4-write-plan-loop`, else runs `lz4-emit-lit-only-u8 src`.
  - **Public Checked LZ4 Wrapper:** `(checked-emit-lz4-block (src u8-vec) (plan i32-vec) (n-toks i64)) -> (res/Result u8-vec str)` is the **sole exported LZ4 block emitter**; returns `(res/Err "codec_emit: input exceeds 66844990-byte LZ4 block cap")` when `(> (u8-vec-len src) 66844990)` and `(res/Ok (checked-emit-lz4-u8 src plan n-toks))` otherwise. Includes string convenience adapter for interop with `lz4/block-decompress` ([`block-decompress`](../../../lib/lz4.aln#L298)), plus unproved `(plan-lz4-greedy (src u8-vec)) -> (values i32-vec i64)` (leaving [`lib/lz4_encode.aln`](../../../lib/lz4_encode.aln) untouched).
- **Zstd RFC 8878 Repeat-Offset Sequence Contract & Atomic Checked Transition (5 extracted `_typed` public roots + ADT `ZstdSeqStep`, leaving [`lib/zstd_seq.aln`](../../../lib/zstd_seq.aln) untouched):**
  - `(data ZstdSeqStep (ZstdSeqStep (pos i64) (r1 i64) (r2 i64) (r3 i64)))`
  18. `zstd-resolve-dist (ll off-val r1 r2 r3 : i64) -> i64`: RFC 8878 Section 3.1.1.5 decoded `Offset_Value` (`off-val <= 0 -> 0`; `off-val > 3 -> off-val - 3`; `ll > 0 -> (1: r1, 2: r2, 3: r3)`; `ll == 0 -> (1: r2, 2: r3, 3: r1 - 1)`).
  19. `zstd-next-r1`, 20. `zstd-next-r2`, 21. `zstd-next-r3`: exact RFC 8878 repeat-offset updates.
  22. `zstd-check-and-step-repeat (src : u8-vec) (pos ll off-val ml r1 r2 r3 win rem-blk rem-lits : i64) -> ZstdSeqStep`: single **atomic** checked transition enforcing:
      - `1 <= win <= 2^30`, `blk-cap = min(win, 131072)` (exact regenerated block cap matching [`lib/zstd.aln`](../../../lib/zstd.aln#L74)),
      - `1 <= rem-blk <= blk-cap` and `0 <= rem-lits <= rem-blk` (reserving trailing block literals matching [`lib/zstd_seq.aln`](../../../lib/zstd_seq.aln#L228)),
      - `r1, r2, r3 >= 1`, `1 <= off-val <= 1073741827` (exact `2^30` max non-repeat distance `off-val - 3`),
      - `check-lit-span n pos ll`, `ll <= rem-lits`, `dist = zstd-resolve-dist`, `check-match-meta n mpos dist ml win 3 blk-cap`, `ml <= rem-blk - rem-lits` (preserving `0 <= rem-lits' = rem-lits - ll <= rem-blk' = rem-blk - ll - ml <= blk-cap` across every sequence!), and `bytes-match-at?`.
      - On acceptance, atomically returns `(ZstdSeqStep (+ mpos ml) (zstd-next-r1 ...) (zstd-next-r2 ...) (zstd-next-r3 ...))`; on ANY rejection, atomically returns `(ZstdSeqStep -1 r1 r2 r3)` with history strictly unchanged (initial frame history `(1, 4, 8)`, carried across compressed blocks; external dictionary history and windows `> 2^30` explicitly excluded).

### 5.3 Lean 4.36.0 Formal Proof & 14-Mutant Semantic Gate Plan (`bench/verify/codec/`)

All proofs in proposed [`bench/verify/codec/CodecEmitProof.lean`](../../../bench/verify/codec/CodecEmitProof.lean) are `Init`-only, `0 sorry` / `0 sorryAx`, 100% `#print axioms` audited via `./bench/verify/run_verify.aln`, mechanically drift-checked by [`bench/verify/codec/check-codec-extraction.aln`](../../../bench/verify/codec/check-codec-extraction.aln) (matching [`bench/verify/zstd/check-zstd-extraction.aln`](../../../bench/verify/zstd/check-zstd-extraction.aln)), and wired into `Makefile` (`verify-codec` and `verify:`):

- **Core Bounds & Periodic-Copy Theorems (with explicit `0 <= b < 256` and `aIn61` domain hypotheses):**
  - `extracted_check_lit_span_iff` and `extracted_check_match_meta_iff`.
  - `extracted_bytes_match_periodic_exact`: assuming `0 <= pos`, `1 <= dist <= pos`, `0 <= rem`, `pos + rem <= src.length`, and `codec_emit_bytes_match_at_p_typed src pos dist rem = true`, proves for all `0 <= k < rem`, `src[pos + k] = src[pos + k - dist]`, and by strong induction on `k` that canonical byte-by-byte match copying (`copyMatchBytewise`) reproduces `src[0..pos + rem)` bit-for-bit, including overlapping RLE matches (`1 <= dist < rem`).
  - `extracted_check_seq_token_preserves_prefix`: proves every accepted `(lit-len, dist, ml)` extends `src[0..pos)` to exact `src[0..pos')` with `pos <= pos' <= src.length`.
- **End-to-End Wire-Level LZ4 Theorems (Directly on Extracted O(N) Affine `!u8-vec` Serializer):**
  - `extracted_lz4_size_exact_and_bounded`: proves that for every `src` (`src.length <= 66,844,990`, bytes in `0..255`) and any `lz4-plan-valid?` plan (and `lz4-emit-lit-only-u8`), `1 <= sz <= src.length + src.length / 255 + 2 <= 67,107,129 < 67,108,864`, AND every write offset `wp` inside `lz4-write-plan-loop` / `lz4-write-seq` stays strictly in-bounds `[0, sz)` (proving EVERY defensive bounds guard in `lz4-write-*` is statically unreachable on valid plans and fallback, with ZERO silent drops possible).
  - `lz4_wire_roundtrip_exact` (Master Wire Theorem): defines a pure byte-level LZ4 block wire decoder `lz4WireDecode : List Int -> Option (List Int)` matching [`lib/lz4.aln`](../../../lib/lz4.aln#L130) (token nibbles, `255` extension loops, little-endian 16-bit offset `lo + 256 * hi`, `dist >= 1`, `dist <= out.length`, `last >= 0 -> lastLit >= 5 && n - lastMatchStart >= 12`, periodic bytewise match copy) and proves directly on `codec_emit_checked_emit_lz4_u8_typed`:
    - For EVERY `src : List Int` with `src.length <= 66,844,990` and `forall b in src, 0 <= b /\ b <= 255`, and EVERY arbitrary unproved `plan : List Int` and `n_toks : Int`:
      `lz4WireDecode (codec_emit_checked_emit_lz4_u8_typed src plan n_toks) = some src`.
  - Plus a direct `_typed` nonzero-buffer writer theorem `extracted_lz4_write_ext_255_nonzero` proving `codec_emit_lz4_write_ext_typed [42, 42] 0 255 = [255, 0]` (verifying the terminating `0` byte is explicitly written even over nonzero memory), and an `AVal`/fuel-model theorem `aval_check_lit_span_no_wrap` proving `codec_emit_check_lit_span` rejects `pos = 10, lit-len = 2^60 - 1` under 61-bit `aFxWrap` semantics without overflow acceptance.
  - Live runtime decoder bridge: `checked-emit-lz4-block` is cross-checked across 1,000+ adversarial fuzz cases directly against live `lz4/block-decompress` ([`block-decompress`](../../../lib/lz4.aln#L298)), including exact `255`/`270`/`525` length extensions, empty input, 1..20 byte inputs, max `65535` distance, and overlapping RLE distances `1..7`.
- **Zstd RFC 8878 Atomic Repeat-Offset & Block-Budget Theorems:**
  - `extracted_zstd_atomic_step_rfc8878`: proves directly on `codec_emit_zstd_check_and_step_repeat_typed` that:
    - When `res.pos >= 0`: `dist` and `(res.r1, res.r2, res.r3)` match RFC 8878 Section 3.1.1.5 across all `ll > 0` and `ll == 0` cases, `res.r1, res.r2, res.r3 >= 1`, `ll + ml + (rem_lits - ll) <= rem_blk <= min(win, 131072)` (preserving the exact block-budget loop invariant `0 <= rem_lits' <= rem_blk' <= min(win, 131072)`), and decoded output matches `src[0..res.pos)`.
    - When `res.pos < 0`: `res.pos = -1` AND `(res.r1, res.r2, res.r3) = (r1, r2, r3)` atomically (guaranteed unchanged history on failure!).
  - `extracted_zstd_resolve_dist_nonpos_zero`: proves `off_val <= 0 -> zstd_resolve_dist_typed ll off_val r1 r2 r3 = 0`.
  - `extracted_bad_tokens_rejected`: explicit rejection theorems for `dist = 0` with `ml > 0` (preserving valid literal-only sentinel `dist = 0, ml = 0`), `dist > pos`, `dist > max-win`, `ml > n - pos`, `ml < 0`, `off-val <= 0`, `ll == 0, off-val == 3, r1 == 1`, `win = 1024, rem-blk = 1024, rem-lits = 1, ll = 1, ml = 1024` (1 byte over `min(win, 131072)` budget), single-byte mismatch in overlapping RLE period, and LZ4 `< 5` final literals / `< 12` last match start.
- **15-Mutant Constructive Refutation Gate ([`bench/verify/codec/test-codec-mutants.aln`](../../../bench/verify/codec/test-codec-mutants.aln)):**
  - Each well-formed mutant is patched into a scratch copy of `lib/codec_emit.aln`, **re-extracted cleanly through `./build/alien-lean`** (single target root), and verified BOTH to break its named control theorem (`rc != 0`) AND to pass a constructive Lean 4.36.0 refutation witness (`Refute.lean`, `rc == 0`, making equivalent mutants impossible):
    - 14 `_typed` Lean 4 theorem-killed mutants:
      - `M1`: relax `(>= dist 1)` to `(>= dist 0)` in `check-match-meta`.
      - `M2`: relax `(<= dist pos)` to `(<= dist (+ pos 1))` in `check-match-meta`.
      - `M3`: relax `(<= dist max-win)` to `(<= dist (+ max-win 1))` in `check-match-meta`.
      - `M5`: relax `(= (* n-toks 3) plen)` to `(<= (* n-toks 3) plen)` in `checked-plan-valid?`.
      - `M6`: stop byte comparison one byte early (`(<= rem 1)` instead of `(<= rem 0)`) in `bytes-match-at?`.
      - `M7`: permit non-final `(0, 0, 0)` no-op tokens in `validate-plan-loop` (`(<= (+ idx 1) n-toks)` instead of `(= (+ idx 1) n-toks)`).
      - `M8`: relax `last-ll >= 5` to `last-ll >= 4` in `lz4-plan-valid?`.
      - `M9`: relax `last-ll + prev-ml >= 12` to `>= 11` in `lz4-plan-valid?`.
      - `M10`: swap little-endian offset bytes `(hi, lo)` instead of `(lo, hi)` in `lz4-write-seq`.
      - `M11`: emit continuation byte `254` instead of `255` when `rem >= 255` in `lz4-write-ext`, directly observable at the wire boundary and killed by `lz4_wire_roundtrip_exact` at `rem = 255` (terminating-zero overwrite over nonzero memory is additionally proved by `extracted_lz4_write_ext_255_nonzero`).
      - `M12`: replace `blk-cap = min(win, 131072)` with constant `131072` in `zstd-check-and-step-repeat`, explicitly killed by the constant-cap witness (`win = 1024, rem-blk = 1025, rem-lits = 1, pos = 0, ll = 1, ml = 3, off-val = 4`, history `(1, 4, 8)`).
      - `M13`: relax `off-val <= 0` to `off-val < 0` in `zstd-resolve-dist`, killed directly by `extracted_zstd_resolve_dist_nonpos_zero`.
      - `M14`: relax trailing-literal reservation `ml <= rem-blk - rem-lits` to `ml <= rem-blk` in `zstd-check-and-step-repeat`, killed by `win = 1024, rem-blk = 1024, rem-lits = 1, pos = 0, ll = 1, ml = 1024`.
      - `M15`: swap the `ll == 0` repeat-offset cases (`off-val == 1 -> r2` / `off-val == 2 -> r3`) in `zstd-resolve-dist`, killed directly by the non-circular independent RFC 8878 Section 3.1.1.5 spec `rfc8878Dist` (`extracted_zstd_resolve_dist_rfc8878` & `extracted_zstd_atomic_step_rfc8878`).
    - 1 dual-oracle 61-bit wraparound mutant (`M4`): replace subtraction `(<= lit-len (- n pos))` with wrapping `(<= (fx+ pos lit-len) n)` in `check-lit-span`; killed by (1) Lean 4 `AVal`-model theorem `aval_check_lit_span_no_wrap`, (2) constructive `Refute.lean` witness, AND (3) compiling and running the mutated module at `-O2 --strict-types` on `pos = 10, lit-len = 2^60 - 1` confirming runtime wraparound acceptance vs original rejection.

---

## 6. Verification, Adversarial Fuzzing & Benchmark Methodology

### 6.1 Separate Verification Gates & Adversarial Correctness Matrix

Every gate below is executed and reported separately:

- **Gate 1 (Stage-0 Sync & Size Ratchet):** `./build/alien-test --only 0` (module sync across all 6 lists, `<= 3,000` LOC/file, `<= 150` LOC/fn, init-prefix cap).
- **Gate 2 (Fresh Stage-2 == Stage-3 Fixed Point):** `NO_CACHE=1 make compiler` (bypassing any cached binary and verifying byte-identical Stage-2 and Stage-3 checksums).
- **Gate 3 (Post-Rewrite AIR Verification):** `--verify-ir` (`src/xa_air_verify.aln`) on every test fixture and compiler self-build (confirming zero privileged ops in user code, exact SSA dominance, exact types).
- **Gate 4 (Native Post-RA MIR Verification):** `build/alien-ir-verify` (100% pass on x86-64 and AArch64 post-RA MIR models).
- **Gate 5 (Multi-Target Runtime & Engine Validation):** `-O1 == -O2 == GC64K` value, bit, and trap parity on x86-64 (native), AArch64 (`qemu-aarch64`), and `wasm32` (`node` with SIMD128 AND with `--wasm-no-simd`).
- **Gate 6 (ACR Revocation & Preemption Tests: Two Distinct Checks):**
  - **6a (Positive Revocation Unit Test):** Compile a non-ACR Mode RMW `cell-prom` fixture, FIRST assert the emitted AIR contains reachable `"lv-wdisp"` and `"lv-wfh"` blocks plus fast write-back, THEN invoke [`xa-air-opt-loop-unforce-fn`](../../../src/xa_air_opt_loop.aln#L2047) directly and assert ONLY the checked fallback loop remains with zero reachable `"lv-wfh"` blocks.
  - **6b (End-to-End ACR Build & Run):** `starter_api.aln --acr`.
- **Gate 7 (Positive & Negative Transformation Assertions, [`tests/compiler/h4_vec_tails_alias_test.aln`](../../../tests/compiler/h4_vec_tails_alias_test.aln)):**
  - AIR-L, binary opcode, and `--opt-notes` assertions verifying:
    - Overlapping-lap `_vtb` emission on direct (`fx<`) and inverted (`fx>=`, `fx<=`) Path 1A maps and Path 1B SLP loops across `f64`/`f32`/`i64`/`i32`/`u8`, constant-bound arm pruning (`N = -1, 1, 3, 5, 16, 20, 32`) with zero negative vector offsets, and `ALIEN_NO_AVX512` / `ALIEN_NO_AVX2` runtime fallback parity.
    - AArch64 NEON (`fadd.2d`, `eor.16b`) and Wasm32 SIMD128 (`v128.xor` inclusion, `f64x2.add` FP-overlap exclusion) 2x128-bit legalization with zero `a64_w256_*` / `wasm_w256_*` bailouts across broadcast-free, dynamic-`n` (`fx<`/`fx>=`/`fx<=`, compiled with `--bin` on AArch64 so bailout notes are non-vacuous), constant-bound, and exact-width `N == W256` straight-line 1-shot SLP/map kernels (`f64 n=4`, `i64 n=4`, `f32 n=8`, `u8 fill n=32`, `u8 map n=32`, asserting per-kernel same-block `(off, off+16)` paired 2x128-bit codegen on AArch64 `.o` entry + `__pwf` twins and paired `(off, off+16)` `v128.load`/`v128.store` memargs on Wasm32 Code Section, plus exact full-stdout parity with explicit `[SKIP]` if `qemu-aarch64` or `node` is unavailable).
    - Raw-byte NaN payload and `-0.0` parity for eligible FP maps at `N = W + 1` (`N = 3, 5, 9, 17`) plus negative exclusion of `v.fma`.
    - Mode RO fixture (`ro-coeff`, `fx<`/`fx>=`/`fx<=`) hoists `coeff[0]`, `coeff[1]` AND unlocks downstream SIMD + `_vtb` overlapping-lap tail.
    - Mode RMW fixtures (`cell-accum`, `cell-accum2`, `cell-cond`, `cell-early`, `fx<`/`fx>=`, colon-quoted names) stamp `"lv-wdisp"`/`"lv-wfh"`, emit exit write-backs and dirty-flag guards, elide redundant writability probes in `__pwf` twins, and compose cleanly with partial PTW elision + ACR revocation (`xa-air-opt-ptw-partial-rev-checks` in [`tests/compiler/selftest/xa_air_selftest.aln`](../../../tests/compiler/selftest/xa_air_selftest.aln)).
    - Unboxing-only fixture verifying early `xa-air-opt-lv-unbox-f64-fn` changes are retained when neither `cell-prom` nor SIMD fires.
    - Negative exclusions confirm `'self` RMW maps, SLP shifted streams (`src[i + 1]`), `i32` overflow maps, `v.fma` maps, `i64` `v.mul`, `wasm32` FP arithmetic overlap exclusion, and dynamically aliased calls (`ro-coeff-alias v1 x1 v1`, `cell-accum-alias x1 x1 x1`) preserve `-O1 == -O2` bit-for-bit across full `N = 0..131` sweeps (with x86-64 GC64K, `--acr`, AArch64 `qemu-aarch64`, and Wasm32 `node` with/without SIMD128).
- **Gate 8 (Lean 4.36.0 Formal Verification, 15-Mutant Constructive Refutation Gate, Compiler Uniqueness & O(N) Zero-Copy Allocation Gate):** `make verify-codec` (compile `lib/codec_emit.aln` cleanly under `-O1`, `-O2`, and `--strict-types` including the affine uniqueness checker, pinned Lean 4.36.0 `0 sorry` extracted directly from that compiling source, 100% `#print axioms`, extraction drift check, 14 `_typed` Lean theorem mutants including `M15` RFC 8878 `ll == 0` distance mapping + dual-oracle 61-bit wrap mutant `M4`, each proved killed by both control-oracle rejection AND a constructive Lean 4.36.0 refutation witness, full-emitter linear O(N) wall-clock scaling AND GC heap allocation/copy-count assertion across both literal-only and match-plan inputs on `64 KiB` / `1 MiB` / `8 MiB` under standard non-sandbox mode!) + `make verify-zstd` + 1,000+ adversarial LZ4 planner fuzz cases verified against live `lz4/block-decompress` ([`block-decompress`](../../../lib/lz4.aln#L298)).
- **Gate 9 (Docs & Hygiene):** `./tools/scripts/sync-doc-links.aln --check`, `make check-test-hygiene`, zero internal hostnames/paths, and verified public attribution URL (`https://github.com/anthropics/rattle`).

### 6.2 Real-World Perf-Guard First & Ablated Benchmark Protocol

- **Pinned Baseline & Environment:** Baseline SHA `9a0d9531fa` (`origin/main`), identical `-O2` flags, pinned dedicated x86-64 host reporting exact CPU model, OS, and ISA features (SSE2/AVX2/AVX-512), quiet window, warm steady state (separate JIT warmup for Node `wasm32`), paired interleaved ABBA protocol reporting median, IQR/spread, and ratio (never cherry-picking min), executed from an out-of-tree temporary benchmark harness (zero untracked repo clutter).
- **Row Group 1 (Real-World Perf-Guard & Compiler Health, Reported FIRST):**
  - Full `make check-perf-guard` (`0` FAIL, `0` budget raises across ALL existing real-world benchmarks: `compile_insns` within 5% ceiling, `runtime_insns`, `size.compiler.bytes`, `size.compiler.text`, `size.src.loc`, stripped binary bytes, and compile RSS).
- **Row Group 2 (Ablation Matrix: Baseline vs Pillar 1 Only vs Pillar 2 Only vs Pillar 1+2 Combined):**
  - Small/odd elementwise maps and Path 1B SLP copy/fill (`N = 0, 1, 3, 5, 7, 15, 17, 31, 33, 63, 65, 127, 255, 1000` on `u8-vec`, `f64-vec`, `f32-vec`, `i32-vec`, `i64-vec`), explicitly measuring worst-case lap traffic (`N = W + 1`, e.g. `N = 65` on `W = 64`) AND short-trip/aliased dispatch fallback (`N = 0, 1, 3` and dynamically aliased calls) alongside large aligned steady-state (`N = 65536`).
  - Alias-guarded Mode RMW (`cell-accum`) and Mode RO (`ro-coeff`, showing unlocked SIMD + overlap speedup) on both disjoint fast path and aliased fallback path.
  - Per-function `.text` bytes (x86-64, AArch64) and `.wasm` bytes (both raw and gzipped) verifying bounded clone growth. Emulated `qemu-aarch64` counts are reported explicitly as instruction counts, never as native AArch64 wall-clock timings.
  - **Phase-2 Follow-Up Baseline (`ce30a53955`) & Documented Microarchitectural Tradeoff:** Separate from Phase-1 baseline `9a0d9531fa`, follow-up measurements on Zen 4 against `origin/main` (`ce30a53955`) show:
    - Real-world applications are Pareto-positive or neutral (`dom_jpeg` `-0.140%` insns / `-0.179%` branches, `dom_png` `-0.013%` insns / `-0.049%` branches, `dom_fft`/`dom_html5`/`pg_sci` within `+/-0.013%` insns, `-Os`/Wasm32 `+0 B`).
    - Constant-`n` call sites on non-aligned `f64 (fx>=)` loops win in both instructions and cycles (for example `n = 15`: `-29.1%` insns, `-17%` to `-25%` cycles; `n = 31`: `-27.1%` insns, `-13.6%` cycles), as do runtime-`n` calls that do not immediately read back the overlapping tail element (`d[0]` readback at `n = 15`: `-22%` cycles).
    - **Documented Non-Pareto Cases:** (1) On runtime-`n` non-aligned calls (`n = 15`, no ramp) where the caller immediately reads the scalar tail element `d[n-1]` right after the call, observed cycles rose `+13%` to `+20%` on original runs, correlating with higher store-to-load forwarding stall counts (`ls_bad_status2.stli_other`, `0.62M -> 2.47M`) while branch mispredictions stayed flat. (2) On the synthetic `+1` linear ramp `sweep128` (`n = 1..128` with immediate `d[n-1]` readback), observed cycles rose across all three x86-64 widths (with core-to-core variance across pinned cores): `AVX-512` `-11.29%` insns / `-12.57%` branches (observed `+14%` to `+20%` cycles, correlating with higher `ls_bad_status2.stli_other` and `ex_ret_brn_misp`), `AVX2` `-1.84%` insns / `+3.13%` branches (observed `+9%` to `+12%` cycles, correlating with higher `ex_ret_brn_misp`), and `SSE2` `-1.05%` insns / `-1.79%` branches (observed `+9%` to `+12%` cycles, correlating with higher `ex_ret_brn_misp`). Both effects already existed on `origin/main` for direct `fx<` loops; on `fx<` `sweep128`, replacing Phase-1's 4-block tail with the branchless 1-block tail cuts instructions by `-8.7%` to `-8.9%` and observed cycles by `-2.7%` to `-8.4%` across cores.
- **Row Group 3 (Pillar 3 Checked Codec Emitter Benchmarks):**
  - Throughput (MB/s), compression ratio, peak `i32-vec` plan memory, validation overhead vs affine `!u8-vec` in-place serialization overhead, fallback latency, GC allocation/copy counts, and explicit O(N) linear scaling check (`64 KiB` vs `1 MiB` vs `8 MiB`) of `checked-emit-lz4-block` + `plan-lz4-greedy` across small/medium/compressible/incompressible inputs (`64 B`, `4 KiB`, `64 KiB`, `1 MiB`, `8 MiB`).

### 6.3 Implementation Wave Plan

- **Wave 1 (Design & Unanimous Approval):** Clear unanimous 3-way adversarial design review (`0C/0H/0M` on core across three distinct model families) and land approved `docs/designs/compiler/alien-vec-tails-alias-design.md`.
- **Wave 2 (Pillar 1 + Pillar 2 Compiler Implementation):** Implement `src/xa_air_opt_vec_alias.aln` and surgical hooks in `xa_air_opt_loop_vec.aln`, `xa_air_opt_loop_slp.aln`, `xa_air_opt_r6.aln`, `xa_air_opt_loop.aln`, `xa_air_opt_pwf.aln`, `xa_be_a64_api_a.aln`, `xa_be_a64_api_b.aln`; pass Gates 1-7 and `make check-perf-guard`.
- **Wave 3 (Pillar 3 Checked Emitter + Lean 4.36.0 Proofs):** Implement `lib/codec_emit.aln` and `bench/verify/codec/` (22-root extraction gate from `-O1`/`-O2 --strict-types` compiling source, wire-level Lean 4.36.0 proofs, 14-mutant semantic gate, adversarial LZ4/Zstd fuzz tests, linear scaling + zero-copy GC allocation gate) and pass Gate 8.
- **Wave 4 (Ablated Benchmarks, 3-LLM Adversarial Code Audit & Landing):** Run full Section 6.2 benchmark & code-size audit, clear independent 3-LLM adversarial code audit (`0C/0H/0M`), pass all Gates 1-9, acquire [`src/`](../../../src/) push-lock, and land cleanly on `origin/main`.
