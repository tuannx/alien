---
name: alien
description: Write, format, optimize, benchmark, and formally verify production Alien (.aln) programs, libraries, scripts, and services. Use whenever authoring or reviewing Alien code, eliminating GC/Big-O bottlenecks, targeting x86-64/AArch64/Wasm32, or running --verify-native, --verify, --verify-ir, and --ct-check-all.
---

# Alien Programming Playbook for Coding Agents

Alien (`.aln`) is a pure-by-default, statically checkable S-expression language that compiles directly through AIR/MIR across 16 canonical targets (12 hosted Linux, macOS, iOS, Android, Windows x64, `wasm32`, and `x86-64-alienos`/`aarch64-alienos` targets plus 4 freestanding bare-metal targets: `x86-64-none`, `aarch64-none`, `aarch64-apple-none`, and `wasm32-none`). Linux and freestanding ELF targets default to static zero-libc ELF64 binaries; Apple, Android, and Windows emit relocatable `.o`/`.obj` objects, and `wasm32` emits `.wasm` (or relocatable `.o` via `--target wasm32 --lib --wasm-embedded --wasm-reloc` for ordinary Alien, or `--alien-s --target wasm32-none --out-obj` for Typed Alien-S). Alien includes optional bidirectional Alien-H (`.al`) braces syntax (`alien-surface`), 10-syntax rendering with Alien-H first (`alien-render`), affine FBIP mutation (`!T`), green actors (`--acr`), Typed Alien-S no-GC systems leaves (`--alien-s`), and machine-checked verification (`--verify-native`, `--verify`, `alien-lean --typed`, `--verify-compile`).

Use this playbook to write idiomatic, fast, verifiable Alien code on the first pass.

---

## 1. Fast Edit -> Check -> Test -> Prove Loop

Run commands from the repository root (preflight host tools with `./tools/scripts/setup-deps.sh --check` on a fresh host; print `[SKIP]` if an optional external tool such as `lean` or `qemu-aarch64` is absent):

```sh
# 1. Format and verify canonical style
build/alien-fmt --check path/to/file.aln
build/alien-fmt -i path/to/file.aln

# 2. Fast static check (types, uniqueness, capabilities) with zero emitted binary
#    Note: --strict-types checks imported modules too.
build/alien --check-only --strict-types --caps none --lib-dir lib --file path/to/file.aln

# 3. Compile and run with IR verification (-O1 for fast iteration, -O2 for peak speed)
#    Note: --verify-ir applies to non-ACR builds; use unique mktemp scratch paths.
tmp_bin=$(mktemp)
build/alien -O2 --strict-types --verify-ir --lib-dir lib --file path/to/file.aln --out-elf "$tmp_bin"
"$tmp_bin" && rm -f "$tmp_bin"

# 4. Run executable scripts directly with SHA-256 binary caching
build/alien-run --lib-dir lib path/to/script.aln arg1 arg2

# 5. Formally verify pure contracts (zero-dependency native verifier or Lean 4 kernel)
build/alien --verify-native --lib-dir lib --file path/to/file.aln
build/alien --verify --lib-dir lib --file path/to/file.aln

# 6. Build and self-test a concurrent ACR HTTP + MVCC service
tmp_api=$(mktemp)
build/alien --acr --strict-types -O2 --lib-dir lib \
  --file examples/web/starter_api.aln --out-elf "$tmp_api"
"$tmp_api" -- --self-test && rm -f "$tmp_api"

# 7. Render any .aln file into familiar syntax (Alien-H .al first among 10 syntaxes) or convert .aln <-> .al
build/alien --render alien-h --lib-dir lib --file path/to/file.aln
build/alien --render rust --lib-dir lib --file path/to/file.aln
build/alien-surface from-aln path/to/file.aln --verify
```

---

## 2. Core `.aln` Idioms & Functional-Core Architecture

- **Functional Core, Imperative Shell:**
  - Keep parsing, transforms, validation, state reducers, and algorithms in pure functions with no effect tags; verify pure modules with `--caps none`.
  - Push effects (`!io`, `!fs-ro`, `!fs`, `!net`, `!exec`, `!actors`, `!try`, `!trace`) to thin outer entrypoints (`xa-cli-main` or transport adapters). Prefer `!fs-ro` over `!fs` when only reading.
- **Gradual-to-Strict Static Typing (`--strict-types`):**
  - Annotate function parameters, returns (`-> T`), structs, ADTs (`data`), and parameterized collections (`(vec T)`, `(list T)`, `(pvec T)`, `(map K V)`, `(fn (A ...) R)`).
  - Use zero-cost nominal `newtype` for domain IDs/units and `trait`/`impl` (including closed-world `(dyn Trait)`) for polymorphism.
- **Closed-World Helpers (`def-`), Conditionals & Canonical 1-Token Forms:**
  - Mark every module-private helper `def-`. Closed-world `def-` unlocks parameter/return guard elision, unboxed `f64` internal calls, `-O2` interprocedural bounds-check elimination, and dead-code pruning.
  - Use `(t ...)` as the fallback branch in `cond`, and `(else ...)` as the fallback branch in `case`.
  - Prefer canonical 1-token forms (`def`, `def-`, `struct`, `bind`, `len`, `at`, `put`, `str`, `sym`, `int`, `cat`, `sub`, `byte`, `get`, `has`, `del`) over verbose aliases (`defun`, `string-append`, `vec-ref`, `map-get`). Use `put` for updates in ordinary `.aln` (including affine `!T`); `put!` is reserved for Typed Alien-S `(slice u8 mut)` stores.
- **3-Layer Error Handling & Value Equality:**
  - Layer 1: Safe pure lookups (`get-or`, `vec-get-or`, `pvec-get-or`, `list-head-or`, `try-parse-lisp`).
  - Layer 2: Explicit `Option` / `Result` from [`lib/result.aln`](../../lib/result.aln) with `match` (or `let-result` / `let-some` from [`lib/macros.aln`](../../lib/macros.aln)).
  - Layer 3: Reserve `error` + `xa-try` (`!try`), linear `O(N)` lexical cleanup (`defer` / `unwind-protect`), and ACR actor supervision (`start-supervisor-typed` in [`lib/acr_supervisor.aln`](../../lib/acr_supervisor.aln), avoiding `!dyn`) for coarse fault boundaries.
  - Use `equal` for structural value equality across strings, BigInts, structs, and collections; use `=` / `fx=` strictly for numeric/fixnum equality and `f64=` for floats; never use pointer `eq` for value equality.

---

## 3. Low-GC Performance & Big-O Discipline

- **Tail Recursion & Unboxed Numerics:**
  - Write loops as self-tail-recursive `def-` helpers; the compiler lowers tail recursion to flat loops with `O(1)` stack.
  - Use `fx+`/`fx-`/`fx*`/`fx<`/`fx=` for known-bounded 61-bit fixnum counters and indices, `int` with `+`/`*` when arbitrary precision is required, `u64-*` for wrapping 64-bit hashes/PRNGs, and packed unboxed vectors (`f64-vec`, `f32-vec`, `i64-vec`, `i32-vec`, `u8-vec`) for numeric and byte kernels.
- **Affine In-Place FBIP Mutation (`!T`) & Read-Only Borrows (`&T`):**
  - Thread unique affine containers (`!vec`, `!map`, `!i64-vec`, `!f64-vec`, `!u8-vec`, `!strbuf`) through tail loops to mutate in place and minimize heap churn (growable builders may still resize on capacity growth).
  - Pass read-only borrows across pure helpers and `par-let` branches without cloning: bare borrows have no parentheses (`&vec`, `&i64-vec`, `&map`, `&strbuf`), while parameterized borrows use parentheses (`(&vec T)`, `(&map K V)`, `(&f64-vec N)`).
- **Scoped Bump Arenas & In-Place Scanning:**
  - Wrap short-lived parse/build/transform work in `(with-arena ...)` so temporary allocations rewind in `O(1)` on exit while evacuating only the live return graph.
  - Scan buffers in place using `slice`, `bytes-*`, `string-eq-at`, and `string-find` instead of copying substrings inside loops (note that an escaping `slice` still allocates a small descriptor).
- **Verified SIMD16 Hash Tables & Pure `f32` Primitives:**
  - For hot hash tables and group lookups, reuse [`lib/swiss_map.aln`](../../lib/swiss_map.aln) or the cross-target inline 16-byte SIMD control-group intrinsics `u8-vec-eq16-mask` and `u8-vec-msb16-mask` (SSE2 / NEON / SIMD128) instead of scalar 1-slot probing.
  - For single-precision math and binary float codecs, reuse correctly-rounded [`lib/f32_math.aln`](../../lib/f32_math.aln) and the inline `f64->f32-bits` / `f32-bits->f64` intrinsics instead of slow `f64` conversions or C wrappers.
- **Pure Multicore Parallelism & Green Actors:**
  - Use `par-let`, `pmap-vec`, and `pfold` for deterministic multicore CPU work (`--caps none`).
  - Use `--acr` (`spawn`, `send`, `recv-match`, plus `start-supervisor-typed` from [`lib/acr_supervisor.aln`](../../lib/acr_supervisor.aln)) for high-concurrency I/O and services (see [`examples/web/starter_api.aln`](../../examples/web/starter_api.aln) and [`docs/concurrency-guide.md`](../../docs/concurrency-guide.md)).
- **Big-O Cliffs to Reject Immediately:**
  - Never build strings or lists inside a loop with repeated `cat` / `append` (`O(n^2)`); use `!strbuf` or reverse-cons (`O(n)`).
  - Never call `(len (map-keys m))` (`map-keys` sorts in `O(n log n)`); use `(len m)` (`O(1)`).
  - Never call `nth` or walk to the tail of a list inside a loop (`O(n^2)`); walk `(car xs)`/`(cdr xs)` (`O(1)` per step) or index a `vec` (`O(1)`) or `pvec` (`O(log_32 n)` outside the tail).
  - Never run linear membership scans inside a loop (`O(n^2)`); index into a HAMT `map` (expected `O(1)` for bounded keys) or binary-search a sorted vector (`O(log n)`).
  - Never sort an entire collection (`O(n log n)`) when a single-pass min/max, counting pass (`O(n)`), or bounded top-k heap (`O(n log k)`) suffices.
  - Never implement FIFO queues by slicing off element `0` (`O(n)` per pop); use a two-list queue or ring buffer (`O(1)` amortized).

---

## 4. Verified Pure `.aln` Recipe (Types, Contracts & Termination Proof)

Every pure module follows this template (passes `alien-fmt --check`, `--check-only --strict-types --caps none`, `-O2 --verify-ir`, and `--verify-native`, proving termination and bounds on `count-pos-loop` and range clamping on `clamp-range`; full functional semantics still require unit/differential tests):

```lisp
;;; Pure typed kernel with bounds/termination contracts and a flat tail loop.
(import result :as res)

;; Keep a fixed-size summary record instead of allocating intermediate lists.
(struct Summary (count i64) (positive i64))

;; Clamp a value into [lo, hi] with a machine-checked postcondition.
(def clamp-range ((x i64) (lo i64) (hi i64)) -> i64
  (requires (<= lo hi))
  (ensures (and (>= result lo) (<= result hi)))
  (cond
    ((< x lo) lo)
    ((> x hi) hi)
    (t x)))

;; Tail-recursive O(n) scan over a packed i64-vec with a proved termination measure.
(def- count-pos-loop ((xs i64-vec) (i i64) (n i64) (acc i64)) -> i64
  (requires (and (>= i 0) (<= i n) (<= n (len xs)) (<= n 1000000000) (>= acc 0) (<= acc i)))
  (ensures (and (>= result 0) (<= result n)))
  (decreases (- n i))
  (if (>= i n)
    acc
    (let ((hit (if (> (i64-vec-ref xs i) 0) 1 0)))
      (count-pos-loop xs (+ i 1) n (+ acc hit)))))

;; Summarize xs, returning Err on empty input or out-of-range length.
(def summarize ((xs i64-vec)) -> (res/Result Summary str)
  (let ((n (len xs)))
    (cond
      ((fx= n 0) (res/Err "empty input"))
      ((fx> n 1000000000) (res/Err "input too large"))
      (t (res/Ok (make-Summary n (count-pos-loop xs 0 n 0)))))))
```

For full-stack service patterns (typed router, `SafeHtml`, MVCC `db.store` owner actor, `--acr` HTTP/1.1 server, and `--self-test`), copy [`examples/web/starter_api.aln`](../../examples/web/starter_api.aln). For single-source mobile UI (native iOS + Android + Wasm32), copy [`examples/touch/widget_gallery.aln`](../../examples/touch/widget_gallery.aln).

---

## 5. Verification, Security & Compiler Diagnostics

- **Formal Contracts (`--verify-native`, `--verify`, `--lean`):**
  - Add `requires`, `ensures`, `decreases`, or inline refinement types on critical pure invariants. Note that `requires`/`ensures` are checked statically by `--verify-native` / `--verify` and are enforced at runtime only when compiled with `--check-contracts`.
  - `--verify-native` enforces `(decreases ...)` on recursive typed functions and proves 61-bit fixnum bounds on `i64` parameters and `fx+`/`fx*` (use arbitrary-precision `int` + `+`/`*` when accumulators are unbounded).
  - Check fast with `build/alien --verify-native`; run full Lean 4 kernel checking with `build/alien --verify`.
  - Report proof scope honestly: distinguish compiler-extracted contracts (`alien-lean` / `--verify`) from hand-written Lean 4 abstract models, and describe `0 sorry` as zero skipped proof steps inside Lean within the stated formal model.
- **Typed Alien-S No-GC Systems Leaves (`--alien-s`, `*-none`) & Bootstrap-Only C Policy:**
  - Write no-GC runtime, driver, bridge, and bare-metal helpers in Typed Alien-S rather than adding new C/C++ files (C is being burned down toward Stage-0 bootstrap `tools/bootstrap/stage0_vm.c` only; see [`docs/alien-s.md`](../../docs/alien-s.md)): use `build/alien --alien-s --target <x86-64-none|aarch64-none|aarch64-apple-none> --out-obj <out.o> --emit-header <out.h> [--header-size-t] [--hidden] [--allow-fp-simd] [--verify-ir]` on native bare-metal targets, or `build/alien --alien-s --target wasm32-none --out-obj <out.o> --emit-header <out.h> [--hidden] [--allow-fp-simd]` on `wasm32-none` (which rejects `--header-size-t` and `--verify-ir`). For ordinary hosted C-ABI `.o` objects calling C function pointers, use `(call-c-fn ...)` under `--lib --caps ffi --out-obj`, and for ordinary freestanding Wasm32 `.o` linking use `--target wasm32 --lib --wasm-embedded --wasm-reloc`.
  - Alien's production GPU stack (`ext/ml/`, `lib/ml/`) compiles 100% Pure-Alien `.aln -> PTX` (`0` `.cu`/`.cuh` runtime files and `0` frozen PTX headers, enforced by `make check-pure-aln-gpu`).
- **Verified Zero-Alloc Wire & Auth Codecs (`lib/*_checked.aln`):**
  - At untrusted network, protocol, media, archive, compression, audio, font, database, or serialization boundaries, reuse Alien's `43` mechanically extracted Lean 4.36.0 checked codecs (listed in Section 6 below, preferring their zero-alloc reusable `-into` scratch entry points) rather than rolling ad-hoc parsers.
  - When authoring a new security-critical wire or auth validator, match the same standard: `--caps none --strict-types`, iterative `O(1)`-stack traversal (Wasm32 `--wasm-no-tail-call` safe), mechanical `alien-lean --typed` extraction (`-- @alien-proof: extracted`), exact error-code and encoder-roundtrip proofs (`0 sorry`, `0` axioms), and a real-production mutant gate.
- **IR & Constant-Time Audits (`--verify-ir`, `alien-ir-verify`):**
  - Pass `--verify-ir` when checking non-ACR compiler/optimizer/backend or hot-loop codegen changes.
  - For cryptographic code, annotate audited functions with `;; ct-check:` docblocks, run `build/alien-ir-verify --ct-check-all --file path/to/crypto.aln`, and confirm a nonzero audited function count in `CT-CHECK SUMMARY` (for example [`examples/crypto_ct_verified.aln`](../../examples/crypto_ct_verified.aln)). Audit hand-emitted leaves on a `-g` ELF via `build/alien-ir-verify --ct-leaf <debug.elf> --leaf <sym> --arch x86-64|aarch64` (see [`docs/cryptography.md`](../../docs/cryptography.md)).
- **Structured Optimization-Bailout Diagnostics (`--opt-notes`, `--fail-on-opt-fallback`):**
  - Pass `--opt-notes` (or `--opt-notes --json`, `--opt-notes-fn <spec>`, `--opt-notes-pass <pass>`) on `-O2` builds to see why any of the 8 `-O2` passes bailed out (`0 B` emitted binary overhead), and annotate hot kernels with `;; @opt-hot` + `--fail-on-opt-fallback` to fail CI closed on regressions (see [`docs/designs/compiler/alien-opt-notes-design.md`](../../docs/designs/compiler/alien-opt-notes-design.md)).
- **Zero-Cost Tracing (`--otel` / `--no-otel`):**
  - Annotate traced functions with `!trace`; compiling with `--no-otel` (the default) erases instrumentation to `0` instructions and `0` bytes (see [`docs/otel.md`](../../docs/otel.md) and [`docs/designs/web/alien-otel-design.md`](../../docs/designs/web/alien-otel-design.md)).
- **Per-Compile Translation Validation (`--verify-compile`):**
  - Pass `--verify-compile` (backed by `build/alien-tv`, `make verify-tv`, and `make test-tv`) to emit and check per-compile Lean 4.36.0 compiler-refinement certificates for x86-64, AArch64, Wasm32, and native `--lib --out-obj` ELF64 `ET_REL` C-ABI objects (see [`docs/translation-validation.md`](../../docs/translation-validation.md)).

---

## 6. Benchmarking, Binary Size & Repo Hygiene

- **Fair, Reproducible Benchmarking:**
  - Measure on a quiet host (`uptime` well below core count), pin single-core runs with `taskset -c <core>`, interleave arms (`A,B / B,A`) after warmup, and verify exact bit-for-bit or quantized checksum parity across every arm.
  - Check `-O1 == -O2 == -O2 --gc-size 65536` parity (byte count, not `64K`) on tricky numeric, GC, or FBIP code.
  - Never overfit a compiler pass to one benchmark or weaken rival baselines; optimize general-purpose passes until Alien ranks `#1` or hits a disassembly- or counter-proven language/hardware ceiling.
  - Triage slow or trailing `-O2` hot paths first with `build/alien --lib-dir lib --file <entry.aln> -O2 --check-only --opt-notes --json --opt-notes-fn <fn>` before manually dumping AIR/disassembly, then select hot targets via `;; @opt-hot` or `--opt-notes-fn` and enforce them with `--fail-on-opt-fallback` in [`tests/tooling/opt_notes_hot_kernels_test.aln`](../../tests/tooling/opt_notes_hot_kernels_test.aln) or the owning package suite.
  - Leverage `-O2` **overlapping-lap vector tails** (`_vt`/`_vtb` on eligible guarded loops across x86-64/AArch64/Wasm32), **alias-guarded cell register promotion** (Mode RO invariant cells unlocking SIMD + Mode RMW loop accumulators writing back once per exit edge over packed typed vectors; see [`docs/designs/compiler/alien-vec-tails-alias-design.md`](../../docs/designs/compiler/alien-vec-tails-alias-design.md)), and **Proof-Safe PGO** (`--pgo-profile <path>`, `--pgo-emit-marks`, `--pgo-anchor`; see [`docs/designs/compiler/alien-pgo-design.md`](../../docs/designs/compiler/alien-pgo-design.md)).
  - Reuse Alien's 43 Lean-verified checked wire, network packet, web, auth, PKI, SSHv2, ELF64, PE32/PE32+, Mach-O, PCAP/PCAPNG, media, archive, compression, audio, font & database codecs (`lib/{wasm,hpack,dns,ws,asn1,quic,tls13,http2,cbor,proto,msgpack,jwt,http1,uri,pem,x509,cose,multipart,ssh,elf,pe,macho,pcap,png,tar,zip,gzip,gif,wav,bmp,webp,zstd,lz4,flac,jpeg,bzip2,xz,ttf,snappy,sqlite,ogg,mp4,net_pkt}_checked.aln`, preferring allocation-free APIs such as `-into` where provided), [`lib/codec_emit.aln`](../../lib/codec_emit.aln) (`make verify-codec`), [`lib/swiss_map.aln`](../../lib/swiss_map.aln), and [`lib/f32_math.aln`](../../lib/f32_math.aln).
- **Binary Size & Performance Ratchets:**
  - Run `make check-perf-guard-quick` (or full `make check-perf-guard` for compiler/runtime/stdlib hot-path changes) before pushing; tighten `budgets.json` via `make check-perf-guard RATCHET=1` when code gets faster or smaller.
  - Keep optional features strictly opt-in; use `--wasm-strip`, `--wasm-compact`, `--wasm-no-eh` (plus `--wasm-minimal-abi --wasm-embedded --wasm-max-pages 1` for 1-page MCU Wasm32), `--lib --out-obj <out.o> --lib-shared-rt` for lean native shared-runtime objects, and `examples/touch/touch_cli.aln build <APP.aln> --target <ios-arm64|ios-sim|android-arm64> --out <dir> --release --aot-only` for native zero-VM AlienTouch release bundles (`--target wasm` without `--aot-only` for Wasm).
- **Repository Conventions (When Contributing to `alienlang/alien`):**
  - Reuse existing [`lib/`](../../lib/) modules before adding new ones; write new developer scripts in executable `.aln` (`#!/usr/bin/env alien-run`).
  - Respect size caps: `lib/**/*.aln <= 2,000` LOC, `src/*.aln` and `tools/**/*.aln <= 3,000` LOC, every function `<= 150` LOC (target `<= 80-100` LOC).
  - Put a concise 1-2 line why/what `;;` docblock directly above every top-level definition (no blank line between docblock and definition; no signature repetition).
  - If editing compiler modules under `src/xa_*.aln`: stay Stage-0 compliant (`def`, `let`/`let*`, `->>`, `cond`, no non-tail self-recursion), run `make assemble` (and `make templates` if runtime routines changed), and verify byte-identical Stage-2 == Stage-3 fixed point.
  - Keep all public files and docs pure open-source, clean ASCII, zero em dashes, and bullet-first (no Markdown tables); verify doc links with `build/alien-run --lib-dir lib tools/scripts/sync-doc-links.aln --check`.

---

## 7. Authoritative Reference Map

- [Beginner Tutorial](../../docs/tutorial.md) | [Language Guide](../../docs/language-guide.md) | [API & Builtins Reference](../../docs/api-reference.md) | [CLI & Tooling](../../docs/cli-and-tooling.md)
- [Typed Alien-S](../../docs/alien-s.md) | [Why Alien Is Fast](../../docs/why-alien-is-fast.md) | [Verification & Security](../../docs/verification-and-security.md) | [Multi-Target & C-ABI](../../docs/multi-target.md) | [Alien-Sci](https://github.com/alienlang/alien-sci)
- [How Alien Is Built](../../docs/how-alien-is-built.md) | [Writing Style Guide](../../docs/writing-style-guide.md) | [Repository Rules (`AGENTS.md`)](../../AGENTS.md)
- **Role Playbooks ([`docs/agents/`](../../docs/agents/README.md)):** [Perf & Budgets](../../docs/agents/perf.md) | [Optimizer TV](../../docs/agents/tv-for-optimizers.md) | [Compiler & Backends](../../docs/agents/compiler.md) | [Verification & Codecs](../../docs/agents/verification.md) | [3-LLM Review & PRs](../../docs/agents/review.md) | [ML & GPU](../../docs/agents/ml-gpu.md) | [Mobile & Wasm32](../../docs/agents/mobile-embedded.md) | [OS, FS, Net & Browser](../../docs/agents/os-systems.md) | [Docs & Visuals](../../docs/agents/docs.md) | [Ops & Automations](../../docs/agents/ops.md)
