<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-lang-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/alien-lang-banner-light.svg">
    <img src="assets/alien-lang-banner-light.svg" alt="Alien Language: Pure Native S-Expression Compiler" width="440">
  </picture>
</p>

# Alien Language Guide

[Docs Index](README.md) · [Why Alien Is Fast](why-alien-is-fast.md) · [Concurrency Guide](concurrency-guide.md) · [API Reference](api-reference.md) · [CLI & Tooling](cli-and-tooling.md) · [Verification & Security](verification-and-security.md) · [Compiler Internals](internals.md)

This guide covers the complete syntax, type system, uniqueness and arena model, module system, hygienic macros, concurrency primitives, and exact runtime semantics of **Alien**. For per-function signatures and capability tags, see the [API & Builtins Reference](api-reference.md). For a comprehensive survey of the compiler, runtime, full-stack, and engineering methodologies behind Alien's performance, see [Why Alien Is Fast](why-alien-is-fast.md).

## Table of Contents

1. [Overview & Core Principles](#overview--core-principles)
   - [Execution & Checking Tradeoff Continuum](#execution--checking-tradeoff-continuum)
2. [Syntax & Reader Rules](#syntax--reader-rules)
   - [Lists & Dotted Pairs](#lists--dotted-pairs)
   - [Vector Literals (`#(...)`)](#vector-literals)
   - [IEEE-754 `f64` Literals](#ieee-754-f64-literals)
   - [Exact `f64` Text Round-Tripping (Ryu & Eisel-Lemire)](#exact-f64-text-round-tripping-ryu--eisel-lemire)
   - [Escaped Symbols (`|...|`)](#escaped-symbols)
   - [One-Reader Parity Across the Toolchain](#one-reader-parity-across-the-toolchain)
   - [Optional Surface Syntax: Alien-H (`.al` and `.aln`)](#optional-surface-syntax-alien-h-al-and-aln)
3. [Definitions, Bindings & Control Flow](#definitions-bindings--control-flow)
   - [Functions, Local Bindings & Pipelines](#functions-local-bindings--pipelines)
   - [Conditionals, Branching & Non-Local Return (`catch-return`)](#conditionals-branching--non-local-return-catch-return)
   - [Static Binding & Well-Formedness Checks](#static-binding--well-formedness-checks)
4. [Data Types, Generics, `struct`, `data`, and `match`](#data-types-generics-struct-data-and-match)
   - [Optional Gradual & Generic Type Hints](#optional-gradual--generic-type-hints)
   - [Exact Numeric Types (`int`, `num`)](#exact-numeric-types-int-num)
   - [Reading Alien Types: TypeScript, Rust & Lean 4 Mental Translation](#reading-alien-types-typescript-rust--lean-4-mental-translation)
   - [Live Rendered Examples (`alien-render`)](#live-rendered-examples-alien-render)
   - [Parameterized Built-In Containers](#parameterized-built-in-containers)
   - [Fixed-Arity Heterogeneous Tuples (`tuple`)](#fixed-arity-heterogeneous-tuples-tuple)
   - [Nullable Types (`(? T)`) & Flow-Sensitive Narrowing](#nullable-types--t--flow-sensitive-narrowing)
   - [Closed Unions (`or`)](#closed-unions-or)
   - [Singleton Symbol Types (`'ok`) & Exhaustive `case`](#singleton-symbol-types-ok--exhaustive-case)
   - [Statically Checked Multiple Values (`values`) & Typed `bind`/`mv-let`](#statically-checked-multiple-values-values--typed-bindmv-let)
   - [Optional Typed `lambda` Parameters & Return Types](#optional-typed-lambda-parameters--return-types)
   - [Explicit Function-Level Type Parameters](#explicit-function-level-type-parameters)
   - [Statically Checked, Effect-Annotated & Effect-Polymorphic Function Types](#statically-checked-effect-annotated--effect-polymorphic-function-types)
   - [Parameterized Futures (`(future T)`)](#parameterized-futures-future-t)
   - [Typed Actors (`(pid M)`)](#typed-actors-pid-m)
   - [Typed Variadic Rest Parameters (`&rest`)](#typed-variadic-rest-parameters-rest)
   - [Effect-Parameterized `struct`, `data` & `type` (`!e`)](#effect-parameterized-struct-data--type-e)
   - [Length-Indexed Vectors (`(vec T N)`)](#length-indexed-vectors-vec-t-n)
   - [Polymorphic Length Parameters (`(f64-vec N)`)](#polymorphic-length-parameters-f64-vec-n)
   - [Lightweight Traits & Constrained Generics (`trait`, `impl`)](#lightweight-traits--constrained-generics-trait-impl)
   - [Multi-Parameter Traits and `:where` Constraints](#multi-parameter-traits-and-where-constraints)
   - [Associated Types and Projections](#associated-types-and-projections)
   - [Typed Structural Records (`record`)](#typed-structural-records-record)
   - [Renderer and Formatter Mapping (`alien-render`, `alien-fmt`)](#renderer-and-formatter-mapping-alien-render-alien-fmt)
   - [Opt-In Strict Typing (`--strict-types`)](#opt-in-strict-typing---strict-types)
   - [Type Aliases (`type`)](#type-aliases-type)
   - [Refinement Type Aliases (`type` with a binder)](#refinement-type-aliases-type-with-a-binder)
   - [Struct and ADT Field Invariants](#struct-and-adt-field-invariants)
   - [Static Struct Encapsulation](#static-struct-encapsulation)
   - [Immutable Records (`struct`)](#immutable-records-struct)
   - [Algebraic Data Types (`data`) & Exhaustive `match`](#algebraic-data-types-data--exhaustive-match)
   - [Record and Type Patterns](#record-and-type-patterns)
   - [Exhaustive Typed `match`](#exhaustive-typed-match)
   - [`if-some`, `when-some`, `if-match`, `when-match`](#if-some-when-some-if-match-when-match)
   - [Non-Generic `struct`/`data` with Generic, Parameterized, or `fn` Fields](#non-generic-structdata-with-generic-parameterized-or-fn-fields)
   - [Nominal `newtype`](#nominal-newtype)
   - [Generic `do-with` Macro](#generic-do-with-macro)
5. [Affine Uniqueness (`!T`) & Scoped Arenas (`with-arena`)](#affine-uniqueness-t--scoped-arenas-with-arena)
   - [Explicit Affine Unique Types (`!T`)](#explicit-affine-unique-types-t)
   - [Scoped Pure Bump Arenas (`with-arena`)](#scoped-pure-bump-arenas-with-arena)
6. [Modules & Imports](#modules--imports)
7. [Effects & Capabilities](#effects--capabilities)
8. [Error Handling Model (Rust/Erlang 3-Layer Split)](#error-handling-model-rusterlang-3-layer-split)
   - [Why Alien Omits Pervasive Unchecked Exceptions](#why-alien-omits-pervasive-unchecked-exceptions)
   - [Layer 1: Pure Safe Container Lookups & `try-parse-lisp`](#layer-1-pure-safe-container-lookups--try-parse-lisp)
   - [Layer 2: First-Class `Option` / `Result` & Hygienic Propagation](#layer-2-first-class-option--result--hygienic-propagation)
   - [Layer 3: Nestable `!try` Fault Boundaries (`xa-try`) & Actor Supervision](#layer-3-nestable-try-fault-boundaries-xa-try--actor-supervision)
9. [Staged Hygienic Macros (`defmacro`)](#staged-hygienic-macros-defmacro)
   - [Macro Syntax & Native Sandbox Execution](#macro-syntax--native-sandbox-execution)
   - [Hygiene & `var#` Auto-Gensym Rules](#hygiene--var-auto-gensym-rules)
   - [Free Names & Template-Time Qualification](#free-names--template-time-qualification)
   - [Runtime Splicing, Name Clashes & Expansion Budgets](#runtime-splicing-name-clashes--expansion-budgets)
   - [Post-Expansion Pruning & Cross-Unit `.xao` Macros](#post-expansion-pruning--cross-unit-xao-macros)
10. [Pure Concurrency & Actors](#pure-concurrency--actors)
    - [Zero-Capability Pure Fork-Join (`par-let`, `pmap-vec`, `pfold`, `par-run`, `future`)](#zero-capability-pure-fork-join-par-let-pmap-vec-pfold-par-run-future)
    - [Zero-Copy Borrowed `pmap`](#zero-copy-borrowed-pmap)
    - [`catch-return` Barrier in Concurrent Tasks](#catch-return-barrier-in-concurrent-tasks)
    - [Actor Message-Passing Primitives (`!actors`)](#actor-message-passing-primitives-actors)
    - [Fault Tolerance & Supervision (`lib/acr_supervisor.aln`)](#fault-tolerance--supervision-libacr_supervisoraln)
    - [Non-Blocking Socket & File I/O under ACR](#non-blocking-socket--file-io-under-acr)
    - [Futures & Closures in Actor Messages](#futures--closures-in-actor-messages)
    - [Opt-In M:N Green Actors (ACR: `--acr`)](#opt-in-mn-green-actors-acr---acr)
11. [Coding Best Practices](#coding-best-practices)
12. [Detailed Runtime & Parity Semantics](#detailed-runtime--parity-semantics)
    - [Embedded Stdlib Everywhere](#embedded-stdlib-everywhere)
    - [Numeric & Vector Semantics](#numeric--vector-semantics)
    - [Equality (`eq` vs `equal`)](#equality-eq-vs-equal)
    - [Tail Calls](#tail-calls)
    - [Canonical `map-keys` Order](#canonical-map-keys-order)

---

## Overview & Core Principles

Alien compiles pure S-expression ASTs directly across 10 targets spanning x86-64, AArch64, and WebAssembly (`wasm32`): standalone, static, zero-libc Linux ELF64 executables by default, relocatable ELF64 / Apple Silicon Mach-O 64 / Win64 COFF64 objects (with C-ABI FFI), final `.wasm` / WASI modules, strict W^X in-process JIT code, and kernel-checked Lean 4 proofs ([Multi-Target Guide](multi-target.md)).

- **Pure S-expression ASTs & 1-token defaults**: Surface forms use short 1-token names (`def`, `def-`, `struct`, `data`, `module`, `import`, `with-arena`, `par-let`, `future`, `recv-match`, `bind`, `map`, `match`, `case`) paired with [12 type-directed polymorphic defaults](api-reference.md#1-1-token-type-directed-polymorphic-operations) (`len`, `at`, `put`, `str`, `sym`, `int`, `cat`, `sub`, `byte`, `get`, `has`, `del`).
- **Strictly immutable**: Alien has no mutable variables, no mutable globals, and no heap write barriers. Persistent collections (32-way HAMT maps, 32-way [`pvec`](api-reference.md#persistent-32-way-vectors-pvec-embedded-stdlib) vectors, flat `#(...)` vectors, packed SIMD vectors, zero-copy slices, and immutable [`bytes-*`](api-reference.md#5-byte-scanners--immutable-binary-operations)) replace mutation, while explicit affine uniqueness (`!T`) and compiler-proven FBIP recover in-place speed safely.
- **Pure by default**: Every `def` and `def-` with no capability annotations is statically pure. Side effects must be declared explicitly and transitively (`!io`, `!fs-ro`, `!fs`, `!net`, `!exec`, `!actors`, `!jit`, `!try`, `!dyn`).
- **Boolean truthiness**: Only `nil` is false; every other value (`t`, `0`, `""`, empty vectors, maps, etc.) is truthy.

### Execution & Checking Tradeoff Continuum

Alien spans the full latency-vs-assurance spectrum in **one language and runtime**, from `--eval-fast` / `--no-typecheck` through default gradual typing and `--strict-types` to `--check-contracts`, `--verify-native`, and Lean 4 proofs, without rewriting code (see [CLI & Tooling](cli-and-tooling.md#execution--checking-tradeoff-continuum) for full `--no-typecheck` and `--strict-types` flag rules):

- **1. Fast scripting / dev loop:**
  - **Mode / Flags:** [`alien-run`](../tools/xa_run.aln) · [`--eval-fast`](cli-and-tooling.md#5-warm-af_unix-compile-daemon---daemon----fast---eval-fast) · [`--jit-aln`](cli-and-tooling.md#execution-flags---run----call----jit-aln) *(optional [`--no-typecheck`](cli-and-tooling.md#--no-typecheck-reference--compatibility))*
  - **Typical Latency:** Warm RPC, in-process JIT, or cached script binary
  - **Checking & Safety:** Optional `--no-typecheck` defers offline static typing; syntax, arity, runtime type/memory guards, `!T` uniqueness & `--caps` stay active
- **2. Warm daemon AOT:**
  - **Mode / Flags:** [`--fast`](cli-and-tooling.md#5-warm-af_unix-compile-daemon---daemon----fast---eval-fast) *(`-O1`/`-O2`, optional [`--no-typecheck`](cli-and-tooling.md#--no-typecheck-reference--compatibility) or [`--strict-types`](cli-and-tooling.md#--strict-types-reference--compatibility))*
  - **Typical Latency:** Warm daemon, no compiler start-up
  - **Checking & Safety:** Full static typing by default (or per-request `--no-typecheck` / `--strict-types`), emitting zero-fork static ELF64
- **3. Default `-O1` AOT:**
  - **Mode / Flags:** `alien --file app.aln`
  - **Typical Latency:** Sub-second cold compile
  - **Checking & Safety:** Full gradual unification typing (`(? T)`, `(tuple ...)`, `(future T)`, `(values ...)`, typed `lambda`/`bind`, effect-polymorphic `(fn ... !e)`, parameterized containers, generic fns/ADTs) + the full AIR optimizer
- **4. Release `-O2` & `--strict-types`:**
  - **Mode / Flags:** `alien --file app.aln -O2 --strict-types`
  - **Typical Latency:** Sub-second cold compile
  - **Checking & Safety:** [`--strict-types`](cli-and-tooling.md#--strict-types-reference--compatibility) requires explicit annotations on all user defs (forbidding implicit/explicit `any` and bare containers); `-O2` adds AST rewrites (CSE, SRA, BCE, inlining), FBIP in-place reuse & known-closure specialization
- **5. Proof-carrying & verified:**
  - **Mode / Flags:** [`--opt`](verification-and-security.md#4-proof-carrying-parallel-e-graph-optimizer---opt--alien-opt) + `--check-contracts` / [`--verify-native`](verification-and-security.md#3-zero-dependency-native-certifying-verifier---verify-native--alien-verify) / [`--verify`](verification-and-security.md#2-mechanized-lean-4-extraction--alien---verify) *(composable with `--strict-types`)*
  - **Typical Latency:** `~4-6 ms` extract + prover
  - **Checking & Safety:** Always statically checked (rejects `--no-typecheck`); E-graph laws + machine-checked Lean 4 proofs

Measured compile and run times live in the auto-updated [benchmark tables](benchmarks.md).

---

## Syntax & Reader Rules

Alien source consists of S-expressions separated by ASCII whitespace (space, tab, `\n`, `\r`). Line comments start with `;` and run to `\n`. Strings are double-quoted `"..."` supporting `\n`, `\t`, `\r`, `\"`, `\\` (any other `\x` unescapes to `x`).

### Lists & Dotted Pairs

Parenthesized lists `(a b c)` form proper lists terminated by `nil`. A **bare, unescaped `.`** in the penultimate position forms a dotted pair `(a . b)` (or an improper list `(a b . c)`).

- **Only a bare unescaped `.` token** is the dotted-pair marker.
- The bar-escaped symbol `|.|` and quoted `'.` are ordinary symbol elements:
  ```lisp
  (parse-lisp "(a . b)")     ; => ((a . b))
  (parse-lisp "(a |.| b)")   ; => ((a |.| b))  -- 3-element proper list
  (format-sexp (list 'a (sym ".") 'b))
  ; => "(a |.| b)"           -- reads back unchanged in every reader
  ```
- Dotted-pair syntax is rejected inside `#(...)` vector literals (`Dotted pair syntax not allowed inside vector literal`). Improper lists can be quoted as data, but cannot supply the argument list of a call or `recv-match` form.

### Vector Literals

`#(...)` constructs a flat immutable vector literal.

- `#(...)`, `'#(...)`, and `(quote #(...))` are equivalent and evaluate to a flat vector in every pipeline (AOT, `--jit-aln`, `xa-jit-sandbox`, `--eval-fast`, and daemon compiles).
- Elements are quoted data, never evaluated: `#(a (+ 1 2) 'b)` holds the symbol `a`, the list `(+ 1 2)`, and the list `(quote b)` in every backend (x86-64, AArch64) and `alien-eval`. Build a vector from evaluated expressions with `(vec e1 e2 ...)` or quasiquote (`` `#(a ,x) ``).
- Code passed as data (for example, the output of [`parse-lisp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)) carries vector literals as real vectors and is normalized to the same `(__xa_vec_lit ...)` form that the file reader produces.
- Vector literals of any width are supported, on every heap size (`--gc-size 65536` included): a literal wider than 2,048 elements is built in place at startup instead of being staged in the init frame.

```lisp
(def demo-vec ()
  (let ((v #(10 20 30)))
    (list (len v) (at v 1) (equal v '#(10 20 30)))))
; => (3 20 t)
```

### IEEE-754 `f64` Literals

An atom token is parsed as an IEEE-754 binary64 (`f64`) literal **if and only if** the entire token matches:

```text
[+-]? DIGITS ( "." DIGITS )? ( [eE] [+-]? DIGITS )?
```

**and** contains at least a fractional part (`.` followed by digits) or an exponent (`e`/`E` followed by optional sign and digits). Digits are required on **both** sides of `.`. Values are correctly rounded (nearest, ties to even); literals with hundreds of digits are supported.

- **`1.5`, `-0.5`, `+1.25`, `1e5`, `2E-3`, `1.0e+22`, `-0.0`:**
  - **Parsed as:** `f64` literal
  - **Notes:** Constant built once at startup, statically typed `f64`
- **`12`, `-7`, `0`:**
  - **Parsed as:** Exact integer
  - **Notes:** Arbitrary precision
- **`+7`:**
  - **Parsed as:** Symbol `+7`
  - **Notes:** Leading `+` without `.` or `e`/`E` stays a symbol
- **`1.`, `.5`, `-.5`, `1e`, `e5`, `1e+`, `1.5e`, `1.e5`, `1.2.3`, `1/2`, `0x1f`, `a.b`, `.`, `..`, `-`, `+`:**
  - **Parsed as:** Symbol
  - **Notes:** Does not match the `f64` literal grammar
- **`|1.5|`:**
  - **Parsed as:** Symbol `1.5`
  - **Notes:** Use bar-escaping for a symbol whose name looks like a float

Key rules for `f64` literals:

- **Typing & data**: In code, a float literal is built once at startup and statically typed `f64` (so `(f64+ 1.5 x)` and `(+ 1.5 x)` with `x : f64` take the unboxed native `f64` path just like a typed variable). Inside quoted data `'...` and vector literals `#(...)`, it is an `f64` element. `match` patterns compare float literals with `equal`. `(f64 "1.5")` also builds an `f64` from a string.
- **Printing float-like symbols**: [`format-sexp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) prints any symbol whose name matches the float literal grammar as `|name|`.
- **No `case` float keys**: Using a float literal as a `case` key (alone or inside a key list) is a **compile error** (`Float literal not allowed as a case key ...`; `alien-eval` raises the same message when it reaches the `case`). Because `eq`/`equal` on floats has edge cases (`0.0 = -0.0`, `NaN != NaN`), compare floats with `f64=` in an `if` or `cond`.
- **Tooling behavior**:
  - `alien-opt` never rewrites `f64` expressions (all arithmetic laws require a proven integer/fixnum operand and constant folding only folds integers), preserves `0.0` vs `-0.0` as distinct, and prints float literals back as literals.
  - `alien-lean` fails closed: a float literal anywhere in a program is a parse error (`not modelled`), and the Lean [`aPrint`](../tools/lean/xa_lean_prelude.aln#L2479) model bars float-like symbols identically to the runtime.
  - `alien-render` preserves float literals verbatim in `alien-h` and `compact`, and emits plain host float literals in Python/JS/TS/Rust/Go/Erlang/C++20/Swift/Kotlin.

### Exact `f64` Text Round-Tripping (Ryu & Eisel-Lemire)

[`f64->str`](api-reference.md#native-scalar-f64--256-bit-avx2fma3-f64-vec-32), `str`, `print`, and `format-sexp` print the **shortest decimal** that parses back to the exact same IEEE-754 double (for example `0.1234567891`, `0.30000000000000004`, `5.0e-324`, `1.7976931348623157e+308`), so `(f64= x (f64 (f64->str x)))` holds for every finite `x`.

- **Formatting style**:
  - Positional with at least one fractional digit (`123.5`, `100.0`, `0.0001`) when `1e-4 <= |x| < 1e15`.
  - Scientific `d.ddde+X` / `d.ddde-X` (`1.0e+22`, `1.234e-5`) outside that range.
  - Special values: `-0.0` prints `-0.0`, NaN prints `nan`, infinities print `inf` and `-inf`.
  - `(parse-lisp (format-sexp x))` returns a bit-identical `f64` for every finite `x`. There are no reader literals for `inf`, `-inf`, or `nan` (they print as those names and read back as symbols); construct them with `(f64 "inf")`, `(f64 "-inf")`, and `(f64 "nan")`.
- **Printer implementation ([`rt_ryu`](../src/xa_air_rt_w1_num.aln#L876))**: Native, allocation-free implementation of Ulf Adams' Ryu using 64×64→128-bit multiplications against 125-bit `5^k` tables rebuilt per use from 26-spaced base entries plus 2-bit corrections. Bounded work, zero bignums (`(f64->str 1.5)` needs ~1 KB of sandbox memory), and identical across `-O1`, `-O2`, GC64K, JIT, sandbox, and `alien-eval`.
- **Parser implementation (`(f64 "...")`)**: Correctly rounded (nearest, ties to even) across three tiers:
  1. Native fast path ([`rt_f64_parse_fast_raw`](../src/xa_air_rt_w1_num.aln#L1244)) for plain spellings of at most 32 bytes with at most 19 significant digits and an exponent of at most 4 digits: one exact rounding when the mantissa is at most `2^53` and `|exponent| <= 22`, otherwise the Eisel-Lemire core ([`rt_el_core`](../src/xa_air_rt_w1_num.aln#L1115), sharing the `5^k` tables).
  2. Full native scanner ([`rt_w1n_f64_parse_general`](../src/xa_air_rt_w1_num.aln#L1325)) for every other spelling (leading whitespace, ignored trailing text, `nan`/`inf`, longer inputs, more than 19 significant digits kept as a sticky tail): the same exact rounding for `<= 15` digits and `|exponent| <= 22`, else Eisel-Lemire.
  3. Exact big-integer fallback ([`rt_f64_parse_exact`](../src/xa_air_rt_w1_num.aln#L1207)) only for rare undecided cases (within 16 units of a 128-bit rounding boundary, exact halfway ties, subnormal results, or a sticky tail that changes the Eisel-Lemire result).

- **Malformed signs & negative zero**: A sign with no digits (`"-"`, `"-x"`, `"-.e5"`) is malformed input and parses as `0.0`. `"-0"`, `"-0.0"`, and `"-1e-400"` parse as `-0.0`.

### Escaped Symbols

Symbols are interned with **ASCII-only case folding** (e.g., `Foo` and `foo` are the same symbol; `|A b|` becomes `a b`).

- **Reading `|...|`**: When `|` appears at the **start** of a token, the reader parses `|...|` as `(sym "...")` using the same escape sequences as string literals (`\n`, `\t`, `\r`, `\"`, `\\`, and `\|`; any other `\x` yields `x`). An unclosed bar raises `Unterminated |symbol|`.
- **Mid-token `|`**: A `|` in the *middle* of a token is an ordinary character (`a|b` reads as the symbol `a|b`, which prints back as `|a\|b|`).
- **Printing & round-tripping**: A symbol prints as its plain name unless that name would not read back as the same symbol, in which case it prints as `|name|` with only `|` and `\` escaped (`\|`, `\\`; every other byte, including newlines, stays raw). Bars are added for:
  - the empty name (`||`),
  - the symbol named `nil` (`|nil|`, distinguishing the symbol from the value `nil`),
  - `.` (`|.|`),
  - names starting with `#`,
  - integer-like names (`|12|`, `|-3|`) and float-like names (`|1.5|`), whereas `-`, `+5`, and `a.b` stay plain,
  - names containing whitespace or any of `( ) ; ' " ` , | \`.
- **`str` vs `format-sexp`**: `(str 'sym)` on a bare symbol returns its raw, unescaped name. Escaping applies to `format-sexp`, `print`, and symbols nested inside compound values (Lean model: [`aPrint`](../tools/lean/xa_lean_prelude.aln#L2479) / [`aSymRepr`](../tools/lean/xa_lean_prelude.aln#L2462)).

### One-Reader Parity Across the Toolchain

Every reader in the Alien ecosystem implements the exact same lexical and grammar rules (`|...|` symbols, bare-`.` dotted pairs, `#(...)` vectors, `f64` literals, and `->>` expansion):

- Native [`rt_parse_lisp`](../src/xa_air_rt_w1_sys_gc_b.aln#L2243) (compiler source files and `--aln-file-arg`)
- Embedded stdlib [`parse-lisp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) (runtime `parse-lisp` builtin)
- `alien-eval` (reference interpreter)
- `alien-opt` (E-graph optimizer)
- `alien-render` (code-review & compact renderer)
- `alien-fmt` (source formatter)
- `alien-verify` (native certifying formal verifier)
- `alien-link` (incremental XAO linker & CLI pre-scanner)
- `alien-lean` (agrees on all constructs except float literals, which fail closed as unmodeled)
- `alien-surface` ([`lib/surface/sexpr.aln`](../lib/surface/sexpr.aln), Alien-H bidirectional `.al` <-> `.aln` transpiler)

### Optional Surface Syntax: Alien-H (`.al` and `.aln`)

Canonical S-expressions (`.aln`) remain Alien's primary syntax. If you prefer curly braces, infix expressions, and Rust/Swift-style blocks while authoring or reviewing code, **Alien-H** (for humans, `.al`) provides an optional, 100% Pure-Alien bidirectional surface syntax ([`lib/surface/`](../lib/surface/), [`tools/xa_surface.aln`](../tools/xa_surface.aln), [design spec](designs/compiler/alien-surface-syntax-design.md)) with zero edits to `src/` and zero extra syscalls or allocations on `.aln` compile paths.

- **Lossless round-trip:** Every `.aln` program converts to `.al` and back with exact AST equivalence (`--verify`).
  - Hyphenated identifiers use backticks in `.al` (for example `` `format-cents` ``, `` `i64-vec` ``).
  - Doc comments and pragmas round-trip (`;;;;` <-> `//!;`, `;;;` <-> `//!`, `;;` <-> `///`).
  - Macros or special forms without dedicated `.al` sugar (such as `recv-match`) fall back cleanly to verbatim `sexp("...")`, preserving bit-exact round-trips.
- **Side-by-side example:**

  Canonical `.aln`:

  ```lisp
  (def clamp-spend ((spend i64) (cap i64)) -> i64
    (requires (>= cap 0))
    (ensures (and (>= result 0) (<= result cap)))
    (cond ((< spend 0) 0)
          ((> spend cap) cap)
          (t spend)))
  ```

  Equivalent Alien-H `.al` (output of `build/alien-surface from-aln --verify`):

  ```rust
  pub fn `clamp-spend`(spend: i64, cap: i64) -> i64 {
    requires(cap >= 0);
    ensures(result >= 0 && result <= cap);
    cond {
      spend < 0 => 0,
      spend > cap => cap,
      t => spend,
    }
  }
  ```

- **CLI & `ALMAP1` source-map workflow:**
  - Build once: `make build/alien-surface` (tests: `make test-surface`).
  - Convert `.aln` -> `.al` with round-trip verification: `build/alien-surface from-aln app.aln --verify --out app.al`
  - Convert `.al` -> `.aln` with an `ALMAP1` source map: `build/alien-surface to-aln app.al --out app.aln --sourcemap app.al.map`
  - Validate `.al` syntax or remap compiler diagnostics piped on stdin back to `.al` line/column spans: `build/alien-surface check app.al` and `build/alien --file app.aln --check-only 2>&1 | build/alien-surface map-errors --map app.al.map`
  - Integrated Linux `.al` hook (runs via sibling `build/alien-surface` with source-mapped compile errors; standalone `build/alien-surface` works identically on Linux and macOS): `build/alien --file app.al --run main`, `build/alien --file app.al --bin app`, `build/alien --file app.al --check-only`
- **Browser / Wasm32 embedding:** The pure [`lib/surface/alien_h.aln`](../lib/surface/alien_h.aln) facade targets `--target wasm32 --caps none`, while [`lib/surface/alien_h_wasm.aln`](../lib/surface/alien_h_wasm.aln) targets `--target wasm32-web` and exports four C-ABI functions (`alien_h_to_aln`, `alien_h_to_aln_with_map`, `alien_h_from_aln`, and `alien_h_map_errors`) verified in [`tests/surface/test_wasm32.aln`](../tests/surface/test_wasm32.aln), powering the live `S-expr (.aln)` / `Alien-H (.al)` syntax toggle in the [Live Browser Playground](https://alienlang.github.io/alien/playground/).

---

## Definitions, Bindings & Control Flow

### Functions, Local Bindings & Pipelines

- **`(def name (params...) [-> ret] [!caps...] [contracts...] body...)`:** Top-level public function (pure by default). Direct calls of one with `f64` parameters or an `f64` return pass raw `f64` values through a dual entry, while external and first-class calls keep its guarded boxed entry ([AIR §7.2](air.md#72-entries-and-representations)).
- **`(def- name (params...) [-> ret] [!caps...] [contracts...] body...)`:** Module-private / internal helper function; enables closed-world guard elision and the unboxed `f64` internal calling convention, plus inter-procedural BCE in `-O2`.
- **`(let ((x e1) (y e2)) body...)`:** Parallel lexical bindings; duplicate names in one `let` are a compile error.
- **`(let* ((x e1) (y e2)) body...)`:** Sequential lexical bindings; rebinding an earlier name in `let*` is legal.
- **`(bind (a b ...) producer body...)`:** Destructure multiple return values produced by `(values v1 v2 ...)`; binders may be bare `a` or typed `(a T)`.
- **`(values v1 v2 ...)`:** Return multiple values (statically checked via `-> (values T1 T2 ...)`, passed in result registers, overflowing into the thread context).
- **`(lambda (params...) [-> RetType] body...)`:** First-class lexical closure; parameters may be bare `x` or typed `(x T)`, with optional `-> RetType`.
- **`(progn e1 e2 ...)`:** Evaluate expressions in sequence and return the last value.
- **`(->> x form1 form2 ...)`:** Tail-preserving hygienic thread-last pipeline (inserts the running value as the last argument of each step).
- **`(map k1 v1 ...)`:** Construct an immutable 32-way HAMT map (`(map)` for empty).

```lisp
(def- stats ((m map) (key str))
  (let (((v vec) (get m key)))
    (values (len m) (at v 0) (at v 1))))

(def summary ((m map))
  (bind (cnt id sq) (stats m "agent-42")
    (->> (list cnt id sq)
         (reverse))))
```

### Conditionals, Branching & Non-Local Return (`catch-return`)

- **`(if test then [else])`**: Evaluates `then` if `test` is non-`nil`, otherwise `else` (or `nil` if omitted). Drives flow-sensitive type narrowing (e.g., `symbolp`/`stringp` checks) and bounds-check elimination (BCE).
- **`(cond (test1 body1...) ... (t default...))`**: Multi-branch conditional evaluated top to bottom. A clause without a body returns its test value, and falling through every clause returns `nil`.
  - **Catch-alls**: `t`, `else`, and `otherwise` are interchangeable catch-all tests. `t` is a catch-all unless a local named `t` is in scope, and `else`/`otherwise` unless bound as a local or a function; a bound name is tested like any other expression. This holds in every backend and `alien-eval` (the `alien-verify` and `alien-lean` subsets accept only an unbound `t` catch-all).
  - **Typed exhaustiveness**:
    - Under a declared return type, a `cond` that reaches a catch-all, or a test on a local whose static type can never be `nil` (such as a shadowed `t` typed `i64`, or a `(? T)` local already narrowed by `(null x)`), has no implicit `nil` fallthrough.
    - A `bool`, `list`, untyped, or unnarrowed `(? T)` final test keeps the fallthrough, which must fit the declared type. Clauses after a never-`nil` local test are still compiled and typechecked, and a test-only clause must fit the declared type with its truthy (non-`nil`) test value.
- **`(and e1 e2 ...)` / `(or e1 e2 ...)`**: Short-circuiting logical connectives returning the deciding value.
- **`(case expr (key1 body1...) ((k2 k3) body2...) (else default...))`**: Multi-way dispatch compiled to **O(1) jump tables** for integers and 3-byte symbols. Keys may be integers, symbols, strings, or lists of keys. Float literals are forbidden as `case` keys (compile error), and duplicate keys or multiple `else` clauses are compile errors.
- **`(catch-return body...)` & `(return-val expr)`**: Structured early exit from an enclosing `catch-return` block.
  - `return-val` unwinds to the dynamically nearest `catch-return` (one in a caller included), so a `catch-return` is typed `any`, and the value its body or a `return-val` hands over must not owe an obligation, such as a function taking a refined newtype (a static error, as at an `any` parameter).
  - Maximum nesting depth is **1,709** levels.
  - Concurrent task bodies (`pmap`, `pmap-vec`, `pfold`, `par-let`, `future`) install a task barrier: calling `return-val` inside a task body cannot escape to an outer `catch-return` and raises `return-val outside catch-return` in every mode. See [`catch-return` Barrier in Concurrent Tasks](#catch-return-barrier-in-concurrent-tasks).
- **`(unwind-protect protected cleanup...)` & `(defer cleanup...)`**: Deterministic lexical LIFO cleanup across normal return, early `return-val` (lexical and cross-function on native targets, `alien-air-eval`, and `alien-eval`), and runtime trap unwinding toward enclosing `unwind-protect`/`defer`, `xa-try`, or `--lib` `export-c :on-error` boundaries without an external C trampoline.
  - `(unwind-protect protected cleanup1 cleanup2 ...)` evaluates `protected` preserving its exact static type `T` (including multi-value `(values T1 T2 ...)` results across normal exit and `return-val`), executes `cleanup...` unconditionally on every exit, preserves GC roots for all return values across cleanup, and re-raises traps after cleanup completes. If a cleanup handler itself traps, the outer handler is already restored so it unwinds cleanly to the next enclosing handler without double-running or looping.
  - `(defer cleanup1 cleanup2 ...)` is block-scoped sugar inside any lexical body sequence (`def`, `def-`, `defun`, `defun-local`, `lambda`, `let`, `let*`, `mv-let`, `bind`, `progn`, `with-arena`, `catch-return`, `cond`/`case`/`match`/`recv-match` arms, top-level script sequences, and macros expanding into them): sequential and tail-nested `defer`s lower linearly (`O(N)` captures, closures, and code size) onto a single scope-local defer cell drained in strict LIFO order, running only cleanups whose `(defer ...)` was reached and running all remaining cleanups even if an earlier cleanup traps. Defining a function or macro (`def`, `def-`, `defun`, `defun-local`, `defmacro`) named `defer` or `unwind-protect` is rejected at compile time (local variable bindings named `defer` remain valid).
  - Requires only `caps(protected) U caps(cleanup...)` (no `!try` capability required; pure and `!ffi` `--lib` functions work under `--caps=none` or `--caps=ffi`). Bare `return-val` escaping a cleanup clause (including from evaluated optional record-pattern defaults) is rejected at compile time, and a runtime catch barrier blocks indirect `return-val` from helpers called by cleanup on all exit paths (normal, `return-val`, and trap), while a local `catch-return` inside cleanup remains usable. In bare native execution (outside any enclosing `catch-return`, `xa-try`, or `xa-jit-sandbox`, including a cleanup handler with no enclosing catch frame), recursive `unwind-protect`/`defer` nesting depth is bounded only by the OS stack; inside an enclosing `catch-return`, `xa-try`, or `xa-jit-sandbox`, active nested scopes share the TC catch-stack and barrier budget (1,709 primary catch-stack entries plus 94 barrier-spill entries, up to 1,803 total records; flat/tail-coalesced `defer`s within one lexical scope consume only 1 entry regardless of count). In `alien-eval`, flat sequential `defer`s within one lexical scope use a single cleanup cell (unbounded count), while recursively nested `unwind-protect`/`defer` scopes share the host interpreter's catch-stack budget (~850 nested levels). Inside `xa-jit-sandbox` / sandboxed execution (`TC[320]` = 1 or 2), normal and `return-val` cleanups run while all traps (resource, capability, and user/runtime errors) unwind directly to `rt_sb_catch` without running cleanups; `--freestanding` rejects `defer`/`unwind-protect` fail-closed.
  - Zero overhead (`+0 B`) on standard standalone, library, and `--acr` builds that do not use `defer` or `unwind-protect` (`rt_b_unwind_protect` and `rt_b_defer_*` shake out completely when unreferenced).

### Static Binding & Well-Formedness Checks

The compiler enforces the following checks statically across every compilation mode (AOT, `--jit-aln`, `xa-jit-sandbox` returning `#(err ...)`, and `--eval-fast`), matching the diagnostics of `alien-eval`:

- **Duplicate parameters**: Duplicate parameter names in `def`, `def-`, or `lambda` (typed or untyped) are compile errors (`Duplicate parameter x in f`).
- **Duplicate bindings**: Duplicate variables in `bind` or within a single `let` are compile errors (`Duplicate binding a in let`). Sequential rebinding in `let*` remains valid.
- **Duplicate `case` keys**: Duplicate keys across clauses or inside key lists (numbers, symbols, strings) are compile errors (`Duplicate case key 1`).
- **Reserved prefixes**:
  - User programs may **not** define `xa-std-*` names (reserved for the embedded stdlib) unless compiling the compiler itself with the complete stdlib.
  - User `def` names starting with `__xam_*` are rejected (reserved for macro expansion).
  - Macro-generated `__mg_<id>_<name>` symbols are reserved (see [Hygiene & `var#` Auto-Gensym Rules](#hygiene--var-auto-gensym-rules)).
- **Malformed special forms**: Malformed shapes such as `(if)`, `(if a)`, `(let)`, `(let ((x 1)))`, `(let ((x 1 2)) x)`, `(quote 1 2)`, `(lambda (x))`, `(cond ())`, `(case ...)` with two `else` clauses, `(bind (a b) e)` without a body, `(match)`, and improper argument lists are compile errors on every path.
- **Malformed parameter, binder and field specs**: `((x))`, `((x i64 . 3))`, `((x i64 pred extra))`, typed `let` binders such as `((x) init)` and field specs with extra elements fail with the same diagnostic whether or not the program uses `module`, `defmacro` or `(type ...)` aliases, in whole-program, XAO (`alien-link`, `--xao-cache`) and `alien-eval` builds: module, macro-prelude and alias expansion keep malformed shapes verbatim for the checks that follow them.

---

## Data Types, Generics, `struct`, `data`, and `match`

### Optional Gradual & Generic Type Hints

Type annotations are optional on `def`/`def-` parameters and return types (`-> T`), `let`/`let*` bindings, `bind`/`mv-let` binders, `lambda` parameters and return types, `struct` fields, and `data` constructor fields. Unannotated positions default to `any` in standard gradual mode, or become compile errors when opt-in `--strict-types` is enabled.

- **Scalars & atoms:** `i64` (alias `fixnum`), `int` (exact, arbitrary precision), `num` (alias `number`, any number), `f64`, `bool`, `str`, `sym`, `pid`, `any`
- **Nullable & closed union types:** `(? T)` (`T | nil`; nested `(? (? T))` collapses to `(? T)`), `(or T1 T2 ...)` (closed union of alternative types)
- **Persistent / boxed collections (bare & parameterized):** `vec` / `(vec T)`, `list` / `(list T)`, `pvec` / `(pvec T)`, `map` / `(map K V)`, `pair` / `(pair A B)`, `slice`
- **Typed structural records:** `(record (:k T) (:k :opt T) [&open [r]])`, unique `(!record ...)` (backed by persistent HAMT maps with static field typing and boundary guards)
- **Fixed-arity heterogeneous tuples:** `(tuple T1 T2 ...)` (erased to `vec` with runtime length-`N` guard)
- **Multiple return values:** `(values T1 T2 ...)` (return-type position; 1-arg `(values T)` unifies with `T`)
- **Parameterized futures & typed actors:** `future` (gradual), `(future T)`, `pid` (gradual), `(pid M)`
- **Packed SIMD vectors:** [`i64-vec`](api-reference.md#packed-i64-vec-7), [`f64-vec`](api-reference.md#native-scalar-f64--256-bit-avx2fma3-f64-vec-32), [`f32-vec`](api-reference.md#packed-8-wide-avx2-f32-vec-10), [`i32-vec`](api-reference.md#packed-8-wide-avx2-i32-vec-9), [`u8-vec`](api-reference.md#packed-32-wide-avx2-u8-vec-21)
- **Length-indexed vectors:** `(vec T N)`, `(f64-vec N)`, `(i64-vec N)`, `(f32-vec N)`, `(i32-vec N)`, `(u8-vec N)` (statically known element count `N`)
- **Effect-parameterized declarations:** `(struct (Name tp ... !e) ...)`, `(data (Name tp ... !e) ...)`, `(type (Name tp ... !e) Target)`, applied as `(Name arg ... !io)`
- **Traits & constrained generics:** `(trait (Name a ...) [:super ...] [(:type Assoc ...)] ...)`, `(impl (Name T1 ...) ...)`, `(impl ((a Trait) ...) (Name P1 ...) ...)`, constrained headers `(def (f (a Trait) ... [:where (Convert a b) (= (Elem c) i64)]) ...)`
- **Affine unique handles:** `!vec`, `(!vec T)`, `!map`, `(!map K V)`, `(!record ...)`, `!i64-vec`, `!f64-vec`, `!f32-vec`, `!i32-vec`, `!u8-vec`
- **Function types (gradual, pure, concrete, effect-poly):** `fn` (gradual), `(fn (A ...) R)` (2-argument, gradual effect), `(fn (A ...) R ())` / `(fn (A ...) R !pure)` (pure), `(fn (A ...) R !io)` / `(fn (A ...) R (!io !fs))` (concrete cap bound), `(fn (A ...) R !e)` (effect-polymorphic)
- **User-defined, generic & alias types:** Any `struct`/`data` name (including parametric `(Option a)`, `(Result ok err)`, `(Box a)`), nominal `(newtype ...)`, and `(type ...)` aliases

Parameters and return types may also carry **inline refinements** `(x i64 (> x 0)) -> (i64 (>= result 0))` alongside block contract clauses (`requires`, `ensures`, `decreases`).

Unlike unit tests that check individual example inputs, verified contracts mathematically guarantee an invariant holds for **all valid inputs** (verified in Lean 4 via `alien --verify` or natively via `alien --verify-native`) with zero runtime overhead unless `--check-contracts` is enabled. See [Verification & Security](verification-and-security.md#why-formal-verification-and-why-lean-4) for why this matters and how it works.

**Execution & checking tradeoff continuum**: Static type checking runs on every compilation by default. Dial it down with `--no-typecheck` for exploratory scripting (keeping runtime type guards intact), or dial it up with `--strict-types` to forbid implicit or explicit `any` and unparameterized containers across all user definitions.

See [CLI & Tooling](cli-and-tooling.md#execution--checking-tradeoff-continuum) for the full continuum (`alien-run`, `--eval-fast`, `--jit-aln`, `--fast`, `--no-typecheck`, `-O1`/`-O2`, `--strict-types`, `--check-contracts`, `--verify-native`, and `--verify`).

### Exact Numeric Types (`int`, `num`)

Alien has three integer-or-number annotations. They share one runtime representation and differ only in which values they admit:

- **`i64` (alias `fixnum`):**
  - **Admits:** exact integers in `-1152921504606846976 .. 1152921504606846975`
  - **Rejects:** exact integers outside that range, `f64`, non-numbers
- **`int`:**
  - **Admits:** every exact integer: a fixnum **and** an arbitrary-precision BigInt
  - **Rejects:** `f64`, non-numbers
- **`num`:**
  - **Admits:** every number: fixnum, BigInt, or `f64`
  - **Rejects:** non-numbers

```lisp
(def fact ((n int)) -> int
  (if (<= n 1) 1 (* n (fact (- n 1)))))

(def double-num ((x num)) -> num
  (if (f64p x) (* x 2.0) (* x 2)))

(def total ((xs (list int))) -> int (apply + xs))
```

- **Guards are enforced, not inferred away**: all three checks run unconditionally at run time on both native targets and in `alien-eval`. `i64` tests the 61-bit fixnum range, `int` tests exact integerhood (the [`numberp`](api-reference.md#predicates--equality) builtin, which is `nil` for an `f64`), and `num` tests `numberp` or [`f64p`](api-reference.md#predicates--equality). Only closed-world `def-` guard elision may drop one, and only when every call site provably satisfies it.
- **`int` is exact, not machine-sized**:
  - Alien integer arithmetic promotes to BigInt on overflow instead of wrapping or trapping, so `(fact 30)` produces the exact value and `-> int` accepts it. The same function annotated `-> i64` raises `i64 overflow: value is outside the 61-bit i64 range ...` on the first result that leaves fixnum range.
  - Annotate `i64` when the 61-bit bound is a wanted invariant (indices, lengths, counters, anything feeding `fx*` operations), and `int` when the value is a mathematical integer that may grow.
- **`num` is the join of exact and floating point**:
  - `num` accepts either an exact integer or an IEEE-754 `f64` with zero implicit conversion.
  - Arithmetic/comparisons require all-exact or all-`f64` operands, so helpers narrow first (`f64p` vs `numberp`/`integerp`, both branches narrowing: `(if (f64p x) (* x 2.0) (* x 2))`). `(? num)` and `(or num str)` narrow the same way.
- **Valid in every type position**: `def`/`def-`/`defun` parameters and `-> T` returns, typed `lambda` parameters and returns, typed `let`/`let*`/`bind`/`mv-let` binders, `struct` fields, `data` variant fields, `(? int)`, closed unions `(or int str)`, containers `(list int)` / `(vec num)` / `(map str int)` / `(pvec int)`, function types `(fn (int) num)`, `(tuple int num)`, `(values int num)`, `(type ...)` aliases, typed `&rest`, and `impl` targets such as `(impl (Ord int) ...)`.
- **Dispatch picks the most specific impl**: with `(impl (Ord i64) ...)`, `(impl (Ord int) ...)` and `(impl (Ord num) ...)` all in scope, a fixnum selects the `i64` impl, a BigInt the `int` impl, and an `f64` the `num` impl. Dropping a narrower impl widens dispatch to the next one that admits the value, and a value no impl admits is rejected exactly like any other missing `impl`.
- **`int` vs `i64` compatibility**:
  - `int` is the arbitrary-precision exact integer and `i64` (alias `fixnum`) is the signed 61-bit tagged fixnum; widening `i64 -> int` is free (`int` accepts all fixnums plus BigInts; write `i64`/`fixnum` where the 61-bit bound is required).
  - Integer literals outside signed 64-bit `[-9223372036854775808, 9223372036854775807]` infer only `int` (dispatching to `(impl (... int) ...)` and rejecting `i64`). Narrowing `int -> i64` requires [`fixnump`](api-reference.md#predicates--equality) (`(if (fixnump x) (fx+ x 1) 0)`).
- **`fixnump` narrows `int` and `num` to `i64`**: `(fixnump x)` is `t` exactly when `x` is an exact integer inside `-1152921504606846976 .. 1152921504606846975`, and `nil` for a wider BigInt, an `f64` and every non-number. In the true branch of a `fixnump` test the compiler, `alien-eval`, `alien-verify` and `alien-lean` all narrow an `int` or `num` value to `i64`, which is what makes the `fx` operators available on it. The false branch, an unrelated boolean guard and a shadowed `fixnump` narrow nothing.
- **Shadowing `num` and `number`**:
  - Both are builtin type names, and an explicit user declaration may shadow either cleanly: `(type Num i64)`, `(struct Num ...)`, `(data Num ...)` and `(trait (Num a) ...)` all take the name, and from that point the annotation `num` means the declaration.
  - Neither name may be a trait or generic type PARAMETER, where it would silently capture the builtin: `(trait (Ord num) ...)`, `(def (pick (num Ord)) ...)` and `(impl ((num Show)) ...)` are rejected. A declaration inside a `(module ...)` takes the module-qualified identity as usual.

### Reading Alien Types: TypeScript, Rust & Lean 4 Mental Translation

If you are coming from TypeScript, Rust, or another mainstream typed language, Alien's type syntax follows one uniform rule: **generic type and effect parameters attach directly to the declared name as `(Name tp1 tp2 ... !e)`**, while value parameters (for `def`/`def-`) or fields (for `struct`/`data`) come immediately after.

For example, `(def (swap a b) ((p (pair a b))) -> (pair b a) ...)` is `swap<A, B>(p: [A, B])`, not a two-argument untyped function. Likewise, `(def (option-map a b !e) ...)` declares two type parameters `a`, `b` and one effect variable `!e`.

Use this table as a mental translation (run `build/alien --file app.aln --render ts` or `--render rust` on any Alien file to view it in familiar syntax live):

- **`int`, `num`:**
  - **TypeScript Equivalent (`--render ts`):** `bigint`, `(bigint | number)`
  - **Rust Equivalent (`--render rust`):** `AlienInt` (`i128` alias), `AlienNum` (integer-or-`f64` enum)
  - **Lean 4 Model (`--lean` / `--verify`):** Exact `Int`-valued `AVal`; `num` admits the float case
- **`(vec T)`, `(list T)`, `(pvec T)`:**
  - **TypeScript Equivalent (`--render ts`):** `readonly T[]`
  - **Rust Equivalent (`--render rust`):** `Vec<T>`
  - **Lean 4 Model (`--lean` / `--verify`):** `List AVal` / `AVal` (`pvec` guarded)
- **`(map K V)`, `(pair A B)`:**
  - **TypeScript Equivalent (`--render ts`):** `ReadonlyMap<K, V>`, `[A, B]`
  - **Rust Equivalent (`--render rust`):** `HashMap<K, V>`, `(A, B)`
  - **Lean 4 Model (`--lean` / `--verify`):** Pure finite map / pair in `AVal`
- **`(? T)`:**
  - **TypeScript Equivalent (`--render ts`):** `T | null` (flow-narrowed in `if`/`cond`/`and`/`or`)
  - **Rust Equivalent (`--render rust`):** `Option<T>` (extract with `if let Some(value) = s`)
  - **Lean 4 Model (`--lean` / `--verify`):** Nullable `AVal` (`nil` or guarded `T`)
- **`(or T1 T2 ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `T1 | T2 | ...`
  - **Rust Equivalent (`--render rust`):** `AlienVal<(T1, T2, ...)>`
  - **Lean 4 Model (`--lean` / `--verify`):** Guarded `AVal` disjunction across alternatives
- **`(tuple T1 T2 ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `[T1, T2, ...]`
  - **Rust Equivalent (`--render rust`):** `(T1, T2, ...)` (erased to `vec` of len `N`)
  - **Lean 4 Model (`--lean` / `--verify`):** `AVal.vec` with exact length `N` guard
- **`(values T1 T2 ...)` + `(bind ((a T1) (b T2)) ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `[T1, T2, ...]`, `const [a, b]: [T1, T2] = ...`
  - **Rust Equivalent (`--render rust`):** `(T1, T2, ...)`, `let (a, b): (T1, T2) = ...`
  - **Lean 4 Model (`--lean` / `--verify`):** Direct `bind` destructuring with `AVal` guards
- **`(lambda ((x T1)) -> T2 ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `(x: T1): T2 => { ... }`
  - **Rust Equivalent (`--render rust`):** `|x: T1| -> T2 { ... }`
  - **Lean 4 Model (`--lean` / `--verify`):** Pure closure with `AVal` param/return guards
- **`(future T)` / `(force f)`:**
  - **TypeScript Equivalent (`--render ts`):** `Promise<T>` / `force(f)`
  - **Rust Equivalent (`--render rust`):** `Future<T>` / `force(f)`
  - **Lean 4 Model (`--lean` / `--verify`):** Fail-closed (impure concurrency rejected in pure Lean)
- **`(pid M)`:**
  - **TypeScript Equivalent (`--render ts`):** `Pid<M>`
  - **Rust Equivalent (`--render rust`):** `Pid<M>`
  - **Lean 4 Model (`--lean` / `--verify`):** Fail-closed / unmodelled (pure Lean model has no actors)
- **`&rest (xs (list T))`:**
  - **TypeScript Equivalent (`--render ts`):** `...xs: readonly T[]`
  - **Rust Equivalent (`--render rust`):** `xs: Vec<T>`
  - **Lean 4 Model (`--lean` / `--verify`):** `List AVal` tail argument
- **`(vec T N)`, `(f64-vec N)`:**
  - **TypeScript Equivalent (`--render ts`):** `readonly T[] /* len=N */`, `Float64Array /* len=N */`
  - **Rust Equivalent (`--render rust`):** `[T; N]`, `[f64; N]`
  - **Lean 4 Model (`--lean` / `--verify`):** `List AVal` (the length index is a static fact, not a value)
- **`(struct (Router !e) ...)` applied as `(Router !io)`:**
  - **TypeScript Equivalent (`--render ts`):** `interface Router { ... }`, used as `Router`
  - **Rust Equivalent (`--render rust`):** `struct Router { ... }`, used as `Router`
  - **Lean 4 Model (`--lean` / `--verify`):** Effect argument erased (it has no value representation)
- **`(def (swap a b) ((p (pair a b))) -> (pair b a) ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `function swap<A, B>(p: [A, B]): [B, A]`
  - **Rust Equivalent (`--render rust`):** `fn swap<A, B>(p: (A, B)) -> (B, A)`
  - **Lean 4 Model (`--lean` / `--verify`):** Polymorphic extracted `def` over `AVal`
- **`(trait (Ord a) ...)`, `(impl (Ord i64) ...)`, `(def (max-of (a Ord)) ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `export interface Ord<A = unknown>`, `const Ord_i64: Ord<bigint>`, `function maxOf<A extends Ord>(...)`
  - **Rust Equivalent (`--render rust`):** `pub trait Ord { ... }`, `impl Ord for i64 { ... }`, `pub fn max_of<A: Ord + Clone>(...)`
  - **Lean 4 Model (`--lean` / `--verify`):** Monomorphized concrete instances extracted directly (no dictionaries)
- **`(trait (Ord a) :super (Eq a) ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `interface Ord<A> extends Eq<A>`
  - **Rust Equivalent (`--render rust`):** `pub trait Ord: Eq`
  - **Lean 4 Model (`--lean` / `--verify`):** Structural: the supertrait's own instances are extracted
- **`(def m ...)` default inside a `trait`:**
  - **TypeScript Equivalent (`--render ts`):** `export const OrdDefaults = { ... }`
  - **Rust Equivalent (`--render rust`):** Default method body inside the `trait`
  - **Lean 4 Model (`--lean` / `--verify`):** Verified once per instantiation that inherits it
- **`(impl ((a Ord)) (Ord (list a)) ...)`:**
  - **TypeScript Equivalent (`--render ts`):** generic factory `<A extends Ord>(): Ord<readonly A[]>`
  - **Rust Equivalent (`--render rust`):** `impl<A: Ord + Clone> Ord for Vec<A>`
  - **Lean 4 Model (`--lean` / `--verify`):** One theorem per element instantiation
- **`(fn (A B) R)` / `(fn (A) R !pure)` / `(fn (A) R !io)`:**
  - **TypeScript Equivalent (`--render ts`):** `(a0: A, a1: B) => R` (`/** @caps ... */`)
  - **Rust Equivalent (`--render rust`):** `impl Fn(A, B) -> R` (`// !caps: ...`)
  - **Lean 4 Model (`--lean` / `--verify`):** Pure `fn` admitted; concrete impure `fn` fail-closed
- **`(def (option-map a b !e) ((o (Option a)) (f (fn (a) b !e))) -> (Option b) !e ...)`:**
  - **TypeScript Equivalent (`--render ts`):** `/** @caps !e */ function optionMap<A, B>(o: Option<A>, f: ((a0: A) => B)): Option<B>`
  - **Rust Equivalent (`--render rust`):** `// !caps: !e fn option_map<A, B>(o: Option<A>, f: impl Fn(A) -> B) -> Option<B>`
  - **Lean 4 Model (`--lean` / `--verify`):** Pure instantiation (`!e = ()`) validated cleanly
- **`(type (Table v) (map str v))`:**
  - **TypeScript Equivalent (`--render ts`):** `type Table<V> = ReadonlyMap<string, V>`
  - **Rust Equivalent (`--render rust`):** `type Table<V> = HashMap<String, V>;`
  - **Lean 4 Model (`--lean` / `--verify`):** Expanded capture-avoidingly before extraction
- **`(struct (Box a) (val a))`:**
  - **TypeScript Equivalent (`--render ts`):** `interface Box<A> { readonly val: A }`
  - **Rust Equivalent (`--render rust`):** `struct Box<A> { pub val: A }`
  - **Lean 4 Model (`--lean` / `--verify`):** `structure Box (a : Type) where val : a`
- **`(data (Option a) (None) (Some (val a)))`:**
  - **TypeScript Equivalent (`--render ts`):** `type Option<A> = { tag: "None" } | { tag: "Some"; val: A }`
  - **Rust Equivalent (`--render rust`):** `enum Option<A> { None, Some(A) }`
  - **Lean 4 Model (`--lean` / `--verify`):** `inductive OptionVal (a : Type)`
- **`(newtype UserId i64)`:**
  - **TypeScript Equivalent (`--render ts`):** Branded wrapper (TS is structural)
  - **Rust Equivalent (`--render rust`):** `struct UserId(i64);` (nominal, unboxed 64-bit)
  - **Lean 4 Model (`--lean` / `--verify`):** Single-field nominal `structure`
- **`(!vec T)`, `(!map K V)`:**
  - **TypeScript Equivalent (`--render ts`):** `/** @unique ... */ readonly T[]`
  - **Rust Equivalent (`--render rust`):** Move-only `mut v: Vec<T>` (vs `&Vec<T>` borrows)
  - **Lean 4 Model (`--lean` / `--verify`):** Pure value semantics (uniqueness is representation-only)
- **`(x i64 (> x 0)) -> (i64 (>= result 0))`:**
  - **TypeScript Equivalent (`--render ts`):** Runtime guards (`if (!(x > 0)) throw ...`)
  - **Rust Equivalent (`--render rust`):** `debug_assert!(x > 0)` / `debug_assert!(result >= 0)`
  - **Lean 4 Model (`--lean` / `--verify`):** Proved propositions (`(_h_req : x > 0) ... result >= 0`)

Note that `alien-render --lang ts` uses `bigint` for Alien integers and `number` for `f64`. This representation does not widen a compiled Alien `i64` guard: guarded `i64` values must fit a signed 61-bit fixnum. Annotate a genuinely arbitrary-precision payload `int` (or leave it gradual) rather than adding an `i64` annotation that would reject it.

### Live Rendered Examples (`alien-render`)

The following single `.aln` module exercises `(? T)`, `(tuple ...)`, `(future T)`, `(values ...)`, typed `lambda`/`bind`, and effect-polymorphic `(def (option-map a b !e) ... !e)`, compiles and runs cleanly under `--strict-types` (`37`), and renders directly to TypeScript and Rust:

```lisp
(data (Option a)
  (None)
  (Some (val a)))

;; Effect-polymorphic map over Option (pure or effectful without !dyn).
(def (option-map a b !e) ((o (Option a)) (f (fn (a) b !e))) -> (Option b) !e
  (match o
    (None (None))
    ((Some v) (Some (f v)))))

;; Statically checked multiple return values.
(def divmod ((a i64) (b i64)) -> (values i64 i64)
  (values (/ a b) (mod a b)))

;; Nullable return (? T) with flow-sensitive narrowing.
(def find-label ((id i64)) -> (? str)
  (if (> id 0) "ok" nil))

(def label-len ((s (? str))) -> i64
  (if (not (null s)) (string-length s) 0))

;; Fixed-arity heterogeneous tuple + parameterized (future T).
(def build-summary ((n i64)) -> (tuple i64 str (future i64))
  (vec n "sum" (future (+ n 10))))

(def main () -> i64
  (bind ((q i64) (r i64)) (divmod 23 5)
    (let* ((dbl (lambda ((x i64)) -> i64 (* x 2)))
           (mapped (option-map (Some q) dbl))
           (v (match mapped (None 0) ((Some n) n)))
           (rec (build-summary (+ v r)))
           (fut (at rec -1)))
      (+ (at rec 0)
         (+ (string-length (at rec 1))
            (+ (force fut) (label-len (find-label 1))))))))
```

```bash
build/alien --file t7_showcase.aln --strict-types --run main
# => 37
```

`alien-render` produces source views for code review, not interchangeable runnable programs. To inspect the live views, run:

```bash
build/alien-render --file t7_showcase.aln --lang ts
build/alien-render --file t7_showcase.aln --lang rust
```

These runnable translations implement the same example without relying on renderer helper functions. Neither TypeScript nor Rust checks Alien's callback capability sets.

**TypeScript** (save as `t7_showcase.mts` and run `node t7_showcase.mts` with Node.js 24):

```ts
type Option<A> = { tag: "None" } | { tag: "Some"; val: A };

function optionMap<A, B>(o: Option<A>, f: (x: A) => B): Option<B> {
  return o.tag === "Some" ? { tag: "Some", val: f(o.val) } : o;
}

function divmod(a: bigint, b: bigint): [bigint, bigint] {
  return [a / b, a % b];
}

function findLabel(id: bigint): string | null {
  return id > 0n ? "ok" : null;
}

function labelLen(s: string | null): bigint {
  return s === null ? 0n : BigInt(new TextEncoder().encode(s).length);
}

function buildSummary(n: bigint): [bigint, string, Promise<bigint>] {
  return [n, "sum", Promise.resolve().then(() => n + 10n)];
}

const [q, r] = divmod(23n, 5n);
const mapped = optionMap({ tag: "Some", val: q }, (x: bigint): bigint => x * 2n);
const [n, label, future] = buildSummary((mapped.tag === "Some" ? mapped.val : 0n) + r);
console.log(String(n + labelLen(label) + (await future) + labelLen(findLabel(1n))));
// 37
```

**Rust** (save as `t7_showcase.rs`, then compile with `rustc t7_showcase.rs` and run `./t7_showcase`):

```rust
use std::thread::{self, JoinHandle};

fn divmod(a: i64, b: i64) -> (i64, i64) {
    (a / b, a % b)
}

fn find_label(id: i64) -> Option<&'static str> {
    if id > 0 { Some("ok") } else { None }
}

fn label_len(s: Option<&str>) -> i64 {
    s.map_or(0, |text| text.len() as i64)
}

fn build_summary(n: i64) -> (i64, &'static str, JoinHandle<i64>) {
    (n, "sum", thread::spawn(move || n + 10))
}

fn main() {
    let (q, r) = divmod(23, 5);
    let mapped = Some(q).map(|x: i64| -> i64 { x * 2 });
    let (n, label, future) = build_summary(mapped.unwrap_or(0) + r);
    println!("{}", n + label_len(Some(label)) + future.join().unwrap() + label_len(find_label(1)));
}
```

`--lean` does not extract this full showcase: the pure verification model does not model futures or calls through function parameters via `(f x)`. The tuple and nullable examples below can be extracted separately.

### Parameterized Built-In Containers

Built-in containers support static type parameters:

```text
(vec T)    (list T)    (pvec T)    (map K V)    (pair A B)    (!vec T)    (!map K V)
```

- **Zero-cost erased runtime representation**: Container element, key, and value types are checked and unified purely statically at compile time with **zero O(N) runtime element scans**. Packed SIMD types (`i64-vec`, `f64-vec`, `f32-vec`, `i32-vec`, `u8-vec`) remain the unboxed representation for numeric arrays.
- **Gradual interop & heterogeneous literals**:
  - Parameterized containers interoperate gradually with bare counterparts (`vec`, `list`, `pvec`, `map`, `pair`, `!vec`, `!map`, defaulting to `any`) and `any`.
  - Heterogeneous literals (`#(1 "a")`, `'(1 "a")`) fit `vec`/`list`/`any` and fail statically against concrete homogeneous types like `(vec i64)` or `(list i64)`.
  - Constant-index reads (`vec-ref`, `at`, `elt`) on direct heterogeneous `(vec ...)` literals preserve each slot's static type (`--strict-types` enforces concrete/generic mismatches; gradual mode preserves rigid type vars and `(pid M)` while leaving concrete mismatches to runtime guards). Bind a non-constant index (`(let ((k 1)) (vec-ref (vec 0 x) k))`) for intentional erasure to `any`.
- **First-class `pvec` type**: `pvec` and `(pvec T)` are distinct from `vec` and `(vec T)`. Runtime parameter/return guards check for the 5-element `'__pvec` tag, and flat-vector operations (`vec-ref`, `at`, `vec-set`, `put`) are statically rejected on `(pvec T)`; use [`pvec-ref`](api-reference.md#persistent-32-way-vectors-pvec-embedded-stdlib), `pvec-set`, `pvec-push`, `pvec-len`, and [`pvec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6) instead.
- **Top-level-only uniqueness `!`**: Uniqueness annotations are permitted only on the outermost container type (`(!vec T)`, `(!map K V)`). Nested `!` types such as `(!vec (!map str i64))` or `(vec !vec)` are a compile error (`Type error: uniqueness annotation ! is only allowed at top level`).

```lisp
(def sum-vec ((v (vec i64))) -> i64
  (+ (vec-ref v 0) (at v 1)))

(def bump-first ((v (!vec i64))) -> (!vec i64)
  (let ((x (vec-get-or v 0 0)))
    (vec-set v 0 (+ x 1))))
```

TypeScript rendering (`--render ts`, with Rust move-ownership equivalent for `!vec`):

```ts
export function sumVec(v: readonly bigint[]): bigint {
  return (al_vec_ref(v, 0n) + al_at(v, 1n));
}

/** @unique v: (!vec i64), -> (!vec i64) */
// In Rust (which expresses affine ownership natively):
//   pub fn bump_first(mut v: Vec<i64>) -> Vec<i64> { ... }
export function bumpFirst(v: readonly bigint[]): readonly bigint[] {
  const x = al_vec_get_or(v, 0n, 0n);
  return vecSet(v, 0n, (x + 1n));
}
```

### Fixed-Arity Heterogeneous Tuples (`tuple`)

`(tuple T1 T2 ...)` types a fixed-arity heterogeneous vector of exact length `N` (`N >= 1`; bare `tuple`, empty `(tuple)`, and nested `!` uniqueness annotations are rejected statically).

- **Erased runtime representation with length-`N` guard**: At runtime, `(tuple T1 T2 ...)` is erased to an ordinary flat `vec` and guarded on both compiled targets (x86-64 and AArch64) and in `alien-eval` by a `tup:N` runtime check (`vecp` plus `vec-len == N`), with zero O(N) element scans.
- **Exact positional construction**: `(vec e1 e2 ...)` and `#(e1 e2 ...)` check each slot against `T1`, `T2`, ... and reject length mismatches or dynamic non-tuple vectors where a concrete `(tuple ...)` is expected.
- **Constant-index typing & compile-time bounds rejection**:
  - Indexing `(tuple T1 ... TN)` with constant `k` (including negative `-1`) types `(vec-ref t k)` / `(at t k)` as `Tk`, rejects out-of-bounds `k < -N` or `k >= N` statically, and checks `(vec-set t k val)` / `(put t k val)` against `Tk` while preserving the tuple type.
  - `(vec-get-or t k default)` types as `Tk` when in-bounds (even with `nil` default; non-`nil` defaults must fit `Tk`) and as `default`'s type when statically out of bounds.
- **Gradual & homogeneous `vec` interop**: A homogeneous `(tuple T T ...)` passes cleanly into `(vec T)`, and any `(tuple ...)` passes into bare `vec` (for example `(vec-len r)`).

```lisp
(def make-record () -> (tuple i64 str bool)
  (vec 40 "ok" t))

(def demo-tuple () -> (list i64)
  (let* ((r (make-record))
         (r2 (vec-set r 0 42)))
    (list (vec-ref r2 0)
          (string-length (at r2 1))
          (if (at r2 -1) 1 0)
          (vec-get-or r2 9 99))))
; => (42 2 1 99)
```

### Nullable Types (`(? T)`) & Flow-Sensitive Narrowing

`(? T)` represents a nullable value (`T | nil`). Nested nullables `(? (? T))` automatically collapse to `(? T)` (including through `(type ...)` aliases). Bare `?` and nested `!` unique annotations inside `(? ...)` are rejected statically.

- **Subtyping & null safety**: Passing a value of type `T` or `nil` where `(? T)` is expected succeeds. Passing a `(? T)` where non-nullable `T` is expected is a static type error until the variable is narrowed.
- **Flow-sensitive narrowing**: The typechecker narrows local variables across `if`, `cond`, `and`, and `or` branches based on:
  - `(null x)` and `(not (null x))` (narrowing `(? T)` to `nil` in one branch and `T` in the other),
  - bare truthy/falsy tests `x` (such as `(if x ...)` or `(or s "fallback")`, narrowing `(? T)` to `T` when truthy and `nil` when falsy),
  - unshadowed built-in type predicates: `stringp`, `f64p`, `numberp`, `symbolp`, `vecp`, `pvecp`, `mapp`, `pairp`, `pidp`, `functionp`, `futurep`, `slicep`, packed vector predicates (`i64-vecp`, `f64-vecp`, `f32-vecp`, `i32-vecp`, `u8-vecp`), and unmodified compiler-generated `<struct>-p` / `<data>-p` predicates (redefining a predicate disables narrowing for it). `numberp` is `nil` for an `f64` at runtime, so it narrows `(? i64)` but never `(? f64)`; test floats with `f64p`.
- **Runtime `opt:*` guards**: Compiled parameter and return guards accept `nil` and validate non-`nil` values against `T` consistently on x86-64, on AArch64, and in `alien-eval`.

```lisp
(def find-name ((id i64)) -> (? str)
  (if (= id 1) "alice" nil))

(def or-default ((s (? str))) -> str
  (or s "fallback"))

(def name-len ((s (? str))) -> i64
  (cond
    ((null s) 0)
    ((and s (> (string-length s) 3)) (string-length s))
    (t (string-length s))))

(def demo-nullable () -> (list i64)
  (list (name-len (find-name 1))
        (name-len (find-name 2))
        (string-length (or-default nil))))
; => (5 0 8)
```

### Closed Unions (`or`)

`(or T1 T2 ...)` in type position declares a closed set of alternative types, for example `(type IntOrStr (or i64 str))` or `(def classify ((x (or i64 str))) -> str ...)`.

- **Tagged runtime guards**: Membership is enforced at parameter and return boundaries by a tagged runtime guard over the union's alternatives.
- **Flow-sensitive narrowing**: Narrowing works like `(? T)` narrowing in `if`, `cond`, `and`, and `or` branches via unshadowed type predicates (`numberp`, `stringp`, `f64p`, `symbolp`, `pidp`, `<struct>-p`, `<data>-p`, and other built-in predicates), refining the binding to the matching alternative in the true branch and excluding it in the false branch.
- **`match` narrowing**:
  - In a `match` arm whose pattern names an ADT variant, a closed-union or nullable scrutinee such as `(or (Opt i64) str)` or `(? Shape)` narrows to that ADT member, so the arm's binders get the variant's field types.
  - A union that also holds a plain vector or tuple is not narrowed (such a value may carry the variant tag in slot 0), and its binders stay unchecked. A union that also holds a `pvec` is rejected by the variant test's flat-vector reads (`vec-len` and `vec-ref` do not accept a `pvec`), so narrow it away with `pvecp` before the `match`.
- **Nullable members**: A `nil` member makes the union nullable, so `(or nil T ...)` is exactly `(? (or T ...))` and `(or nil T)` is `(? T)`. A union of nothing but `nil`, such as `(or nil nil)`, is rejected.
- **Heterogeneous literals**: A `(list ...)`, `(vec ...)`, quoted list or `#(...)` literal whose elements are all union members fits `(list (or ...))` or `(vec (or ...))` where it is returned, passed as an argument (to a named function, through `funcall`, or to a local function or lambda), or bound by a typed `let`. A typed `bind`/`mv-let` slot does not apply this rule, and a variable bound to such a literal by an untyped `let` keeps the plain heterogeneous type, so bind it with a typed `let`.
- **Container arguments & per-position variance**:
  - **Builtins:** `(list T)`, `(vec T)`, `(pvec T)`, and `(map K V)` values are covariant; `(pid M)` is strictly invariant; `(map K V)` keys, `pair`, `tuple`, and `future` keep closed unions invariant.
  - **Generic `struct`/`data` variance:** Inferred per parameter via a cycle-safe fixpoint: covariant parameters widen into unions and `(? T)`; contravariant parameters (function-param positions only) narrow; invariant parameters (`(pid ...)`, mutable slots, or mixed/polarity-flipping positions) require exact matches and split differing branch joins into closed unions `(or (S A) (S B))` (1-arg generic accessors/functions distribute over such unions).
  - **Effects & gradual `any`:** In effect-polymorphic calls, invariant/contravariant positions require exact effect equality so one `!e` never unifies differing effects. Gradual `any` matches effect-free unions in both directions, while any union holding a function, effect argument, type variable, or struct/data reaching one guards against `any` regardless of member order.

### Singleton Symbol Types (`'ok`) & Exhaustive `case`

A quoted symbol in type position is a **singleton type**: `'ok` is inhabited by the symbol `ok` and by nothing else. `(or 'get 'post 'put 'delete)` is the closed union of four such singletons, which is how Alien spells a string-free enumeration without declaring a `data` type.

```lisp
(type Method (or 'get 'post 'put 'delete))

(def idempotent ((m Method)) -> bool
  (case m
    ((get) t)
    ((put) t)
    ((post) nil)
    ((delete) t)))

(struct Request (method Method) (path str))

(def ack () -> 'ok 'ok)
```

- **Every type position**: a singleton (or a union of them) is legal wherever a type is, including `def`/`def-`/`defun`/`defun-local` parameters and `-> R`, typed `lambda` and `bind` binders, `struct` fields, `data` variant fields, a `type` alias target, and nested inside `(? 'ok)`, `(list (or 'a 'b))`, `(vec T)`, `(pvec T)`, `(map K V)`, `(tuple ...)`, `(future T)`, `(fn (A ...) R)` and `(values ...)`.
- **Verification coverage**:
  - `alien-verify` and `alien-lean` prove membership when the singleton or closed union sits **directly** on a parameter, return, or `struct`/`data` field type.
  - Nested spellings (`(? 'ok)`, `(list (or 'a 'b))`, `(map str 'ok)`) compile and check at runtime, but both proof tools **fail closed** on them rather than verify vacuously.
- **Runtime guard**: membership is the symbol-equality test `(and (symbolp x) (eq x 'ok))`, applied at exactly the parameter, return, struct-field and accessor boundaries where every other type guard is applied. Symbols are interned, so `eq` is the right comparison and the test is O(1).
- **Case-insensitive, like every symbol**: `'OK` and `'ok` name the same singleton, since the reader downcases symbols.
- **Subtyping**: `'get <: (or 'get 'post) <: sym`. A singleton widens into any union that lists it and into `sym`; `sym` never narrows back to a singleton, and a union never narrows to one of its members without a test.
- **Mixed unions**: members may be mixed, as in `(or 'ok str)`, and all the [closed union](#closed-unions-or) rules (flow-sensitive narrowing, nullable `nil` members, per-position variance) apply unchanged.
- **Only plain symbols**: `'nil` and `'t` are rejected, because `nil` and `bool` already name those values, and so are `'(a b)`, `'"s"` and `'3`.
- **Exhaustive `case`**: `case` clause keys are unevaluated datums, so a singleton union is dispatched with **bare symbol keys**, `((get) t)` and the multi-key `((get post) t)`, never the quoted `(('get) t)`, which would compare against the two-element list `(quote get)` and match nothing. A quoted key on a singleton-union scrutinee is rejected with a diagnostic naming the bare spelling. When a `case` scrutinee's static type is a singleton or a union of nothing but singletons, the arms are checked against the union:
  - a key that is not a member is rejected as unreachable, so the typo `((geet) 1)` fails instead of silently never matching;
  - a key repeated across arms (or inside one arm's key list) is rejected as a duplicate;
  - with no `t` or `else` arm, the keys must cover every member, and a missing member is rejected.

  A `t` or `else` arm satisfies coverage and is never reported as redundant, so a catch-all stays a legal way to write a partial dispatch. Coverage checking applies only to a **closed** union of nothing but singletons: a mixed union such as `(or 'ok str)`, and a plain `sym`, still need a `t` or `else` arm.

  - **Declared vs. inferred closed unions under catch-all:** A `case` with `t`/`else` is an **open dispatch** for inferred closed symbol joins (`("or" ms 'inf)`), narrowed unions, and lone singletons (so macro dispatch tables compile cleanly). Declared closed unions of 2+ members (`("or" ms)`) keep the unreachable-arm typo check under catch-all everywhere (parameters, `let`/`lambda`/`bind`, container elements, generic calls, narrowed `(? ...)`, and struct/ADT fields or `match` binders).
  - **Keys & false-branch narrowing:** Quoted keys (`'get`, `'nil`) and duplicates are always rejected, and omitting a catch-all enforces full coverage everywhere. False-branch narrowing subtracts tested symbols on `(eq x 'get)`, `(equal x 'get)`, `(not (eq x 'get))`, and `cond` chains across the compiler, `alien-eval`, `alien-verify`, and `alien-lean`.

### Statically Checked Multiple Values (`values`) & Typed `bind`/`mv-let`

Functions returning multiple values can declare `-> (values T1 T2 ...)`, and callers can optionally annotate binders in `(bind ...)` (or `(mv-let ...)`):

- **Exact slot-count & element-wise checking**: Every `(values e1 e2 ...)` return path is checked slot-by-slot against `-> (values T1 T2 ...)`, and mismatched arities across `if`/`cond` branches or between a producer and `(bind ((a T1) (b T2)) producer body...)` are static type errors.
- **Single-value unification & mixed binders**: 1-argument `(values T)` unifies with `T`. `bind` accepts mixed bare and typed binders such as `(bind ((v i64) lbl) (pick-pair t) ...)`.
- **Zero-argument `(values)`**: `(values)` produces `nil` (typed `nil`), so it cannot satisfy a non-nullable return such as `-> i64`.
- **No runtime return guard on `def -> (values ...)`**: A `def` declared `-> (values ...)` is checked statically, but unlike a single-value `-> T` it emits no runtime return guard. [`alien-verify`](verification-and-security.md#architecture--checks) therefore rejects returning unvalidated values, such as container elements, in its non-`bool` slots, even in a function with no contracts. A typed `lambda` with an explicit `-> (values ...)` does guard every slot.
- **No `!` uniqueness on `bind` binders**: Affine unique `!` annotations are rejected in `bind`/`mv-let` binder positions.

```lisp
(def divmod ((a i64) (b i64)) -> (values i64 i64)
  (values (/ a b) (mod a b)))

(def (swap-vals a b) ((x a) (y b)) -> (values b a)
  (values y x))

(def demo-values () -> i64
  (bind ((q i64) (r i64)) (divmod 23 5)
    (bind ((s str) (n i64)) (swap-vals q "ok")
      (+ (+ q r) (+ n (string-length s))))))
; => 13
```

### Optional Typed `lambda` Parameters & Return Types

Closures accept optional per-parameter type annotations and an optional `-> RetType` annotation:

```text
(lambda ((x T1) (y T2)) -> RetType body...)
(lambda ((x T1) y) body...)
```

- **Static checking & variance**: Typed lambdas check parameter types contravariantly and return types covariantly against expected `(fn ...)` types, and support `-> (values ...)` multi-value returns.
- **Shadow-proof runtime guards**: Parameter and return annotations on `lambda` emit inline shadow-proof runtime checks (calling unshadowable `__xa_b_*` internal predicates) on both compiled targets and in `alien-eval`, so even dynamic callers (`(funcall f "bad")`) or local shadowing of `numberp`/`error` cannot bypass a lambda's contract.
- **Unannotated means unguarded**: An unannotated parameter, or a missing `-> RetType`, emits no runtime check, even when the lambda is passed where an `(fn (A ...) R)` is expected. [`alien-verify`](verification-and-security.md#architecture--checks) therefore treats such a parameter as unvalidated and rejects returning an unvalidated value from a lambda without `-> RetType`; annotate both to make the lambda verifiable.
- **No `!` uniqueness on `lambda`**: Affine unique `!` annotations are rejected on `lambda` parameters and returns to preserve closure FBIP soundness.

```lisp
(def apply-i64 ((f (fn (i64) i64)) (x i64)) -> i64
  (f x))

(def demo-lambda () -> i64
  (let ((add1 (lambda ((x i64)) -> i64 (+ x 1)))
        (mk-mv (lambda ((x i64) (s str)) -> (values i64 str)
                 (values (+ x 10) s))))
    (bind ((n i64) (lbl str)) (mk-mv (apply-i64 add1 4) "ok")
      (+ n (string-length lbl)))))
; => 17
```

### Explicit Function-Level Type Parameters

`def`, `def-`, `defun`, and `defun-local` accept explicit function-level type parameters (and effect parameters `!e`) by writing the header name as `(name tp1 tp2 ... [!e])` (just like `name<Tp1, Tp2, ...>` in TypeScript or Rust, followed by the value parameter list):

```lisp
(def (id a) ((x a)) -> a x)

(def (swap a b) ((p (pair a b))) -> (pair b a)
  (cons (cdr p) (car p)))

(def- (const-fn a b) ((x a) (y b)) -> a x)
```

TypeScript rendering (`--render ts`):

```ts
export function id<A>(x: A): A {
  return x;
}

export function swap<A, B>(p: [A, B]): [B, A] {
  return cons(tail(p), head(p));
}

// local (def-)
function constFn<A, B>(x: A, y: B): A {
  return x;
}
```

- **Strict function scoping**: Inside the function body, each declared type parameter behaves as a **rigid skolem** (for example, `(def (bad a b) ((x a)) -> b x)` is a compile error: `return expected b, got a`), and declared type parameters never leak into sibling definitions.
- **Call-site instantiation**: Every call site instantiates each type parameter with fresh unification variables, so `(id 41)` and `(id "ok")` unify independently to `i64` and `str`.
- **Full toolchain parity**: Supported across modules, exports, `XIF1` cross-unit interfaces, the Stage-0 VM, and every standalone tool (`alien-eval`, `alien-opt`, `alien-verify`, `alien-lean`, `alien-render`, `alien-fmt`).
- **Implicit `struct`/`data` parameters**:
  - A generic `struct`/`data` header parameter (`a` in `(struct (Box a) ((v a)))`) acts as an implicit type variable in headerless signatures (`(def unbox ((b (Box a))) -> a (Box-v b))`).
  - Zero-param structs/ADTs/newtypes keep their nominal identity outside the generic's own header (in both compiler and `alien-eval`), while explicit headers like `(def (ident foo) ...)` or a generic declaration's own generated helpers still bind their own parameters.
  - Non-type positions are never shadowed: vector lengths (`(vec i64 n)`), record row variables (`&open r`), and length-indexed struct/ADT parameters (`(Sized n)`, `(Outer n)`, recursive `(Chain n)`) keep their implicit parameter meaning.

### Statically Checked, Effect-Annotated & Effect-Polymorphic Function Types

Function values can be annotated with parameter types, return type, and an optional third **effect specification**:

- **`fn`:** Bare gradual function type (compatible with any `(fn ...)` in non-strict mode; rejected by `--strict-types`).
- **`(fn (A B ...) R)`:** 2-argument form: statically checked parameter/return types with gradual (unchecked) effects.
- **`(fn (A B ...) R ())` or `(fn (A B ...) R !pure)`:** **Guaranteed pure** function value (zero capabilities; rejects any effectful callback statically).
- **`(fn (A B ...) R !io)` or `(fn (A B ...) R (!io !fs))`:** **Concrete capability bound**: accepts pure functions or functions whose effects are a subset of the declared capability set.
- **`(fn (A B ...) R !e)` or `(fn (A B ...) R (!io !e))`:** **Effect-polymorphic**: binds `!e` in the enclosing polymorphic header `(def (name a b !e) ... !e)` and propagates the callback's concrete effects directly to each caller **without requiring `!dyn`**.

- **No `!dyn` required for effect-polymorphic HOFs**: Higher-order helpers like `(def (option-map a b !e) ((o (Option a)) (f (fn (a) b !e))) -> (Option b) !e ...)` stay pure when called with a pure callback (passing `--caps none`) and statically require `!io` (or whatever capability `f` uses) when called with an effectful callback, across single-file builds and separate `.xao` modules (`XIF1`).
- **Checked call & value sites**: Checked across top-level function references, fixed-arity builtins, lambdas (with bidirectional parameter checking and contravariant effect subtyping), `funcall`, Lisp-1 local function calls `(f x)`, `pmap-vec`, `pmap`, and `pfold`.
- **Effect variable rules**: Effect variables (`!e`, `!eff`, etc.) are declared on `def`/`def-`/`defun`/`defun-local` headers and, as effect parameters, on `struct`, `data`, and `type` headers ([Effect-Parameterized `struct`, `data` & `type`](#effect-parameterized-struct-data--type-e)); they must not collide with built-in capability names (`!io`, `!fs`, ..., `!dyn`), `!pure`, or unique container bases, and any undeclared `!e` is a compile error.

```lisp
(data (Option a)
  (None)
  (Some (val a)))

(def (option-map a b !e) ((o (Option a)) (f (fn (a) b !e))) -> (Option b) !e
  (match o
    (None (None))
    ((Some v) (Some (f v)))))

(def run-pure ((f (fn (i64) i64 !pure)) (x i64)) -> i64
  (f x))

(def pure-inc ((x i64)) -> i64 (+ x 1))

(def pure-demo () -> i64
  (match (option-map (Some (run-pure pure-inc 4)) pure-inc)
    (None 0)
    ((Some v) v)))
```

Save this as `effects.aln` and run the pure instantiation first:

```bash
build/alien --file effects.aln --strict-types --caps none --run pure-demo
# => 6
```

Then append the following definitions to the same file. Declaring `!io` anywhere in the module requires `io` in its cap mask, even when the chosen entry point is pure.

```lisp
(def run-io ((f (fn (i64) i64 !io)) (x i64)) -> i64 !io
  (f x))

(def log-inc ((x i64)) -> i64 !io
  (progn (print x) (+ x 10)))

(def io-demo () -> i64 !io
  (match (option-map (Some (run-io log-inc 4)) log-inc)
    (None 0)
    ((Some v) v)))
```

```bash
build/alien --file effects.aln --strict-types --caps io --run io-demo
# => 4, 14, 24 (one value per line)
```

### Parameterized Futures (`(future T)`)

Asynchronous pure computations carry their result type directly in `(future T)`:

- **Inference & unwrapping**: `(future expr)` infers `(future T)` from `expr : T`. `(force f)` unwraps `(future T)` to `T` and statically rejects non-future arguments (while accepting gradual bare `future` as `any`).
- **Narrowing & runtime guard**: `(futurep x)` narrows `(? (future T))` to `(future T)` (and `any` to `future`). Compiled parameter and return guards verify the runtime future header (`tag 5`, subtag `176`, i.e., `futurep`) on both compiled targets and in `alien-eval`.
- **Pure verification fail-closed**: `alien-verify` and `alien-lean` validate `(future T)` syntax and reject `future`/`force` fail-closed as impure concurrency outside pure sequential verification.

```lisp
(def make-fut ((n i64)) -> (future i64)
  (future (+ n 10)))

(def await-opt ((f (? (future i64)))) -> i64
  (if (futurep f) (force f) -1))

(def demo-future () -> (list i64)
  (list (force (make-fut 32))
        (await-opt (make-fut 5))
        (await-opt nil)))
; => (42 15 -1)
```

### Typed Actors (`(pid M)`)

`(pid M)` types an actor handle that accepts messages of type `M`, for example `(def notify ((p (pid Msg)) (m Msg)) !actors (send p m))`.

- **Checked sends**: `(send p msg)` requires `msg` to match `M` when `p` is typed `(pid M)`.
- **Strict invariance & joins**: `(pid M)` is strictly invariant in `M` (`(pid i64)` never widens to `(pid (? i64))` or `(pid (or i64 str))`; only the gradual `(pid any)` meets every protocol). A branch or container-literal join of two typed pids with different protocols yields their closed union `(or (pid A) (pid B))`, and `(send p msg)` checks `msg` against every member.
- **Predicate & narrowing**:
  - `(pidp x)` is the runtime predicate for `pid` and `(pid M)`, narrowing `(? (pid M))`, closed unions `(or ...)`, and `any`.
  - Non-`pid` predicates (`fixnump`, `numberp`/`integerp`, `f64p`, `stringp`, `symbolp`, `slicep`, `strbufp`, `null`, packed-vector predicates, `<struct>-p` for unboxed all-`i64`/all-`f64` structs under `--strict-types` or pid/fn/effect-free nominals in gradual mode, and `pairp`/`vecp`/`mapp`/`pvecp`/`futurep`/`functionp`) also narrow rigid type parameters inside generic bodies (boxed `<struct>-p` checks tag+length only and does not narrow rigid params under `--strict-types`).
  - Under `--strict-types`, reads/calls out of narrowed container or callable parameters stay structurally unforgeable opaque rigid types (disjoint from user type params; joins with `pid`/`(pid M)`/other params stay closed unions), calling a `functionp`-refined type param or passing `(pid M)` to an untyped callable is rejected, and using `funcall`/`apply`/`spawn` as first-class values is rejected.
  - Gradual mode keeps `any` reads for box idioms except on parameters whose instance owes an effect obligation or takes a refined newtype (neither called nor read as `any` in any mode).
- **Gradual interop**:
  - **Bare `pid` vs `(pid M)`:** Bare `pid` (`(self)`, `spawn`, `make-pid`) is the untyped gradual actor handle (rejected as an annotation under `--strict-types`; write `(pid M)` or a lifecycle type parameter `(def (watch m) ((p (pid m))) ...)`). Joining a claiming `(pid M)` with bare `pid` keeps `(or (pid M) pid)`, and bare `pid` `let` annotations keep the initializer's definite protocol; explicit gradual boundaries accept `(pid M)` in non-strict mode.
  - **Protocol preservation under `--strict-types`:** Typed pids keep their protocol recursively across branch joins, `(list ...)`/`(vec ...)` literals, `cons`, `append`, `pvec-push`/`pvec-set`, `vec-set`, `put`, `map-merge`, `*-get-or`, generic functions (incl. constrained generics), generic `struct`/`data` constructors, and `-with-` updaters (two differing protocols meeting through `(self)` are a static error).
  - **Higher-order calls & constant-index vector reads:** Passing `(pid M)` (or a container/closure carrying one) to a bare-`pid` closure param fails under `--strict-types`, and `(apply f ...)` / `(spawn f args)` enforce protocol/effect/generic constraints (binding mismatches to opaque rigid types under `--strict-types`). Constant-index `vec-ref`/`at`/`elt` on heterogeneous `(vec ...)` literals preserves per-slot protocol types (use a non-constant index for intentional dynamic erasure).
  - **Five untyped dynamic paths:** `get`/`map-get` on `(map K (pid M))` (use `get-or`/`map-get-or` with a typed default), `#(ok val)` from `xa-try`/`result/from-try`, traversing mixed `(list ...)` literals (`car`/`cdr`/`nth`/`at`), non-constant-index reads or functional updates of heterogeneous `(vec ...)` literals (use `(tuple ...)`), and mailbox reads (`recv`/`recv-timeout`/`recv-match`).

### Typed Variadic Rest Parameters (`&rest`)

Variadic functions accept a trailing `&rest` parameter that collects all remaining arguments into a proper list, either typed or untyped:

- **Typed form**: `(def sum-all ((a i64) &rest (xs (list i64))) -> i64 ...)` declares a variadic tail whose collected arguments have type `(list T)`, checking each trailing argument at call sites against `T`.
- **Untyped form**: `&rest xs` remains valid for gradual variadic functions, collecting trailing arguments as an untyped `list`.
- **Placement**: `&rest` must introduce the single final parameter of the parameter list.

### Effect-Parameterized `struct`, `data` & `type` (`!e`)

A declaration header may end with one or more `!`-prefixed **effect parameters**, exactly as [`(def (option-map a b !e) ...)`](#statically-checked-effect-annotated--effect-polymorphic-function-types) already does for functions. The effect parameter names the capability set a container's stored callbacks may use, so one declaration serves pure and effectful instantiations:

```lisp
(struct (Router !e) (handle (fn (str) i64 !e)))
(struct (Route v w !e) (k v) (val w))
(data (Res a !e) (Ok (v a)) (Err (m str)))
(type (RouteOf a !e) (Route a i64 !e))

(def pure-router ((r (Router !pure))) -> i64 (funcall (Router-handle r) "ping"))
(def io-router ((r (Router !io))) -> i64 !io (funcall (Router-handle r) "ping"))
(def route-key ((r (Route str i64 !io))) -> str (Route-k r))
```

- **Application**: An effect parameter is filled positionally by a capability symbol (`!io`, `!fs`, `!fs-ro`, `!net`, `!exec`, `!actors`, `!try`, `!dyn`, or `!pure` for the pure set), a declared effect variable (`(Route a i64 !e)` inside an `!e`-parameterized alias), or a non-empty capability/effect-variable list (`(Router (!io !fs))`, `(ChildSpec (!io !actors))`). The empty spec `(Router ())` is rejected (use `!pure`).
- **Effects travel with stored callbacks**: Reading a field is pure, so `(Route-k r)` on a `(Route str i64 !io)` needs no capability. A callback read out of an effect-parameterized value keeps that instantiation in its type, so calling `(Router-handle r)` on a `(Router !io)`, directly or through a polymorphic getter, needs `!io` on its caller. Instantiate with `!pure` for callbacks that pure code may call.
- **Erasure**: Effect arguments carry no value representation. `(Router !io)` and `(Router !pure)` share one runtime layout, one set of runtime guards, and one rendered target type (`Router`), so adding `!e` to a declaration never changes its data.
- **Covariant effect arguments, invariant value arguments**:
  - An effect parameter is **covariant** when every occurrence in field types is positive: `(Router !pure)` flows into `(Router !io)`, and joining `(Router !io)` with `(Router !fs)` yields `(Router (!io !fs))`, while `(Router !io)` is rejected where `(Router !pure)` is expected.
  - Any negative occurrence (`fn` parameter, `vec`/`map` element, or non-covariant slot) requires an exact effect match. Value type parameters stay **invariant** (`(Route str i64 !io)` is not `(Route any i64 !io)`).
- **No casts into effect claims**:
  - **Unknowns cannot forge claims:** `any`, untyped binders, bare `list`/`vec`/`map`/`fn`, and `any` elements are rejected wherever a type makes a definite effect claim (`(Router !pure)`, strict `(fn ... !pure)`, structs/ADTs with claiming fields, or generics instantiated with one, whose bodies re-check). `apply` binds generic type vars to argument types (`(apply id (list r))` keeps `r`'s type).
  - **Obligations cannot escape into `any`:** A value owing an effect obligation (taking a `!pure` callback, or a struct/ADT holding one) never escapes into `any`, bare `fn`, or bare containers across direct calls, `apply`, untyped callees, or re-checked generics (predicate-narrowed params are neither called nor read as `any`).
  - **Joins, predicates & map lookups:** Branch, `map-fold`, and `pfold` joins keep closed unions (narrowed member-by-member by predicates); joins with `any` keep the obligation (refused when the kept type also claims an effect or would read an unknown as a refined newtype). Generated `(Box-p x)` accepts claiming values for tag tests, `(Holder2-p x)` never narrows `any` into a claiming struct, and typed map `(get m k)` preserves the value type.
- **Value type parameters are unaffected**: `(Route v w !e)` still has exactly two value type parameters, so `(Route str i64 !io)` renders as `Route<String, i64>`.
- **Capabilities are still checked**: `!e` describes the effects a stored function may perform; the caller's own `!caps` tag and [`--caps`](verification-and-security.md#5-static-effect--capability-system-caps--dyn) isolation continue to govern what actually runs.

### Length-Indexed Vectors (`(vec T N)`)

A vector annotation may carry a literal, non-negative **length index** `N` after its element type: `(vec T N)` for flat vectors and `(f64-vec N)`, `(i64-vec N)`, `(f32-vec N)`, `(i32-vec N)`, `(u8-vec N)` for the packed SIMD vectors.

```lisp
(type Cells (f64-vec 4))
(type Tags (vec str 3))
(type Grid (vec (vec i64 2) 3))
(struct Board (cells (f64-vec 4)) (tags (vec str 3)))

(def cell-count ((cs (f64-vec 4))) -> i64 (len cs))
```

- **Representation**: A length index is an annotation, not a new value kind. `(f64-vec 4)` is the same packed `f64-vec` at runtime as a bare `f64-vec`, so no conversion, copy, or extra header is involved.
- **Redundant-check elimination**:
  - Declared lengths are checked once in the entry block, after which AIR bounds-check elimination drops redundant checks (`-O1` for local facts; `-O2` for imported `def-` facts): constant indices below literal lengths skip bounds checks, `len`/`f64-vec-len` fold to the literal, and `(fx< i (len a))` loops with non-negative `i` elide checks across parameters sharing `a`'s length.
  - `def-` loop helpers import `i >= 0`, exact-length, and equal-length facts when every call proves them (see [Internals](internals.md)); nullable `(? (f64-vec N))`, rebound names, and unproven indices keep checks, preserving exact `-O1`/`-O2`/GC64K/AArch64 parity.
- **Unindexed forms stay valid**: Bare `vec`, `(vec T)`, and the packed vector names keep their gradual meanings; only a literal natural number in the length position turns an annotation into a length-indexed one.
- **Literal or polymorphic lengths**: The length position accepts a literal natural number or a length parameter declared in a generic header (see [Polymorphic Lengths](#polymorphic-length-parameters-f64-vec-n) below). A symbolic name that no header declares is rejected (`undeclared length parameter n`).
- **Verification**: `alien-verify` reads a parameter length index as an implicit `requires` and a `def` return length index as an implicit `ensures`, so `(def third ((v (vec i64 3))) -> i64 (vec-ref v 2))` discharges its bound with no handwritten contract. Float lanes carry no modelled length, so `(f64-vec N)` and `(f32-vec N)` fail closed under `alien-verify` (`Unmodelled float-lane length index`) even though the compiler accepts them; see [Verification & Security](verification-and-security.md#model-fidelity-policy).
- **Nesting**: Length indexes compose, so `(vec (vec i64 2) 3)` is a 3-element vector of 2-element vectors.

### Polymorphic Length Parameters (`(f64-vec N)`)

A length does not have to be known when the function is written. Declare a name in the generic header and use it in any length position, and the function becomes polymorphic in the length the same way it is polymorphic in a type variable:

```lisp
(def (dot N) ((a (f64-vec N)) (b (f64-vec N))) -> f64 (f64-vec-dot a b))

(def (scale N) ((v (f64-vec N)) (k f64)) -> (f64-vec N) (f64-vec-scale v k))

;; Type variables, a length variable and an effect variable compose in one header.
(def (appn a b N !e) ((xs (vec a N)) (f (fn (a) b !e))) -> b !e (funcall f (vec-ref xs 0)))
```

- **Where a length parameter may appear**: in the length slot of all six vector families (`(vec T N)`, `(f64-vec N)`, `(i64-vec N)`, `(f32-vec N)`, `(i32-vec N)`, `(u8-vec N)`, and their `!T` unique forms), in return types, and inside container types such as `(pair (f64-vec N) (f64-vec N))`, `(list (f64-vec N))` and `(fn ((f64-vec N)) f64)`.
- **Verification coverage**:
  - `alien-verify` and `alien-lean` propagate top-level length parameters on parameter types (including `!T`) and on return types for `(vec T N)`, `(i64-vec N)`, `(i32-vec N)`, and `(u8-vec N)` (emitting `(= (len result) (len anchor))`).
  - Both tools **fail closed** on length parameters nested inside containers (`(pair (i64-vec N) (i64-vec N))`, `(list (i64-vec N))`) and on float-lane returns `(f64-vec N)` / `(f32-vec N)` (no provable element model); the typechecker, runtime entry guard, and `.xao` linker accept all of them.
- **Call-site unification**: each call solves `N` from its arguments. `(dot v4 v4)` fixes `N = 4` and a `-> (f64-vec N)` return then reads as `(f64-vec 4)` at that call site, while `(dot v4 v8)` is a compile-time `vector length mismatch: expected 4, got 8`.
- **Rigid inside the body**: while a generic body is checked, its own `N` is rigid, so `(dot a b)` inside `(def (outer N) ((a (f64-vec N)) (b (f64-vec N))) ...)` type-checks with no concrete length, and `(def (bad M N) ((a (f64-vec M)) (b (f64-vec N))) ...)` calling `(dot a b)` is rejected with `length mismatch: m vs n`. Returning a fixed `(f64-vec 4)` where the declared return is a rigid `(f64-vec N)` is rejected for the same reason.
- **One role per parameter**: a declared parameter is either a value type variable or a length variable, never both; `(def (bad A) ((a (f64-vec A)) (b A)) ...)` is rejected.
- **Unindexed arguments are rejected**: an unindexed `f64-vec` claims no length, and it is rejected against a `(f64-vec N)` parameter exactly as it already is against a literal `(f64-vec 4)`. Accepting it while leaving `N` open would let a later call in the same expression fix `N` to any literal, so the checker would statically believe a length-1 vector were `(f64-vec 4)`.
- **Runtime entry guard**:
  - When a `def` declares two or more vector parameters sharing one length parameter, the entry block checks `(len b) == (len a)` against the first such parameter and raises `Runtime type error` on a mismatch.
  - The guard is part of the function's entry checks, so it holds under `-O1`, `-O2`, GC64K, `--no-typecheck`, `--sandbox`, `--safe-jit` and on AArch64. Because the exact count is not known until the call, a symbolic-length parameter checks only its vector kind plus this equality, whereas a literal length checks the count directly.
- **Across compilation units**: a length parameter survives the XIF1 interface signature and the XSG8 interface hash, so an exported `(def (dotn N) ...)` keeps its length polymorphism (and its mismatch rejections) through the incremental `.xao` linker.

### Linear Vector Lengths

A length slot in any of the six vector families can use a sum, a difference, or multiplication by a non-negative integer literal. For example, `(vec i64 (+ M N))` describes a vector of the combined length of two parameters.

The compiler canonicalizes the expression and solves all indexed arguments together, independently of their order. Only indexed arguments can establish a caller-side length; an expected return type cannot supply a missing length, so a gradual or unindexed argument leaves an otherwise unbound result length unindexed.

Every variable used in a compound length needs a guaranteed-present anchor, typically a parameter whose length is just that variable. A required direct record field can also supply an atomic anchor. A sole parameter of length `(+ C (* K N))` can anchor `N` when `K` is positive; the entry guard checks that the length determines an exact, non-negative quotient. The entry guard checks non-negativity even if the difference occurs only in the return type. Record field length slots themselves remain atomic.

`vec-append`, `vec-push`, `vec-sub`, `vec-take`, `vec-drop`, and `vec-tail` return fresh vectors of the input family. The checker preserves a result length only when the inputs and slice bounds justify it. See [the vector API](api-reference.md#family-preserving-vector-operations) for runtime behavior and [`examples/linear_vecn_par_demo.aln`](../examples/linear_vecn_par_demo.aln) for a runnable, formally verified showcase.

### Lightweight Traits & Constrained Generics (`trait`, `impl`)

Alien supports lightweight compile-time traits (`trait`), concrete implementations (`impl`), and bounded generic function headers so generic code can call shared operations without runtime dispatch overhead:

```lisp
(trait (Ord a)
  (cmp ((x a) (y a)) -> i64)
  (eqv ((x a) (y a)) -> bool))

(trait (Show b)
  (shw ((v b)) -> str))

(impl (Ord i64)
  (def cmp ((x i64) (y i64)) -> i64 (if (fx< x y) -1 (if (fx> x y) 1 0)))
  (def eqv ((x i64) (y i64)) -> bool (fx= x y)))

(impl (Show str)
  (def shw ((v str)) -> str v))

(def (max-of (a Ord) (b Show) !e) ((x a) (y a) (tag b)) -> a !e
  (if (fx> (cmp x y) 0) x y))
```

Supertraits, default methods, and parameterized impls build on that core:

```lisp
(trait (Eq a)
  (eqv ((x a) (y a)) -> bool)
  ;; Default method: inherited by every impl that does not define its own.
  (def neq ((x a) (y a)) -> bool (not (eqv x y))))

(trait (Ord a) :super (Eq a)
  (cmp ((x a) (y a)) -> i64))

(impl (Eq int)
  (def eqv ((x int) (y int)) -> bool (= x y)))

(impl (Ord int)
  (def cmp ((x int) (y int)) -> i64 (cond ((< x y) -1) ((> x y) 1) (t 0))))

;; Parameterized impls: lists are comparable whenever their elements are.
(impl ((a Eq)) (Eq (list a))
  (def eqv ((x (list a)) (y (list a))) -> bool
    (cond
      ((and (null x) (null y)) t)
      ((or (null x) (null y)) nil)
      (t (and (eqv (car x) (car y)) (eqv (cdr x) (cdr y)))))))

(impl ((a Ord)) (Ord (list a))
  (def cmp ((x (list a)) (y (list a))) -> i64
    (cond
      ((and (null x) (null y)) 0)
      ((null x) -1)
      ((null y) 1)
      (t (let ((c (cmp (car x) (car y))))
           (if (fx= c 0) (cmp (cdr x) (cdr y)) c))))))
```

- **`trait` declarations**: `(trait (Name a) (method ((p T) ...) -> R) ...)` declares a named set of method headers over **one** type variable `a`. Each method header specifies its parameter list and return type and carries **no body**.
- **`impl` blocks**: `(impl (Name ConcreteType) (def method ((p ConcreteType) ...) -> R body...) ...)` supplies implementations of the trait's methods for **one concrete type**. Members inside `impl` are ordinary `def` forms whose signatures match the trait's headers with the trait's type variable instantiated to `ConcreteType`.
- **Constrained generic headers & composition with generics and effects**:
  - Inside a generic function header `(def (name ...) ...)` or `(def- (name ...) ...)`, a list element `(tyvar Constraint ...)` constrains `tyvar` to satisfy every listed trait.
  - Multiple constraints on one type variable are written together, such as `(a Eq Ord)`.
  - Multiple constrained type variables, plain unconstrained type variables (`a`), and effect variables (`!e`) combine freely in the same header, as in `(def (max-of (a Ord) (b Show) !e) ((x a) (y a) (tag b)) -> a !e ...)`.
  - Plain unconstrained generic parameters (`(def (id a) ((x a)) -> a x)`) and existing effect polymorphism (`!e`) remain unchanged.
- **Static monomorphization & zero runtime overhead**:
  - Trait dispatch is resolved completely at compile time by monomorphization.
  - Each concrete instantiation of a constrained generic calls the matching `impl`'s function directly: there is no runtime dictionary, no vtable, and zero runtime dispatch overhead.
  - A bare trait name is a compile-time constraint, not a value type. A runtime trait object is written explicitly as an object-safe existential `(dyn Trait)` built with `pack-dyn` (see [`dyn` Existentials](#dyn-existentials-dyn-pack-dyn)); every other trait call stays a direct, monomorphized call.
- **Constraint rules & what is rejected**:
  - **Missing `impl`**: Calling a constrained generic at a concrete type with no `impl` for a required trait is a compile error.
  - **Unknown trait**: Naming an undeclared trait in an `impl` header or a constraint list `(a Unknown)` is rejected statically.
  - **Incomplete or mismatched `impl`**: Omitting a method the trait declares without a default, defining a method the trait does not declare, or mismatching the trait's method arity or parameter/return types for that concrete type is rejected.
  - **Duplicate declarations**: Declaring the same `trait` name twice or providing two `impl` blocks for the same `(Trait ConcreteType)` pair is rejected.
  - **Malformed forms**: A `trait` header with zero or more than one type variable, a bodyless `trait` method header written in `def` form, an `impl` member that is not a `def` form, a `:super` naming an undeclared trait or forming a cycle, and a non-concrete type in a non-parameterized `impl` header are rejected. (A `trait` member that carries a body is a default method, not an error; see **Default trait methods** above.)
  - **Bare trait names as value types**: Writing a trait name in a value-type position (parameter type, return type, `struct`/`data` field, or container element) instead of a constraint on a type variable is rejected; write `(dyn Trait)` for a trait object.
  - **Unconstrained method use**: Calling a trait method on a type variable that does not carry that trait constraint is rejected.
- **Supertraits (`:super`)**:
  - A trait header may require supertraits: `(trait (Ord a) :super (Eq a) ...)` or `:super ((Eq a) (Show a))`. Every supertrait must already exist, cycles are rejected, and `(impl (Ord Point) ...)` requires `(impl (Eq Point) ...)` first.
  - Supertrait constraints grant **transitive** method access in constrained generics (`(def (dedup (a Ord)) ...)` may call `Eq`/`Show` methods on `a`).
- **Default trait methods**:
  - A `(trait ...)` body may hold a full `(def m (params) -> R body...)` instead of a bodyless header. An `impl` that omits `m` inherits the default; one that defines `m` overrides it; and completeness checking counts a defaulted method as satisfied.
  - A default body may call the trait's other methods and its supertraits' methods on the same type variable, so `(def neq ((x a) (y a)) -> bool (not (eqv x y)))` is written once and inherited by every impl. A default is still subject to the ordinary signature, arity, and effect checks.
- **Parameterized impls**:
  - An `impl` may bind constrained type variables over a type constructor: `(impl ((a Ord)) (Ord (list a)) ...)`, `(impl ((a Ord) (b Ord)) (Ord (pair a b)) ...)`, or `(impl ((a Show)) (Show (Box a)) ...)`.
  - Dispatch recurses on runtime element types (checking directly typed slots in full and only the first element of each list/vec/pvec/map in O(1); `(fn ...)` fields are skipped, empty containers satisfy vacuously, and later bad elements fail when dispatched).
  - Supertraits must satisfy their own constraints for the same value, and duplicate `(Trait TypeConstructor)` impls fail coherence checks.
- **Dispatch reads every trait-typed argument**: a trait method's impl is chosen from all arguments whose declared type is the trait's type variable, joined to the most specific impl that admits them all, so `(cmp x y)` and `(cmp y x)` select the same impl.
- **Module-scoped `trait` and `impl`**:
  - `(trait ...)` and `(impl ...)` may appear inside `(module m ...)`. A module trait takes the canonical identity `m/Name` (and methods `m/method`), exported via `(export Name ...)` and imported with `(import m)` or `(import m :as alias)`.
  - Unexported traits remain private to `m`, and so do the mangled `__xat_impl_*` helpers of their impls. Impls written inside `m` or in an importing caller register under the same canonical `(m/Name Type)` key, preserving whole-program coherence across modules and `.xao` units.
- **Toolchain & verification support**:
  - Compiler, `alien-eval`, `alien-link` (`XIF1`/XAO coherence), `alien-fmt`, and `alien-render` across all 11 targets support `trait`, `impl`, and constrained generics (see [Internals: Toolchain Support](internals.md#toolchain-support-traits--constrained-generics-alien-render-alien-fmt)).
  - `alien-verify` and `alien-lean` verify monomorphized `trait`/`impl` instances (including module-scoped `m/Name` traits and pure structs/ADTs; see [Verification & Security](verification-and-security.md#2-mechanized-lean-4-extraction--alien---verify)).

### Multi-Parameter Traits and `:where` Constraints

Traits generalize to `N >= 1` distinct type parameters (`(trait (Convert a b) (convert ((x a)) -> b))`), with concrete N-ary impls (`(impl (Convert i64 str) ...)`), anchored linear parameterized impls (`(impl ((a Show) (b Show)) (Convert (pair a b) str) ...)`), index-mapped supertraits (`:super ((Convert a b) (Convert b a))`), and non-empty `:where` constraint tails on generic headers:

```lisp
(trait (Convert a b)
  (convert ((x a)) -> b))

(impl (Convert i64 str)
  (def convert ((x i64)) -> str (number-to-string x)))

(def (to-pair a b :where (Convert a b)) ((x a)) -> (pair a b)
  (cons x (convert x)))
```

- **Coherence & anchoring**: No two impls of the same trait may have target tuples that unify position-wise (checked locally and manifest-wide in `alien-link`). Parameterized impl variables must be linear (each appears once) and at least one position must be concrete or a constructor pattern (fully unanchored blanket impls are rejected).
- **Return-only parameters**:
  - A trait parameter appearing only in the return type (`b` in `convert`) is resolved from the expected type threaded through declared returns, typed `let`/`let*`/`bind` binders, typed callee parameters, annotated `lambda` returns, and constructors (`cons`, `list`, `vec`, `values`, `map`, `?`, struct/ADT constructors), or from the unique matching in-scope constraint inside a template or default method.
  - There is no unique-impl fallback: an undetermined call reports a compile error asking for an explicit expected type.
- **Header hygiene**: `:where` requires at least one constraint; other keywords are rejected as type parameters. In a constrained generic, every header type variable must appear in a parameter or return type outside projection arguments.

### Associated Types and Projections

A trait may declare associated types with `(:type Elem)` or `(:type Elem Show ...)` (single-parameter bounds), and each impl binds every associated type once with `(:type Elem T)`. Inside the trait or impl, bare `Elem` means `(Elem tp1 ... tpN)`; in constrained generics and `:where` clauses, write the explicit projection `(Elem c)` and optional equality constraints `(= (Elem c) i64)`:

```lisp
(trait (Seq c)
  (:type Elem)
  (seq-head ((xs c)) -> (? Elem))
  (seq-len ((xs c)) -> i64))

(impl (a) (Seq (list a))
  (:type Elem a)
  (def seq-head ((xs (list a))) -> (? a) (if (null xs) nil (car xs)))
  (def seq-len ((xs (list a))) -> i64 (len xs)))

(def (first-or c :where (Seq c)) ((xs c) (d (Elem c))) -> (Elem c)
  (let ((h (seq-head xs))) (if (null h) d h)))
```

- **Member namespace**: Associated type names share the program-wide trait member namespace with method names, so collisions with methods, builtin types, `record`, structs, ADTs, aliases, or macros are rejected. In modules, `(:type Elem)` exports and qualifies as `m/Elem`.
- **Binding rules**: An associated type binding must be a closed type over the impl's own variables with no uniqueness `!` annotation (concrete function effects such as `!io` and `!pure` remain valid), no undeclared effect/length/row variable, and no refined type alias.
- **Zero runtime cost**: Projections normalize statically during monomorphization under a shared work budget and active cycle detector before typechecking.

### Effect-Polymorphic Traits

A trait header may declare **effect parameters** after its type parameters, `(trait (Store s !e) ...)`, and its method clauses (and the effect slot of any `fn` type in a method signature) may name them.

Each impl binds them positionally after its type targets: `(impl (Store Mem) ...)` binds every effect parameter to `!pure`, `(impl (Store Disk !fs) ...)` to `!fs`, and `(impl (Store Db (!io !fs)) ...)` to a capability set. A parameterized impl may keep an effect parameter open when a `:where` constraint determines it.

```lisp
(trait (Store s !e)
  (store-get ((x s) (k str)) -> (? str) !e)
  (store-put ((x s) (k str) (v str)) -> s !e))

(struct Mem (m (map str str)))
(struct Disk (dir str))
(struct (Cached s) (inner s) (hot (map str str)))

(impl (Store Mem)
  (def store-get ((x Mem) (k str)) -> (? str) (get (Mem-m x) k))
  (def store-put ((x Mem) (k str) (v str)) -> Mem (make-Mem (put (Mem-m x) k v))))

(impl (Store Disk !fs)
  (def store-get ((x Disk) (k str)) -> (? str) !fs (read-file (cat (Disk-dir x) "/" k)))
  (def store-put ((x Disk) (k str) (v str)) -> Disk !fs (progn (write-file (cat (Disk-dir x) "/" k) v) x)))

(impl (s !e :where (Store s !e)) (Store (Cached s) !e)
  (def store-get ((x (Cached s)) (k str)) -> (? str) !e
    (let ((h (get (Cached-hot x) k))) (if h h (store-get (Cached-inner x) k))))
  (def store-put ((x (Cached s)) (k str) (v str)) -> (Cached s) !e
    (make-Cached (store-put (Cached-inner x) k v) (put (Cached-hot x) k v))))

(def (lookup a !e :where (Store a !e)) ((st a) (k str)) -> str !e
  (let ((v (store-get st k))) (if v v "")))

(def main () -> str (lookup (store-put (make-Mem (map)) "k" "v1") "k"))
```

- **Declarations**: effect parameters follow the type parameters (at least one type parameter is required), carry no trait constraints and are declared once. A method clause may name only capabilities, `!pure` and the trait's declared effect parameters (`Trait error: undeclared effect variable !x in method m of trait t`), and an effect parameter no method uses is rejected.
- **Normal form**: effect clauses compare as sorted, de-duplicated capability sets with `!pure` dropped, so `(!e !io)` with `!e := !pure` is `!io`. Each impl method must declare the trait's clause under the impl's effect substitution.
- **Variance**: each effect parameter is covariant when it occurs only in method clauses, returned `fn` types and builtin containers of them, contravariant when only in `fn` parameter types, and invariant when both, when it is an argument of a user `struct`, `data` or `dyn` type (whose own parameter may be contravariant), or when it is passed to a supertrait.
- **Supertraits**: a `:super` entry may pass effect arguments after its type arguments, `(trait (Sub s !e) :super (Base s !e) ...)`, naming capabilities or the declaring trait's own effect parameters. A template constrained by `:where (Sub a !e)` then calls `Base` methods at the mapped effects.
- **Coherence**: effect arguments never take part in overlap, so one `(Trait, Types)` instance has exactly one effect set. A concrete impl may not use an effect variable, a parameterized impl's effect parameters must each be determined by a `:where` constraint, and the shorthand `(a Store)` on an effect-parameterized trait is rejected in favor of `:where (Store a !e)`.
- **Constraints and specialization**:
  - `:where (Store a E)` with a concrete `E` is checked against the instance's effects by the parameter's variance (subset, superset or equality).
  - A header effect parameter named in a constraint is **determined**: each specialization substitutes the instance's effects for it, so `(lookup (make-Mem ...) k)` calls a pure `lookup__xat_mem` and `(lookup (make-Disk ...) k)` an `!fs` `lookup__xat_disk` that a pure caller cannot call. Specialization names stay type-only; the template's abstract check copy keeps the parameter symbolic.

### `dyn` Existentials (`dyn`, `pack-dyn`)

`(dyn Trait)`, `(dyn (Trait E ...))`, and `(dyn (Seq (= (Elem) i64)))` are runtime trait objects over an **object-safe** trait:
- **Object safety:** Exactly one type parameter, every method takes `Self` first and nowhere else, every referenced associated type is bound in `dyn`, and supertraits are object-safe. Missing effect args default to `!pure` (`!dyn` is never allowed).
- **Explicit packing:** Built only via `(pack-dyn spec expr)` (checked by effect variance and associated-type equality); no implicit coercion and no cast from `any`.

```lisp
(trait (Source s !e)
  (read-key ((x s) (k str)) -> (? str) !e))

(struct Mem (m (map str str)))
(struct Disk (dir str))

(impl (Source Mem)
  (def read-key ((x Mem) (k str)) -> (? str) (get (Mem-m x) k)))

(impl (Source Disk !fs)
  (def read-key ((x Disk) (k str)) -> (? str) !fs (read-file (cat (Disk-dir x) "/" k))))

(def total ((xs (list (dyn (Source !fs)))) (k str) (acc i64)) -> i64 !fs
  (if (null xs) acc
      (total (cdr xs) k (+ acc (len (or (read-key (car xs) k) ""))))))

(def main () -> i64 (!io !fs)
  (progn (write-file "/tmp/dyn_demo_k" "hello")
    (total (list (pack-dyn (Source !fs) (make-Mem (map "dyn_demo_k" "abc")))
                 (pack-dyn (Source !fs) (make-Disk "/tmp")))
           "dyn_demo_k" 0)))
```

- **Representation**: one immutable vector per pack, `#(tag self thunk ...)`, slot 0 the tag of an unnameable metadata-only struct, slot 1 the receiver and one statically allocated thunk per method in depth-first pre-order over the supertraits (first visit wins). Zero new runtime tags; a forged value reaching a `dyn`-typed boundary fails the struct header guard.
- **Effects**: each `dyn` call is charged its method's effects at the `dyn` type's effect arguments (each thunk declares only its own method's effects), packing never needs `!dyn`, and a module that packs an effectful instance publishes its escape flag (`EFF_ESCAPE`) so an untyped dynamic call elsewhere still needs `!dyn` (or fails to link across units). `(dyn (Source !pure))` flows into `(dyn (Source !fs))` exactly when the effect parameter is covariant.
- **Opacity**:
  - A `dyn` value supports only trait method calls, passing, storing and returning (as a list or vector element or a map value).
  - Structural readers and comparisons (`at`, `vec-ref`, `elt`, `nth`, `len`, `vec-len`, `equal`, `eq`, `hash`, ...), keyed operations with it as the target or key (`put`, `get`, `has`, `del`, `vec-set`, a `map` literal key), and the same uses through a union or optional are rejected (`dyn values are opaque; call a trait method of t`). Inside a function generic in the value's type the value is simply abstract.
- **Packing in lambdas and templates**: `pack-dyn` inside a `lambda` still needs no `!dyn`; inside a constrained template the operand's type variable must carry the trait.
- **Packing from macros**:
  - A quasiquote template is data, so a `defmacro` (top level or module-scoped, imported with or without `:as`) may emit `` `(pack-dyn Get ,e) `` or take the trait as an argument, `` `(pack-dyn ,tr ,e) ``.
  - The trait is resolved and checked where the expansion lands, so an unknown trait still fails there (`unknown trait nope in a dyn type`), and a quasiquoted `pack-dyn` in ordinary code is plain list data. A forged dyn tag (`|__struct_ dyn:...|`) is rejected inside a template exactly as in quoted data.
- **Proof tools**: `--verify` and `--verify-native` verify pure code over `dyn` values by closing the world over every `pack-dyn` in the program, failing closed where that set is not determined (see [Verification & Security: Closed-world `(dyn Trait)`](verification-and-security.md#1-contracts--inline-refinements)).

### Typed Structural Records (`record`)

`(record (:host str) (:port Port) (:timeout :opt i64))` types a persistent 32-way HAMT map with interned keyword keys and per-field static types, with zero new runtime tags. `record` is a reserved builtin type name (it remains legal as a function name).

```lisp
(type Port (i64 p (and (>= p 1) (<= p 65535))))
(type Config (record (:host str) (:port Port) (:tls (? bool)) (:timeout :opt i64)))

(def (with-host r) ((cfg (record (:host str) &open r)) (h str)) -> (record (:host str) &open r)
  (put cfg ':host h))
```

- **Required, optional, and open fields**: `(:k T)` requires key `:k` with value type `T`. `(:k :opt T)` allows `:k` to be absent or present with value `T` (distinct from `(:k (? T))`, which requires `:k` to be present with `T` or `nil`). Records are closed (exact key set) by default; trailing `&open` admits extra keys, and `&open r` binds a header row variable with lacks checks so `with-host` returns the caller's exact record shape. Field order is irrelevant; duplicate keys and nesting deeper than 16 levels are rejected.
- **Literal vs declared records**: A non-empty `(map ':k1 v1 ...)` literal with all-distinct quoted keyword keys infers a growable closed literal record (`put` extends or replaces keys functionally; `del` removes keys functionally). A record type from an annotation is rigid: unknown-key `get`/`put`, wrong value types, and deleting a required key are static errors. `(has r ':k)` narrows an optional field to required in the true branch (dropped on `setq` or unique consumption).
- **Gradual boundaries and runtime guards**:
  - Untyped values (`any`, bare `map`) cast into a record only at guarded boundaries (function/lambda params/returns, struct/ADT fields), never at unguarded `let`/`let*`/`bind`/`match`/`setq`, inside containers, into `&open r`, or when any field claims an effect.
  - Guards check `mapp`, required keys, present optional field values, and exact map length for closed records. Under `--check-contracts`, refined field aliases, inline field refinements (`(:port (i64 p (> p 0)))`), parameterized record aliases, and nullable/optional refined fields generate parameter `requires` and return `ensures` (skipping absent optional keys).
- **Unique FBIP records (`!record`)**: `(!record ...)` is a top-level affine unique record backed by `!map`. `put` updates in place (`rt_fbip_map_put`), while `del` uses persistent `rt_b_map_del` and transfers ownership of the unique handle.

### Renderer and Formatter Mapping (`alien-render`, `alien-fmt`)

`alien-render` maps Alien's extended type system across all 11 targets (Alien-H, Python, JS, TypeScript, Rust, Go, Erlang, C++20, Swift, Kotlin, and `compact`).

Covered constructs include closed unions, singleton symbol types and their exhaustive `case`, typed actor handles, typed `&rest` parameters, effect-parameterized declarations, length-indexed vectors (literal and length-variable), refinement types and refined `struct`/`data` fields, the exact numeric types `int` and `num`, the `trait` extensions (`:super` supertraits, default methods, parameterized impls), multi-parameter `trait` / `:where` / associated types, and structural `record` / `!record` types:

- **`(or T1 T2)`:**
  - **Python:** `T1 | T2`
  - **JS (JSDoc):** `(T1 | T2)`
  - **TypeScript:** `T1 | T2`
  - **Rust:** `AlienVal<(T1, T2)>`
  - **Go:** `any /* T1 | T2 */`
  - **Erlang:** `T1 | T2`
  - **C++20:** `AlVal /* T1 | T2 */`
  - **Swift:** `Any /* T1 | T2 */`
  - **Kotlin:** `Any? /* T1 | T2 */`
  - **compact:** `(or T1 T2)` preserved
- **`(pid M)`:**
  - **Python:** `Pid[M]`
  - **JS (JSDoc):** `Pid<M>`
  - **TypeScript:** `Pid<M>`
  - **Rust:** `Pid<M>`
  - **Go:** `AlPid[M]`
  - **Erlang:** `pid()` (message type erased)
  - **C++20:** `AlPid<M>`
  - **Swift:** `Any /* pid<M> */`
  - **Kotlin:** `Any? /* pid<M> */`
  - **compact:** `(pid M)` preserved
- **`&rest (xs (list T))`:**
  - **Python:** `*xs: T`
  - **JS (JSDoc):** `...xs`
  - **TypeScript:** `...xs: readonly T[]`
  - **Rust:** `xs: Vec<T>`
  - **Go:** `xs ...T`
  - **Erlang:** `Xs` (callers pack the tail into one list)
  - **C++20:** `const std::vector<T>& xs`
  - **Swift:** `_ xs: T...`
  - **Kotlin:** `vararg xs: T`
  - **compact:** preserved verbatim
- **`(Router !io)` (from `(struct (Router !e) ...)`):**
  - **Python:** `Router`
  - **JS (JSDoc):** `Router`
  - **TypeScript:** `Router`
  - **Rust:** `Router`
  - **Go:** `Router`
  - **Erlang:** `router()`
  - **C++20:** `Router`
  - **Swift:** `Router`
  - **Kotlin:** `Router`
  - **compact:** `(Router !io)` preserved
- **`(Route str i64 !io)`:**
  - **Python:** `Route[str, int]`
  - **JS (JSDoc):** `Route<string, bigint>`
  - **TypeScript:** `Route<string, bigint>`
  - **Rust:** `Route<String, i64>`
  - **Go:** `Route[string, int64]`
  - **Erlang:** `route(string(), integer())`
  - **C++20:** `Route<std::string, int64_t>`
  - **Swift:** `Route<String, Int64>`
  - **Kotlin:** `Route<String, Long>`
  - **compact:** `(Route str i64 !io)` preserved
- **`(vec T N)`:**
  - **Python:** `Annotated[list[T], N]`
  - **JS (JSDoc):** `Array<T>`
  - **TypeScript:** `readonly T[] /* len=N */`
  - **Rust:** `[T; N]`
  - **Go:** `[]T /* len=N */`
  - **Erlang:** `list(T)` (lists carry no length)
  - **C++20:** `std::vector<T> /* len=N */`
  - **Swift:** `[T] /* len=N */`
  - **Kotlin:** `List<T> /* len=N */`
  - **compact:** `(vec T N)` preserved
- **`(f64-vec N)`:**
  - **Python:** `Annotated[list[float], N]`
  - **JS (JSDoc):** `Float64Array`
  - **TypeScript:** `Float64Array /* len=N */`
  - **Rust:** `[f64; N]`
  - **Go:** `[]float64 /* len=N */`
  - **Erlang:** `list(float())`
  - **C++20:** `std::vector<double> /* len=N */`
  - **Swift:** `[Double] /* len=N */`
  - **Kotlin:** `DoubleArray /* len=N */`
  - **compact:** `(f64-vec N)` preserved
- **`'ok`:**
  - **Python:** `Literal["ok"]`
  - **JS (JSDoc):** `"ok"`
  - **TypeScript:** `"ok"`
  - **Rust:** `Symbol /* 'ok */`
  - **Go:** `AlSym /* 'ok */`
  - **Erlang:** `ok`
  - **C++20:** `AlSym /* 'ok */`
  - **Swift:** `String /* 'ok */`
  - **Kotlin:** `String /* 'ok */`
  - **compact:** `'ok` preserved
- **`(or 'get 'post 'put 'delete)`:**
  - **Python:** `Literal["get", "post", "put", "delete"]`
  - **JS (JSDoc):** `("get" | "post" | "put" | "delete")`
  - **TypeScript:** `"get" | "post" | "put" | "delete"`
  - **Rust:** `Symbol /* 'get | 'post | 'put | 'delete */`
  - **Go:** `AlSym /* 'get | ... */`
  - **Erlang:** `get | post | put | delete`
  - **C++20:** `AlSym /* 'get | ... */`
  - **Swift:** `String /* 'get | 'post | 'put | 'delete */`
  - **Kotlin:** `String /* 'get | 'post | 'put | 'delete */`
  - **compact:** preserved verbatim
- **`(f64-vec N)` with a header length variable:**
  - **Python:** `Annotated[list[float], "N"]`
  - **JS (JSDoc):** `Float64Array`
  - **TypeScript:** `Float64Array /* len=N */`
  - **Rust:** `Vec<f64> /* len=N */`
  - **Go:** `[]float64 /* len=N */`
  - **Erlang:** `list(float())`
  - **C++20:** `std::vector<double> /* len=N */`
  - **Swift:** `[Double] /* len=N */`
  - **Kotlin:** `DoubleArray /* len=N */`
  - **compact:** `(f64-vec N)` preserved
- **`(type Port (i64 p (and (>= p 1) (<= p 65535))))`:**
  - **Python:** `type Port = Annotated[int, "refine p: ..."]`
  - **JS (JSDoc):** `/** @typedef {bigint} Port */`
  - **TypeScript:** `export type Port = bigint /* refine p: ... */;`
  - **Rust:** `pub type Port = i64 /* refine p: ... */;`
  - **Go:** `type Port = int64 /* refine p: ... */`
  - **Erlang:** `% refine p: ...` line above `%% -type port() :: integer().`
  - **C++20:** `using Port = int64_t /* refine p: ... */;`
  - **Swift:** `typealias Port = Int64 /* refine p: ... */`
  - **Kotlin:** `typealias Port = Long /* refine p: ... */`
  - **compact:** preserved verbatim
- **`int`:**
  - **Python:** `int`
  - **JS (JSDoc):** `bigint`
  - **TypeScript:** `bigint`
  - **Rust:** `AlienInt` (`i128` alias)
  - **Go:** `AlInt` (`int64` alias)
  - **Erlang:** `integer()`
  - **C++20:** `AlInt` (`int64_t` alias)
  - **Swift:** `Int`
  - **Kotlin:** `Long`
  - **compact:** `int` preserved
- **`num`:**
  - **Python:** `int | float`
  - **JS (JSDoc):** `(bigint | number)`
  - **TypeScript:** `(bigint | number)`
  - **Rust:** `AlienNum` (enum)
  - **Go:** `any`
  - **Erlang:** `number()`
  - **C++20:** `AlVal`
  - **Swift:** `Any`
  - **Kotlin:** `Any?`
  - **compact:** `num` preserved
- **`(trait (Ord a) :super (Eq a) ...)`:**
  - **Python:** `class Ord[A](Eq[A], Protocol)`
  - **JS (JSDoc):** `@see Eq` supertrait lines
  - **TypeScript:** `interface Ord<A> extends Eq<A>`
  - **Rust:** `pub trait Ord: Eq`
  - **Go:** supertrait impls embedded with type arguments
  - **Erlang:** `% Supertraits:` note
  - **C++20:** `concept Ord = Eq<A> && requires ...`
  - **Swift:** `protocol Ord`
  - **Kotlin:** `interface Ord<A>`
  - **compact:** `:super` preserved
- **`(def m ...)` default in a `trait`:**
  - **Python:** concrete `Protocol` method
  - **JS (JSDoc):** frozen `OrdDefaults` object
  - **TypeScript:** `export const OrdDefaults`
  - **Rust:** default method in the trait
  - **Go:** `OrdDefaults[A]` struct embedded by each impl
  - **Erlang:** `% -optional_callbacks` plus default function
  - **C++20:** constrained template default
  - **Swift:** private `ordDefaultM` helper + forwarding method
  - **Kotlin:** private `ordDefaultM` helper + forwarding method
  - **compact:** preserved verbatim
- **`(impl ((a Ord)) (Ord (list a)) ...)`:**
  - **Python:** `class Ord_list_a[A: Ord]`
  - **JS (JSDoc):** `@template` on the frozen impl object
  - **TypeScript:** generic factory returning `Ord<readonly A[]>`
  - **Rust:** `impl<A: Ord + Clone> Ord for Vec<A>`
  - **Go:** explicitly instantiated generic impl struct
  - **Erlang:** guard-based dispatch plus `% requires:` notes
  - **C++20:** constrained template overloads
  - **Swift:** top-level `func` methods over `[A]`
  - **Kotlin:** top-level `fun` methods over `List<A>`
  - **compact:** preserved verbatim
- **`(trait (Convert a b) (:type Elem) ...)`:**
  - **Python:** `class Convert(Protocol[A, B, Elem])`
  - **JS (JSDoc):** `@template A, B, Elem` frozen witness
  - **TypeScript:** `interface Convert<A, B, Elem>`
  - **Rust:** `pub trait Convert<B> { type Elem; ... }`
  - **Go:** `type Convert[A any, B any, Elem any] interface`
  - **Erlang:** `% trait Convert(A, B)` + `% type Elem`
  - **C++20:** `template <typename A, typename B> struct Convert;`
  - **Swift:** `protocol Convert { associatedtype A; associatedtype B; associatedtype Elem }`; witness `enum Convert_i64_str: Convert`
  - **Kotlin:** `interface Convert<A, B, Elem>`; `object ConvertI64Str : Convert<Long, String>`
  - **compact:** preserved verbatim
- **`(record (:host str) (:timeout :opt i64) &open r)`:**
  - **Python:** `Annotated[dict[Any, Any], "record ... open"]`
  - **JS (JSDoc):** `Map<symbol, *>`
  - **TypeScript:** `ReadonlyMap<unknown, unknown>` (closed: `AlRecord<{...}>`) with typed accessors
  - **Rust:** `HashMap<Val, Val> /* record ... */`
  - **Go:** `map[any]any /* record ... */`
  - **Erlang:** `#{':host' := string(), ':timeout' => integer(), _ => term()}`
  - **C++20:** `AlMap /* record ... */`
  - **Swift:** `[AnyHashable: Any] /* record ... */`
  - **Kotlin:** `Map<Any, Any?> /* record ... */`
  - **compact:** preserved verbatim

Swift and Kotlin (two of the 10 human syntaxes) map multi-parameter traits and records to `protocol Convert { associatedtype A; associatedtype B; associatedtype Elem; ... }` / witness `enum Convert_i64_str: Convert` / `[AnyHashable: Any] /* record ... */` (Swift) and `interface Convert<A, B, Elem>` / `object ConvertI64Str : Convert<Long, String>` / `Map<Any, Any?> /* record ... */` (Kotlin).

**Range limits of the `int` views:**
- **Python, JS, TS, Erlang:** Exact arbitrary-precision integers.
- **Rust (`AlienInt` = `i128`):** Checked arithmetic panics past `i128`; larger literals fail compilation.
- **C++20 / Go (`AlInt` = `int64_t` / `int64`):** Checked arithmetic throws `std::overflow_error` (C++) or panics (Go) past 64-bit bounds. Each target preamble states its limit so views never silently truncate.

**Mixing exact and floating point in a `num`.** A `num` holds either an exact integer or an `f64`, and mixing the two in arithmetic is a type error in Alien itself (`(+ 1 2.5)` fails with `Expected integer`).

Each view reproduces that failure rather than silently coercing: a `TypeError` in JS, TS and Python, `badarith` in Erlang, a panic in Rust and Go, and `std::domain_error` in C++20. Only `+`, `-` and `*` route through the checked helpers (`/` and `mod` are unchanged), and the exact-integer side of a `num` carries the same range limits as `int` in Rust, C++20 and Go.

The Rust `AlienInt` alias and `AlienNum` enum, and the C++20 and Go `AlInt` aliases, are emitted only in files whose types or calls actually use them, never because the name appears in a comment or a string literal.

Rust and Erlang have no variadic calls, so a call to a variadic function packs its trailing arguments into the single tail argument those views declare (`sum_all(1, vec![2, 3])`, `sum_all(1, [2, 3])`); Python, JS, TS, and Go call such functions natively.

Effect arguments are erased in every target view because they have no value representation, while the `compact` view preserves the source spelling. Targets whose type system cannot carry a length (TypeScript, Go, C++20) keep it in a `/* len=N */` comment, Python uses `Annotated`, and Rust lowers a **literal** length-indexed vector to a native fixed-size array.

**Record/type patterns & optional bindings:**
- Record patterns render as map-kind + key-presence tests (defaults compute only when absent); type patterns render as target runtime tests (`(: n i64)` preserves 61-bit range in Python `type(v) is int and -(1 << 60) <= v < (1 << 60)`, JS/TS `bigint` range, and Erlang `is_integer` bounds).
- Typed matches fall through to the target's `Match failure` error; `if-some`/`if-match` render as native optional bindings (`if let`, `?.let`, `case ... of nil`).
- Unexpressible constructs report `render: <construct> is not supported in <target>` instead of emitting wrong code (Erlang string type patterns; erased universal-value arithmetic in Rust/Go/Swift/Kotlin). `alien-fmt` keeps record patterns inline when they fit (else one field per line) and `(: p T)` inline.

**Length variables & refinement views:** Three details are worth knowing when reading these views:

- **Length variables are erased from generic parameter lists:**
  - `(def (dot N) ((a (f64-vec N)) (b (f64-vec N))) -> f64 ...)` erases `N` from target generics (surviving as `/* len=N */` or Python `Annotated[..., "N"]`) so call sites stay valid in Rust/Go.
  - Only pure length-slot params are erased (`(def (pick a N) ...)` keeps `A` and erases `N`); Rust keeps `Vec<f64> /* len=N */` rather than `const N: usize` arrays.
- **JavaScript carries no `/* len=N */` and no refinement comment.** JS types live only inside `/** ... */` JSDoc, where a nested `*/` would close the comment, so the JS view drops them exactly as it already drops a literal `len=4`.
- **Erlang carries a refinement only above a `type` alias.** Erlang has no block comment and no inline comment, so a nested type position cannot hold one; an alias gets a `% refine ...` line, and a `struct` or `data` field refinement renders as the bare base type. Erlang is the one target whose own type language expresses singleton unions natively, as the atom union `get | post | put | delete`.

Python, JS and TypeScript spell a singleton union as a string literal union because those views already spell the `sym` type as `str` / `string`, while symbol values are `_AlSym` and `Symbol.for(...)`. Rust, Go and C++20 keep `Symbol` / `AlSym` and carry the member list in a comment.

`alien-fmt` formats all of these constructs idempotently and never folds or discovers macros out of them, including `:super` clauses, default trait methods, parameterized and N-ary `impl` headers, `(:type ...)` entries, `:where` constraints (wrapped one per line under the first when over budget), and `(record ...)` / `(!record ...)` types (wrapped one field per line with `&open [r]` last).

For the 11-target `alien-render` mapping and `alien-fmt` guarantees covering `trait`, `impl`, associated types, records, and constrained generic headers, see [Compiler Internals: Toolchain Support for Traits & Constrained Generics](internals.md#toolchain-support-traits--constrained-generics-alien-render-alien-fmt).

### Opt-In Strict Typing (`--strict-types`)

`--strict-types` sits at the opposite end of Alien's checking continuum from `--no-typecheck`:

```text
--eval-fast / --fast  <->  --no-typecheck  <->  default gradual typing  <->  --strict-types  <->  --check-contracts / --verify / Lean 4
```

When `--strict-types` is passed, the compiler enforces complete static annotations across all user code:

- **Explicit user signatures**: Rejects any unannotated parameter or missing `-> RetType` on user `def`/`def-`/`defun`/`defun-local` definitions.
- **Macro expansion**: Macro bodies and helpers used only at expansion time run in a capability-free scratch compile without `--strict-types`. Definitions that remain in the expanded program, including definitions emitted by macros, still have to pass strict typing. Source names cannot opt a program out of strict checking.
- **No `any` escape hatch**: Rejects explicit `any` or `t` in user signatures, `struct`/`data` fields, `(type ...)` targets, and inline `let`/`bind`/`lambda` annotations.
- **No unparameterized containers or generics**: Rejects bare `vec`, `vector`, `list`, `map`, `pair`, `pvec`, `fn`, `function`, `future`, `tuple`, `pid`, and unparameterized generic user types (requiring e.g. `(vec i64)`, `(map str i64)`, `(fn (i64) i64 !pure)`, `(future i64)`, `(pid Msg)`, `(Option i64)`).
- **No unconstrained untyped lambdas**: Requires explicit parameter types on `lambda` unless every parameter type is constrained by a concrete expected `(fn (E ...) R)` context.
- **No bare `fn` joins**: Rejects a branch join of two functions whose parameter types admit no common argument (`(if c f1 f2)` of `f1 ((x i64))` and `f2 ((x str))`): the gradual result, a bare `fn`, would check no argument of its calls.
- **CLI compatibility**: Conflicts with `--no-typecheck`. Supported across `alien` (`-O1`, `-O2`, both targets), `alien-run` (separate `strict` cache key), warm daemon RPC (`--fast`, `--eval-fast`), `--jit-aln`, `--sandbox`, `--safe-jit`, `--emit-air`/`--emit-air-l`, `--verify`, and `--verify-native`. See [CLI & Tooling: `--strict-types` Reference & Compatibility](cli-and-tooling.md#--strict-types-reference--compatibility).

### Type Aliases (`type`)

`(type Alias Target)` and parameterized `(type (Alias tp1 ...) Target)` define zero-cost type synonyms:

```lisp
(type Score i64)
(type Env (map str i64))
(type (Table v) (map str v))
(type (Predicate a) (fn (a) bool))

(struct Player (s Score))   ; still unboxed RAW_I64_STRUCT!
```

TypeScript rendering (`--render ts`):

```ts
export type Score = bigint;
export type Env = ReadonlyMap<string, bigint>;
export type Table<V> = ReadonlyMap<string, V>;
export type Predicate<A> = ((a0: A) => boolean);

export interface Player {
  readonly s: Score;
}
```

- **Zero runtime cost & raw-struct preservation**: Aliases expand before `struct` and `data` lowering, so numeric aliases like `(type Score i64)` or `(type Coord f64)` preserve unboxed `RAW_I64_STRUCT` and `RAW_F64_STRUCT` storage.
- **Static validation**: Expansion is capture-avoiding and statically rejects cyclic aliases, arity mismatches, and collisions with existing types or builtins.
- **Modules & interfaces**: Type aliases can be defined in `(module ...)` blocks, listed in `(export ...)`, imported qualified or unqualified (e.g., `(mt/MTable mt/MScore)`), and serialized through `XIF1` interfaces.

### Refinement Type Aliases (`type` with a binder)

A type alias may carry a predicate over a binder, which makes it a **refinement alias**: the alias still compiles
to its base type, and every binder annotated with it gains the predicate as a contract.

```lisp
(type Port (i64 p (and (>= p 1) (<= p 65535))))
(type Port2 (i64 p (>= p 1) (<= p 65535)))   ; several predicates mean their conjunction
(type NonNeg (i64 n (>= n 0)))
(type NonEmptyStr (str s (> (len s) 0)))
(type PrivPort (Port p (<= p 1023)))         ; chained: conjoins Port's predicate with its own
```

- **Desugaring**: `(def f ((x Port)) -> Port body)` keeps the base type `i64` on both sides and synthesizes
  `(requires (and (>= x 1) (<= x 65535)))` for the parameter and `(ensures (and (>= result 1) (<= result 65535)))`
  for the return, by capture-avoiding substitution of the binder. It runs before type-alias expansion, and so
  before contract lowering, on `def`, `def-`, `defun`, `defun-local` and `lambda`.
- **Stacking**: an inline refinement written on a refined alias conjoins both predicates, so
  `(def f ((x Port (> x 1023))) ...)` requires the port range **and** the extra bound. A two-element return over a
  refined type checks both as well: `-> (Port (< result 100))`, `-> ((i64 q (> q 0)) (< result 10))` and a nullable
  `-> ((? Port) pred)` head conjoin the head's predicate ahead of `pred`, on trait methods too. Its predicate slot
  holds a call form or the bare `result`: any other atom leaves the annotation the type application it spells, so
  `-> (Port i64)`, `-> (Port "hello")`, `-> (Port x)` and `-> ((i64 q (> q 0)) b)` are rejected in every build and
  tool, on a `lambda` and a trait method too. A quoted datum is a singleton type, never a predicate, so
  `-> (Port 'foo)` and `-> (i64 'foo)` are rejected as well. Only a 0-arity type named `result` makes `result` a
  type argument: beside a parameterized `(Result a e)`, as `lib/result.aln` declares, `-> (Port result)` is the
  refinement.
- **Grammar**: `(Base binder pred ...)`, at least one predicate, each predicate a call form. `Base` is a symbol
  naming an atomic type, a 0-arity declared type or another alias, never a type that takes arguments, so
  `(map k (vec k))` and `(fn (a) bool)` stay ordinary type applications. The binder is a plain variable symbol
  scoped per declaration (not a nominal `struct`/`data` name, builtin, or type parameter, so sibling and
  chained aliases such as `(type P (i64 p (>= p 1)))` and `(type Q (i64 p (<= p 10)))` coexist cleanly across
  the compiler, `alien-verify`, `alien-lean`, and `alien-opt`).
- **Generic scopes**: a type parameter of the enclosing generic `def`, `struct` or `data`, `trait` or parameterized
  `impl` always names that parameter, even where a refined alias shares its spelling: beside
  `(type E (i64 p (even-p p)))`, `(def (id E) ((x E)) -> E x)` gets no `even-p` contract, and a type parameter is
  never a refinement `Base` or binder. Under `(def (f E) ...)` the spec `(i64 E (> E 0))` is the type application it
  spells and is rejected for its arity wherever it is written: a return, a `list` / `fn` / `?` / `values` argument,
  a field, an alias body or a typed `let` / `bind` binder alike, inside an inline spec's predicate too. A generic
  struct's parameter is no type parameter of a plain `def`, where the same spec is a refinement. A generic alias
  `(type (W a) ...)` carries no refinement, so `(W i64)` is its plain expansion. Only a declaration opens type
  parameters: a top-level form or a member of an `impl` / `trait` body. In an expression, `(data (+ 0 E) ...)` or
  `(type ...)` calls a local of that name, and its arguments are ordinary code with every guard and check.
- **Validation**: a cyclic refined alias, a non-variable binder, and a predicate that names a refined, record,
  container or plain alias (it would re-enter the alias being expanded, or its own check would go unlowered) are all
  rejected. The field specs of a record alias `(type E (record ...))`, its container fields included, may name a
  refined alias, as in `(:k (i64 p (let (((z Even) p)) t)))`, or a container alias, whose check then runs wherever `E`
  is checked (a `let`, `bind` or `lambda` binder included), but no record alias, `E` itself included, and no container
  alias that reaches one; the element specs of a container alias may name a refined alias but no container or record
  alias. An alias whose types reach it again (`(:next :opt (? L))` in `L`, `(type A (map str A))`) is the cyclic alias
  it spells, while one an alias reaches twice (`X` in `(type A (map X X))`) is no cycle.
  Predicates are ordinary pure expressions, so an effectful call inside one fails the capability check instead of
  smuggling an effect into a contract. A predicate reads only its binder, the names it binds itself and function
  names: any other free value name would read whatever the use site binds under it, so it is rejected, inside a
  container, nullable or record alias target too, inside the spec of a nested `lambda` parameter or return (through any
  `(? ...)`, the fields of a `(record ...)`, the elements of a container, an inline `(x T pred)` slot and the predicate
  of a two-element `-> (Port (= result y))` return) and of a typed `let` / `let*` / `par-let` / `bind` / `mv-let`
  binder too. The capture check reads the binders of `let`, `let*`, `par-let`, `lambda`, `bind`, `mv-let`, `case`,
  `match` and `recv-match` (a pattern variable is a binder, a literal or constructor is not); a form it does not model,
  such as `for`, has all of its arguments read as expressions, so its binder is a free name and fails closed. The
  field specs of a record alias take the same check, since the alias is expanded at every use site, and a generic
  record alias's field specs are checked against its type parameters at the declaration: a nested binder `a` under
  `(type (R a) ...)` is rejected for its arity there, whether or not `R` is used.
- **Use-site hygiene**: an alias predicate runs where its contract is checked, so no local binding there may share
  the name of a function it calls: a parameter, a field, a `lambda` binder, or a typed `let` / `let*` / `par-let` /
  `bind` / `mv-let` binder named `even-p` beside an `Even` annotation is rejected ("rename that local"). Each binder is
  checked under the names its check sees: a parallel `let` binder under the outer scope and itself, a `let*` binder
  under the binders before it, and a `bind` variable under all of the variables. An inline spec's predicate is code
  checked the same way, through any `(? ...)`, the fields of a `(record ...)`, the elements and keys of a container,
  and both halves of a two-element `(T pred)` return: a refined `lambda` or typed binder nested in it may not call a
  local of the enclosing scope either. A record field typed with a refined alias,
  `(r (record (:port Even)))`, is checked as `(x Even)` is, and so are a container whose element or key type is one,
  `(v (vec Even))`, every element check of a container alias, `(v Evens)`, and a refined `lambda` or typed binder
  nested in a record alias's field specs or a container alias's element specs wherever a binder is typed with the
  alias; the calls a record alias's field
  specs make directly, and an element check a write into a refined container runs at the write, are not yet (see
  [Known Issues](internals.md#known-issues--open-work)).
- **Where a refinement is carried**: `def` / `def-` / `defun` / `defun-local` parameters and returns (including
  nullable `(? Port)` and multi-value returns `-> (values Port Port)`), `impl` method parameters and returns, `trait`
  required and default method parameters and returns, `lambda` parameters and returns, typed `let` / `let*` / `bind` /
  `mv-let` binders, and `struct` / `data` fields. Nullable `(? Port)` is also proved in `alien-verify` and
  `alien-lean`.
- **Container elements**: a refined element (or map key) type in `(list Port)`, `(vec Port)`, `(pvec Port)`,
  `(map K Port)`, `(map Port V)`, a length-indexed `(vec Port 4)`, a nested or nullable container
  (`(vec (list Port))`, `(? (list (? Port)))`), an inline element spec (`(list (i64 q (> q 10)))`) or a container
  alias, chained or nullable (`(type Ports (vec Port))`, `(type MorePorts Ports)`, `(type OptPorts (? (vec Port)))`),
  checks every element in each of the positions above, through a tail-recursive all-elements loop the desugaring
  appends (`__xa_ref_all_list`, `__xa_ref_all_vec`, `__xa_ref_all_pvec`, `__xa_ref_all_map`). A write into a tracked
  refined container or record (`vec-set`, `vec-push`, `vec-append`, `put`, `map-put`, `pvec-set`, `pvec-push`,
  `map-merge`, also through `funcall`) checks the written element and key the same way on parameters, typed
  `let` / `lambda` / `bind` binders, untyped `let` aliases, chained container/record updates (`del`, `map-del`,
  `vec-take`, `vec-drop`, `vec-sub`, `vec-tail`, `reverse`, `cdr`), element/field reads (`at`, `vec-ref`,
  `vec-get-or`, `pvec-ref`, `pvec-get-or`, `get`, `get-or`, `map-get`, `map-get-or`, `car`, `list-head-or`,
  `nth`), and control-flow or binding receivers (`progn`, `with-arena`, `if`, `cond`, `case`, `match`, `or`, `and`,
  `when`, `unless`, `let`, `let*`, `par-let`, `bind`, `mv-let`, `if-some`, `when-some`, `if-match`, `when-match`)
  whose non-bottom branches agree on the refined type; a value written through any other receiver expression is
  checked at the next refined boundary it reaches. The check runs on
  every call, self-recursive calls included, so a recursive walk over a refined list costs quadratic time under
  `--check-contracts`. A refined element inside a unique `(!vec Port)` / `(!map K Port)` is rejected.
- **Compound types (`pair`, `tuple`, `or`)**: refined members inside `(pair A B)`, `(tuple T0 ...)`, and closed
  unions `(or T0 ...)` are checked deeply under `--check-contracts` across all native, Wasm32, and `alien-eval`
  targets, with nominal struct/ADT members dispatched ahead of `vec`/`tuple` members and DAG-shaped compound
  aliases memoized into internal helpers. Because erased `(newtype ...)` wrappers share their underlying base
  runtime representation, two erased newtypes over the same base cannot be distinguished from one another inside a
  runtime `(or ...)` union contract check.
- **Trait methods**: a refinement on a required `(m ((x T) ...) -> R)` or default `(def m ...)` trait method
  becomes a `requires` / `ensures` clause the trait carries onto every impl of the method, written or inherited,
  whose signature is compared with the base types. The clause runs inside the impl, so an impl parameter may not
  share the name of a function a carried clause calls (`(even-p i64)` beside a trait parameter typed `Even` is
  rejected) or of any other free name it reads, a function passed by value as in `(funcall even-p y)` included; a
  trait parameter's own name may, since the clause rebinds it to the impl argument in its slot. A nullary ADT variant
  in a carried `match` is a constructor, so the call `(F1)` in its arm is a name an impl parameter `F1` would
  capture. A plain two-element `-> (T pred)` return is part of the signature, so an impl restates it exactly and may
  not add one.
- **Data is not code**: quoted data, vector literals and the template part of a `quasiquote` are data inside a
  predicate and inside the code a refinement guards, never a reference, a call or a `lambda`; only a quasiquote's
  `,` / `,@` holes are code, the holes of a vector template `` `#(a ,x) `` included.
- **Cost**: predicates are contracts, so they are erased unless `--check-contracts` is passed; the alias itself is
  always zero cost, and the generated element loops are pruned from a build without contracts. A `lambda` binder
  is the one exception: its refinement rides the lambda's always-on parameter type guard, so it is checked in every
  build. An inline predicate may also be written directly on a `lambda` binder (`(lambda ((x Port (> x 1023)))
  ...)` or `(lambda ((x i64 (> x 0))) ...)`), with the same always-on check.
- **Modules and separate compilation**: a refined alias may be declared and exported inside a `(module ...)` block
  and used across separately compiled units. The predicate crosses the unit boundary in slot 5 of the alias's
  `__xa_type_meta` interface record (`(refine (p pred ...) ...)` for a refined, chained or plain alias of a refined
  one, `(ctr T)` for a container, nullable or record alias whose target carries a refinement), which the importing
  unit and `alien-link` both validate strictly (binder, predicate grammar, free variables, reserved names), so an
  importing unit keeps the predicate on every position above. A helper function a predicate calls travels with the
  alias (the linker adds its signature stub and extern), and an alias a middle unit writes over a first unit's
  refined alias resolves in the importer through the interface targets.
  An exported refined or record alias whose predicates or field specs call a helper the
  module keeps private is rejected at module load. Inside a module, a private helper a predicate calls names the
  module's helper wherever the spec is written, behind `(? ...)`, in a `(values ...)` slot, in a `(record ...)` field,
  in a container's element types (a `def` or `lambda` return `-> (vec E)`, `(list E)` or `(pvec E)` too)
  and in the head of a two-element `(T pred)` return included (a required trait method's return too, and every spec a
  module macro's template emits, beside an unquoted predicate as in `-> ((i64 p (pos-p p)) ,pred)` and under an
  unquoted parameter or binder name `(,v T)`), and a parameter, local or typed `let` binder of the same name stays that
  local; a typed binder is in scope for its own spec. A call form behind an unquoted return head, `-> (,ty (pos-p x))`, is a
  refinement predicate unless its head names a type, `record` or a record key, whether or not it mentions `result`:
  `-> (,ty (Box Result))` stays a type application and `-> (,ty (:port T))` a record field. Every type after an
  unquoted head, in a return, a parameter, a typed `let` or a record field, is read as a type, so the spec in
  `-> (,ty (i64 p (pos-p p)) i64)` names the module's helper once `,ty` makes it `(? spec)`, `(values ...)` or
  `(record ...)`. Beside a 0-arity type named `Result`, a compound-head `((? Port) result)` return is the invalid type
  it spells in a module as at top level. Likewise a container return whose element types reach a spec reading
  `result`, `-> (vec (i64 p (> p (len result))))`, is the container type it spells there, in both tools (its binder
  `p` is never a module helper of that name), while `-> (vec (non-empty result))` stays a `(T pred)` return.

### Struct and ADT Field Invariants

A `struct` or `data` field may name a refined alias or carry an inline refinement, which turns the field
predicate into contracts on the generated helpers:

```lisp
(struct Endpoint (host NonEmptyStr) (port Port))
(struct Interval (lo i64) (hi (i64 h (>= h 0))))
(data Bounds (Range (lo NonNeg) (hi NonNeg)) (Empty))
```

- The constructor (`make-endpoint`, `make-interval`, `Range`) gets a `requires` for every refined field.
- The functional updater (`endpoint-with-port`, `interval-with-hi`) gets a `requires` for the updated field.
- The accessor (`endpoint-port`, `interval-hi`) gets an `ensures` on its result, so a forged value is caught at
  the read.
- A field invariant is ordinary code: a typed `let`, `bind`, `match` or `->>` in it is expanded in every generated
  helper exactly as in a `def`'s contracts.
- **Both accessors and ADT `match` binders carry field invariants in verification**: `alien-verify` and `alien-lean` propagate declared `struct` and `data` field invariants (refined aliases, inline refinements, and closed-symbol unions, including generic instantiations like `(Result Port str)`) through both generated accessors and ADT **`match` pattern binders**:

  ```lisp
  (type Port (i64 p (and (>= p 1) (<= p 65535))))
  (struct Endpoint (host str) (port Port))
  (data Span (Range (lo Port) (hi Port)))

  (def pget ((e Endpoint)) -> i64 (ensures (>= result 1)) (endpoint-port e))          ; proved
  (def mk ((a Port) (b Port)) -> Span (Range a b))                                    ; proved
  (def plo ((s Span)) -> i64 (ensures (>= result 1)) (match s ((Range lo hi) lo)))    ; proved
  ```

  In `alien --verify`, a refined `data` field lowers to a Lean subtype so `match` binders automatically carry its predicate and every typed constructor call must prove its argument. Both verifiers still fail closed on unextracted or untyped paths that could forge an invariant-carrying record (top-level expressions, effectful or untyped functions invoking proof-carrying constructors, or raw `vec-set`/`put`; see [Verification & Security](verification-and-security.md#1-contracts--inline-refinements)).

Under `--check-contracts`, `(make-endpoint "" 80)`, `(make-endpoint "ok" 0)` and
`(endpoint-with-port ep 70000)` all trap with `Contract violation: requires in <helper>` at `-O1`, `-O2`, GC64K
and on AArch64.

### Static Struct Encapsulation

`vec-set` and `put` may no longer write into a value whose static type is a declared `struct` or `data` type:

```lisp
(struct Pt (x i64) (y str))
(def bump ((p Pt)) -> Pt (vec-set p 1 42))
;; Type error: vec-set cannot mutate or forge struct/ADT value of type pt; use constructor or pt-with-<field>
```

Use the constructor or the generated `<T>-with-<field>` updater instead (the updater rebuilds the value with the
type's constructor, so it needs no exemption). This closes the statically visible forgery route, where a raw
store produced a tagged value that no constructor could build (a wrong field type, an out-of-range or dynamic
index, an overwritten tag, or an ADT whose variant is not statically known) and, with field invariants, a value
that skips the updater's `requires`. Real `vec` and `(vec T)` values are unaffected. A value first laundered
through an `any`-typed or `vec`-typed parameter, a higher-order `(funcall vec-set ...)`, and `--no-typecheck`
are outside the check; see [Known Issues](internals.md#known-issues--open-work).

### Immutable Records (`struct`)

`(struct Name (field1 Type1) ...)` defines an immutable typed record, optionally parametric as `(struct (Box a) (val a))` (TypeScript: `export interface Point { readonly x: number; readonly y: number }` and `export interface Box<A> { readonly val: A }`).

Defining `(struct Point (x f64) (y f64))` generates:

- Constructor: `(make-point x y)`
- Predicate: `(point-p v)`
- Field accessors: `(point-x p)`, `(point-y p)`
- Functional updaters: `(point-with-x p nx)`, `(point-with-y p ny)`

**Field-spec validation:**
- Every field must be a bare name or `(name Type)`, unique case-insensitively (`data` variants also reject `nil`, `t`, `_`), and `struct`/`data` type names must be unique across both kinds.
- Identical validation applies at top level, inside `(module ...)`, in macro output, and in `alien-eval` (e.g. `Struct error: duplicate field name a in foo`, `Data error: invalid field specification in m/foo/m/a`).

**Unboxed numeric structs**:
- Structs whose fields are all `f64` compile to unboxed **`RAW_F64_STRUCT`** storage.
- Structs whose fields are all `i64` compile to unboxed **`RAW_I64_STRUCT`** storage.
  - Raw all-`i64` structs accept the full signed 64-bit integer range (`-2^63 .. 2^63 - 1`).
  - Passing a non-integer raises `Type error: expected i64, got <type>`.
  - Passing an integer outside the signed 64-bit range raises `i64 overflow: value is outside the 64-bit raw i64 range (...)` from both the constructor and every `-with-` updater.
- **Subtag-exact predicates & `match`**:
  - The generated `<struct>-p` predicate and every struct `match` arm check the exact storage layout: a raw struct must carry its raw header subtag (`120` for `RAW_F64_STRUCT`, `152` for `RAW_I64_STRUCT`), and a boxed struct must be a plain vector (subtag `104`) of the right length and tag.
  - A forged `(vec '__struct_point 1.0 2.0)` is therefore not a `point` (`point-p` returns `nil` and `match` falls through to the next arm), and a raw struct never satisfies a boxed struct's predicate. The checks are identical on x86-64, AArch64, `alien-eval`, and in the Lean 4 model.

### Algebraic Data Types (`data`) & Exhaustive `match`

`(data ...)` defines concrete or parametric algebraic data types with unification type checking, extracting directly to native Lean 4 `inductive` types. A type name may be declared only once and cannot name both a `struct` and a `data` type in the same module:

```lisp
(data (Option a)
  (None)
  (Some (val a)))

(data (Result ok err)
  (Ok (val ok))
  (Err (msg err)))

(def score-result ((opt (Option (Result i64 str)))) -> (i64 (>= result 0))
  (match opt
    (None 0)
    ((Some (Ok n)) :when (and (> n 10) (<= n 1000)) (* n 2))
    ((Some (Ok n)) :when (> n 0) n)
    ((Some (Ok _)) 0)
    ((Some (Err _msg)) 0)))
```

TypeScript rendering (`--render ts`, using tagged unions) and Rust mental model (native `enum` + guarded `match`, plus Lean 4 for the `>= 0` refinement):

```ts
export type Option<A> = { tag: "None" } | { tag: "Some"; val: A };
export type Result<Ok, Err> = { tag: "Ok"; val: Ok } | { tag: "Err"; msg: Err };
```

```rust
// Rust expresses ADTs and `:when` guards directly (refinement `result >= 0` is verified in Lean 4):
pub enum Option<A> { None, Some(A) }
pub enum Result<Ok, Err> { Ok(Ok), Err(Err) }

pub fn score_result(opt: Option<Result<i64, String>>) -> i64 {
    match opt {
        Option::None => 0,
        Option::Some(Result::Ok(n)) if n > 10 && n <= 1000 => n * 2,
        Option::Some(Result::Ok(n)) if n > 0 => n,
        Option::Some(Result::Ok(_)) => 0,
        Option::Some(Result::Err(_msg)) => 0,
    }
}
```

`match` supports:
- **Deep nested patterns** over ADTs, `cons` pairs, `vec` structures, wildcard `_`, variable binders, and literals (including `f64` literals compared with `equal`).
- **`:when` guards** for conditional arms (guarded arms do not satisfy exhaustiveness on their own, so a fallback arm is required).
- **Non-duplicating `or`-patterns** such as `(or (cons 'err _) (cons nil _) (vec 'err _))` (capped at `64` `or`-branches in sandboxed compilations).
- **Static exhaustiveness checking** across nested ADT patterns and **O(1) grouped ADT jump tables** in codegen.
- **Validated before anything runs**:
  - Duplicate arms, constructor field counts, binder and `or`-pattern rules, unreachable arms, and exhaustiveness are checked statically in every mode, including functions and branches that never execute; `alien-eval` runs the same checks (for `recv-match` too) before evaluating, with identical diagnostics.
  - A nested ADT field is a closed domain only through its declared field type or a typed, never-rebound scrutinee parameter; a type parameter, an untyped scrutinee, or a data name inside an alias body (which the alias pass wraps as `(struct Name)`) leaves it open, so such a match needs a wildcard arm.
- **Proper-list patterns only**: a dotted compound pattern such as `(cons a . b)` or `(Some . x)` is a compile error (`match: invalid pattern list`, or `match: invalid or pattern` for a dotted `or`).
- **Typed ADT binders**:
  - A variable bound by an ADT variant pattern takes the field's declared type (monomorphic, instantiated generic like `(Ok v)` on `(Result (or 'get 'post) str)`, or effect-parameterized like a callback out of `(Box !io)`), enabling exhaustive `case` without catch-all and catching misuse statically.
  - Dropping catch-all on a generic ADT requires the instantiation to be visible to the mono pass (typed, never-rebound parameter or nested field of one; call results still type binders but keep a `t` arm on `case`).
  - Zero runtime cost: checker strips the binder type marker before codegen (untyped fields, `or`-pattern binders, and unknown scrutinees keep erased typing).
- **Lexically scoped binders**: every variable a pattern binds, at any nesting depth (for example `n` in `((Some (cons n _)) ...)`), shadows same-named functions and macros in its `:when` guard and arm body. Only a bare top-level `else` clause head is a catch-all; an `else` nested inside a pattern is an ordinary binder.

### Record and Type Patterns

Two pattern heads match structure and runtime type in any pattern position, nested inside `cons`, `list`, `vec`, struct, variant and `or` patterns and inside each other:

```lisp
(type Req (record (:method str) (:path str) (:timeout :opt i64)))

(def route ((q Req)) -> i64
  (match q
    ((record (:method "GET") (:path p) (:timeout :opt tmo 5000)) (+ (len p) tmo))
    ((record (:method m) (:path _) (:timeout :opt _)) (len m))))

(def describe ((v (or i64 str (? Req)))) -> i64
  (match v
    (nil 0)
    ((: n i64) n)
    ((: s str) (len s))
    ((record (:path p) &open) (len p))))
```

- **`(record fpat ... [&open])`** matches a map (closed unless ending with `&open`, requiring no extra keys):
  - `(:k p)` requires `:k` and matches `p`; `(:k)` puns `(:k k)`; `(:k :opt p)` matches `nil` when absent; `(:k :opt x default)` binds `x` (or `_`) to value or `default` when absent.
  - Keys are bare keywords; `(:t)`/`(:nil)` cannot be punned, `t`/`nil` never bind, and puns/defaulted binders may not collide with ADT variant names (write `(:none n)` when variant `None` exists).
- **Two phases per arm**: every structural test of every record pattern in an arm (one map lookup per field, plus a `map-has` only for a `nil` value) runs before any default; then the defaults of absent keys run in written order, each at most once. A default is evaluated in the scope enclosing the `match` (pattern binders are not visible to it), a failing `:when` guard does not undo it, and a default may not appear inside an `or` pattern or on a refutable sub-pattern.
- **`(: p T)`** tests the runtime type of the value and then matches `p`: `i64` is the 61-bit fixnum range (a BigInt is an `int` but never an `i64`), `bool` is strict (`t` or `nil`), records check every field type, unions and `(? T)` test each member, structs and ADTs test their header (`(struct S)` is the same test as `S`), and a container type such as `(vec i64)` tests the container kind only. A type parameter or an unknown name is `Match error: type pattern cannot test <T>`.

### Exhaustive Typed `match`

A `match` is **typed** when a top-level arm (or a top-level `or` alternative) is a record or type pattern, when a `nil` arm sits beside variant arms, or when its variant arms belong to two or more data types. A typed match raises `Match failure` when no arm matches, and the checker analyzes it over the scrutinee's static type (every other `match` is unchanged: an untyped non-ADT match still yields `nil`):

- **Exhaustiveness**: every member of the scrutinee type must be covered, or the error names the missing case (`non-exhaustive match on <S>: missing int outside i64`, `missing nil`, `missing variant sq of sh`). A scrutinee typed `any` needs no exhaustiveness.
- **Reachability**: an arm whose values are all matched by earlier unguarded arms is an error; a guarded arm covers nothing.
- **Admissibility**:
  - **Inexact patterns:** A type pattern is rejected when another remaining union member passes the same runtime test and the target type is inexact (`(: v (vec i64))` after `Pt`; `(: m (map str i64))` after `Cfg`). Parameterized nominals, element-typed containers, signature-typed functions, refined aliases, row-variable records, and effect-claiming types are inexact and never admissible against `any` (checked at every nested position, including `(: _ T)`).
  - **Struct & variant arms against vectors/`any`:** Refused against plain, tuple, or heterogeneous vectors whose slot 0 could forge the tag header (unless the nominal is exact and remaining slots fit the fields; unboxed all-`i64`/`f64` 1..6-field structs cannot be forged by plain vectors), against type parameters or length-indexed vectors, and against `any` when casting is disallowed (refined newtypes, effect claims, or binding declared fields of a boxed struct or variant under `--strict-types`; unboxed all-`i64`/`f64` structs stay admitted because no value forges their raw header).
  - **Nested checks:** Exact nominal and record type patterns apply the same rule field-by-field (undeclared keys of open records may hold anything); nested variant/struct patterns inside record/type/list/vector patterns check their field types, and under `--strict-types` an untyped `match` over a non-ADT binds variant fields to fresh opaque types.
- **Record rules**:
  - A closed pattern that omits a required key, or lists a key a closed record lacks, can never match it; `(:k :opt nil)` covers a key an open record does not declare only when the record is closed; a single rigid record scrutinee reports `record pattern key <k> is not a key of <R>` and `key <k> is required in <R>; drop :opt`; a default must have the field's type.
  - A binder or nested pattern on a key that an open record (`&open` or `&open r`) does not declare is refused in every mode, as `get` refuses that key, since its value could be anything: declare the key, with `:opt` when it may be absent (a wildcard `(:k _)` still tests presence).
- **Binder types**:
  - **Clipping & obligation preservation:** `(: x T)` binds the join of matching remaining members clipped to `T` (`(: n num)` over `(or i64 str)` binds `i64`), never dropping effect or refined-newtype obligations (`(: g fn)` / `(: v vec)` / `(: m map)` over a `(fn (Port) i64)` member is a static error; match at `(: g (fn (Port) i64))`).
  - **Lossless closed unions:** Final binder arms, `(: p vec)`/`map`/`any` narrowings, record field binders, and `or` alternatives bind a closed union whenever a gradual join would lose precision (such as widening to `any`, a bare container, or an open tail).
  - **Record & variant binders:** Record field binders join field types across matching records, `(map K V)`, and `any` (`:opt` over closed records lacking the key adds `nil`; newtypes erased to maps/records are refused; under `--strict-types` type parameters yield opaque elements). Variant binders keep declared types under `(? D)` and `(or D ...)`, and `nil` arms mix freely with variants of multiple data types.

### `if-some`, `when-some`, `if-match`, `when-match`

Four compiler builtins bind optional values without `(import macros)`:

```lisp
(if-some (s (lookup k)) (len s) 0)                 ; s is the non-nil value
(if-some ((x a) ((y i64) (+ x b))) (list x y) 'none) ; later initializers see earlier binders, one else
(if-match (record (:a (: x i64)) &open) v (* x 2) -1)
(when-some (x e) body ...)                          ; else nil
(when-match (cons a _) e body ...)                  ; else nil
```

`if-some` tests for non-`nil` (Alien's one false value, so this is the truthiness test of `lib/macros.aln` `if-let`, which is unchanged), narrows each binder to the non-`nil` part of its type, accepts typed binders `((x T) e)` checked at every placement, and keeps a single `else`. `if-match` is `(match e (pat then) (_ else))` with the binders scoped over `then` only and no reachability error on the fallback arm. The four names are reserved: they cannot be redefined as macros and are bad heads for `->>`.

### Non-Generic `struct`/`data` with Generic, Parameterized, or `fn` Fields

Concrete (non-generic) `struct` and `data` declarations may hold instantiated generic ADTs, parameterized containers, and statically checked function types directly:

```lisp
(struct MaybeId (val (Option i64)))
(struct Scores (xs (vec i64)))
(struct NamedFn (f (fn (i64) i64)))
(data MyData (Nums (xs (list i64))) EmptyData)
```

TypeScript rendering (`--render ts`):

```ts
export interface MaybeId { readonly val: Option<bigint>; }
export interface Scores  { readonly xs: readonly bigint[]; }
export interface NamedFn { readonly f: ((a0: bigint) => bigint); }
export type MyData = { tag: "Nums"; xs: readonly bigint[] } | { tag: "EmptyData" };
```

Field types are checked statically across constructors (`make-maybeid`, `Nums`), accessors (`scores-xs`, `namedfn-f`), functional `-with-` updaters (`maybeid-with-val`, `scores-with-xs`), and `match` destructuring.

### Nominal `newtype`

`newtype` is a compiler declaration (no import needed). It declares a distinct nominal type that is **erased to its base representation**, so a newtype costs nothing at run time: no wrapper object, no allocation, no extra guard when the operand's kind is statically known, and the unboxed `f64` calling convention wherever the base gets it. It is legal at top level and directly inside `(module ...)`:

```lisp
(newtype UserId i64)                          ; make-userid / userid-val / userid-with-val / userid-p
(newtype Price f64 amount)                    ; custom field: make-price / price-amount
(newtype (Id a) i64)                          ; phantom parameter: (Id User) and (Id Order) are distinct
(newtype (Tagged a) a)                        ; generic: erases to the boxed universal value
(newtype (Handler !e) (fn (i64) i64 !e))      ; effect-parameterized
(newtype Port (i64 p (and (>= p 1) (<= p 65535))))  ; refined: make-port requires the predicate
(newtype Buf (!vec i64))                      ; affine: consumed like !vec, borrowed as &Buf
(newtype Scores f64-vec)                      ; plain container: shared, borrowed as &Scores
(module acct (export UserId make-userid userid-val) (newtype UserId i64))
```

- **Nominal typing**: both checkers give a newtype its own identity, so `UserId` is compatible only with itself and `any`; passing an `OrderId` (or a plain `i64`) where a `UserId` is expected, `(+ (make-userid 1) 1)`, or `(equal user-id order-id)` is a static error. Impls for a newtype and for its base coexist (`(impl (Show UserId) ...)` and `(impl (Show i64) ...)`), with zero runtime dispatch.
- **`<n>-p` and type patterns**:
  - Newtypes share their base's runtime representation, so `(userid-p x)` and `(: x UserId)` are admitted only when every other member of `x`'s type is representation-disjoint from the base (`(or UserId str)` ok; `any`, `i64`, `(or UserId OrderId)` rejected).
  - Conversely, base patterns (`(: p Pt)`, `(Pt a b)`, `(Circle r)`, `(: n i64)`, `(record (:f p))`) are refused against unions holding a newtype over that base (including newtypes over `(? Pt)`, `(or Pt str)`, or a type parameter).
  - Newtypes over bases without a standalone runtime test (record, tuple, length-indexed vec, `bool`, nullable, union, parametric) admit `<n>-p`/`(: x N)` only against `N`; `<n>-p` never checks refinements and is not first-class.
- **Builtin predicates on a newtype**:
  - 1-argument builtin predicates (`fixnump`, `integerp`, `numberp`, `f64p`, `stringp`, `symbolp`, packed-vector predicates, `functionp`, `pairp`, `vecp`, `mapp`, `pvecp`, `futurep`) test the erased base: the true branch keeps the newtype (dropping `nil` from `(? N)`), and the false branch leaves `nil` only when every base value passes.
  - The newtype never narrows to its bare base kind (`(if (fixnump uid) (+ uid 1) 0)` and `(if (functionp h) (funcall h -5) 0)` stay static errors; unwrap with the accessor first).
- **Refined newtypes**:
  - `make-<n>` and `<n>-with-<field>` carry the predicate as a constructor contract; `any` can never flow into a refined newtype directly or inside containers, maps, records, unions, options, or function results.
  - Because function parameters are contravariant, a function taking a refined newtype cannot escape into `(fn (any) R)`, bare `fn`, `any`, untyped params, `(: g fn)`, `xa-try`, or `catch-return`; `apply` and `spawn` enforce refined params, generics instantiated with refined newtypes re-check their bodies, and structs/ADTs with refined fields cannot cast from `any`.
- **Helper names are reserved**:
  - `make-<n>`, `<n>-<field>`, `<n>-with-<field>`, and (except for affine newtypes) `<n>-p` belong to the newtype and rewrite in place; any collision with another `def`, struct/ADT helper, newtype helper, `extern-c` binding, or sibling `.xao` unit fails statically in both compiler and `alien-eval`.
  - Local binders may still shadow helpers, and a helper may shadow a stdlib function (such as `get-or` of `(newtype Get i64 or)`).
- **Affine and borrowed newtypes**:
  - Newtypes over FBIP bases (`!vec`, `!map`, packed vectors, `!strbuf`) are affine (`!N` / `&N` keep in-place updates); `&N` also works over any borrowable plain base (`vec`, `map`, `record`, `strbuf`, packed vectors, or chains ending in one), while `!` over a plain base or `!`/`&` over `i64` (`UserId`) is rejected.
  - In borrow positions, `(<n>-<field> b)` projects `b` without consuming it (supporting re-lending and pure `par-let` reads), while returning, storing, or capturing `b` or its projection fails statically (within a unit and across XIF1/XAO).
- **Observable behavior**:
  - A newtype value prints as its base value, `vecp` and other runtime class tests answer for the base, `equal` through `any` compares base values, and a struct whose fields are all `f64`-based newtypes gets the raw `f64` layout.
  - Programs that `(import macros)` keep working unchanged; `macros/newtype` and `m/newtype` (with `(import macros :as m)`) are accepted too. See [`examples/newtypes_demo.aln`](../examples/newtypes_demo.aln) for a runnable showcase covering nominal `UserId`, unboxed `Meters`, refined `Port`, coexisting trait/dyn dispatch, and affine `Buf` borrows.
- **Type aliases and linked units**:
  - `(type U UserId)` names the newtype itself, so `U` stays nominal in parameters, returns, struct and ADT fields and module exports, and an alias of an affine newtype stays affine: over `(newtype Inner !i64-vec)` and `(type Al Inner)`, `(newtype Buf Al)` is affine and has no `buf-p`.
  - A helper that shadows a standard library function does so in every unit linked with its unit (`alien-link`), and struct and ADT helpers do too, so in a sibling unit `(get-or m k d)` next to `(newtype Get i64 or)` is the arity error it is in one unit.

### Generic `do-with` Macro

[`lib/macros.aln`](../lib/macros.aln) provides a monadic-composition helper (import via `(import macros)` alongside `(import result)` with `--lib-dir lib`):

- **Generic [`do-with`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros) notation**: Haskell-style `do`-notation parameterized by any binary bind function (`option-and-then`, `result-and-then`, or custom monads):
  ```lisp
  (import macros)
  (import result)

  (def add-opts ((a (Option i64)) (b (Option i64))) -> (Option i64)
    (do-with option-and-then
      ((x a)
       (_ (Some 'ignored))
       (y b))
      (Some (+ x y))))
  ```
  `do-with` binds `_` discards to hygienic fresh gensyms, calls unshadowed symbol `bind-fn` directly, and hoists non-symbol or shadowed `bind-fn` expressions into a single-evaluation temp (including when the binding list is empty).

---

## Affine Uniqueness (`!T`) & Scoped Arenas (`with-arena`)

### Explicit Affine Unique Types (`!T`)

Prefixing a supported collection type with `!` marks a value as **affinely unique** (used at most once along any control-flow path):

```text
!vec   (!vec T)   !map   (!map K V)   !i64-vec   !f64-vec   !f32-vec   !i32-vec   !u8-vec
```

When the compiler proves a value is unique, functional updates such as `(put v i x)` or `(del m k)` lower directly to **zero-branch [`rt_fbip_*`](../src/xa_air_rt_w1_data_pvec.aln#L379) in-place mutation** while preserving pure value semantics:

```lisp
;; Increments each slot in the supplied range while retaining the unique handle.
(def- bump-i32 ((iv !i32-vec) (i i64) (n i64)) -> !i32-vec
  (if (>= i n)
    iv
    (bump-i32 (put iv i (+ (at iv i) 1)) (+ i 1) n)))

;; Uses a fresh packed vector as a unique input and reads back one updated slot.
(def bump-demo () -> i64
  (at (bump-i32 (i32-vec-make 3 2) 0 3) 1))
; => 3
```

Save the snippet as `unique_i32.aln` and run `build/alien --file unique_i32.aln --strict-types --run bump-demo`.

Enforcement rules:
- Checked statically at compile time within a module (`XIF1` interface metadata) and across `.xao2` object boundaries at link time (`UNIQ_EXPORT` / `UNIQ_CHECKED`).
- **Top-level only**: `!` is allowed only on the outermost container (`(!vec T)`, `(!map K V)`). Nested uniqueness such as `(!vec (!map str i64))` or `(vec !vec)` is rejected statically.
- **Read-only borrows**: Read-only queries (`len`, `at`, `vec-ref`, `map-get`, `map-has`, `vec-get-or`, `map-get-or`, `get-or`, predicates, sums, dots) borrow a `!T` argument without consuming ownership (for `*-get-or`, only arg 0 is borrowed; arg 2 `default` is consumed since it may be returned).
- Works inside `let`/`let*`, recursive loops, and `par-let` branches.
- **Conditional containers**:
  - Updates over `if`, `cond`, `case`, `progn`, `let`, `let*`, `mv-let`, or ADT `match` write in place when every returning arm yields a uniquely owned container of the same kind (`!T` var, fresh container/map literal, `!T`-returning call, or update chain; `error`/`return-val` arms diverge).
  - `cond` requires a final `t`/`else`/`otherwise` arm and `case` a final `t`/`else` arm; 2-arm `if`/`when`, shared arms, non-`!T` bindings of the join, or owners bound outside `with-arena` keep copying updates. `-O2` linear inference also accepts self-recursive unannotated `map-put`/`cons` accumulator joins.
- **JIT / Sandbox entry restriction**:
  - Host-callable JIT and sandbox entry functions (`xa-jit-call`, `xa-jit-sandbox*`) **reject** unique (`!`) parameters, because the host caller cannot statically prove uniqueness of runtime-supplied arguments.
  - Functions of imported modules (qualified `mod/name`, for example the `crypto_mlkem_ntt` kit) that take unique parameters are instead left out of the host-resolvable export table, so programs importing them still run under `--jit-aln` while the host cannot call those helpers by name.

### Read-Only Borrows (`&T`)

A `def` / `def-` parameter typed with `&` instead of `!` takes a **read-only borrow** of a container: the caller lends its `!T` value without giving up ownership, so it can keep updating it in place after the call.

```text
&vec   (&vec T)   (&vec T N)   &map   (&map K V)   (&record ...)   &strbuf   &i64-vec   &f64-vec   (&f64-vec N)   &f32-vec   &i32-vec   &u8-vec
```

```lisp
;; Sums a lent vector by tail recursion.
(def- vsum ((v (&vec i64)) (i i64) (acc i64)) -> i64
  (if (fx>= i (len v)) acc (vsum v (fx+ i 1) (fx+ acc (at v i)))))

;; Lends a unique vector, then updates it in place and lends it again.
(def borrow-demo () -> (list i64)
  (let* (((v (!vec i64)) (vec 1 2 3))
         (s1 (vsum v 0 0))
         ((w (!vec i64)) (vec-set v 0 10)))
    (list s1 (vsum w 0 0))))
; => (6 15)
```

The qualifier is static and erased before lowering: it costs nothing at run time and adds no runtime tag. Rules:
- **Position**: only the top-level type of a top-level or module `def` / `def-` parameter. Returns, `let` binders, struct, ADT and record fields, container elements, unions and `&rest` parameters are rejected (`Type error: borrow annotation & is only allowed at the top level of a def parameter`), as are `lambda` / `bind` parameters and trait method signatures. Type names may not begin with `&`.
- **Callee**:
  - Borrowed parameters may be read by read-only builtins (`len`, `at`, `get`, `has`, `map-get-or`, `vec-get-or`, `map-keys`, `strbuf-to-str`, sums, dots, predicates, fresh-allocating SIMD readers), re-lent to `&` params, or aliased via `let`/`mv-let` under the same rules (element reads are unrestricted; zero-copy `slice` is not a borrow read).
  - Returning, storing in a constructor, capturing in a closure, updating, binding to `!`, or passing to non-borrow params fails (`Borrow error: borrowed parameter <b> of <fn> cannot <verb>`).
- **Caller**: a `!T` variable passed to a `&` slot stays owned and live (also inside a loop); a sibling argument of the same call may not consume, update or pass it to a `!` slot (`Uniqueness error: cannot consume borrowed unique variable <v> in sibling argument`). Two `&` slots may lend the same variable, a shared value of the base type passes as is, and a fresh expression in a `&` slot is a temporary.
- **First-class and host use**: a function with `&` parameters stays first-class and host-callable (an unknown caller consumes its argument, which is sound because the callee never retains it).
- **Separate compilation**: XIF1 stubs carry the `&` types, objects publish `UNIQ_BORROW` / `UNIQ_BORROW_CHECKED` masks (binary `XAO8`), and the linker rejects a caller that relied on a borrow its callee no longer publishes (`Link error: cross-unit &borrow contract mismatch for <fn>`). A `&` parameter at index 60 or above is checked in its unit but not published, so a cross-unit caller consumes its argument.
- **Pure `par-let` borrows**:
  - Top-level pure `par-let` branches may read outer `!T` owners and `&T` parameters in borrow positions (concurrent sibling reads, re-lending to `&T` helpers, dynamically nested `par-let` inside `&T` callees) while keeping `!T` owned for post-join FBIP updates (see [`examples/linear_vecn_par_demo.aln`](../examples/linear_vecn_par_demo.aln)).
  - Returning, consuming/updating/storing, assigning, or capturing an outer `!T`/`&T` in a nested `lambda`/`future`/`spawn`/`pmap-vec`/`pfold`/lexically nested `par-let` fails statically; identical semantics hold under `--acr` (see [ACR structured parallelism](acr.md#structured-parallelism-on-green-actors)).
- **Tools**: `alien-eval`, `alien-verify`, and `alien-lean` treat `(&T)` as its base type `T` (exact for value semantics); `alien-render` keeps `&` spellings verbatim in `alien-h` and `compact` (matching `alien-fmt`) and projects `&T` into idiomatic read-only views across the other 9 human targets (Python `Sequence[T]`/`Mapping[K, V]`, TypeScript `readonly T[]`/`ReadonlyMap<K, V>`/`Readonly<...>`, Rust `&[T]`/`&HashMap<K, V>`/`&T` with call-site `&arg` and bare re-lending, C++20 `const T&`, Go/Erlang `&borrow` comments, Swift/Kotlin base types).

### Scoped Pure Bump Arenas (`with-arena`)

`(with-arena body...)` executes `body...` on a scoped, pure, thread-local bump-allocation arena and automatically evacuates the returned value out of the arena on exit (see [Compiler Internals: Scoped `(with-arena ...)`](internals.md#scoped-with-arena--shared-binaries--persistent-collections) for allocator layout):

```lisp
(with-arena
  (let* (((m0 !map) (map))
         ((m1 !map) (build-unique-index 0 100 m0)))
    (len m1)))
```

Runtime guarantees:
- **64-deep bump stack per thread and per task**: Arenas may nest up to 64 levels deep; the 65th raises `with-arena nesting depth exceeded`. Every concurrent task body starts with a fresh 64-level budget (see [Fresh `with-arena` Budget per Task](#fresh-with-arena-budget-per-task)).
- **Cheney evacuation**: On normal single-value exit, only the live return value graph is evacuated out of the arena; all temporary allocations inside `with-arena` are reclaimed in O(1) without a GC cycle whenever the compacted result fits in the active nursery. For an ungrown scope, `rt_w1s_arena_evac_nur` uses available free nursery scratch `[cur_hp, min(hl, nursery-end))` (capped at `max(64 KiB, min(1 MiB, arena_bytes/8))` when `arena_bytes > 128 KiB` so large mostly-live returns promote directly to old-gen instead of double-copying, with a full-`avail` nursery-compaction rescue retry if initial old-gen mapping would fail under tight memory limits); for a grown scope (`had_grow != 0`), scratch is capped at `min(1 MiB, arena_bytes/8)` and strictly below the shrink-GC threshold, with reservation-tail extension via `rt_w1s_arena_grow_at` available only at outermost exit (`new_depth == 0`) and lowered back on shrink without calling `madvise`. When that disjoint scratch holds the live return graph, no weak-future entries need forwarding, and no HAMT map (`hdr == 6312`) appears in the live return graph, evacuation compacts the return graph directly in the nursery with zero old-gen promotion and zero remembered-set writes; if live bytes exceed that budget (`ok == 0`) or a HAMT map is reached (root hit or `< 4 KiB` unwound child prefix `ok == 2`, or `>= 4 KiB` unwound child prefix `ok == 3` with full `rt_w1s_evac_unfwd_bfs` header rollback), exit falls back to single-copy old-gen evacuation (`rt_w1s_arena_evac_val`) with two partitioned per-thread exponential-backoff + 55-bit full-period LCG-jitter cooldown slots (`TC+73816` for non-map frames and `TC+73824` for map-allocating frames with `arena-stack[d].flags` bit 2 set: child-map `ok == 3` escalates `4, 16` into `32..47`; high-live `ok == 0` primes 1 exit with `0` skips then escalates `4, 16` into `32..47`; when `sk == 0`, `ok == 1` or cheap fallback clears `sk`/`lvl` of only the selected slot while preserving LCG state so interleaved map-free frames never reset `TC+73824`, temporary-map frames clear `TC+73824` once probed at `sk == 0`, and repeating periodic batches cannot phase-lock; bypassed in sandbox mode 2 and cleared to `0` on ACR actor retirement and parked TC detach) and an optional fail-open Path-B minor GC when nursery occupancy is high. Multi-value `(with-arena (values ...))` scopes use frameless `rt_arena_exit_mv`: small scopes (`<= 4 KiB`, or `<= 8 KiB` on Wasm32) and scopes under active MV cooldown take an immediate dirty no-rewind exit (with a depth-0 `rt_w1s_nursery_shrink` tail-call only if the nursery grew), while larger scopes tail-call `rt_w1s_arena_exit_mv_slow` (verifying caller FP `ent+24 == [fp+0]` across x86-64, AArch64, and Wasm32) to rewind immediately on immediate/pre-arena results or run nursery-only multi-root evacuation (`rt_w1s_arena_evac_nur_mv`) capped at `min(avail, 1 MiB, arena_bytes/4)`, falling back directly to dirty no-rewind exit without old-gen promotion or GC and backing off via dedicated MV cooldown slots `TC+73920` / `TC+73928` (`16 -> 64 -> 96..111` skips, actor-tagged on ACR).
- **Region growth**: On the main thread, a scope that outgrows the 32 MiB nursery keeps bump-allocating into a demand-paged reservation of up to 8x the nursery (256 MiB, falling back to 4x / 128 MiB under tighter `RLIMIT_AS`/`RLIMIT_DATA`) instead of copying its live temporaries in a minor GC, using proportional tail steps (starting at 256 KiB and doubling up to the nursery size) for small overflows so the O(1) exit reset still applies without faulting unused tail pages. Past that budget, inside `xa-jit-sandbox`, on actors and pool workers, or under `RLIMIT_AS`/`RLIMIT_DATA` limits too tight for the reservation, the normal GC runs; the outermost scope's exit (or the next GC) shrinks the nursery back and may run a strictly fail-open Path-B minor GC when nursery occupancy is high.
- **Permanent symbol interning**: Symbols interned inside an arena remain safely allocated in permanent symbol storage.
- **Safety guards**: Protected by a dirty-write guard, unwind-safe on `catch-return` / errors, and fully accounted against the cumulative `max_bytes` limit (nursery + oldgen + `with-arena`) inside `xa-jit-sandbox`.

---

## Modules & Imports

Alien organizes multi-file programs using `(module ...)` / `(export ...)` / `(import ...)`:

```lisp
(module adt.core
  (export Option None Some option-p none-p some-p some-val
          Box make-box box-p box-val box-with-val
          unwrap-or)
  (data (Option a) (None) (Some (val a)))
  (struct (Box a) (val a))
  (def unwrap-or ((opt (Option i64)) (fallback i64)) -> i64
    (match opt
      (None fallback)
      ((Some v) v))))

(import adt.core :as adt)          ; qualified access: (adt/Some 42)
(import macros)                    ; unqualified access to all exported names
(import macros :only (when ->))    ; selective unqualified import
```

Module compilation and linking guarantees:
- **Search & caching**: `--lib-dir <dir>` locates imported modules on disk; `--auto-xao` compiles and links changed modules incrementally via HMAC-SHA256-authenticated `XSG8`/`XAO7`/`XPL2`/`XIF1` caches. See [CLI & Tooling](cli-and-tooling.md) for cache directory permissions and `alien-link` flags.
- **Path & export safety**: Strict symlink, path-traversal, and export-visibility checks prevent importing unexported or out-of-tree definitions.
- **Unqualified import clashes**:
  - An unqualified import (plain or `:only`) of a name that the importing scope also defines is a compile error, at top level exactly as inside a module.
  - Clashing definitions include `def`/`def-`/`defmacro` names and every name a `struct`/`data`/`type` declaration introduces (type name, constructor, predicate, accessors, updaters, variants); two unqualified imports of the same name from different modules are rejected too. Disambiguate with `(import m :as alias)` or a narrower `:only (...)` list.
- **Compiler-derived cross-module interfaces**: Each module's interface (`struct`/`data` definitions, `type` aliases, `!` uniqueness, and explicitly typed or polymorphic signatures) is emitted by the compiler itself, so cross-module `struct`/ADT/`match` use, uniqueness (`UNIQ_EXPORT`/`UNIQ_CHECKED`), and static type/arity checks behave identically to whole-program builds. Inferred-only (unannotated) types are not exported.
- **Cross-module capability soundness**: Capabilities are enforced across `.xao2` boundaries (`CAP_EXPORT`/`CAP_CHECKED`); for example, a pure function in module A calling an `!io` function in module B is rejected at link time with `Capability error ... requires !io`.

---

## Effects & Capabilities

Every function without capability tags is **pure**. Functions performing side effects must annotate the required capabilities in their header, and callers must transitively include any capabilities of functions they call:

- ***(none)*:**
  - **`--caps` Token:** -
  - **Covers:** Pure computation (zero side effects; eligible for `par-let`/`pmap-vec`/`pfold`/`par-run`/`future`, `-O2` CSE/DCE, and Lean 4 extraction)
- **`!io`:**
  - **`--caps` Token:** `io`
  - **Covers:** `print`, `print-err`, `write-stdout`, `read-line`, `cli-args`, `sys-argv`, `sys-time-ns`, `sys-wall-seconds`
- **`!fs-ro`:**
  - **`--caps` Token:** `fs-ro`
  - **Covers:** Read-only filesystem & OS CSPRNG: `read-file`, `mmap-file`, `sys-stat`, `sys-lstat`, `sys-readlink`, `sys-getcwd`, `sys-readdir`, `sys-random-bytes`, read-only `fd-*` / `fd-mmap-*` / `uring-*`
- **`!fs` *(or `!fs-rw`)*:**
  - **`--caps` Token:** `fs`, `fs-rw`
  - **Covers:** Filesystem writes (`write-file`, `append-file`, `bytes-write-file`, `xa-write-elf-raw`, `sys-mkdir`, `sys-rename`, `sys-unlink`). Note: `!fs` grants both `fs-ro` and `fs-rw`, and `fs-rw` implies `fs-ro`.
- **`!net`:**
  - **`--caps` Token:** `net`
  - **Covers:** TCP actor nodes (`node-listen`, `node-connect`, `make-pid`) and `AF_UNIX` sockets (`unix-*`)
- **`!exec`:**
  - **`--caps` Token:** `exec`
  - **Covers:** Subprocess execution (`sys-exec`, `proc-spawn`, `proc-write`, `proc-read-line`, `proc-wait`)
- **`!actors`:**
  - **`--caps` Token:** `actors`
  - **Covers:** OS-thread or ACR (`--acr`) green actors & mailboxes (`spawn`, `pmap`, `self`, `send`, `recv`, `recv-timeout`, `recv-match`, `monitor`, plus `lib/acr_supervisor.aln`)
- **`!jit`:**
  - **`--caps` Token:** `jit`
  - **Covers:** Live W^X JIT and sandboxes (`xa-jit-call`, `xa-jit-sandbox`, `xa-jit-sandbox-stats`, `xa-jit-sandbox-isolated`)
- **`!try`:**
  - **`--caps` Token:** `try`
  - **Covers:** Nestable error trapping (`xa-try`; independent of `!jit`; disallowed inside `xa-jit-sandbox*`)
- **`!ffi`:**
  - **`--caps` Token:** `ffi`
  - **Covers:** Foreign C-ABI calls (`extern-c`) and foreign memory builtins (`ffi-*`); requires `--out-obj` and is unconditionally rejected inside sandboxes
- **`!dyn`:**
  - **`--caps` Token:** *(fn-level)*
  - **Covers:** First-class effectful closures and indirect calls (`funcall`/`apply`) whose target effects are not tracked statically by an effect-annotated or effect-polymorphic `(fn (A ...) R !e)` signature

Higher-order functions that thread a callback's effects cleanly can declare an effect variable `!e` on the header, e.g. `(def (option-map a b !e) ((o (Option a)) (f (fn (a) b !e))) -> (Option b) !e ...)`, avoiding `!dyn` completely while tracking the callback's exact capabilities statically across callers and `.xao` modules (`XIF1`). See [Statically Checked, Effect-Annotated & Effect-Polymorphic Function Types](#statically-checked-effect-annotated--effect-polymorphic-function-types).

```lisp
;; Pure core: zero capability tags
(def- fib ((n i64) (a i64) (b i64)) -> i64
  (if (<= n 0) a (fib (- n 1) b (+ a b))))

;; Effectful shell: explicitly annotated
(def main () !io
  (print (fib 30 0 1)))
```

Capabilities are checked both statically (within modules and across `.xao2` via `CAP_EXPORT`/`CAP_CHECKED`/`EFF_ESCAPE`/`PURE_IND_CALL`, plus pure-worker gates on `pmap`/`pmap-vec`/`pfold`/`par-let`/`future`) and at runtime via the capability bitmask in the thread context (`TC+496`), integrated with module-level `--caps none|all|<comma-list>`. For full security semantics, W^X/seccomp sandboxing, and Lean 4 proofs of capability isolation, see [Verification & Security](verification-and-security.md).

### C-ABI Foreign Interop (`export-c`, `extern-c`, `!ffi`)

When compiling to relocatable object files (`--out-obj`) or libraries (`--lib`), top-level `(export-c ...)` and `(extern-c ...)` forms bridge Alien and C-ABI hosts (C, C++, Rust, Swift):

```lisp
(extern-c c-hypot "hypot" ((x f64) (y f64)) -> f64)

(def compute ((a i64) (b f64)) -> f64 !ffi
  (+ (int->f64 a) (c-hypot b 3.0)))

(export-c "alien_compute" compute ((a i64) (b f64)) -> f64)
```

- Calling an `extern-c` binding or any `ffi-*` foreign-memory builtin (other than pure `ffi-null-ptr` / `ffi-ptr-null?`) requires the `!ffi` capability (bit 9 = `512`).
- An `extern-c` binding cannot take the name of a function the unit defines, before or after it: a `def`, a struct, ADT or newtype helper, or a public standard library function such as `get-or` (`FFI error: extern-c binding get-or collides with a defined function`, raised by `--out-obj` builds and by `alien-eval`).
- Exporting a pure `def` via `export-c` does not taint the target function with `!ffi`; Lean 4 (`--verify`) and native (`--verify-native`) contract proofs still apply to the pure Alien function.
- Moving Alien heap values never cross the C boundary; v1 supports a closed scalar/pointer/string subset (`i64`, `u64`, `i32`, `u32`, `f64`, `f32`, `bool`, `c-ptr`, param-only `c-str`, and return-only `void`). See the **[Multi-Target & C-ABI Embedding Guide](multi-target.md)** for full marshaling rules, lifecycle exports, and Linux/macOS/iOS workflows.

---

## Error Handling Model (Rust/Erlang 3-Layer Split)

Alien separates **recoverable domain errors** (returned as pure values) from **exceptional fault boundaries** (isolated with `!try` or Erlang-style actors) across three layers.

### Why Alien Omits Pervasive Unchecked Exceptions

Pure Alien functions intentionally do not have implicit `throw`/`try` exception edges:

- **`-O2` purity optimizations**: CSE, DCE, and inlining can freely reorder, share, and eliminate pure expressions without hidden unwind control-flow edges.
- **Affine `!T` & FBIP linearity**: In-place reuse of `!vec`/`!map`/packed vectors relies on deterministic ownership transfer without mid-expression unwinding leaving partially updated structures behind.
- **Deterministic `with-arena` scoping**: Arena allocation and Cheney evacuation stay simple and predictable in pure code.
- **Zero-monad Lean 4 extraction**: Pure functions extract directly to total/plain Lean 4 definitions rather than wrapping every expression in an exception monad.

### Layer 1: Pure Safe Container Lookups & `try-parse-lisp`

Six embedded public stdlib helpers are available everywhere (AOT, `--jit-aln`, and `xa-jit-sandbox`) with **zero imports** and `--caps none`:

- **[`map-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6) / `get-or`:**
  - **Signature:** `(map-get-or m k default)`
  - **Semantics:** Returns the bound value when `(map-has m k)` is true (preserving present `nil` values), else `default`. Borrows `!map` arg 0 (arg 2 `default` is consumed).
- **[`vec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6):**
  - **Signature:** `(vec-get-or v i default)`
  - **Semantics:** Safe flat-vector lookup accepting negative and arbitrary-precision BigInt indices; returns `default` when out of bounds. Borrows `!vec` arg 0 (arg 2 `default` is consumed).
- **[`pvec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6):**
  - **Signature:** `(pvec-get-or pv i default)`
  - **Semantics:** Safe `pvec` lookup accepting negative and arbitrary-precision BigInt indices; returns `default` when out of bounds.
- **[`list-head-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6):**
  - **Signature:** `(list-head-or xs default)`
  - **Semantics:** Returns `(car xs)` on pairs (preserving `nil` cars), `default` on `nil`, and errors on non-lists.
- **[`try-parse-lisp`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6):**
  - **Signature:** `(try-parse-lisp src)`
  - **Semantics:** Pure non-trapping S-expression parser returning `#(ok forms)` or `#(err msg)` with **byte-identical error text** to `parse-lisp` (raises `Expected string` on non-string input).

### Layer 2: First-Class `Option` / `Result` & Hygienic Propagation

For typed, composable error handling, import the standard modules with `--lib-dir lib`:

- **Pure [`lib/result.aln`](../lib/result.aln)** (`--caps none`; see [API Reference: `result`](api-reference.md#result-libresultaln-pure---caps-none)):
  - ADTs: `(data (Option a) (None) (Some (val a)))` and `(data (Result ok err) (Ok (val ok)) (Err (err err)))`.
  - Combinators: `option-unwrap-or`, `option-map`, `option-and-then`, `option-or`, `result-unwrap-or`, `result-map`, `result-map-err`, `result-and-then`, `result-or-else`, `result-to-option`, `option-to-result`. `result-or-else` calls its recovery function only for `Err`, so `Ok nil` is still a success.
  - Safe container lookups & wrappers: `map-get-opt`, `vec-get-opt`, `pvec-get-opt`, `list-head-opt`, `from-try` (adapts `#(ok v)` / `#(err msg)` into `Result`), and `parse-lisp-result`.
- **Effectful [`lib/result_io.aln`](../lib/result_io.aln)** (separated so pure callers of [`lib/result.aln`](../lib/result.aln) stay `--caps none`; see [API Reference: `result_io`](api-reference.md#result_io-libresult_ioaln-effectful-try--fs--exec-macros)):
  - `try-result` is an effect-polymorphic function. Importing its module requires `--caps try` or a superset. A direct call propagates the thunk's effects without `!dyn`; storing the wrapper itself as a function value requires `!dyn`.
  - `try-read-file` and `try-mmap-file` (`!fs-ro !try`), `try-write-file` (`!fs-rw !try`), and `try-sys-exec` (`!exec !try`) are macros with typed bindings. Their filesystem and execution capabilities are checked at the expansion site, not on import.
- **Hygienic propagation macros ([`lib/macros.aln`](../lib/macros.aln))**:
  - [`let-result`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros) and [`let-some`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros) short-circuit on `Err` / `None` using `result/Ok`/`result/Err` and `result/Some`/`result/None` by default, or accept an explicit leading constructor pair `(let-result (MyOk MyErr) ...)` / `(let-some (MySome MyNone) ...)` for custom or module-local ADTs.
  - [`let-ok`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros) propagates tuple/vector pairs `(cons 'ok v)` / `(cons t v)` / `#(ok v)` vs. `(cons 'err e)` / `(cons nil e)` / `#(err e)`.
  - [`do-with`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros) provides generic Haskell-style `do`-notation over any binary bind function (`option-and-then`, `result-and-then`, or custom monads).

```lisp
(import result)
(import macros)

;; Parse exactly one small integer and keep syntax and value errors in Result.
(def- parse-small-int ((text str)) -> (Result i64 str)
  (let-result ((forms (parse-lisp-result text)))
    (match forms
      ((list n) :when (and (numberp n) (not (f64p n)) (<= -1000000 n) (<= n 1000000))
       (Ok n))
      (_ (Err "expected one integer between -1000000 and 1000000")))))

;; Add two validated fields, defaulting missing keys to zero.
(def parse-and-add ((m (map str str)) (k1 str) (k2 str)) -> (Result i64 str)
  (let-result ((a (parse-small-int (map-get-or m k1 "0")))
               (b (parse-small-int (map-get-or m k2 "0"))))
    (Ok (+ a b))))

;; Add two present scores, or return None if either key is missing.
(def lookup-pair ((m (map str i64)) (k1 str) (k2 str)) -> (Option i64)
  (let-some ((a (map-get-opt m k1))
             (b (map-get-opt m k2)))
    (Some (+ a b))))
```

See [API Reference: Standard Option & Result Libraries](api-reference.md#12-standard-option--result-libraries-libresultaln-libresult_ioaln) for every function signature.

### Layer 3: Nestable `!try` Fault Boundaries (`xa-try`) & Actor Supervision

For coarse-grained fault isolation (unexpected traps, I/O failures, or untrusted sub-tasks):

- **Nestable [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)** (runtime entry [`rt_b_xa_try`](../src/xa_comp_mod_tramp.aln#L555); see [Compiler Internals](internals.md#nestable-xa-try-runtime-internals)): `(xa-try thunk)` (`!try`) invokes a 0-arg thunk and returns `#(ok val)` or `#(err msg)`. `xa-try` is **nestable** on both compiled targets (x86-64 and AArch64) and in `alien-eval`:
  - Isolates `catch-return` barriers at every level (so `return-val` inside a `xa-try` thunk cannot escape to an outer `catch-return`).
  - Unwinds inner `with-arena` frames and `xa-jit-call` arenas cleanly while keeping enclosing arenas intact.
  - Preserves actor selective-receive stashes (`recv-match`) across unwinds without losing or duplicating stashed messages.
- **Capability & sandbox gating**: `xa-try` requires `!try` (independent of `!jit`) and is unconditionally disallowed inside `xa-jit-sandbox*` (`"xa-try is not available inside a sandbox"`).
- **Actor supervision**: Pair `xa-try` with Erlang-style [`spawn`](api-reference.md#os-thread-actors--distributed-tcp-nodes) + [`monitor`](api-reference.md#os-thread-actors--distributed-tcp-nodes) (`!actors`): an unhandled error or actor heap exhaustion terminates only that actor and delivers `(down pid error)` (or `(down pid normal)` on clean exit) to its monitor's mailbox while the rest of the process continues unaffected.

---

## Staged Hygienic Macros (`defmacro`)

### Macro Syntax & Native Sandbox Execution

`(defmacro name (params...) body...)` defines a compile-time syntax transformer supporting fixed parameters, `&rest args`, and dotted rest `(a . rest)` parameters, along with quasiquote `` ` ``, unquote `,`, unquote-splicing `,@`, and Clojure-style hygienic `var#` auto-gensyms:

```lisp
(defmacro when-let (bnd &rest body)
  `(let ((val# ,(nth 1 bnd)))
     (if val#
       (let ((,(car bnd) val#)) (progn ,@body))
       nil)))
```

- **100% native execution**: Macro bodies compile and run natively inside `xa-jit-sandbox` with `--caps none`, with no VM or interpreter involved during native compilation.
- **Inspection**: View expanded code with `alien --expand-macros --file <path>` (or its alias `--macroexpand`).
- **Standard library**: Import the 15 pure hygienic macros in [`lib/macros.aln`](../lib/macros.aln) via `(import macros)` with `--lib-dir lib` (demonstrated in [`examples/macros_demo.aln`](../examples/macros_demo.aln) and documented in [API Reference: Standard Pure Macro Library](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros)).

### Hygiene & `var#` Auto-Gensym Rules

Only `var#` bindings are hygienic. Each `var#` in a macro expansion is rewritten to a unique reserved symbol of the form `__mg_<id>_<name>`.

A macro expansion is permitted to emit a `__mg_<id>_<name>` symbol **only** if it satisfies one of:
1. It carries the expansion's **own** `<id>`.
2. It is **exact-match identical** to a gensym symbol present in the call's arguments or written literally in the macro's own definition (for instance, a macro-generated `defmacro` referencing its parent macro's `helper#`).
3. It is one of those permitted names followed by a suffix whose **first character is not alphanumeric** (for example, receiving `v#` and deriving `..._v-len`).
   > **Residual caveat**: If a caller simultaneously introduces both `v#` and `v-len#` in the same expansion id, a derived `..._v-len` name can collide with `v-len#`.

Emitting any other `__mg_*` symbol (such as synthesizing a sibling binding name from a received gensym) is a **compile error**.

### Free Names & Template-Time Qualification

- **Other free names**: Free names in a template that do not resolve to a definition-site module binding or import (including builtins and special forms) resolve at the **expansion site**. A call-site local variable such as `car` will shadow the template's `car`, so templates must not rely on names that call sites may locally rebind.
- **Definition-site qualification**: Top-level macro templates resolve names from top-level `:as` and unqualified imports at the definition site. Macros defined inside `(module ...)` resolve the defining module's own functions and macros as well as its imports.
  - **Flow analysis**: A quasiquote in a macro body is walked as code with per-scope binders and qualified **unless** it is provably consumed only as data (comparisons, predicates, arithmetic, string builders, conditions, or lookup tables probed with quoted keys).
  - **What gets qualified**: Quasiquotes returned directly or flowing through `let`/`let*`/`car`/`nth`/`list`/helper arguments are qualified, as are quoted symbol literals in such code positions (`(list 'f1 a)`, `,(quote f1)`).
  - **What stays data**: A hole directly under a quote in a template (`',x`) is data and never qualified. A lookup table computed by a call and probed with a quoted key (`(assoc 'f1 (tbl))`) is data, so neither the table's keys nor its helper are rewritten.
  - **Macro-time helper copies**: Module helper functions whose return value reaches a macro result are qualified only in a dedicated **macro-time copy** (`<module>/__xa_mh_<name>`), called exclusively by the macro program at flowing call sites (of macro bodies and other macro-time copies) and stripped from the expanded output. The helper's runtime definition is never altered, so ordinary runtime callers see the exact unqualified values.
  - **Unmodified shapes & spliced-binder hygiene**: Call arguments (`(,fn ,a)`), dynamically computed symbols (`sym`/`cat`), quoted lists, `case` keys, and shapes the walker does not recognize are never rewritten. A free module symbol sitting next to a binder spliced in through an unquote hole is **not** captured by that binder (for example, `(let ,bnds (+ f1 ,a))` still resolves `f1` to the defining module's `f1`).
  - **Private helpers**: Referencing a module's private `def-` helper from a macro template is a `Module error` at the use site.
  - **Expansion-site resolution in modules**:
    - When a module-defined macro expands inside its own `(module ...)`, free names in its output resolve against that module's own functions and `struct`/`data` helpers before inner macros expand (so Tier-1 cached library expansions and whole-program expansions agree).
    - Resolution is scope-aware (local/pattern binders shadow module names; `result` is bound only in leading `ensures`; special-form heads, contract clauses, return types, caps, quoted data, quasiquotes, and `case` keys stay intact while `,x`/`,@x` holes and refinements resolve). Hand-written code and top-level/cross-module macro outputs are never rewritten.
    - Generated global definition names (`/`-free `def`/`def-`/`defun`/`defun-local` and `struct`/`data` helpers) are conflict-checked across scopes (`Module error: generated definition ... conflicts with ...`): two scopes may define the same name only when structurally equivalent up to local `var#` gensym renaming and identical visibility (global or data-position gensyms must match verbatim). Variant/field names in modular programs may not contain `/`.
  - **Residual limits**: Helper functions belonging to *another* module, data-derived symbols (`(sym "f1")`), and tables of quoted lists or function names probed with quoted keys (where the table's *values* are later used as code) are not tracked by the flow analysis; expanded inside the defining module they resolve at the expansion site (above), and anywhere else they silently resolve to the caller's function of the same name.

### Runtime Splicing, Name Clashes & Expansion Budgets

- **Proper-list check for `,@`**: `unquote-splicing` (`@`) requires a proper list at runtime in **every** pipeline, including ordinary non-macro code (`unquote-splicing: expected proper list, got X`).
- **Name clashes**: A `def`/`defmacro` collision, a `defmacro`/`defmacro` collision, or a local definition sharing the name of an imported macro is a **compile error** (as is a top-level definition sharing the name of any unqualified import; see [Modules & Imports](#modules--imports)). (A local *variable* binding with the same name as a macro, including a `match`/`recv-match` pattern variable bound at any nesting depth, simply shadows/suppresses expansion in its scope.)
- **Reserved user names**: Defining a user `def` named `__xam_*` is rejected.
- **Macro-time helpers named like builtins**: a helper such as `(def string-find ...)`, `(def not ...)` or `(def nth ...)` is what macro bodies call, but the expander's own code (the privacy check of macro output, expansion-site resolution, and each macro's argument-count check and argument bindings) always calls the real builtins, so such a helper can neither hide a private symbol from the privacy check nor change how output resolves or how arguments bind.
- **Macro output is source syntax**: symbols, numbers, strings, lists (dotted pairs included) and plain vectors. A map, packed vector, closure or future anywhere in an expansion, even under `quote`, is a compile error (`Macro output cannot contain a value with no source syntax: #<map:1>`) in every pipeline, `alien-eval` included.
- **Declarations resolved before expansion**: a macro cannot emit `(module ...)` or `(import ...)` (`Macro expansion cannot emit (import ...) declarations`).
- **`defmacro` placement**:
  - `defmacro` must sit at top level or directly inside a `(module ...)` body (user-written `(progn (defmacro ...))` fails, though macros may emit `(progn ...)` containing `defmacro` for the next expansion pass).
  - User top-level/module `(progn ...)` splices into top-level forms only when it calls a macro; otherwise it stays one expression (so declarations inside it raise `Unbound variable` in both compiler and `alien-eval`).
- **Types are never expanded**: `(type ...)` aliases, parameter, binder and field types, `lambda` `-> RetType` annotations and `def` return types stay untouched, so a user macro named `vec` cannot retype `(vec i64)`. Only the predicate of a return refinement `-> (T pred)` (one that mentions `result` or starts with a comparison or type predicate) expands as code, exactly as in `alien-eval`.
- **No nesting limit**: an expanded top-level form may nest deeper than the 256 levels the sandbox result copy accepts; such a batch is rerun with a flat postfix encoding of its result.
- **Expansion limits**:

  - **Maximum expansion depth:**
    - **Value:** `256`
    - **Notes:** Enforced in native expander and `alien-eval`
  - **Maximum total expansions:**
    - **Value:** `200,000`
    - **Notes:** Enforced in native expander and `alien-eval`
  - **Native step budget per sandbox batch:**
    - **Value:** `5 × 10^7` base + `10^6` / macro call site
    - **Notes:** Call site = macro name in head position outside quoted data; bonus capped at `3 × 10^4` steps per code pair of the batch so it stays bounded by source size
  - **Native per-compilation step pool:**
    - **Value:** Starts at `2 × 10^8`, gains same per-batch bonus, hard cap `10^9`
    - **Notes:** Runaway-expansion guard across batches
  - **Native memory per sandbox batch:**
    - **Value:** `64 MiB`
    - **Notes:** `alien-eval` enforces depth and count only (no step meter)
  - **Sandbox AST node budgets (`xa-jit-sandbox`):**
    - **Value:** `<= 10,000` pre-macro, `<= 20,000` post-macro
    - **Notes:** Plus `<= 64` `or`-branches in `match`

### Post-Expansion Pruning & Cross-Unit `.xao` Macros

- **Macro-only helper pruning**: After macro expansion finishes, compile-time-only private helpers (`def-`) pulled into a macro program and unreferenced by surviving runtime code are automatically pruned from the output.
  - Helpers carrying contracts (`requires`/`ensures`/`decreases`) or inline refinements are **never** pruned.
  - A helper whose only remaining reference is through its macro-time copy (`__xa_mh_<name>`, which is always stripped) is pruned like any other macro-only helper.
- **`.xao` multi-unit builds**:
  - Only **exported** macros are generated across compilation units.
  - Helper aliases use the exact prefix `__xam_p<digits>_` with separate private/public helper maps and a dedicated type map.
  - Every unit is parsed in isolation, and macro-cache keys are full SHA-256 digests.

---

<a id="pure-concurrency--erlang-style-actors"></a>
## Pure Concurrency & Actors

Alien separates **zero-capability deterministic data parallelism** from **explicit `!actors` message-passing concurrency**, and ships two actor execution models behind the same core message-passing API: stock OS-thread actors by default, and opt-in **ACR (`--acr`)** M:N preemptive green actors. For an end-to-end engineering guide, runnable examples, benchmarks, and guidance on when to pick each model, see the dedicated **[Concurrency Guide](concurrency-guide.md)**.

### Zero-Capability Pure Fork-Join (`par-let`, `pmap-vec`, `pfold`, `par-run`, `future`)

These constructs require **no capability tags**; the compiler statically verifies that their worker expressions/functions are pure. With `--acr`, the same operations use [green actors](acr.md#structured-parallelism-on-green-actors) instead of stock worker threads:

- **[`(par-let ((x e1) (y e2) ...) body...)`](api-reference.md#zero-capability-pure-concurrency)**: Pure structured fork-join supporting 2-level nested divide-and-conquer, affine `!T` unique bindings, and direct Lean 4 extraction (modeled as pure sequential `let` bindings).
- **[`(pmap-vec f v)`](api-reference.md#zero-capability-pure-concurrency)**: Chunked pure parallel map over a vector `v`, returning a new vector.
- **[`(pfold f c e xs)`](api-reference.md#zero-capability-pure-concurrency)**: Deterministic parallel map-reduce with a fixed reduction tree that depends **only** on `n = (len xs)`, never on CPU count or thread scheduling:
  - If `n = 0`, returns `e`.
  - Otherwise, splits `xs` into `K = clamp(floor(n / 32), 1, 4096)` chunks `[floor(j*n/K), floor((j+1)*n/K))` for `j = 0 .. K-1`.
  - Each chunk is folded left starting from `e` via `(c acc (f x))`.
  - The `K` chunk results are then folded left with `c`.
  - **Determinism guarantee**: The result is bit-for-bit identical across 1 core, 4+ cores, and `alien-eval` for *any* combiner `c`, and equals the plain left fold `c(...c(c(e, f(x0)), f(x1))..., f(xn-1))` whenever `n < 64` or whenever `c` is associative with identity `e`.
- **`(par-run thunks)`**: Evaluates a vector of zero-argument pure thunks in parallel and returns a vector of their results in input order.
- **[`(future expr)`](api-reference.md#zero-capability-pure-concurrency) / `(force fut)` / `(futurep v)`**: Lazy/async worker-pool computation typed as `(future T)` (with `(force fut) -> T`, `(futurep v)` flow-sensitive narrowing, runtime `futurep` guard on tag 5 / subtag 176, and inline fallback inside sandboxes). See [Parameterized Futures (`(future T)`)](#parameterized-futures-future-t). Futures are reclaimed whether or not they are forced.

### Zero-Copy Borrowed `pmap`

[`(pmap f xs)`](api-reference.md#os-thread-actors--distributed-tcp-nodes) (`!actors`, with a statically verified pure worker `f`) provides zero-copy borrowed fork-join parallelism over a list:

- Shares read-only inputs directly across pool workers with **zero `mmap`/`munmap` for `<= 126` items**.
- Uses caller scratch-heap swap and `with-arena` frame isolation.
- Captures traps deterministically at the **lowest failing index**.

### `catch-return` Barrier in Concurrent Tasks

Every concurrent task body (`pmap`, `pmap-vec`, `pfold`, `par-let`, and `future`) establishes a `catch-return` barrier:

- Executing `(return-val ...)` inside a task body **cannot** exit an enclosing `catch-return` outside the task and raises `return-val outside catch-return` in every mode (AOT, JIT, sandbox, and `alien-eval`).
- The task barrier does **not** count toward the 1,709-level `catch-return` nesting limit.

### Actor Message-Passing Primitives (`!actors`)

Functions tagged `!actors` spawn and communicate with isolated, share-nothing actors ([`examples/multicore_actors.aln`](../examples/multicore_actors.aln)) using the same core primitives on both stock OS-thread actors and ACR `--acr` green actors:

- **Lifecycle & identity**: [`(spawn fn args)`](api-reference.md#os-thread-actors--distributed-tcp-nodes) creates an isolated actor with a private heap and guarded stack; `(self)` returns the calling actor's `pid` (see [Typed Actors (`(pid M)`)](#typed-actors-pid-m) for typed actor handles).
- **Mailboxes & receives**: [`(send pid msg)`](api-reference.md#os-thread-actors--distributed-tcp-nodes) enqueues asynchronously into `pid`'s lock-free MPSC mailbox (checking `msg` against `M` when the target handle has type `(pid M)`); [`(recv)`](api-reference.md#os-thread-actors--distributed-tcp-nodes) blocks for the next message; `(recv-timeout ms)` returns `(cons 'ok msg)` or `nil` on timeout.
- **Selective [`recv-match`](api-reference.md#os-thread-actors--distributed-tcp-nodes)**: Matches messages out of order while preserving unmatched messages in a GC-rooted FIFO stash, supporting ADT/structural patterns, `:when` guards, and monotonic `(:after ms ...)` timeouts:

  **Alien:**

  ```lisp
  (def- collect-results ((k i64) (acc i64)) -> i64 !actors
    (if (<= k 0)
      acc
      (recv-match
        ((WorkResult id val) :when (> id 0)
         (collect-results (- k 1) (+ acc val)))
        ((:after 5000)
         (error "Timed out waiting for actor worker result")))))
  ```

  **Rendered Erlang (`build/alien --render erl`):**

  ```erlang
  % local
  % !caps: !actors
  % -spec collect_results(integer(), integer()) -> integer().
  collect_results(K, Acc) ->
      case (K =< 0) of
          true -> Acc;
          false ->
              receive
                  {workresult, Id, Val} when (Id > 0) -> collect_results((K - 1), (Acc + Val))
              after 5000 ->
                  error("Timed out waiting for actor worker result")
              end
      end.
  ```

  See full rendered Erlang views of the runnable actor demos in [`docs/rendered/erlang/examples/multicore_actors.erl`](rendered/erlang/examples/multicore_actors.erl) and [`docs/rendered/erlang/examples/tcp_actors.erl`](rendered/erlang/examples/tcp_actors.erl).

  A `:when` guard may receive too (`recv`, `recv-timeout`, a nested `recv-match`, inside `xa-try` or not). It sees the whole mailbox in arrival order, including the message under test, and tracks messages by identity rather than value so duplicates such as two `'a` messages are never confused.

  If the guard consumes the message under test, a truthy guard still runs its arm while a falsy one skips that message's remaining arms. Messages already tested are not tested again; the rest, including any the guard moved into the stash, are tested next.
- **Monitoring**: [`(monitor pid)`](api-reference.md#os-thread-actors--distributed-tcp-nodes) delivers a unidirectional `(down pid normal)` or `(down pid error)` notification to the calling actor when `pid` exits.
- **Zero-copy large binaries**: Immutable strings/binaries `>= 4 KB` sent between actors are promoted once to off-heap atomic ref-counted `SHARED_BIN` buffers and shared across threads with zero copies (`eq` preserves pointer identity across fan-out).
- **Stock OS-thread actors & distributed TCP nodes (`!net`)**:
  - On stock Alien (default), each actor runs on its own Linux `clone` OS thread with a private `2 MiB` nursery (zero global STW GC pauses) and a `2 MiB` stack guarded by a `PROT_NONE` red-zone page (`gs:[504]`, raising `LispError: Stack overflow` rather than `SIGSEGV`; the main thread limit comes from `RLIMIT_STACK`, capped at `1 GiB`).
  - Stock builds also support distributed [`node-listen`](api-reference.md#os-thread-actors--distributed-tcp-nodes) / [`node-connect`](api-reference.md#os-thread-actors--distributed-tcp-nodes) routing to remote PIDs (`make-pid`) over loopback-by-default (`127.0.0.1`) TCP with mandatory `ALIEN_NODE_COOKIE` mutual HMAC-SHA256 authentication and bounded back-pressure (see [Verification & Security](verification-and-security.md#7-authenticated-loopback-tcp-actor-transport-node-listen--node-connect)).

### Fault Tolerance & Supervision ([`lib/acr_supervisor.aln`](../lib/acr_supervisor.aln))

When compiling with `--acr --lib-dir lib`, import `(import acr_supervisor)` (or `(import acr_supervisor :as sup)`) for Erlang/OTP-style bidirectional links, exit trapping, explicit exit signals, and restart supervisors:

- **`(link pid)` / `(unlink pid)`**: Establish or remove a bidirectional link; an abnormal exit propagates to linked peers unless they trap exits.
- **`(trap-exit flag)`**: Enables (`t`) or disables (`nil`) exit trapping on the current actor, delivering exit signals as `(exit from-pid reason)` mailbox messages instead of terminating the actor.
- **`(exit-actor pid reason)`**: Sends an exit signal (including untrappable `'kill`) to `pid`. Untrappable `'kill` bypasses the mailbox and terminates immediately; non-`'kill` signals to a `trap-exit` actor obey `ALIEN_ACR_MAX_MBOX` (raising `mailbox capacity exceeded` at cap), whereas runtime-generated linked `exit` and local/remote monitor `down`/`:down` notices are cap-exempt.
- **`(start-supervisor strategy child-specs max-restarts)`** and **`(start-supervisor-opts strategy child-specs max-restarts max-seconds)`**: Starts a supervisor actor managing `(list id fn args)` child specs under `'one-for-one`, `'one-for-all`, or `'rest-for-one` restart strategies with a sliding restart-intensity window (`max-restarts` within `max-seconds`; `start-supervisor` defaults to 60 seconds). See [Concurrency Guide: Links, Trapping Exits & Supervision Trees](concurrency-guide.md#5-links-trapping-exits--supervision-trees) for protocol messages and full examples.

### Non-Blocking Socket & File I/O under ACR

Under `--acr`, blocking sockets and filesystem builtins never stall scheduler worker threads:

- **IPv4/IPv6 TCP & UDP ([`lib/acr_net.aln`](../lib/acr_net.aln))**: `(import acr_net)` exposes `acr-tcp-*`, `acr-udp-*`, DNS, and zero-copy `sendfile`/`splice` transfers, backed by an owned 4,096-slot handle table, `MSG_NOSIGNAL`, and per-worker Linux `epoll` shards (with dedicated fallback reactors, opt-in `io_uring` via `ALIEN_ACR_IO_URING=1`, and `kqueue` on Apple targets; dual-arch x86-64 and AArch64).
- **Unix domain sockets (`unix-*`)**: All 8 `AF_UNIX` builtins (`unix-listen`, `unix-connect`, `unix-accept`, `unix-read-line`, `unix-read-line-bounded`, `unix-write`, `unix-write-bounded`, `unix-close`) are multiplexed non-blockingly through the same reactor.
- **Dirty I/O file operations**: `read-file`, `write-file`, `append-file`, `bytes-write-file`, `sys-stat`, `sys-mkdir`, `sys-rename`, and `sys-unlink` park the calling green actor in `ST_WAITING_IO` (state 5) and offload syscalls to a bounded dirty I/O OS thread pool (`ALIEN_ACR_DIRTY_WORKERS`, default 2, range 1..16).

### Futures & Closures in Actor Messages

- **Futures**: Sending a `future` to a local actor via `send` or as a `spawn` argument (bare or nested inside a list, vector, or map) is supported. Sending a future to a remote (TCP) PID raises `Unserializable message value`.
- **Closures**: Closures are rejected in both local and remote actor messages (including under `--acr`).

### Opt-In M:N Green Actors (ACR: `--acr`)

Alien ships with lean native OS-thread (`clone`) actors by default so CLI tools, scripts, and pure fork-join workloads pay zero scheduler or preemption overhead. For high-fanout servers, supervision trees, rapid actor churn, and preemptive fairness across tens to hundreds of thousands of actors, opt into **ACR (Alien Concurrent Runtime)** via `build/alien --acr` (or `--runtime=acr`, supporting both `--target x86-64-linux` and `--target aarch64-linux`):

- **Zero stock cost**: Default builds without `--acr` never invoke ACR codegen or runtime code, and [eligible actor-free x86-64 files](acr.md#1-zero-stock-cost--repository-layout) passed to `--acr` can delegate to stock compilation unless `--no-actor-fastpath` is specified.
- **Lightweight green actors**: Each ACR actor uses a `16 KiB` initial nursery (`ALIEN_ACR_NURSERY_KB`) and a `256 KiB` guarded stack (`ALIEN_ACR_STACK_KB`), scheduled preemptively by reduction count (`ALIEN_ACR_BUDGET`, default 2000) with zero-syscall context switches (x86-64 `wrgsbase` / AArch64 `x28`), work-stealing with Dekker idle-worker wakeups, slab slot recycling, and pooled TC detachment.
- **Supported I/O and fail-closed rejections**: TCP/UDP/Unix sockets and distributed TCP actor nodes (`node-listen`/`node-connect`) park non-blockingly on the reactor and dirty I/O pool. File and metadata operations, `read-line`, `sys-exec`, and `proc-*` also use the dirty I/O pool (with forced-exit subprocess cancellation). `--acr` rejects only `xa-jit-call`, `xa-jit-sandbox*`, and `mmap-file`.
- **Next reading**: See the **[Concurrency Guide](concurrency-guide.md)** for full examples, benchmarks, and guidance on when to use (or skip) ACR, and the **[ACR Runtime Reference](acr.md)** for internal architecture and tuning details.

### Fresh `with-arena` Budget per Task

Every concurrent task body (`pmap`, `pmap-vec`, `pfold`, `par-let` bindings, and `future` bodies) starts with its own fresh 64-level [`with-arena`](#scoped-pure-bump-arenas-with-arena) budget whether run on a worker, stolen, or inlined (opening a 65th nested arena raises `with-arena nesting depth exceeded`).

This holds across x86-64/AArch64 (AOT and JIT), `alien-eval`, and `alien-air-eval` (inside `xa-jit-sandbox`, inline tasks share the caller's budget because `xa-try` is unavailable there).

---

## Coding Best Practices

These guidelines reflect the conventions enforced across Alien's standard library, native tools, and scripts.

- **Hot-Kernel Optimization Annotation (`;; @opt-hot`):** Place `;; @opt-hot` above a top-level `def`, `def-`, `defun`, or `defun-local` (or inside the direct body of a single-level `(module <m> ...)`) to target that function automatically under `-O2 --opt-notes` and `--fail-on-opt-fallback` (`0 B` binary overhead; ignored in ordinary builds). The scanner skips blank lines and intervening `;` comments to bind the next definition (keeping the marker adjacent is recommended style); nested `(module ...)`/`(impl ...)` targets or a dangling `;; @opt-hot` fail closed with exit code `1` (see [`docs/cli-and-tooling.md`](cli-and-tooling.md) and [`docs/designs/compiler/alien-opt-notes-design.md`](designs/compiler/alien-opt-notes-design.md)).

- **Functional Core, Imperative Shell (Minimize Impure Code)**: Keep parsing, domain logic, transformations, formatting, and validation pure (no capability tags). Pure functions are `--caps none` testable, eligible for `-O2` CSE/DCE, parallelizable via [`par-let`](api-reference.md#zero-capability-pure-concurrency)/[`pmap-vec`](api-reference.md#zero-capability-pure-concurrency)/[`pfold`](api-reference.md#zero-capability-pure-concurrency), and directly extractable to Lean 4. Push `!io`, `!fs-ro`, `!fs`, `!net`, `!exec`, `!actors`, and `!try` to thin outer entrypoints and adapters, and prefer `!fs-ro` over `!fs` for read-only filesystem helpers.
- **Use Gradual Static Typing & Parameterized Containers**:
  - Annotate function parameters, return types (`-> T`), `struct` and `data` fields, and typed collections (`(vec T)`, `(list T)`, `(pvec T)`, `(map K V)`, `(fn (A ...) R)`), along with `(type ...)` aliases and [`newtype`](#nominal-newtype), to catch mismatches at compile time and unlock unboxed native storage (`RAW_I64_STRUCT`, `RAW_F64_STRUCT`, unboxed `f64`).
  - Note that `src/xa_*.aln` compiler modules must remain Stage-0 compliant, whereas [`tools/`](../tools/), [`lib/`](../lib/), [`tools/scripts/`](../tools/scripts/), [`examples/`](../examples/), and user code should adopt full gradual typing. Reserve [`--no-typecheck`](cli-and-tooling.md#--no-typecheck-reference--compatibility) only for rapid scratch iteration.
- **Mark Internal Helpers `def-` & Use Canonical 1-Token Defaults**:
  - Mark module-private helpers `def-` rather than `def`: this unlocks closed-world guard elision and unboxed `f64` and `u64` internal calling conventions with no boxed entry wrapper (a public `def` keeps one for external callers), `-O2` inter-procedural bounds-check elimination (BCE), macro-only dead-code pruning, and clean module exports.
  - Prefer canonical 1-token forms (`def`, `def-`, `struct`, `bind`) and [polymorphic defaults](api-reference.md#1-1-token-type-directed-polymorphic-operations) (`len`, `at`, `put`, `str`, `sym`, `int`, `cat`, `sub`, `byte`, `get`, `has`, `del`) over verbose long-form aliases.
- **Follow the 3-Layer Error Handling Split & Safe Equality**: Prefer Layer 1 safe lookups ([`map-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6)/`get-or`, [`vec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6), [`pvec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6), [`list-head-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6), [`try-parse-lisp`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6)) and Layer 2 pure `Option`/`Result` ([`lib/result.aln`](../lib/result.aln), [`let-result`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros), [`let-some`](api-reference.md#11-standard-pure-macro-library-libmacrosaln-15-macros) from [`lib/macros.aln`](../lib/macros.aln)) for expected domain errors. Reserve Layer 3 ([`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) and actor [`spawn`](api-reference.md#os-thread-actors--distributed-tcp-nodes)+[`monitor`](api-reference.md#os-thread-actors--distributed-tcp-nodes)) for coarse fault boundaries. Always compare strings, BigInts, floats, and compound structures with [`equal`](api-reference.md#predicates--equality) (or `=`/`f64=`), never `eq`.
- **Performance & Memory Idioms (Zero-GC Hot Paths)**:
  - Write loops with tail recursion (keeping in mind the [tail-call return-guard caveat](#tail-calls) for indirect `funcall`/`apply` calls returning composite types), and use affine `!T` unique containers (`!map`, `!vec`, `!i64-vec`, `!f64-vec`) for zero-branch FBIP updates.
  - Wrap short-lived intermediate allocations in [`(with-arena ...)`](#scoped-pure-bump-arenas-with-arena), use [`slice`](api-reference.md#zero-copy-slices-slice), [`bytes-*`](api-reference.md#5-byte-scanners--immutable-binary-operations), [`u8-vec-u64-at`](api-reference.md#packed-32-wide-avx2-u8-vec-21) / [`slice-u64-at`](api-reference.md#zero-copy-slices-slice) + [unboxed `u64` ALU builtins](api-reference.md#unboxed-64-bit-wrapping-arithmetic-25) for zero-allocation 64-bit hashing and binary scanning, [`string-eq-at`](api-reference.md#zero-allocation-string-helpers), and [`string-find`](api-reference.md#zero-allocation-string-helpers) for zero-allocation scanning, and use pure `par-let`/`pmap-vec`/`pfold` for deterministic multicore work.
- **Inline Contracts & Verification**: Attach `requires`/`ensures`/`decreases` clauses or inline refinements `(x i64 (> x 0)) -> (i64 (>= result 0))` to core pure invariants and prove them with [`--verify-native`](verification-and-security.md#3-zero-dependency-native-certifying-verifier---verify-native--alien-verify) or [`--verify`](verification-and-security.md#2-mechanized-lean-4-extraction--alien---verify) (zero runtime overhead by default unless `--check-contracts` is enabled).
- **Documentation, Formatting & Alien-First Scripting**:
  - Place a concise 1-2 line `;;` docblock directly above every top-level definition explaining **why** it exists and **what** it guarantees (never repeating basic parameter/return signatures, avoiding prose em dashes, and leaving no blank line before `def`/`def-` so [`alien-render`](cli-and-tooling.md#7-human-code-review-rendering--git-diffs-alien-render) preserves it).
  - Format code with [`alien-fmt --check`](cli-and-tooling.md#8-formatting--automatic-macro-discovery-alien-fmt), and author repo scripts and tooling as executable `.aln` programs (`#!/usr/bin/env alien-run`, reusing `lib/*`; see [`lib/SCRIPTING.md`](../lib/SCRIPTING.md)) instead of shell or Python unless there is a strong reason to stay outside Alien.

### Idiomatic Example: Functional Core, Imperative Shell

Keep contract-bearing pure core logic in its own zero-capability file (`billing_core.aln`) so `--verify-native --caps none` (or `--verify`) can prove invariants statically without pulling in `!io` entrypoints:

```lisp
;; billing_core.aln -- pure, contract-verified domain rule (`--caps none`)
;; Clamp a positive debit against a non-negative balance.
(def clamp-debit ((bal i64 (>= bal 0)) (amt i64 (> amt 0))) -> (i64 (>= result 0))
  (if (<= amt bal) (- bal amt) 0))
```

```bash
build/alien --file billing_core.aln --verify-native --caps none --json
# => {"ok":true,"stage":"verify-native",...,"contracts":1,"specs":1,"vcs":6,"kernel_certs":4,...}
```

Then wire parsing (`lib/result.aln` + `lib/macros.aln`) and `!io` printing in a thin outer shell (`billing_cli.aln`):

```lisp
(import result)
(import macros)

;; Reject fields that are not exactly one bounded integer before adding them.
(def- parse-budget-field ((text str)) -> (Result i64 str)
  (let-result ((forms (parse-lisp-result text)))
    (match forms
      ((list n) :when (and (numberp n) (not (f64p n)) (<= -1000000 n) (<= n 1000000))
       (Ok n))
      (_ (Err "expected one integer between -1000000 and 1000000")))))

;; Parse two budget fields and enforce a non-negative total.
(def- total-budget ((cfg (map str str)) (k1 str) (k2 str)) -> (Result i64 str)
  (let-result ((a (parse-budget-field (map-get-or cfg k1 "0")))
               (b (parse-budget-field (map-get-or cfg k2 "0"))))
    (let ((sum (+ a b)))
      (if (< sum 0)
        (Err "budget must be non-negative")
        (Ok sum)))))

;; Clamp a positive debit against a non-negative balance.
(def- clamp-debit ((bal i64 (>= bal 0)) (amt i64 (> amt 0))) -> (i64 (>= result 0))
  (if (<= amt bal) (- bal amt) 0))

;; Thin imperative shell: isolate I/O and error reporting at the entrypoint.
(def main () !io
  (let ((cfg (map "ops" "40" "ml" "25")))
    (match (total-budget cfg "ops" "ml")
      ((Ok total) (print (clamp-debit total 15)))
      ((Err msg) (print-err msg)))
    nil))
```

```bash
build/alien --lib-dir lib --file billing_cli.aln --run main
# => 50
#    nil
```

---

## Detailed Runtime & Parity Semantics

Alien maintains strict value and error parity across AOT (`-O1`, `-O2`, GC64K), `--jit-aln`, `xa-jit-sandbox`, `--eval-fast`, and `alien-eval`.

### Embedded Stdlib Everywhere

The embedded standard library ([`src/xa_stdlib_embed.aln`](../src/xa_stdlib_embed.aln) and [`src/xa_stdlib.aln`](../src/xa_stdlib.aln), including the 12 public stdlib functions: 6 persistent 32-way vector ops [`pvec-empty`](api-reference.md#persistent-32-way-vectors-pvec-embedded-stdlib), `pvecp`, `pvec-len`, `pvec-ref`, `pvec-set`, `pvec-push`, plus 6 safe lookup/parse helpers [`map-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6), `get-or`, `vec-get-or`, `pvec-get-or`, `list-head-or`, `try-parse-lisp`, alongside [`parse-lisp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), [`format-sexp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), [`format-program`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), [`xa-std-sort-keys`](../src/xa_stdlib.aln#L1552), and [`xa-std-f64-parse`](../src/xa_stdlib.aln#L845)) is present in **AOT, `--jit-aln`, and `xa-jit-sandbox`**.

- **Immunity to user shadowing**: If a user program defines a function with the same name as a builtin (`reverse`, `get`, `cons`, `len`, `str`, `cat`, `<`, `vec`, `apply`, etc.), the compiler respells the embedded stdlib's internal call sites and value references to the real builtins so `map-keys`, `format-sexp`, `parse-lisp`, `format-program`, and `pvec-*` keep working reliably.
- The self-test verifies every builtin in the compiler's builtin tables plus all public stdlib functions across AOT, `--jit-aln`, and sandbox (excluding `xa-jit-*` inside sandboxes, which can never hold `jit`).

### Numeric & Vector Semantics

- **Dynamic `f64` arithmetic**:
  - `+`, `-`, `*` (two or more operands), binary `/`, and `<`, `>`, `=` accept boxed `f64` operands dynamically even when the compiler cannot infer `f64` statically, with the exact same semantics as `f64+`, `f64-`, `f64*`, `f64/`, `f64<`, `f64>`, `f64=` (every comparison with `NaN` is `nil`, signed zero `-0.0`, infinities).
  - Mixing an integer with an `f64` is an error (`Expected integer`) in both typed and untyped code; convert explicitly with `(f64 n)` or `(f64->int x)`. When the first two operands of `+`, `-` or `*` are both `f64` the whole call is an `f64` fold, so a later non-`f64` operand raises `expected an f64 value, got <type>` instead (`(+ 1.5 2.5 3)`), identically for direct calls, `apply`, first-class calls, the sandboxes and `alien-eval`.
  - `<=`, `>=`, and unary `-` are **not** defined on `f64` and raise `Expected integer` in both modes. Negate a float with `(* a -1.0)` or `(* a (f64 "-1.0"))`.
- **`f32-vec` reductions accumulate in `f64`**:
  - [`f32-vec-dot`](api-reference.md#packed-8-wide-avx2-f32-vec-10) and `f32-vec-sum` widen every element to `f64` (the product of two `f32` values is exact in `f64`) and accumulate in `f64` across every path (AVX2 main loop, scalar tail, and SSE2 fallback). Thus `f32-vec-dot` on 40 elements of `1e30` produces `~4.0e+61` (`4.0000001203797307e+61`), matching 3 elements giving `~3.0e+60` (`3.000000090284798e+60`) rather than overflowing to `inf`. Only the 4-wide lane summation order differs between the vector loop and scalar tail.
  - `f32-vec-add` and `f32-vec-scale` are element-wise IEEE `f32` operations on every path (producing `inf` on `f32` overflow).
- **`i32-vec` arithmetic**:
  - [`i32-vec-add`](api-reference.md#packed-8-wide-avx2-i32-vec-9) wraps 32-bit lanes modulo `2^32`; `i32-vec-dot` and `i32-vec-sum` return exact arbitrary-precision integers.
- **`f64-vec` representation, coercion & numerics**:
  - `f64-vec` is a distinct typed vector with its own header subtag (`f64-vecp`), printing as `#<f64-vec:N>` (never as a string). Every [`f64-vec-*`](api-reference.md#native-scalar-f64--256-bit-avx2fma3-f64-vec-32) operation rejects other types, and string operations reject `f64-vec`s.
  - `equal` and HAMT map keys compare elements IEEE-style (`0.0 == -0.0`, `NaN != NaN`).
  - **Coercion rule**: Element writes (`f64-vec-from-list`, `f64-vec-set`, `put`) accept integers and convert them to `f64`; scalar operands (`f64-vec-scale`, `f64-vec-axpy`) **must** be `f64`.
  - **Cross-CPU rounding**: AVX2+FMA3 kernels and the SSE2 fallback reduce `f64-vec-dot` / `f64-vec-sum` in different orders and FMA fuses multiply-add, so results can differ in the last bits across CPUs with vs. without AVX2+FMA3. On CPUs with FMA, x86-64 and AArch64 results match bit-for-bit, and reductions over `>= 128 KB` vectors use a fixed 4-chunk summation order, so results never depend on core count or the sandbox.
  - **Lean 4 model**: The predicate `f64-vecp` is accepted under `--lean`/`--verify` (mapping to `aF64VecP` over `AVal.f64vec`), while all `f64-vec-*` data/SIMD operations fail closed (`forbidden impure form` / unmodeled op).
- **Strict byte/string/slice checks**: [`bytes-concat`](api-reference.md#5-byte-scanners--immutable-binary-operations), `string-join`, and `slice-eq` strictly validate their arguments and raise `Expected pair` / `Expected string` on non-list, improper-list, or non-string/slice inputs on both targets and in `alien-eval`.

### Equality (`eq` vs `equal`)

- **[`eq`](api-reference.md#predicates--equality)** compares fixnums, symbols, `nil`, and `t` by value, but is **only a pointer/identity test on heap values** (bignums, strings, `f64`, pairs, vectors, maps, structs, etc.). For two heap objects with identical contents, the result of `eq` is **implementation-defined** (constant folding may share one literal, and backends differ).
- **[`equal`](api-reference.md#predicates--equality)** performs structural value equality across all types (IEEE-style on floats and `f64-vec`: `0.0 == -0.0`, `NaN != NaN`).
- **Nesting cap**:
  - `equal` (and `member`/`assoc`) expands at most 512 container levels (`LispError: Maximum recursion depth exceeded` on distinct containers 512 levels deep), while leaves compare at any depth and `eq`-identical values run a depth-unlimited NaN scan.
  - Map entries compare independently of bucket order (definite inequality wins over depth overflow), and map keys use a fresh budget like `get`, identically across all backends and `alien-eval`.
- Always use `equal` (or `=` / `f64=`) to compare bignums, strings, floats, or compound structures. `alien --verify` rejects programs whose result depends on `eq` of two bignums or heap values.

### Tail Calls

Tail calls execute in constant stack space on both x86-64 and AArch64:
- **Guarded & indirect tail calls:** `funcall`, `apply`, and functions with scalar or built-in collection return types (`any`, `bool`, `i64`, `f64`, `str`, `sym`, `pair`, `list`, `vec`, `map`, `fn`, `slice`, `pid`, packed SIMD vectors) run in O(1) stack via [`rt_tail_guard`](../src/xa_air_rt_link_b.aln#L1013).
- **Direct & raw-`f64` tail calls:** Direct tail calls (including mutual recursion) to known callees with matching `struct`, `data`/ADT, or `pvec` return types jump in O(1) stack. A `def-` returning raw unboxed `f64` ([AIR §7.2](air.md#72-entries-and-representations)) executes an indirect closure/`funcall`/`apply`/`dyn` tail call as an ordinary call that checks and unboxes the result (no tail-call loop passes through one).
- **Branching `fx+`/`fx*` TRMC at `-O2`:** This `-O2` optimization applies to eligible branching self-recursive functions, requiring (among other conditions, such as a single `"val"` return value, no exception handlers, arena scopes, stack allocas, or closure-self ops, and disabled under `--opt-size`/`--wasm-compact`) a single accumulator operator (`fx+` or `fx*`) across all matching return blocks, bounded CFG size (`<= 32` blocks and `<= 128` instructions), no tailcalls, provably-fixnum operands, and `>= 2` direct self-calls in the matching block. For eligible functions, the trailing self-call reuses the current frame via an accumulator loop while earlier self-calls still grow the stack, and this pass does not transform single-call linear recursion (`1` self-call in the block).

> **Caveat (Composite Return Guards on Indirect/Cross-Type Tail Calls)**:
> Inside a function declaring a `struct`, `data`/ADT, `pvec`, or multi-value `(values ...)` return type, an **indirect** tail call (`funcall`/`apply`) or a call to a callee that does not already enforce the same return guard runs the return check in the caller's frame rather than through `rt_tail_guard`, so unbounded indirect recursion returning a `struct`, ADT, or `pvec` can hit `LispError: Stack overflow`.
>
> Direct/mutual tail calls between functions with matching `struct`/`data`/`pvec` return types, and all tail calls in unannotated, `-> any`, `-> bool`, or built-in scalar/collection return functions, run in constant stack space.

Additional `apply` and profiling rules:
- **`apply` fast path**: Uses a fast path when the target is a fixed-arity closure called with `<= 6` arguments; all other cases (variadic builtins, `> 6` arguments, arity mismatch, improper list) fall back to the ordinary call path with exact diagnostics.
- **`apply` argument-count cap**: `(apply f xs)` accepts **arbitrarily long lists** for the six variadic builtins `+`, `*`, `list`, `vec`, `append`, and `cat`. All other callees are capped at **1,030 arguments** with named arity diagnostics.
- **`--profile`**: When profiling is active, the ordinary call path is used so call frames are recorded accurately.

### Canonical `map-keys` Order

[`(map-keys m)`](api-reference.md#persistent-32-way-hamt-maps-map) returns keys in a single **canonical, deterministic total order** independent of insertion order, the per-process `getrandom` hash seed (which stays randomized as a HashDoS defense), optimization tier (`-O1`/`-O2`), GC size, JIT, sandbox, or `alien-eval`.

Keys are compared first by **kind rank**, then ordered within the kind:

- **`0`:**
  - **Kind:** Integers (fixnum & BigInt)
  - **Within-Kind Ordering:** Numerically ascending
- **`1`:**
  - **Kind:** `f64`
  - **Within-Kind Ordering:** Numerically ascending, with every `NaN` last (`-0.0` and `0.0` are the same top-level map key; inside compound keys `-0.0` orders before `0.0`)
- **`2`:**
  - **Kind:** Strings
  - **Within-Kind Ordering:** Bytewise (UTF-8 byte order; shorter prefix first)
- **`3`:**
  - **Kind:** Symbols
  - **Within-Kind Ordering:** Bytewise by symbol name
- **`4`:**
  - **Kind:** `nil`
  - **Within-Kind Ordering:** Singleton
- **`5`:**
  - **Kind:** Pairs / lists
  - **Within-Kind Ordering:** Lexicographically (`car`, then `cdr`; e.g., `nil < (1 2) < (1 2 3) < (1 3)`, shorter list first)
- **`6`:**
  - **Kind:** Flat vectors (`vec`)
  - **Within-Kind Ordering:** By length, then element-wise
- **`7`:**
  - **Kind:** Maps (`map`)
  - **Within-Kind Ordering:** By size, then by their own sorted `map-keys`, then by values in that key order
- **`8`:**
  - **Kind:** Slices (`slice`)
  - **Within-Kind Ordering:** Bytewise
- **`9`:**
  - **Kind:** `i64-vec`
  - **Within-Kind Ordering:** By length, then element-wise numerically
- **`10`:**
  - **Kind:** Other handles (PIDs, closures, futures, etc.)
  - **Within-Kind Ordering:** Bytewise by printed form (`#<pid:0.1>`, `#<fn>`, `#<future>`)
- **`11`:**
  - **Kind:** `f64-vec`
  - **Within-Kind Ordering:** By length, then element-wise in IEEE order (`NaN` last; `0.0` and `-0.0` tie on equality)
- **`12-14`:**
  - **Kind:** Packed `f32-vec` (`12`), `i32-vec` (`13`), `u8-vec` (`14`)
  - **Within-Kind Ordering:** Classified after `f64-vec` in [`xa-std-kr`](../src/xa_stdlib.aln#L972) and compared by length, then element-wise (`f32-vec` in float order; `i32-vec`/`u8-vec` numerically)

> **Determinism tie exception**: Handles with identical printed forms, specifically two or more **closures** (`#<fn>`) or **futures** (`#<future>`), have no run-stable tie-breaker without running them, so multiple such keys in one map may appear in an unspecified relative order across runs.
>
> Likewise, because keys containing `NaN` are never `equal`, multiple distinct `NaN` keys may appear in any relative order (they print identically and are interchangeable). Every other key kind (including PIDs, `f64-vec`, `f32-vec`, `i32-vec`, and `u8-vec`) has a strict total order.

Implementation & complexity guarantees:
- **Iterative structural comparison**: Compound keys are compared iteratively on an explicit work stack with no recursion limit beyond key depth. (Only keys that collide in the depth-limited hash and invoke `equal` on insertion can hit the recursion-depth error, well before `map-keys`.)
- **Bounded key hashing**: A key's structural hash reads at most 32 slots per vector and 16 levels, and every lookup or update charges a per-call work budget of 262,144 units (1 per node plus its hashed slots, 1 per 512 bytes of string/slice payload), so a key that is a heavily shared DAG (32 references to the same vector, 8 levels deep) hashes in bounded time. Equal keys always hash alike: when the budget runs out inside a map key, that map contributes only its size.
- **O(n log n) GC-safe merge sort**: Implemented in the embedded stdlib as [`xa-std-sort-keys`](../src/xa_stdlib.aln#L1552) (reached via runtime hook [`xfn___xa_sort_keys`](../src/xa_comp_mod_xao.aln#L1705)) using bottom-up merge sort with decorate-sort-undecorate (each key is classified once; slices and `f64` values are compared bytewise/numerically without printing).
- **Sandbox metering**: Inside `xa-jit-sandbox`, `map-keys` executes the sandbox's own fuel-metered, stack-guarded `xa-std-sort-keys` copy under the sandbox memory limit, and charges **4 fuel units per key upfront** for HAMT traversal.
- **Order-independence of all other map operations**: `get`, `has`, `len`, `equal`, `map-merge` (right operand wins), `map-from-pairs` (last duplicate wins), and `str`/`format-sexp` (`#<map:N>`, size only) do not depend on internal bucket order.
