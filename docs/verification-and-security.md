# Alien Verification & Security

This page documents Alien's formal verification pipeline and security architecture:
- **Formal verification:** contracts, Lean 4 extraction and model fidelity, the zero-dependency native certifying verifier, and proof-carrying E-graph optimization.
- **Runtime security:** static effect/capability isolation, W^X + `seccomp-bpf` sandboxes, and authenticated TCP actor transport. For trusted Typed Alien-S code, the [syscall opt-in](cli-and-tooling.md#9-standalone-toolchain-reference) does not imply sandbox safety: the independent verifier checks the CLI-selected ABI, rejects traps in ISR leaves, and rejects reads of clobbered registers until redefinition. Only `rax` or `x0` is a fresh syscall result. The kill sets are `rax, rdi, rsi, rdx, r10, r8, r9, rcx, r11` on x86-64, `x0..x5, x8` on Linux AArch64, and `x0..x18` on bare-metal AArch64.
- **Cryptography:** for Alien's zero-dependency cryptography stack, constant-time assurance matrix, and audit/FIPS/zeroization status, see **[Cryptography](cryptography.md)**.

> **Related docs:** [README](../README.md) · [Cryptography](cryptography.md) · [Dual-Body Verified Hardware Leaves](verified-hardware-leaves.md) · [Language Guide](language-guide.md) · [API Reference](api-reference.md) · [CLI & Tooling](cli-and-tooling.md) · [Internals & Known Issues](internals.md) · [AIR Spec](air.md)

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/lang-verif-lean-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/lang-verif-lean-light.svg"><img src="assets/bench/lang-verif-lean-light.svg" alt="Lean 4 Proof Effort: Alien vs. C11 Machine Model" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/lang-verif-hazards-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/lang-verif-hazards-light.svg"><img src="assets/bench/lang-verif-hazards-light.svg" alt="Static Verification Hazards Across 7 Languages" width="390"></picture>
</p>

## Table of Contents

- [Why Formal Verification (and Why Lean 4)?](#why-formal-verification-and-why-lean-4)
  - [How Auto-Extracted Verification Catches Bugs (Example Workflows)](#how-auto-extracted-verification-catches-bugs-example-workflows)
  - [What Happens When Requirements Change?](#what-happens-when-requirements-change)
  - [Beyond Rust: What Alien Proves That a Borrow Checker Cannot](#beyond-rust-what-alien-proves-that-a-borrow-checker-cannot)
  - [Real Extracted Theorems in This Repository](#real-extracted-theorems-in-this-repository)
  - [Empirical Proof: Real Bugs Caught by Verification](#empirical-proof-real-bugs-caught-by-verification)
1. [Contracts & Inline Refinements](#1-contracts--inline-refinements)
2. [Mechanized Lean 4 Extraction & `alien --verify`](#2-mechanized-lean-4-extraction--alien---verify)
3. [Zero-Dependency Native Certifying Verifier (`--verify-native` / `alien-verify`)](#3-zero-dependency-native-certifying-verifier---verify-native--alien-verify)
4. [Proof-Carrying Parallel E-Graph Optimizer (`--opt` / `alien-opt`)](#4-proof-carrying-parallel-e-graph-optimizer---opt--alien-opt)
5. [Static Effect & Capability System (`!caps` / `!dyn`)](#5-static-effect--capability-system-caps--dyn)
6. [Hardened W^X Sandboxing (Tier 1 & Tier 2)](#6-hardened-wx-sandboxing-tier-1--tier-2)
7. [Authenticated Loopback TCP Actor Transport (`node-listen` / `node-connect`)](#7-authenticated-loopback-tcp-actor-transport-node-listen--node-connect)

---

## Why Formal Verification (and Why Lean 4)?

In plain terms, Alien's built-in verification provides machine-checked prevention for entire bug classes (use-after-free, data races, integer overflow, SQL/HTML injection, out-of-bounds access, and broken business invariants) across **every possible input**, not just tested cases.

You do not need to know Lean or formal-methods theory to use it: write ordinary pure functions with short one-line contracts, and Alien's verifiers prove them automatically.

When you see **"zero `sorry`"** in Alien's docs or output, every proof step was checked by a small mathematical kernel with zero skipped proof steps inside Lean (each theorem holds within its stated formal model and assumptions).

Most software engineers are used to catching bugs with **unit tests**, **fuzzing**, and **type checkers**. Formal verification solves a different problem: proving that a rule holds for **every possible input**, not just the inputs you tested.

- **Unit tests:**
  - **What It Guarantees:** Specific input/output examples pass.
  - **What It Can Still Miss:** Untested boundary values, rare combinations, or subtle bugs that tests written by the same author (or AI agent) share blind spots on.
- **Fuzzing / property tests:**
  - **What It Guarantees:** Thousands or millions of sampled inputs pass.
  - **What It Can Still Miss:** Rare edge cases (for example, a specific 64-bit boundary, deep AST shape, or rare branch condition) that random search never hits.
- **Formal verification (`--verify` / `--verify-native`):**
  - **What It Guarantees:** A mathematical proof that the property holds for **all** valid inputs, checked by a small independent proof kernel.
  - **What It Can Still Miss:** Bugs in the specification itself (if you specify the wrong requirement) or behavior outside the verified model (see [Model-Fidelity Policy](#model-fidelity-policy)).

### What Is Lean 4?

**Lean 4** is an open-source theorem prover and programming language. When Alien runs `alien --verify`, it translates your pure Alien functions and contracts into Lean 4 definitions and theorems.

Lean's small, independently audited type-checking kernel then checks every step of the proof. If any branch is missing, any assumption is unjustified, or any edge case can violate a postcondition, the kernel rejects it. A result with **`0 sorry`** means the proof has zero skipped proof steps inside Lean (standard axioms only, within each theorem's stated formal model).

### Why It Matters in Practice (Especially for AI Agents)

- **Closing the AI review gap**: AI coding agents can write thousands of lines of code and matching unit tests in minutes, but tests authored by the same agent can silently mirror the same misunderstanding. A proof kernel cannot be talked into passing a buggy branch.
- **Zero-cost safety invariants**: Proving bounds checks, non-negative quantities, exhaustive `match` handling, termination (`decreases`), and security-filter invariants eliminates whole bug classes statically while adding zero runtime overhead in release builds.
- **Trusting aggressive compiler optimizations**: With proof-carrying optimization (`alien-opt --emit-lean-proof`), the optimizer emits a machine-checkable proof that each algebraic rewrite preserves the original program's behavior.

### Why Verification Is Practical in Alien (Unlike C, Rust, Go, or Python)

Formal verification has historically been expensive in mainstream languages because you must manually model mutable memory, pointer aliasing, framing conditions (proving a write to `A` did not corrupt `B`), and signed-integer undefined behavior before you can prove anything about your actual logic.

Alien removes that overhead by construction:

- **Strictly immutable & pure by default**: A pure Alien function behaves directly like a mathematical function, with no mutable globals or hidden side effects.
- **Managed GC & exact integers**: No raw pointer arithmetic, no manual `malloc`/`free`, and no signed `int64_t` overflow undefined behavior.
- **1-to-1 mechanical extraction**: `alien-lean` translates unmodified pure Alien code straight into Lean 4 in a few milliseconds (median `extraction_ms` is in [`verif_results.json`](../bench/verify/verif_results.json)).
  - On Workload 5, verifying the same 7 theorems takes **5.09x less handwritten proof code** (`103` vs `524` LOC) than C11.
  - It also requires **53x fewer manual preconditions** (`1` vs `53`) than C11.

### How Auto-Extracted Verification Catches Bugs (Example Workflows)

A fair question from any engineer seeing automatic Lean extraction is: *"If the Lean code and theorems are generated automatically from my Alien file, wouldn't a buggy code change just change the generated theorem too?"*

No, because Alien separates the **specification** (what must hold) from the **implementation** (how it is computed) in two complementary workflows:

#### Workflow 1: Contract-Guarded Refactoring (Zero Handwritten Lean)

Suppose an engineer or AI agent maintains a billing helper whose contract guarantees the remaining balance stays in `[0, balance]` for every non-negative input ([`debit-safe`](../bench/verify/contracts_demo.aln#L41) in [`bench/verify/contracts_demo.aln`](../bench/verify/contracts_demo.aln)):

```lisp
;; Contract (spec): balance >= 0 and spend >= 0 implies 0 <= result <= balance
(def debit-safe ((balance i64 (>= balance 0)) (spend i64 (>= spend 0)))
    -> (i64 (and (>= result 0) (<= result balance)))
  (if (> spend balance) 0 (- balance spend)))
```

<details>
<summary>View in Alien-H (<code>.alh</code>)</summary>

```rust
/// Contract (spec): balance >= 0 and spend >= 0 implies 0 <= result <= balance
pub fn `debit-safe`(balance: i64 where balance >= 0, spend: i64 where spend >= 0) -> (i64 where result >= 0 && result <= balance) { if spend > balance { 0 } else { balance - spend } }
```

</details>

`alien --verify-native` checks the postcondition with Alien's native proof kernel. `alien --verify` generates and checks a Lean 4 theorem like [`debit_safe_spec`](../bench/verify/contracts_demo.lean#L2545). Neither route requires handwritten proofs for this example.

Now suppose an agent simplifies or refactors the body and accidentally drops the overdraft guard:

```lisp
;; Same contract on the signature, buggy body:
(def debit-safe ((balance i64 (>= balance 0)) (spend i64 (>= spend 0)))
    -> (i64 (and (>= result 0) (<= result balance)))
  (- balance spend))
```

<details>
<summary>View in Alien-H (<code>.alh</code>)</summary>

```rust
/// Same contract on the signature, buggy body:
pub fn `debit-safe`(balance: i64 where balance >= 0, spend: i64 where spend >= 0) -> (i64 where result >= 0 && result <= balance) { balance - spend }
```

</details>

Ordinary unit tests with normal inputs like `(debit-safe 100 30) => 70` and `(debit-safe 50 50) => 0` still **pass**. Because the contract on the signature did not change, the generated theorem still demands `0 <= result <= balance` for **all** `balance >= 0` and `spend >= 0`, so both verifiers immediately catch the bug:

```bash
# Fast zero-dependency native verifier (compile + verify)
build/alien --file debit_bug.aln --verify-native --json
# => {"ok":false,"stage":"verify-native","kind":"runtime_error","fn":"debit-safe","error":"alien-verify: error: Verification failed: could not prove ensures in debit-safe","rc":1,...}

# Lean 4 kernel check
build/alien --file debit_bug.aln --verify --json
# => {"ok":false,"stage":"verify","kind":"runtime_error","fn":"","error":".../verify.lean:<line>:<column>: error: unsolved goals","rc":1,...}
```

In code review and CI, a reviewer only needs to verify that the one-line contract signature was not weakened rather than auditing every branch of a complex body refactor.

#### Workflow 2: Separate Locked Spec Files (High-Assurance Code)

For critical subsystems (parsers, compilers, authorization checks, financial ledgers), keep the theorems in a **separate `.lean` file** (protected by CODEOWNERS or CI rules) that imports the auto-extracted definitions. This is how Alien itself verifies [`bench/verify/verif_targets.aln`](../bench/verify/verif_targets.aln):

1. An agent freely rewrites or optimizes the Alien implementation ([`verif_targets.aln`](../bench/verify/verif_targets.aln)).
2. `build/alien-lean` mechanically re-extracts the body into [`bench/verify/alien_extracted.lean`](../bench/verify/alien_extracted.lean) in `~4-6 ms`.
3. Lean 4 checks the untouched spec file [`bench/verify/alien_proofs.lean`](../bench/verify/alien_proofs.lean) against the new extracted definitions.

Even if an agent completely changes an algorithm or introduces a subtle bug on one rare AST shape, the external theorem file cannot be silently weakened by editing `.aln` code, and Lean rejects the change.

### What Happens When Requirements Change?

A common concern is that formal checks will become tedious whenever product requirements change. In practice, Alien avoids proof churn through three design choices:

- **Inline contracts update in one line, with zero proof maintenance**:
  - Changing a rule on an auto-verified function (for example, allowing `debit-safe` to overdraft to `-100` instead of `0`) is a one-line signature edit (`(>= result 0)` -> `(>= result -100)`), comparable to updating a type annotation.
  - Both `--verify-native` and `--verify` re-prove the updated function automatically.
- **Failed checks become a precise refactoring checklist**:
  - When a requirement changes, the verifier flags every **caller** whose own contract relied on the old guarantee (such as assuming `debit-safe` is never negative).
  - Stale assumptions are caught at compile time instead of slipping into production or requiring brittle mock rewrites.
- **Opt-in and gradual by design**:
  - Contracts are optional: put inline contracts on invariants that should hold across refactors (bounds, non-negativity, valid state transitions, non-zero divisors) and skip them on fast-churning glue code.
  - Reserve separate handwritten `.lean` spec files (Workflow 2) for stable, high-stakes core subsystems (parsers, ledgers, security boundaries, compiler passes).
  - If a change temporarily moves a property beyond automatic tactics (such as nonlinear arithmetic), keep the auto-provable part in the contract and check the rest with `--check-contracts` or unit tests.

### Beyond Rust: What Alien Proves That a Borrow Checker Cannot

Rust is widely respected for compile-time safety, and its borrow checker genuinely prevents use-after-free and data races in safe code. However, memory safety is only the floor, not functional correctness:

- **Memory safety without `unsafe`:**
  - **Rust (Borrow Checker):** Proven in safe subset ([`mini_alien.rs`](../bench/mini_alien.rs) still needed **146** static hazards: 2 `unsafe` blocks, 9 FFI sites, 124 `mut` bindings, 10 `RefCell`s, and 1 raw-pointer dereference)
  - **Alien (`--verify-native` / `--verify`):** Guaranteed by strict immutability + managed GC (**0** static hazards in [`mini_alien.aln`](../bench/mini_alien.aln))
- **Pure-by-default effect isolation:**
  - **Rust (Borrow Checker):** No (any `fn` can perform I/O, mutate statics/interior state, or call FFI)
  - **Alien (`--verify-native` / `--verify`):** Statically enforced across modules (`!io`, `!fs`, `!net`, `!exec`, `!actors`, `!jit`, `!try`, `!dyn`)
- **Array / vector bounds without runtime panics:**
  - **Rust (Borrow Checker):** Runtime bounds checks panic on out-of-bounds access
  - **Alien (`--verify-native` / `--verify`):** Provable in-bounds indexing via `requires` / refinements ([`set_len_spec`](../bench/verify/contracts_demo.lean#L2698), [`ref_set_same_spec`](../bench/verify/contracts_demo.lean#L2722)) with zero runtime panic
- **Arbitrary postconditions & business invariants:**
  - **Rust (Borrow Checker):** Runtime `assert!` / `debug_assert!` or unit tests only
  - **Alien (`--verify-native` / `--verify`):** Automatically proved for **all inputs** via `--verify-native` or Lean 4 (`0 sorry`)
- **Termination of recursive functions:**
  - **Rust (Borrow Checker):** Not checked (infinite loops compile)
  - **Alien (`--verify-native` / `--verify`):** Kernel-checked via `(decreases ...)` ([`countdown_spec`](../bench/verify/contracts_demo.lean#L2775))
- **Proof-carrying optimizer rewrites:**
  - **Rust (Borrow Checker):** Trusted LLVM backend (miscompilations are unchecked)
  - **Alien (`--verify-native` / `--verify`):** 53/53 E-graph laws kernel-checked + live Lean 4 [`AlienOptCert`](../tools/opt/xa_opt_lean.aln#L934) certificates
- **Direct 1-to-1 Lean 4 extraction:**
  - **Rust (Borrow Checker):** Requires heavy external translation pipelines (e.g. Charon/Aeneas) and ownership modeling
  - **Alien (`--verify-native` / `--verify`):** Built into the compiler (`~4-6 ms`, zero Mathlib)

### Running semantic mutants

Run `make test-proto-mutants MUTANT_JOBS=4` for the mutation gate alone, or
`make verify-proto-checked PROTO_MUTANT_JOBS=4` to also check extraction freshness and proof axioms.
The [runner](../bench/verify/run-mutants.aln) reads a [suite manifest](../bench/verify/proto_checked/mutants.sexp)
with the same parser as [check_mutations](../tools/scripts/check_mutations.aln). Each row gives the ID,
optional library filename, target theorem, exact search string and replacement. Add rows in the proof
directory and update the expected count in the runner. Register new suites in both the runner and
`MUTANT_SUITES` in the Makefile. Manifests, companions and suite inputs must be regular files with
no symlinks in their repository paths. A missing needle, duplicate match, failed
positive control, infrastructure error or surviving mutant fails the gate.

From the repository root, after building `alien`, `alien-run` and `alien-lean`:

```sh
build/alien-run --lib-dir lib bench/verify/run-mutants.aln --list
build/alien-run --lib-dir lib bench/verify/run-mutants.aln --check-manifest
build/alien-run --lib-dir lib bench/verify/run-mutants.aln --suite proto --list
build/alien-run --lib-dir lib bench/verify/run-mutants.aln --suite proto --jobs 4
build/alien-run --lib-dir lib bench/verify/run-mutants.aln --self-test
```

`--check-manifest` checks sources, roots and theorem targets without running Lean. `--self-test`
requires Lean 4.36.0 and includes a deliberate survivor. `--all` runs every registered suite, sharing
one `--jobs` budget across successive suites. Use `--lean PATH` to select Lean, `--only ID,ID` to
filter one suite, and `--json` or `--quiet` for automation. Suites with a `fuzz.aln` companion run
500,000 iterations by default; use `--fuzz-iters N`, `--fuzz-only` or `--mutants-only` to adjust this.
Five-part fuzzers require at least 5 iterations (TTF requires 6). TAR and ZIP round up to a multiple
of 5 and report the actual count in `--fuzz-only --json`.
The ELF kernel corpus always runs. The custom codec, f32 math, Zstd FSE/frame, Ogg, MP4, PCAP and
network packet runners remain separate; use their existing `verify-*` targets.

### Real Extracted Theorems in This Repository

Every link below points to real Lean 4 proofs checked with `0 sorry` and `0 sorryAx`:

- **Auto-extracted "freebie" contract proofs *(0 lines handwritten Lean)*:**
  - **Source `.aln`:** [`bench/verify/contracts_demo.aln`](../bench/verify/contracts_demo.aln)
  - **Lean 4 File:** [`bench/verify/contracts_demo.lean`](../bench/verify/contracts_demo.lean)
  - **Auto-Proved Lean Scope:** **13/13** auto-discharged `theorem *_spec` proofs:
    - Arithmetic & bounds: [`unwrap_positive_spec`](../bench/verify/contracts_demo.lean#L2470), [`score_result_spec`](../bench/verify/contracts_demo.lean#L2494), [`clamp_spec`](../bench/verify/contracts_demo.lean#L2518), [`debit_safe_spec`](../bench/verify/contracts_demo.lean#L2545), [`abs_val_spec`](../bench/verify/contracts_demo.lean#L2572), [`max2_spec`](../bench/verify/contracts_demo.lean#L2599), [`half_nonneg_spec`](../bench/verify/contracts_demo.lean#L2626)
    - Containers & termination: [`list_empty_len_spec`](../bench/verify/contracts_demo.lean#L2650), [`make_len_spec`](../bench/verify/contracts_demo.lean#L2674), [`set_len_spec`](../bench/verify/contracts_demo.lean#L2698), [`ref_set_same_spec`](../bench/verify/contracts_demo.lean#L2722), [`list_nonneg_spec`](../bench/verify/contracts_demo.lean#L2746), [`countdown_spec`](../bench/verify/contracts_demo.lean#L2775)
  - **Native Verifier Scope:** Passes `--verify-native` (**93** VCs, **67** kernel certs; `~7 ms` standalone `alien-verify`).
- **Mechanically extracted compiler/evaluator targets:**
  - **Source `.aln`:** [`bench/verify/verif_targets.aln`](../bench/verify/verif_targets.aln)
  - **Lean 4 File:** [`bench/verify/alien_extracted.lean`](../bench/verify/alien_extracted.lean) + [`bench/verify/alien_proofs.lean`](../bench/verify/alien_proofs.lean)
  - **Auto-Proved / Checked Scope:** **8** universal theorems directly over extracted Alien code:
    - Optimizer & env: [`opt_factor_sound`](../bench/verify/alien_proofs.lean#L20), [`opt_cancel_sound`](../bench/verify/alien_proofs.lean#L28), [`env_get_put_same`](../bench/verify/alien_proofs.lean#L36), [`env_get_put_other`](../bench/verify/alien_proofs.lean#L40)
    - Purity & lists: [`pure_audit_rejects_defvar`](../bench/verify/alien_proofs.lean#L51), [`pure_audit_rejects_setq`](../bench/verify/alien_proofs.lean#L56), [`list_rev_acc_spec`](../bench/verify/alien_proofs.lean#L61), [`list_rev_involutive`](../bench/verify/alien_proofs.lean#L80)
  - **Proof Compactness:** `103` LOC / `1` hypothesis vs C11's `524` LOC / `53` hypotheses in [`c_model_proofs.lean`](../bench/verify/c_model_proofs.lean).
- **Built-in self-test auto-proofs:**
  - **Source `.aln`:** [`tools/xa_lean.aln`](../tools/xa_lean.aln) & [`tools/xa_verify.aln`](../tools/xa_verify.aln)
  - **Lean 4 File:** Live kernel checks on every `make test`
  - **Lean Self-Test Scope:** **41** Lean 4 self-test blocks (`alien-lean --self-test`), covering auto-discharged contract/`decreases` theorems, generics, refinements, traits, record/type patterns, borrow erasure, and byte-exact models.
  - **Native Verifier Scope:** **35** native verifier suites (`alien-verify --self-test`), covering traits, refinements, typed ADT `match` binders, and rejection checks for invalid contracts and proof certificates.
- **Core Security & Runtime Suites (`make verify`):**
  - **Source `.aln`:** Compiler, runtime, optimizer & macro modules
  - **Lean 4 Files:**
    - [`alien_security_invariants.lean`](../bench/verify/alien_security_invariants.lean) (**140** theorems)
    - [`alien_opt_rules.lean`](../bench/verify/alien_opt_rules.lean) (**159** theorems, 53/53 laws)
    - [`alien_macro_proofs.lean`](../bench/verify/alien_macro_proofs.lean) (**86** theorems)
    - [`alien_compiler_proofs.lean`](../bench/verify/alien_compiler_proofs.lean) (**63** theorems)
    - [`alien_actor_sandbox_proofs.lean`](../bench/verify/alien_actor_sandbox_proofs.lean) (**45** theorems)
    - [`alien_gc_hamt_proofs.lean`](../bench/verify/alien_gc_hamt_proofs.lean) (**25** theorems)
  - **Auto-Proved / Checked Scope:** **518** kernel-checked theorems covering fixnum tagging, capability isolation, FBIP uniqueness, `with-arena`, AVX2 lane equivalence, `seccomp-bpf` [Invariant 9](../bench/verify/alien_security_invariants.lean#L2425), 2-gen Cheney GC, 32-way HAMT persistence, x86-64 encoder bounds, and macro hygiene.

### Empirical Proof: Real Bugs Caught by Verification

Verification in Alien is not theoretical: the repo's verification passes have caught real compiler, GC-root, GPU kernel, and specification bugs during active development. Below are concrete, in-tree examples grouped by verification layer:

- **GPU SMEM & Barrier Verifier ([`lib/ml/gpu_bank_check.aln`](../lib/ml/gpu_bank_check.aln), [`lib/ml/gpu_verify.aln`](../lib/ml/gpu_verify.aln)):**
  - **Real Issue Caught:** Caught **32-way / 16-way shared-memory bank conflicts** in [`flash-attn-fwd-kernel`](../lib/ml/flash_attn.aln#L59) and `flash-attn-bwd-kernel` (`lib/ml/flash_attn.aln`).
  - **Additional Faults Caught:** Also caught PTX 7.x `f64` ISA mismatches (`rsqrt-approx` / `exp2-approx` / `log2-approx`), divergent barriers, un-awaited `cp.async`, and OOB SMEM indexing.
  - **Resolution & Locked Regression:** Added odd SMEM row-stride padding (`head-dim + 1` when even) in [`lib/ml/flash_attn.aln`](../lib/ml/flash_attn.aln), verified down to **1-way conflict-free, 0 OOB** in [`tests/ml/core/m8_formal_proofs_test.aln`](../tests/ml/core/m8_formal_proofs_test.aln).
- **x86-64 IR & GC-Root Verification ([`tools/xa_ir_verify.aln`](../tools/xa_ir_verify.aln), post-RA checkers):**
  - **Real Issue Caught:** During x86-64 hot-cold codegen optimization, GC-root verification surfaced an **uninitialized GC-root slot** on hot paths entering `.Lhc_` bridges, where a major GC could scan garbage as a tagged pointer.
  - **Resolution & Locked Regression:** Added forward must-def/may-def analysis ([`xa-be-x64-ccw-def-fix`](../src/be/x64/xa_be_x64_opts_b.aln#L2147)) ensuring every bridge nil-initializes non-definitely-defined GC slots, locked with [`tests/regress/r1-r10/optimizer_values/r4_x64_ccw_undef_root_gc.aln`](../tests/regress/r1-r10/optimizer_values/r4_x64_ccw_undef_root_gc.aln).
- **AIR-L Optimization & Dynamic GC Liveness ([`tools/xa_ir_verify.aln`](../tools/xa_ir_verify.aln)):**
  - **Real Issue Caught:** Caught unsafe diamond-fusion edges across `ptr` / `unique` / `young` / `arena` / pinned `h.refine` prefixes, unmodeled below-window float/SIMD stack slots under dynamic `-O2` GC slot-count liveness, and dead kind-contradicted guards rejected by ACR post-RA checks.
  - **Resolution & Locked Regression:** Forced **17 verifier-backed safety gates** in [`xa-air-opt-l-fuse-diamonds-core`](../src/air/opt/xa_air_opt_airl_b_b.aln#L806) (`xa-air-opt-st-w8-fd-gates-p`) and exact below-window slot tracking in [`tools/xa_ir_verify.aln`](../tools/xa_ir_verify.aln).
  - **Encoder Cross-Check:** `33,777/33,777` ELF-vs-GAS exact encoding checks whenever GNU `as`/`objdump` are installed.
- **Lean 4 & Native Contract Proofs ([`tools/xa_lean.aln`](../tools/xa_lean.aln), [`tools/xa_verify.aln`](../tools/xa_verify.aln)):**
  - **Real Issue Caught:** Formalizing and auditing the 35 Lean 4 theorems for the PagedKV Radix manager ([`lib/ml/verify_paged_kv.aln`](../lib/ml/verify_paged_kv.aln), [`lib/ml/verify_infer.aln`](../lib/ml/verify_infer.aln)) forced explicit fixnum-overflow, refcount, reclamation, and prefix-cache isolation guards in [`lib/ml/kv_pager.aln`](../lib/ml/kv_pager.aln), and exposed weakened/vacuous theorem predicates during review.
  - **Resolution & Locked Regression:** Hardened [`lib/ml/kv_pager.aln`](../lib/ml/kv_pager.aln) and locked all 35 `0 sorry` theorems alongside the 320-step invariant fuzzer in [`tests/ml/core/m9_formal_infer_test.aln`](../tests/ml/core/m9_formal_infer_test.aln).
- **Fail-Closed Verifier Hardening (negative self-test suites):**
  - **Real Issue Caught:** Adversarial audits caught real soundness holes in the verifiers themselves: `:when` guard extraction, jump-table and GC-root tracking in [`tools/xa_ir_verify.aln`](../tools/xa_ir_verify.aln), and branch `cp.async` state merging in [`lib/ml/gpu_bank_check.aln`](../lib/ml/gpu_bank_check.aln).
  - **Resolution & Locked Regression:** Every soundness bug became a permanent negative self-test (`1,058` x86-64 and `874` AArch64 rejected IR faults in `alien-ir-verify --self-test`, refuted Lean 4 cases in `alien-lean --self-test`, and negative GPU/contract checks in `m8_formal_proofs_test.aln` and `alien-verify --self-test`).

**What works best in practice:**

- **Highest immediate bug-catching ROI:**
  - Low-level automated verifiers ([`alien-ir-verify`](../tools/xa_ir_verify.aln), post-RA CFG/register-allocation checkers, and [`gpu_bank_check`](../lib/ml/gpu_bank_check.aln) / [`gpu_verify`](../lib/ml/gpu_verify.aln)) run on every build with zero manual specs.
  - They automatically catch real GC-root, ABI, encoding, barrier, and shared-memory bugs.
- **Highest long-term assurance ROI:**
  - Lean 4 extraction (`--verify`) and `--verify-native` force explicit invariants on high-stakes subsystems (compilers, pagers, schedulers, ledgers) and act as a permanent anti-regression lock across refactors.
  - Pair them with differential fuzzing (`alien-fuzz`) and adversarial review for I/O, protocols, and runtime code.

### How Tests and Verification Work Together

Formal verification complements tests rather than replacing them:

- Use **formal verification** (`--verify-native` in fast local/CI loops, `--verify` with Lean 4 for high-assurance gates) to lock down core pure logic, invariants, parsers, bounds, security filters, and compiler/optimizer rules across all inputs.
- Use **unit and integration tests** to check real I/O, network protocols, end-to-end UX, performance, and whether your contracts actually match what users want.

---

## 1. Contracts & Inline Refinements

Alien supports both **block contract clauses** and **inline parameter/return refinements** directly on function definitions:

- **Block clauses**: `requires` (precondition), `ensures` (postcondition), and `decreases` (termination measure).
- **Inline refinements**: `(x i64 (> x 0)) -> (i64 (>= result 0))` attaches predicates directly to typed parameters and return types.
- **Refinement types and refinement aliases**:
  - `(i64 p (and (>= p 1) (<= p 65535)))` is a type in its own right, nameable as `(type Port (i64 p ...))` and chainable as `(type PrivPort (Port p (<= p 1023)))`.
  - Usable in parameters, return types, `struct` fields, or `data` variant fields; every use expands into the same precondition and postcondition obligations as an inline refinement (see [Language Guide: Refinement Type Aliases & Field Invariants](language-guide.md#refinement-type-aliases-type-with-a-binder)).
- **Field invariants are closed over**:
  - A refined `struct` or `data` field is enforced on the generated constructor and on every `-with-` updater.
  - `vec-set` is rejected fail-closed on any value whose static type is a declared `struct` or `data` type (or a union containing one), so field invariants cannot be forged; use a constructor or `<Struct>-with-<field>` instead.
  - Chained aliases conjoin their predicates by capture-avoiding substitution, and an alias cycle fails closed.
- **`match` binders carry field invariants**:
  - **`alien --verify` (Lean 4):** Models a refined `data` field (a refined alias, an inline refinement, or a closed symbol union, including generic type arguments such as `(Result Port str)`) as a Lean subtype, so a `match` binder proves the invariant and every typed constructor call must prove its argument.
  - **Fail-closed unextracted paths:** Rejects top-level expressions or effectful functions naming a proof-carrying or refined constructor, struct maker/updater, function carrying such a field or precondition (`(pl (Tcp (- 0 5)))` at top level, including `recv-match` `:after`), or raw `vec-set`/`put`.
  - **Untyped and unextractable boundaries:** Also rejects untyped functions building such values (a generic ADT constructor counts once any signature or field instantiates it with a refined argument) or using `vec-set`/`put`, and functions returning such a type whose typed model cannot be extracted. A declaration's own type parameters shadow same-named refinement aliases in its fields.
  - **`alien --verify-native`:** Applies the same field invariants to `match` binders, rejects top-level forms outright, treats a struct or ADT as invariant-carrying when any nested field is, rejects `vec-set`/`put` in effectful code of such a program, and rejects passing an unvalidated value (such as a container element) into a call, constructor, maker, or updater slot storing such a type unless it is a `match` binder of a validated scrutinee.
- **Container elements and records**:
  - **Runtime (`--check-contracts`):** A refined element type in `(list Port)`, `(vec Port)`, `(pvec Port)`, or `(map K Port)` on a parameter or return is checked element by element; writes (`vec-set`, `put`, `map-put`, `pvec-set`, `pvec-push`) into a declared binder check the written element.
  - **`alien --verify-native`:**
    - Assumes a universal element fact (`forall x in xs. P x`) at callee entry, proves it at every call site, return, construction, and write, and yields the element fact on bounds- or presence-guarded reads.
    - Models the negative-index wrap of `vec-get-or` / `pvec-get-or` exactly, requires `0 <= i < len` for other refined-container indices, and fails closed on refined map keys, nested refined containers, refined containers in `let`/`lambda` annotations/fields/aliases, and unrefined or unknown containers passed to a refined parameter.
  - **`alien --verify` (Lean 4):** Models the same quantifiers (`aAllList`, `aAllVec`, `aAllPvec`,
    `aAllMapVals`, with write proof obligations via `aVecSetChecked` / `aMapPutChecked`), including
    container aliases (`(type PortList (list Port))`). Refined-container `vec-set` / `put` needs a proven
    in-bounds index; nested refined containers, refined map keys, inline element specs, `pvec` element
    indexing, and `fx*` operations inside a refinement predicate (which trap outside the fixnum range) fail
    closed.
  - **Refined & open records:**
    - A refined record field (`(record (:host str) (:port Port))`) yields a record-invariant hypothesis (`aIsRecRef_<h>`) only where every call site and return proves it; top-level, effectful, untyped, `law`, `any`-cast, generic forgery paths, and nested refined records fail closed.
    - An open record (`(record (:host str) (:port i64) &open)`) supports `get`, `get-or`, `has`, `put`, and optional-key `del` on declared keys in both tools while preserving unknown extra keys (no key-count conjunct, opaque rest in `alien-verify`), while `map-keys`, `map-vals`, `len`, dynamic keys, and undeclared keys fail closed.
  - **Regression fixtures:** Self-tests carry positive theorems and kernel-refuted negatives for each case (bad element in `(list Port)`, `vec-set` of a bad element, `:port 0` into a refined-record callee, an extra key assumed absent on an `&open` record), and `bench/verify/t18_neg_*.lean` are expected-failure proof jobs of `make verify`.
- **Closed-world `(dyn Trait)`**:
  - **Closed-world extraction:** Both proof tools model a pure target reaching `(dyn T)` by closing the world. Every `(pack-dyn T e)` in the verified input (including dead code, impl bodies, trait default methods, type-alias predicates, `law` bodies, and top-level forms, following lexical shadowing) contributes the statically determined type of `e`; a pack at a `T`-bounded type parameter contributes every impl of `T`.
  - **Symbolic variant model:** Each `dyn` type becomes a generated variant type over that closed set implementing `T` and its supertraits with one total dispatcher per method (in Lean, an `inductive` whose constructors are named by the module-qualified, z-encoded packed type). Each `dyn` value (including two parameters `d1` and `d2`) gets its own symbolic variant, so contracts assuming two values dispatch alike are refuted.
  - **Fail-closed rejections (`D1..D9`):**
    - Shapes outside the model fail closed with fixed errors: undetermined pack operand (`D1`), unresolved type parameter or unmatched instance (`D2`), reached `dyn` with no pack site (`D3`), impure packed method under `dyn` effect variance (`D4`), and packed type containing `dyn`/`fn`/`any` (`D5`).
    - Also rejects exported trait without `main` (`D6`), precompiled unit that may pack the trait (`D7`), dispatcher recursion without `decreases` on every member (`D8`), and `> 256` case splits in one function or `> 64` packed types (`D9`).
  - **Typecheck & kernel gates:** `--verify` and `--verify-native` refuse `--no-typecheck` because the closed-world argument depends on typechecked pack sites, `dyn` flows, and `dyn` opacity. `make verify` regenerates kernel-refuted negatives live through `alien-lean` next to a companion `decide` proof of the negation on a concrete packed value and a positive twin.
- **Anonymous inline refinements and `let` / `lambda` predicates**:
  - **Supported positions & predicates:** `(x (i64 p (> p 0)))`, `(x (? (i64 p (> p 0))))`, and `-> (i64 r (>= r 0))` work in parameter and return positions in both proof tools. Predicates may reference their binder, every parameter, `result` in a return, and local pure `let`/`let*` bindings, and reduce `(funcall (lambda (p ...) body) a ...)` (preserving typed lambda parameter kind tests).
  - **Hygiene & fail-closed boundaries:** Every predicate-local name is renamed to a fresh `__xa_rf<k>` before substitution so `(type Small (i64 x (let ((y 5)) (< x y))))` cannot capture a parameter named `y`; user binders starting with `__xa_` are rejected. Nested container or `let`/`lambda` refinements (`R1`), any other `lambda` (`R2`), and impure or unmodelled operations in a predicate (`R3`) fail closed.

### Runtime & Static Semantics

- **Refinement aliases and field invariants**: a refined type alias (`(type Port (i64 p (and (>= p 1) (<= p 65535))))`)
  and a refined `struct` / `data` field desugar into exactly these inline refinements before contract lowering, so a
  refined parameter becomes a `requires`, a refined return an `ensures`, and a refined field the `requires` of its
  constructor and updater plus the `ensures` of its accessor. Standalone `alien-lean`, `alien-verify`, and `alien-eval`
  all accept and check refined type aliases and field invariants. See
  [Refinement Type Aliases](language-guide.md#refinement-type-aliases-type-with-a-binder).

- **Zero overhead by default**: Contract predicates are erased in ordinary builds unless **`--check-contracts`** is passed, which inserts runtime precondition/postcondition assertions on both targets (`x86-64-linux` and `aarch64-linux`).
- **`ensures` sees `!T` parameters at entry**:
  - Under `--check-contracts`, an `ensures` naming a uniquely owned (`!T`) parameter reads the parameter's entry value.
  - When the body may update that parameter in place (`put`, `*-set`, `strbuf-push-*!`, in-place SIMD/beam builtins like `f64-beam-reset` or `f32-vec-dot-rows`, or a `!T` callee argument), the body runs on a private copy (`!strbuf` clones into a fresh builder).
  - A parameter the body only reads or moves is never updated in place, even through `if`, `cond`, or `let` joins.
- **Automated proof discharge**: Under `alien-lean` and one-command `alien --verify [--opt] [--json]` (or `alien --verify-native`), contracts, inline refinements, and `decreases` clauses are automatically discharged (`0 sorry` in Lean 4), including:
  - Provable bounds enforcement on packed vectors ([`i64-vec`](api-reference.md#packed-i64-vec-7), [`i32-vec`](api-reference.md#packed-8-wide-avx2-i32-vec-9), [`u8-vec`](api-reference.md#packed-32-wide-avx2-u8-vec-21), [`f32-vec`](api-reference.md#packed-8-wide-avx2-f32-vec-10)).
  - Exhaustiveness of guarded and ADT `match` expressions.
- **Macro pruning preservation**: Private helpers (`def-`) that carry contracts or refinements are never pruned after macro expansion.
- **Traits & constrained generics**:
  - Contracts and inline refinements on `impl` methods and constrained generics (`trait` / `impl`, `(def (f (a Ord) ...) ...)`) are checked per monomorphized concrete instantiation.
  - Each instantiation emits its own theorem (`__xat_impl_<trait>_<type>_<method>_spec` for an `impl` member; `<fn>__xat_<type>_spec` for a constrained generic) and counts toward the `--verify` proof-count gate so unextracted contracts fail instead of being silently dropped.
- **Supertraits, default methods & parameterized impls**:
  - A `:super` clause is discharged structurally by requiring the supertrait's `impl` before the subtrait's is registered, so supertrait calls resolve to already-verified concrete functions.
  - Default trait methods are verified once per inheriting instantiation under `__xat_impl_<trait>_<type>_<method>_spec`, so inheriting a default never drops a contract.
  - Parameterized `impl`s are verified per element instantiation (`(Ord (list i64))` and `(Ord (list str))` yield separate theorems), with constraint resolution finished during monomorphization so no dictionary indirection reaches the model.
- **Module-scoped trait verification**:
  - `(trait ...)` and `(impl ...)` inside `(module m ...)` take canonical identity `m/Name` (methods `m/method`) and preserve whole-program coherence across modules and `.xao` units.
  - Both `alien-verify` and `alien-lean` flatten module-scoped traits and impls under `m/Name` and verify their monomorphized instances and contracts like top-level traits.
- **`fx` operands across calls**:
  - The `fx` family (`fx+`, `fx<`, `fx=`, ...) traps on non-fixnum operands, so an operand is accepted only where the 61-bit fixnum range is static.
  - Both declared `i64` parameters and calls returning `-> i64` qualify (the runtime guards typed `i64` returns with `i64 overflow: value is outside the 61-bit i64 range`), enabling contracts on monomorphized bodies like `(if (fx> (cmp x y) 0) x y)`.

Both trait cases together, as one verified program:

```lisp
(trait (Ord a) (cmp ((x a) (y a)) -> i64))
(impl (Ord i64) (def cmp ((x i64) (y i64)) -> i64 (ensures (= result 0)) 0))
(def (mx (a Ord)) ((x a) (y a)) -> a (ensures (equal result y)) (if (fx> (cmp x y) 0) x y))
(def main () -> i64 (mx 3 7))
```

```bash
build/alien --file traits.aln --verify
# [VERIFIED] traits.aln (SHA-256 ...): pure --caps none OK, Lean 4 kernel exit=0, contracts=2, theorems=2, sorry=0
```

Both declared contracts are proved: `__xat_impl_ord_i64_cmp_spec` for the `impl` member and `mx__xat_i64_spec` for the single monomorphized instance. Weakening either `ensures` to a false predicate (`(= result 1)` on the member, `(equal result x)` on the generic) makes the Lean 4 kernel reject the program.

---

## 2. Mechanized Lean 4 Extraction & `alien --verify`

`build/alien-lean` ([`tools/xa_lean.aln`](../tools/xa_lean.aln)) translates unmodified pure-by-default Alien programs directly into **self-contained, zero-`partial`, zero-Mathlib Lean 4** in **`~4-6 ms`** (`6.34 ms` recorded in [`bench/verify/verif_results.json`](../bench/verify/verif_results.json)).

```bash
# Extract pure Alien to Lean 4 (optional `--typed` emits additive `M.AlienNative` native definitions + `*_aval_bridge` theorems)
build/alien --file bench/verify/verif_targets.aln --lean --out /tmp/out.lean --stats
build/alien-lean --file bench/verify/verif_targets.aln --import-prelude --typed --module Target --out /tmp/out_typed.lean

# One-command pure compilation + Lean 4 extraction + Lean 4 kernel check
build/alien --verify --file app.aln --opt --json

# Standalone extractor self-test (proves kernel checks & rejects wrong values)
build/alien-lean --self-test
```

### Opt-In Native Typed Extraction (`alien-lean --typed`), Shared Library & Tactic Pack

Passing `--typed` with `--import-prelude` to `build/alien-lean` emits an additive `namespace AlienNative` (`M.AlienNative`) inside module `M` while keeping all top-level `AVal` and legacy `_typed` declarations 100% unchanged:

- **Native Lean 4 carriers & compositional bridges:** Lowers pure `--strict-types` definitions to native
  Lean 4 types (`Int64`, `Int`, `Bool`, `UInt64`, `Array UInt8`, `Array Int32`/`Int64`, boxed `Array` with
  exact-`Int` `#(...)` literals, `List`, flat 1..4-tuples, dotted pairs, injective `Option`, Lean
  `structure`, and module-qualified two-sided refinement narrowing with named alias resolution), with
  signed-index normalization and automatic fail-closed `*_aval_bridge` theorems on the total
  scalar/fx/u64/tuple fragment (`inductive` ADT lowering is deferred).
- **Structural & well-founded loop lowering:** Recognizes bounded/monotone pure self-recursive tail loops and lowers them inside `M.AlienNative` to `Nat.fold`, structural `List` recursion, or kernel-checked well-founded recursion (`termination_by ... decreasing_by ...`), emitting explicit fail-closed `-- [unbridged: manual conditional fuel bridge required; ...]` comments where manual conditional fuel bridges apply (`Array.foldl` and automatic loop fuel bridges are deferred).
- **Two-module shared proof library (`make verify-typed-support`):**
  [`bench/verify/AlienTypedPrelude.lean`](../bench/verify/AlienTypedPrelude.lean) (`289` public
  axiom-verified theorems, macro-free, leaving
  [`bench/verify/AlienPrelude.lean`](../bench/verify/AlienPrelude.lean) 100% untouched) supplies native
  helpers, embeddings, and 6 reusable lemma families; proof-only
  [`bench/verify/AlienSimp.lean`](../bench/verify/AlienSimp.lean) provides exact 4 static tactic macros
  (`alien_simp`, `alien_simp_all`, `alien_omega`, `alien_bounds`) never imported by extracted modules.
- **Empirical proof-LOC reduction (`make verify-typed-pilot`):** Across 3 production OSS verified suites
  under [`bench/verify/typed_pilot/`](../bench/verify/typed_pilot/) (`F32MathTypedPilot.lean` `337` vs
  `1,037` LOC [`3.08x`], `ZstdFseTypedPilot.lean` `590` vs `1,779` LOC [`3.02x`], `AlienDbTypedPilot.lean`
  `541` vs `1,643` LOC [`3.04x`]), handwritten proof-file LOC drops from `4,459` to `1,468` LOC
  (**`3.04x`**, `2.12x` by bytes; `1.54x` amortizing the `1,436`-LOC one-time shared library across just 3
  suites) with `129/129` baseline public theorems kernel-verified for exact statement parity via
  [`check-typed-pilot-parity.aln`](../bench/verify/typed_pilot/check-typed-pilot-parity.aln) plus top-level
  `M` byte-equality against the baseline extractions (see
  [`bench/verify/typed_pilot/README.md`](../bench/verify/typed_pilot/README.md) and
  [`docs/designs/compiler/alien-lean-typed-design.md`](designs/compiler/alien-lean-typed-design.md)).

### What Gets Extracted

- `data` definitions -> native Lean 4 **`inductive`** types
- `struct` definitions -> native Lean 4 **`structure`** types
- `match` expressions -> native Lean 4 **`match`**
- [`par-let`](api-reference.md#zero-capability-pure-concurrency) -> direct pure Lean 4 extraction
- Typed scalar `def` -> native **`_typed`** Lean definitions
- `(type ...)` aliases (cycle-checked and arity-checked expansion), explicit function-level type/effect parameters `(def (name a b !e) ...)`, parameterized/unique containers `(pvec T)`, `(!vec T)`, `(!map K V)`, and 3-arg `(fn (A ...) R eff)` validation (rejects nested `!`, undeclared `!e`, `!e` in `struct`/`data`/`type` headers, and invalid type args)
- Nullable, union, tuple, variadic, multi-value & lambda types:
  - Nullable `(? T)` (collapses `(? (? T))`, `AVal` runtime guards) and closed unions `(or T1 T2 ...)` (guarded `AVal` disjunctions)
  - Typed `&rest (xs (list T))` (`List AVal` tail parameter) and fixed-arity `(tuple T1 T2 ...)` (`AVal.vec` exact length `N` guard)
  - Statically checked `(values T1 T2 ...)` with typed `bind`/`mv-let` (rejects `!` unique binders) and typed `lambda` (`AVal` parameter/return guards, distinct closure tags; rejects `!` unique params/returns)
- Effect-parameterized `struct`/`data`/`type` headers and length-indexed vectors are **erasable annotations**:
  - An effect argument (`(Router !io)`) has no value representation and leaves the verified value model identical to `(Router !pure)`.
  - `(vec T N)` and `(i64-vec N)`..`(u8-vec N)` keep their unindexed representation and add only an entry length check, so no proof obligation is widened or dropped.
- Symbolic length variables (`N` on a generic `def`/`def-` header):
  - Shared-parameter entry equality becomes an implicit `requires` (`(= (len b) (len a))`) and a length-indexed return becomes a proven `ensures` for `(vec T N)`, `(i64-vec N)`, `(i32-vec N)`, and `(u8-vec N)`.
  - Float lanes accept a symbolic `N` as well-formed without adding assumptions or obligations: literal float-lane indices keep `Unmodelled float-lane length index`, and an unanchored symbolic `N` in return position **fails closed**.
- Singleton symbol types `'ok` and closed unions of them `(or 'get 'post 'put 'delete)`:
  - Verified as the guarded symbol-equality disjunction they lower to, so exhaustive `case` discharges coverage structurally like a guarded `match`.
  - Structural coverage holds only for **closed** singleton unions (all symbol literals); mixed unions like `(or 'ok str)` still need a `t`/`else` arm, and plain `sym` scrutinees without one **fail closed**.
- Division of labour on length facts:
  - `alien-verify` proves bounds-safe indexing for `(vec i64 N)`, while `alien-lean` proves `(i64-vec N)` and `(u8-vec N)` (accepting `(vec T N)` length facts while `(vec T k)` element typing stays unmodelled in Lean).
  - Call-site length mismatches are caught across literal-vs-literal (`(i64-vec 4)` vs `(i64-vec 8)`), rigid-vs-rigid (`M` vs `N`), and literal-vs-rigid.
  - Because `(i64-vec-ref v i)` yields a raw 64-bit `int` rather than a 61-bit `i64`, verified examples over `(i64-vec N)` declare `-> int`.
- Where a refinement attaches: an inline refined field refines a **base** type (`(hi (i64 h (>= h 0)))`); to refine an existing refinement alias, chain it (`(type PrivPort (Port p (<= p 1023)))`). Struct accessors carry the field invariant on a validated struct receiver, and an ADT field invariant is verified at the constructor site
- Lightweight traits & constrained generics (`trait`, `impl`, `(def (f (a Ord) ...) ...)`):
  - Static monomorphization resolves trait dispatch into direct calls to concrete `impl` functions, so Lean 4 verifies each concrete instance with zero runtime dictionaries or vtables.
  - Explicit `(dyn Trait)` extracts as a closed-world variant `inductive` with total dispatchers.
- Safe stdlib helpers:
  - [`map-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6) / [`get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6): [`aMapGetOr`](../tools/lean/prelude/xa_lean_prelude.aln#L1838) + [`aMapGetOrList_remove_ne`](../tools/lean/prelude/xa_lean_prelude.aln#L1879) with key-safety and NaN guards.
  - [`vec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6): [`aVecGetOr`](../tools/lean/prelude/xa_lean_prelude.aln#L1945) with an [`aUnmodelled`](../tools/lean/prelude/xa_lean_prelude.aln#L1506) ADT-tag guard.
  - [`list-head-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6): [`aListHeadOr`](../tools/lean/prelude/xa_lean_prelude.aln#L1781).
- Inline refinements and `requires`/`ensures`/`decreases` -> auto-discharged **`termination_by`** + **`theorem <fn>_spec`**
- Enforces **lexical hygiene**, **value-position effect blocking**, and **contract domain checking**.
- On Workload 5 ([`bench/verify/`](../bench/verify/)), Alien requires **5.09x less handwritten proof LOC** (`103` vs `524` LOC) and **53x fewer hypotheses** (`1` vs `53`, `0` vs `968` hazards) than C11 across 7 universal theorems.

*(CLI notes:)*
- *`--verify` and `--verify-native` compose with `--strict-types` to enforce complete user annotations before formal verification.*
- *`--verify`, `--verify-native`, and `--lean` operate on source and fail closed on `--no-typecheck` (closed-world and refinement proofs assume a typechecked program) and `--target aarch64-linux`.*
- *`--verify` and `--verify-native` reject `--aln-manifest`, non-`none` `--caps`, and `--opt-laws` (custom uncertified laws cannot be kernel-certified); `--verify` also rejects `--xao-cache`.*

### Model-Fidelity Policy

Every detail below defines what a Lean 4 theorem over extracted Alien code **does** and **does not** prove:

1. **Partial correctness semantics**:
   - Where the compiled runtime traps (type errors, out-of-range indices, division by zero, BigInt operands to `fx*` operations), the Lean 4 model returns an arbitrary total value.
   - A proven theorem therefore means: *"if the compiled program returns a value, it is this one."*
2. **Exact value equality where the runtime returns**:
   - **Symbols**: Interned with **ASCII-only case folding** (e.g. `(sym "ABC")` evaluates to `abc`).
     - [`aPrint`](../tools/lean/prelude/xa_lean_prelude.aln#L2479) / [`aSymRepr`](../tools/lean/prelude/xa_lean_prelude.aln#L2462) escapes float-like, uppercase ASCII `A-Z`, and special symbols identically to [`format-sexp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) with no vector depth cutoff.
   - **String-to-int parsing**: `int` matches the runtime's lenient arbitrary-precision parser (`(int "12abc")` is `12`, `(int "abc")` is `0`).
   - **Compound `str`**: `str` on compound values matches the runtime printer (`(str (list 1 "a"))` is `"(1 \"a\")"`).
   - **Byte strings**:
     - Alien strings are immutable byte sequences, modeled as `AVal.str (bs : List UInt8)` with exact byte-list literals ([`xa_lean_prelude_bytes.aln`](../tools/lean/prelude/xa_lean_prelude_bytes.aln)).
     - `byte`/`char-code-at` and `sub` match runtime negative-index and clamping rules; `bytes-u{16,32,56,64}-at` and `bytes-u{16,32}be-at` check string type, fixnum offset, and bounds; `bytes-byte`/`bytes-u32`/`bytes-u64` build exact bytes.
     - `strbuf-new`/`-len`/`-to-str`/`-push-byte!`/`-push-str!`/`-push-u{16,32,56,64}!` model immutable `AVal.strbuf` builders with the runtime's `2^28`-byte cap (affine `!strbuf` and shared builders compute the same value). Non-UTF-8 symbol/print conversions stay `aUnmodelled`.
   - **`fxmulhi`**: `aFxMulHiInt a b = aFxWrap (Int.fdiv (a * b) 2^60)`, the exact high half of the product, which the `bytes-fxmulhi-exact-lean4` self-test proves equal to the runtime's tagged-word formula (`((mulh 8a 8b) << 1) & -8`, read back by `sar 3`).
   - **Struct predicates, ADT guards & `match`**:
     - `<struct>-p` and struct `match` arms are subtag-exact: raw all-`f64` or all-`i64` predicates match only `AVal.rawStruct` values of that kind, and boxed structs match only `AVal.vec`, preventing forged `(vec '__struct_<name> ...)` values.
     - ADT runtime guards (`aIsDataTag`) match the compiled tag-range check (independent of payload length), leaving forged integer-tagged vectors to `aIsUnmodelledTag`.
3. **Explicit interpretations for unmodelled operations (`AValModel`)**:
   - **Unmodelled values**: Non-UTF-8 symbol/print conversions, float printing, `NaN` equality/map lookups, ADT data-tag vs integer-tagged vector comparisons in `equal`/`case`/`member`/`assoc`/`map-*`, and `at` on maps evaluate to **[`aUnmodelled`](../tools/lean/prelude/xa_lean_prelude.aln#L1506)** from an arbitrary `AValModel` instance.
   - **Unmodelled runtime predicates**: [`aIsPid`](../tools/lean/prelude/xa_lean_prelude.aln#L1995) (`pidp`/`(pid M)`) and [`aIsUnmodelledTag`](../tools/lean/prelude/xa_lean_prelude.aln#L2007) are fields of the same instance.
   - **Unvalidated integer payloads**: Arithmetic on two unvalidated payloads (such as generic ADT payloads or container elements where float operands would not trap) lowers through **[`aUtdInt`](../tools/lean/prelude/xa_lean_prelude.aln#L1508)** (built on [`aUnmodelled`](../tools/lean/prelude/xa_lean_prelude.aln#L1506)) so no unsound integer identity can be proved.
   - **Zero `opaque` / `axiom` / bypass tokens**:
     - The extractor emits no `opaque`, `axiom`, or default instance; definitions reaching unmodelled ops take `[AValModel]` so every theorem holds across all interpretations.
     - `make verify` and `alien --verify` reject every `opaque` token unconditionally. `alien-lean --self-test` checks the prelude without Lean (`prelude-zero-opaque`) and compiles live bypass witnesses (`prelude-scanner-live-bypasses`).
     - Rejected escape hatches include `opaque`, `axiom`, `partial`, `unsafe`, `admit`/`sorry`/`sorryAx`, `native_decide`/`decide +native`/`DecideConfig`/`config`/`native`, `bv_decide`/`bv_check`, `lcProof`/`lcCast`/`lcErased`/`lcUnreachable`/`lcAny`/`lcVoid`/`lcInv`/`unsafeCast`, and `ofReduceBool`/`ofReduceNat`/`reduceBool`/`reduceNat`/`trustCompiler`.
     - Also rejects `implemented_by`/`extern`/`csimp`, import-time IO attributes (`init`/`builtin_init`, `attribute [init]`, `«init»`), `prelude`/`Lake`, `dbgTrace*`/`panic*`/`assert!`/`unreachable!`/`debug_assert!`, `include_str`, `Macro`/`Syntax` builders, and `Lean`/`LeanExport`/`LeanIR`/`Leanc`/`LeanChecker` or imports outside `AlienPrelude*`/`Init`/`Std`.
     - Also rejects glued numeral/ellipsis keywords (`0b1dbg_trace`, `3 ..axiom`), `meta`,
       `run_tac`/`run_cmd`/`run_elab`/`run_meta`/`by_elab`,
       `simproc*`/`tactic_extension`/`grind_propagator`, non-prelude `set_option` (`debug.*`,
       `warningAsError`, `warn.sorry`), focusing-dot tactics (`.native_decide`),
       `trace`/`trace_state`/`show_term*`/`by?`, `#` commands, syntax extensions (`binder_predicate`),
       guillemet/qualified escapes, and unplaced comment/char/string delimiters on Lean 4.36.0 token
       boundaries.
   - When extending extracted code with handwritten Lean, declare `variable [YourExtractionNamespace.AValModel]`, as [`alien_proofs.lean`](../bench/verify/alien_proofs.lean) does. An `#eval` needs a concrete instance, and its result reflects that instance, not the Alien runtime.
   - The differential fuzzer ([`alien-fuzz`](../tools/xa_fuzz.aln) `--lean-oracle`) proves each `oracle_match` for every interpretation, so an oracle claim that depends on a particular unmodelled result fails to prove.
4. **Forms rejected fail-closed by `alien-lean` / `--verify`**:
   - `(values ...)` returning anything other than one value outside a direct `bind` producer.
   - Contracts over string or symbol operations.
   - **Float literals** anywhere in a program (parse error: `"not modelled"`).
   - **Packed float ops**: [`f64-vec-*`](api-reference.md#native-scalar-f64--256-bit-avx2fma3-f64-vec-32), [`f32-vec-dot`](api-reference.md#packed-8-wide-avx2-f32-vec-10), and [`f32-vec-sum`](api-reference.md#packed-8-wide-avx2-f32-vec-10) fail closed as `"forbidden impure form"`.
     - The predicate [`f64-vecp`](api-reference.md#native-scalar-f64--256-bit-avx2fma3-f64-vec-32) is accepted and maps to [`aF64VecP`](../tools/lean/prelude/xa_lean_prelude.aln#L1797) over [`AVal.f64vec`](../tools/lean/prelude/xa_lean_prelude.aln#L1424).
   - **Unmodelled safe stdlib helpers**: [`pvec-get-or`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6) and [`try-parse-lisp`](api-reference.md#safe-container-lookups--pure-parse-embedded-stdlib-6) fail closed as `"disallowed or unmodeled op"`.
     - `map-get-or`/`get-or`, `vec-get-or`, and `list-head-or` are modeled via [`aMapGetOr`](../tools/lean/prelude/xa_lean_prelude.aln#L1838), [`aVecGetOr`](../tools/lean/prelude/xa_lean_prelude.aln#L1945), and [`aListHeadOr`](../tools/lean/prelude/xa_lean_prelude.aln#L1781).
   - **Concurrency & impure callbacks**: `future` / `(future T)` / `force`, typed actor handles `(pid M)`, and concrete impure `(fn (...) R !cap)` function types are syntax-validated then rejected fail-closed.
     - A pure instantiation of an effect-polymorphic annotation does not make an indirect `(f x)` call through a function parameter extractable.
   - **Asymmetric `or`-patterns** and trailing/nested catch-all `match` arms over unvalidated ADT/struct payloads (fail closed in both `alien-lean` and `alien-verify`).
   - Programs whose result depends on **`eq` of two BigInts or heap values** (`eq` on heap objects is implementation-defined pointer identity; use `equal` instead).
   - **Functions used as bare values**: Call a zero-argument function explicitly with `(f)`.
5. **Map, `assoc`, and `member` key rules**:
   - Accepted when key comparison can be modeled faithfully: literal integers, quoted symbols, strings, and small maps composed of these values.
   - For an arbitrary parameter, a `symbolp` or `stringp` check in the condition of an `if` establishes the key type inside its true branch.
   - Keys with unknown structure or floating-point identity are **rejected**.
6. **Self-test validation**: `alien-lean --self-test` proves the corrected semantics directly with the Lean 4 kernel (`0 sorry`) and asserts that the old wrong values are rejected.
7. **Read-only borrows `(&T)`**:
   - `alien-lean` and `alien-verify` erase `&` parameter types to their base type before extraction (exact for value semantics because borrow rules restrict only aliasing).
   - Borrow programs extract byte-identically to their base-type twins (checked by both self-tests), and a borrow type outside a parameter fails closed as an invalid type.

### Verification Suite (`make verify`)

`make verify` ([`./bench/verify/run_verify.aln`](../bench/verify/run_verify.aln), using [`bench/verify/audit_verif.aln`](../bench/verify/audit_verif.aln) and [`bench/verify/opt_law_obligations.aln`](../bench/verify/opt_law_obligations.aln)) requires **only `lean`** (zero `python3`) and **fails closed (exit 1)** if `lean` is absent. It asserts minimum theorem counts and executes:

- **518 Lean 4.36.0 kernel-checked security and guarantee theorems** (`0 sorry`, `0 sorryAx`).
- **Static proof-file audit** (before Lean runs; standalone via `run_verify.aln --audit-lean-file FILE`):
  - **Fail-closed Lean 4.36.0 lexer:** Follows `whitespace`, `tokenFnAux`, `identFnAux`, and `numberFnAux`,
    marking parser-dependent forms as forbidden: non-whitespace-gapped `--`/`/-` (`<--`, `//-`, `\/-`), `{`
    in any string, quotes/raw strings glued to symbols (`!'"'`, `[0]' '"'`, `!r"\"`, while
    `xs[i]'(by omega)` stays legal), identifiers glued to numerals (`1axiom`, `1_000axiom`, `0x1_amacro`,
    `1.5_0axiom`, `p.1theorem`), invalid numerals, guillemet identifiers, and unclosed literals or comments.
  - **Inert literals & exact Unicode/numeral rules:** Strings, raw strings, char literals (including raw newlines as in `charLitFnAux`), and name literals (`` `x ``, `` `private ``, `` `end ``) become single inert tokens (never whitespace), while forbidden words inside name literals are still reported. Identifiers use Lean's `isIdFirst`/`isIdRest` ranges, numerals accept `_` separators per `takeDigitsFn`, and whitespace is strictly space, tab, LF, and CR.
  - **Rejected escape hatches & imports:**
    - Rejects `axiom`, `sorry`, `native_decide`, `macro_rules`, `prelude`, `dbgTrace*`/`panic*`/`debug_assert!`, `trace`/`trace_state`/`show_term*`/`by?`, suggestion printers (`recall?`, `simp?`, `simp_all?`, `dsimp?`, `simpa?`, `exact?`, `apply?`, `rw?`, `try?`, `∎`, `grind?`, `termination_by?`), and grind state printers (`show_state`, `show_goals`, `show_true`).
    - Also rejects `Macro`/`Syntax` builders, `with_weak_namespace`, `include_str`, imports outside `Init`/`Std`/`alien_*` (`Lean`, `Lake`, `LeanExport`), non-allowlisted attributes (`init`, `macro`), non-allowlisted `set_option`, `notation` beyond the two `c_model_proofs.lean` aliases, and `macro` beyond one static `macro "name" : tactic => `(tactic| ...)` quotation (whose body is re-scanned).
  - **Declaration & command scanner:**
    - Reads whole identifiers left to right, handles dot-identifiers (`.end`, `(x).private`) vs focusing-dot tactics (`.set_option`), and restricts `|` constructor keyword names (`rawIdent` with `declModifiers` in grammar order) strictly to `inductive`/`coinductive` constructor lists without tactic blocks.
    - Rejects unmodelled Lean 4.36.0 commands (`unif_hint`, `declare_*_theorems`, `gen_injective_theorems%`, `seal`/`unseal`, `grind_pattern`, `*simproc_pattern%`, `register_*`, `add_decl_doc`, standalone `deriving instance ... for ...`).
  - **Axiom audit & domain gates:**
    - Axiom reports must match `#print axioms` commands 1-to-1 with only `propext`, `Classical.choice`, and `Quot.sound` (duplicates, unrequested reports, or `PANIC` fail closed).
    - `make verify-acr` runs `--verify-acr-file` (zero `macro` allowed + `lean -DwarningAsError=true`; [`SessionSafety.lean`](../bench/verify/acr/SessionSafety.lean) and [`DirectHandoff.lean`](../bench/verify/acr/DirectHandoff.lean) audit every theorem; `--scan-lean-file` runs static scan only).
    - `make verify-ml` runs `--verify-acr-file` on [`bench/verify/ml/`](../bench/verify/ml/) plus `tests/ml/core/m13_lean_ml_proofs_test.aln --require-lean` (auditing every theorem and verifying rejection of bypass fixtures). `--lean FILE` selects an absolute, permission-checked (`sh/safe-exe-p`) Lean binary.
- **Crypto bridge gate (`make verify-crypto`)**:
  - **Allowlisted imports & byte-exact extraction:**
    - Every file in [`bench/verify/crypto/`](../bench/verify/crypto/) passes `--verify-acr-file`; local imports must match the exact allowlist in `run_verify.aln` (`Field25519Extracted`, `Field25519Proofs`, `Scalar25519Extracted`, `Ed25519Proofs`, `MlKemNttExtracted`, `MlKemProofs`, `MlDsaNttExtracted`, `P256Extracted`, `AesCtExtracted`, `ChaChaGhashAesProofs`, `ChaChaGhashExtracted`, `Poly1305Extracted`, `Poly1305Proofs`, `TlsQuicKeyScheduleExtracted`, `TlsSansIoExtracted`, `NoiseExtracted`, `SlhDsaExtracted`).
    - Each extracted module is regenerated via `alien --expand-macros` + `alien-lean --roots` (for `Poly1305Extracted`, the listed blocks of [`lib/crypto.aln`](../lib/crypto.aln)), checked byte-for-byte against the checked-in file, and compiled into a private `LEAN_PATH`.
  - **Extracted-to-model bridges:**
    - [`Field25519ExtractedProof.lean`](../bench/verify/crypto/Field25519ExtractedProof.lean) proves `fp-add`, `fp-sub`, `fp-mul`, `fp-square`, `fp-a24`, `fp-select`, `ct-eq-mask`, `fp-chain250`, and `fp-inv` ([`lib/crypto_field25519.aln`](../lib/crypto_field25519.aln)) equal [`Field25519Proofs.lean`](../bench/verify/crypto/Field25519Proofs.lean) modulo `2^255 - 19` for every `AValModel`.
    - [`Scalar25519ExtractedProof.lean`](../bench/verify/crypto/Scalar25519ExtractedProof.lean) proves `cond-add-l`, `sub-l-borrow`, and `muladd-inner` ([`lib/crypto_scalar25519.aln`](../lib/crypto_scalar25519.aln)) against [`Ed25519Proofs.lean`](../bench/verify/crypto/Ed25519Proofs.lean).
    - [`MlKemNttExtractedProof.lean`](../bench/verify/crypto/MlKemNttExtractedProof.lean) binds `mlkem-q` to 3329 and proves `montgomery-reduce`, `barrett-reduce`, `fqmul`, `compress-d`, and `decompress-d` ([`lib/crypto_mlkem_ntt.aln`](../lib/crypto_mlkem_ntt.aln)) against [`MlKemProofs.lean`](../bench/verify/crypto/MlKemProofs.lean).
    - [`AesCtExtractedProof.lean`](../bench/verify/crypto/AesCtExtractedProof.lean) proves the bitsliced S-box, `xtime`, ShiftRows, and MixColumns ([`lib/crypto_aes_ct.aln`](../lib/crypto_aes_ct.aln)) against FIPS 197.
    - [`Poly1305ExtractedProof.lean`](../bench/verify/crypto/Poly1305ExtractedProof.lean) proves Poly1305 clamp, multiply-reduce, and freeze limbs ([`lib/crypto.aln`](../lib/crypto.aln)) exact modulo `2^130 - 5`.
  - **Parity scripts, counts & audit scope:**
    - `make crypto-extract` regenerates extracted modules;
      [`check-crypto-extraction.aln`](../bench/verify/crypto/check-crypto-extraction.aln),
      [`check-aes-poly-extraction.aln`](../bench/verify/crypto/check-aes-poly-extraction.aln),
      [`check-mldsa-extraction.aln`](../bench/verify/crypto/check-mldsa-extraction.aln),
      [`check-p256-extraction.aln`](../bench/verify/crypto/check-p256-extraction.aln),
      [`check-chacha-ghash-extraction.aln`](../bench/verify/crypto/check-chacha-ghash-extraction.aln),
      [`check-tls-quic-extraction.aln`](../bench/verify/crypto/check-tls-quic-extraction.aln),
      [`check-tls-sansio-extraction.aln`](../bench/verify/crypto/check-tls-sansio-extraction.aln),
      [`check-noise-extraction.aln`](../bench/verify/crypto/check-noise-extraction.aln), and
      [`check-slhdsa-extraction.aln`](../bench/verify/crypto/check-slhdsa-extraction.aln) verify standalone
      parity and fail on tampered bridges.
    - The [crypto proof inventory](designs/crypto/crypto-audit-scope.md#4-lean-4-proof-inventory-extraction-vs-reference-model) covers `AlienPrelude.lean` + `AlienTypedPrelude.lean` + 33 crypto files (**1,434** crypto public / **1,834** total theorems; **1,830** deduplicated public with both preludes), plus OpenSSL 3.5.9 / reference-oracle checks, CT-taint checks, and the machine-code leaf audit (see [Crypto Audit Scope](designs/crypto/crypto-audit-scope.md); not third-party audited or FIPS 140-3 validated).
- **ChaCha20, GHASH, Noise and QUIC/TLS models**:
  - [`ChaChaGhashExtractedProof.lean`](../bench/verify/crypto/ChaChaGhashExtractedProof.lean) proves the extracted ChaCha20 quarter round matches RFC 8439 (bijective on 32-bit words) and proves Karatsuba carry-less multiplication and polynomial reduction equal `GF(2^128)` multiplication modulo `x^128 + x^7 + x^2 + x + 1` in NIST bit order (`check-chacha-ghash-extraction.aln` supports `--check` and `--generate`).
  - [`TlsQuicKeyScheduleExtractedProof.lean`](../bench/verify/crypto/TlsQuicKeyScheduleExtractedProof.lean) proves extracted TLS suite widths, record sequence/limit guards, QUIC replay/header guards, nonce boundaries, and AEAD counter updates.
  - [`TlsSansIoExtractedProof.lean`](../bench/verify/crypto/TlsSansIoExtractedProof.lean) proves extracted sans-I/O TLS 1.3 and QUIC suite/ctag bijections, single-HRR stage guards, RFC 8446 record-length bounds, AEAD limits, and QUIC RFC 9001 `bswap32` involution/injectivity directly over [`lib/acr_tls_sansio_core.aln`](../lib/acr_tls_sansio_core.aln) and [`lib/acr_quic_sansio_core.aln`](../lib/acr_quic_sansio_core.aln).
  - [`NoiseExtractedProof.lean`](../bench/verify/crypto/NoiseExtractedProof.lean) proves Noise Protocol Framework rev 34 Section 3 message/tag budgets, 64-bit `inc_nonce_pair` validity/exhaustion/successor monotonicity across the 32-bit carry boundary, `bswap32` involution and 64-bit AESGCM word-pair injectivity, and XX/IK/NK handshake wire overheads directly over [`lib/noise.aln`](../lib/noise.aln) (`make-aesgcm-nonce` serialization is covered by OpenSSL differential tests).
  - [`QuicTlsStateProofs.lean`](../bench/verify/crypto/QuicTlsStateProofs.lean) models authenticated QUIC key updates and 1-RTT sealing limits, TLS suite-bound key derivation and HRR transcript framing, and hybrid share validation/guessing bounds (not a network implementation refinement or IND-CCA2 proof).
- **`53/53` audited E-graph laws** verified live against [`alien_opt_rules.lean`](../bench/verify/alien_opt_rules.lean) via [`opt_law_obligations.aln`](../bench/verify/opt_law_obligations.aln).
- **Core-name shadowing guard** (part of the static audit):
  - **Reserved Lean core names:** No declaration, `namespace` component, structure/class field (bare or in
    `(...)`/`{...}`/`[...]`), constructor, `where` helper, or `let rec` may use a Lean 4.36.0 `Init`
    capitalized root (`False`, `Nat`, `Std`, `Init.Foo`, `Ordering`, `max`, `not`, ...), bare-resolvable
    lowercase `Init`/`Std` root (`isTrue`, `get`, `throw`, `decEq`, `outParam`, `mixHash`; only `set`,
    `insert`, and `hash64` are exempt), or `inst<Capital>` instance name. The deprecated `structure ... :=`
    field list is refused.
  - **Qualified core names & `open` isolation:** Core functions (`id`, `toString`, `hash`, ...) and `some`/`none`/`flip`/`trans`/`tryCatch`/`read`/`bool` are forbidden bare; qualified members (`GCReloc.id`, `OptionVal.some`, `CapSet.none`) are allowed only where no later `namespace`, dotted declaration, `mutual` sibling, or file-local `open` resolves them bare (constructor heads in `induction`/`match` are not uses).
  - **Header, field-list & `extends` parsing:** Type headers, `where` blocks, and `let rec` blocks handle
    `set_option ... in` / `open ... in` prefixes, focusing dots (`.open ... in`, `.let rec`, `.set_option`),
    multi-line entry heads (including after `by`), `public` modifiers, untyped binder groups, `structCtor`
    binders before `::`, renamed `extends` projections, and auto-generated `to<Parent>` projections (every
    `extends` parent must be an earlier file-local structure applied to plain arguments).
  - **Fail-closed field-list & `instance` rules:**
    - Field lists forbid depth-0 `by`/`do` blocks, low-precedence closed `Init`/`Std` term parsers (`nat_lit`, `eval_prec`, `eval_prio`, `println!`, `...*`, `<...*`, `←`/`<-`, `]'` of `GetElem`), extra depth-0 `:` outside binder headers, and implicit/instance binder groups (`{Foo : Type}`, `[False : Prop]`, `⦃Foo : Type⦄`).
    - An `instance` target must be an allowlisted capitalized class applied to plain arguments (no depth-0 operators), with a unique basename checked in every namespace it elaborates into.
- **Live IR gate**:
  - Compiles [`bench/verify/verif_targets.aln`](../bench/verify/verif_targets.aln) through AIR x86-64 at `-O1` and `-O2` (`xa-dump-air-lean-to` / `xa-dump-air-lean-o2-to`), emits `RawEncCheck` obligations, and kernel-checks `AlienLiveIR.live_ir_encoding_valid` (unknown opcodes become `.invalidOp` and fail closed).
  - AIR-H/AIR-L/MIR CFG, SSA, P1, and R1-R4 invariants are machine-checked by [`alien-ir-verify`](../tools/xa_ir_verify.aln) `--file` and the post-RA checker, with differential testing across lowering and instruction selection. On raw Typed Alien-S MIR dumps (`--strict-unpriv`), [`tools/ir_verify/xa_irv_fs_p3.aln`](../tools/ir_verify/xa_irv_fs_p3.aln) additionally enforces 16-byte stack-frame alignment at every direct call, indirect call, and syscall (allowing frameless prologues strictly on call-free true leaves), verifies 2-word `raw-mv` return-lane initialization (`x0`/`x1` and `d0`/`d1` on AArch64; `rax`/`rdx` and `xmm0`/`xmm1` plus return-class call/return/tail-jump soundness on x86-64), and under `--allow-bounded-recursion` / `--max-stack-bytes <B>` runs full CFG dataflow verification proving unsigned depth-guard dominance (`1 <= N <= 64`), exact `depth + 1` recursive edges, literal-`0` single-entry calls, and CFG-aware `(N + 2)` worst-case stack budgets.
  - Freestanding Typed Alien-S `wasm32-none` objects and linked `.wasm` modules are audited independently by
    `alien-ir-verify --verify-wasm-fs`
    ([`tools/ir_verify/xa_irv_wasm_fs.aln`](../tools/ir_verify/xa_irv_wasm_fs.aln), run by
    `alien --target wasm32-none --verify-ir` before publication): Lean-extracted
    [`lib/wasm_checked.aln`](../lib/wasm_checked.aln) framing, an `O(N)` section and instruction decoder,
    CLI-only policy for imports, indirect calls, table mutation, `start`, shared memory, `memory.grow`,
    FP/SIMD and relaxed SIMD, balanced `env.__stack_pointer` frames, an `O(V + E)` direct-recursion and
    shadow-stack certificate, and `O(R + S)` relocation binding
    ([details](cli-and-tooling.md#freestanding-wasm32-verification)).
- **Live Opt-Cert gate**: Verifies live Lean 4 [`AlienOptCert`](../tools/opt/xa_opt_lean.aln#L934) optimization certificates emitted by `alien-opt --emit-lean-proof`.
- **Live `seccomp-bpf` Bytecode Parity gate**: Verifies that the 35-instruction filter built by the portable runtime routine [`rt_build_seccomp_bpf`](../src/xa_air_rt_w2_sb.aln#L262) (its x86-64 arm in [`src/xa_air_rt_w2_sb.aln`](../src/xa_air_rt_w2_sb.aln)) matches Lean 4 **[Invariant 9](../bench/verify/alien_security_invariants.lean#L2425)** instruction for instruction. This source comparison runs on every host. The [comparison below](#bounded-core-model-comparisons) also covers the installed filter.
- **Live CFG/Encoder gates**: Cross-checks the x86-64 encoder's per-opcode sizing and, when GNU `as`/`objdump` are installed, its encodings against them across opcodes `0..446` (excluding reserved and COFF-only pseudo-opcodes), and binds 1/2/3-`PT_LOAD` freestanding x86-64 and AArch64 `--out-elf` images byte-for-byte against verified MIR via `alien-ir-verify --verify-elf-mir`.

### Bounded Core Model Comparisons

Four handwritten model files describe the optimizer laws, the sandbox filter, the IR range checks and macro hygiene.
[`core_diff.aln`](../bench/verify/core_diff.aln) runs each model and the production code on the same inputs. **These are
comparisons on fixed inputs, not proofs about production code, and they add nothing to the theorem totals.**

- **Optimizer:** all 53 built-in laws in 61 directions, on boundary integers, non-integers, a list and trapping operands.
  - Compares every guard decision that production made on its own match, whether the rewrite fired, and the values
    before and after it.
  - 828 cases agree with Lean. Another 18 give non-integers or a list to the six `fxmul` shift laws. Lean has no model of
    the type fence that stops them, so those expected results come from the harness and are reported separately.
  - Operands are variables, not literals, and always pure.
- **Sandbox:** the x86-64 filter that the worker's own statements install in a disposable child.
  - Compares all 35 instructions, three filter decisions and two real reads: one allowed, one killed.
  - Only constant limits and process flags may come before the installation. Any other statement there is an error.
  - The bytes come from the worker's buffer after installation, not from the kernel. They are built from current source,
    after all runtime groups are merged, not from the precomputed runtime templates that ship. The run also checks that the
    merged runtime has the pinned text and signature of each routine.
- **IR checks:** three opcodes at four displacement boundaries each, plus four multi-instruction streams, three mixed (one
  illegal instruction among legal ones). The streams use different registers from the single instructions.
  - Compares the checks that the production formatter writes with operands decoded from machine code. The encoder must
    refuse an illegal instruction, so there the expected operands come from the input.
- **Macro hygiene:** four programs through the fast expander and the fallback walker. Compares generated names, the binder
  of each reference and the executed result. The matching Lean terms are written by hand.

Sixteen planted source faults must each be caught, and a timeout counts as invalid, never as a caught fault. Faults are
planted by exact text. If the clean comparisons and the pins pass, a comment or edit inside such a site makes the run `INVALID` and
names the fault: update its text in
`opt-faults` or `host-faults`.

[`core_diff_pins.sexp`](../bench/verify/core_diff_pins.sexp) pins the definitions that decide these results, chosen from a
trace of the production functions that the probes run. Comments on lines of their own do not affect
a pin. Other changes to the layout of a Lean model may.

- **Check before pushing:** `./bench/verify/run_verify.aln --core-diff-pins` takes a few seconds and needs no Lean or build
  products. It prints the file, definition and new digest of every change. After review, copy the digest.
- **Changing an optimizer law**, its directions or its guards needs a new digest in `reviewed-laws` in
  [`core_diff_pins.aln`](../bench/verify/core_diff_pins.aln). `--core-diff` reports it, the pins-only command does not.
- **Adding or dropping a pin** also needs a new entry in `inventory` in
  [`core_diff_pins.aln`](../bench/verify/core_diff_pins.aln). An empty, truncated or narrowed pin file is an error.
- **What the pins are for:** they tell a reviewer that code which these comparisons rely on was edited, moved, split or
  replaced. They are read from source text, so they are not a defense against code written to evade them. The comparisons
  are separate from them. They run current source. On native Linux x86-64 the sandbox, IR and macro
  parts use a compiler built for this purpose. The optimizer part, and all parts on other hosts, use
  `build/alien-compiler`, which the Make targets build first.
- **One definition each:** the Makefile says which files make up the optimizer and the compiler. Each program must define
  every pinned name exactly once, in the pinned file, because the compiler takes the last definition of a name. The same
  holds for the pinned runtime routines, of which it also takes the last, and for each file of this harness. Both programs
  may use only the top-level forms that they use today: `def`, `def-`, `defmacro`, `type`, two macros of the optimizer and
  structs in the macOS driver. Anything else might hide a definition and is an error. A pinned model has one namespace.
- **Not pinned:** pinned production code and this harness may name another definition of the same program only if that
  is pinned too or listed in `unpinned` in the same file. The check fails otherwise. A fault in a listed helper is caught only if it
  changes a result on the inputs above. The list holds:
  - Optimizer: list and map helpers and their types, the test for list-typed variables, e-graph saturation and rebuild,
    constant folding, cost extraction, the table of pure builtins and the code that walks nested expressions for shadowing
    and mutation. The law list itself is covered by `reviewed-laws`.
  - IR checks: instruction sizes, the register-number check, text joins, memory-operand tails and the encoders of other
    opcodes.
  - Macros: the evaluator for macro bodies, batching, splicing, modules, newtypes, traits and reserved-name checks.
  - The back end that builds the test programs.
- **Outside that rule:** what listed helpers call in turn, the other arms of both opcode tables, the builtins that a macro
  may call, definitions that a macro generates, Lean lemmas that the kernel checks again, and this harness's process and
  file helpers.

- **Needs:** Lean 4.36.0 and the assembled sources. The filter check needs native Linux x86-64 and a usable `seccomp(2)`.
  The ten faults in a rebuilt compiler need native Linux x86-64. The IR checks do not run on macOS.
- **Skips:** a part that the host cannot run prints `[SKIP] core-diff: ...` and the headline becomes `PASS-WITH-SKIPS`.
  A skip is a failure under `--core-diff` and when `CI`, `ALIEN_NO_SKIP` or `ALIEN_STRICT_TESTS` is set.

### Complete Lean 4 Verification Inventory

Across `bench/verify/**/*.lean` (excluding negative refutation fixtures `*_neg_*.lean`),
**424** Lean 4 proof files prove **16,260 public / 23,017 total deduplicated theorems** with
**`0 sorry`** and **`0 axiom`** (shared `alien-lean` prelude theorems live once in
[`bench/verify/AlienPrelude.lean`](../bench/verify/AlienPrelude.lean); totals include private
helpers).

`make check-lean-extraction` runs the fast zero-Lean parallel extraction-drift gate
([`bench/verify/check-lean-extraction.aln`](../bench/verify/check-lean-extraction.aln), `~5-10 s` across 147
deterministic checks covering 100% of `alien-lean`, `os_*_extract`, `os_whole_audit`, `audio_rt`,
`mvc-privacy`, browser, and Web W7/W8 targets plus all `check*extraction.aln` scripts with fail-closed
`--check-manifest` auditing, transitive `.aln` import closure, and `< 0.2 s` targeted `--trusted-mode`
enforcement in `make check-pre-push` and CI; the 5 runtime-profile
`AlienOs{Access,Boot,Desktop,Dev,Net}Cert.lean` policy certificates are verified byte-exact by
`make verify-alien{fs,boot,hal,net}` and `make verify-os-ui`; synced CI `check-lean-extraction` + parallel
`lean-verify` workflow lives in [`tools/ci/multi-target.yml`](../tools/ci/multi-target.yml) for maintainer
promotion into `.github/workflows/multi-target.yml`).

`make verify` runs the core suites and live compiler gates together with:
- **Runtime, TV, ML, MoE, crypto, MVC, Zstd, Checked Codec Emitter, f32 Math, SwissTable, Checked
  Wire/DNS/WebSocket/ASN.1/QUIC/TLS
  1.3/HTTP/2/CBOR/Protobuf/MessagePack/JWT/HTTP/1.1/URI/PEM/X.509/COSE/Multipart/SSHv2/ELF64/PE32+COFF/Mach-O/PCAP+PCAPNG/NetPkt/RTP+RTCP/PNG/Tar/Zip/Gzip+Zlib/XAOA/GIF/WAV/BMP/WebP/Zstd/LZ4/FLAC/JPEG/Bzip2/XZ/Brotli/TTF/Snappy/SQLite3/Ogg/MP4/TIFF/Parquet/EBML/PostgreSQL/MQTT
  Codecs & TV x86-64 / Validators:** `make verify-acr`, `make verify-tv`, `make verify-ml`,
  `make verify-moe`, `make verify-crypto`, `make verify-mvc`, `make verify-zstd`, `make verify-codec`,
  `make verify-f32-math`, `make verify-swiss-map`, `make verify-wire-checked`, `make verify-dns-checked`,
  `make verify-ws-checked`, `make verify-asn1-checked`, `make verify-quic-checked`,
  `make verify-tls13-checked`, `make verify-http2-checked`, `make verify-cbor-checked`,
  `make verify-proto-checked`, `make verify-msgpack-checked`, `make verify-jwt-checked`,
  `make verify-http1-checked`, `make verify-uri-checked`, `make verify-pem-checked`,
  `make verify-x509-checked`, `make verify-cose-checked`, `make verify-multipart-checked`,
  `make verify-ssh-checked`, `make verify-elf-checked`, `make verify-png-checked`,
  `make verify-tar-checked`, `make verify-zip-checked`, `make verify-gzip-checked`,
  `make verify-xaoa-checked`, `make verify-gif-checked`, `make verify-wav-checked`,
  `make verify-bmp-checked`, `make verify-webp-checked`, `make verify-zstd-checked`,
  `make verify-lz4-checked`, `make verify-flac-checked`, `make verify-jpeg-checked`,
  `make verify-bzip2-checked`, `make verify-xz-checked`, `make verify-ttf-checked`,
  `make verify-pe-checked`, `make verify-snappy-checked`, `make verify-macho-checked`,
  `make verify-sqlite-checked`, `make verify-ogg-checked`, `make verify-mp4-checked`,
  `make verify-pcap-checked`, `make verify-net-pkt-checked`, `make verify-rtp-rtcp-checked`,
  `make verify-brotli-checked`, `make verify-tiff-checked`, `make verify-mqtt-checked`, `make verify-parquet-checked`, `make verify-ebml-checked`, `make verify-pgwire-checked`, `make verify-tv-x86`, `make verify-tv-validators`
- **Parallel domain batch (`make verify-domains`):** `verify-web-core`, `verify-wave6`, `verify-wave7`, `verify-wave75`, `verify-wave8`, `verify-db`, `verify-db-mobile`, `verify-media`, `verify-dw`, `verify-playground`, `verify-browser`, `verify-touch`, `verify-contracts`
- **OS, Typed Alien-S, interlock, audio, games, mobile ML, diffusion, OpenTelemetry, AlienTrain-GPU,
  AlienVLM, AlienDW-GPU & Typed Extraction Support/Pilots:** `make verify-os`, `make verify-os-extract`,
  `make verify-os-unified-extract`, `make verify-alien-s-extract`, `make verify-os-capstone`,
  `make verify-alienfs`, `make verify-aliennet`, `make verify-alienboot`, `make verify-alienhal`,
  `make verify-interlock`, `make verify-os-ui`, `make verify-audio-rt`, `make verify-game`,
  `make verify-ml-mobile`, `make verify-diffusion`, `make verify-os-whole-access`, `make verify-alienvault`,
  `make verify-otel`, `make verify-train`, `make verify-vlm`, `make verify-dw-gpu`,
  `make verify-typed-support`, `make verify-typed-pilot`, `make verify-provenance`
- **AlienOS `unified_x64` Extracted-Code Refinement Proofs:**
  - **Directory / Files:** [`bench/verify/os/extract/`](../bench/verify/os/extract/) (`ExtractedUnified`, `UnifiedRefinementProofs`)
  - **Files:** 2
  - **Public Theorems:** 53
  - **Total Theorems:** 84
  - **Make Target / Notes:** `make verify-os-unified-extract` (also run by `make verify`; 0-drift extraction from `examples/alien_os/unified_x64/{kernel_emit,virtio_gpu_input,capstone_leaves,capstone_net_leaves}.aln` + 49 `#print axioms`-audited theorems; see [AlienOS Extracted-Code & SMP Proofs](designs/os/alien-os-formal-extract.md))
- **AlienOS Capstone Compositional Bridge Proofs (`C1..C13` + Boot Stage-1, IPC32 & A64 Tier-2):**
  - **Directory / Files:** [`bench/verify/os/OsCapstoneBridge.lean`](../bench/verify/os/OsCapstoneBridge.lean)
  - **Files:** 1
  - **Public Theorems:** 100
  - **Total Theorems:** 120
  - **Make Target / Notes:** `make verify-os-capstone` (also run by `make verify` and `make check`;
    Init-only Lean 4.36.0 compositional bridge over `ExtractedUnified` + `UnifiedRefinementProofs` covering
    `C1..C10` kernel-linked leaves, direct Boot Stage-1 `AOSC`/`AOSSLOT1`/Root-3/egress & `IpcDesc32`
    proofs, `C4b` AlienNet parity, `C5` structural policy join with live
    `CAP_SVC_TABLE`/`CAP_NET_GRANTS`/[`kabi_kernel.aln`](../examples/alien_os/unified_x64/kabi_kernel.aln) `OBJ_*`
    parity + `OBJ_KEYSTORE = 14`, `C6a`/`C6b` consent & export admission with post-burn/replay + mutation
    witnesses, `C7` dial/export SSRF impossibility, `C8..C10` vTPM 2.0 / KeystoreCap / AOSKBLK1 CoW / C-PQ1
    hybrid signature soundness, `A64-C8..C11` `AOSFLR1` pure dual-mirror selection model, extracted
    `a64_pte_*` three-state algebraic disjointness, sequential ASID/generation slot model, floor-advance
    admission predicate invariants, and `C11..C13` extracted pure decision-model leaves (`--strict-unpriv`
    MIR-verified on x86-64 and AArch64): `C11` `cap_v21_afs_flow_admit` modeling
    [`docs/designs/os/alien-fs-hw-storage-design.md`](designs/os/alien-fs-hw-storage-design.md) Section 2.2
    store-fence / client-op gating (`kcapstone_afs.inc` `afs_client_admit_locked`) and the
    [`docs/designs/os/alien-fs-proven-access-design.md`](designs/os/alien-fs-proven-access-design.md)
    Section 3.1 write-down / sink-confinement / reply taint-fold half (not full Rule A3(a)-(d)), `C12`
    `cap_aosw1_snap_admit` as an abstract whole-OS provenance decision model complementing
    [`tools/os_whole_audit.aln`](../tools/os_whole_audit.aln) (`os-wc-coherent-p` / `os-wc-epoch-step-ok`)
    and
    [`capstone_tpm2_leaves.aln`](../examples/alien_os/unified_x64/capstone_tpm2_leaves.aln)/[`capstone_tpm_leaves.aln`](../examples/alien_os/unified_x64/capstone_tpm_leaves.aln)
    PCR-12 closure invariants, and `C13` `cap_a64_boot_admit` / `cap_a64_quarantine_latch` mirroring
    `examples/alien_os/unified_a64/{kernel_a64.c,virtio_mmio_a64.c}` Slot A/B, `AOSFLR1`, and permanent
    Stage-1 DMA fault-quarantine latching, 100/100 `#print axioms`-audited; see
    [AlienOS Capstone V2 Integration Design](designs/os/alien-os-capstone-design.md))

- **Shared Extracted Prelude:**
  - **Directory / Files:** [`bench/verify/AlienPrelude.lean`](../bench/verify/AlienPrelude.lean)
  - **Files:** 1
  - **Public Theorems:** 107
  - **Total Theorems:** 110
  - **Make Target / Notes:** Shared `alien-lean` prelude imported by extracted crypto, DB, AlienFS, and privacy proof modules
- **Shared Typed Support Library & Proof-Only Tactic Pack:**
  - **Directory / Files:** [`bench/verify/`](../bench/verify/) (`AlienTypedPrelude.lean`, `AlienSimp.lean`)
  - **Files:** 2
  - **Public Theorems:** 289
  - **Total Theorems:** 296
  - **Make Target / Notes:** `make verify-typed-support` (also run by `make verify`; macro-free shared `alien-lean --typed` library + proof-only exact-4-macro tactic pack with negative containment tests)
- **Core Security, Opt, Macro, Compiler, GC & Actor Suites:**
  - **Directory / Files:** [`bench/verify/`](../bench/verify/) (`alien_{security_invariants,opt_rules,macro_proofs,compiler_proofs,actor_sandbox_proofs,gc_hamt_proofs}.lean`)
  - **Files:** 6
  - **Public Theorems:** 518
  - **Total Theorems:** 859
  - **Make Target / Notes:** `make verify` (core suites; includes 6 Init-only proofs for disjoint-bit `l.or -> l.add` BCE, Wasm32 shadow-slot interference coloring / `ssync`, and guarded `g_memlim` loop splits in `alien_compiler_proofs.lean`)
- **Core Extracted Targets, Checked `XAOA` Codec & C Model:**
  - **Directory / Files:** [`bench/verify/`](../bench/verify/) (`contracts_demo.lean`, `c_model_proofs.lean`, `alien_extracted.lean`, `alien_proofs.lean`, `xaoa_checked_proof.lean`)
  - **Files:** 5
  - **Public Theorems:** 67
  - **Total Theorems:** 72
  - **Make Target / Notes:** `make verify` (Workload 5: 0+17+8, prelude deduplicated in
    `AlienPrelude.lean`), `make verify-contracts` (13, via `verify-domains`), and `make verify-xaoa-checked`
    (29 public / 34 total Init-only Lean 4.36.0 theorems mechanically extracted from
    [`tools/xao_linker/xa_xao_checked.aln`](../tools/xao_linker/xa_xao_checked.aln) via
    [`check-xaoa-extraction.aln`](../bench/verify/check-xaoa-extraction.aln), proving 124-byte / 28-section
    `XAOA` header bounds (flag bits 0..9, reserved 10..31), zeroed relocation slots 11/12, non-overlapping
    `fspan`/`dspan` partitions (incl. the explicit `is_addr_insignificant` dedup marker), Section-27
    `xis_use` framing, strictly half-open `XREL2` records, and four-byte alignment of local AArch64
    call and jump targets after applying the addend; `0 sorry`, 100% `#print axioms`-audited,
    10/10 planted mutants killed after a clean unmutated control). Scope: the proofs cover the 30 extracted per-record predicates only;
    the Alien adapter glue (record loop, overlap / ADRP-template / all-records-owned checks), the linker's
    symbolic winner selection, Section-27 provider matching, and encoder/decoder round trips are not
    extracted and are witnessed by T3 (`tests/multi_target/lib_objects/stdlib_xao10_xis_test.aln`) production tests and
    mutants instead
- **ACR Green-Actor Runtime:**
  - **Directory / Files:** [`bench/verify/acr/`](../bench/verify/acr/) (19 modules: `A64PreemptSafe`, `AcrProtocols`, `AdaptiveNurseryEpollH3Safety`, `ChaseLevDequeSafety`, `CrdtSec`, `DirectHandoff`, `DirtyIoOffloadSafety`, `GcSemiSpaceSafety`, `LifecycleWave2Safety`, `PreemptSafe`, `QuicH2Safety`, `RaftSafety`, `RaftWalMembershipSafety`, `SessionSafety`, `SlabDetachment`, `TemplateDeltaLaneSafety`, `TreeShakePoolSafety`, `UringPbufSafety`, `UringSendZcSafety`)
  - **Files:** 19
  - **Public Theorems:** 1,774
  - **Total Theorems:** 2,053
  - **Make Target / Notes:** `make verify-acr` (also run by `make verify`; atomic-step SC transition models including [`ChaseLevDequeSafety.lean`](../bench/verify/acr/ChaseLevDequeSafety.lean) with hardware x86-64/AArch64 barriers verified separately via `objdump`)
- **Cryptography & TLS/ASN.1:**
  - **Directory / Files:** [`bench/verify/crypto/`](../bench/verify/crypto/) (`AesCt*`, `ChaChaGhash*`, `Ed25519Proofs`, `Field25519*`, `MlDsa*`, `MlKem*`, `Noise*`, `P256*`, `Poly1305*`, `QuicTlsStateProofs`, `Scalar25519*`, `SlhDsa*`, `TlsAndAsn1Proofs`, `TlsQuicKeySchedule*`, `TlsSansIo*`)
  - **Files:** 33
  - **Public Theorems:** 1,434
  - **Total Theorems:** 1,834
  - **Make Target / Notes:** `make verify-crypto` / `make verify-crypto-lean` (also run by `make verify`; imports `AlienPrelude.lean` + `AlienTypedPrelude.lean` for 1,830 deduplicated public theorems, including 84 generated `AlienNative` typed-to-`AVal` bridges across 9 of 10 `--typed` extracted modules; breakdown in [Crypto Audit Scope](designs/crypto/crypto-audit-scope.md#4-lean-4-proof-inventory-extraction-vs-reference-model) and [Cryptography](cryptography.md))
- **AlienWeb Safety:**
  - **Directory / Files:** [`bench/verify/web/`](../bench/verify/web/) ([`AlienWebSafety.lean`](../bench/verify/web/AlienWebSafety.lean), [`AlienWebWave6Safety.lean`](../bench/verify/web/AlienWebWave6Safety.lean), `AlienWebWave7Safety.lean`, `AlienWebWave75Safety.lean`, `AlienWebWave8Safety.lean`)
  - **Files:** 5
  - **Public Theorems:** 925
  - **Total Theorems:** 1,170
  - **Make Target / Notes:** `make verify-web-core`, `make verify-wave6`, `make verify-wave7`, `make verify-wave75`, `make verify-wave8` (via `verify-domains`)
- **Alien-ML:**
  - **Directory / Files:** [`bench/verify/ml/`](../bench/verify/ml/) (`ArenaPlanProofs`, `QuantBoundProofs`, `SpecDecodeProofs`, `ServingSafetyProofs`, `RecSysProofs`, `RecSysServingKernelExtracted`, `RecSysServingKernelProofs`, `OcpMxfpCdna4Extracted`, `OcpMxfpCdna4Proofs`, `DcnLaunchExtracted`, `DcnLaunchProofs`, `DcnWideExtracted`, `DcnWideProofs`, `DlrmLaunchExtracted`, `DlrmLaunchProofs`, `PureAlnGpuProofs`, `PureAlnGpuSm90aProofs`)
  - **Files:** 17
  - **Public Theorems:** 954
  - **Total Theorems:** 1,028
  - **DCN-V2 launch safety:** [`DcnLaunchProofs`](../bench/verify/ml/DcnLaunchProofs.lean) checks
    59 scalar properties and 15 conditional representation bridges (74 public / 80 total theorems).
    [`DcnLaunchExtracted`](../bench/verify/ml/DcnLaunchExtracted.lean) adds three generated bridges.
    The [18 roots](../bench/verify/ml/dcn_launch_roots.txt) include `ceil-div` and `dcn-index-ok-p`
    from `ml.cuda_attn_util`, six helpers from the static `ml.cuda_dcn_tc_gemm` API
    (`dcn-tc-plan-compile!`) and ten from `ml.cuda_dcn_tc_dyn`, used by RecSys auto-lowering
    (`dcn-tc-dyn-plan-compile-ex!`). The proofs cover the 30-bit product guard, alignment,
    fast tile capacity and fallback grid limits. Backward preparation uses a Y grid capped at 64:
    static uses `ceil(B/128)` and widths 2/1; dynamic uses `ceil(B/32)` and widths 8/2/1.
    Separate wide and eight-warp kernels are outside this slice.
    Lean checks only the extracted scalar functions, not PTX literals, emitter literals,
    call-site argument wiring or GPU execution. A [live plan test](../bench/verify/ml/check_dcn_launch_plans.aln)
    checks kernel selection, grid and block dimensions, exact argument counts, shape scalar positions
    and shared memory across 17 training plans (54 launches). Both planners run eight single-layer
    shapes, including a fast grid that flattens 3 by 2 tiles and a dynamic prep grid with 65 CTAs along X.
    A two-layer dynamic plan also checks deterministic intermediate dX and accumulating preparation.
    The [fault gate](../bench/verify/ml/check_dcn_launch_mutants.aln)
    re-extracts 25 scalar mutations, including both diagonal dispatch faults, checks refutations
    for every public claim and tests eight additional emitter mutations. Bridge probes compare
    mutated native results with clean boxed results.
  - **DCN-V2 wide geometry after dispatch:** [`DcnWideProofs`](../bench/verify/ml/DcnWideProofs.lean)
    proves 49 scalar properties and nine conditional signed-fixnum bridges (58 public / 72 total).
    [`DcnWideExtracted`](../bench/verify/ml/DcnWideExtracted.lean) adds four generated bridges.
    The [14 roots](../bench/verify/ml/dcn_wide_roots.txt) are in `ml.cuda_dcn_tc_wide`,
    `ml.cuda_dcn_tc_bwd`, `ml.cuda_dcn_tc_dw` and `ml.cuda_attn_util`. The caller is
    `ml.cuda_dcn_tc_dyn/dcn-tc-dyn-plan-compile-params-only!`. The default `dcn-tc-dyn-plan-compile!`
    and RecSys `dcn-tc-dyn-plan-compile-ex!` paths share wide forward and eight-warp preparation.
    The proofs bound forward tiles, bias zeroing, prep row partitions and Split-K workspace slots.
    With 1 to 64 output tiles and a 30-bit K of at least 256, reduction starts at K = 449;
    split count reaches 16 exactly when K >= 4,033 and there are at most six tiles.
    The [plan test](../bench/verify/ml/check_dcn_wide_plans.aln) checks exact kernel registration
    (entry name, block and dynamic shared memory) from the parameter-only, default and deterministic
    production registries, then compiles 30 plans using only those kernels. It compares complete
    operation lists and buffer slots, including batches of four, five, six and eight layers, an
    unbatched pair, Split-K counts from one to 16, D = 576, both weight layouts, bf16 bias,
    accumulating preparation and a 128-CTA prep X grid.
    The [fault gate](../bench/verify/ml/check_dcn_wide_mutants.aln) checks 8,192 native/Lean
    boundary pairs, 27 live scalar faults and 39 registry or emitter faults. Each of the 39 must fail
    an exact set of plans.
    It checks clean witnesses and refutes every public claim, using clean boxed results against
    mutated native results for bridges. Dispatch, static GEMM, PTX and GPU execution are not proved.
  - **Fused DLRM launch geometry:** [`DlrmLaunchProofs`](../bench/verify/ml/DlrmLaunchProofs.lean)
    proves 76 scalar properties and eight conditional signed-fixnum bridges (84 public / 100 total).
    [`DlrmLaunchExtracted`](../bench/verify/ml/DlrmLaunchExtracted.lean) adds ten generated bridges.
    The [18 roots](../bench/verify/ml/dlrm_launch_roots.txt) are in `ml.cuda_ptx_util`,
    `ml.cuda_dlrm_fused`, `ml.cuda_dlrm_train_fused` and `ml.cuda_dlrm_train_kernels`.
    `ml.recsys_trainer` reaches 17 of them through `dlrm-fused-train-plan-compile!`. The padded row
    stride, `dlrm-inter-stride`, belongs to the inference module. Its admission check
    (`dlrm-cfg-ok-p`), weight packing (`dlrm-fused-pack-params`) and planner
    (`dlrm-fused-plan-compile!`) all use it.
    The u32 index check accepts exactly the nonnegative shapes with a product below 2^32. For an
    admitted dot-interaction launch, every dense read, sparse read and packed pair write stays inside
    its buffer. The Split-row count is between 1 and 64, every split starts before the end of the batch,
    and its scratch adds at most 32,512 elements to one row, so it fits u32 indexing at every admitted width.
    The [plan test](../bench/verify/ml/check_dlrm_launch_plans.aln) checks exact registration (entry
    name, thread count, and the PTX entry and target outside comments), output names and complete operation
    lists for 32 training and nine inference plans, using only registered kernels. Both public compilers
    also run on kernel IDs from a checking loader, under two assignments that share no ID.
    The plans cover f32, bf16 and f16, both losses, padded and exact strides, 4,096 tables, an embedding
    width of 4,096, a 2^32 - 1 element input, clamped grids, both sides of the small-K limits, the input
    padding cutoff (63, 64 and 65 columns) and five configurations that fit u32 only without some padding.
    The registry and each planner must refuse 40 configurations (20 training, 20 inference) that break one
    admission rule each.
    The [fault gate](../bench/verify/ml/check_dlrm_launch_mutants.aln) checks 8,192 native/Lean input
    pairs, 45 live scalar faults and 110 registry, admission, loader or emitter faults. Each of the 110 must
    fail an exact set of plans. It checks clean witnesses and refutes every public claim and generated bridge.
    The extraction gate must also reject 21 edits, most of which make a slice name a binding that it drops:
    functions, macros, type aliases, foreign functions, trait methods, and the names that data types, structs
    and newtypes generate. Several of these share a builtin's name. Three harmless edits must leave the
    extraction byte-identical, including a bare builtin beside an aliased import of the same name.
    List-valued grid wrappers are checked by the plans, not proved. PTX and GPU execution are not proved.
  - **Make Target / Notes:** `make verify-ml` (also run by `make verify`; includes pure Lean + Alien [`tests/ml/gpu/pure_aln_gpu_bridge_test.aln`](../tests/ml/gpu/pure_aln_gpu_bridge_test.aln) and [`tests/ml/pure_aln_gpu_sm90a_bridge_test.aln`](../tests/ml/pure_aln_gpu_sm90a_bridge_test.aln) Oracle 1 & 2 bridges; `RecSysServingKernelProofs` proves the typed mechanical extraction of the shipped `lib/ml/recsys_serving_contracts.aln` host contracts called by the serving pool, jagged attention planner, reload coordinator, sparse request validator, MXFP4 wrappers, tensor alignment, and double-buffered dataloader, with byte-exact extraction freshness and fifteen planted production faults, one per extracted function, killed by checked counterexamples in [`bench/verify/ml/check_recsys_serving_mutants.aln`](../bench/verify/ml/check_recsys_serving_mutants.aln); `OcpMxfpCdna4Proofs` (57 public / 76 total, plus 13 generated bridges in the extracted module) proves the typed mechanical extraction of the shipped `lib/ml/ocp_mxfp_cdna4_contracts.aln` scalars called by the OCP MXFP codec and the CDNA planner, including the UE8M0 NaN and clamp rules, the nibble pack/unpack bijection, 128 alignment, CTA row coverage, pairwise-disjoint LDS bank groups for every phase in the 4,096-lane domain on both gfx950 and gfx942 under the shipped eight-element skew, the LDS capacity check, uniform HIP priorities, and MFMA tile and K counts, with byte-exact extraction freshness and 28 planted shipped-source faults plus seven native-only bridge divergences, with a direct checked refutation of every one of the 57 public theorems, in [`bench/verify/ml/check_ocp_mxfp_cdna4_mutants.aln`](../bench/verify/ml/check_ocp_mxfp_cdna4_mutants.aln); GPU kernel execution isn't in scope)
- **AlienMVC Safety:**
  - **Directory / Files:** [`bench/verify/mvc/AlienMvcSafety.lean`](../bench/verify/mvc/AlienMvcSafety.lean)
  - **Files:** 1
  - **Public Theorems:** 143
  - **Total Theorems:** 143
  - **Make Target / Notes:** `make verify-mvc` (also run by `make verify`)
- **AlienDB Safety & Extracted Code:**
  - **Directory / Files:** [`bench/verify/db/`](../bench/verify/db/) ([`AlienDbSafety.lean`](../bench/verify/db/AlienDbSafety.lean), [`AlienDbExtracted.lean`](../bench/verify/db/AlienDbExtracted.lean), [`AlienDbExtractedProof.lean`](../bench/verify/db/AlienDbExtractedProof.lean))
  - **Files:** 3
  - **Public Theorems:** 463
  - **Total Theorems:** 665
  - **Make Target / Notes:** `make verify-db` (via `verify-domains`; `AlienDbSafety.lean` 356 public / 510 total + `AlienDbExtractedProof.lean` 68 public / 116 total, imports `AlienPrelude.lean`, frozen `AlienDbSafetyContract.txt` & `AlienDbExtractedContract.txt` verified in a clean Lean scope, extracted/prelude shadow rejection, and [`run_verify.aln --check-crypto-extraction AlienDbExtracted`](../bench/verify/run_verify.aln) 0-drift gate; regenerate via `./bench/verify/run_verify.aln --db-extract`)
- **AlienDB Mobile Safety & Convergence:**
  - **Directory / Files:** [`bench/verify/db_mobile/`](../bench/verify/db_mobile/) ([`DbMobileExtracted.lean`](../bench/verify/db_mobile/DbMobileExtracted.lean), [`DbMobileExtractedProof.lean`](../bench/verify/db_mobile/DbMobileExtractedProof.lean), [`DbMobileProofs.lean`](../bench/verify/db_mobile/DbMobileProofs.lean))
  - **Files:** 3
  - **Public Theorems:** 143
  - **Total Theorems:** 353
  - **Make Target / Notes:** `make verify-db-mobile` (via `verify-domains`; `DbMobileExtractedProof.lean`
    (`-- @alien-proof: extracted`, 35 public / 82 total Init-only theorems directly over
    `alien-lean`-extracted `DbMobileExtracted.lean` from 7 shipped `lib/db_mobile/*.aln` modules, frozen by
    [`DbMobileExtractedContract.txt`](../bench/verify/db_mobile/DbMobileExtractedContract.txt) in a clean
    Lean scope with zero-lean 0-drift gate
    [`check-db-mobile-extraction.aln`](../bench/verify/db_mobile/check-db-mobile-extraction.aln);
    regenerate via `./bench/verify/run_verify.aln --db-mobile-extract`) + `DbMobileProofs.lean`
    (`-- @alien-proof: pinned-model`, 50 public / 213 total Init-only executable model proofs pinned by
    [`DbMobileProofs.pins`](../bench/verify/db_mobile/DbMobileProofs.pins) and live P1-P6 differential
    vector harness [`check-db-mobile-vectors.aln`](../bench/verify/db_mobile/check-db-mobile-vectors.aln)
    covering obligations P1-P6, R2 `ext-bytes` bounds/owner/epoch/unmap-unlink lifecycle safety, `ADMH v1`
    HNSW `mmap` + byte-derived CSR bounds, SIMD `ext-bytes-f32-certify-slab` bit-trick & cosine-band
    exactness, margin retention & deterministic `(dist ASC, pk ASC)` total tie order + `udiv` overflow-free
    beam section bounds, `ADMS v2` 64 KiB block-CRC lazy reopen + single-session `VerifiedView` cache
    soundness & read domination + lazy bisect termination/bounds, `ADME v1` online DEK rotation
    alternate-slot crash safety & rollback-floor protection, declarative migration monotonicity/idempotency,
    relational hash equi-join NULL exclusion & key soundness, and full `ADMF` live-header parity;
    85 `#print axioms`-audited)
- **Mobile Media Geometry & Predictor:**
  - **Directory / Files:** [`bench/verify/media/`](../bench/verify/media/) ([`MediaExtracted.lean`](../bench/verify/media/MediaExtracted.lean), [`MediaProofs.lean`](../bench/verify/media/MediaProofs.lean))
  - **Files:** 2
  - **Public Theorems:** 128
  - **Total Theorems:** 242
  - **Make Target / Notes:** `make verify-media` (via `verify-domains`; P1 scanline bytes, P2 Adam7
    partition & scatter bounds, P3 branchless Paeth equivalence, P4 packed/planar frame dimension guards, P5
    bilinear & exact-overlap area taps/weights/accumulators, P6 plane byte-span bounds & interval
    disjointness, P7 Q14 ITU-R BT.601/BT.709 YUV to RGB accuracy within 1, P8 3D tetrahedral LUT
    positions/weights/identity/affine/premultiply, P9-P11 VP8 macroblock grid, token partition stepping, and
    ANMF canvas rect bounds, P12-P14 JPEG MCU/payload bounds, scan/AC step bounds, and encoder DQT scaling &
    strict Kraft DHT postcondition, P15-P16 EXIF TIFF IFD0 bounds, D4 orientation bijection over all
    positive dimensions, and VP8 lossy encoder qindex/bool-step/RIFF cap bounds, P17-P19 animated WebP
    encoder dims/rect/budget/RIFF bounds, unified metadata ICC/EXIF/XMP bounds, and streaming tiled
    ROI/strip/working-memory caps, P20-P21 scaled JPEG thumbnail & tiled SOF2/VP8/VP8L admission, P22-P23
    GIF87a/89a LZW/interlace/canvas-tile bounds and BMP DIB/INT32_MIN-safe height/RLE/bitfield-mask
    disjointness & contiguity/channel-scaling bounds, and P24-P25 WebP RIFF/VP8X chunk-stepping/canvas/ANMF
    bounds and VP8L dimensions/subsampling/palette/tile/color-cache/Huffman bounds directly over
    `alien-lean`-extracted [`lib/png_geom.aln`](../lib/png_geom.aln),
    [`lib/media_geom.aln`](../lib/media_geom.aln), [`lib/jpeg_enc_geom.aln`](../lib/jpeg_enc_geom.aln),
    [`lib/media_exif_geom.aln`](../lib/media_exif_geom.aln),
    [`lib/webp_vp8_enc_geom.aln`](../lib/webp_vp8_enc_geom.aln),
    [`lib/webp_anim_enc_geom.aln`](../lib/webp_anim_enc_geom.aln),
    [`lib/media_meta_geom.aln`](../lib/media_meta_geom.aln),
    [`lib/media_tile_geom.aln`](../lib/media_tile_geom.aln),
    [`lib/jpeg_thumb_geom.aln`](../lib/jpeg_thumb_geom.aln), [`lib/gif_geom.aln`](../lib/gif_geom.aln),
    [`lib/bmp_geom.aln`](../lib/bmp_geom.aln), [`lib/webp_riff_geom.aln`](../lib/webp_riff_geom.aln), and
    [`lib/webp_lossless_geom.aln`](../lib/webp_lossless_geom.aln), imports `AlienPrelude.lean` + frozen
    `MediaContract.txt` + [`check-media-extraction.aln`](../bench/verify/media/check-media-extraction.aln)
    structural caller drift & 14-root decode-only isolation gate; regenerate with
    `./bench/verify/run_verify.aln --media-extract`)
- **AlienDW Optimizer & GPU Layout:**
  - **Directory / Files:** [`bench/verify/dw/DwOptProofs.lean`](../bench/verify/dw/DwOptProofs.lean)
  - **Files:** 1
  - **Public Theorems:** 150
  - **Total Theorems:** 159
  - **Make Target / Notes:** `make verify-dw` (via `verify-domains`; 150 `#print axioms`-audited)
- **AlienOS Layer-0 Microkernel:**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`AlienOSModel`, `CapProofs`, `FrameProofs`, `IpcProofs`, `KernelInvariants`, `MovePageProofs`)
  - **Files:** 6
  - **Public Theorems:** 215
  - **Total Theorems:** 389
  - **Make Target / Notes:** `make verify-os` (also run by `make verify`; see [AlienOS Formal Verification](os-formal.md))
- **AlienOS `--typed` Extracted Refinements (`bench/verify/os/typed_extract/`):**
  - **Directory / Files:** [`bench/verify/os/typed_extract/`](../bench/verify/os/typed_extract/) (`OsRefKernelTypedExtracted`, `OsRefKernelTypedProofs`, `OsSpecTypedExtracted`, `OsSpecTypedProofs`, `OsIpcCapTypedExtracted`, `OsIpcCapTypedProofs`, `OsFsFlashJournalTypedExtracted`, `OsFsFlashJournalTypedProofs`, `OsFsWireTypedExtracted`, `OsFsWireTypedProofs`, `OsBootKeystoreTypedExtracted`, `OsBootKeystoreTypedProofs`, `OsNetHardeningTypedExtracted`, `OsNetHardeningTypedProofs`)
  - **Files:** 14
  - **Public Theorems:** 273
  - **Total Theorems:** 445
  - **Make Target / Notes:** `make verify-os-typed-extract` (runs all 7 suites + negative fail-closed
    self-tests) and domain targets `make verify-os`, `make verify-alienfs`, `make verify-alienboot`, and
    `make verify-aliennet` (all 7 suites run inside `make verify`; 0-drift `alien-lean --typed` extraction
    from live runtime
    `lib/os/{sys,vfs,access,ref_ipc,hal_flash_ej,fs_wire,keystore,boot_commit,vault_sm,net_quic_reasm,net_h2,net_wl_abi,net_wpan,net_wl_failover}.aln`
    plus Layer-0 spec-mirror fixture `bench/verify/os/os_spec_extract.aln`, with 150 auto `*_aval_bridge` +
    22 auto `*_spec` generated theorems and 101 handwritten refinement theorems `RK1..RK13`, `OSP1..OSP15`,
    `IC1..IC15`, `FJE1..FJE15`, `FSW1..FSW14`, `BK1..BK15`, `NHT1..NHT14` bridging to `AlienOSModel`,
    `OsFsFlashJournalSafety`, and `OsNet{Hardening,WlSm,WlV4Sm}Safety`; Init-only Lean 4.36.0, `0 sorry`,
    100% `#print axioms` audited)
- **AlienOS Proven Access (AlienFS & Flash Journal `AOSEJ2`):**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`OsAccessExtracted`, `OsAccessSafety`, `OsAccessObligations`, `AlienOsAccessCert`, `OsFsFlashJournalSafety`)
  - **Files:** 5
  - **Public Theorems:** 185
  - **Total Theorems:** 195
  - **Make Target / Notes:** `make verify-alienfs` and `make test-alienfs-hw-storage-release` (also run by
    `make verify`; includes [`OsFsFlashJournalSafety.lean`](../bench/verify/os/OsFsFlashJournalSafety.lean)
    `EJ1..EJ8` abstract `AOSEJ2` v2.6 restart-closure, 4-segment floor, recovery-gated `E1`/`E2`,
    torn-pressure, two-phase `AOSW1` promotion/genesis disjointness, and physical wipe non-forgery;
    see [AlienFS & Proven Access](designs/os/alien-fs-proven-access-design.md) and
    [AlienFS Hardware Storage](designs/os/alien-fs-hw-storage-design.md))
- **AlienOS Boot, Packages & Keystore:**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`OsBootAccessExtracted`, `OsBootAccessSafety`, `OsBootAccessObligations`, `AlienOsBootCert`, `OsBootSmExtracted`, `OsBootCtlSafety`, `OsBootCommitSafety`, `OsKeystoreSafety`, `OsInitSafety`, `OsBootM5SmExtracted`, `OsBootM5Safety`)
  - **Files:** 11
  - **Public Theorems:** 616
  - **Total Theorems:** 632
  - **Make Target / Notes:** `make verify-alienboot` (also run by `make verify`; `B0..B22`, 161 Appendix D
    witnesses and 10 supplementary witnesses, Appendix C pin certificate, stateful v1
    [`lib/os/boot_sm.aln`](../lib/os/boot_sm.aln) extraction with 68 public theorems across
    `OsBootCtlSafety` (19), `OsBootCommitSafety` (17), `OsKeystoreSafety` (17), and `OsInitSafety` (15),
    plus post-v1 [`lib/os/boot_m5_sm.aln`](../lib/os/boot_m5_sm.aln) extraction with 47 public
    universal/multi-step inductive & boxed-agreement theorems in `OsBootM5Safety` covering `AOSHF-AGG1`,
    Display Lock Fence, `T-RESERVE`/`AOSPR1`/2-phase uninstall, and `AOSPV2` rollover; see
    [AlienOS Boot, Packages & Keystore](designs/os/alien-os-boot-pkg-keystore-design.md) and
    [Post-v1 Amendments](designs/os/alien-os-boot-pkg-postv1-design.md))
- **AlienOS HW-HAL Proven Device Access:**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`OsDevAccessExtracted`, `OsDevAccessSafety`, `OsDevAccessObligations`, `AlienOsDevCert`)
  - **Files:** 4
  - **Public Theorems:** 233
  - **Total Theorems:** 233
  - **Make Target / Notes:** `make verify-alienhal` (also run by `make verify`; see [AlienOS Hardware HAL](designs/os/alien-os-hw-hal-design.md))
- **AlienOS Desktop Decision Kernel, Wrapper, Protocol, Media, Compositor, Session, V2 Shell & End-to-End State Machines:**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`OsUiAccessExtracted`, `OsUiAccessSafety`, `OsUiAccessObligations`, `AlienOsDesktopCert`, `OsUiHwSmExtracted`, `OsUiHwSmSafety`, `OsUiProtoSmExtracted`, `OsUiProtoSmSafety`, `OsUiMediaSmExtracted`, `OsUiMediaSmSafety`, `OsUiCompositorExtracted`, `OsUiCompositorSafety`, `OsUiSessionSmExtracted`, `OsUiSessionSmSafety`, `OsUiV2SmExtracted`, `OsUiV2SmSafety`, `AlienOsDesktopEndToEnd`)
  - **Files:** 17
  - **Public Theorems:** 573
  - **Total Theorems:** 750
  - **Make Target / Notes:** `make verify-os-ui` (also run by `make verify`; `U0..U16`, 34 Appendix D
    witnesses, the `AOSD1` certificate, 55 wrapper state-machine & multi-step inductive trace theorems
    across P3/P7/P6/Lock-Fence, 53 Section 3.3/4.2/7.7 protocol theorems covering UI transfer/custody
    scrubbing, seqlock slot-reuse, `(HAL + 7-lock)` DAG acyclicity, and `P8` `receipt-burn` single-use
    safety, 48 Section 8 media & indicator theorems proving indicator-before-capture,
    revocation-before-next-frame, and single-shot trusted shutter burn, 44 Section 5 compositor geometry
    theorems proving universal strip immunity, clip bounds, and hit-test/paint-order agreement, 55 pure
    session state-machine theorems covering boot nonce format and non-constant validation (randomness is a
    host-side requirement), sticky `framed_ro`, monotonic host clock, 2-step handoff, Root 6 overlay delay,
    and SAK teardown, 93 pure V2 shell state-machine theorems (`OsUiV2SmSafety`, `V2-T1..V2-T6`, 27 parallel
    witness mutations) composing WM 2.0 snap/fence/ingress, capability clipboard mode-0 noninterference &
    Root 10 provenance merge, Store `AOSA1`/`AOSPKG2` Boot Roots 13/14/15 refinement, and live camera/mic V1
    Root 15 sensor-power & bounded drain lifecycle, and 11 composed end-to-end `DesktopWorld` security
    theorems chaining Boot -> Unlock -> Focus -> Consent -> Media Indicator -> Strip Non-Interference -> SAK
    Teardown; see [AlienOS Desktop User Guide](os-desktop.md),
    [AlienOS Desktop Shell Specification](designs/os/alien-os-desktop-shell-design.md), and
    [AlienOS Desktop Shell V2 Design](designs/os/alien-os-desktop-v2-design.md))
- **AlienNet & Wireless Decision Kernels:**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`OsNetAccessExtracted`, `OsNetAccessSafety`, `OsNetAccessObligations`, `AlienOsNetCert`, `OsNetAccessBridge`, `OsNetTcpExtracted`, `OsNetTcpSafety`, `OsNetIpv6Extracted`, `OsNetIpv6Safety`, `OsNetTcpSrvExtracted`, `OsNetTcpSrvSafety`, `OsNetTlsNativeExtracted`, `OsNetTlsNativeSafety`, `OsNetQuicExtracted`, `OsNetQuicSafety`, `OsNetH3Extracted`, `OsNetH3Safety`, `OsNetBrowserTabExtracted`, `OsNetBrowserTabSafety`, `OsNetHardeningSafety`, `OsNetWlExtracted`, `OsNetWlSafety`, `OsNetWlObligations`, `OsNetWlSmSafety`, `AlienOsWlCert`, `OsNetWlV4Extracted`, `OsNetWlV4Safety`, `OsNetWlV4SmSafety`, `OsNetWlV4CompExtracted`, `OsNetWlV4CompSafety`, `extract/ExtractedOsNetFreestanding`, `OsNetFreestandingBridge`)
  - **Files:** 32
  - **Public Theorems:** 815
  - **Total Theorems:** 986
  - **Make Target / Notes:** `make verify-aliennet` (also run by `make verify`; see [AlienOS Networking & Proven Egress Specification](designs/os/alien-os-networking-design.md), [AlienOS Wireless Networking Specification](designs/os/alien-os-wireless-design.md), and [AlienOS Wireless Networking v4 Specification](designs/os/alien-os-wireless-v4-design.md)):
    - Covers `N1..N19` including `N17_prov_rule_matches_os_access` in `OsNetAccessBridge` (106 `N19` clause
      lemmas tied to `n19_clauses.txt`, per-root `N16` lemmas to `n16_domains.txt`), `NW1..NW19`, the
      `AOSN1` certificate, native TCP safety `NT1..NT8` (`OsNetTcpExtracted` + `OsNetTcpSafety`), dual-stack
      IPv6/NDP safety `V6_1..V6_6` (`OsNetIpv6Extracted` + `OsNetIpv6Safety`), native TCP server safety
      `NS1..NS8` (`OsNetTcpSrvExtracted` + `OsNetTcpSrvSafety`), native TLS 1.3 safety `TL1..TL8`
      (`OsNetTlsNativeExtracted` + `OsNetTlsNativeSafety`), QUIC v1 / HTTP/3 safety (`OsNetQuic*`,
      `OsNetH3*`), post-v3 hardening & pure codec proofs `NH1..NH18` (`OsNetHardeningSafety`: bounded
      `os.net_quic_reasm` sorted OOO interval-geometry reassembly & PTO clamp, RFC 7541 Appendix B Huffman
      Section 5.2 padding/max-out + RFC 9113 header/whole-entry FIFO dynamic-table guards, and TCP server 60
      s / 120 s idle expiry, backward-clock invalidation & two-stage capacity-triggered SYN-cookie
      rotation), freestanding Typed Alien-S scalar leaf equivalence `F1..F6`
      (`extract/ExtractedOsNetFreestanding` + `OsNetFreestandingBridge`), the 23-root Wireless v3 decision
      kernel `WL1..WL12` + 46 root witnesses + `AOSWL1` certificate (`OsNetWlExtracted`, `OsNetWlSafety`,
      `OsNetWlObligations`, `AlienOsWlCert`), 20 v3 wireless broker state-machine safety theorems
      `WSM1..WSM20` (`OsNetWlSmSafety`), the additive 13-root Wireless v4 decision kernel
      `WL4_S1..WL4_S13` + 4 v3 refinement proofs (`WL4_REF_R11/R12/R13/R15`) + 26 executable witnesses + 10
      v4 state-machine theorems `WSM4_1..WSM4_10` (`OsNetWlV4Extracted`, `OsNetWlV4Safety`,
      `OsNetWlV4SmSafety`), and 47 public / 55 total Wireless v4 OS-composition proofs
      (`OsNetWlV4CompExtracted`, `OsNetWlV4CompSafety`) covering all 6 `AOSW3` roots
      (`os.whole_wl_v4_access`), `os.vault_ble_bridge` monotonic `WlVaultGateLock` &
      `VLT-KIND-OS-BLE-BOND=12`, and `os.boot_wl_v4_policy` joint `AOSWL1` v2 + `AOSN1POL` v7 validation.
    - Includes 8 AlienNet killed mutation fixtures and 4 redundant-guard fixtures (each with a Lean equivalence lemma), plus 14 Wireless killed mutation fixtures verified natively and by Lean `decide` witnesses.
- **AlienOS Whole-OS Composed Proven Access (V1 `AOSW1`):**
  - **Directory / Files:** [`bench/verify/os/`](../bench/verify/os/) (`OsWholeSystemExtracted`, `OsWholeSystemSafety`, `OsWholeSystemObligations`, `AlienOsWholeSystemCert`)
  - **Files:** 4
  - **Public Theorems:** 271
  - **Total Theorems:** 271
  - **Make Target / Notes:** `make verify-os-whole-access` (also run by `make verify` and `make check`; `W1..W6` over Roots `1..20` (182 Safety theorems), 33 typed obligations (`Obl_inFix61_pin` plus 32 `Obl_W*`) with 6 `link_*` lemmas, and the `AOSW1`/`AOSW2` certificate for all five tiers (+10 V2 tier matrix theorems) emitted by [`tools/os_whole_audit.aln`](../tools/os_whole_audit.aln); see [Whole-OS Composed Proven Access](designs/os/alien-os-proven-access-composed-design.md))
- **AlienOS Whole-OS Composed Proven Access V2 (`AOSW2`):**
  - **Directory / Files:** [`bench/verify/whole_v2/`](../bench/verify/whole_v2/) (`OsWholeSystemSafetyV2`)
  - **Files:** 1
  - **Public Theorems:** 64
  - **Total Theorems:** 108
  - **Make Target / Notes:** `make verify-os-whole-access` (also run by `make verify` and `make check`; V2 `W5-V2` 26 `rfl` bridges, 6 named mask derivations, and `W7..W9` over Roots `21..33` composing frozen Wireless `os.net_wl_access` and AlienKey Vault `os.vault_access` with 0 B impact on `T0`/`T1`/`T1-Enc`/Stage-1; see [Whole-OS Composed Proven Access V2](designs/os/alien-os-whole-access-v2-design.md))
- **AlienOS Whole-OS Composed Proven Access V3 (`AOSW3`):**
  - **Directory / Files:** [`bench/verify/whole_v3/`](../bench/verify/whole_v3/) (`OsWholeSystemSafetyV3`)
  - **Files:** 1
  - **Public Theorems:** 87
  - **Total Theorems:** 126
  - **Make Target / Notes:** `make verify-os-whole-access` checks `W5-V3` bridges and `W10..W12` over Roots `34..44`, covering IPv6/TCP server policy, Vault V2, Desktop V2, and composed epoch coherence. See [Whole-OS Composed Proven Access V3](designs/os/alien-os-whole-access-v3-design.md).
- **AlienOS Whole-OS Composed Proven Access V4 (`AOSW4`):**
  - **Directory / Files:** [`bench/verify/whole_v4/`](../bench/verify/whole_v4/) (`OsWholeSystemV4Extracted`, `OsWholeSystemSafetyV4`)
  - **Files:** 2
  - **Public Theorems:** 50
  - **Total Theorems:** 62
  - **Make Target / Notes:** `make verify-os-whole-access` and `make test-os-capstone-aosw4` check 0-drift
    extraction of Roots `45..56` from [`lib/os/whole_v4_access.aln`](../lib/os/whole_v4_access.aln), 28
    `W5-V4` `rfl` peer bridges across 11 frozen peer extracts, 40-bit pairwise bit disjointness & 7-role
    mutual exclusion `W13a`, Display Lock Fence & Media Capture non-leakage `W13`, native TCP/TLS/QUIC/H3 &
    Wireless v4 IFC `W14`, Wave M5 super-root / PQ quorum / physical flash `SiliconQualAuth` command
    admission `W15`, and low-28 preservation / eligibility / sticky `framed_ro` / constructive witnesses
    `W16`. See [Whole-OS Composed Proven Access V4](designs/os/alien-os-whole-access-v4-design.md).
- **AlienOS Extracted Code & SMP:**
  - **Directory / Files:** [`bench/verify/os/extract/`](../bench/verify/os/extract/) (`ExtractedS1`, `S1RefinementProofs`, `ConcurrentSmpProofs`)
  - **Files:** 3
  - **Public Theorems:** 178
  - **Total Theorems:** 178
  - **Make Target / Notes:** `make verify-os-extract` (also run by `make verify`; see [AlienOS Extracted-Code & SMP Proofs](designs/os/alien-os-formal-extract.md))
- **Hardware Sensor Interlock FSM & Embedded Safety-Critical Reference Kit:**
  - **Directory / Files:** [`bench/verify/interlock/`](../bench/verify/interlock/) (`InterlockFsm`, `EmbeddedKitProofs`, `DspSignalExtracted`, `InterlockExtracted`, `Crc8FrameExtracted`, `PowerBudgetExtracted`)
  - **Files:** 6
  - **Public Theorems:** 24
  - **Total Theorems:** 69
  - **Make Target / Notes:** `make verify-interlock` (also run by `make verify`; Init-only capability interlock FSM + 288-entry transition-table parity & one-byte tamper gate, plus zero-drift `alien-lean` extracted proofs over all 4 modules in `examples/wasm_embedded/{dsp_signal,interlock_fsm,crc8_frame,power_budget}.aln`, audited via `bench/verify/run_verify.aln --verify-acr-file`)
- **Audio DSP (`audio_rt`) Shared Model, Kernels & Helpers:**
  - **Directory / Files:** [`bench/verify/audio_rt/`](../bench/verify/audio_rt/) (`AdspCertificates`, `AdspHelpers`, `AdspWave345`, `AdspPhase2`, `AdspPhase3`)
  - **Files:** 5
  - **Public Theorems:** 248
  - **Total Theorems:** 248
  - **Make Target / Notes:** `make verify-audio-rt` (also run by `make verify`; see [Audio DSP Design](designs/audio/alien-audio-dsp-design.md#64-lean-4-theorems), [Extended Architecture Design](designs/audio/alien-audio-dsp-phase2-design.md), and [Neural, Opus & Plugin Architecture Design](designs/audio/alien-audio-dsp-phase3-design.md)):
    - [`AdspCertificates.lean`](../bench/verify/audio_rt/AdspCertificates.lean) (**151** Init-only theorems) is generated by [`audio_rt.cert`](../lib/audio_rt/cert.aln) and [`audio_rt.cert_emit`](../lib/audio_rt/cert_emit.aln) from `AdspModel.lean.in` and six certified DSP kernels (`adsp_w1_gain_mix`, `adsp_w1_biquad8`, `adsp_w2_svf16`, `adsp_w1_delay`, `adsp_w3_synth64`, `adsp_w6_comp_lim`), with `AdspContract.txt` freezing the 133 shared-model theorems.
    - [`AdspHelpers.lean`](../bench/verify/audio_rt/AdspHelpers.lean) (**16** theorems importing `AlienPrelude`, including `voice_alloc_unique`, `voice_alloc_bounded`, and `voice_alloc_steals_oldest`, frozen by `AdspHelpersContract.txt`) proves properties over extracted [`audio_rt.voice_alloc`](../lib/audio_rt/voice_alloc.aln) with byte-exact freshness checks.
    - [`AdspWave345.lean`](../bench/verify/audio_rt/AdspWave345.lean) (**27** Init-only theorems, frozen by
      `AdspWave345Contract.txt`) proves AArch64 linear-scan bitmask register/spill disjointness and
      architectural range safety (`a64_regalloc`), mixed-radix FFT butterfly bounds/distinctness, W4
      transposed FDL/H bounds, 48 kHz 3-band polyphase DCT `ext[1+sh]` alignment, Freeverb cursor wrap
      bounds, operational SPSC FIFO u32-wrapping push/pop trace invariants and power-of-two bitmask
      equivalence, operational full-duplex callback frame conservation and bounded xrun drain loop
      termination, and W9 AEC rotating tail-partition projection + bounded double-talk/divergence counter
      transitions.
    - [`AdspPhase2.lean`](../bench/verify/audio_rt/AdspPhase2.lean) (**23** Init-only theorems, frozen by
      `AdspPhase2Contract.txt`) proves `SFor` interchange iteration conservation and disjoint strided
      `KState` indexing, x86-64 XMM local bounds (`xmm4..13`), 16-byte stack frame alignment (`<= 4096`),
      CPUID/XCR0 ISA gate soundness, and canonical `MXCSR = 0x1F80`, RNN-VAD 480-pt mixed-radix FFT
      (`2*16*3*5`) / 201-entry Tansig LUT clamp / 4-wide Dense & GRU tile bounds / 8-frame cepstral ring &
      silence-reset transitions, Binaural HRTF `M*P*528` atlas bounds, phase-vocoder `fftshift` involution,
      4-hop reversible `0..1024` unity handoff trace invariant, deterministic ROI peak tie-breaking, and
      3-band LR4 multiband compressor 32-frame latency equality.
    - [`AdspPhase3.lean`](../bench/verify/audio_rt/AdspPhase3.lean) (**31** Init-only theorems, frozen by
      `AdspPhase3Contract.txt`) proves 4x `int8` `KConst` packing/unpacking and exact IEEE-754 binary32
      dyadic representability of `w * 2^-8`, 480-pt `4*4*2*3*5` complex + 960-pt real FFT bounds, 22-band
      ERB accumulation and 12 packed neural tensor slices, RFC 6716 Opus TOC packet/duration ceilings,
      range-coder renorm termination and `libopus`-matched write/`ec_enc_done` safety, 22 CELT `eBands`
      bounds, RFC 7845 Ogg page/continuation/granule `-1` safety, Win64 stack frame disjointness (`< 4096`
      guard page) and exact `120 B`/`130 B` prologue & unwind slot bounds, CLAP/AUv3 chunk partitioning,
      `ADSP_OK`-conditioned `pending_note_off_mask` drain, 64-slot dirty mask decoupling and overflow-free
      timestamp clamping, wavetable/granular index wrap, inductive ZDF ladder `[-4, 4]` state box and
      `F'(u) >= 1`, 31-tap Kaiser half-band FIR symmetry/unity/`15`-frame latency/DC pole, shimmer Hann
      convex + `|fb_out| <= 0.92` bounds, MIDI 2.0 piecewise normalization, translation-stamped MPE
      generation-steal stale-release safety, plus 4-phase AVX2/NEON xcorr bounds, A64 Mach-O
      `LC_BUILD_VERSION` minos encoding, and dual-slot hot-swap crossfade conservation.
- **On-Device Mobile AI (`ml_mobile`) Proofs & Extracted Contracts:**
  - **Directory / Files:** [`bench/verify/ml_mobile/`](../bench/verify/ml_mobile/)
    (`MlMobile{Quant,Layout}TypedExtracted`, `MlMobile{Plan,Vision}Contracts` and the four `MlMobile*Proofs` files)
  - **Files:** 8
  - **Public Theorems:** 97
  - **Total Theorems:** 144
  - **Make Target / Notes:** `make verify-ml-mobile` (also run by `make verify` and `make check`; see [Alien-ML Mobile Design](designs/ml/alien-ml-mobile-design.md#101-proofs)):
    - 18 generated specifications and two representation bridges from
      `bench/verify/ml_mobile/verify_{quant,layout,plan,vision}.aln`, including B35 `encoder_kv_index_bound` for
      Whisper `ENCODER_KV`. The [extraction check](../bench/verify/ml_mobile/check-ml-mobile-extraction.aln)
      verifies byte-exact freshness without `lean`, importing `AlienPrelude` and `AlienTypedPrelude`
      via `--typed --import-prelude`.
    - Quantization and layout proofs use the paired extracted `Int` and `Bool` definitions. The gate replays
      identical operands in the `Int` and `Int64` views and checks native tensor and pool boundaries.
      Differential agreement applies to the tested inputs, not all emitted instructions.
    - The 77 companion theorems include 44 in the two `extracted` files and 33 in the `pinned-model`
      plan and vision files. The total also includes 47 private helpers. All four proof files retain
      `.pins` manifests. Live `lib/ml_mobile/` differential vectors are verified by
      [`check-ml-mobile-vectors.aln`](../bench/verify/ml_mobile/check-ml-mobile-vectors.aln).
      The [native bounds replay](../bench/verify/ml_mobile/native_bounds.aln) compares two layers of
      FP16 key and value writes through the last position, including untouched rows and a trailing sentinel.
      It also cross-compiles the I8MM and DotProd tiers and checks the Plan stack theorem on the resulting
      conservative frame sizes. Without Clang or `ld.lld`, local runs report these checks as skipped.
      `MLM_REQUIRE_NATIVE=1` and the `lean-verify` job make both checks mandatory. The scratch comparison
      calls the [production planner](../lib/ml_mobile/ampk_plan_ops_check.aln) even without LLVM.
      Vision covers resize tap and byte bounds, signed Q22 rounding before storage, two-segment ring
      indexing, patch gathering, pool strides and tails, and RGB, planar and L2 buffer indices. These
      are integer contract proofs, not proofs of floating-point accuracy or native code equivalence.
      On AArch64 and Wasm SIMD, rows of at least 4 bytes use C `vi_vrow4_simd` in
      [`ampk_ops_vision.c`](../ext/ml_mobile/ampk_ops_vision.c), outside the `ampk_vis_e10_vrow` ring proof.
      The [native replay](../bench/verify/ml_mobile/vision_replay.aln) compares selected Linux x86-64
      outputs with evaluated Lean contracts. A separate instrumented run counts SIMD iterations for
      seven and eight channels because scalar fallback produces the same pool values.
      Coverage also includes block quantization bounds (Q8_0, Q4_0, Q4_K, Q6_K, A8 group sum &
      clamp bounds, `smmla` 4-step lane bounds,
      zero-`c32` Q6_K `bsum16 * 32` algebraic equivalence and superblock non-overflow, WebAssembly SIMD128
      `i32x4.dot_i16x8_s` exactness, Q4_K/Q6_K vectorized lane-accumulation linearity, branchless 3x`uint32`
      Q4_K scale-unpack equivalence, `K_TILE=32` parity and even/odd split-sum exactness, and WebAssembly
      relaxed-SIMD `relaxed_dot_correction` / 7-bit domain / XOR-0x88 involution), layouts 0..3 size
      formulas, interleaving bijection/extent, A8_256 16-byte `bsum` slice disjointness and little-endian
      signed-16-bit byte-pair round-trip (`a8_256_bsum_slice_disjoint_and_inbounds`,
      `le16_u8_pair_reinterpret_exact`), batched row-group output injectivity/chunk cover/Layout-0+3 weight
      bounds, static 1..64-thread row-group partition cover, 16 KiB-aligned Metal no-copy weight-span
      uniqueness and offset cover (`span_cover`, B20), buffer/interval non-aliasing, latest-writer init
      coverage, view/tensor bounds across layouts 0..3, tokenizer whitespace progress and last-break
      bounds (a Tier B-DIFF claim replayed on 30 byte cuts by `test_plan.aln --full`), attention
      tile cover, 1D/2D op-ordered role write completeness, non-vacuous STEP prefill/append row
      equivalence, CONV1D `<= 2048`-channel scratch
      overflow freedom, static threadpool `slice_for` disjoint-complete partition, 4-token prefill tiling
      bounds, acyclic I8MM call-DAG (including external DotProd fallbacks) mutual exclusion and `<= 8,192 B`
      call-chain stack ceiling (`i8mm_dag_core_and_dotprod_exclusive`, `i8mm_dag_call_chain_stack_bound`),
      saturating `matmul_probe_sp` monotonicity, and masked single-pass greedy argmax optimality/tiebreak,
      masked finiteness rejection, and 4-wide block-vs-scalar argmax equivalence
      (`greedy_chunk4_equiv_scalar`), pinned by kernel-elaborated SHA-256 obligation closures in
      `theorems.txt` via [`check_manifest.aln`](../bench/verify/ml_mobile/check_manifest.aln).
- **AlienPrivacy:**
  - **Directory / Files:** [`bench/verify/privacy/`](../bench/verify/privacy/) (`AlienPicPrivacyCert`, `PrivacyPolicyExtracted`, `PrivacySafety`)
  - **Files:** 3
  - **Public Theorems:** 73
  - **Total Theorems:** 99
  - **Make Target / Notes:** `make verify-mvc` (also run by `make verify`; imports `AlienPrelude.lean`; see [Verified Privacy Guide](privacy.md))
- **AlienGames:**
  - **Directory / Files:** [`bench/verify/game/`](../bench/verify/game/) (`GameExtracted`, `GameProofs`)
  - **Files:** 2
  - **Public Theorems:** 140
  - **Total Theorems:** 145
  - **Make Target / Notes:** `make verify-game` (fresh `alien-lean` extraction check over 21 pure modules
    `lib/game/{core_step,agin_frame,agdl_frame,agst_frame,agmp_guard,rollback,math3d_guard,net_frame_guard,audio_guard,cam3d_guard,lockstep_guard,agmp_v2_guard,depth3d_guard,metal_depth_guard,remote_agmp_guard,studio_replay_guard,wasm_iv32_guard,wasm_frame_elision_guard,android_jni_guard,wasm_f64x2_guard,ptw_ipa_guard}.aln` +
    140 Init-only theorems covering G-P1..G-P20, where G-P19 and G-P20 are standalone extracted guard-kernel
    specification proofs modeling the f64x2 u32/tlim/bitmask bounds and PTW
    tag/subtag/sandbox/writability/RO-leaf/lpres/widening predicates; pointer-disjointness aliasing is
    checked in `src/xa_comp_rec*.aln` and verified by `xa-air-opt-selftest` +
    [`test_games_v10_wasm_simd.aln`](../tests/game/test_games_v10_wasm_simd.aln) (+
    [`desktop_e2e_shim.mjs`](../tests/web/desktop_e2e_shim.mjs)); see
    [AlienGames Design](designs/games/alien-games-design.md))
- **AlienKey Credential Vault & Blind Agent Auth:**
  - **Directory / Files:** [`bench/verify/vault/`](../bench/verify/vault/) (`OsVaultExtracted`, `OsVaultLockDag`, `AlienOsVaultCert`, `OsVaultSafety`, `OsVaultObligations`, `OsVaultSmExtracted`, `OsVaultStateSafety`, `OsVaultV2Extracted`, `OsVaultV2Safety`, `OsVaultV2SmExtracted`, `OsVaultV2StateSafety`, `OsVaultPqExtracted`, `OsVaultPqSafety`)
  - **Files:** 15
  - **Public Theorems:** 184
  - **Total Theorems:** 229
  - **Make Target / Notes:** `make verify-alienvault` (also run by `make verify` and `make check`;
    byte-exact `alien-lean` extraction of all 18 v1 roots of
    [`lib/os/vault_access.aln`](../lib/os/vault_access.aln), stateful
    [`lib/os/vault_sm.aln`](../lib/os/vault_sm.aln), 11 v2 roots of
    [`lib/os/vault_v2_access.aln`](../lib/os/vault_v2_access.aln), stateful
    [`lib/os/vault_v2_sm.aln`](../lib/os/vault_v2_sm.aln), and 7 PQ hybrid roots `PQ-0..PQ-6` of
    [`lib/os/vault_pq_access.aln`](../lib/os/vault_pq_access.aln), universal `V1..V20`, multi-step inductive
    `S1..S6`, v2 `V2_1..V2_17`, multi-step inductive `VS1..VS8`, PQ hybrid `PQ1..PQ11` incl. constructive
    finite-set quorum intersection & chain-wide vote-linearization unique finality, strict lock DAG
    acyclicity, 60 executable witnesses, 70+ mutants, byte-mutation fuzz suite, and 5 pinned `AOSVP1` policy
    digests; see [AlienKey Vault Design](designs/os/alien-os-vault-design.md),
    [AlienKey v2 Amendment](designs/os/alien-os-vault-v2-design.md), and
    [AlienKey v2.1 PQ Hybrid Amendment](designs/os/alien-os-vault-v2-pq-design.md))
- **AlienTouch (Extracted):**
  - **Directory / Files:** [`bench/verify/touch/`](../bench/verify/touch/) (`TouchExtracted`, `TouchExtractedProof`)
  - **Files:** 2
  - **Public Theorems:** 63
  - **Total Theorems:** 111
  - **Make Target / Notes:** `make verify-touch` (fresh `alien-lean` extraction check over AlienTouch guards)
- **AlienPic Playground:**
  - **Directory / Files:** [`bench/verify/playground/`](../bench/verify/playground/) (`PlaygroundGuardProofs`)
  - **Files:** 1
  - **Public Theorems:** 34
  - **Total Theorems:** 35
  - **Make Target / Notes:** Init-only Lean 4.36.0 proofs covering AlienDW `wh_guard` abstract model bounds
    (`<= 512` AST nodes, rows, cols, no-Cartesian joins with `<= 4,096` dim rows &
    `sr.rows * rightRowBytes <= 16 MiB`, CTEs, all-window quadratic caps), AlienOS Wasm32 host fail-closed
    trap recovery (`opRevokedObjs` & `opRevokedSlots` preservation) vs explicit operator reboot (sticky
    `framed_ro` trace monotonicity, `bootId` monotonicity, terminal `faulted` state), Wasm32 linear-memory
    no-wrap/disjointness/resize-cap arithmetic, exact-byte `ffi-state` cache soundness & non-poisoning,
    `HashStr2` 2-string NULL-isolation injectivity, `PlanFilter` cardinality preservation, `fe_sexpr` depth
    bounds, fused Star-Join packed slot disjointness & bounds, lazy `ChunkStrDict` load-factor safety, flat
    `f32-vec` AD row-major injectivity, and custom-section strip preservation (see
    [AlienPic Playground Design](designs/touch/alienpic-playground-design.md) and
    [AlienOS Playground Design](designs/os/alien-os-playground-design.md))
- **Typed Alien-S (Direct Extracted Leaves & Dual-Body Hardware-Leaf Contract):**
  - **Directory / Files:** [`bench/verify/alien_s/`](../bench/verify/alien_s/) (`AlienSModel`, `ExtractedA64Hal`, `A64HalRefinementProofs`, `ExtractedRuntimeLeaves`, `RuntimeLeavesProofs`, `DualBodyLeafContract`, `ExtractedIsrAtomics`, `IsrAtomicsProofs`, `ExtractedAlienFsS2`, `AlienFsS2Proofs`)
  - **Files:** 10
  - **Public Theorems:** 176
  - **Total Theorems:** 350
  - **Make Target / Notes:** `make verify-alien-s-extract` (also run by `make verify`; plus
    `make verify-hw-leaves` for cross-pillar A/B parity); byte-exact
    `build/alien-lean --alien-s ... --check` freshness across 5 generated files, Init-only Lean 4.36.0
    `AlienSModel` prelude including universal `sPopcntSwar_eq_sPopcnt`, exact MMIO/sysreg/stride-walk trace
    proofs over all 13 extracted AArch64 HAL leaves, 16 proofs over 5 extracted `(attrs isr)` atomic
    spinlock/counter leaves, 40 safety & functional proofs over all 7 extracted AlienFS S2 data-plane leaves
    including exhaustive 256/256 Castagnoli inner-loop refinement, RFC 3720 `0xE3069283` check value,
    AOSLOG1 framing/tamper/PAD rejection, `INT64_MIN` non-mutation, 12 B FNV-1a read, and 32 B CID snapshot
    pin, full SWAR + scalar-tail functional correctness proofs over all 4 extracted standalone portable
    runtime leaves `rt_w1d_eq_bytes_raw` (portable/AArch64; x86-64 uses hand-assembled SSE2),
    `rt_w1d_cmp_bytes`, `rt_w1d_find_byte_raw`, and `rt_w1n_scan_dec_exp` (`<= 10^15 + 9`), and 20 universal
    dual-body / multi-tier / bounded-error / rejection-parity hardware-leaf refinement theorems in
    `DualBodyLeafContract`, with 176/176 `#print axioms` and SHA-256 statement pins; see
    [Typed Alien-S](alien-s.md) and [Dual-Body Verified Hardware Leaves](verified-hardware-leaves.md)
- **Zstandard RFC 8878 (Extracted + Operational Models):**
  - **Directory / Files:** [`bench/verify/zstd/`](../bench/verify/zstd/) (`ZstdFseExtracted`, `ZstdFrameExtracted`, `ZstdFseHuffProof`, `ZstdSeqFrameProof`)
  - **Files:** 4
  - **Public Theorems:** 106
  - **Total Theorems:** 170
  - **Make Target / Notes:** `make verify-zstd` (also run by `make verify` and `make check`; pins exact Lean
    4.36.0 and runs Init-only proofs over all 45 live byte-identical `alien-lean`-extracted production
    functions from [`lib/zstd_fse.aln`](../lib/zstd_fse.aln), [`lib/zstd_huff.aln`](../lib/zstd_huff.aln),
    [`lib/zstd.aln`](../lib/zstd.aln), and [`lib/zstd_seq.aln`](../lib/zstd_seq.aln) --
    `fse-symbol/width/base`, `valid-fse-kind?`, `max-log-for-kind`, `fse-spread-step`, `literal-code`,
    `match-code`, `pack-len-entry`, `pack-off-entry`, `decorate-entry`, `pack-len-1280`, `pack-off-1280`,
    `decorate-entry-1280`, `len-code-1280-vec`, `default-lut-1280-vec`, `default-raw-vec`, `step-to`,
    `bits-at`, `fse-wbt-off-fn`, `fse-hi-stamp-sentinel`, `fse-hi-clear`, `fse-hi-test-sentinel`,
    `fse-prob-nb-fn`, `pack-tab3-word`, `huff-gap-valid?`, `quad4-x1-nb`, `quad4-x2-no0-fn`,
    `u8-x2-lim16-fn`, `window-size`, `skip-frame-in`, `after-block`, `block-max-for-frame`,
    `validate-block-header`, `validate-frame-params`, `clamp-hint`, `seq-err`, `block-limit`,
    `resolve-offset-rep/dist`, `next-repeat-c/d`, `charge-work-ok?`, `next-u8-cap`, `can-enter-leaf?`, every
    one directly proved and backed by single-source production calls or shared production macros across
    RLE/predefined/compressed FSE and streaming/budgeted APIs -- plus explicitly scoped operational Lean
    models for FSE state-transition bounds, canonical Huffman rank disjointness, pre-biased `ap57` cursor /
    live pre-shift `((w ||| 1) <<< sh)` sentinel + `(ap57 ||| 7) - (sh + c) = ap57 - c` recovery /
    `pack-tab3-word` 32-bit `tab3` packing & 5-lookup lane-disjointness (`no0`, `lim16`) / `wbt` rodata
    bijection & bit-39 sentinel disjointness / `normalized-fast-sc` 2-step zero-run bit budget,
    bytewise/chunk-doubling/RLE-broadcast/`dist==3` 20B-tiling match-copy equivalence, pre-biased `bit57`
    sequence refill bounds, packed `err = 5` continuation roundtrip, and `seq-u8-leaf` 256-byte slack /
    128-byte literal / 64-byte dict-match / 40-byte trailer disjointness; frozen statement contracts in
    `ZstdFseHuffContract.txt` & `ZstdSeqFrameContract.txt`, 100% `#print axioms`-audited, and 19/19
    target-pinned real-production `.aln` mutant rejections via
    [`test-zstd-mutants.aln`](../bench/verify/zstd/test-zstd-mutants.aln))
- **AlienFSM Constrained Decoding & Speculative Tree Verifier:**
  - **Directory / Files:** [`bench/verify/fsm/`](../bench/verify/fsm/) (`AlienFSM/Spec`, `AlienFSM/Bitmask`, `AlienFSM/RollbackSpeculative`, `AlienFSM/Audit`)
  - **Files:** 4
  - **Public Theorems:** 35
  - **Total Theorems:** 44
  - **Make Target / Notes:** `make verify-fsm` (also run by `make verify` and `make check`; calls
    `bench/verify/fsm/verify_lean.aln`, Init-only Lean 4.36.0 proofs over the unified byte-level DPDA,
    `O(1)` `stack_eof_ok` EOF closure, `maxDepth + pMax + 1` per-byte fuel sufficiency, 8-state RFC 3629
    UTF-8 byte DFA soundness/completeness/split-token composition, packed 64-bit bitmask indexing,
    `VocabTrie` bulk self-loop certificates, two-tier adaptive bitmask soundness/completeness,
    collision-free failure-inclusive Delta Cache equivalence, `low_water_sp` UndoJournal exact rollback and
    zero mutation on rejected tokens, and speculative draft-tree pruning, post-token bitmask, and dry-run
    atomic path commit equivalence; `0 sorry`, `0` custom axioms, `0 native_decide`; see
    [AlienFSM](ml-fsm.md))
- **OpenTelemetry Core & Runtime Ring Model (W3C Context, Sampler, Wire & Ring Safety):**
  - **Directory / Files:** [`bench/verify/otel/`](../bench/verify/otel/) (`OtelContextProofs`, `OtelSamplerProofs`, `OtelProtoProofs`, `OtelRingModel`)
  - **Files:** 4
  - **Public Theorems:** 214
  - **Total Theorems:** 248
  - **Make Target / Notes:** `make verify-otel` (also run by `make verify` and `make check`; Init-only Lean
    4.37.1 proofs covering W3C Trace Context Level 1 `traceparent` 8-bit `trace_flags` preservation, Section
    3.3 malformed `tracestate` drop while preserving valid `traceparent`, byte-level W3C Baggage &
    `tracestate` parser bounds/injection rejection, exact 50-bit split-limb `TraceIdRatioBased` threshold
    bounds & monotonicity, 64-bit `rt_otel_sampler_word` round-trip and all-5-kind dispatch,
    subtraction-guarded `TailBuffer` new/existing-trace admission and keyed eviction invariants, 80-byte
    `OTEL_RAW_V1` header/flag/zero-`parent_span_id` rules, TLV count parity & combined 128-attr cap, bare
    event/link attr caps, recursive `val_tag` depth/node/size bounds, 10-byte 64-bit varint rejection, OTLP
    Protobuf framing, plus `OtelRingModel` operational proofs for 64-bit wraparound slot + two-segment byte
    rings, concurrent slot-first 4-step admission & `UNMAP_RETRY` quota conservation, wait-free Dekker
    ready-byte wakeup with `p <= 1` stale-slot guard & 128-record / 2 MiB caps, non-transferable
    non-wrapping `rt_otel_drain_state` & scoped `(otel-with-sync-op)` recovery, crash-to-restart 3-step
    `rt_otel_purge_all_shards()` & immutable `rt_otel_proc_outcomes[64]`, `(cap.gen, provider_epoch)`-bound
    flush fences (`S14-3`), per-field consumer seqlock & acquire-`RETIRED`-then-reload-`tail`, and 3-path
    `active_spans` discharge with hole-free `real_depth = min(old, target)` LIFO unwind across
    `0..8..64..1024`; `0 sorry`, 214/214 `#print axioms` audited; see
    [OpenTelemetry Design](designs/web/alien-otel-design.md))
- **AlienTouch Kit Extracted Safety Proofs (`touch_kit.kernel`):**
  - **Directory / Files:** [`bench/verify/touch_kit/`](../bench/verify/touch_kit/) (`TouchKitExtracted`, `TouchKitExtractedProof`)
  - **Files:** 2
  - **Public Theorems:** 41
  - **Total Theorems:** 120
  - **Make Target / Notes:** `make verify-touch-kit` (invoked by `make verify-touch` and `make verify-domains`; Init-only Lean 4 proofs directly over 18 mechanically `alien-lean`-extracted production roots from [`lib/touch_kit/kernel.aln`](../lib/touch_kit/kernel.aln) and [`lib/touch/proto_ids.aln`](../lib/touch/proto_ids.aln) covering `TK-SCROLL-1..8` single-consumer collapsing header conservation/bounds/exclusivity including `AM_I_MOB_MIN` and `2^40`, `TK-NAV-1..6` unified `PresentStack` z-order/depth/deep-link overflow safety, `TK-CAP-1..3` cooperative `KitCapSet` monotonicity, and `TK-CTRL-1..5` nearest-tick slider optimality, `tk_ctrl_3_wcag_contrast_exact_formula` certifying all 256 sRGB LUT entries in Init-only Lean 4 via exact integer arithmetic [`c <= 10` linear `6425*c/323`, `c >= 11` 5th/12th-power integer inequality `((40*c+561)/10761)^(12/5)`] using pure kernel `decide` with zero reals and zero `Lean.ofReduceBool`, proving non-vacuousness via discrete IVT, and discharging the `±1.5 Q16` luminance premise inside the public contract to prove `< 4 Q8` contrast error directly from the exact WCAG 2.1 transfer function, virtual grid counts, and one-shot pagination terminal consumption; frozen statement contract `TouchKitExtractedContract.txt`, `0 sorry`, `0 axiom`, 22/22 `#print axioms` audited; see [AlienTouch Kit Guide](touch-kit.md))
- **AlienTrain-GPU Static Arena, LoRA/GRPO & Planner Parity (`bench/verify/train/`):**
  - **Directory / Files:** [`bench/verify/train/`](../bench/verify/train/) (`TrainArenaProofs`, `TrainLoraGrpoProofs`, `diff_planner_check`)
  - **Files:** 3
  - **Public Theorems:** 77
  - **Total Theorems:** 77
  - **Make Target / Notes:** `make verify-train` (also run by `make verify`; calls
    `run_verify.aln --verify-acr-file` on all 3 files plus `bench/verify/train/verify_lean.aln`, proving
    256-byte static slab alignment, non-overlapping disjointness, exact admission-bound soundness, LoRA/GRPO
    token-count & clipping bounds, optional Hopper FP8 4-region static slab extension soundness, and
    byte-exact `rfl` parity of all 13 BF16 and 17 FP8 top-level `(off, sz)` regions across `W1_1B_none`,
    `W1_1B_full`, `W2_3B_full`, `W3_8B_lora`, `W4_8B_grpo`, and boundary shapes; `0 sorry`,
    `0 native_decide`, `#print axioms` audited; see
    [AlienTrain-GPU Design](designs/ml/alien-train-gpu-design.md))
- **Checked Codec Token Emitter & Validator (Heuristic-vs-Checked Proof Split):**
  - **Directory / Files:** [`bench/verify/codec/`](../bench/verify/codec/) (`CodecEmitExtracted`, `CodecEmitProof`)
  - **Files:** 2
  - **Public Theorems:** 21
  - **Total Theorems:** 51
  - **Make Target / Notes:** `make verify-codec` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 22 roots from
    [`lib/codec_emit.aln`](../lib/codec_emit.aln) via
    [`check-lean-extraction.aln --suite codec`](../bench/verify/check-lean-extraction.aln), Init-only Lean 4.36.0
    proofs covering exact LZ4 block wire-byte round-trip (`lz4_wire_roundtrip_exact`), standalone
    multi-token exact size & 67,107,129-byte bound (`extracted_lz4_size_exact_and_bounded`), periodic
    overlapping match equivalence, extension-byte continuation non-zero lemma, 61-bit fixnum no-wrap
    (`aval_check_lit_span_no_wrap`), independent RFC 8878 Section 3.1.1.5 distance & atomic Zstd
    `ZstdSeqStep` repeat-offset and block-cap bounds (`extracted_zstd_resolve_dist_rfc8878`,
    `extracted_zstd_atomic_step_rfc8878`), and bad-token rejection (`extracted_bad_tokens_rejected`), 100%
    `#print axioms`-audited, plus Gate 8a `-O1`/`-O2 --strict-types` adversarial fuzzing, 64 KiB/1 MiB/8 MiB
    linear O(N) zero-copy affine `!u8-vec` literal-only & match-plan GC allocation verification, and 15/15
    constructively refuted non-equivalent semantic mutant kills `M1..M15` plus runtime dual-oracle `M4`
    wraparound check via [`test-codec-mutants.aln`](../bench/verify/codec/test-codec-mutants.aln);
    inspired by the heuristic-planner vs verified-emitter architecture of `anthropics/rattle`;
    see
    [Vector Tails, Alias-Guarded Promotion & Checked Codec Emitters](designs/compiler/alien-vec-tails-alias-design.md))
- **Translation Validation (`--verify-compile`, [`bench/verify/tv/`](../bench/verify/tv/)):**
  - **Directory / Files:** [`bench/verify/tv/`](../bench/verify/tv/) (`TvSemantics`, `TvStage1`, `TvStage2`, `TvWasmDecode`, `TvStage3Wasm`, `TvElfObj`, `TvCompose`, `TvMutantsNeg`)
  - **Files:** 8
  - **Public Theorems:** 179
  - **Total Theorems:** 501
  - **Make Target / Notes:** `make verify-tv` (also run by `make verify` and `make check`; Init-only Lean
    4.36.0 unconditional cutpoint `SymTree` soundness kernel for per-compile `--verify-compile` Translation
    Validation across AIR-H -> AIR-L -> x86-64/AArch64 MIR (including wide-arity `tcParamCount` TC extra-arg
    parameter loads `.loadTcParam` / `.clearTcArgc`), AIR-L -> exact Wasm32 `ByteTree` with full
    linear-time operand-stack type validation, `i64.{clz,ctz,popcnt}`, strict O(|tree|)
    `foldPureBranchTreeWasm` via pure O(1) constructor-swap `normCondPol`/`normSelectPol`, cached
    once-per-module `init`/`reset`/`restore` helper verification (`collectVerifiedFnsBy`), guard- and
    width-limit-bound `checkSyncMemlimFn` + protected `gMemlim2`/`gMemlim4`/`gMemlim16` in
    `checkResetStateFn`/`checkRestoreStateFn`, and `--wasm-compact` outlined tag-mask helper proofs, Section
    6 global binding (incl. `gMemlim2`/`gMemlim4`/`gMemlim16`), verified stub/wrapper/helper bytecode
    including `rt_wasm_exp_init_cold` and inlined `--wasm-no-eh` leaves, mode-pinned
    `alien_last_error`/`alien_exit_code`, native `--lib --out-obj` ELF64 `ET_REL` C-ABI `.o` cryptographic
    commitment (`TvElfObj` with strict O(B) build / O(|q|) lookup bitwise UTF-8 `StrTrie` + AIR/MIR
    arity-bound & manifest-pinned `ExportAbiSig` / `requireFullExportSigs` emitted in `--lib --out-obj`
    certs + `ObjProfile.freestandingLeaf`/`STV_HIDDEN` Lean library policy + `MirRefinesAirH_ElfCommitted` /
    `source_to_mir_elf_committed_sound`) with 43-file TCB-owned x86-64/AArch64 binary binders
    (`tv_elf_obj_{bind,arch,abi,a64_abi}.aln`), typed-vector `h.check`/`h.is` subtags, `l.clz`,
    hardware-exact x86-64 sign-flag `sfSet`/`sfClr`, O(n) multi-branch `cond` folding, and 34
    universal/boundary/ABI/visibility/guard/TC-param mutant impossibility proofs; `0 sorry`, `0
    native_decide`, 179/179 `#print axioms` audited; see [Translation Validation](translation-validation.md)
    and [Translation Validation Design](designs/compiler/alien-tv-design.md))
- **Alien TV Stage-3 x86-64 Subset Semantics, Packed ELF64 Bridge & Rideau-Leroy / CFG Validators (`bench/verify/tv/`):**
  - **Directory / Files:** [`bench/verify/tv/`](../bench/verify/tv/) (`x86/X64Syntax`, `x86/X64Decode`, `x86/X64Encode`, `x86/X64Sem`, `x86/X64Elf`, `x86/X64Mir`, `x86/X64Bridge`, `x86/X64MutantsNeg`, `TvCheckAlloc`, `TvCheckAllocNeg`, `TvCheckReshape`, `TvCheckReshapeNeg`)
  - **Files:** 12
  - **Public Theorems:** 698
  - **Total Theorems:** 1,300
  - **Make Target / Notes:** `make verify-tv-x86` and `make verify-tv-validators` (both run by `make verify`
    and `make check`; plus `make test-tv-x86` for the
    [`tests/tv/tv_x86_model_test.aln`](../tests/tv/tv_x86_model_test.aln) differential codec, unmodified
    real-ELF `get42` + `add2` + `fcall` + `loopsum` `xa-dump-air-m4b-image-to` non-circular
    compiler-MIR-dump lowering + real `rt_has_*` RW split + complete RX coverage across all 67..296 grounded
    stubs + live instruction-boundary `@LBL` relocations + `checkX64ElfStage3`, runtime-premise, and
    40-vector x86-64 physical CPU silicon + 26 EFLAGS + `bsf`/`tzcnt` parity gate; Init-only Lean 4.36.0
    clean-room x86-64 Tier-1 107-opcode codec with bidirectional canonical round-trip proofs, concrete
    `hw`-parameterized `LA48` operational semantics with `tzcnt_profile_invariant`,
    `formatRouteB_respects_rel`, all 9 fusion/narrowing/compaction/NOP equivalence proofs, closed packed
    ELF64 `parseElf64Packed_rx_rw_disjoint` + `parseElf64Packed_wf` + direct range-traversal
    `checkBytesEqBT_sound` / `readBT_of_checkBytesEqBT` (`O(B + depth)` on canonical balanced `ByteTree`s
    built by `ByteTree.ofBytes`, where `readBT` is `O(log N)`; general `ByteTree.wf` cost is bounded by
    visited nodes and packed-integer operations) + `O(D log D)` `allPairwiseDisjoint_sound` +
    `containsRwConstArr_sound` + proof-carrying `RwConstIndex.contains_sound` (5-qword closure descriptor
    `10272#64`, derived `BTBL2`/`BTBL3` VA, Route B arity) and `launcherCoverage_realizable_argv`, lazy
    `SafePrefixTree`, unified TC-interval `checkTcStoreTransfer_preserves_jit_zero`, `flattenFdBytes`
    prefix-monotonicity, `HelperMachineExec` (universal returning-helper machine-execution soundness across
    `rt_x64_wr_slow`, `rt_alloc_slow`, and `rt_gc_entry` with bounded scratch-frame preservation, `io = []`,
    `r12`/`r13` binding, `stubEntry`-bound helper VAs across all 12 distinct trap stubs, and
    `TerminalSyscallTrace` quantified over kernel-clobbered `rax`/`rcx`/`r11`),
    `X64RuntimeContract_satisfiable_v1` & `X64RuntimeContract_satisfiable_stage3`, `X64Stage3Rel_inhabited`,
    `startup_establishes_X64Stage3Rel`, `NatMap`/`StrMap`-indexed Layer-3A `checkX64ElfStage3_sound` (taking
    `X64RuntimeContract` as a premise, while `X64RuntimeContract_satisfiable_stage3` proves it inhabited on
    the Stage-3 witness image, with end-to-end Stage-3 checking using `O(R log R)` per-stub relocation
    sorting, `O(D log D)` proof-carrying `RwConstIndex` built once at `checkX64ElfStage3` entry and shared
    across `checkGroundedExports`, `checkBtbl2Table`, `checkGroundedRuntimeClosure`,
    `checkJumpTablesInRwConst`, `checkStaticStrsInRwConst`, and `checkInitProgram` for `O(log D)`
    binary-search `containsRwConstArr`/`overlapsVaArr` lookups, `O(log S)` `SymIndex` lookups across
    `alignMirItems` and runtime grounding with `O(1)` cached jump-table lengths via
    `SymIndex.findJumpTableWithLen` (`buildIndex_findJumpTableWithLen_sound`), and canonical
    `ByteTree.ofBytes` reads; carrying structural ELF64 checker guarantees `rxCoverageValid` on
    `[codeOff, textEnd)`, `initProgramValid` via exhaustive `stepInitNonTerm` + SysV 16B alignment + closed
    init allowlist, and `runtimeGrounded` via unshadowable code symbols + explicit verifier-owned
    `StubTier` + strict 1-to-1 relocation consumption + self-recursion-only intra-stub `.callRel32` + `O(I)`
    syntactic direct-`rsp`/`rbp` CFG frame-balance & return-slot store screen `checkStubStackBalance`
    tracking `(d >= 0, fp : FpState, rspExact)` with a 3-state `.none`/`.exact f`/`.conflict` frame-pointer
    lattice preserving `.exact f` on identity `mov rbp, rbp` and failing closed via `.conflict` on
    non-identity/conditional `rbp` writes, `pop rbp` / `leave` from tracked frames, direct stack-derived
    `lea rbp, [rsp+...]`, and conflicting joins, canonical negative power-of-two `and rsp, imm` alignment
    masks (`-8`/`-16`/`-32`/`-64`), unconditional `.writeRspSib` rejection for both `[rsp+idx]` and
    `[rbp+idx]` SIB stores, Tier-2 `LOCK`/SSE2/bit-op `StackOp`, returning vs no-return external transfer
    balance, status-independent unbranched `exit_group` `.trap` classification in the stack CFG, and
    `allNonInertReached` reachability permitting only inert `.nopPad` padding or a single stack-neutral dead
    external `jmp` immediately following a reached `.ret` while register-aliased pointer stores and full
    return-address integrity are carried by `X64RuntimeContract` /
    `HelperMachineExec.tier1Returning.hRetRip` + `.trapNoReturn`-specific `exit_group(1)` setup dominance
    with unbranched `SYS_write`-only pre-`egSetupOff` syscalls on the recognized `exit_group` path (or
    `!hasAnyRet` with terminal `.haltTrap` / verified external no-return tail jump) + `LOCK`/SSE2 prefix
    validation + `afterSyscall` syntactic lint rejecting bare `syscall; nop*; ret` sequences + pinned
    `m4b_detect_sse42` literal tail + `rt_call_clo` boundary bitmap + true instruction-boundary
    `decodeTier2Stream` + closed exact Tier-2 allowlist + Tier-1 `checkWrSlowInst` proved for every
    `checkX64ElfStage3 = true` binary alongside the closed-CFG execution bisimulation, zero
    `CertifiedTraceCont`/`hTraceClosed`) + exact `65/65` `xm*_pos`/`xm*_neg` atomic mutants + R5..R11 audit
    regressions & multi-size CFG join sweeps, H2-A standalone Rideau-Leroy register allocation validator
    `checkAllocMod_sound` with frame-lifetime slot resets + pinned final heap & `gcIdx` + framed GC roots +
    `36/36` atomic `AM` mutants + `M_slots = 135` kernel benchmark, and H2-B collision-free Red-Black
    `SymKeyTree` + `NatTrie`-indexed `O(W log N)` standalone CFG reshaping validator `checkReshapeMod_sound`
    & `checkReshapeMod_sound_air64` with exact 64-bit `BitVec` semantics, full two-way termination + mutual
    tailcall chains + fuel bounds + trace-prefix/divergence equivalence + `24/24` atomic `RM` mutants +
    `scale_dbl{15,30,60}_pos` + `scale_seed_65521_pos`; `0 sorry`, `0 native_decide`, 698/698
    `#print axioms` audited; clean-room design inspired by `anthropics/rattle` and Rideau & Leroy CC 2010;
    see [Alien TV x86-64 & Validators Design](designs/compiler/alien-tv-x86-validators-design.md))
- **AlienVLM Static Arena, NaViT/M-RoPE Geometry & 3-Way Planner Parity (`bench/verify/vlm/`):**
  - **Directory / Files:** [`bench/verify/vlm/`](../bench/verify/vlm/) (`VlmArenaProofs`, `VlmGeometryProofs`, `diff_planner_check`)
  - **Files:** 3
  - **Public Theorems:** 54
  - **Total Theorems:** 55
  - **Make Target / Notes:** `make verify-vlm` (also run by `make verify`; calls
    `run_verify.aln --verify-acr-file` on all 3 Init-only Lean 4 files plus
    [`bench/verify/vlm/check_vlm_conformance.aln`](../bench/verify/vlm/check_vlm_conformance.aln),
    [`ext/ml/vlm/alien_vlm.aln`](../ext/ml/vlm/alien_vlm.aln),
    [`bench/verify/vlm/check_c11_plan.c`](../bench/verify/vlm/check_c11_plan.c),
    [`ext/ml/vlm/vlm_ffi.aln`](../ext/ml/vlm/vlm_ffi.aln) ELF `.o` check, and
    [`bench/verify/vlm/run_vlm_host_gates.aln`](../bench/verify/vlm/run_vlm_host_gates.aln) running the live
    `vlm_ffi.aln` C-ABI driver `check_vlm_ffi.c` against Pure-Alien `libalien_vlm_cuda.so` and
    `gate_z_preload.c` MT/NULL-next `check_gate_z.c` (paired with
    [`tests/ml/llm/m35_vlm_cuda_pure_aln_test.aln`](../tests/ml/llm/m35_vlm_cuda_pure_aln_test.aln) for
    Pure-Alien PTX zero-spill + mock-driver C11 ABI whitebox checks). Lean 4 proves 256-byte static slab
    alignment, non-overlapping region disjointness, admission-bound soundness, macro-patch bijection lift
    from an assumed permutation + window-index bounds, M-RoPE coordinate bounds, production SigLIP alias
    capacity `<= 120,422,400 B` for `B=1..16`, and `rfl` arena-plan parity across Qwen2.5-VL-7B
    BF16/FP8-primary/FP8-dual and SigLIP-SO400M-384; Pure-Alien conformance verifies 75/75 executable
    arena-plan, closed-form NaViT bijection, and video M-RoPE fixtures; live C11 verifies 56/56 shared
    `vlm_arena_manifest.h` / `VlmSiglipWorkLayout` checks; Pure-Alien mock-driver ABI suite verifies host
    safety, 64-byte TMA alignment, u64 wraparound rejection, VMM rules, transactionality, and DMA
    quarantine; `0 sorry`, `0 native_decide`, `#print axioms` audited; see [AlienVLM](ml-vlm.md))
- **AlienDiffusion (DiT / FLUX MMDiT Inference Engine Slab, Schedulers & Indexing):**
  - **Directory / Files:** [`bench/verify/diffusion/`](../bench/verify/diffusion/) (`DiffusionProofs`)
  - **Files:** 1
  - **Public Theorems:** 23
  - **Total Theorems:** 27
  - **Make Target / Notes:** `make verify-diffusion` (also run by `make verify` and `make check`;
    Init-only Lean 4.37.1 proofs covering FlowMatchEuler shifted sigma monotonicity, DDIM leading bounds,
    diffusers-exact DPM-Solver++ 2M linspace bounds and terminal-first order-1 safety, FLUX 2x2 latent
    pack/unpack bijections, DiT patchify/unpatchify bijections, 3-axis RoPE validity, CFG batch
    disjointness, 256-byte slab alignment, pairwise phase-overlap disjointness, and concrete VAE mid-block
    QKV launch-extent bounds; `0 sorry`, 23/23 `#print axioms` audited; see
    [AlienDiffusion](ml-diffusion.md))
- **AlienMoE Formal Safety Proofs (Router, Dispatch, Tile/Ring & Workspace/TMA):**
  - **Directory / Files:** [`bench/verify/moe/`](../bench/verify/moe/) (`MoeRouterProofs`, `MoeDispatchProofs`, `MoeTileProofs`, `MoeWorkspaceProofs`)
  - **Files:** 4
  - **Public Theorems:** 113
  - **Total Theorems:** 113
  - **Make Target / Notes:** `make verify-moe` (also run by `make verify`; Init-only Lean 4.36.0 proofs
    covering `amoe_ord32` NaN/subnormal total order and deterministic tie-breaking, zero-atomic chunked
    dispatch bijection, OOB fault-containment safety, and 4-warp parallel `C == 1` prefix-scan equivalence
    `dispatch_c1_4warp_scan_eq_serial` including the 5-step `__shfl_up_sync` warp inclusive scan
    `shflUpScan_eq`, `TM in {16, 64}` padded tiling + exact tight launch-grid bound
    `totalTiles_tight_grid_bound` + load-bearing `prefill_never_touches_x_fp8_tok` and `bf16_direct`
    prefill/decode storage separation + Split-K + generation-tagged per-stage 2-consumer-WG Hopper
    TMA/WGMMA/mbarrier ring soundness rejecting inactive slots, stale generations, premature TMA-in-flight
    arrivals, and unwaited-WGMMA arrivals, and overflow-checked 256B workspace arena disjointness + 3D/2D
    Hopper TMA descriptor legality with `tmaWeightBf16GateUp box1=128`; `0 sorry`, `0 axiom`, 113/113
    `#print axioms` audited; see [AlienMoE Design](designs/ml/alien-moe-design.md))
- **Correctly-Rounded Binary32 Math Ziv Rounding Proofs (`bench/verify/f32_math/`):**
  - **Directory / Files:** [`bench/verify/f32_math/`](../bench/verify/f32_math/) (`F32MathExtracted`, `F32MathProof`)
  - **Files:** 2
  - **Public Theorems:** 28
  - **Total Theorems:** 50
  - **Make Target / Notes:** `make verify-f32-math` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 12 production Ziv roots from
    [`lib/f32_math.aln`](../lib/f32_math.aln) via
    [`check-lean-extraction.aln --suite f32-math`](../bench/verify/check-lean-extraction.aln), Init-only
    Lean 4.36.0 proofs covering 3-binade Ziv midpoint soundness including lower-binade ULP halving
    (`ziv_rounding_soundness_across_binades`, `ziv_scalar_bits_select_refines_rne`,
    `ziv_dual_select_refines_rne_across_binades`), 100% `#print axioms`-audited, plus 19/19 real-production
    macro/guard semantic mutant kills via
    [`test-f32-math-mutants.aln`](../bench/verify/f32_math/test-f32-math-mutants.aln); clean-room
    architecture inspired by `anthropics/rattle` and CORE-MATH)
- **16-Byte SIMD SwissTable Map Formal Proofs (`bench/verify/swiss_map/`):**
  - **Directory / Files:** [`bench/verify/swiss_map/`](../bench/verify/swiss_map/) (`SwissMapExtracted`, `SwissMapProof`)
  - **Files:** 2
  - **Public Theorems:** 47
  - **Total Theorems:** 86
  - **Make Target / Notes:** `make verify-swiss-map` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 29 single-source production
    roots from [`lib/swiss_map.aln`](../lib/swiss_map.aln) via
    [`check-lean-extraction.aln --suite swiss-map`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs covering 61-bit SplitMix61 hash bijectivity (`swiss_hash_bijective`), exact sentinel tag
    pinning (`ctrl_sentinels_pinned`), control-byte partition and MSB availability
    (`ctrl_states_disjoint_partition`, `ctrl_msb_iff_avail`), extracted 16-bit mask combinators and
    bit-clearing iteration (`simd16_deleted_mask_exact`, `simd16_full_mask_exact`, `mask16_clear_lsb_exact`)
    over abstract 16-lane specification models (`simd16_eq_mask_exact`, `simd16_msb_mask_exact`;
    `u8-vec-eq16-mask` and `u8-vec-msb16-mask` are trusted compiler/runtime SIMD16 primitives covered
    empirically across targets by
    [`tests/regress/codegen/bytes_strings_and_u8_vectors/u8_vec_mask16_simd.aln`](../tests/regress/codegen/bytes_strings_and_u8_vectors/u8_vec_mask16_simd.aln), not
    extracted backend lowering proofs), packed `(h2, step)` probing (`h2s_pack_roundtrip_and_inc`),
    triangular probe bijection (`triangular_probe_bijection`), load-factor/MAX-CAP rehash growth invariants
    (`load_factor_leaves_empty`, `rehash_cap_leaves_growth`), control-header and interleaved KV/value arena
    bounds (`ctrl_group_in_bounds`, `kv_off_in_bounds`), and 32-bit key/val packing (`i64_u32_roundtrip`),
    100% `#print axioms`-audited, plus 26/26 target-pinned real-production macro/function semantic mutant
    kills via [`swiss mutants`](../bench/verify/swiss_map/mutants.sexp); stateful
    `!u8-vec` operations are tested by [`tests/core/swiss_map_test.aln`](../tests/core/swiss_map_test.aln);
    clean-room architecture inspired by `anthropics/rattle` and Abseil SwissTable)
- **Checked Wasm32 & HPACK/HTTP/2 Wire Codecs (`bench/verify/wire_checked/`):**
  - **Directory / Files:** [`bench/verify/wire_checked/`](../bench/verify/wire_checked/) (`WireCheckedExtracted`, `WireCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 33
  - **Total Theorems:** 71
  - **Make Target / Notes:** `make verify-wire-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 55 production roots from
    [`lib/wasm_checked.aln`](../lib/wasm_checked.aln) and
    [`lib/hpack_checked.aln`](../lib/hpack_checked.aln) via
    [`check-lean-extraction.aln --suite wire-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs covering 5-byte-bounded Wasm32 LEB128 u32/s32 size bounds, round-trip, overlong/5th-byte
    rejection, and arbitrary-byte decode soundness (`wasm_leb_u32_size_bounds`, `wasm_leb_u32_roundtrip`,
    `wasm_leb_u32_rejects_overlong`, `wasm_leb_u32_decode_sound`, `wasm_leb_s32_roundtrip`,
    `wasm_leb_s32_rejects_bad_5th`), Wasm32 header iff (`wasm_header_valid_iff`), RFC 3629 UTF-8
    custom-section name validation within section-envelope scope (`wasm_utf8_valid_sound`), non-circular
    `ValidWasmSecs` section stream monotonicity and complete Wasm 2.0 `0..13` rank ordering
    (`wasm_section_order_monotone`), checked affine module emitter copy-offset and envelope soundness
    (`wasm_emit_module_valid`), RFC 7541 HPACK prefix-integer size/round-trip/prefix-bits/overflow/decode
    soundness across `N in 1..8` (`hpack_int_size_bounds`, `hpack_int_roundtrip`,
    `hpack_int_overflow_rejected`, `hpack_int_decode_sound`), RFC 9113 HTTP/2 9-byte frame header
    round-trip, R-bit masking, u31 rejection, padding bounds, SETTINGS parameter bounds and first-error
    precedence (`h2_settings_valid_sound`), and full frame-payload validation across types `0..10` including
    RFC 7540 Section 5.3.1 PRIORITY self-dependency, RFC 9113 Section 4.3 HEADERS span preservation, and RFC
    9113 Section 5.1.1 PUSH_PROMISE zero/odd promised-stream rejection (`h2_frame_hdr_roundtrip`,
    `h2_frame_hdr_rejects_invalid`, `h2_pad_bounds_safe`, `h2_validate_frame_payload_sound`), and RFC 7541
    Section 4.2/6.3 dynamic-table shrink, ascending two-update, and pending-shrink header guard invariants
    (`hpack_dyn_update_invariant`), 100% `#print axioms`-audited, plus 47/47 target-pinned real-production
    semantic mutant kills via [`wire mutants`](../bench/verify/wire_checked/mutants.sexp);
    clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 1035 / EDNS0 DNS Wire Codec (`bench/verify/dns_checked/`):**
  - **Directory / Files:** [`bench/verify/dns_checked/`](../bench/verify/dns_checked/) (`DnsCheckedExtracted`, `DnsCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 42
  - **Total Theorems:** 96
  - **Make Target / Notes:** `make verify-dns-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 57 production roots from
    [`lib/dns_checked.aln`](../lib/dns_checked.aln) reusing `codec_emit/check-lit-span` via
    [`check-lean-extraction.aln --suite dns-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs covering label-tag classification (`dns_label_tag_partition`), 12-byte header round-trip,
    checked emitter, truncation, bounds, strict-Z, and minimum-bytes guards (`dns_header_roundtrip`,
    `dns_emit_header_checked_sound`, `dns_header_truncation_fail_closed`, `dns_header_read_bounds`,
    `dns_header_checked_guards`), reserved `0x40`/`0x80` label-tag rejection
    (`dns_name_reserved_tag_rejected`), compression pointer guards, self-loop, 2-cycle, and 3-cycle
    O(1)-table termination & rejection with pinned hop count (`dns_name_ptr_guards`,
    `dns_name_self_loop_rejected`, `dns_name_two_cycle_rejected`, `dns_name_three_cycle_rejected`), cursor
    monotonicity & `<= 255`-byte wire-name bounds (`dns_name_bounds_and_monotonicity`,
    `dns_name_uncomp_valid_bounds`), question and RR header round-trips & strict `RDLENGTH` non-overread
    (`dns_question_bounds_and_truncation`, `dns_question_roundtrip`, `dns_rr_hdr_rdlen_non_overread`,
    `dns_rr_hdr_roundtrip`), RFC 6891 EDNS0 OPT section/uniqueness/root/u16-RDLENGTH/exact-TLV tiling
    (`dns_opt_rr_rfc6891_sound`, `dns_opt_tlvs_tiling_exact`), RDATA exact-length and
    NS/MD/MF/CNAME/MB/MG/MR/PTR/MINFO/RP/AFSDB/RT/PX/KX/MX/TXT/SOA/SRV/DNAME/NAPTR/RRSIG/NSEC/SVCB/HTTPS/CAA
    rules (`dns_rdata_exact_lengths`, `dns_rdata_rules_sound`), RFC 6891 literal `0x00` OPT owner, RFC 2782
    uncompressed SRV Target, `ptr < 12` header-pointer rejection, and RFC 1035 Section 4.1.4
    prior-label-boundary pointer rejection (`dns_rfc_wire_rejections`), universal packet-level
    `scan_rdata_msg`/`scan_one_rr_body` iff equivalences for `A`, `AAAA`, `TXT` (`ValidTxtStream`), and
    `OPT` (`ValidOptTlvBytes`) (`dns_scan_rdata_msg_txt_opt_a_aaaa_iff`), universal RFC 4034 Section 4.1.2
    NSEC Type Bit Maps framing iff equivalence against independent `ValidNsecBitmaps`
    (`dns_nsec_bitmaps_iff_rfc4034`), universal packet-level wire rules and prior-label-boundary marking
    across `NS`/`CNAME`/`MB`/`MX`/`SOA`/`SRV`/`DNAME`/`RRSIG`/`NSEC`/`NAPTR`/`SVCB`/`HTTPS`
    (`dns_scan_rdata_msg_names_and_labels`), and unconditional end-to-end packet-arena message scan bounds &
    no-trailing-bytes safety (`dns_message_scan_sound`, `dns_validate_message_rejects_trunc_and_oversize`),
    100% `#print axioms`-audited, plus 43/43 target-pinned real-production semantic mutant kills via
    [`dns mutants`](../bench/verify/dns_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 6455 WebSocket Wire Codec (`bench/verify/ws_checked/`):**
  - **Directory / Files:** [`bench/verify/ws_checked/`](../bench/verify/ws_checked/) (`WsCheckedExtracted`, `WsCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 29
  - **Total Theorems:** 62
  - **Make Target / Notes:** `make verify-ws-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 27 production roots from
    [`lib/ws_checked.aln`](../lib/ws_checked.aln) reusing `codec_emit/check-lit-span` via
    [`check-lean-extraction.aln --suite ws-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean 4.36.0
    proofs covering opcode allowlist, control-opcode characterization, full 3-bit RSV negotiation subset
    iff, and RFC 6455 + IANA close-code allowlist completeness (`ws_opcode_allowlist_exact`,
    `ws_control_opcode_exact`, `ws_rsv_rejection_exact`, `ws_close_code_allowlist_complete`), canonical
    minimal header length, monotonicity, bounds, and control-frame `FIN=1 && len<=125` invariant
    (`ws_hdr_wire_size_exact`, `ws_hdr_decode_bounds_and_monotonicity`), reserved-opcode/RSV, control-frame,
    mask-policy, non-minimal 16/64-bit, 64-bit MSB=1, and oversize/truncation fail-closed rejections
    (`ws_hdr_rejects_reserved_opcode_and_rsv`, `ws_hdr_rejects_control_violations`,
    `ws_hdr_rejects_mask_policy`, `ws_hdr_rejects_nonminimal_16_and_64`, `ws_hdr_rejects_64bit_msb_set`,
    `ws_hdr_rejects_oversize_and_trunc`), full 3-tier header encode-decode round-trip and checked emitter
    (`ws_hdr_roundtrip`, `ws_emit_frame_hdr_checked_sound`), universal iff equivalence against an
    independent textbook RFC 3629 Section 4 UTF-8 grammar (`Rfc3629Valid`) over all unmasked and masked
    payloads including `U+0000` (`ws_utf8_valid_iff_rfc3629`), plus RFC 3629 UTF-8 CLOSE reason validation
    returning `1007` directly in terms of `Rfc3629Valid` (`ws_utf8_rfc3629_sound`, `ws_close_payload_sound`,
    `ws_validate_frame_sound`), and exact RFC 6455 `key[i mod 4]` XOR masking key schedule + self-inverse
    involution (`ws_xor_mask_u8_involution`, `ws_mask_bytes_involution`,
    `ws_xor_mask_u8_exact_key_schedule`, `ws_mask_bytes_exact_key_schedule`), 100% `#print axioms`-audited,
    plus 35/35 target-pinned real-production semantic mutant kills via
    [`ws mutants`](../bench/verify/ws_checked/mutants.sexp); clean-room checked-wire pattern
    inspired by `anthropics/rattle`)
- **Checked X.690 ASN.1 DER Wire Codec (`bench/verify/asn1_checked/`):**
  - **Directory / Files:** [`bench/verify/asn1_checked/`](../bench/verify/asn1_checked/) (`Asn1CheckedExtracted`, `Asn1CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 51
  - **Total Theorems:** 115
  - **Make Target / Notes:** `make verify-asn1-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 66 production roots from
    [`lib/asn1_checked.aln`](../lib/asn1_checked.aln) via
    [`check-lean-extraction.aln --suite asn1-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (43 public / 107 total in `Asn1CheckedProof.lean` plus 8 extracted `*_spec` theorems in
    `Asn1CheckedExtracted.lean`) covering X.690 Section 10.2 / X.680 Table 1 universal tags `1..30`
    excluding reserved `15` (universal tags `0` and `> 30` fail closed) and short/minimal high-form tag
    scanning (`asn1_universal_pc_ok_exact`, `asn1_universal_pc_ok_iff`,
    `asn1_scan_tag_rejects_bad_bounds_and_empty`, `asn1_scan_tag_short_form_exact`,
    `asn1_scan_tag_high_form_minimal_and_bounds`), definite minimal length sizing & non-DER rejection
    (`asn1_len_size_exact`, `asn1_scan_len_short_form_exact`, `asn1_scan_len_rejects_non_der`,
    `asn1_scan_len_success_bounds_and_minimality`), primitive content validators for BOOLEAN, NULL, INTEGER,
    ENUMERATED, BIT STRING, OID, RELATIVE-OID, RFC 3629 UTF-8 (`asn1_utf8_valid_iff_rfc3629`),
    PrintableString, IA5String, leap-year calendar days, UTCTime, and GeneralizedTime
    (`asn1_bool_valid_exact`, `asn1_null_valid_exact`, `asn1_int_valid_exact`, `asn1_bitstring_valid_exact`,
    `asn1_oid_valid_sound`, `asn1_printable_valid_exact`, `asn1_ia5_valid_exact`,
    `asn1_days_in_month_exact`, `asn1_parse_2d_exact`, `asn1_utctime_valid_exact`,
    `asn1_gentime_valid_exact`, `asn1_prim_content_valid_exact`, `asn1_prim_content_valid_sound`),
    lexicographic SET ordering (`asn1_slice_le_iff`, `asn1_set_record_elem_exact`), end-to-end inductive
    `DerValidTree` / `DerValidChildren` container-walk soundness, depth/item caps, parent overrun, and
    strict SET checks (`asn1_stack_len_exact`, `asn1_validate_bounds_and_guards`, `asn1_validate_sound`,
    `asn1_walk_step_rejects_items_depth_set_and_prim`, `asn1_walk_loop_der_tree_sound`,
    `asn1_validate_der_tree_sound`, `asn1_valid_der_tree_sound`; zero-alloc validation applies to the
    caller-reused affine `!i64-vec` stack APIs `asn1-validate-into` / `asn1-validate-with-stack`, while
    `asn1-validate` and `asn1-valid?` allocate one stack vector per call), and canonical encoder
    round-trips, checked Result wrappers, and guarded fix61 `AValModel` correspondence
    (`asn1_encode_len_roundtrip`, `asn1_encode_tlv_hdr_roundtrip`, `asn1_encode_bool_roundtrip`,
    `asn1_encode_null_roundtrip`, `asn1_i64_content_len_and_wire_size_exact`, `asn1_encode_i64_roundtrip`,
    `asn1_encode_checked_sound`, `asn1_encode_i64_guarded_61_correspondence`,
    `asn1_encode_i64_checked_guarded_61_correspondence`), 100% `#print axioms`-audited, plus 41/41
    target-pinned real-production semantic mutant kills via
    [`asn1 mutants`](../bench/verify/asn1_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 9000 / RFC 9369 / RFC 8999 QUIC Wire Codec (`bench/verify/quic_checked/`):**
  - **Directory / Files:** [`bench/verify/quic_checked/`](../bench/verify/quic_checked/) (`QuicCheckedExtracted`, `QuicCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 52
  - **Total Theorems:** 95
  - **Make Target / Notes:** `make verify-quic-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 55 production roots from
    [`lib/quic_checked.aln`](../lib/quic_checked.aln) via
    [`check-lean-extraction.aln --suite quic-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (41 public / 84 total in `QuicCheckedProof.lean` plus 5 `*_spec` and 6 `*_aval_bridge` theorems in
    `QuicCheckedExtracted.lean`) covering 62-bit two-limb arithmetic validity, comparison, overflow-checked
    addition, `2^60` cap, and non-underflowing subtraction (`quic_u62_valid_iff`, `quic_u62_le_iff_val`,
    `quic_u62_add_fits_iff_val`, `quic_u62_le_2p60_iff_val`, `quic_u62_sub_no_underflow`), RFC 9000 Section
    16 1/2/4/8-byte varint size classification, encode-scan round-trip, strict-minimal rejection, and
    bounds/truncation guards (`quic_varint_size_u62_classification`, `quic_varint_encode_scan_roundtrip`,
    `quic_scan_varint_strict_rejects_nonminimal`, `quic_scan_varint_bounds_and_aRet61`,
    `quic_scan_varint_rejects_invalid_and_truncated`), RFC 9000 / RFC 9369 / RFC 8999 v1/v2 long-header
    packet-type mapping and unsupported-version rejection (`quic_long_pkt_type_v1_v2`,
    `quic_validate_long_hdr_rejects_unsupported_version`), short-header exactness, Version Negotiation, RFC
    9000 Section 17.2.5.2 non-empty Retry token + 16-byte integrity tag minimum (`rem >= 17`), non-zero
    numbered-packet `Length >= 1`, fixed-bit, and `<= 20`-byte CID validation
    (`quic_validate_short_hdr_exact`, `quic_validate_long_hdr_rejects_form_fixed_cid`,
    `quic_validate_long_hdr_vn_exact`, `quic_validate_long_hdr_retry_min_tag`,
    `quic_validate_long_hdr_ok_bounds`), universal iff equivalence against an independent textbook RFC 3629
    UTF-8 grammar (`Rfc3629Valid`, `quic_utf8_valid_iff_rfc3629`, `quic_utf8_step_rfc3629_sound`,
    `quic_utf8_rejects_overlong_and_surrogates`, `quic_utf8_valid_bounds_and_ascii`) for CLOSE reason
    phrases (with `check-utf8 = nil` available on `quic-validate-frames` / `quic-valid-frames?` for RFC 9000
    `SHOULD`-permissive mode), end-to-end inductive `QuicValidFrameStream` / `QuicValidFrame` decrypted
    frame-stream validation across `0x00..0x1E` with unconditional RFC 9000 Section 12.4 minimal Frame Type
    (`quic_scan_frame_rejects_nonminimal_type`, `quic_scan_frame_sound`,
    `quic_validate_frames_stream_sound`, `quic_validate_frames_exact_and_fail_closed`; zero-alloc validation
    via `quic-validate-frames`), inductive multi-range ACK monotonicity (`QuicValidAckRanges`,
    `quic_ack_range_no_underflow`, `quic_ack_ranges_loop_sound`, `quic_scan_ack_frame_sound`,
    `quic_scan_ack_frame_rejects_underflow_and_excess_ranges`), CRYPTO/STREAM 62-bit offset+length overflow,
    MAX_STREAMS `2^60` cap, NEW_CONNECTION_ID retire-prior-to and CID bounds, NEW_TOKEN non-zero length,
    CLOSE frame exactness, and unknown frame rejection
    (`quic_scan_crypto_frame_rejects_u62_overflow_and_truncation`,
    `quic_scan_stream_frame_rejects_u62_overflow_and_bounds`, `quic_scan_max_streams_rejects_over_2p60`,
    `quic_scan_new_cid_enforces_retire_and_cid_len`, `quic_scan_new_token_rejects_zero_len`,
    `quic_scan_close_frame_exact`, `quic_scan_frame_rejects_unknown`), and checked varint/CRYPTO/STREAM/PING
    encoders plus guarded `AValModel` correspondence (`quic_encode_varint_u62_checked_roundtrip`,
    `quic_encode_crypto_hdr_checked_roundtrip`, `quic_encode_stream_hdr_checked_bounds`,
    `quic_encode_ping_valid_frame`, `quic_aval_guarded_correspondence`), 100% `#print axioms`-audited, plus
    45/45 target-pinned real-production semantic mutant kills via
    [`quic mutants`](../bench/verify/quic_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 8446 TLS 1.3 Wire Codec (`bench/verify/tls13_checked/`):**
  - **Directory / Files:** [`bench/verify/tls13_checked/`](../bench/verify/tls13_checked/) (`Tls13CheckedExtracted`, `Tls13CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 70
  - **Total Theorems:** 142
  - **Make Target / Notes:** `make verify-tls13-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 71 production roots from
    [`lib/tls13_checked.aln`](../lib/tls13_checked.aln) reusing `codec_emit/check-lit-span` via
    [`check-lean-extraction.aln --suite tls13-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (52 public / 124 total in `Tls13CheckedProof.lean` plus 13 `*_spec` and 5 `*_aval_bridge` theorems in
    `Tls13CheckedExtracted.lean`) covering record/handshake/hostname/HRR-random predicate exactness
    (`tls13_record_type_valid_exact`, `tls13_hs_type_valid_exact`, `tls13_hostname_byte_exact`,
    `tls13_hrr_random_iff`), reusable 2,187-word `!i64-vec` scratch with dual 65,580-bit extension + group
    bitsets (`tls13_seen_make_empty`, `tls13_seen_clear_empty`, `tls13_seen_set_has_exact`,
    `tls13_bitset_groups_exact`), RFC 8446 Section 5.1/5.2 record-layer with `0x0301..0x0303` plaintext HS
    receiver compatibility, CCS, Alert, 16384/16640-byte limits, exact `-1/-2/-3/-4/-5` record error codes,
    and record-stream soundness (`tls13_validate_record_bad_ctype_err`, `tls13_validate_record_err_exact`,
    `tls13_validate_record_iff_rfc8446`, `tls13_validate_record_ccs_exact`,
    `tls13_validate_record_alert_exact`, `tls13_validate_record_limits_exact`,
    `tls13_validate_record_stream_sound`, `tls13_valid_records_fail_closed_and_sound`), complete RFC 8446
    Section 4.2 Table 1 extension context allowlist across all 22 standardized extensions and contexts
    `1..6` incl. HRR (`tls13_ext_allowed_in_ctx_iff`), Section 4.2.11 `OfferedPsks` + `selected_identity`
    PSK framing (`tls13_validate_psk_iff`), structured extensions (SNI single host/no trailing dot,
    signature_algorithms, ALPN & EE single ALPN, supported_versions, key_share duplicate-group rejection,
    duplicate-extension rejection, and PSK last via `tls13_validate_sni_sound`,
    `tls13_validate_sig_algs_iff`, `tls13_alpn_entries_loop_sound`, `tls13_validate_alpn_sound`,
    `tls13_validate_alpn_single_iff`, `tls13_validate_supported_versions_iff`,
    `tls13_validate_key_share_ch_into_sound`, `tls13_validate_key_share_sound`,
    `tls13_validate_ext_body_sound`, `tls13_extensions_duplicate_rejected`,
    `tls13_extensions_psk_non_last_rejected`, `tls13_validate_extensions_into_sound`,
    `tls13_validate_extensions_sound`), all 8 RFC 8446 handshake messages (ClientHello, ServerHello/HRR,
    NewSessionTicket, EncryptedExtensions, Certificate, CertificateVerify, `Finished` 32/48, KeyUpdate with
    exact error codes) and end-to-end handshake validation (`tls13_validate_client_hello_into_sound`,
    `tls13_validate_server_hello_into_sound`, `tls13_validate_new_session_ticket_into_sound`,
    `tls13_validate_encrypted_extensions_into_sound`, `tls13_cert_entries_loop_into_sound`,
    `tls13_validate_certificate_into_sound`, `tls13_validate_cert_verify_iff`,
    `tls13_validate_finished_iff`, `tls13_validate_key_update_iff`, `tls13_validate_key_update_err_exact`,
    `tls13_validate_handshake_into_sound`, `tls13_validate_handshake_into_compose`,
    `tls13_validate_handshake_sound`, `tls13_valid_handshake_fail_closed_and_sound`;
    `tls13-validate-record-stream` and `tls13-validate-handshake-into` with a caller-reused 2,187-word
    `!i64-vec` scratch achieve `0` delta allocs across Certificate entries), canonical Result-returning
    encoder round-trips (`tls13_encode_record_hdr_checked_sound`, `tls13_encode_hs_hdr_checked_sound`,
    `tls13_encode_key_update_checked_roundtrip`, `tls13_encode_supported_versions_sh_checked_roundtrip`,
    `tls13_encode_alpn_ext_checked_roundtrip`), and guarded fix61 `AValModel` correspondence
    (`aval_tls13_predicates_and_bit60_bridge`, `aval_tls13_bounds_and_key_update_bridge`), 100%
    `#print axioms`-audited, plus 84/84 target-pinned real-production non-equivalent semantic mutant kills
    via [`tls13 mutants`](../bench/verify/tls13_checked/mutants.sexp); clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 9113 HTTP/2 Wire Codec (`bench/verify/http2_checked/`):**
  - **Directory / Files:** [`bench/verify/http2_checked/`](../bench/verify/http2_checked/) (`Http2CheckedExtracted`, `Http2CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 62
  - **Total Theorems:** 96
  - **Make Target / Notes:** `make verify-http2-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 33 production roots from
    [`lib/http2_checked.aln`](../lib/http2_checked.aln) via
    [`check-lean-extraction.aln --suite http2-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (55 public / 89 total in `Http2CheckedProof.lean` plus 5 `*_spec` and 2 `*_aval_bridge` theorems in
    `Http2CheckedExtracted.lean`) covering `MAX_FRAME_SIZE` `[16384..16777215]` exactness
    (`http2_valid_max_frame_size_exact`), 24-byte RFC 9113 connection preface matching and encoding
    (`http2_preface_byte_exact`, `http2_preface_exact`, `http2_encode_preface_valid`), SETTINGS mod-6
    framing, OOB rejection, and `ENABLE_PUSH`/`INITIAL_WINDOW_SIZE`/`MAX_FRAME_SIZE` range checks
    (`http2_setting_err_exact`, `http2_validate_settings_payload_iff`, `http2_err_settings_payload_oob`,
    `http2_settings_rejects_bad_mod6`, `http2_settings_rejects_enable_push`,
    `http2_settings_rejects_initial_window`, `http2_settings_rejects_max_frame_size`), 24-bit payload length
    guard & OOB rejection (`http2_validate_frame_payload_rejects_oversize_flen`,
    `http2_validate_frame_payload_rejects_oob`), exact per-frame soundness across all 10 RFC 9113 frame
    types (DATA, HEADERS, PRIORITY, RST_STREAM, SETTINGS, PUSH_PROMISE including odd associated stream,
    PING, GOAWAY, WINDOW_UPDATE, CONTINUATION) plus strict/permissive unknown-frame policy, CONTINUATION
    lockout state machine, and exact negative error codes proven across all 48 negative error-return sites
    plus exact frame/stream payload-error propagation in all 10 frame types, settings, frame, and stream
    validators (`http2_data_frame_exact`, `http2_headers_frame_exact`, `http2_priority_frame_exact`,
    `http2_rst_stream_frame_exact`, `http2_settings_frame_exact`, `http2_push_promise_frame_exact`,
    `http2_ping_frame_exact`, `http2_goaway_frame_exact`, `http2_window_update_frame_exact`,
    `http2_continuation_lockout_exact`, `http2_unknown_frame_policy_exact`, `http2_err_data_exact`,
    `http2_err_headers_exact`, `http2_err_priority_exact`, `http2_err_push_promise_len_pad_exact`,
    `http2_err_stream_zero_and_fixed_frames_exact`, `http2_err_validate_frame_exact`,
    `http2_err_validate_stream_exact`, `http2_err_frame_and_stream_propagate_payload_err`,
    `http2_err_ping_bad_len`, `http2_err_rst_stream_bad_len`, `http2_err_goaway_bad_len`,
    `http2_err_settings_ack_nonempty`, `http2_err_continuation_lockout`, `http2_err_window_update_zero_inc`,
    `http2_err_push_promise_bad_sids`, `http2_validate_frame_payload_iff`,
    `http2_validate_frame_sound_and_complete`), end-to-end zero-alloc stream validation and
    dangling-CONTINUATION EOF rejection (`http2_validate_stream_iff`,
    `http2_stream_rejects_dangling_cont_at_eof`, `http2_valid_iff`, `http2_valid_rejects_negative_bounds`),
    6 canonical encoders (4 `res/Result` + 2 infallible `u8-vec`: connection preface, frame header, SETTINGS
    ACK, WINDOW_UPDATE, RST_STREAM, and PING) with exact field recovery (`http2_write_frame_hdr_roundtrip`,
    `http2_encode_frame_hdr_checked_sound`, `http2_encode_settings_ack_valid`,
    `http2_encode_window_update_checked_roundtrip`, `http2_encode_rst_stream_checked_roundtrip`,
    `http2_encode_ping_checked_roundtrip`), and guarded fix61 `AValModel` correspondence
    (`aval_check_span_no_wrap`, `aval_valid_max_frame_size_correspondence`,
    `aval_setting_err_ret61_correspondence`, `aval_next_cont_sid_ret61_correspondence`), 100%
    `#print axioms`-audited, plus 89/89 target-pinned real-production semantic mutant kills via
    [`http2 mutants`](../bench/verify/http2_checked/mutants.sexp); clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 8949 CBOR Wire Validator & Canonical Encoder (`bench/verify/cbor_checked/`):**
  - **Directory / Files:** [`bench/verify/cbor_checked/`](../bench/verify/cbor_checked/) (`CborCheckedExtracted`, `CborCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 55
  - **Total Theorems:** 126
  - **Make Target / Notes:** `make verify-cbor-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 108 production roots from
    [`lib/cbor_checked.aln`](../lib/cbor_checked.aln) via
    [`check-lean-extraction.aln --suite cbor-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (27 public / 98 total in `CborCheckedProof.lean`, plus 25 extracted `*_spec` and 3
    `*_aval_bridge` theorems in `CborCheckedExtracted.lean`) against independent textbook RFC 8949 and RFC 3629 specifications covering canonical
    shortest AI (`cbor_canon_ai_iff`), MT 7 simple value validity (`cbor_simple_valid_iff`), independent
    semantic IEEE 754 binary16/32/64 shortest-float representability & canonical NaN `0x7E00`
    (`cbor_float_canon_iff`), universal RFC 3629 UTF-8 iff (`cbor_utf8_step_iff`, `cbor_utf8_valid_iff`),
    bytewise lexicographical map key ordering & duplicate rejection (`cbor_bytes_lt_loop_iff`,
    `cbor_bytes_lt_iff`, `cbor_bytes_lt_rejects_duplicate`), canonical head size, det MT 7 head checks &
    universal encode/decode round-trip (`cbor_head_size_exact`, `cbor_encode_decode_head_roundtrip`,
    `cbor_decode_head_into_equiv`, `cbor_decode_head_sound`, `cbor_decode_head_det_mt7`), simple/UTF-8
    checked encoder guards (`cbor_encode_simple_sound`, `cbor_encode_text_utf8_guarded`), single-pass
    O(1)-call-stack iterative validator, core container/chunk invariants, universal signed-zero
    `+0.0 == -0.0` wire-decoding, 120-bit canonical hash normalization, commutative nested-map accumulation,
    shared validator-wide linear rescan-budget (`n * 8 + 256` in stack slot 5, fail-closed `-2`) guard,
    iterative structural equivalence, and concrete-vector signed-zero validation
    (`cbor_complete_item_rejects_unsorted_or_dup_key`, `cbor_complete_item_rejects_signed_zero_conflict`,
    `cbor_validate_mt7_sound`, `cbor_validate_into_exact`, `cbor_validate_sound`,
    `cbor_scan_indef_rejects_bad_chunks`, `cbor_container_invariants`, `cbor_wrapper_bounds_sound`,
    `cbor_head_sz_flag_exact`, `cbor_sz_hash_signed_zero_invariant`, `cbor_items_sz_eq_sound`,
    `cbor_validate_signed_zero_e2e`; normal maps without mixed `+0.0`/`-0.0` keys run zero-alloc single-pass
    O(n) via `-into`/`-with-stack`, while maps mixing both `+0.0` and `-0.0` keys run an iterative map-close
    check charged against the validator-wide linear rescan budget with O(1) native call stack), 100%
    `#print axioms`-audited, plus 31/31 target-pinned real-production semantic mutant kills via
    [`cbor mutants`](../bench/verify/cbor_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked Protobuf v2/v3 Wire Validator & Checked Encoder (`bench/verify/proto_checked/`):**
  - **Directory / Files:** [`bench/verify/proto_checked/`](../bench/verify/proto_checked/) (`ProtoCheckedExtracted`, `ProtoCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 28
  - **Total Theorems:** 41
  - **Make Target / Notes:** `make verify-proto-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 44 production roots from
    [`lib/proto_checked.aln`](../lib/proto_checked.aln) and shared RFC 3629 UTF-8 from
    [`lib/cbor_checked.aln`](../lib/cbor_checked.aln) via
    [`check-lean-extraction.aln --suite proto-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (19 public / 32 total in `ProtoCheckedProof.lean`, plus 9 extracted `*_spec` and 0
    `*_aval_bridge` theorems in `ProtoCheckedExtracted.lean`) against independent textbook Protobuf v2/v3 specifications covering field-number range &
    reserved `19000..19999` (`proto_field_valid_iff`), wire types `0..5` (`proto_wire_valid_iff`), canonical
    1..10-byte varint & 1..5-byte tag sizes (`proto_varint_size_bounds`, `proto_tag_size_bounds`),
    checked-only scalar `Result` ZigZag64 negative-input rejection, runtime `AVal`/`aRet61` 61-bit ZigZag64
    bijection + fail-closed out-of-range guard & full 64-bit `(hi, lo)` limb ZigZag64 bijection
    (`proto_decode_zigzag64_checked_rejects_neg`, `proto_zigzag64_checked_bijection`,
    `proto_zigzag64_limbs_bijection`), full 64-bit unsigned varint canonical round-trip
    (`proto_write_read_varint64_loop`, `proto_encode_decode_varint64_roundtrip`), zero-alloc varint skip
    equivalence (`proto_scan_varint_skip_loop_equiv`, `proto_scan_varint_skip_equiv`), varint & tag
    soundness rejecting truncated, >10B, 10th-byte overflow, non-canonical, field-0, reserved, and wire 6/7
    (`proto_scan_varint_sound`, `proto_scan_tag_sound`, `proto_encode_decode_tag_roundtrip`), packed
    fixed32/fixed64 alignment & packed varint `max-items` budget boundary (`proto_packed_fixed_sound`,
    `proto_packed_varint_budget_sound`), top-level proto2/proto3 message, legacy group stack & wrapper
    bounds soundness (`proto_validate_message_sound`, `proto_group_invariants`,
    `proto_valid_rejects_neg_bounds`; zero heap allocs in strict proto3 mode and via `-with-stack`), 100%
    `#print axioms`-audited, plus 27/27 target-pinned real-production semantic mutant kills via
    [`proto mutants`](../bench/verify/proto_checked/mutants.sexp); clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked MessagePack Wire Validator & Canonical Encoder (`bench/verify/msgpack_checked/`):**
  - **Directory / Files:** [`bench/verify/msgpack_checked/`](../bench/verify/msgpack_checked/) (`MsgpackCheckedExtracted`, `MsgpackCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 48
  - **Total Theorems:** 118
  - **Make Target / Notes:** `make verify-msgpack-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 68 production roots from
    [`lib/msgpack_checked.aln`](../lib/msgpack_checked.aln) via
    [`check-lean-extraction.aln --suite msgpack-checked`](../bench/verify/check-lean-extraction.aln),
    Init-only Lean 4.36.0 proofs (35 public / 105 total in `MsgpackCheckedProof.lean` plus 5 extracted
    `*_spec` and 8 `*_aval_bridge` theorems in `MsgpackCheckedExtracted.lean`) covering complete 256-byte format partition
    (`msgpack_format_byte_partition`), hard rejection of unused `0xc1` (`msgpack_err_0xc1_hard_reject`),
    canonical minimal-width enforcement across uint/sint/str/bin/array/map/ext
    (`msgpack_err_uint_canon_exact`, `msgpack_err_sint_canon_exact`, `msgpack_err_str_canon_and_utf8_exact`,
    `msgpack_err_bin_and_ext_canon_exact`, `msgpack_err_container_canon_and_eof_exact`,
    `msgpack_ext8_len_canon_exact`), strict RFC 3629 UTF-8 span validation (`msgpack_utf8_step_exact`,
    `msgpack_utf8_valid_span_iff`, `msgpack_utf8_rejects_all_four_classes`,
    `msgpack_utf8_accepts_valid_1_2_3_4_byte`), IEEE-754 binary32/binary64 NaN filtering
    (`msgpack_f32_nan_exact`, `msgpack_f64_nan_exact`, `msgpack_err_float_nan_exact`), O(1)-stack iterative
    validator soundness, reusable `!i64-vec` stack cleanliness (`0` steady-state GC allocs via
    `-into`/`-with-stack`), exact container child-count stack push and end-to-end truncated/nested array/map
    and running nested item-budget `-5` enforcement (`msgpack_val_step_stk_pushes_exact_children`,
    `msgpack_container_child_count_end_to_end`, `msgpack_nested_budget_end_to_end`),
    max-depth/max-items/trailing-byte exact error codes and stream propagation
    (`msgpack_val_loop_sound_and_clean`, `msgpack_validate_into_sound_and_clean`,
    `msgpack_err_into_bounds_and_eof`, `msgpack_err_depth_and_budget_exact`,
    `msgpack_err_exact_trailing_and_propagation`, `msgpack_valid_iff_and_neg_bounds`,
    `msgpack_validate_stream_sound_and_err_propagation`), and 11 canonical checked encoders with exact
    decode round-trips (`msgpack_encoder_sizes_exact`, `msgpack_encode_nil_bool_roundtrip`,
    `msgpack_encode_uint_roundtrip`, `msgpack_encode_sint_roundtrip`,
    `msgpack_encode_str_bin_guarded_roundtrip`, `msgpack_encode_container_ext_hdr_roundtrip`,
    `msgpack_encode_float_bits_nan_guarded_roundtrip`), 100% `#print axioms`-audited, plus 69/69
    target-pinned real-production semantic mutant kills via
    [`msgpack mutants`](../bench/verify/msgpack_checked/mutants.sexp); clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 7515/7519 JWS/JWT & Base64URL Auth Codec (`bench/verify/jwt_checked/`):**
  - **Directory / Files:** [`bench/verify/jwt_checked/`](../bench/verify/jwt_checked/) (`JwtCheckedExtracted`, `JwtCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 51
  - **Total Theorems:** 114
  - **Make Target / Notes:** `make verify-jwt-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 65 production roots from
    [`lib/jwt_checked.aln`](../lib/jwt_checked.aln) via
    [`check-lean-extraction.aln --suite jwt-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (37 public / 100 total in `JwtCheckedProof.lean` plus 10 extracted `*_spec` and 4 `*_aval_bridge` theorems in
    `JwtCheckedExtracted.lean`) covering RFC 4648 Section 5 strict unpadded Base64URL bijection,
    trailing-bit non-malleability, error propagation, and exact encode/decode inverse
    (`b64url_char_val_exact`, `b64url_char_val_rejects_illegal`, `b64url_val_char_bijection`,
    `b64url_decoded_len_exact`, `b64url_encoded_len_exact`, `b64url_validate_span_sound`,
    `b64url_non_malleability`, `b64url_decode_error_propagation`, `b64url_encode_error_propagation`,
    `b64url_encode_decode_inverse`), universal `alg:none` impossibility across all `allowed-alg-mask : Int`
    including JSON case and Unicode-escaped variants (`jwt_alg_mask_exact`,
    `jwt_alg_allowed_out_of_range_false`, `jwt_alg_allowed_bit_exact`, `jwt_finish_alg_none_impossible`,
    `jwt_validate_json_object_none_mask_indep`, `json_str_tag_none_all_cases`,
    `jwt_alg_none_json_impossible`, `jwt_alg_none_escaped_impossible`, `jwt_compact_alg_none_impossible`),
    strict RFC 8259 streaming JSON object + RFC 8259 SP/HT/LF/CR whitespace (rejecting VT/FF) + all 13 JWS
    algorithms + RFC 3629 UTF-8 (`jwt_json_alg_errors_exact`, `jwt_json_all_13_algs_exact`,
    `jwt_json_rfc8259_strict_exact`, `jwt_json_ws_rfc8259_exact`, `jwt_utf8_rfc3629_exact`), strict `flags`
    bounds `0..15`, 61-bit fixnum overflow guards, exact segment-based 16 MiB scratch sizing, and universal
    cap monotonicity (`jwt_flags_bounds_exact`, `jwt_size_helpers_61bit_overflow_exact`,
    `jwt_compact_cap_monotone`, `jwt_compact_scratch_sizing_exact`), exact 3-segment compact framing,
    reusable zero-alloc `-into` scratch cleanliness (`jwt_scratch_new_clean`, `jwt_split_compact_exact`,
    `jwt_validate_into_preserves_clean_scratch`, `jwt_validate_into_sound`), wrapper error propagation and
    all 17 exact error codes `-1..-17` (`jwt_wrapper_propagation`, `jwt_all_17_error_codes_pinned`), RFC
    7515 Appendix A.1 vector (`jwt_rfc7515_appendix_a1_exact`), and checked compact encoder round-trip +
    field recovery (`jwt_encode_compact_errors_exact`, `jwt_encode_validate_roundtrip_recovery`), 100%
    `#print axioms`-audited, plus 70/70 target-pinned real-production semantic mutant kills via
    [`jwt mutants`](../bench/verify/jwt_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 9110/9112 HTTP/1.1 Wire & Anti-Smuggling Codec (`bench/verify/http1_checked/`):**
  - **Directory / Files:** [`bench/verify/http1_checked/`](../bench/verify/http1_checked/) (`Http1CheckedExtracted`, `Http1CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 60
  - **Total Theorems:** 88
  - **Make Target / Notes:** `make verify-http1-checked` (also run by `make verify` and `make
    check`; pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 118
    production roots from [`lib/http1_checked.aln`](../lib/http1_checked.aln) via
    [`check-lean-extraction.aln --suite http1-checked`](../bench/verify/check-lean-extraction.aln),
    Init-only Lean 4.36.0 proofs (32 public / 60 total in `Http1CheckedProof.lean` plus 28
    extracted `*_spec` theorems in `Http1CheckedExtracted.lean`). **Universal theorems:** RFC
    9110/9112 token, VCHAR, field-value, CTL rejection, and hex grammar
    (`http1_tchar_rfc9110_exact`, `http1_vchar_exact`, `http1_field_val_byte_rfc9110_exact`,
    `http1_ctl_always_rejected`, `http1_hex_val_exact`), strict flags bounds, metadata error
    cleanliness, undersized-meta rejection, wrapper parity, and reused-meta overwrite
    independence (`http1_flags_bounds_exact`, `http1_flags_out_of_range_rejected`,
    `http1_meta_cleanliness_on_error`, `http1_meta_undersized_rejected`,
    `http1_wrapper_parity_and_propagation`,
    `http1_into_reused_meta_and_nonzero_offset_universal`), anti-smuggling invariants
    (`http1_cl_te_smuggling_impossible`, `http1_duplicate_cl_impossible`,
    `http1_obs_fold_impossible`, `http1_bare_crlf_impossible`,
    `http1_ws_before_colon_impossible`, `http1_http11_host_invariant`,
    `http1_forbidden_chunk_trailer_impossible`), 61-bit `Content-Length` range safety
    (`http1_cl_61bit_range_universal`), HTTP/1.0 TE and duplicate-Host rejection
    (`http1_http10_te_and_dup_host_universal`), RFC 9112 Section 6.1/6.3 response framing
    (`http1_response_body_mode_rfc9112`, rejecting CL/TE on `1xx`/`204` while permitting `TE:
    chunked` and `CL` up to `max-fixnum` on HTTP/1.1 `304` with `body_mode = 0`), streaming
    trailing-CR EOF vs bare CR/LF (`http1_crlf_streaming_eof_universal`), bracketed-`Host`
    gating through `host-ipv6-valid?` and ambiguous-numeric `Host` rejection
    (`http1_host_bracket_ipv6_universal`), universal `parse-cl` cap monotonicity (within
    `http1_cap_monotonicity`), universal request-target `#` byte/scanner rejection and RFC
    9112 Section 4 status-line rules (12-byte bare acceptance, short/non-SP `-5`, and digit
    bounds; within `http1_target_host_and_chunk_ext_strict`), and encoder error-unchanged
    safety (`http1_encoders_unchanged_on_error`). **Concrete end-to-end / witness theorems:**
    all 15 exact error codes `-1..-15` (`http1_all_15_error_codes_exact`), case-insensitive
    header classification (`http1_case_insensitive_classification_exact`), concrete RFC 3986
    IPv6 grammar, malformed IPv6, ambiguous-numeric `Host`, and valid IPv4/IPv6/DNS examples
    (`http1_host_ipv6_and_numeric_witnesses`), RFC 9112 Section 7.1.1 chunk extensions,
    request-target/Host examples, truncated-version `-4`, and reason-phrase CTL/DEL/obs-text
    witnesses (within `http1_target_host_and_chunk_ext_strict`), nonzero-offset spans (within
    `http1_into_reused_meta_and_nonzero_offset_universal`), valid messages including 12-byte
    bare status lines (`http1_end_to_end_valid_messages`), 61-bit fixnum size-helper boundary
    checks (`http1_size_helpers_61bit_overflow_exact`), and 4 canonical checked `-into`
    encoder round-trip witnesses (`http1_encode_validate_roundtrip_recovery`); 100% `#print
    axioms`-audited, plus 107/107 target-pinned strictly non-equivalent real-production
    semantic mutant kills via
    [`http1 mutants`](../bench/verify/http1_checked/mutants.sexp);
    clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 3986 URI/URL & Anti-SSRF Codec (`bench/verify/uri_checked/`):**
  - **Directory / Files:** [`bench/verify/uri_checked/`](../bench/verify/uri_checked/) (`UriCheckedExtracted`, `UriCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 62
  - **Total Theorems:** 105
  - **Make Target / Notes:** `make verify-uri-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 85 production roots from
    [`lib/uri_checked.aln`](../lib/uri_checked.aln) via
    [`check-lean-extraction.aln --suite uri-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (38 public / 81 total in `UriCheckedProof.lean` plus 14 `*_spec` and 10 `*_aval_bridge` theorems in
    `UriCheckedExtracted.lean`). **Universal theorems:** metadata error clearing, flags `0..31` bounds,
    direct `-into` soundness, wrapper propagation, cap monotonicity, reused-metadata overwrite independence
    and nonzero-offset span bounds, and 61-bit fixnum range safety (`uri_meta_fail_clears_all_spans`,
    `uri_flags_bounds_exact`, `uri_validate_into_sound`, `uri_wrapper_propagation`, `uri_cap_monotonicity`,
    `uri_validate_into_reused_and_spans_universal`, `uri_61bit_range_safety_universal`), RFC 3986
    unreserved/illegal-byte classification and backslash/CTL/SP/non-ASCII rejection (`uri_unreserved_exact`,
    `uri_illegal_byte_exact`, `uri_backslash_ctl_impossibility`), dangerous-scheme impossibility for
    `javascript`/`data`/`file`/`gopher`/`vbscript` over arbitrary trailing bytes and all
    `allowed-scheme-mask : Int` (`uri_dangerous_scheme_universal`,
    `uri_dangerous_scheme_prefix_impossibility`), mandatory-`//` authority for network schemes
    (`uri_mandatory_authority_universal`), ambiguous numeric/hex/octal and `%` in `reg-name` host rejection
    across all schemes (`uri_ambiguous_numeric_host_universal`), `@`-userinfo anti-SSRF
    (`uri_userinfo_at_ssrf_universal`), and path-traversal segment rejection
    (`uri_path_traversal_universal`). **Concrete end-to-end / witness theorems:** metadata init and scheme
    masks (`uri_meta_new_exact`, `uri_scheme_mask_exact`, `uri_scheme_allowed_exact`), percent-encoding
    grammar (`uri_validate_pct_exact`), scheme classification and dangerous-scheme examples
    (`uri_scheme_classify_exact`, `uri_dangerous_scheme_impossibility`), IPv4/IPv6-only/LDH/port examples
    (`uri_ipv4_strict_sound`, `uri_ipv6_strict_sound`, `uri_hostname_ldh_strict_sound`,
    `uri_port_strict_sound`), anti-SSRF, traversal, mandatory-authority, numeric/percent-host, and
    nonzero-offset witnesses (`uri_userinfo_at_ssrf_impossibility`, `uri_path_traversal_impossibility`,
    `uri_mandatory_authority_witnesses`, `uri_host_last_label_numeric_exact`,
    `uri_ambiguous_host_witnesses`, `uri_validate_into_nonzero_offset_witnesses`), all 15 exact error codes
    `-1..-15` and 61-bit boundary checks (`uri_all_15_error_codes_pinned`,
    `uri_size_helpers_61bit_overflow_exact`), and canonical percent + origin URI checked encoder validation
    and 12-slot metadata round-trip recovery (`uri_pct_encode_canonical_exact`,
    `uri_encode_origin_errors_exact`, `uri_end_to_end_structural_validation`,
    `uri_encode_origin_roundtrip_recovery`); 100% `#print axioms`-audited, plus 75/75 target-pinned strictly
    non-equivalent real-production semantic mutant kills via
    [`uri mutants`](../bench/verify/uri_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 7468 PEM Armor & Non-Malleable Base64 Codec (`bench/verify/pem_checked/`):**
  - **Directory / Files:** [`bench/verify/pem_checked/`](../bench/verify/pem_checked/) (`PemCheckedExtracted`, `PemCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 41
  - **Total Theorems:** 75
  - **Make Target / Notes:** `make verify-pem-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 93 production roots from
    [`lib/pem_checked.aln`](../lib/pem_checked.aln) via
    [`check-lean-extraction.aln --suite pem-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (25 public / 59 total in `PemCheckedProof.lean` plus 12 extracted `*_spec` and 4 `*_aval_bridge` theorems in
    `PemCheckedExtracted.lean`, proving termination of all 18 recursive loops). **Universal theorems:**
    metadata init, RFC 4648 Standard Base64 bijection and illegal-byte rejection, non-malleable zero
    trailing pad bits `-10`, `flags` `0..15` bounds, undersized-meta rejection, reused-metadata overwrite
    independence, wrapper propagation (`pem_meta_new_exact`, `pem_b64_std_bijection_universal`,
    `pem_b64_trailing_bits_impossibility_universal`, `pem_flags_bounds_universal`,
    `pem_validate_into_undersized_meta_universal`, `pem_validate_into_reused_overwrite_universal`,
    `pem_wrapper_propagation_universal`), exact BEGIN/END label-mismatch impossibility `-7`, strict
    uppercase ASCII RFC 7468 Section 3 label profile (`A-Z`, `0-9`, single interior SP or `-`) allowlist
    `-8` and classifier `1..9`, 61-bit fixnum range safety, `max-pem`/`max-der` cap monotonicity including
    split-`-----END`, destination-unchanged error safety on `pem-encode-into`/`pem-decode-into`, and
    universal termination/fuel-independence for all 6 fast-path loops
    (`pem_label_mismatch_impossibility_universal`, `pem_label_allowlist_and_classifier_universal`,
    `pem_validate_label_disallowed_universal`, `pem_61bit_fixnum_range_safety_universal`,
    `pem_cap_monotonicity_universal`, `pem_encode_into_error_unchanged_universal`,
    `pem_decode_into_error_unchanged_universal`, `pem_match_str_loop_terminates_universal`,
    `pem_val_line64_ok_terminates_universal`, `pem_val_lines64_loop_terminates_universal`,
    `pem_dec4_flat_terminates_universal`, `pem_copy_str_loop_terminates_universal`,
    `pem_enc3_flat_terminates_universal`). **Concrete end-to-end / witness theorems:** all 13 exact error
    codes `-1..-13`, RFC 7468 labels/flags/multi-PEM stepping, streaming `pem-decode-into` byte recovery,
    full `pem-encode-into -> pem-validate-into -> pem-decode-into` round-trip recovery including 64-col
    SWAR+LUT lines, and fast-path edge cases (`pem_all_13_error_codes_pinned_witnesses`,
    `pem_rfc7468_labels_and_flags_witnesses`, `pem_decode_into_byte_recovery_witnesses`,
    `pem_encode_validate_decode_roundtrip_witnesses`, `pem_fast_path_edge_cases_witnesses`); 100%
    `#print axioms`-audited, plus 83/83 target-pinned strictly non-equivalent real-production semantic
    mutant kills via [`pem mutants`](../bench/verify/pem_checked/mutants.sexp);
    clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 5280 X.509 v3 DER Certificate Anti-CVE Codec (`bench/verify/x509_checked/`):**
  - **Directory / Files:** [`bench/verify/x509_checked/`](../bench/verify/x509_checked/) (`X509CheckedExtracted`, `X509CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 57
  - **Total Theorems:** 90
  - **Make Target / Notes:** `make verify-x509-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 125 production roots from
    [`lib/x509_checked.aln`](../lib/x509_checked.aln) via
    [`check-lean-extraction.aln --suite x509-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (22 public / 55 total in `X509CheckedProof.lean` plus 16 extracted `*_spec` and 19 `*_aval_bridge` theorems in
    `X509CheckedExtracted.lean`). **Universal theorems:** metadata init/clearing, `flags` `0..7` bounds, DER
    length, universal-tag (forbidding X.680 reserved `0x0F`, constructed universal primitives `0x2C`/`0x25`,
    and primitive `0x10`/`0x11`), and schema-less DER primitive content non-malleability (BOOLEAN
    `0x00`/`0xFF`, minimal INTEGER & ENUMERATED `0x0A`, BIT STRING, NULL, OID, RELATIVE-OID `0x0D`, RFC 3629
    non-NUL UTF8String, NumericString `0x12`, X.680 PrintableString, ITU-T T.61 TeletexString `0x14`
    repertoire with diacritic+base pairing rejecting unassigned `0x23`/NUL/DEL/C1/`0xFF`, IA5/Visible
    strings, BMPString `0x1E` non-NUL/non-surrogate UTF-16BE scalars, and UniversalString `0x1C`
    non-NUL/non-surrogate UCS-4 scalars `<= U+10FFFF`; schema-dependent open-type `SET OF` order inside
    opaque `0x31` and fractional time syntax require schema knowledge and are outside schema-less checking),
    undersized-meta rejection, reused-metadata overwrite independence, explicit v1 `[0] 0` &
    `FLAG-REQUIRE-V3` rejection `-6`, byte-exact `tbs.signature == outer.signatureAlgorithm`
    algorithm-substitution impossibility `-7`, structural `O(n)` DER `Name` RDN `SET OF` X.690 Section 11.6
    non-decreasing byte ordering + strict RFC 3629 UTF-8 / character-repertoire & scalar validity + Subject
    NUL rejection (UTF8/Numeric/Printable/Teletex/IA5/Visible/BMP/Universal strings) + non-empty `issuer` +
    empty-`subject` critical-SAN + `AlgorithmIdentifier` parameter validation `-5`, v1/v2 extension &
    unique-ID version gating `-8`, strict positive `<= 20`-octet DER serial numbers `-9`, RFC 5280
    `Validity` calendar/leap-year & `notBefore <= notAfter` chronological enforcement `-10`,
    `BasicConstraints` DER default & `pathLen` coherence `-12`, canonical X.690 Section 11.2.2 `KeyUsage`
    NamedBitList bits `0..8` & `keyCertSign`/`pathLen` coherence `-13`, fail-closed critical extensions
    recognizing and validating only `{BasicConstraints, KeyUsage, SAN, EKU}` `-14`, deep DER `GeneralName`
    checks (rejecting constructed `0xA2`/`0xA7`, validating `directoryName` via `validate-name`, `otherName`
    OID+`[0]` with schema-less primitive checks, `ediPartyName` optional `[0]`+mandatory `[1]`,
    bounded-depth `x400Address` incl. depth-first empty constructed rejection, printable ASCII
    `rfc822Name`/`URI`, CVE-2009-2408 SAN `dNSName` NUL-byte impossibility & `{4, 16}` `iPAddress` lengths)
    `-15`, 61-bit fixnum range safety, cap monotonicity, and wrapper propagation (`x509_meta_new_exact`,
    `x509_meta_fail_clears_all_spans`, `x509_flags_bounds_exact`,
    `x509_der_read_len_nonmalleable_universal`, `x509_validate_into_undersized_meta_universal`,
    `x509_validate_into_reused_overwrite_universal`, `x509_version_explicit_v1_and_reqv3_universal`,
    `x509_alg_substitution_impossibility_universal`, `x509_name_and_alg_id_strict_universal`,
    `x509_v1_v2_version_gated_fields_universal`, `x509_serial_strict_universal`,
    `x509_validity_inverted_and_calendar_universal`, `x509_basic_constraints_rules_universal`,
    `x509_key_cert_sign_without_ca_universal`, `x509_unknown_critical_ext_universal`,
    `x509_san_nul_cve_2009_2408_and_ip_universal`, `x509_61bit_range_safety_universal`,
    `x509_cap_monotonicity_universal`, `x509_wrapper_propagation_universal`). **Concrete end-to-end /
    witness theorems:** all 15 exact error codes `-1..-15` incl. duplicate extension OID `-11`, valid v1/v3
    CA & leaf certificates across all 16 metadata slots, and checked DER builder round-trips +
    error-unchanged destination safety (`x509_all_15_error_codes_pinned`,
    `x509_end_to_end_valid_certs_witnesses`, `x509_encoders_roundtrip_and_untouched_witnesses`);
    100% `#print axioms`-audited, plus 102/102 target-pinned strictly non-equivalent real-production
    semantic mutant kills via [`x509 mutants`](../bench/verify/x509_checked/mutants.sexp);
    clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 9052 / RFC 9053 / RFC 8392 COSE_Sign1, COSE_Mac0 & CWT Claims Anti-CVE Codec (`bench/verify/cose_checked/`):**
  - **Directory / Files:** [`bench/verify/cose_checked/`](../bench/verify/cose_checked/) (`CoseCheckedExtracted`, `CoseCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 41
  - **Total Theorems:** 47
  - **Make Target / Notes:** `make verify-cose-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 107 production roots from
    [`lib/cose_checked.aln`](../lib/cose_checked.aln) via
    [`check-lean-extraction.aln --suite cose-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (30 public / 36 total in `CoseCheckedProof.lean` plus 10 extracted `*_spec` and 1 `*_aval_bridge` theorems in
    `CoseCheckedExtracted.lean`). **Universal theorems:** stale-slot metadata clearing, strict `flags`
    `0..15` and `alg-mask` `1..1023` rejection, OOB span / `max-payload` and empty-input rejection, 61-bit
    fixnum packing bounds, algorithm bitset bounds & round-trip, `COSE_Sign1` forbidding MAC algorithms and
    `COSE_Mac0` forbidding signature algorithms, disallowed-alg `-9` rejection, exact signature/MAC
    byte-length characterization per algorithm, RFC 8949 canonical float16 NaN sign-bit rejection
    (`0xfe00`), unprotected `alg` & `crit` prohibition, protected `crit` gating without `FLAG-ALLOW-CRIT`,
    16 MiB encoder wire-cap enforcement, and destination-unchanged error safety on
    `cose-encode-{sig,mac}-structure-into`, `cose-encode-sign1-into`, and `cose-encode-mac0-into`
    (`cose_meta_fail_clears_stale_slots`, `cose_validate_invalid_flags_rejected`,
    `cose_validate_invalid_alg_mask_rejected`, `cose_validate_oob_span_or_max_payload_rejected`,
    `cose_validate_empty_input_rejected`, `cose_pack_fix61_bounds`, `cose_alg_bit_bounds_and_roundtrip`,
    `cose_sign1_forbids_mac_algs`, `cose_mac0_forbids_sig_algs`, `cose_disallowed_alg_rejected_with_neg9`,
    `cose_alg_sig_len_exact_characterization`, `cose_float16_canon_nan_rejects_neg_nan`,
    `cose_unprot_alg_and_crit_forbidden`, `cose_prot_crit_forbidden_without_flag`,
    `cose_encode_sig_mac_error_leaves_dst_untouched`, `cose_encode_total_16m_wire_cap`,
    `cose_encode_sign1_error_leaves_dst_untouched`, `cose_encode_mac0_error_leaves_dst_untouched`).
    **Concrete end-to-end / witness theorems:** valid ES256/EdDSA `COSE_Sign1`, HMAC-256 `COSE_Mac0`,
    deterministic CWT claims map, negative float16 NaN rejection, header shadowing & unprotected `alg` CVE,
    alg confusion & bad signature length CVE, forbidden `crit` & detached payload rejection, and canonical
    `Sig_structure`/`MAC_structure`/`COSE_Sign1`/`COSE_Mac0` encoder round-trips
    (`witness_valid_es256_sign1`, `witness_valid_eddsa_sign1`, `witness_valid_hmac256_mac0`,
    `witness_valid_cwt_claims_map`, `witness_float16_nan_0xfe00_rejected`,
    `witness_cve_header_shadowing_and_unprot_alg`, `witness_cve_alg_confusion_and_bad_sig_len`,
    `witness_cve_forbidden_crit_and_detached_payload`, `witness_encode_sig_structure_roundtrip`,
    `witness_encode_mac_structure_roundtrip`, `witness_encode_sign1_roundtrip`,
    `witness_encode_mac0_roundtrip`); 100% `#print axioms`-audited, plus 88/88 target-pinned strictly
    non-equivalent real-production semantic mutant kills via
    [`cose mutants`](../bench/verify/cose_checked/mutants.sexp). Scope note:
    `FLAG-VALIDATE-CWT` (bit 4) enforces the integer-keyed structural deterministic CBOR CWT map profile
    (strictly canonical integer claim keys per RFC 8392/8949, rejecting text claim keys with `-10`;
    skipped when payload is detached `nil`); callers must still validate semantic claim value types (such as
    numeric `exp`/`nbf`/`iat`), clock bounds, and cryptographic signature/MAC verification; clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 7578 / RFC 2046 `multipart/form-data` Anti-CVE Codec (`bench/verify/multipart_checked/`):**
  - **Directory / Files:** [`bench/verify/multipart_checked/`](../bench/verify/multipart_checked/) (`MultipartCheckedExtracted`, `MultipartCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 57
  - **Total Theorems:** 69
  - **Make Target / Notes:** `make verify-multipart-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 110 production roots from
    [`lib/multipart_checked.aln`](../lib/multipart_checked.aln) via
    [`check-lean-extraction.aln --suite multipart-checked`](../bench/verify/check-lean-extraction.aln),
    Init-only Lean 4.36.0 proofs (34 public / 46 total in `MultipartCheckedProof.lean` plus 12 extracted
    `*_spec` and 11 `*_aval_bridge` theorems in `MultipartCheckedExtracted.lean`). **Universal theorems:** strict `flags` `0..15`
    characterization, RFC 2046 `bcharsnospace`/`bchars` byte-class characterization, boundary `1..70` length
    bounds & all-`bchar` validity, `meta-fail` stale-slot clearing and bad-flags hygiene, filename
    path-traversal & control/separator byte rejection (`.` / `..` / `/` / `\` / `:` / `"` / NUL / CTL ->
    `-10`), RFC 5987 `filename*`/`name*` extension-parameter rejection, RFC 7578 Section 4.7
    `Content-Transfer-Encoding` smuggling impossibility `-13`, `obs-fold` and CTL header rejection `-8`,
    strict CRLF rejection of bare CR and bare LF `-5`, O(1) 64-byte RFC 2046 Section 5.1.1 delimiter
    transport-padding cap `-5`, stale part-table clearing on failure and shorter re-index, bounded part-body
    length cap `-12`, O(1) encoder destination-capacity check before body scanning `-14`, and
    destination-unchanged error safety on `mp-encode-part-into` and `mp-encode-close-into`
    (`mp_flags_valid_iff`, `mp_bchar_rfc2046_iff`, `mp_boundary_valid_bounds`,
    `mp_boundary_valid_all_bchar`, `meta_fail_hygiene`, `mp_validate_bad_flags_clears_meta`,
    `mp_filename_safe_rejects_bad_byte`, `mp_filename_safe_rejects_dot_and_dotdot`,
    `cd_apply_unsafe_filename_rejects_neg10`, `parse_one_hdr_cte_smuggling_impossible`,
    `parse_one_hdr_obs_fold_and_ctl_rejects_neg8`, `strict_crlf_rejects_bare_cr_and_bare_lf`,
    `mp_encode_part_error_leaves_dst_untouched`, `mp_encode_close_error_leaves_dst_untouched`,
    `cd_apply_ext_param_star_rejected`, `fail_out_clears_part_table`, `clear_tail_parts_clears_unused`,
    `part_body_len_bounded_cap_zero_neg12`, `finish_delim_line_rejects_over_64_lws`,
    `mp_encode_part_undersized_dst_rejects_neg14`). **Concrete end-to-end / witness theorems:** valid field
    & file part indexing, `Content-Type` boundary extraction, path-traversal `-10`, duplicate
    `Content-Disposition` `-9`, `obs-fold` `-8`, `Content-Transfer-Encoding` `-13`, bare CR/LF `-5`, 64-byte
    delimiter transport-padding accept & 65-byte `-5` reject, preamble/epilogue caps `-3`/`-4`,
    `max-parts`/`max-part-bytes` caps `-6`/`-12`, canonical `mp-encode-part-into`/`mp-encode-close-into`
    round-trip & boundary-injection rejection `-14`, RFC 5987 `filename*`/`name*` rejection, stale table
    clearing on shorter re-index and error, and bounded body scan exact/over-cap witnesses
    (`witness_valid_multipart_field_and_file_index`, `witness_extract_boundary_content_type`,
    `witness_path_traversal_rejected_neg10`, `witness_dup_cd_rejected_neg9`,
    `witness_obs_fold_rejected_neg8`, `witness_cte_rejected_neg13`, `witness_bare_cr_and_lf_rejected_neg5`,
    `witness_preamble_and_epilogue_caps_neg3_neg4`, `witness_max_parts_and_max_part_bytes_neg6_neg12`,
    `witness_encode_part_close_roundtrip_and_injection`,
    `witness_rfc5987_filename_star_and_name_star_rejected`, `witness_stale_table_cleared_shorter_and_error`,
    `witness_bounded_body_scan_exact_and_over`, `witness_delim_lws_64_accept_65_reject`); 100%
    `#print axioms`-audited, plus 93/93 target-pinned strictly non-equivalent real-production semantic
    mutant kills via
    [`multipart mutants`](../bench/verify/multipart_checked/mutants.sexp);
    clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 4251/4253/4252/5656/8332/8709 SSHv2 Anti-CVE Codec (`bench/verify/ssh_checked/`):**
  - **Directory / Files:** [`bench/verify/ssh_checked/`](../bench/verify/ssh_checked/) (`SshCheckedExtracted`, `SshCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 54
  - **Total Theorems:** 67
  - **Make Target / Notes:** `make verify-ssh-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 103 production roots from
    [`lib/ssh_checked.aln`](../lib/ssh_checked.aln) via
    [`check-lean-extraction.aln --suite ssh-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (33 public / 46 total in `SshCheckedProof.lean` plus 6 `*_spec` and 15 `*_aval_bridge` theorems in
    `SshCheckedExtracted.lean`). **Universal theorems:** `flags`/block-size/MAC-length bounds, 61-bit
    bounded addition, metadata init and stale-slot clearing, Terrapin (CVE-2023-48795) strict-KEX message
    allowlist and disallowed-message rejection, binary packet oversize/alignment/ETM-AEAD-alignment/padding
    rejection, banner truncation & `softwareversion` hyphen prohibition, `ssh-rsa` pubkey vs `rsa-sha2-*`
    signature algorithm separation & legacy `ssh-rsa` signature rejection without flag, ECDSA empty-curve
    rejection, `none` cipher/MAC downgrade impossibility & namelist scanning, canonical non-minimal `mpint`
    rejection, and error-unchanged destination safety + packet alignment + string-size bounds on checked
    encoders (`ssh_flags_valid_iff`, `ssh_block_size_valid_iff`, `ssh_mac_len_valid_iff`,
    `ssh_add_bounded_no_overflow`, `ssh_meta_new_hygiene`, `ssh_meta_fail_clears_stale_slots`,
    `ssh_strict_kex_msg_allowed_iff`, `ssh_terrapin_strict_kex_rejects_disallowed`,
    `ssh_packet_framing_rejects_oversize`, `ssh_packet_framing_rejects_bad_len_or_align`,
    `ssh_packet_etm_aead_alignment`, `ssh_packet_framing_rejects_bad_padding`,
    `ssh_banner_truncated_returns_m2`, `ssh_banner_softwareversion_forbids_hyphen`,
    `ssh_pubkey_accepts_ssh_rsa_rejects_rsa_sha2`, `ssh_sig_rejects_legacy_ssh_rsa_without_flag`,
    `ssh_none_alg_downgrade_impossible`, `ssh_finish_namelist_tok_marks_none`, `ssh_scan_nl_detects_none`,
    `ssh_mpint_canonical_rejects_non_minimal`, `ssh_encoders_error_leaves_dst_untouched`,
    `ssh_encode_packet_size_aligned`, `ssh_ecdsa_pubkey_empty_curve_rejects_m13`,
    `ssh_encode_string_size_bounded`). **Concrete end-to-end / witness theorems:** banner smuggling,
    strict-KEX, KEXINIT, `none`-cipher downgrade, Ed25519/ECDSA-P256 public keys & signatures, weak
    RSA-1024/legacy `ssh-rsa` rejection, and checked encoder round-trips
    (`witness_banner_valid_and_smuggling_rejected`, `witness_packet_valid_and_terrapin_strict_kex`,
    `witness_kexinit_valid_openssh_strict_kex`, `witness_kexinit_none_cipher_downgrade_rejected`,
    `witness_ed25519_pubkey_and_sig_valid`, `witness_ecdsa_p256_pubkey_and_sig_valid`,
    `witness_weak_rsa1024_and_legacy_ssh_rsa_rejected`, `witness_encode_banner_and_packet_roundtrip`,
    `witness_encode_ed25519_pubkey_and_string_roundtrip`); 100% `#print axioms`-audited, plus 106/106
    target-pinned strictly non-equivalent real-production semantic mutant kills via
    [`ssh mutants`](../bench/verify/ssh_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked System V gABI ELF64 Anti-CVE Loader Codec (`bench/verify/elf_checked/`):**
  - **Directory / Files:** [`bench/verify/elf_checked/`](../bench/verify/elf_checked/) (`ElfCheckedExtracted`, `ElfCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 101
  - **Total Theorems:** 201
  - **Make Target / Notes:** `make verify-elf-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 82 production roots from
    [`lib/elf_checked.aln`](../lib/elf_checked.aln) via
    [`check-lean-extraction.aln --suite elf-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (83 public / 183 total in `ElfCheckedProof.lean` plus 12 `*_aval_bridge` theorems and 6 `*_spec` theorems in
    `ElfCheckedExtracted.lean`: 4 for the `elf64-validate` and encoder loops and 2,
    `elf_checked_kimg_pair_scan_spec` and `elf_checked_kimg_scan_spec`, for the kernel-image loops;
    each is a mechanically emitted well-formedness artifact that restates only its `rem >= 0` precondition).
    **Universal theorems:** `flags` bounds, metadata stale-slot clearing, `u64` 61-bit fixnum overflow
    safety and range bounds, exact power-of-2 alignment & `p_align` congruence predicates, W^X
    `PT_LOAD`/`PT_GNU_STACK`/`PT_GNU_RELRO` and cross-segment page-W^X conflict impossibility (including
    3-load page-W^X accumulation and `p_vaddr`+exact `p_memsz == table_size` tie-in), `ET_DYN` & flag-gated
    `PT_GNU_STACK` requirement, pairwise-disjoint ascending `PT_LOAD` scanning soundness,
    `PT_INTERP`/`PT_TLS`/`PT_PHDR`/`PT_DYNAMIC` security, section-header security, error-unchanged
    destination safety on checked ELF64 encoders, and end-to-end validator phase composition
    (`elf64_flags_bounds_exact`, `elf64_meta_fail_clears_all_slots`, `elf64_read_u64_safe_61bit_bounds`,
    `elf64_pow2_iff_exact_pow2`, `elf64_load_align_ok_spec`, `elf64_wx_forbidden_and_gnu_relro_spec`,
    `elf64_page_wx_conflict_impossible`, `elf64_et_dyn_and_flag_require_gnu_stack`,
    `elf64_scan_phdrs_pt_load_ascending_sound`, `elf64_validate_other_phdr_security`, `elf64_shdr_security`,
    `elf64_encoders_error_leave_dst_untouched`, `elf64_validate_after_ehdr`, `elf64_validate_of_phdr_fail`,
    `elf64_validate_of_shdr_fail`, `elf64_validate_of_all_ok`, `elf64_phdr_vaddr_memsz_tiein_spec`,
    `elf64_scan_phdrs_three_load_page_wx_accum`). **Kernel-image profile (`elf64-validate-kernel-image`, all
    u64 fields as 32-bit `(hi, lo)` limbs so high-half VAs such as `0xffffffff80000000` validate inside
    61-bit fixnums):** exact limb/page arithmetic specs, a carry-folded file-range check, 61-bit fixnum
    safety of every limb intermediate, and loop soundness (`kimg_page_spec`, `kimg_last_page_spec`,
    `kimg_file_in_spec`, `kimg_limb_arith_61bit`, `kimg_in_span_spec`, `kimg_load_file_rc_sound`,
    `kimg_load_span_rc_sound`, `kimg_pair_rc_sound`, `kimg_pair_scan_sound`, `kimg_phdr_rc_sound`,
    `kimg_scan_sound`, `kimg_ehdr_rc_sound`, `kimg_accept_core`) and accepted-image theorems for a valid
    ELF64 kernel header, `p_filesz <= p_memsz`, in-file ranges, System V gABI
    `p_offset % p_align == p_vaddr % p_align` plus `p_paddr % 4096 == p_vaddr % 4096` and 4 KiB granule
    alignment, page-rounded VA/PA spans without 64-bit wraparound, canonical 48-bit low/high VA halves
    without crossing the hole, low PA range, per-segment W^X, virtual-page and physical-page (`p_paddr`)
    disjointness across all `PT_LOAD` pairs, and a file-backed `PF_R|PF_X` entry segment with `p_flags == 5`
    (`elf64_kernel_valid_ehdr`, `elf64_kernel_load_filesz_le_memsz`, `elf64_kernel_load_file_range`,
    `elf64_kernel_load_granule_alignment`, `elf64_kernel_load_wx`,
    `elf64_kernel_load_rounded_spans_no_wrap`, `elf64_kernel_load_canonical_va`, `elf64_kernel_load_low_pa`,
    `elf64_kernel_va_page_disjoint`, `elf64_kernel_pa_page_disjoint`, `elf64_kernel_wx_no_shared_page`,
    `elf64_kernel_entry_file_backed_exec`), a boxed-to-typed correspondence proving that the extracted
    guarded `AVal` root never faults and equals the typed root for any fuel `>= 129`
    (`elf64_kernel_boxed_root_eq_typed`), with positive 1/2/3-load low/high-half x86-64 and AArch64 kernel
    witnesses, ignored `PT_NOTE`/`PT_GNU_STACK` headers and a nonzero `pos` span, and exact `-1..-16`
    negative witnesses including execute-only entry text and carry-folded file ranges at
    `p_offset = 0x0fffffffffffffff` (`witness_kernel_positive_x86_64`, `witness_kernel_positive_aarch64`,
    `witness_kernel_positive_flanked_and_pos`, `witness_kernel_neg_*`). **Concrete end-to-end / witness
    theorems:** all 13 exact error codes `-1..-13` (args/flags/caps, ident/truncation, type/machine/version,
    Ehdr sizes/`SHN_LORESERVE`, table OOB/`shstrndx`/`u64` overflow, segment bounds/user-VA, W^X & page-W^X
    & `GNU_STACK`/`GNU_RELRO`, `p_align` congruence, overlapping `PT_LOAD`, missing load/bad entry,
    `PT_INTERP` traversal, `PT_TLS`/`PT_PHDR`/`PT_DYNAMIC`/duplicate stack, `SHT_NULL`/section security),
    `ET_EXEC` other-phdrs & EOF, encoder-validator minimal exec round-trip, `aa-buf` & `shdr` encoder
    bounds, and rich LE/BE valid ELF64 binaries (`witness_err_neg1_args_flags_caps` ..
    `witness_err_neg13_shdr_security`, `witness_encoders_and_minimal_exec_roundtrip`,
    `witness_valid_rich_le_and_be_elfs`, `witness_et_exec_other_phdrs_and_eof`,
    `witness_encoders_aa_buf_and_shdr_bounds`); 100% `#print axioms`-audited, plus a 45-image runtime kernel
    corpus (including a 64-`PT_LOAD` image and a `pos = 7` subspan) and 167/167 target-pinned strictly
    non-equivalent real-production semantic mutant kills via
    [`elf mutants`](../bench/verify/elf_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 2083 PNG Anti-CVE Header & Chunk Codec (`bench/verify/png_checked/`):**
  - **Directory / Files:** [`bench/verify/png_checked/`](../bench/verify/png_checked/) (`PngCheckedExtracted`, `PngCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 30
  - **Total Theorems:** 46
  - **Make Target / Notes:** `make verify-png-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 53 typed production roots from
    [`lib/png_checked.aln`](../lib/png_checked.aln) via
    [`check-lean-extraction.aln --suite png-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs with `0` `AValModel` and `0` `eval*_eq` (20 public / 36 total in `PngCheckedProof.lean`
    plus 2 extracted `*_spec` termination theorems `png_checked_crc32_loop_spec` and
    `png_checked_scan_chunks_loop_spec` plus 8 `*_aval_bridge` theorems in `PngCheckedExtracted.lean`). **Universal theorems (19 + 2
    `*_spec`):** `flags` `0..31` bounds and CRC default-on/override policy
    (`png_flags_and_crc_policy_exact`), 61-bit fixnum and BE32 bounds safety
    (`png_fixnum61_and_be32_bounds_safe`), undersized-meta (`png-meta-new`, `png-meta-rc`,
    `png-parse-ihdr-into`, `png-validate-into`) and dirty reused-meta overwrite hygiene
    (`png_meta_undersized_and_reuse_hygiene`), bad-args `-1` and 8-byte PNG signature `-2` rejection
    (`png_validate_bad_args_and_magic_sig_rejected`), chunk framing length `<= 2^31-1`, ASCII alpha type,
    RFC 2083 s3.3 reserved bit on 3rd type byte `(t2 & 32) == 0`, and truncation rejection
    (`png_chunk_frame_len_alpha_and_trunc_rejected`), exhaustive RFC 2083 `(color_type, bit_depth)` matrix
    and `bpp` (`png_ct_bd_exhaustive_matrix_and_bpp`), overflow-free decoded-bytes arithmetic for both
    non-interlaced (`interlace = 0`) and exact O(1) 7-pass Adam7 (`interlace = 1`)
    (`png_decoded_bytes_overflow_free_safe`), universal exact 7-pass RFC 2083 Adam7 specification
    `adam7DecodedBytesSpec` equivalence with 61-bit and `maxDec` capping
    (`png_adam7_decoded_bytes_exact_spec`), IHDR pixel and decoded-bytes bomb caps plus `meta[5]` interlace
    population (`png_ihdr_pixel_and_decoded_bomb_caps`), PLTE ordering/multiplicity/color-type prohibitions
    (`png_plte_rules_and_prohibitions`), tRNS rules and prohibitions (`png_trns_rules_and_prohibitions`),
    unknown critical chunk and duplicate IHDR rejection (`png_unknown_critical_and_dup_ihdr_rejected`),
    ancillary chunk bomb and DoS caps (`png_ancillary_bomb_and_dos_caps_rejected`), DoS cap monotonicity
    (`png_scan_chunks_dos_cap_monotonicity`), IEEE 802.3 CRC-32 and frame mismatch exactness
    (`png_crc32_and_frame_mismatch_exact`), IEND/IDAT/zero-byte-IDAT/trailing-byte rules
    (`png_scan_chunks_iend_idat_and_trailing_rules`), non-IDAT scanner-state transition step pinning 1-entry
    PLTE, sticky `has-trns`, and `meta[5]` preservation (`png_scan_chunks_state_step_universal`), wrapper
    propagation (`png_validate_wrapper_propagation`), and error-unchanged destination safety on
    `png-encode-1x1-rgba-into` (`png_encode_1x1_rgba_error_leaves_dst_untouched`). **Concrete end-to-end
    witness theorem (1):** 1x1 RGBA8 `0xAA`-buffer encoder output with `dst_off = 7` canary hygiene and full
    end-to-end `png-validate-into` evaluation returning `[73, 1, 1, 8, 6, 0, 5, 3, 16, 0]`
    (`png_encode_1x1_rgba_roundtrip_and_0xAA_hygiene`); 100% `#print axioms`-audited, plus 101/101
    target-pinned strictly non-equivalent real-production semantic mutant kills and 500,000-iteration
    differential/property fuzzing (`0` violations) via
    [`png mutants`](../bench/verify/png_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked POSIX ustar + PAX Tar Anti-CVE Codec (`bench/verify/tar_checked/`):**
  - **Directory / Files:** [`bench/verify/tar_checked/`](../bench/verify/tar_checked/) (`TarCheckedExtracted`, `TarCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 53
  - **Total Theorems:** 71
  - **Make Target / Notes:** `make verify-tar-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 89 production roots from
    [`lib/tar_checked.aln`](../lib/tar_checked.aln) via
    [`check-lean-extraction.aln --suite tar-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (28 public / 46 total in `TarCheckedProof.lean` with `0` `AValModel` references, plus 12 `*_aval_bridge` theorems and 13
    extracted `*_spec` termination theorems in `TarCheckedExtracted.lean` which carries
    `variable [AValModel]` for byte-vector builtins; `0 eval*_eq`). **Universal theorems (13 + 13
    `*_spec`):** flags `0..15` bounds, metadata failure clearing across all 8 slots, invalid
    args/bounds/undersized-meta rejection, 61-bit fixnum size and 512-byte rounding safety, SUID/SGID/sticky
    mode-bit rejection `-13`, CVE-2007-4559 Tar-Slip path rejection (`/` prefix, `..`, `.`, `\`, `:`,
    control chars, NUL), symlink/hardlink blocking without `FLAG-ALLOW-LINKS`, device/FIFO/GNU-typeflag
    blocking `-6`, PAX `'x'` blocking without `FLAG-ALLOW-PAX`, PAX `size` desync & oversize rejection `-9`,
    reused entry-index buffer stale-row clearing (including invalid-cap `max-entries < 1` or
    `max-entries > 65536` clearing for both `tar-index-entries-into` and `tar-parse-into`), header checksum
    mismatch rejection `-4`, and encoder error-unchanged destination safety (`tar_flags_bounds_exact`,
    `tar_meta_fail_clears_all_slots`, `tar_validate_bad_flags_and_bounds_rejected`,
    `tar_61bit_size_rounding_safe`, `tar_mode_suid_sgid_sticky_forbidden`, `tar_path_safe_rejects_tar_slip`,
    `tar_symlink_hardlink_blocked_without_flag`, `tar_forbidden_typeflag_devices_and_gnu_blocked`,
    `tar_pax_forbidden_without_flag`, `tar_pax_size_desync_and_oversize_rejected_neg9`,
    `tar_index_entries_reuse_no_stale_rows`, `tar_checksum_mismatch_rejected_neg4`,
    `tar_encoders_error_leave_dst_untouched`). **Fixed end-to-end / witness theorems (15):** valid empty and
    multi-entry archive indexing, safe relative symlinks with `FLAG-ALLOW-LINKS`, safe PAX `'x'` headers
    with `FLAG-ALLOW-PAX`, all 14 exact error codes `-1..-14` (invalid args, truncated, bad magic, bad
    checksum, bad octal/base-256, devices/FIFO/GNU, Tar-Slip paths, symlink escape, PAX
    anti-smuggling/orphan/chained violations, max-entries/total-bytes Tar-Bomb caps, non-zero padding,
    SUID/SGID/sticky, encoder errors), and canonical header/EOF encode -> validate -> index round-trips
    (`witness_valid_empty_and_multi_entry_index`, `witness_safe_relative_symlink_with_flag`,
    `witness_safe_pax_with_flag`,
    `witness_err_neg1_invalid_args`..`witness_err_neg14_encoder_and_roundtrip`, including
    `witness_err_neg10_max_entries`). **Opt-in flag caveat:** `FLAG-ALLOW-TRAILING` permits extra zero
    blocks or trailing bytes after the 2x512-byte EOF trailer, so callers enabling it must ignore or bound
    bytes past `meta[1]`. 100% `#print axioms`-audited, plus 96/96 target-pinned strictly non-equivalent
    real-production semantic mutant kills and 500,000-iteration differential/property fuzzing via
    [`tar mutants`](../bench/verify/tar_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked PKZIP / ZIP64 / Zip-Slip / Janus / Zip-Bomb Anti-CVE Codec (`bench/verify/zip_checked/`):**
  - **Directory / Files:** [`bench/verify/zip_checked/`](../bench/verify/zip_checked/) (`ZipCheckedExtracted`, `ZipCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 48
  - **Total Theorems:** 78
  - **Make Target / Notes:** `make verify-zip-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 80 production roots from
    [`lib/zip_checked.aln`](../lib/zip_checked.aln) via
    [`check-lean-extraction.aln --suite zip-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (27 public / 57 total in `ZipCheckedProof.lean` with `0` `AValModel` references, plus 13 `*_aval_bridge` theorems and 8
    extracted `*_spec` termination theorems in `ZipCheckedExtracted.lean` which carries
    `variable [AValModel]` for byte-vector builtins; `0 eval*_eq`). **Universal theorems (16 + 8
    `*_spec`):** flags `0..31` bounds, 61-bit fixnum bounds safety, metadata failure and undersized-meta
    hygiene, invalid args rejection, CVE-2018-1002200 Zip-Slip path rejection, STORED `comp == uncomp` and
    method gating, overflow-free compression-ratio zip-bomb guard, EOCD bounds, unconditional fake ZIP64
    Locator rejection when `FLAG-ALLOW-ZIP64` is clear (even when `cd_off + cd_sz == eocd_off`), and Android
    APK Janus CVE-2017-13156 preamble/contiguous-tiling gate, encoder error-unchanged destination safety,
    wrapper propagation, GPBF encryption/data-descriptor and Unix symlink/special-mode gates, CD-vs-LFH
    cross-validation impossibility, `zbsm.zip` overlapping-LFH impossibility, cap monotonicity,
    little-endian integer + IEEE CRC-32 32-bit bounds, and extra-field TLV + full `[eocd+1 .. span-4]`
    EOCD-tail/straddling `PK\x05\x06` rejection (`zip_flags_bounds_exact`, `zip_fixnum61_bounds_safe`,
    `zip_meta_fail_and_undersized_hygiene`, `zip_validate_bad_args_and_undersized_meta_rejected`,
    `zip_path_safe_rejects_zip_slip`, `zip_stored_comp_eq_uncomp_and_method_gate`,
    `zip_ratio_exceeded_overflow_free_exact`, `zip_eocd_bounds_and_janus_preamble_gate`,
    `zip_encoders_error_leave_dst_untouched`, `zip_wrapper_propagation_exact`,
    `zip_gpbf_and_unix_mode_gates`, `zip_lfh_cd_cross_validation_impossibility`,
    `zip_overlapping_lfh_impossibility`, `zip_caps_monotonicity`, `zip_le_int_and_crc32_bounds`,
    `zip_extra_tlv_and_eocd_comment_hardening`). **Fixed end-to-end / witness theorems (11):** all 14 exact
    error codes `-1..-14`, valid ZIP64 archives, Janus preamble gating, GPBF bit 3 Data Descriptor
    cross-validation, Unix symlinks/special files, overlapping-LFH & ratio/cap zip-bombs, single-entry
    header inspection, and STORED archive/LFH encode -> validate round-trips
    (`witness_err_neg1_and_neg2_args_eocd_trailing`..`witness_err_neg14_entry_inspect_and_stored_roundtrip`).
    **Opt-in flag caveat:** `FLAG-ALLOW-PREAMBLE` permits unreferenced prepended bytes before the first LFH
    / empty CD, which can allow polyglot or Janus-style payloads if enabled on untrusted inputs.
    100% `#print axioms`-audited, plus 104/104 target-pinned strictly non-equivalent real-production
    semantic mutant kills and 500,000-iteration differential/property fuzzing via
    [`zip mutants`](../bench/verify/zip_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 1952 Gzip + RFC 1950 Zlib Anti-CVE Codec (`bench/verify/gzip_checked/`):**
  - **Directory / Files:** [`bench/verify/gzip_checked/`](../bench/verify/gzip_checked/) (`GzipCheckedExtracted`, `GzipCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 39
  - **Total Theorems:** 53
  - **Make Target / Notes:** `make verify-gzip-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 59 production roots from
    bounded multi-pass `O(n)` [`lib/gzip_checked.aln`](../lib/gzip_checked.aln) (`FHCRC` rereads header
    bytes; stored validation and encoders scan payload bytes for checksum + copy) via
    [`check-lean-extraction.aln --suite gzip-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (24 public / 38 total in `GzipCheckedProof.lean` with `0` `AValModel` references and `0`
    `eval*_eq`, plus 4 `*_aval_bridge` theorems and 11 `*_spec` termination theorems in `GzipCheckedExtracted.lean`).
    **Universal theorems (20 + 11 `*_spec`):** `flags` `0..31` bounds and 16/32-bit word ranges
    (`gzip_flags_bounds_and_word_ranges_universal`), undersized-meta and dirty reused-meta overwrite hygiene
    (`gzip_meta_undersized_and_reuse_hygiene_universal`), invalid args `-1` and `0x1F 0x8B` magic `-2`
    rejection (`gzip_header_and_single_invalid_args_and_magic_universal`), CM=8, reserved FLG bits `0xE0`,
    and strict XFL `{0, 2, 4}` enforcement (`gzip_cm_reserved_flg_and_strict_xfl_universal`), FEXTRA XLEN
    cap and RFC 1952 s2.3.1.1 subfield TLV bounds including reserved `SI2 == 0` rejection `-5`
    (`gzip_fextra_xlen_cap_and_subfield_tlv_universal`), FNAME control/NUL/cap and `FLAG-SAFE-FNAME` C1
    (`0x80..0x9F`), `:`, `/`, `\`, `..` rejection `-6`
    (`gzip_fname_control_nul_cap_and_traversal_universal`), FCOMMENT missing-NUL and cap rejection `-7`
    (`gzip_fcomment_missing_nul_and_cap_universal`), FHCRC truncation/mismatch `-8` and algebraic CRC-32
    step/empty properties (`gzip_fhcrc_trunc_mismatch_and_crc32_step_universal`), DEFLATE framing (`< 2 B`,
    `BTYPE=3`, stored `LEN + NLEN == 65535`, trailing-byte policy `-9`, exact `5 + LEN` return for valid
    final `BFINAL=1` stored blocks, `scan-deflate-chain` + `stored-chain-uncomp-len` continuation to
    `hdr_end + 5 + LEN` for valid nonfinal `BFINAL=0` stored blocks, and `0` precheck return for compressed
    `BTYPE in {1, 2}`) (`gzip_deflate_framing_short_btype3_stored_and_trailing_universal`), overflow-safe
    decompression-bomb ISIZE and ratio caps `-10` (`gzip_decompression_bomb_ratio_overflow_safe_universal`),
    Zlib invalid-args/truncation/CM=8/CINFO<=7 checks (`zlib_invalid_args_trunc_cm_cinfo_universal`), Zlib
    FCHECK `(CMF*256+FLG) % 31 == 0` and FDICT policy `-11`
    (`zlib_fcheck_mod31_and_fdict_policy_universal`), Zlib DEFLATE failure, stored Adler-32 trailer mismatch
    `-8`, and success metadata slots (`zlib_deflate_failure_and_success_slots_universal`), algebraic
    Adler-32 step/bounds/empty properties (`zlib_adler32_step_and_empty_universal`),
    `gzip-valid?`/`zlib-valid?` positive-rc iff (`gzip_and_zlib_valid_iff_positive_rc_universal`), Gzip
    stored-block encoder size/bounds (`gzip_encode_stored_size_and_check_bounds_universal`), Gzip encoder
    error-unchanged destination safety (`gzip_encode_stored_into_error_leaves_dst_untouched_universal`),
    Zlib stored-block encoder size/bounds and error-unchanged destination safety
    (`zlib_encode_stored_size_check_and_error_untouched_universal`), Gzip optional-field propagation and
    metadata slots (`gzip_header_optional_propagation_and_slots_universal`), and `gzip-validate-single-into`
    success/error propagation including stored CRC-32/ISIZE mismatch `-8`
    (`gzip_validate_single_success_and_error_propagation_universal`). **Concrete witness theorems (4):**
    Gzip all-optional-fields valid parse (`witness_gzip_all_optional_fields_valid`), Gzip stored-block
    encoder->validator round-trip (`witness_gzip_encode_stored_roundtrip`), Zlib stored-block
    encoder->validator round-trip (`witness_zlib_encode_stored_roundtrip`), and Zlib FDICT allow vs reject
    policy (`witness_zlib_fdict_allow_and_reject`). **Framing & checksum scope:** for stored-only DEFLATE
    (`BTYPE == 0` chain), `gzip-validate-single-into` and `zlib-validate-into` verify exact end-of-stream
    boundaries, trailing bytes, exact `next_pos`, exact IEEE CRC-32 + `total_uncomp % 2^32 == ISIZE` (Gzip,
    `-8` on mismatch), and exact RFC 1950 Adler-32 (Zlib, `-8` on mismatch); for compressed Huffman streams
    (`BTYPE in {1, 2}`), the validator is a container-framing precheck (it does not Huffman-inflate), so
    `ISIZE` is an advisory attacker-controlled modulo-`2^32` trailer field and exact compressed stream
    termination, trailing-data detection, trailer CRC-32/Adler-32 verification, and true decompressed output
    caps MUST be enforced by `lib/deflate.aln`. Universal CRC-32/Adler-32 theorems prove algebraic step &
    bounds properties of the extracted functions, while independent IEEE CRC-32 / RFC 1950 Adler-32
    agreement is verified by concrete witnesses, `100,000` direct bitwise checksum-oracle iterations within
    the `500,000`-iteration decorrelated fuzzer (`0` violations across all 5 suites of `100,000` iterations
    each), and bidirectional `lib/deflate.aln` interop. 100% `#print axioms`-audited, plus 104/104
    target-pinned strictly non-equivalent pairwise-distinct real-production semantic mutant kills via
    [`gzip mutants`](../bench/verify/gzip_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked GIF87a/GIF89a Anti-CVE Codec (`bench/verify/gif_checked/`):**
  - **Directory / Files:** [`bench/verify/gif_checked/`](../bench/verify/gif_checked/) (`GifCheckedExtracted`, `GifCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 32
  - **Total Theorems:** 43
  - **Make Target / Notes:** `make verify-gif-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 45 typed production roots from
    [`lib/gif_checked.aln`](../lib/gif_checked.aln) via
    [`check-lean-extraction.aln --suite gif-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (23 public / 34 total in `GifCheckedProof.lean` with `0` `AValModel` references, plus 5
    extracted `*_spec` termination theorems `gif_checked_clear_short_meta_loop_spec`,
    `gif_checked_scan_lzw_subblocks_spec`, `gif_checked_scan_ext_subblocks_spec`,
    `gif_checked_scan_blocks_loop_spec`, and `gif_checked_encode_lzw_loop_spec` plus 4 `*_aval_bridge` theorems in
    `GifCheckedExtracted.lean` which carries `variable [AValModel]` for byte-vector builtins; `0 eval*_eq`).
    **Universal theorems (20 + 5 `*_spec`):** `flags` `0..31` validity & color-table entry sizing
    (`gif_flags_and_color_table_entries_universal`), bounds/byte/LE16/div-pos safety
    (`gif_bounds_u8_le16_div_pos_universal`), undersized `< 10`-slot meta clearing & reused 10-slot metadata
    overwrite hygiene (`gif_meta_undersized_and_reuse_hygiene_universal`), invalid args `-1` on
    `gif-validate-into` and `gif-parse-lsd-into` (`gif_validate_and_lsd_invalid_args_universal`), 6-byte
    `GIF87a`/`GIF89a` magic header & `< 13`-byte truncation rejection `-2`
    (`gif_version_and_magic_header_universal`), Logical Screen Descriptor zero/oversize dims, out-of-range
    `bg_idx`, and logical-screen canvas dimension/pixel bomb caps `-3`/`-9` guarding against CVE-2021-40633
    (GIFLIB #157 oversized logical-screen early allocation OOM when `gif_checked` runs before decode;
    `gif_lsd_dims_bg_and_canvas_bomb_universal`), Global & Local Color Table truncation rejection `-4`
    (`gif_gct_and_lct_truncation_universal`), unknown block introducer `-5` and EOF truncation `-6`
    (`gif_unknown_introducer_and_eof_truncation_universal`), Image Descriptor zero dims, canvas escape,
    forbidden interlace, and missing color table `-7`
    (`gif_image_descriptor_rect_interlace_and_ct_universal`), dangling pending GCE before `0x3B` (`-10`),
    zero-frame (`-7`), and trailing-bytes (`-12`) rejection (`gif_zero_frame_and_trailing_bytes_universal`),
    LZW `min_code_size` framing hardening `2..8` (`-8`, `gif_lzw_min_code_size_hardening_universal`), LZW
    empty stream, truncation, `max-lzw-bytes` total-LZW cap, and sub-block storm hardening (`-8`/`-11`;
    validates framing, `min_code_size`, sub-block bounds, and canvas/pixel/LZW caps while LZW decompression
    and decoded palette-index bounds remain the downstream decoder's responsibility in
    [`lib/gif.aln`](../lib/gif.aln); `gif_lzw_subblocks_empty_trunc_cap_storm_universal`), frame-count,
    `FLAG-FORBID-ANIMATION`, and total-pixels decompression bomb caps `-9`
    (`gif_frame_count_and_total_pixels_bomb_universal`), extension policy, strict GIF87a extension
    prohibition, and unknown label `-10` (`gif_ext_policy_and_unknown_label_universal`), GCE
    block-size/terminator, duplicate-GCE `-10`, and GCE sub-block counting `-11`
    (`gif_ext_gce_structure_and_dup_universal`), App/PlainText extension structure and sub-block storm
    `-10`/`-11` (`gif_ext_app_plaintext_and_subblock_storm_universal`), `gif-valid?` iff `gif-validate > 0`
    (`gif_valid_iff_validate_pos_universal`), error-unchanged destination safety `-13` on
    `gif-encode-1x1-into` (`gif_encode_1x1_bounds_and_untouched_universal`) and `gif-encode-rect-into`
    (`gif_encode_rect_size_check_and_untouched_universal`), and block-scanner error propagation
    (`gif_scan_blocks_error_propagation_universal`). **Concrete end-to-end witness theorems (3):** 1x1
    encode -> validate round-trip (`witness_gif_encode_1x1_roundtrip`), rectangular uncompressed-LZW encode
    -> validate round-trip (`witness_gif_encode_rect_roundtrip`), and valid GIF89a with GCE/Comment/App
    extensions (`witness_gif89a_with_gce_comment_app_ext_valid`). **Opt-in flag caveat:**
    `FLAG-ALLOW-TRAILING` permits bytes after the `0x3B` trailer, so callers enabling it must ignore or
    bound bytes past `meta[9]`. 100% `#print axioms`-audited, plus 100/100 target-pinned strictly
    non-equivalent real-production semantic mutant kills and 500,000-iteration decorrelated
    differential/property fuzzing (`0` violations) via
    [`gif mutants`](../bench/verify/gif_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RIFF/WAVE PCM, IEEE-Float & WAVE_FORMAT_EXTENSIBLE Audio Codec (`bench/verify/wav_checked/`):**
  - **Directory / Files:** [`bench/verify/wav_checked/`](../bench/verify/wav_checked/) (`WavCheckedExtracted`, `WavCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 28
  - **Total Theorems:** 75
  - **Make Target / Notes:** `make verify-wav-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 41 typed production roots from
    [`lib/wav_checked.aln`](../lib/wav_checked.aln) via
    [`check-lean-extraction.aln --suite wav-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (22 public / 69 total in `WavCheckedProof.lean` with `0` `AValModel` references, plus 3
    extracted `*_spec` termination theorems `wav_checked_clear_short_meta_loop_spec`,
    `wav_checked_scan_chunks_loop_spec`, and `wav_checked_copy_pcm_loop_spec` plus 3 `*_aval_bridge` theorems in `WavCheckedExtracted.lean`
    which carries `variable [AValModel]` for byte-vector builtins; `0 eval*_eq`). **Universal theorems (18 +
    3 `*_spec`):** `wav-flags-valid?` `0..31` (bits `0..4`) and span/bounds exactness
    (`wav_flags_and_bounds_exact_universal`), undersized-meta (`0..9` slots cleared to `-1` via
    `clear-short-meta`) and dirty reused-meta overwrite hygiene
    (`wav_meta_undersized_and_reuse_hygiene_universal`), bad-args `-1` and 12-byte RIFF/WAVE header `-2`
    rejection (`wav_validate_bad_args_and_header_universal`), missing `fmt`/`data` and trailing-byte
    smuggling rejection (`wav_finish_scan_missing_and_trailing_universal`), RIFF/chunk framing truncation
    and odd-size pad smuggling handling (including opt-in `FLAG-ALLOW-UNPADDED-EOF` = `2` for Python
    `wave`-style unpadded odd-length final chunks; `wav_chunk_framing_truncation_and_pad_universal`),
    chunk-storm DoS cap rejection (`wav_chunk_storm_dos_cap_universal`), duplicate/missing/reordered
    `fmt`/`data` chunk rejection (`wav_fmt_data_ordering_universal`), bits-per-sample validity and
    `WAVE_FORMAT_EXTENSIBLE` KSDATAFORMAT_SUBTYPE PCM/IEEE-Float GUID recognition
    (`wav_bits_valid_and_extensible_guid_universal`), PCM and IEEE-Float format-tag gating
    (`wav_fmt_format_tags_pcm_float_universal`), `WAVE_FORMAT_EXTENSIBLE` 40-byte
    `cbSize`/valid-bits/SubFormat GUID validation (`wav_fmt_extensible_rules_universal`),
    `block_align`/`byte_rate` arithmetic consistency (`block_align == ch * (bits / 8)`,
    `byte_rate == rate * block_align`, channel/rate caps; `wav_fmt_cve_consistency_universal`), `data`
    block-alignment and frame/byte bomb DoS caps (`wav_data_alignment_and_bomb_caps_universal`), unknown
    auxiliary chunk strict rejection vs opt-in skip (`wav_unknown_aux_chunk_strict_vs_skip_universal`),
    `wav-validate-into` error-slot clearing hygiene (`wav_validate_into_error_hygiene_universal`),
    `wav-valid?` iff non-negative return code (`wav_valid_iff_rc_nonneg_universal`), canonical PCM16 LE
    encoder sizing and preflight check (`wav_encode_pcm16_size_and_check_universal`), error-unchanged
    destination safety on `wav-encode-pcm16-into` (`wav_encode_pcm16_error_leaves_dst_untouched_universal`),
    and non-empty error messages (`wav_err_msg_nonempty_universal`). **Concrete witness theorems (4):**
    canonical PCM16 encode -> `wav-validate-into` round-trip over `0xAA`-canaried buffers
    (`witness_encode_pcm16_roundtrip`), IEEE-Float32 acceptance (`witness_ieee_float32_accepted`),
    `WAVE_FORMAT_EXTENSIBLE` PCM GUID acceptance (`witness_extensible_pcm_guid_accepted`), and odd-length
    `JUNK` chunk pad-byte acceptance (`witness_odd_junk_pad_accepted`). 100% `#print axioms`-audited, plus
    100/100 target-pinned strictly non-equivalent & pairwise-distinct real-production semantic mutant kills
    and 500,000-iteration decorrelated differential/property fuzzing (`0` violations) via
    [`wav mutants`](../bench/verify/wav_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked Windows/OS2 BMP + RLE4/RLE8 Anti-CVE Codec (`bench/verify/bmp_checked/`):**
  - **Directory / Files:** [`bench/verify/bmp_checked/`](../bench/verify/bmp_checked/) (`BmpCheckedExtracted`, `BmpCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 36
  - **Total Theorems:** 90
  - **Make Target / Notes:** `make verify-bmp-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 50 production roots from
    [`lib/bmp_checked.aln`](../lib/bmp_checked.aln) via
    [`check-lean-extraction.aln --suite bmp-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (22 public / 76 total in `BmpCheckedProof.lean` with `0` `AValModel` references and `0`
    `eval*_eq`, plus 6 extracted recursive-loop `*_spec` theorems `bmp_checked_clear_short_meta_loop_spec`,
    `bmp_checked_rle_abs_pal_ok_p_spec`, `bmp_checked_rle_validate_loop_spec`,
    `bmp_checked_write_zero_pad_spec`, `bmp_checked_write_bgr_row_spec`, and
    `bmp_checked_write_bmp24_rows_spec` plus 8 `*_aval_bridge` theorems in `BmpCheckedExtracted.lean`, where termination is checked by
    Lean's `termination_by`/`decreasing_by`). **Universal theorems (18 + 6 extracted `*_spec`):**
    `bmp-flags-valid?` exact `0..3` bitmask (`1 = FLAG-ALLOW-TRAILING`, `2 = FLAG-STRICT-RESERVED`),
    `check-bounds`/`check-span`, and LE integer bounds (`bmp_flags_and_bounds_exact_universal`), undersized
    `0..9`-slot `meta` clearing (`bmp-parse-header-into` and `bmp-validate-into` clear every slot
    `0..len(meta)` to `-1` via `clear-short-meta` and `bmp-meta-rc` returns `-1`) plus `>= 10`-slot reuse
    hygiene (`meta-fail` clears stale slots `1..9` to `-1` and `meta-write` overwrites all 10 slots)
    (`bmp_meta_undersized_and_reuse_hygiene_universal`), invalid args/bounds/flags/caps `-1` and
    missing/truncated `"BM"` magic / `bfSize < 26` / `bfSize > avail` `-2` rejection
    (`bmp_header_bad_args_magic_and_bfsize_universal`), `FLAG-STRICT-RESERVED` non-zero `bfReserved1/2`,
    `biSize` DIB spoofing outside `{12, 40, 52, 56, 108, 124}`, and truncated DIB header
    (`14 + biSize > bfSize`) `-3` rejection (`bmp_strict_reserved_and_dib_size_universal`), dimension
    validation including INT_MIN `-2147483648` top-down height negation overflow and `max-dim` caps `-4`
    (`bmp_dimensions_and_int_min_cve_guard_universal`), planes/bpp/compression/top-down combinations and
    `BI_BITFIELDS` contiguous non-zero pairwise-disjoint R/G/B masks plus inline V3+/V4/V5 alpha mask
    (`biSize >= 56`, `a == 0` or contiguous, within `bpp` bits, and disjoint from R/G/B) `-5`
    (`bmp_format_planes_bpp_comp_bitfields_universal`), `clr_used`/palette bounds and `bfOffBits`
    overlap/truncation `-6` (`bmp_palette_and_bfoffbits_bounds_universal`), overflow-safe 4-byte-aligned row
    stride and 61-bit `bmp-decoded-bytes` arithmetic
    (`bmp_row_stride_and_decoded_bytes_overflow_safe_universal`), pixel/decoded-bytes bomb caps `-7` and
    `biSizeImage` desync `-10` (`bmp_bomb_caps_and_bisizeimage_desync_universal`), uncompressed pixel-array
    truncation `-8`, `biSizeImage`-bounded RLE8/RLE4 dispatch `-9`, and trailing-byte smuggling without
    `FLAG-ALLOW-TRAILING` `-12` (`bmp_validate_uncompressed_truncation_and_trailing_universal`), RLE8/RLE4
    EOB/truncation, OOB run/EOL/palette-index, OOB delta escape, and OOB absolute-mode escape/palette-index
    rejection `-9` including universal inductive index-level OOB palette bounds over all `0 <= k < val` for
    both RLE8 bytes and RLE4 even/odd nibbles (`bmp_rle_eob_and_truncation_universal`,
    `bmp_rle_run_and_eol_oob_universal`, `bmp_rle_delta_escape_oob_universal`,
    `bmp_rle_absolute_mode_oob_universal`), `bmp-validate-into` error hygiene
    (`bmp_validate_into_error_hygiene_universal`), `bmp-valid?` iff non-negative rc
    (`bmp_valid_iff_rc_nonneg_universal`), canonical 24-bit BI_RGB encoder size/check exactness
    (`bmp_encode_rgb24_size_and_check_universal`), and encoder error-unchanged destination safety `-11`
    (`bmp_encode_rgb24_error_leaves_dst_untouched_universal`). **Concrete witness theorems (4):** canonical
    24-bit BI_RGB encode -> validate round-trip on a `0xAA`-filled buffer with dirty reused `meta`, valid
    32-bit V4 `BI_BITFIELDS` acceptance, valid RLE8 stream acceptance, and valid RLE4 stream acceptance
    (`witness_encode_rgb24_roundtrip`, `witness_bmp32_v4_bitfields_accepted`,
    `witness_rle8_stream_accepted`, `witness_rle4_stream_accepted`). **Scope notes:** uncompressed indexed
    `BI_RGB` pixel bytes are not scanned here (palette index bounds for uncompressed `BI_RGB` remain
    validated by `lib/bmp.aln`), and trailing slack bytes after RLE EOB inside `bfSize` are permitted
    (matching uncompressed `bfSize` slack). 100% `#print axioms`-audited, plus 100/100 target-pinned
    strictly non-equivalent & pairwise-distinct real-production semantic mutant kills and 500,000-iteration
    decorrelated fuzzing (`0` violations) via
    [`bmp mutants`](../bench/verify/bmp_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked RFC 9649 WebP RIFF/VP8/VP8L/VP8X/ANIM/ANMF/ALPH Image Codec (`bench/verify/webp_checked/`):**
  - **Directory / Files:** [`bench/verify/webp_checked/`](../bench/verify/webp_checked/) (`WebpCheckedExtracted`, `WebpCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 30
  - **Total Theorems:** 81
  - **Make Target / Notes:** `make verify-webp-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 39 typed production roots from
    [`lib/webp_checked.aln`](../lib/webp_checked.aln) via
    [`check-lean-extraction.aln --suite webp-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (23 public / 74 total in `WebpCheckedProof.lean` with `0` `AValModel` references and
    `0 eval*_eq`, plus 3 extracted recursive-loop `*_spec` theorems
    `webp_checked_clear_short_meta_loop_spec`, `webp_checked_scan_anmf_loop_spec`, and
    `webp_checked_walk_vp8x_loop_spec` plus 4 `*_aval_bridge` theorems in `WebpCheckedExtracted.lean`, where termination is checked by Lean
    `termination_by`/`decreasing_by` and `WebpCheckedExtracted.lean` carries `variable [AValModel]` for
    byte-vector builtins). **Universal theorems (19 in `WebpCheckedProof.lean` + 3 extracted `*_spec`):**
    `webp-flags-valid?` exact range `0..31` (bits `0..4`) and span/bounds exactness
    (`webp_flags_and_bounds_exact_universal`), undersized-meta (`0..9` slots cleared to `-1` via
    `clear-short-meta`) and dirty reused 10-slot metadata overwrite hygiene
    (`webp_meta_undersized_and_reuse_hygiene_universal`), bad-args `-1` and 12-byte RIFF/WEBP header `-2`
    rejection including RFC 9649 s2.1 `riff_size <= 2^32 - 10` (`4294967286`)
    (`webp_validate_bad_args_and_magic_universal`), chunk header/size truncation, odd-size pad byte handling
    (`FLAG-STRICT-PAD`), and unknown FourCC gating (`webp_chunk_framing_pad_and_unknown_universal`),
    chunk-count storm DoS cap `-10` (`webp_chunk_storm_dos_cap_universal`), `VP8 `
    keyframe/version/`show_frame`/`0x9D 0x01 0x2A` start code/dimension/partition-0 header validation `-4`
    (`webp_vp8_header_universal`), `VP8L` `0x2F` signature/version-0/14-bit dimension header validation `-5`
    (`webp_vp8l_header_universal`), simple `VP8 `/`VP8L` trailing-byte `-11` and extra-chunk `-6` rejection
    (`webp_simple_container_trailing_and_extra_universal`), `VP8X` 10-byte length/reserved-bits/RFC 9649
    s2.7 `w * h <= 2^32 - 1`/duplicate-`VP8X` rejection `-6` (`webp_vp8x_header_and_dup_universal`), `VP8X`
    policy (`FLAG-FORBID-ANIMATION`, `FLAG-FORBID-METADATA`) and flag-vs-chunk consistency including still
    `VP8X(alpha=1) + VP8 ` requiring `ALPH` `-7` (`webp_vp8x_policy_and_flag_consistency_universal`), `VP8X`
    stricter canonical `webp_checked` immediate `ALPH -> VP8 ` adjacency policy (rejecting interleaved
    `EXIF`/`XMP ` between `ALPH` and `VP8 ` with `-7`; RFC 9649 s2.7 requires relative reconstruction chunk
    order and allows metadata out of order), chunk ordering, and still-image bitstream/`ALPH` rules `-7`
    (`webp_vp8x_chunk_order_and_still_rules_universal`), `ANIM` and `ALPH`
    header/compression/filtering/raw-size/non-empty compressed payload (`comp == 1` requires `sz >= 2`)
    rules `-8` (`webp_anim_and_alph_rules_universal`), `ANMF` header/reserved-bits and canvas containment
    (`x*2 + w <= canvas_w`, `y*2 + h <= canvas_h`) `-8`
    (`webp_anmf_header_and_canvas_containment_universal`), `ANMF` nested `ALPH`/`VP8 `/`VP8L` sub-chunk
    rules, `VP8X(alpha=0)` rejection of nested `ALPH` or `VP8L(alpha_is_used=1)` (`-7`), unconditional `-8`
    rejection of known top-level FourCCs (`VP8X`/`ICCP`/`ANIM`/`ANMF`/`EXIF`/`XMP `) inside `ANMF`, and
    dimension-match rules (`webp_anmf_nested_bitstream_rules_universal`), overflow-free
    dimension/pixel/total-pixel/frame bomb caps `-9` (`webp_bomb_caps_overflow_free_universal`),
    `webp-validate-into` error-slot clearing hygiene (`webp_validate_into_error_hygiene_universal`),
    `webp-valid?` iff positive return code (`webp_valid_iff_rc_pos_universal`), canonical 1x1 VP8L RGBA
    encoder sizing and preflight check (`webp_encode_vp8l_1x1_size_and_check_universal`), and
    error-unchanged destination safety `-12` on `webp-encode-vp8l-1x1-into`
    (`webp_encode_vp8l_1x1_error_leaves_dst_untouched_universal`). **Concrete end-to-end witness theorems
    (4):** canonical 1x1 VP8L RGBA encode -> `webp-validate-into` round-trip over `0xAA`-canaried buffers
    (`witness_encode_vp8l_1x1_roundtrip`), simple `VP8 ` acceptance (`witness_simple_vp8_accepted`), `VP8X`
    still with `ALPH` + `VP8 ` acceptance (`witness_vp8x_still_alph_vp8_accepted`), and `VP8X` animated
    `ANIM` + `ANMF` + `VP8L` acceptance (`witness_vp8x_anim_anmf_vp8l_accepted`). **Alpha & framing
    policy:** simple `VP8 ` reports `has_alpha = 0` and simple `VP8L` reports `has_alpha = alpha_is_used`;
    extended `VP8X` reports the `VP8X` alpha bit (`0x10`), rejecting `ALPH` or `VP8L(alpha_is_used=1)`
    (still or inside `ANMF`) with `-7` when `VP8X` alpha is `0`, requiring `ALPH` immediately before still
    `VP8 ` when `VP8X` alpha is `1` (while accepting `VP8X(alpha=1) + VP8L` regardless of its
    `alpha_is_used` hint and allowing opaque `ANMF` frames in animated `VP8X(alpha=1)`). **Honest framing
    scope:** `lib/webp_checked.aln` validates the outer RIFF/WebP container, odd-size chunk pad alignment,
    simple `VP8 `/`VP8L` headers, extended `VP8X`/`ICCP`/`ANIM`/`ANMF`/`ALPH`/`EXIF`/`XMP ` structure,
    `ANMF` canvas containment, `ALPH` bounds, and dimension/pixel/frame/chunk caps, while full VP8
    boolean/DCT and VP8L Huffman/LZ77 entropy decoding remain in [`lib/webp.aln`](../lib/webp.aln).
    100% `#print axioms`-audited;
    [`webp mutants`](../bench/verify/webp_checked/mutants.sexp) verifies `101/101`
    target-pinned Lean 4 kills across `23/23` public theorems plus 500,000-iteration decorrelated
    differential/property fuzzing (`0` violations); clean-room checked-wire pattern inspired by
    `anthropics/rattle`)
- **Checked RFC 8878 Zstandard Frame Header, Window-Bomb Guard & Block-Chain Codec (`bench/verify/zstd_checked/`):**
  - **Directory / Files:** [`bench/verify/zstd_checked/`](../bench/verify/zstd_checked/) (`ZstdCheckedExtracted`, `ZstdCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 30
  - **Total Theorems:** 74
  - **Make Target / Notes:** `make verify-zstd-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 46 typed production roots from
    [`lib/zstd_checked.aln`](../lib/zstd_checked.aln) via
    [`check-lean-extraction.aln --suite zstd-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (22 public / 66 total in `ZstdCheckedProof.lean` with `0` `AValModel` references and
    `0 eval*_eq`, plus 3 `*_aval_bridge` theorems and 5 recursive-loop `*_spec` theorems
    `zstd_checked_clear_short_meta_loop_spec`, `zstd_checked_pow2_mul_spec`,
    `zstd_checked_scan_blocks_loop_spec`, `zstd_checked_copy_u8_loop_spec`, and
    `zstd_checked_write_raw_blocks_loop_spec` in `ZstdCheckedExtracted.lean`, with termination checked by
    Lean `termination_by`/`decreasing_by`; `ZstdCheckedExtracted.lean` carries `variable [AValModel]` for
    byte-vector builtins). **Universal theorems (18 + 5 extracted `*_spec`):** `zstd-flags-valid?` exact
    range `0..15` (bits `0..3`) and LE word ranges (`zstd_flags_bounds_and_word_ranges_universal`),
    undersized-meta (`0..9` slots cleared to `-1` via `clear-short-meta`) and dirty reused 10-slot metadata
    overwrite hygiene (`zstd_meta_undersized_and_reuse_hygiene_universal`), Zstd magic `0xFD2FB528` and
    skippable magic `0x184D2A50..0x184D2A5F` exactness (`zstd_magic_and_skippable_exact_universal`), invalid
    args `-1` and `< 5`-byte truncation `-2` rejection (`zstd_invalid_args_and_truncation_universal`), FHD
    reserved bit 3 and header/WD/DictID/FCS truncation `-3`
    (`zstd_fhd_reserved_and_header_truncation_universal`), RFC 8878 `Window_Descriptor` exact sizing formula
    (`zstd_window_size_formula_universal`), window-bomb cap (`max-window-bytes` and local reference-decoder
    `windowLog 31` 3.75 GiB = `4,026,531,840` policy ceiling; RFC 8878 s3.1.1.1.2 represents up to
    `3.75 TiB` at `wd = 0xFF`) and `FLAG-FORBID-DICT` `-4` (`zstd_window_bomb_and_forbid_dict_universal`),
    1/2/4/8-byte `Frame_Content_Size` decoding (including 2-byte `+256` offset) and 61-bit overflow `-5`
    (`zstd_fcs_decoding_and_overflow_universal`), FCS cap and Single_Segment window sizing
    (`zstd_fcs_cap_and_single_segment_window_universal`), header success metadata slots
    (`zstd_header_success_metadata_universal`), block-header helpers and step errors `-6`/`-10`
    (`zstd_block_header_helpers_and_step_err_universal`), block-chain truncation, reserved
    `Block_Type == 3`, `Block_Size > min(Window_Size, 131072)`, and `max-blocks` DoS `-6`/`-7`
    (`zstd_scan_blocks_truncation_and_max_blocks_universal`), block continuation and missing `Last_Block`
    `-6` (`zstd_scan_blocks_continuation_and_missing_last_universal`), finish-frame Raw/RLE decoded-byte
    FCS/cap `-8` (including mixed Raw/RLE + Compressed `raw_rle > fcs` rejection and Raw/RLE-only exact FCS
    match), 4-byte checksum trailer truncation `-6`, and trailing-byte policy `-11`
    (`zstd_finish_frame_fcs_checksum_and_trailing_universal`), skippable frame policy
    (`FLAG-FORBID-SKIPPABLE`) and bounds `-9` (`zstd_skippable_frame_policy_and_bounds_universal`),
    `zstd-validate-into` error hygiene and `zstd-valid?` iff positive return code
    (`zstd_validate_error_hygiene_and_valid_iff_universal`), canonical Raw-block encoder sizing
    (`<= 4,026,531,840` aligned with the validator's local 3.75 GiB ceiling) and preflight check
    (`zstd_encode_raw_size_and_check_universal`), and error-unchanged destination safety `-1`/`-12` on
    `zstd-encode-raw-into` (`zstd_encode_raw_into_reject_untouched_universal`). **Concrete witness theorems
    (4):** canonical Raw-block encode -> `zstd-validate-into` round-trip
    (`witness_zstd_encode_raw_roundtrip`), multi-block Raw+RLE with 2-byte FCS `+256`
    (`witness_zstd_multiblock_raw_rle_fcs256_valid`), compressed block with Window_Descriptor and 4-byte
    checksum trailer plus `FLAG-FORBID-COMPRESSED` rejection
    (`witness_zstd_compressed_window_checksum_valid_and_forbid`), and skippable frame acceptance plus
    `FLAG-FORBID-SKIPPABLE` rejection (`witness_zstd_skippable_valid_and_forbid`). **Honest framing scope:**
    validates RFC 8878 frame headers, window/FCS/block-storm caps (enforcing a local reference-decoder
    `windowLog 31` 3.75 GiB = `4,026,531,840` window ceiling while RFC 8878 s3.1.1.1.2 represents up to
    `3.75 TiB` at `wd = 0xFF`), skippable frames, and block-chain framing (with exact decoded byte count and
    FCS checks on Raw/RLE-only frames and `raw_rle <= fcs` bound on mixed Raw/RLE + Compressed frames),
    while full FSE/Huffman compressed-block entropy decoding and `xxHash64` content-checksum verification
    remain in [`lib/zstd.aln`](../lib/zstd.aln). 100% `#print axioms`-audited;
    [`zstd mutants`](../bench/verify/zstd_checked/mutants.sexp) verifies catalog IDs,
    public-theorem targets, pinned Lean 4 proof kills (`100/100` KILLED), and 500,000-iteration decorrelated
    differential/property fuzzing (`0` violations), while exported-API non-equivalence and pairwise
    distinctness (`101/101` signatures) were verified via an independent empirical audit; clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked LZ4 Frame Format v1.6.4 + Skippable Frames + xxHash32 + Compressed Block Bounds Codec (`bench/verify/lz4_checked/`):**
  - **Directory / Files:** [`bench/verify/lz4_checked/`](../bench/verify/lz4_checked/) (`Lz4CheckedExtracted`, `Lz4CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 40
  - **Total Theorems:** 94
  - **Make Target / Notes:** `make verify-lz4-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 60 typed production roots from
    [`lib/lz4_checked.aln`](../lib/lz4_checked.aln) via
    [`check-lean-extraction.aln --suite lz4-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (23 public / 77 total in `Lz4CheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus 8 `*_aval_bridge` theorems and 9 `*_spec` termination theorems
    `lz4_checked_clear_short_meta_spec`, `lz4_checked_xxh_tail_loop_spec`,
    `lz4_checked_xxh_stripes_loop_spec`, `lz4_checked_xxh_uncomp_chain_spec`,
    `lz4_checked_scan_ext_len_spec`, `lz4_checked_validate_comp_block_spec`,
    `lz4_checked_scan_blocks_into_spec`, `lz4_checked_copy_u8_loop_spec`, and
    `lz4_checked_write_uncomp_blocks_spec` checked by Lean `termination_by`/`decreasing_by` in
    `Lz4CheckedExtracted.lean` which carries `variable [AValModel]` for byte-vector builtins).
    **Complexity:** linear `O(n)` zero-allocation (structural framing runs in one `O(n)` pass;
    when `C.Checksum` is set on uncompressed-only frames, `xxh-uncomp-chain` verifies `Content_Checksum` in
    a second `O(n)` streaming pass, and `lz4-encode-uncomp-into` runs linear `O(n)` `xxHash32` + copy).
    **Universal theorems (19 + 9 `*_spec`):** `lz4-flags-valid?` `0..7` (bits `0..2`:
    `1=FLAG-ALLOW-TRAILING`, `2=FLAG-FORBID-DICT`, `4=FLAG-FORBID-SKIPPABLE`) and bounds/LE16/LE32 exactness
    (`lz4_flags_and_bounds_exact_universal`), undersized-meta (`0..9` slots cleared to `-1` via
    `clear-short-meta`) and dirty reused 10-slot metadata overwrite hygiene on slots `0..9`
    (`len(meta) >= 10` writes `rc < 0` to slot `0` and clears slots `1..9` to `-1`;
    `lz4_meta_undersized_and_reuse_hygiene_universal`; 12-slot untouched slots `10..11` are
    regression-tested in
    [`tests/stdlib/codec/lz4_checked_test.aln`](../tests/stdlib/codec/lz4_checked_test.aln)), bad-args `-1`
    (over signed 61-bit Alien `i64` cap domain `0 .. 2^60 - 1`) and magic/header truncation `-2` rejection
    (`lz4_validate_bad_args_and_magic_universal`), FLG version/reserved bits & BD BlockMaxSize ID rules
    (`lz4_flg_bd_header_rules_universal`), Content_Size/DictID/HC truncation, Content_Size allocation-bomb
    caps, and `FLAG-FORBID-DICT` (`lz4_header_csize_dict_hc_truncation_universal`), `xxHash32` 32-bit
    u32/byte range bounds (`lz4_xxh32_range_bounds_universal`), Header Checksum (HC) mismatch rejection `-5`
    (`lz4_header_checksum_hc_mismatch_universal`), block framing truncation, Block_Checksum mismatch, and
    EndMark truncation `-6` (`lz4_block_framing_truncation_and_checksum_universal`), compressed-block
    extension length scanning (`lz4_comp_block_scan_ext_and_parse_len_universal`), compressed-block literal
    bounds (`lz4_comp_block_parse_lit_universal`), compressed-block match offset/window/BlockMax OOB rules
    (`lz4_comp_block_parse_match_universal`), compressed-block last-5/last-12 end-of-block rules and step
    invariants (`lz4_comp_block_end_rules_and_step_universal`), decoded-output/block-count bomb caps proving
    both rejection (`bsz > max_output - total_dec -> -8`) and exact acceptance boundary
    (`bsz <= max_output - total_dec -> bsz`) plus Content_Size mismatch `-8`
    (`lz4_bomb_caps_and_csize_mismatch_universal`), skippable frame bounds and `FLAG-FORBID-SKIPPABLE` `-9`
    (`lz4_skippable_frame_rules_universal`), uncompressed-only Content_Checksum mismatch `-10` and
    trailing-byte smuggling `-11` (`lz4_content_checksum_and_trailing_universal`), error-slot clearing
    hygiene (`lz4_validate_into_error_hygiene_universal`), `lz4-valid?` iff positive return code
    (`lz4_valid_iff_rc_pos_universal`), uncompressed-frame encoder sizing and preflight check
    (`lz4_encode_uncomp_size_and_check_universal`), and error-unchanged destination safety `-1`/`-12` plus
    universal 64-bit `Content_Size`, `HC` (including `>= 16 MiB`), and `65536` block-split header word on
    `lz4-encode-uncomp-into` (`lz4_encode_uncomp_into_error_untouched_universal`). **Concrete witness
    theorems (4):** xxHash32 empty-input vector `0x02CC5D05` (`witness_xxh32_empty_vector`), canonical
    uncompressed-frame encode -> `lz4-validate-frame-into` round-trip (`witness_encode_uncomp_roundtrip`),
    compressed block literal+match acceptance (`witness_comp_block_literal_and_match_accepted`), and
    skippable frame acceptance vs `FLAG-FORBID-SKIPPABLE` rejection
    (`witness_skippable_frame_accepted_and_forbid`). **Proof vs test scope & dictionary policy:** Lean
    proves `xxHash32` 32-bit range bounds and checksum-mismatch rejection (`-5`/`-6`/`-10`), while
    executable `xxHash32` bit-exact parity against [`lib/lz4.aln`](../lib/lz4.aln) and reference vectors is
    verified in [`tests/stdlib/codec/lz4_checked_test.aln`](../tests/stdlib/codec/lz4_checked_test.aln) and
    the independent-oracle fuzzer. `lz4_checked` parses optional 4-byte `DictID` headers and rejects
    compressed back-references reaching into an external dictionary (`offset > in-frame decoded history`,
    `-7`) under default flags, while [`lib/lz4.aln`](../lib/lz4.aln) rejects ANY frame with `DictID` set;
    callers requiring header-level rejection of `DictID` frames (matching `lib/lz4.aln`) should pass
    `FLAG-FORBID-DICT` (`-4`). Full LZ4 decompression and compressed-stream Content_Checksum verification
    live in [`lib/lz4.aln`](../lib/lz4.aln). 100% `#print axioms`-audited, plus the checked-in
    [`lz4 mutants`](../bench/verify/lz4_checked/mutants.sexp) gate verifying `100/100`
    target-pinned real-production semantic mutants KILLED across all `23` public theorems on Lean 4.36.0 +
    `500,000` decorrelated fuzz iterations with `0` violations; clean-room checked-wire pattern inspired by
    `anthropics/rattle`)
- **Checked RFC 9639 FLAC Framing, Metadata Block Chain & CRC-8 Frame-Sync Audio Codec (`bench/verify/flac_checked/`):**
  - **Directory / Files:** [`bench/verify/flac_checked/`](../bench/verify/flac_checked/) (`FlacCheckedExtracted`, `FlacCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 39
  - **Total Theorems:** 95
  - **Make Target / Notes:** `make verify-flac-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 52 typed production roots from
    [`lib/flac_checked.aln`](../lib/flac_checked.aln) via
    [`check-lean-extraction.aln --suite flac-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (23 public / 79 total in `FlacCheckedProof.lean` with `0` `AValModel` references and
    `0 eval*_eq`, plus 11 extracted recursive-loop `*_spec` theorems and 5 `*_aval_bridge` theorems in `FlacCheckedExtracted.lean` whose
    termination is checked by Lean `termination_by`/`decreasing_by` and which carries `variable [AValModel]`
    for byte-vector builtins: `flac_checked_zero_u8_loop_spec`, `flac_checked_clear_short_meta_spec`,
    `flac_checked_crc8_loop_spec`, `flac_checked_crc16_loop_spec`, `flac_checked_all_zero_loop_spec`,
    `flac_checked_all_ff_loop_spec`, `flac_checked_be_gt_loop_spec`,
    `flac_checked_check_seektable_loop_spec`, `flac_checked_check_vorbis_entries_spec`,
    `flac_checked_check_cuesheet_tracks_spec`, `flac_checked_walk_meta_blocks_spec`). **Universal theorems
    (19 + 11 extracted `*_spec`):** `flac-flags-valid?` (`0..31`, bits `0..4`, with bit 0
    `FLAG-REQUIRE-FRAME` = `1` and bit 1 `FLAG-METADATA-ONLY` = `2` mutually exclusive, i.e. 24 valid
    values) and span/bounds exactness (`flac_flags_and_bounds_exact_universal`), undersized-meta
    (`< 10`-slot `meta` clears slots `0..len-1` to `-1` via `clear-short-meta`) and `>= 10`-slot dirty
    reused-`meta` overwrite hygiene (overwriting slots `0..9` while leaving slots `>= 10` untouched)
    (`flac_meta_undersized_and_reuse_hygiene_universal`), `"fLaC"` magic & `< 42 B` truncation `-2`
    (`flac_magic_and_truncation_universal`), mandatory first 34-byte `STREAMINFO` & duplicate `STREAMINFO`
    `-3` (`flac_streaminfo_mandatory_and_duplicate_universal`), `STREAMINFO`
    block/frame/sample-rate/channel/bps/total-samples bounds `-4` (`flac_streaminfo_bounds_universal`),
    metadata block framing (`type 127`, non-zero `PADDING`, reserved `> 6`, truncation, missing `LAST`,
    bitwise-OR `flags_seen` preservation across repeated `PADDING`) `-5` & metadata block storm DoS `-6`
    (`flac_meta_block_framing_and_dos_universal`), singleton `SEEKTABLE` enforcement, 18-byte alignment,
    monotonicity & non-zero `frame_samples` `-7` (`flac_seektable_validation_universal`), singleton
    `VORBIS_COMMENT` enforcement, vendor/entry framing, trailing-byte rejection, cap & forbid policy `-8`
    (`flac_vorbis_comment_validation_universal`), `PICTURE` type `<= 20`, exact TLV framing with
    trailing-byte rejection, payload cap & forbid policy `-9` (`flac_picture_validation_universal`),
    `CUESHEET` (`< 396 B`, `num_tracks < 1`, track/index truncation) / `APPLICATION` framing &
    `FLAG-METADATA-ONLY` trailing-byte rejection `-11`
    (`flac_cuesheet_application_and_metadata_only_universal`), first audio frame structural guards (non-zero
    first frame/sample number `b4 != 0` and zero extended sample rates `rt_code = 12/13/14`) `-10`
    (`flac_utf8_coded_num_validation_universal`), first audio frame sync header, 32-bit PCM (`bp_code = 7`
    accepted per RFC 9639 Table 17; only `bp_code = 3` rejected), `frame_bs <= STREAMINFO.max_block_size`,
    channel consistency & exact CRC-8 (`poly 0x07`) checksum `-10`
    (`flac_first_frame_hdr_sync_and_crc8_universal`), CRC-8 step & `0..255` range
    (`flac_crc8_step_and_range_universal`), CRC-16 (`poly 0x8005`) step & `0..65535` range
    (`flac_crc16_step_and_range_universal`), invalid args/bounds/flags `-1`
    (`flac_validate_into_bad_args_and_flags_universal`), `flac-validate-into` error-slot clearing hygiene
    with buffer-bounded loop fuel (`max-meta-blocks` up to `2^60 - 1` never overflows 61-bit fixnums)
    (`flac_validate_into_error_hygiene_universal`), `flac-valid?` iff positive return code
    (`flac_valid_iff_rc_pos_universal`), canonical silent encoder sizing & preflight check
    (`flac_encode_silent_size_and_check_universal`), and error-unchanged destination safety `-1`/`-12` on
    `flac-encode-silent-into` (`flac_encode_silent_error_leaves_dst_untouched_universal`). **Concrete
    witness theorems (4):** canonical silent encode -> `flac-validate-into` round-trip over `0xAA`-canaried
    buffers (`witness_encode_silent_roundtrip`), full metadata chain + first audio frame acceptance
    (`witness_full_metadata_chain_and_frame_accepted`), `FLAG-METADATA-ONLY` stream acceptance
    (`witness_metadata_only_stream_accepted`), and RFC 9639 CRC-8/CRC-16 check vectors
    (`witness_rfc9639_crc8_crc16_check_vectors`). **Honest framing scope:** validates `"fLaC"` magic,
    mandatory first `STREAMINFO`, complete metadata block chain, and first audio frame sync header + CRC-8;
    full multi-frame LPC/Rice decoding, MD5 verification, and per-frame CRC-16 remain the downstream
    decoder's responsibility in [`lib/flac.aln`](../lib/flac.aln). `CUESHEET` checks the 396-byte header,
    `num_tracks >= 1`, and per-track 36B + `12*nidx`B truncation bounds (without validating
    CD-DA/ISRC/index-point contents or rejecting trailing bytes after the track table); rejecting
    `sample_rate == 0` (`STREAMINFO`) and `frame_samples == 0` (`SEEKTABLE`) are strict audio-only policies
    beyond RFC 9639. 100% `#print axioms`-audited, plus 500,000-iteration decorrelated differential/property
    fuzzing (`0` violations) and 100/100 target-pinned real-production semantic mutants KILLED across 22
    `FlacCheckedProof.lean` public theorems on Lean 4.36.0 via
    [`flac mutants`](../bench/verify/flac_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked ITU-T T.81 / JFIF 1.02 JPEG Anti-CVE Validator & 1x1 Baseline Encoder (`bench/verify/jpeg_checked/`):**
  - **Directory / Files:** [`bench/verify/jpeg_checked/`](../bench/verify/jpeg_checked/) (`JpegCheckedExtracted`, `JpegCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 50
  - **Total Theorems:** 97
  - **Make Target / Notes:** `make verify-jpeg-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 73 typed production roots from
    [`lib/jpeg_checked.aln`](../lib/jpeg_checked.aln) via
    [`check-lean-extraction.aln --suite jpeg-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (26 public / 73 total in `JpegCheckedProof.lean` with `0` `AValModel` references, plus 12
    extracted `*_spec` termination theorems and 12 `*_aval_bridge` theorems in `JpegCheckedExtracted.lean` which carries
    `variable [AValModel]` for byte-vector builtins; `0 eval*_eq`). Covers undersized `< 12`-slot `meta`
    clearing via `clear-short-meta`, SOI/EOI framing, bounded `<= 16` `0xFF` fill bytes, trailing-byte
    smuggling, 61-bit overflow-free dimension/pixel/decoded-byte caps (2 bytes/sample for 12-bit frames),
    strict 8-bit `SOF0` vs 12-bit `SOF2` + flag gating, MCU block budget `sum(H_i*V_i) <= 10`, DQT
    zero-entry CVE rejection and 16-bit DQT precision coherence in both segment orders, DHT strict Kraft
    `< 65536`, zero-symbol rejection, DC/AC symbol ranges including progressive `SOF2` AC `EOBRUN`
    `0x10..0xE0` (rejected on `SOF0` in both segment orders) and baseline `SOF0` table IDs `0..1` in both
    segment orders, SOS spectral/component-declaration order/duplicate baseline scan rejection, raw DC
    refinement without DC Huffman table, per-component progressive DC successive-approximation bitplanes
    (`Ah == prev_Al`, `Al == Ah - 1`), empty-ECS rejection including empty restart intervals between or
    after `RSTm` markers, DRI/RST sequencing, APP/COM metadata budgets, and 146-byte 1x1 baseline grayscale
    encoder round-trip safety. Scope: progressive AC initial-before-refinement is tracked per component
    rather than per individual coefficient `1..63`, keeping zero-alloc O(1) framing state. 100%
    `#print axioms`-audited; [`jpeg mutants`](../bench/verify/jpeg_checked/mutants.sexp)
    verifies `117/117` target-pinned real-production semantic mutants KILLED across `26/26` public proof
    theorems on Lean 4.36.0 plus `500,000` decorrelated fuzz (`0` violations) across baseline, progressive
    `SOF2`, and 12-bit `SOF2` seeds; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked Bzip2 (`BZh1..9`) Stream Header, EOS Trailer, Big-Endian CRC-32 & First-Block BWT/Huffman Framing Codec (`bench/verify/bzip2_checked/`):**
  - **Directory / Files:** [`bench/verify/bzip2_checked/`](../bench/verify/bzip2_checked/) (`Bzip2CheckedExtracted`, `Bzip2CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 39
  - **Total Theorems:** 66
  - **Make Target / Notes:** `make verify-bzip2-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 42 typed production roots from
    [`lib/bzip2_checked.aln`](../lib/bzip2_checked.aln) via
    [`check-lean-extraction.aln --suite bzip2-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (24 public / 51 total in `Bzip2CheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus 6 `*_aval_bridge` theorems and 9 `*_spec` termination theorems
    `bzip2_checked_clear_short_meta_loop_spec`, `bzip2_checked_crc32_loop_spec`,
    `bzip2_checked_read_bits_loop_spec`, `bzip2_checked_scan_bitmap_loop_spec`,
    `bzip2_checked_skip_unary_sel_spec`, `bzip2_checked_parse_selectors_loop_spec`,
    `bzip2_checked_parse_delta_sym_loop_spec`, `bzip2_checked_parse_delta_syms_loop_spec`, and
    `bzip2_checked_parse_delta_groups_loop_spec` checked by Lean `termination_by`/`decreasing_by` in
    `Bzip2CheckedExtracted.lean` which carries `variable [AValModel]` for byte-vector builtins).
    **Universal theorems (19 + 9 `*_spec`):** `bzip2-flags-valid?` exact range `0..7` (bits `0..2`:
    `1=FLAG-ALLOW-TRAILING`, `2=FLAG-FORBID-RANDOMIZED`, `4=FLAG-FORBID-EMPTY`)
    (`bzip2_flags_valid_iff_universal`), `bzip2-has-magic?` 3-byte `"BZh"` prefix + minimum 14-byte span
    exactness (block-size level `'1'..'9'` and `max-level` are validated separately in `bzip2-validate-into`
    returning `-3`) (`bzip2_has_magic_iff_universal`), MSB-first big-endian CRC-32 (`poly 0x04C11DB7`)
    empty/bad-args and per-byte step exactness (`bzip2_crc32_empty_and_bad_args_universal`,
    `bzip2_crc32_step_exact_universal`), metadata constructor/reader and undersized-meta (`0..9` slots
    cleared to `-1`) + dirty reused 10-slot error overwrite hygiene (`bzip2_meta_new_and_rc_universal`,
    `bzip2_clear_short_meta_universal`, `bzip2_meta_fail_universal`), bad-args/bounds/flags/caps `-1`
    rejection (`bzip2_validate_bad_args_universal`), `< 14`-byte truncation / invalid `"BZh"` magic `-2` and
    invalid level / `level > max-level` `-3` (`bzip2_validate_bad_magic_and_level_universal`), 0-block
    empty-stream EOS trailer combined CRC `-5`, `FLAG-FORBID-EMPTY` `-7`, trailing-byte smuggling `-11`, and
    empty-stream acceptance (`bzip2_empty_stream_errors_universal`, `bzip2_empty_stream_accept_universal`),
    compressed first-block 48-bit magic/truncation `-4`, `blockRandomised` under `FLAG-FORBID-RANDOMIZED`
    `-6`, and 24-bit BWT `origPtr >= level * 100,000` `-6`
    (`bzip2_block_header_trunc_rand_origptr_universal`), symbol-map bitmap truncation and `nInUse == 0` `-7`
    (`bzip2_block_bitmap_error_universal`), Huffman `nGroups`/`nSelectors` bounds and unary selector
    `< nGroups` `-8` (`bzip2_huffman_groups_and_selectors_errors_universal`), delta bit-length table `1..20`
    range `-8` and `-9` minimum 10-byte EOS trailer headroom after the first-block header plus
    `max-buf-bytes` input cap (does not scan compressed bitstream payloads to locate EOS in non-empty
    streams) (`bzip2_huffman_delta_and_headroom_universal`), canonical 14-byte empty-stream encoder
    sizing/preflight, error-unchanged destination safety `-1`/`-12`, and universal encode ->
    `bzip2-validate-into` round-trip (`bzip2_encode_empty_size_and_check_universal`,
    `bzip2_encode_empty_into_error_untouched_universal`, `bzip2_encode_empty_into_roundtrip_universal`), and
    error messages / wrapper consistency (`bzip2_err_msg_and_wrappers_universal`). **Concrete witness
    theorems (5):** big-endian CRC-32 `"123456789"` vector (`witness_crc32_123456789`), level-9 empty-stream
    acceptance (`witness_empty_stream_level9_accepted`), compressed first-block acceptance
    (`witness_compressed_block_accepted`), compressed first-block anti-CVE rejections
    (`witness_compressed_block_anti_cve_rejections`), and level-1 empty-stream encode -> validate round-trip
    (`witness_encode_empty_level1_roundtrip`). **Honest framing scope:** `bzip2_checked` validates the
    stream header (`bzip2-has-magic?` checks the 3-byte `"BZh"` prefix and minimum 14-byte span, while
    block-size level `'1'..'9'` and `max-level` are validated separately in `bzip2-validate-into` returning
    `-3`), BWT buffer-size cap, exact big-endian CRC-32, empty-stream EOS trailer + combined CRC, and
    first-block BWT `origPtr` + Huffman symbol-map/selector/delta framing (`nSelectors <= 18002` enforces
    the canonical `BZ_MAX_SELECTORS` ceiling matching `lib/compress/bzip2_decode.aln`, stricter than
    `bzip2 1.0.8`, which tolerates `18003..32767` by clamping extra selectors) plus `-9` minimum 10-byte EOS
    trailer headroom after the first-block header and the `max-buf-bytes` input cap (it does not scan
    compressed bitstream payloads to locate EOS in non-empty streams); full Huffman/MTF/inverse-BWT/RLE
    decompression and block/combined CRC verification on non-empty streams live in
    [`lib/compress/bzip2.aln`](../lib/compress/bzip2.aln). 100% `#print axioms`-audited, plus the checked-in
    [`bzip2 mutants`](../bench/verify/bzip2_checked/mutants.sexp) gate verifying
    `100/100` target-pinned real-production semantic mutants KILLED across all `24/24`
    `Bzip2CheckedProof.lean` public theorems on Lean 4.36.0 + `500,000` decorrelated fuzz iterations with
    `0` violations; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked XZ File Format v1.0.4 Anti-CVE Codec (`bench/verify/xz_checked/`):**
  - **Directory / Files:** [`bench/verify/xz_checked/`](../bench/verify/xz_checked/) (`XzCheckedExtracted`, `XzCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 43
  - **Total Theorems:** 113
  - **Make Target / Notes:** `make verify-xz-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 61/61 production roots from
    [`lib/xz_checked.aln`](../lib/xz_checked.aln) via
    [`check-lean-extraction.aln --suite xz-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean 4.36.0
    proofs (`23` public = `19` universal + `4` concrete `witness_*` / `93` total in `XzCheckedProof.lean`
    with `0` `AValModel`, `0` `eval*_eq`, `0 sorry`, `0` custom axioms, plus `15` public / `15` total
    extracted recursive-loop `*_spec` theorems in `XzCheckedExtracted.lean` whose termination is checked by
    Lean's `termination_by`/`decreasing_by`; including 5 `*_aval_bridge` theorems, the combined count is `43` public / `113` total). **Universal theorems (19 +
    15 extracted `*_spec`):** `xz-flags-valid?` exact `0..7` bitmask (`1 = FLAG-ALLOW-TRAILING`,
    `2 = FLAG-REQUIRE-CHECK`, `4 = FLAG-FORBID-BCJ` forbidding BCJ `0x04..0x09` only while allowing Delta
    `0x03`), `check-bounds`/`check-span`, and `pad4-len` (`xz_flags_and_bounds_exact_universal`), undersized
    `0..9`-slot `meta` clearing to `-1` via `clear-short-meta` (`xz-meta-rc -> -1`) and `>= 10`-slot reuse
    clearing (`xz_meta_undersized_and_reuse_hygiene_universal`), invalid args/bounds/flags/signed 61-bit
    Alien `i64` caps `-1` and truncated `< 32B` / bad Stream Header magic `-2`
    (`xz_validate_bad_args_truncation_and_header_magic_universal`), Stream Header flags, exact IEEE CRC-32
    mismatch `-3`, and `FLAG-REQUIRE-CHECK` rejecting Check Type `None` `-10`
    (`xz_stream_header_flags_crc_and_require_check_universal`), `xz-validate-header-into` exactness
    (`xz_validate_header_into_exact_universal`), exact forward-derived Stream Footer magic `-2`,
    flags/CRC-32 `-3`, `Backward_Size` `-4`, 4-byte-aligned Stream Padding corruption, and member-1 trailing
    policy without `FLAG-ALLOW-TRAILING` `-11` (`xz_footer_magic_padding_and_trailing_policy_universal`),
    forward LZMA2 chunk-header walk (`ctrl`, `lc/lp/pb < 225`, uncompressed cap `-6`, framing `-9`) and
    Pass-2 lockstep Block-vs-Index record verification `-9`
    (`xz_footer_flags_crc_and_backward_size_bounds_universal`), VLI non-minimal encoding, 9-byte overflow,
    and truncation rejection `-5` (`xz_vli_bounds_overflow_and_nonminimal_universal`), Index indicator `-4`,
    count vs `blocks_seen` `-9`, padding, length, and exact IEEE CRC-32 rejection `-5`
    (`xz_index_padding_length_and_crc32_universal`), Index record-count and uncompressed-size bomb caps &
    signed 61-bit overflow safety `-6` (`xz_index_records_bomb_caps_and_overflow_safety_universal`), forward
    block walk (`-4`/`-6`) and Block Header size, flags, VLI, padding, and exact IEEE CRC-32 rejection `-7`
    (`xz_block_header_size_flags_crc32_and_pad_universal`), LZMA2 `xz-dict-size` exactness and bounds up to
    4 GiB (`xz_dict_size_exact_and_bounds_universal`), filter-chain validation guarding LZMA2
    dictionary-size bombs, final LZMA2 `0x21` filter, BCJ `start_offset` alignment per XZ v1.0.4 s5.3.2 (x86
    any, ARMThumb 2B, PPC/ARM/SPARC 4B, IA64 16B), ARM64 (XZ Utils 5.4.0, `0x0A`) and RISC-V (XZ Utils
    5.6.0, `0x0B`) rejection, and `FLAG-FORBID-BCJ` allowing Delta (`0x03`) `-8`
    (`xz_filter_chain_lzma2_dict_bomb_and_forbid_bcj_universal`), Block/LZMA2 tail bounds and non-zero Block
    padding `-9` (`xz_block_index_desync_and_block_pad_universal`), IEEE CRC-32 step/range bounds
    (`xz_crc32_step_and_range_universal`), `xz-validate-into` error hygiene
    (`xz_validate_into_error_hygiene_universal`), `xz-valid?` iff positive rc
    (`xz_valid_iff_rc_pos_universal`), canonical uncompressed-LZMA2 single-block encoder size/check
    exactness (`xz_encode_raw_size_and_check_universal`), and error-unchanged destination safety `-12`
    (`xz_encode_raw_into_error_leaves_dst_untouched_universal`). **Concrete witness theorems (4):** standard
    IEEE CRC-32 `"123456789" -> 0xCBF43926` vector (`witness_crc32_123456789_vector`), minimal 32-byte empty
    stream (`witness_minimal_empty_32b_stream`), 4-byte zero Stream Padding acceptance
    (`witness_stream_with_4b_zero_padding`), and canonical `xz-encode-raw-into` -> `xz-validate-into`
    round-trip (`witness_encode_raw_roundtrip`). **Scope & Verification Notes:** validates XZ v1.0.4 framing
    via a 2-pass linear `O(n)` forward architecture (exact IEEE CRC-32 on Stream Header, Block Header,
    Index, and Stream Footer + forward LZMA2 chunk-header walk + LZMA2 dict-size & BCJ
    alignment/filter-chain checks + Pass-2 lockstep Block-vs-Index alignment); ARM64 (XZ Utils 5.4.0,
    `0x0A`) and RISC-V (XZ Utils 5.6.0, `0x0B`) filters are intentionally rejected under XZ File Format
    v1.0.4 (`-8`), and full LZMA2 range decompression and CRC-64/SHA-256 payload verification live in
    [`lib/compress/xz.aln`](../lib/compress/xz.aln); Lean proves CRC-32 step/range/rejection properties and
    the concrete `"123456789" -> 0xCBF43926` witness while executable bit-level IEEE 802.3 CRC-32 parity is
    checked by [`tests/stdlib/checked/xz_checked_test.aln`](../tests/stdlib/checked/xz_checked_test.aln) and
    [`xz mutants`](../bench/verify/xz_checked/mutants.sexp). 100% `#print axioms`-audited;
    [`xz mutants`](../bench/verify/xz_checked/mutants.sexp) verifies catalog IDs, public
    theorem targets, pinned Lean 4 kills (`100/100`), and 500,000-iteration decorrelated fuzzing (`0`
    violations); clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked OpenType / TrueType SFNT Font Codec (`bench/verify/ttf_checked/`):**
  - **Directory / Files:** [`bench/verify/ttf_checked/`](../bench/verify/ttf_checked/) (`TtfCheckedExtracted`, `TtfCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 42
  - **Total Theorems:** 127
  - **Make Target / Notes:** `make verify-ttf-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 69 typed production roots from
    [`lib/ttf_checked.aln`](../lib/ttf_checked.aln) via
    [`check-lean-extraction.aln --suite ttf-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (24 public = 20 universal + 4 concrete `witness_*` / 109 total in `TtfCheckedProof.lean`
    with `0` `AValModel`, `0` `eval*_eq`, `0 sorry`, and `0` custom axioms, plus 15 public / 15 total
    extracted `*_spec` theorems and 3 `*_aval_bridge` theorems in `TtfCheckedExtracted.lean` whose recursive termination is checked by Lean
    `termination_by`/`decreasing_by` and which carries `variable [AValModel]` for byte-vector builtins).
    **Universal theorems (20 + 15 `*_spec`):** `ttf-flags-valid?` exact bitmask `0..31` (bits `0..4`) and
    span/bounds exactness (`ttf_flags_and_bounds_exact_universal`), undersized-meta (`0..9` slots cleared to
    `-1` via `clear-short-meta`) and dirty reused-meta overwrite hygiene
    (`ttf_meta_undersized_and_reuse_hygiene_universal`), bad-args `-1` rejection including
    `max-cmap-subtables <= 64` (`ttf_validate_bad_args_universal`), SFNT offset-table framing (`0x00010000`,
    `'true'`, `'OTTO'`), `numTables` caps, and `FLAG-TRUETYPE-ONLY` policy
    (`ttf_offset_table_and_otto_policy_universal`), ascending unique table-directory entries,
    `FLAG-STRICT-ALIGN` (4B offset alignment, physical 4B-padded bounds, and `0x00` physical pad bytes), and
    strict binary-search header (`searchRange`/`entrySelector`/`rangeShift`) validation
    (`ttf_dir_entry_and_strict_header_universal`), overlapping SFNT table-directory rejection (4B-padded
    under `FLAG-STRICT-ALIGN`; `ttf_overlapping_tables_rejected_universal`), missing required core table
    (`head`, `maxp`, `hhea`, `hmtx`, `cmap`; `loca`+`glyf` or `CFF `/`CFF2`) rejection
    (`ttf_missing_core_table_rejected_universal`), exact `head.len == 54`, magic `0x5F0F3CF5`, `unitsPerEm`,
    `loca` format, and bounding-box checks (`ttf_check_head_exact_universal`), `maxp`/`hhea`/`hmtx` metric
    desync & glyph-count bomb rejection (`ttf_check_maxp_hhea_hmtx_exact_universal`), exact
    `loca.len == need` & `loca`/`glyf` out-of-bounds/non-monotonic glyph offset rejection
    (`ttf_check_loca_glyf_bounds_and_monotonicity_universal`), `cmap` directory, `cmap-sub-seen?`
    shared-subtable offset deduplication, cumulative non-deduplicated declared subtable byte budget
    `<= clen - cdir`, & subtable dispatch (`ttf_check_cmap_exact_universal`), `cmap` Format
    0/2/4/6/8/10/12/13/14 bounds & unrecognized format rejection including Format 2 `>= 526` and
    `subHeaderKeys`/subheader/`glyphIndexArray` lower+upper bounds, Format 4 strictly non-overlapping
    `prev_end < startCode` segments, and Format 14 UVS header/count spans strictly after the selector
    records (`>= 10 + 11 * nvsr`) with exact count-span bounds
    (`ttf_check_cmap_fmt4_fmt12_rejected_universal`), OpenType per-table & whole-font `0xB1B0AFBA` u32-sum
    checksum tampering rejection over the full supplied span `[pos..end)` under `FLAG-VERIFY-CHECKSUMS`
    (`ttf_checksum_mismatch_rejected_universal`), trailing-byte rejection under `FLAG-FORBID-TRAILING`
    (`ttf_trailing_bytes_rejected_universal`), `ttf-validate-into` error-slot clearing hygiene
    (`ttf_validate_into_error_hygiene_universal`), `ttf-valid?` iff positive return code
    (`ttf_valid_iff_rc_pos_universal`), canonical minimal SFNT framing fixture encoder sizing and preflight
    check (`ttf_encode_minimal_size_and_check_universal`), error-unchanged destination safety on
    `ttf-encode-minimal-into` (`ttf_encode_minimal_error_leaves_dst_untouched_universal`), non-empty error
    messages (`ttf_err_msg_nonempty_universal`), and sorted table-directory binary search
    (`ttf_find_tag_binary_search_universal`). **Concrete witness theorems (4):** canonical minimal 7-table
    TrueType SFNT framing fixture encode -> `ttf-validate-into` round-trip
    (`witness_encode_minimal_roundtrip`), OTTO/CFF acceptance (`witness_otto_cff_accepted`), corrupt `head`
    checksum rejection (`witness_corrupt_head_checksum_rejected`), and overlapping tables rejection
    (`witness_overlapping_tables_rejected`). **Honest scope:** validates SFNT table-directory framing, core
    SFNT table headers/bounds, `loca` monotonicity, `cmap` Format 0/2/4/6/8/10/12/13/14 subtable bounds
    (including Format 2 subheaders + glyphIndexArray lower/upper bounds, Format 4 non-overlapping segments,
    Format 14 bounds-checked UVS header/count spans after the selector records, `cmap-sub-seen?`
    shared-subtable offset deduplication, and cumulative non-deduplicated subtable byte budget
    `<= clen - cdir`), and optional OpenType per-table & whole-font `0xB1B0AFBA` checksums over
    `[pos..end)`; `ttf-encode-minimal-into` emits a minimal 7-table TrueType framing fixture (accepted by
    `ttf_checked`, `lib/ttf.aln`, and FreeType `fc-scan`, omitting the OpenType-required tables `name`,
    `post`, and `OS/2`, with `maxp.maxZones = 0`); glyph outline rasterization and shaping live in
    [`lib/ttf.aln`](../lib/ttf.aln). 100% `#print axioms`-audited, plus `500,000`-iteration decorrelated
    differential/property fuzzing (`0` violations) and `100/100` target-pinned Lean 4 kills across all
    `24/24` public proof theorems via
    [`ttf mutants`](../bench/verify/ttf_checked/mutants.sexp); clean-room checked-wire
    pattern inspired by `anthropics/rattle`)
- **Checked Microsoft PE32 (`0x10B`) / PE32+ (`0x20B`) COFF Anti-CVE Structural Validator & Canonical Minimal PE32+ Encoder (`bench/verify/pe_checked/`):**
  - **Directory / Files:** [`bench/verify/pe_checked/`](../bench/verify/pe_checked/) (`PeCheckedExtracted`, `PeCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 43
  - **Total Theorems:** 104
  - **Make Target / Notes:** `make verify-pe-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 57 typed production roots from
    [`lib/pe_checked.aln`](../lib/pe_checked.aln) via
    [`check-lean-extraction.aln --suite pe-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean 4.36.0
    proofs (28 public / 89 total in `PeCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`, `0 sorry`, and
    `0` custom axioms, plus 6 `*_aval_bridge` theorems and 9 `*_spec` termination theorems
    `pe_checked_clear_short_meta_loop_spec`, `pe_checked_scan_secs_loop_spec`,
    `pe_checked_overlap_inner_loop_spec`, `pe_checked_overlap_outer_loop_spec`,
    `pe_checked_all_zero_loop_spec`, `pe_checked_scan_win_certs_loop_spec`,
    `pe_checked_scan_ddirs_loop_spec`, `pe_checked_zero_range_loop_spec`, and `pe_checked_copy_u8_loop_spec`
    checked by Lean `termination_by`/`decreasing_by` in `PeCheckedExtracted.lean` which carries
    `variable [AValModel]` for byte-vector builtins). **Universal theorems (22 + 9 `*_spec`):**
    `pe-flags-valid?` exact range `0..15` (bits `0..3`: `1=FLAG-REQUIRE-PE32PLUS`, `2=FLAG-FORBID-WX`,
    `4=FLAG-REQUIRE-NX-ASLR`, `8=FLAG-FORBID-OVERLAY`) (`pe_flags_valid_iff_and_bits`), `pe-has-magic?` DOS
    `"MZ"` + `e_lfanew` + `"PE\0\0"` exactness (`pe_has_magic_iff`), metadata constructor/reader and
    undersized-meta (`0..9` slots cleared to `-1`) + dirty reused 10-slot error overwrite hygiene
    (`pe_meta_new_and_rc_spec`, `pe_clear_short_meta_clears_all_slots`, `pe_meta_fail_clears_slots_1_to_9`),
    bad-args/bounds/flags/caps `-1` rejection (`pe_validate_bad_args_neg1`), DOS `"MZ"`/`e_lfanew` `-2`,
    `"PE\0\0"` `-3`, and COFF File Header `-4` rejection (`pe_validate_dos_sig_coff_errors`), power-of-2 and
    alignment predicates (`pe_pow2_u32_and_aligned_spec`), PE32 (`0x10B`) & PE32+ (`0x20B`) Optional Header
    `-5` validation (`pe_validate_opt_hdr_spec`), Section Table bounds `-6` (including
    `SizeOfRawData % FileAlignment == 0` and `PointerToRawData == VirtualAddress` when
    `SectionAlignment < 4096`), W^X `-8` (including rejecting `SectionAlignment < 4096` under
    `FLAG-FORBID-WX`), and loop soundness (`pe_validate_one_sec_and_wx_spec`, `pe_scan_secs_loop_sound`),
    virtual/raw pairwise section non-overlap `-10` (`pe_secs_overlap_and_check_overlaps_sound`), exact
    8-byte-aligned `WIN_CERTIFICATE` framing / `align8` / zero-padding (`pe_scan_win_certs_spec`), single
    Data Directory entry and inductive `scan-ddirs` soundness for Certificate Table (`d == 4`) contiguity at
    `align8(max_sec_raw_end)` with zero pad bytes and exact 8-byte-aligned `WIN_CERTIFICATE` coverage vs
    non-cert (`d != 4`) `rva != 0` and `rva + size <= SizeOfImage` `-7` (`pe_validate_one_ddir_spec`,
    `pe_scan_ddirs_sound`), NX+ASLR `-9` (including rejecting COFF `IMAGE_FILE_RELOCS_STRIPPED` `0x0001`)
    and trailing overlay `-11` policies (`pe_nx_aslr_and_overlay_policy_spec`), wrapper equivalence and
    complete success/error-message specs (`pe_validate_wrapper_equiv`, `pe_err_msg_complete_spec`,
    `pe_validate_into_complete_success_spec`), and canonical minimal PE32+ encoder sizing/preflight,
    error-unchanged destination safety `-1`/`-12`, and universal encode -> `pe-validate-into` round-trip
    (`pe_encode_min64_size_and_check_spec`, `pe_encode_min64_into_error_leaves_dst_untouched`,
    `pe_encode_min64_into_roundtrip_universal`). **Concrete witness theorems (6):** `-1..-4`
    args/DOS/sig/COFF (`witness_err_neg1_to_neg4_args_dos_sig_coff`), `-5` PE32 & PE32+ Optional Header
    (`witness_err_neg5_opt_hdr_pe32_and_pe32plus`), `-6`/`-7` section & data directories
    (`witness_err_neg6_and_neg7_sec_and_ddirs`), `-8..-11` security policies
    (`witness_err_neg8_to_neg11_security_policies`), AMD64/ARM64 canonical minimal PE32+ round-trip & `-12`
    (`witness_encode_roundtrip_amd64_arm64_and_neg12`), and flags `0..15` & error messages
    (`witness_all_flags_0_to_15_and_err_msgs`). **Honest framing scope:** `pe_checked` validates DOS
    `"MZ"`/`e_lfanew`, `"PE\0\0"`, COFF, PE32/PE32+ Optional Header, Section Table + virtual/raw
    non-overlap, Data Directory non-zero RVA (`d != 4`) vs Certificate Table (`d == 4`)
    `align8(max_sec_raw_end)` contiguity + exact 8-byte-aligned `WIN_CERTIFICATE` framing, W^X and NX+ASLR
    PE header policy checks (note: W^X and NX/ASLR are PE header policy checks, and `FLAG-FORBID-WX` without
    `FLAG-REQUIRE-NX-ASLR` on PE32 does not enforce DEP), trailing overlay policy, and canonical minimal
    PE32+ encoder; [`lib/pe.aln`](../lib/pe.aln) parses imports, exports, and COFF symbols (not relocation
    or resource directory payloads). 100% `#print axioms`-audited, plus the checked-in
    [`pe mutants`](../bench/verify/pe_checked/mutants.sexp) gate verifying `100/100`
    target-pinned real-production semantic mutants KILLED across all `28/28` `PeCheckedProof.lean` public
    theorems on Lean 4.36.0 + `500,000` decorrelated fuzz iterations with `0` violations across `22/22`
    branch buckets; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked Snappy Raw Block & Framing v1.1 Codec (`bench/verify/snappy_checked/`):**
  - **Directory / Files:** [`bench/verify/snappy_checked/`](../bench/verify/snappy_checked/) (`SnappyCheckedExtracted`, `SnappyCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 37
  - **Total Theorems:** 89
  - **Make Target / Notes:** `make verify-snappy-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 47 typed production roots from
    [`lib/snappy_checked.aln`](../lib/snappy_checked.aln) via
    [`check-lean-extraction.aln --suite snappy-checked`](../bench/verify/check-lean-extraction.aln), Init-only
    Lean 4.36.0 proofs (`25` public = `20` universal + `5` concrete `witness_*` / `77` total in
    `SnappyCheckedProof.lean` with `0` `AValModel`, `0` `eval*_eq`, `0 sorry`, and `0` custom axioms, plus
    `7` public / `7` total extracted `*_spec` termination theorems in `SnappyCheckedExtracted.lean` whose
    recursive termination is checked by Lean `termination_by`/`decreasing_by` and which carries
    `variable [AValModel]` for byte-vector builtins; including 5 `*_aval_bridge` theorems, the combined count is `37` public / `89` total). **Universal
    theorems (20 + 7 `*_spec`):** `snappy-flags-valid?` exact bitmask `0..15`
    (`snappy_flags_valid_iff_universal`), 10-byte `"sNaPpY"` Stream Identifier magic predicate
    (`snappy_has_frame_magic_iff_universal`), Castagnoli CRC-32C (`0x82F63B78`) empty/bad-args/masking
    (`snappy_crc32c_empty_bad_args_and_mask_universal`) and per-byte step exactness
    (`snappy_crc32c_step_exact_universal`), 10-slot metadata allocation, undersized `0..9`-slot
    `clear-short-meta` clearing to `-1`, and error-slot hygiene
    (`snappy_meta_new_clear_short_and_fail_universal`), u32 LEB128 varint `uncompressed_length`
    bounds/5th-byte `< 16` (`snappy_parse_varint_u32_universal`), raw literal tag inline/extended bounds
    (`snappy_step_raw_lit_universal`), raw copy tag 1/2/4-byte offset (`offset > 0`,
    `offset <= decoded_pos`, `decoded_pos + copy_len <= declared_uncomp`) bounds
    (`snappy_step_raw_copy_universal`), raw block validation argument/cap/empty/error guards
    (`snappy_validate_raw_into_guards_universal`, `snappy_validate_raw_into_empty_and_errors_universal`),
    framed `0x00` compressed chunk (24-bit wire max `<= 16,777,211` B compressed + 4 B CRC, `<= 65536` B
    uncompressed) and `0x01` uncompressed chunk (`<= 65536` B, optional masked CRC-32C `-8`) validation
    (`snappy_validate_comp_chunk_universal`, `snappy_validate_uncomp_chunk_universal`), framing chunk-type
    dispatch covering `0xFF` repeated Stream Identifier policy, reserved unskippable `0x02..0x7F` (`-3`),
    and `0x80..0xFE` skippable/padding policy (`-9`) (`snappy_step_frame_chunk_dispatch_universal`), frame
    validation guards (`snappy_validate_frame_into_guards_universal`), frame chunk-scan termination,
    decompression-bomb caps (`total_uncomp > max-uncomp-bytes`, `chunks > max-chunks`), and empty-stream
    policy (`-10`) (`snappy_scan_frame_chunks_terminal_and_bounds_universal`), canonical uncompressed
    framing encoder size/preflight (`snappy_encode_frame_size_and_check_universal`), error-unchanged
    destination safety (`-12`) (`snappy_encode_frame_into_error_untouched_universal`), empty and
    single-chunk encode-validate round-trips (`snappy_encode_frame_into_empty_roundtrip_universal`,
    `snappy_encode_frame_into_single_chunk_roundtrip_universal`), and error-message/wrapper propagation
    (`snappy_err_msg_and_wrappers_universal`). **Concrete witness theorems (5):** standard Castagnoli
    CRC-32C `"123456789"` vector and masked value (`witness_crc32c_123456789_and_mask`), raw block
    literal+copy acceptance and rejection (`witness_raw_block_lit_and_copy_accepted_and_rejected`), framed
    compressed and uncompressed chunk acceptance (`witness_framed_compressed_and_uncompressed_accepted`),
    framed anti-CVE rejections (`witness_framed_anti_cve_rejections`), and canonical framing encoder
    round-trip with destination canary preservation
    (`witness_encode_frame_roundtrip_and_canary_preservation`). **Honest scope:** validates raw Snappy block
    varint/literal/copy bounds and exact decoded output length, plus Snappy Framing Format v1.1 `sNaPpY`
    stream identifiers, compressed/uncompressed/padding/skippable chunks, and optional masked Castagnoli
    CRC-32C (`0x82F63B78`) on uncompressed chunks. [`lib/compress/snappy.aln`](../lib/compress/snappy.aln)
    is raw-block only and does not parse Snappy frames or verify CRCs; **compressed-chunk (`0x00`) masked
    CRC-32C is NOT verified anywhere in `lib/`** (callers must bounded-decode compressed chunk payloads with
    [`lib/compress/snappy.aln`](../lib/compress/snappy.aln) and compare `snappy-mask-crc32c` themselves).
    Default `flags = 0` performs structural validation without verifying uncompressed-chunk CRCs;
    pass `FLAG-VERIFY-UNCOMP-CRC` (`2`) for uncompressed-chunk CRC integrity. 100% `#print axioms`-audited,
    plus `500,000`-iteration decorrelated fuzzing (`0` violations, `35/35` scenario buckets hit) and
    `100/100` target-pinned real-production semantic mutants KILLED across all `25/25`
    `SnappyCheckedProof.lean` public theorems on Lean 4.36.0 via
    [`snappy mutants`](../bench/verify/snappy_checked/mutants.sexp); clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked Mach-O 64-Bit (LE/BE) & Universal Fat Anti-CVE Loader Codec (`bench/verify/macho_checked/`):**
  - **Directory / Files:** [`bench/verify/macho_checked/`](../bench/verify/macho_checked/) (`MachoCheckedExtracted`, `MachoCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 44
  - **Total Theorems:** 127
  - **Make Target / Notes:** `make verify-macho-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 60 typed production roots from
    [`lib/macho_checked.aln`](../lib/macho_checked.aln) via
    [`check-lean-extraction.aln --suite macho-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (27 public / 110 total in `MachoCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus 9 `*_aval_bridge` theorems and 8 `*_spec` termination theorems
    `macho_checked_clear_short_meta_loop_spec`, `macho_checked_validate_sects_loop_spec`,
    `macho_checked_scan_cmds_loop_spec`, `macho_checked_fat_overlap_inner_spec`,
    `macho_checked_fat_check_arches_loop_spec`, `macho_checked_fat_validate_slices_loop_spec`,
    `macho_checked_zero_u8_loop_spec`, and `macho_checked_copy_u8_loop_spec` checked by Lean
    `termination_by`/`decreasing_by` in `MachoCheckedExtracted.lean` which carries `variable [AValModel]`
    for byte-vector builtins). **Universal theorems (22 + 8 `*_spec`):** `macho-flags-valid?` exact range
    `0..15` (bits `0..3`: `1=ALLOW-FAT`, `2=FORBID-WX`, `4=REQUIRE-PIE`, `8=REQUIRE-A64-OR-X64`)
    (`macho_flags_valid_iff_and_bits`), `macho-has-magic?` Mach-O 64 LE/BE and Universal Fat prefix
    exactness (`macho_has_magic_iff`), undersized `< 10`-slot `clear-short-meta` clearing & dirty reused
    10-slot error overwrite hygiene (`clear_short_meta_clears_all_slots`, `meta_fail_clears_slots_1_to_9`),
    bad-args/bounds/flags/caps `-1` rejection (`macho_validate_bad_args_rc_neg1`), truncation / bad magic /
    Fat-without-flag `-2` (`macho_validate_magic_and_truncation_rc_neg2`), Universal Fat (`0xCAFEBABE`)
    header/arch bounds, alignment `<= 30`, pairwise slice non-overlap `-3`, duplicate
    `(cputype, cpusubtype)` `-4`, and outer-vs-inner `(cputype, cpusubtype)` consistency `-4`
    (`macho_fat_header_bounds_rc_neg3`, `macho_fat_overlap_soundness_rc_neg3`), Mach-O 64 header validation
    (`filetype`, `reserved`, `ncmds`/`sizeofcmds`, `cputype`) `-4` (`macho_header_validation_rc_neg4`),
    `MH_PIE` policy `-9` (`macho_pie_policy_rc_neg9`), load command framing (`cmdsize >= 8`, 8-byte
    alignment, OOB, trailing bytes) `-5` (`macho_load_cmd_framing_rc_neg5`), `LC_SEGMENT_64`
    (`filesize <= vmsize`, 61-bit overflow, caps, protections) and `section_64` VM containment + file bounds
    exempting `S_ZEROFILL` (`1`), `S_GB_ZEROFILL` (`12`), and `S_THREAD_LOCAL_ZEROFILL` (`18`) `-6`
    (`macho_segment64_bounds_prot_rc_neg6`, `macho_section64_bounds_rc_neg6`), W^X protection policy `-8`
    (`macho_wx_policy_rc_neg8`), true single-pass `O(ncmds)` monotonic VM & file `LC_SEGMENT_64` non-overlap
    across all prior segments (including `filesize == 0` segments like `__PAGEZERO`) `-10` and direct
    inductive watermark-recurrence & all-prior VM/file non-overlap over extracted `scan_cmds_loop_typed`
    (`macho_segment_overlap_soundness_rc_neg10`, `macho_scan_cmds_loop_watermark_non_overlap`), 32-bit
    `LC_SEGMENT` (`1`) rejection `-6` and auxiliary load commands (`LC_SYMTAB`, linkedit data commands
    `LC_CODE_SIGNATURE`/`LC_FUNCTION_STARTS`/`LC_DATA_IN_CODE`/`LC_DYLIB_CODE_SIGN_DRS`
    (`43`)/`LC_DYLD_EXPORTS_TRIE`/`LC_DYLD_CHAINED_FIXUPS`, `LC_MAIN` with `entryoff >= 32 + sizeofcmds`,
    `LC_DYLD_INFO`/`LC_DYLD_INFO_ONLY`) `-7` (`macho_aux_cmds_rc_neg7`), duplicate `LC_SYMTAB`/`LC_MAIN`,
    conflicting `LC_UNIXTHREAD` + `LC_MAIN` in either order, and malformed `LC_UUID` `-11`
    (`macho_dup_main_and_uuid_rc_neg11`), minimal canonical Mach-O 64 encoder sizing/preflight and
    error-unchanged destination safety `-1`/`-12` (`macho_encode_min64_size_and_check`,
    `macho_encode_min64_into_error_untouched`), and error messages / wrapper equivalence
    (`macho_err_msg_complete`, `macho_validate_valid_wrapper_equiv`). **Concrete witness theorems (5):**
    ARM64 and x86-64 encode -> validate round-trips under `flags = 15`
    (`witness_encode_roundtrip_arm64_flags15`, `witness_encode_roundtrip_x64_flags15`), Universal Fat
    acceptance and overlapping-slice rejection (`witness_universal_fat_valid_and_overlap_reject`), W^X and
    `MH_PIE` policy rejections (`witness_wx_and_pie_policy_reject`), and segment-overlap and
    duplicate-`LC_MAIN` rejections (`witness_seg_overlap_and_dup_main_reject`). **Honest framing scope:**
    `macho_checked` validates Mach-O 64-bit (little-endian `0xFEEDFACF` and big-endian `0xCFFAEDFE`)
    headers, Universal Fat 32-bit (`0xCAFEBABE`, gated by `FLAG-ALLOW-FAT`) arch tables with pairwise slice
    non-overlap and outer-vs-inner `(cputype, cpusubtype)` consistency/uniqueness, load command framing
    (`LC_SEGMENT_64`/`section_64`, `LC_SYMTAB`, linkedit data commands including
    `LC_CODE_SIGNATURE`/`LC_DYLIB_CODE_SIGN_DRS`/`LC_DYLD_EXPORTS_TRIE`/`LC_DYLD_CHAINED_FIXUPS`, `LC_MAIN`,
    `LC_DYLD_INFO`/`LC_DYLD_INFO_ONLY`, `LC_UUID`), `LC_SEGMENT_64` `filesize <= vmsize` + `section_64`
    VM/file containment + single-pass `O(ncmds)` monotonic VM & file segment non-overlap, W^X (standard
    `aarch64-apple-darwin` `MH_OBJECT` `.o` files set `maxprot = 7`, passing `flags = 13` and rejecting `-8`
    under `FLAG-FORBID-WX`) and `MH_PIE` policies, and a minimal canonical Mach-O 64 encoder;
    [`lib/macho.aln`](../lib/macho.aln) supports `FAT_MAGIC_64` tables and symbol/dylib parsing, while thin
    32-bit Mach-O (`MH_MAGIC`), dyld-opcode execution, and cryptographic code-signature verification are out
    of scope. 100% `#print axioms`-audited, plus the checked-in
    [`macho mutants`](../bench/verify/macho_checked/mutants.sexp) gate verifying
    `100/100` target-pinned real-production semantic mutants KILLED across all `27/27`
    `MachoCheckedProof.lean` public theorems on Lean 4.36.0 + `500,000` decorrelated property fuzz
    iterations with `0` violations across `16/16` outcome buckets; clean-room checked-wire pattern inspired
    by `anthropics/rattle`)
- **Checked SQLite3 Database Header & Page-1 B-Tree Codec (`bench/verify/sqlite_checked/`):**
  - **Directory / Files:** [`bench/verify/sqlite_checked/`](../bench/verify/sqlite_checked/) (`SqliteCheckedExtracted`, `SqliteCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 35
  - **Total Theorems:** 94
  - **Make Target / Notes:** `make verify-sqlite-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean` extraction of all 45 typed production roots from
    [`lib/sqlite_checked.aln`](../lib/sqlite_checked.aln) via
    [`check-lean-extraction.aln --suite sqlite-checked`](../bench/verify/check-lean-extraction.aln), Init-only
    Lean 4.36.0 proofs (`24` public = `23` universal + `1` concrete `sqlite_concrete_witnesses_and_canary` /
    `83` total in `SqliteCheckedProof.lean` with `0` `AValModel`, `0` `eval*_eq`, `0 sorry`, and `0` custom
    axioms, plus `11` public / `11` total in `SqliteCheckedExtracted.lean`: `9` recursive-loop `*_spec`
    theorems checked by Lean `termination_by`/`decreasing_by` and `2` `AlienNative` bridges. The extraction
    carries `variable [AValModel]` for byte-vector builtins; combined `35` public / `94` total).
    **Universal theorems (23 + 9 `*_spec` + 2 bridges):** `sqlite-flags-valid?` exact bitmask `0..15`
    (`sqlite_flags_valid_iff_universal`), power-of-2 page sizes `512..32768` and `1 -> 65536` + exact
    division (`sqlite_valid_page_size_and_div_universal`), write/read format versions `1`/`2`
    (`sqlite_version_ok_iff_universal`), 16-byte `"SQLite format 3\0"` magic
    (`sqlite_has_magic_iff_universal`), 2058-slot metadata + scratch bitmap constructor & rc lookup
    (`sqlite_meta_new_and_rc_universal`), undersized `0..9`-slot `clear-short-meta` clearing to `-1`
    (`sqlite_clear_short_meta_universal`), `meta-fail` error hygiene (`sqlite_meta_fail_universal`),
    bad-args `-1` rejection including `< 2058`-slot `meta` (`sqlite_validate_bad_args_universal`), bad magic
    & page-size/usable-size `-2`/`-3` rejection (`sqlite_validate_bad_magic_and_page_size_universal`),
    format versions & payload fractions `64/32/32` `-4` rejection
    (`sqlite_validate_bad_version_and_fractions_universal`), reserved-region zero check
    (`sqlite_all_zero_loop_iff_universal`), schema-format/encoding/version/reserved `-5` rejection
    (`sqlite_validate_db_fields_err5_universal`), SQLite spec 1.3.4 in-header `db_size` validity rule
    (`db_size > 0 && change_counter == version_valid_for`, else derived `pages = avail / page_size`
    requiring exact multiple) + freelist/trailing-policy `-6`/`-8`/`-11` rejection
    (`sqlite_validate_db_fields_err6_err8_err10_err11_universal`), Page-1 B-tree header `-7` rejection
    including interior `rightmost_ptr` in `2..pages` (`sqlite_validate_page1_hdr_err7_universal`), strictly
    increasing cycle-free gap `>= 4` Page-1 freeblock-chain `fbChainValid` soundness & completeness
    (`sqlite_mark_freeblocks_chain_sound_universal`), Page-1 cell-pointer bounds `[ccs, usable - 4]` &
    `O(1)` bitmap lookup (`sqlite_check_cells_loop_iff_universal`), exact equivalence between `fb-bit-set?`
    on the cleared & marked 65,536-bit scratch bitmap and independent `inFbChain` interval membership
    (`sqlite_bitmap_freeblock_equiv_universal`), Page-1 cell validation errors & acceptance including empty
    Page-1 freeblock `-9` rejection (`sqlite_validate_page1_cells_errors_and_ok_universal`), Page-1
    acceptance & `MAX_FIXNUM` cap safety (`sqlite_validate_page1_accept_and_fixnum_cap_universal`),
    canonical 1-page empty SQLite3 encoder sizing & preflight check
    (`sqlite_encode_empty_size_and_check_universal`), error-unchanged destination & `0xAA` canary
    preservation (`sqlite_encode_empty_canary_universal`), canonical 1-page empty encoder -> validator
    round-trip (`sqlite_encode_empty_roundtrip_universal`), and convenience wrapper & non-empty error
    messages (`sqlite_validate_convenience_and_err_msg_universal`). **Concrete witness theorem (1):**
    end-to-end witness & canary suite (`sqlite_concrete_witnesses_and_canary`). **Honest scope:**
    `sqlite_checked` validates the 100-byte SQLite3 database header, power-of-2 page sizes `512..65536`,
    usable size, write/read format versions, SQLite spec 1.3.4 in-header `db_size` rule,
    reserved/freelist/page-count bounds, Page-1 B-tree header (interior `rmost` in `2..pages`), Page-1
    freeblock chain monotonicity/gap `>= 4`/cycle-freedom (header range validation runs first: an
    out-of-range `first_fb` `< ccs` or `> usable - 4` returns `-7` regardless of `cell_count`, while an
    in-range non-zero `first_fb` on an empty Page-1 with `cell_count == 0` returns `-9`), cell-pointer
    bounds `[ccs, usable - 4]`, and `O(usable + cells)` linear-time cell-start-offset vs freeblock-interval
    non-overlap using a caller-reusable 65,536-bit scratch bitmap in `meta[10..2058)` (averaging
    `~0.30-0.67 ms/call` on worst-case 64 KiB Page-1 validation, `> 1,500x` faster than quadratic scan, with
    `0 B` steady-state GC delta on reuse; does not check duplicate cell pointers, cell body overlap, or
    fragmented byte sum accuracy); interior/non-root pages `2..N`, overflow page chains, SQLite WAL files,
    schema SQL parsing, and query execution live in [`lib/store/sqlite.aln`](../lib/store/sqlite.aln) /
    `lib/db/`. 100% `#print axioms`-audited, plus the checked-in
    [`sqlite mutants`](../bench/verify/sqlite_checked/mutants.sexp) gate (`100/100`
    target-pinned real-production semantic mutants KILLED across all `24/24` `SqliteCheckedProof.lean`
    public theorems on Lean 4.36.0 + `500,000` decorrelated fuzz iterations across `27/27` scenario
    buckets + `8/8` page sizes with `0` violations); clean-room checked-wire pattern inspired by
    `anthropics/rattle`)
- **Checked RFC 3533 Ogg Anti-CVE Framing Codec & Canonical Single-Page Encoder (`bench/verify/ogg_checked/`):**
  - **Directory / Files:** [`bench/verify/ogg_checked/`](../bench/verify/ogg_checked/) (`OggCheckedExtracted`, `OggCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 39
  - **Total Theorems:** 89
  - **Make Target / Notes:** `make verify-ogg-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 47 typed production
    roots from [`lib/ogg_checked.aln`](../lib/ogg_checked.aln) via
    [`check-lean-extraction.aln --suite ogg-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (`24` public / `74` total in `OggCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus `15` public / `15` total in `OggCheckedExtracted.lean`: `6`
    extracted `*_spec` termination theorems `ogg_checked_clear_short_meta_loop_spec`,
    `ogg_checked_crc32_range_loop_spec`, `ogg_checked_scan_lacing_loop_spec`,
    `ogg_checked_validate_pages_loop_spec`, `ogg_checked_write_lace255_loop_spec`,
    `ogg_checked_copy_payload_loop_spec` checked by Lean `termination_by`/`decreasing_by` + `9`
    `*_aval_bridge` typed-to-`AVal` bridge theorems; `OggCheckedExtracted.lean` carries
    `variable [AValModel]` for byte-vector builtins). **Universal theorems (19 + 6 `*_spec` + 9
    `*_aval_bridge`):** `ogg-flags-valid?` exact range `0..15` (bits `0..3`: `1=OGG-FLAG-ALLOW-TRAILING`,
    `2=OGG-FLAG-REQUIRE-EOS`, `4=OGG-FLAG-SINGLE-STREAM`, `8=OGG-FLAG-FORBID-CONTINUED`)
    (`ogg_flags_and_constants_universal`), `ogg-has-magic?` 4-byte `"OggS"` prefix + minimum 27-byte span
    exactness (`ogg_has_magic_iff_universal`), Ogg MSB-first unreflected CRC-32 (`0x04C11DB7`) step and
    zeroed checksum bytes `22..25` invariance (`ogg_crc32_step_and_zeroed_checksum_universal`), metadata
    constructor/reader, undersized `0..9`-slot `clear-short-meta` clearing, and dirty reused 10-slot
    overwrite hygiene (`ogg_meta_new_rc_and_clear_short_universal`,
    `ogg_meta_fail_and_write_slots_universal`), bad-args/bounds/flags/caps `-1` rejection
    (`ogg_validate_bad_args_rc_minus1_universal`), `"OggS"` magic `-2`, version `!= 0` `-3`, and header-type
    reserved bits `-4` (`ogg_validate_one_page_magic_version_htype_universal`), page truncation `-5`,
    page-count/body-byte caps `-6`, and CRC-32 mismatch `-7`
    (`ogg_validate_one_page_trunc_and_caps_universal`, `ogg_validate_one_page_crc_mismatch_universal`),
    signed 64-bit granule-position sentinel `-1` (`0xFFFFFFFFFFFFFFFF`) and monotonic ordering
    (`ogg_granule_signed64_sentinel_and_order_universal`), BOS/continued/single-stream serial `-8`,
    page-sequence-number, zero-segment `CONTINUED`, EOS-with-`255`-lacing, and lacing-continuation `-9`, and
    RFC 3533 section 6 nonempty packet-less `-1` granule / granule-position monotonicity `-10` rules
    (`ogg_check_page_rules_bos_cont_serial_minus8_universal`,
    `ogg_check_page_rules_seqno_lacing_minus9_universal`,
    `ogg_check_page_rules_granule_minus10_and_ok_universal`), trailing-byte `-11`, `REQUIRE-EOS` unfinished
    open packet `-9` (checked before missing EOS `-8`) stream termination
    (`ogg_loop_stop_and_finish_stream_universal`), lacing segment-table scan bounds and canonical lacing
    (`ogg_scan_lacing_bounds_and_canonical_universal`), and canonical single-page encoder sizing/preflight
    (rejecting `BOS | CONTINUED` and `65025` with `EOS` or non-`-1` granule with `-12`), error-unchanged
    destination/canary safety `-1`/`-12`, universal encode -> `ogg-validate-into` round-trip with
    byte-for-byte payload identity at arbitrary `src_off`/`wp`, and wrapper/error-message completeness
    (`ogg_encode_page_size_and_check_universal`,
    `ogg_encode_page_into_error_untouched_and_canary_universal`, `ogg_encode_page_into_roundtrip_universal`,
    `ogg_encode_page_wrapper_and_err_msg_universal`). **Concrete witness theorems (5):** Ogg CRC-32
    `"123456789"` vector (`witness_crc32_ogg_123456789`), single-page encode -> validate round-trip & canary
    safety + `65025`-byte non-EOS `htype = 2, granule = -1` round-trip
    (`witness_encode_page_roundtrip_and_canary`), errors `-1..-7` (`witness_errors_minus1_to_minus7`),
    errors `-8..-12` (`witness_errors_minus8_to_minus12`), and end-to-end two-page `255`-lacing
    continuation, zero-segment `open_pkt` preservation, & granule progression
    (`witness_two_page_lacing_continuation_and_granule`). **Honest framing scope:** `ogg_checked` validates
    RFC 3533 Ogg page framing, `"OggS"` magic, version 0, header type flags, lacing segment tables, Ogg
    MSB-first unreflected CRC-32 `0x04C11DB7`, EOS-with-`255` / zero-segment / lacing-continuation
    transitions, and RFC 3533 section 6 nonempty packet-less `-1` granule rules. Without
    `OGG-FLAG-SINGLE-STREAM` (`4`), validation enforces RFC 3533 per-page framing, Ogg CRC-32, and aggregate
    `bos_count`/`eos_count`; per-serial lifecycle, sequence continuity, cross-page `open_pkt` continuation
    consistency, and granule monotonicity apply strictly under `OGG-FLAG-SINGLE-STREAM`.
    Single-logical-stream mapping-family-0 Ogg Opus mux/demux lives in
    [`lib/audio_rt/opus_ogg.aln`](../lib/audio_rt/opus_ogg.aln), and raw FLAC framing lives in
    [`lib/flac_checked.aln`](../lib/flac_checked.aln). 100% `#print axioms`-audited, plus the checked-in
    [`test-ogg-mutants.aln`](../bench/verify/ogg_checked/test-ogg-mutants.aln) gate verifying `100/100`
    target-pinned real-production semantic mutants KILLED across all `24/24` `OggCheckedProof.lean` public
    theorems on Lean 4.36.0 + `500,000` decorrelated fuzz iterations with `0` violations; clean-room
    checked-wire pattern inspired by `anthropics/rattle`)
- **Checked ISO/IEC 14496-12 ISO BMFF / MP4 / MOV / fMP4 Anti-CVE Box-Tree Validator & Minimal Framing Fixture Encoder (`bench/verify/mp4_checked/`):**
  - **Directory / Files:** [`bench/verify/mp4_checked/`](../bench/verify/mp4_checked/) (`Mp4CheckedExtracted`, `Mp4CheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 49
  - **Total Theorems:** 85
  - **Make Target / Notes:** `make verify-mp4-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 75 typed production
    roots from [`lib/mp4_checked.aln`](../lib/mp4_checked.aln) via
    [`check-lean-extraction.aln --suite mp4-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (24 public / 60 total in `Mp4CheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus 25 public / 25 total in `Mp4CheckedExtracted.lean`: 15 extracted
    `*_spec` termination theorems checked by Lean `termination_by`/`decreasing_by` and 10 `*_aval_bridge`
    theorems; `Mp4CheckedExtracted.lean` carries `variable [AValModel]` for byte-vector builtins).
    **Universal theorems (19 + 15 `*_spec` + 10 `*_aval_bridge`):** `mp4-flags-valid?` exact bitmask `0..63`
    (bits `0..5`: `1=REQUIRE-FTYP-FIRST`, `2=REQUIRE-MOOV`, `4=FORBID-UUID`, `8=FORBID-SIZE-ZERO`,
    `16=REQUIRE-FASTSTART`, `32=REQUIRE-ISOM-BRAND`), span/word/fixnum cap exactness
    (`mp4_flags_span_word_ranges_and_fixnum_caps_universal`), printable ASCII & 4CC validation
    (`mp4_printable_ascii_and_fourcc_universal`), dirty reused 10-slot metadata overwrite & `0..9`-slot
    `clear-short-meta` hygiene (`mp4_meta_hygiene_and_reuse_universal`, `mp4_clear_short_meta_universal`),
    complete error messages (`mp4_err_msg_complete_universal`), bad-args `-1` rejection, `avail = len` (not
    `off + len`) propagation, and `mp4-valid?` returning valid iff `rc >= 0` (nonnegative absolute end
    offset; empty unflagged input returns `0`) (`mp4_validate_arg_guards_and_valid_iff_universal`), 32-bit
    box header, 64-bit `largesize`, `size == 0` top-level/nested policy, and `uuid` 16-byte extended-type
    framing (`mp4_parse_box_hdr_framing_32bit_universal`, `mp4_parse_box_hdr_largesize_and_flags_universal`,
    `mp4_parse_box_hdr_size_zero_and_uuid_universal`), `ftyp`, compatible brands & `REQUIRE-ISOM-BRAND`
    (`mp4_validate_ftyp_and_brands_universal`), `mvhd`/`tkhd`/`mdhd`/`hdlr` framing
    (`mp4_validate_mvhd_and_tkhd_universal`), `stbl` (`stsz`/`stz2`/`stsc` strictly ascending
    `first_chunk >= 1`, `spc >= 1`, `sdi >= 1`/`stts`/`ctts`) & `stco`/`co64` chunk-offset bounds tied to
    `avail` (`mp4_check_table_v0_and_stbl_stsz_stsc_stts_universal`,
    `mp4_stco_co64_chunk_offset_bounds_universal`), box-count/depth caps, required `mvhd` in `moov` and
    `tkhd`+`mdia` in `trak`, duplicate `stbl`/`mdia`/`trak`/`moov` child rejection (`-9`),
    `seen_mvhd`/`seen_tkhd`/`seen_mdia` loop-iteration propagation, and `REQUIRE-FASTSTART` / EOF policy
    guards (`mp4_bump_meta_caps_and_slots_universal`, `mp4_container_step_and_scan_guards_universal`,
    `mp4_handle_top_box_and_scan_top_loop_universal`), and minimal framing fixture encoder sizing/preflight,
    range-zero/copy exact payload identity, `next_track_ID == 1`, and error-unchanged destination/canary
    safety (`mp4_encode_min_size_check_and_guards_universal`,
    `mp4_zero_range_and_copy_u8_preservation_universal`,
    `mp4_encode_min_into_canary_preservation_universal`). **Concrete witness theorems (5):** minimal framing
    fixture encode -> `mp4-validate-into` round-trip, payload identity, `next_track_ID == 1` & canary
    hygiene (`witness_mp4_encode_min_roundtrip_and_canary`), deep `stbl` tree, `-10` `stco` (at non-zero
    `off = 16` proving `avail` vs `off + avail`) & `co64` chunk OOB rejection, and duplicate `stco`+`co64`
    `-9` rejection (`witness_mp4_deep_stbl_tree_and_chunk_oob`), v1 `mvhd`/`tkhd`, `stz2`,
    `moof`/`largesize`/`size == 0`/`uuid` framing (`witness_mp4_v1_moof_largesize_size_zero_uuid`), error
    codes `-1..-6` including `REQUIRE-FASTSTART` & `REQUIRE-ISOM-BRAND`
    (`witness_mp4_all_error_codes_1_to_6`), and error codes `-7..-12` (with `-10` witnessed in
    `witness_mp4_deep_stbl_tree_and_chunk_oob`) plus duplicate `mvhd` `-9`
    (`witness_mp4_all_error_codes_7_to_12`). **Honest framing scope:** `mp4_checked` validates ISO/IEC
    14496-12 ISO BMFF / MP4 / MOV / fMP4 box-tree framing, flags `0..63` (where
    `MP4-FLAG-REQUIRE-ISOM-BRAND` (`32`) accepts the 10 brands `isom`, `iso2`, `iso5`, `iso6`, `mp41`,
    `mp42`, `avc1`, `M4V `, `M4A `, `qt  `), 32-bit/64-bit `largesize` & `size == 0`, printable 4CCs,
    `ftyp`/`moov`/`mvhd`/`trak`/`tkhd`/`edts`/`mdia`/`mdhd`/`hdlr`/`minf`/`dinf`/`stbl`
    (`stco`/`co64`/`stsz`/`stz2`/`stsc`/`stts`/`ctts`)/`mvex`/`moof`/`traf`/`mdat`/`uuid`, and box count &
    depth caps. FullBox `version` validation applies to the decoded leaf boxes (`mvhd`, `tkhd`, `mdhd`,
    `hdlr`, `stco`, `co64`, `stsz`, `stz2`, `stsc`, `stts`, `ctts`), while unparsed boxes such as
    `tfhd`/`trun` receive box-header framing validation only; FullBox `flags` bits (3 bytes) are
    tolerated/ignored by this container framing validator. `mp4-encode-min-into` emits a minimal trackless
    framing fixture (`ftyp` + `moov{mvhd}` + `mdat`) for framing/fuzz/round-trip testing, not a playable
    audio/video MP4 muxer; elementary codec bitstreams (H.264/HEVC/AV1/AAC/Opus), `meta`/`iloc` HEIF/AVIF
    item tables, and CENC DRM decryption live outside this container framing codec. 100%
    `#print axioms`-audited, plus the checked-in
    [`test-mp4-mutants.aln`](../bench/verify/mp4_checked/test-mp4-mutants.aln) gate verifying `100/100`
    target-pinned real-production semantic mutants KILLED across all `24/24` `Mp4CheckedProof.lean` public
    theorems on Lean 4.36.0 + `500,000` decorrelated property fuzz iterations with `0` violations across
    `31/31` scenario buckets; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked Classic libpcap 2.4 & PCAPNG 1.0 Anti-CVE Capture Framing Validator & Canonical Classic Encoder (`bench/verify/pcap_checked/`):**
  - **Directory / Files:** [`bench/verify/pcap_checked/`](../bench/verify/pcap_checked/) (`PcapCheckedExtracted`, `PcapCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 38
  - **Total Theorems:** 93
  - **Make Target / Notes:** `make verify-pcap-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 54 typed production
    roots from [`lib/pcap_checked.aln`](../lib/pcap_checked.aln) via
    [`check-lean-extraction.aln --suite pcap-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (26 public / 81 total in `PcapCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus 12 public / 12 total in `PcapCheckedExtracted.lean`: 5 extracted
    `*_spec` termination theorems `pcap_checked_clear_short_meta_loop_spec`,
    `pcap_checked_scan_classic_loop_spec`, `pcap_checked_check_options_loop_spec`,
    `pcap_checked_scan_pcapng_loop_spec`, and `pcap_checked_copy_span_loop_spec` checked by Lean
    `termination_by`/`decreasing_by`, and 7 `*_aval_bridge` theorems). **Universal theorems (24 + 12
    extracted):** `pcap-flags-valid?` exact bitmask `0..15` (bits `0..3`: `1=ALLOW-PCAPNG`,
    `2=REQUIRE-ETHERNET` enforcing strict `linktype == 1` with zero upper FCS/metadata bits while
    `flags = 0` accepts any `linktype` including Ethernet+FCS, `4=REQUIRE-MONOTONIC-TS`,
    `8=FORBID-TRUNCATED`) and `pad4` (`pcap_flags_and_constants_universal`), complete error-message spec for
    `-1..-12` (`pcap_err_msg_complete_universal`), undersized-meta (`0..9` slots cleared to `-1`) and
    bad-args/bounds/flags/caps `-1` rejection (`pcap_validate_short_meta_cleared_universal`,
    `pcap_validate_bad_args_and_caps_universal`), short/bad-magic `-2` rejection
    (`pcap_validate_short_or_bad_magic_universal`), classic libpcap 2.4 LE/BE us/ns header version `-3`,
    snaplen (`0` or `> max-snaplen`) and strict Ethernet `linktype != 1` `-4` guards
    (`pcap_classic_header_version_and_snaplen_guards_universal`), classic packet bounds `-5`,
    packet-cap/snaplen/orig_len/truncation `-6`, subsecond timestamp `-7`, timestamp monotonicity `-8`, and
    accept-slot hygiene (`pcap_step_classic_pkt_bounds_and_caps_universal`,
    `pcap_step_classic_pkt_timestamp_guards_universal`, `pcap_step_classic_pkt_accept_slots_universal`,
    `pcap_scan_classic_loop_and_valid_iff_universal`), PCAPNG 1.0 4B-aligned TLV option loop & zero
    alignment padding `-10` (`pcapng_check_options_tlv_universal`), block framing and matching trailing
    `block_total_len` `-5` (`pcapng_check_block_framing_universal`), SHB `section_length` `-7` and entry
    guards `-2`/`-3`/`-5`/`-7` (`pcapng_parse_shb_sec_len_universal`, `pcapng_shb_entry_guards_universal`),
    trailing-bytes `-11`, nested-SHB `-10`, and obsolete Packet Block (`0x00000002`) `-10` rejection
    (`pcapng_trailing_bytes_and_nested_shb_universal`), IDB `-4`/`-9`/`-10` with `snaplen == 0`
    spec-unlimited bounded by `max-snaplen` (`pcapng_check_idb_guards_universal`), EPB `-5`/`-6`/`-9`/`-10`
    with `O(1)` per-interface `idb_snap` lookup (`meta[10 + iid]`) and zero packet padding `-5`
    (`pcapng_check_epb_guards_universal`), SPB `-5`/`-6`/`-9` using IDB 0's exact snaplen (`meta[10]`) and
    zero packet padding `-5` (`pcapng_check_spb_guards_universal`), ISB (`0x00000005`) `< 24B` `-5`, invalid
    `interface_id` `-10`, TLV options `-10`, and exact `zero-pad4-ok?`
    (`pcapng_check_isb_and_zero_pad4_universal`), block-dispatch explicitly proving EPB `meta[10 + iid]` and
    SPB `meta[10]` snaplen routing plus IDB table-cap `-10` and ISB/auxiliary dispatch
    (`pcapng_step_block_dispatch_and_aux_universal`), metadata length preservation
    (`pcap_validate_into_meta_len_preserved_universal`), and canonical classic libpcap 2.4 LE single-packet
    encoder sizing/preflight, error-unchanged destination/canary safety `-1`/`-12`, and universal encode ->
    `pcap-validate-into` round-trip (`pcap_encode_classic_size_and_check_universal`,
    `pcap_encode_classic_into_fail_and_canary_universal`, `pcap_encode_classic_roundtrip_universal`).
    **Concrete witness theorems (2):** big-endian nanosecond classic libpcap with monotonic timestamps
    (`pcap_classic_witness_be_ns_and_monotonic_end_to_end`) and 2-IDB little-endian PCAPNG 1.0
    SHB+IDB0(`snap=4`)+IDB1(`snap=64`)+EPB(`iid=1, cap=8`)+SPB(`orig=4`)+24B-ISB(`iid=1`) end-to-end witness
    (`pcapng_witness_le_shb_idb_epb_spb_isb_end_to_end`). **Canonical return-code map (`-1..-12`):**
    Validator returns `>= 0` (exact `end_off`) on success or `-1..-11` on error (`-1`: bad arguments,
    bounds, flags `0..15`, caps, or undersized `meta < 10`; `-2`: unknown magic, PCAPNG without
    `ALLOW-PCAPNG`, bad BOM, or truncated header; `-3`: unsupported version, classic `!= 2.4` or PCAPNG
    `!= 1.0`; `-4`: invalid classic snaplen `0`/`> max-snaplen` or non-Ethernet `linktype != 1` under
    `REQUIRE-ETHERNET`; `-5`: truncated packet/block/ISB, bad `block_total_len`
    `< 12`/`% 4 != 0`/OOB/trailing mismatch, or nonzero EPB/SPB 4B padding; `-6`: packet count
    `> max-packets`, classic `incl_len > snaplen` or `incl_len > orig_len`, or `incl_len < orig_len` under
    `FORBID-TRUNCATED` in classic/EPB/SPB; `-7`: invalid classic sub-second timestamp or invalid PCAPNG SHB
    `section_length`; `-8`: classic timestamp regression under `REQUIRE-MONOTONIC-TS`; `-9`: malformed
    PCAPNG IDB/EPB/SPB including `blen < 20`/`< 32`, `reserved != 0`, `idb_snaplen > max-snaplen`,
    `interface_id >= idb_count`, EPB `cap_len > orig_len`,
    `cap_len > per-interface idb_snaplen`/`max-snaplen`, or `pad4` overflow; `-10`: nested SHB, obsolete
    Packet Block `0x00000002`, IDB table overflow, invalid ISB `interface_id`, or
    malformed/truncated/unaligned/nonzero-padded TLV options; `-11`: trailing bytes past bounded PCAPNG
    `section_length`); encoder preflight returns `>= 40` encoded size on success, `-1` on invalid
    arguments/caps, or `-12` on invalid payload size (`< 0` or `> snaplen`) or undersized destination buffer
    (`dst` untouched). **Honest framing scope:** `pcap_checked` validates classic libpcap 2.4
    microsecond/nanosecond LE/BE headers, packet headers, timestamp subsecond & monotonicity rules,
    snaplen/truncation bounds, plus single-section PCAPNG 1.0 LE/BE SHB/IDB/EPB/SPB/ISB block framing,
    matching trailing lengths, `O(1)` per-interface snaplen table in `meta[10..]` (`pcap-meta-new` allocates
    10 metadata + 64 IDB slots; `pcap-meta-new-with-idbs` sizes custom tables up to 65,536 IDBs with 0 B
    steady-state GC), IDB `snaplen == 0` unlimited-bounded-by-`max-snaplen`, obsolete PB `0x02` rejection
    (`-10`), full ISB `0x05` framing/interface-ID/options validation, 4B-aligned zero-padded TLV options and
    packet payloads, and strict `linktype == 1` under `PCAP-FLAG-REQUIRE-ETHERNET`; deep L2/L3/L4
    packet-payload dissection, multi-section PCAPNG streaming, and capture filtering live outside this
    framing codec. 100% `#print axioms`-audited, plus the checked-in
    [`test-pcap-mutants.aln`](../bench/verify/pcap_checked/test-pcap-mutants.aln) gate verifying `100/100`
    target-pinned real-production semantic mutants KILLED across all `26/26` `PcapCheckedProof.lean` public
    theorems on Lean 4.36.0 + `500,000` decorrelated property fuzz iterations with `0` violations across
    `31/31` independent scenario buckets; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked Ethernet II / 802.1Q VLAN / IPv4 / IPv6 / TCP / UDP / ICMPv4 / ICMPv6 Anti-CVE Packet Framing Codec & Canonical Ethernet II + IPv4 + UDP Encoder (`bench/verify/net_pkt_checked/`):**
  - **Directory / Files:** [`bench/verify/net_pkt_checked/`](../bench/verify/net_pkt_checked/) (`NetPktCheckedExtracted`, `NetPktCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 43
  - **Total Theorems:** 101
  - **Make Target / Notes:** `make verify-net-pkt-checked` (also run by `make verify` and `make check`;
    pins Lean 4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 51 typed production
    roots from [`lib/net_pkt_checked.aln`](../lib/net_pkt_checked.aln) via
    [`check-lean-extraction.aln --suite net-pkt-checked`](../bench/verify/check-lean-extraction.aln),
    Init-only Lean 4.36.0 proofs (`27` public / `85` total in `NetPktCheckedProof.lean` with `0`
    `AValModel`, `0 eval*_eq`, `0 sorry`, and `0` custom axioms, plus `16` public / `16` total in
    `NetPktCheckedExtracted.lean`: `6` extracted `*_spec` termination theorems
    `net_pkt_checked_clear_short_meta_loop_spec`, `net_pkt_checked_csum_loop_spec`,
    `net_pkt_checked_check_tcp_opts_loop_spec`, `net_pkt_checked_check_ipv4_opts_loop_spec`,
    `net_pkt_checked_walk_ipv6_ext_loop_spec`, `net_pkt_checked_copy_span_loop_spec` checked by Lean
    `termination_by`/`decreasing_by` + `10` `*_aval_bridge` typed-to-`AVal` bridge theorems;
    `NetPktCheckedExtracted.lean` carries `variable [AValModel]` for byte-vector builtins). **Canonical
    return codes:** validator `net-pkt-validate-into` returns `0` on valid packet framing or deterministic
    error `-1..-11` (`-1` invalid flags outside `0..63`, caps `<= 0`, slice bounds, or short `< 10`-slot
    `meta`; `-2` truncated Ethernet/VLAN/L3 header, VLAN depth `> 2`, or unsupported EtherType;
    `-3` invalid IP version `!= 4, 6` or EtherType/IP-version mismatch; `-4` invalid IPv4/IPv6 length
    framing such as `IHL < 5` or `total_len`/`payload_len` OOB; `-5` IPv4 RFC 1071 header checksum mismatch
    or malformed IPv4 options TLV; `-6` forbidden IPv4/IPv6 fragmentation, non-8B-aligned non-final fragment
    (`MF=1`/`M=1`), 16-bit reassembly offset overflow `> 65535` (reserving IPv4 header space `ihl_bytes` and
    IPv6 retained unfragmentable extension prefix `unfrag` per RFC 8200 section 4.5; checking the full
    reassembled payload across multiple fragments requires stateful reassembly), RFC 1858 IPv4 TCP
    `frag_off == 1`, or short/duplicate IPv6 Fragment header; `-7` IPv6 extension-header cap
    exceeded/truncated, RFC 8200 section 4.1 order/duplicate violation (Hop-by-Hop not first, duplicate
    Routing, `> 2` DestOpts), unconditional RFC 5095 Routing Header Type 0 rejection, or forbidden L3
    options; `-8` malformed UDP (including first-fragment `ulen < l4_len`) or version-matched ICMPv4/ICMPv6
    header/length; `-9` malformed TCP header, `data_offset`, options TLV, option cap, or strict
    anti-smuggling TCP flags; `-10` trailing bytes past L3 packet end (or non-empty IPv6 NoNext `59`) under
    `NET-FLAG-FORBID-TRAILING`; `-11` L4 payload length exceeds `max-payload`). **Exact encoder `-12`
    contract:** `net-pkt-encode-eth-ipv4-udp-size` validates `pay-len` (`0..65507` -> `42 + pay-len`, else
    `-12`), `net-pkt-encode-eth-ipv4-udp-check` validates all remaining arguments and destination buffer
    span (`-12` on failure), and `net-pkt-encode-eth-ipv4-udp-into` returns the unchanged `!u8-vec`
    destination buffer on failure (while `net-pkt-encode-eth-ipv4-udp` returns an empty `u8-vec`).
    **Universal theorems (24 + 6 `*_spec` + 10 `*_aval_bridge`):** flags `0..63` & bitfield predicates
    (`net_pkt_flags_and_constants_universal`), overflow-free span & accessors
    (`net_pkt_check_span_and_accessors_universal`), 10-slot metadata constructor/writer/error hygiene
    (`net_pkt_meta_new_rc_write_fail_universal`), undersized `0..9`-slot `clear-short-meta` clearing
    (`net_pkt_clear_short_meta_universal`), bad-args `-1` rejection
    (`net_pkt_validate_bad_args_and_short_meta_universal`), RFC 1071 ones'-complement fold, checksum loop,
    and odd-length trailing-byte padding (`net_pkt_csum_fold_and_loop_universal`), 802.1Q/802.1ad VLAN &
    Ethernet dispatch (`net_pkt_vlan_and_dispatch_eth_l3_universal`, `net_pkt_validate_eth_universal`), IPv4
    options TLV anti-loop (`net_pkt_ipv4_opts_loop_universal`), IPv4 error & L4 dispatch including `MF=1` 8B
    alignment, header-space-reserving reassembly overflow, and RFC 1858 TCP `frag_off == 1`
    (`net_pkt_validate_ipv4_errors_universal`, `net_pkt_validate_ipv4_dispatch_universal`), IPv6
    extension-header predicate, header validation, RH0 unconditional rejection, RFC 8200 section 4.1
    order/duplicate & section 4.5 fragment overflow/alignment errors, and immediate opaque stop on
    `frag_off > 0` (`net_pkt_ipv6_ext_hdr_pred_and_validate_ipv6_universal`,
    `net_pkt_walk_ipv6_ext_errors_universal`, `net_pkt_walk_ipv6_ext_step_universal`), strict TCP
    anti-smuggling flags & bounded TLV options (`net_pkt_tcp_flags_illegal_universal`,
    `net_pkt_tcp_opts_loop_universal`), trailing-byte/payload-cap finish & L4 UDP (unfragmented +
    first-fragment `ulen >= l4_len`), TCP, version-matched ICMPv4/ICMPv6, and IPv6 NoNext `59` validation
    (`net_pkt_finish_pkt_universal`, `net_pkt_validate_l4_universal`), end-to-end payload-in-bounds theorem
    proving `0 <= payload_off`, `0 <= payload_len`, `payload_off + payload_len <= slen`, and
    `off <= off + payload_off` / `off + payload_off + payload_len <= off + slen` whenever `rc == 0`
    (`net_pkt_validate_into_payload_in_bounds_universal`), convenience wrappers & non-empty error messages
    (`net_pkt_validate_convenience_and_err_msg_universal`), and canonical Ethernet II + IPv4 + UDP encoder
    sizing/preflight, error-unchanged `0xAA` canary safety, byte-for-byte header & payload identity at
    arbitrary `src_off`/`wp`, and encoder -> `net-pkt-validate-into` round-trip
    (`net_pkt_encode_size_and_check_universal`, `net_pkt_encode_into_error_untouched_and_canary_universal`,
    `net_pkt_encode_into_payload_identity_and_headers_universal`,
    `net_pkt_encode_roundtrip_validate_universal`). **Concrete witness theorems (3):** Ethernet + VLAN +
    IPv4 + UDP & encoder round-trip (`witness_eth_vlan_ipv4_udp_and_encoder_roundtrip`), IPv6
    extension-header + TCP end-to-end (`witness_ipv6_ext_hdr_tcp_end_to_end`), and all twelve error codes
    `-1..-12` (`witness_all_twelve_error_codes`). **Honest framing scope:** `net_pkt_checked` performs pure
    zero-allocation L2/L3/L4 header, option, IPv4 checksum, and fragment framing pre-validation.
    Ethernet minimum 60 B frame padding and 4 B FCS are left to the caller/NIC; note that combining
    `NET-FLAG-HAS-ETH` with `NET-FLAG-FORBID-TRAILING` rejects short Ethernet frames padded to 60 B with
    `-10` (clear `NET-FLAG-FORBID-TRAILING` when validating wire-padded Ethernet frames). IPsec AH (`51`)
    and ESP (`50`) pass through as opaque upper-layer payload; protocol `58` inside IPv4 and protocol `1`
    inside IPv6 are treated as opaque non-ICMP payload; L4 TCP/UDP pseudo-header checksums, stateful IP
    reassembly, and L7 application payloads are outside scope. 100% `#print axioms`-audited, plus the
    checked-in [`test-net-pkt-mutants.aln`](../bench/verify/net_pkt_checked/test-net-pkt-mutants.aln) gate
    verifying `100/100` target-pinned real-production semantic mutants KILLED across all `27/27`
    `NetPktCheckedProof.lean` public theorems on Lean 4.36.0 + `500,000` decorrelated fuzz iterations across
    `38/38` fail-closed scenario buckets + `10,000`-iteration raw random-byte sweep + independent RFC 1071
    checksum oracle with `0` violations; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 3550 / RFC 8285 / RFC 5761 RTP + RTCP Compound Packet & Header-Extension Codec (`bench/verify/rtp_rtcp_checked/`):**
  - **Directory / Files:** [`bench/verify/rtp_rtcp_checked/`](../bench/verify/rtp_rtcp_checked/) (`RtpRtcpCheckedExtracted`, `RtpRtcpCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 45
  - **Total Theorems:** 106
  - **Make Target / Notes:** `make verify-rtp-rtcp-checked` (also run by `make verify` and `make check`; pins Lean 4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 50 typed production roots from [`lib/rtp_rtcp_checked.aln`](../lib/rtp_rtcp_checked.aln) via [`check-lean-extraction.aln --suite rtp-rtcp-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean 4.36.0 proofs (27 public / 88 total in `RtpRtcpCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`, `0 sorry`, and `0` custom axioms, plus 18 public / 18 total in `RtpRtcpCheckedExtracted.lean`: 9 extracted `*_spec` fuel-bound lemmas `rtp_rtcp_checked_clear_short_meta_loop_spec`, `rtp_rtcp_checked_zero_bytes_loop_spec`, `rtp_rtcp_checked_scan_ext_one_byte_spec`, `rtp_rtcp_checked_scan_ext_two_byte_spec`, `rtp_rtcp_checked_scan_sdes_items_spec`, `rtp_rtcp_checked_scan_sdes_chunks_spec`, `rtp_rtcp_checked_scan_xr_blocks_spec`, `rtp_rtcp_checked_scan_rtcp_loop_spec`, and `rtp_rtcp_checked_copy_span_loop_spec` (recursive definitions are separately checked by Lean `termination_by`/`decreasing_by`), and 9 `*_aval_bridge` theorems). **Universal theorems (23 + 18 extracted):** `rtp-flags-valid?` exact bitmask `0..31`, exact `flag-set?` bit decode across all 5 bits `{1, 2, 4, 8, 16}` (`1=RFC5761-MUX`, `2=FORBID-EXTENSIONS`, `4=FORBID-PADDING`, `8=FORBID-NONZERO-PAD`, `16=STRICT-RTCP-COMPOUND`), and `check-span` (`rtp_flags_constants_and_span_universal`), exact `rtp-err-msg` string pin for `-1..-12` and default fallback plus 10-slot metadata init (`rtp_err_msg_and_meta_new_universal`), undersized-meta (`0..9` slots cleared to `-1`) and bad-args/bounds/flags/caps `-1` rejection (`rtp_clear_short_meta_universal`, `rtp_validate_bad_args_and_caps_universal`), RFC 5761 s4 `192..223` RTCP auto-demux window (unsupported RTCP-range PTs `192..199`/`210..223` fail closed `-7`), forced `RTP-FLAG-RFC5761-MUX` on the auto-demux RTP branch (`M=0, PT=64..95` fails closed `-4`), exact scalar argument forwarding, and `rtp-rtcp-valid?` iff `rc >= 0` (`rtp_rtcp_demux_and_valid_iff_universal`), zero-byte padding verification (`rtp_zero_bytes_ok_universal`), RTP v2 header version `-3`, CSRC bounds, unconditional RFC 3550 s12 reserved PT `72..73` `-4`, and optional RFC 5761 PT `64..95` `-4` guards (`rtp_header_version_mux_csrc_guards_universal`), RFC 8285 one-byte (`0xBEDE`, `0x00` pad-skip recursive step, immediate stop on `ID=15` and on `ID=0` with non-zero length nibble `0x01..0x0F`) and two-byte appbits (`0x1000..0x100F`, `0x00` pad-skip recursive step) extension element loops with exact-boundary acceptance, empty 0-byte extension acceptance, element caps & opaque RFC 3550 extension guards `-5` (`rtp_ext_one_byte_and_two_byte_bounds_universal`, `rtp_extension_guards_universal`), RTP padding underflow/forbidden/non-zero `-6`, max-payload `-11`, and end-to-end payload bounds (`rtp_finish_padding_and_max_payload_universal`, `rtp_payload_in_bounds_end_to_end_universal`), RTCP 4B-aligned padding `-6` (`rtcp_pad_check_universal`), RTCP SR/RR report-block bounds `-8`, BYE exact 32-bit aligned reason extent & unconditional null alignment `-9`, RTPFB Generic NACK `FMT=1` `>= 16 B`, RSI framing-envelope minimum `>= 20 B`, and APP/PSFB/AVB/other-RTPFB minimum framing `-9` (`rtcp_sr_rr_and_simple_pt_body_universal`), SDES chunks (including recursive multi-chunk step pinning cursor `res / 2`, `chunks-left - 1`, and `saw-cname` propagation)/TLV items/END/32-bit zero-alignment relative to `cur`/non-empty CNAME (`itype == 1 && ilen > 0`)/top-level PT `202` dispatch `-9` (`rtcp_sdes_items_and_chunks_universal`), RFC 3611 XR generic report-block bounds, recursive multi-block step (`p + bbytes`, `rem - 1`), & top-level PT `207` dispatch starting at `cur + 8` `-9` (`rtcp_xr_blocks_universal`), RTCP compound framing `-7`/`-8`/`-10`, strict RFC 3550 s6.1 compound enforcement (first packet SR/RR, non-empty SDES CNAME present, padding only on final packet), exact `step-rtcp-pkt` dispatch to `check-rtcp-pt-body` with `aFxAndInt b0 31` and `pkt_bytes - pad_len`, exact `meta[4]` first-SSRC guard (`be32(cur + 4)` when `body_bytes >= 8` except for `PT=203, SC=0`, else `0`), exact `meta[6] = off` / `meta[7] = slen` preservation on valid RTCP, plus early `O(1)` RTCP `max-payload` preflight `-2`/`-3`/`-11` (`rtcp_step_framing_and_strict_s61_universal`, `rtcp_scan_loop_termination_and_strict_cname_universal`), metadata length preservation (`rtp_rtcp_meta_len_preserved_universal`), and canonical RFC 3550 RTP v2 encoder sizing/preflight `-12` (rejecting RFC 3550 s12 reserved PT `72..73`), span-copy identity, error-unchanged destination/canary safety, allocating wrapper, and universal encoder-to-validator round-trip (`rtp_encode_size_and_check_universal`, `rtp_copy_span_loop_universal`, `rtp_encode_into_canary_and_payload_identity_universal`, `rtp_encode_wrapper_universal`, `rtp_encode_roundtrip_validate_universal` proving exact metadata round-trip for admissible `0 <= pt <= 127 and pt != 72 and pt != 73` through `rtp-validate-into` for any valid `flags` with `flag_set? flags 1 = false or pt < 64 or pt > 95` and through auto-demux `rtp-rtcp-validate-into` whenever `pt < 64 or pt > 95`). **Concrete witness theorems (4):** valid RTP with CSRC + RFC 8285 extension + padding (`witness_valid_rtp_csrc_ext_pad_end_to_end`), valid strict RFC 3550 s6.1 RTCP compound SR+SDES(CNAME)+BYE(P=1) (`witness_valid_strict_rtcp_compound_end_to_end`), all error codes `-1..-12` (`witness_all_error_codes_end_to_end`), and concrete PT=96 encoder canary + encode -> validate round-trip (`witness_encode_canary_roundtrip_end_to_end`). **Separate RTP vs RTCP 10-slot metadata layouts:** RTP (`meta[0] = 1`): `[0]=kind(1)`, `[1]=pt`, `[2]=seq`, `[3]=timestamp`, `[4]=ssrc`, `[5]=header_len`, `[6]=payload_off` (`off + header_len`), `[7]=payload_len`, `[8]=ext_elems`, `[9]=pad_len`. RTCP (`meta[0] = 2`): `[0]=kind(2)`, `[1]=first_pt`, `[2]=sub_packet_count`, `[3]=sr_count`, `[4]=first_ssrc` (`be32(off + 4)` when the first unpadded sub-packet is at least 8 B and is not a zero-source BYE; otherwise `0`, even with a BYE reason), `[5]=4 * sub_packet_count` (total RTCP common-header bytes across the compound datagram, NOT first-packet header length), `[6]=datagram_off` (`off`, start offset in `buf`; `0` when `off = 0`), `[7]=datagram_len` (whole RTCP datagram `slen`), `[8]=sdes_count`, `[9]=total_pad_len` (sum of outer `P=1` padding across sub-packets). **Canonical API & return-code map (`-1..-12`):** Zero-alloc `-into` validators (`rtp-validate-into`, `rtcp-validate-into`, `rtp-rtcp-validate-into`) return the mutated `!i64-vec` metadata buffer with status in `meta[0]` (`1` for valid RTP, `2` for valid RTCP, or `-1..-11` on error; never `0` as validator success); scalar `rtp-rtcp-validate` returns `1` (RTP), `2` (RTCP), or `-1..-11` directly; `rtp-rtcp-valid?` returns `bool` (`rc >= 0`). Error codes: `-1` bad arguments, bounds, flags `> 31`, caps, or short `meta < 10` cleared to `-1`; `-2` truncated `< 12 B` RTP or `< 4 B` RTCP; `-3` invalid RTP/RTCP version `!= 2`; `-4` RTP CSRC bounds overflow `12 + 4*CC > slen`, unconditional RFC 3550 s12 reserved PT `72..73`, or forbidden RFC 5761 PT `64..95`; `-5` malformed, truncated, oversized, or forbidden RTP header extension / RFC 8285 overrun; `-6` invalid, underflow, forbidden, non-4B-aligned RTCP, or non-zero padding; `-7` unknown RTCP PT `< 200`/`> 209` (including `192..199` and `210..223` in auto-demux), RTCP length overrun, or trailing partial bytes; `-8` malformed RTCP SR/RR report-block bounds or RFC 3550 s6.1 compound violation (including missing non-empty SDES CNAME); `-9` malformed RTCP SDES chunk/item/END/zero-alignment, BYE (including trailing garbage or non-zero alignment bytes), APP, RTPFB/PSFB (including Generic NACK `FMT=1` `< 16 B`), XR, AVB, or RSI (`< 20 B`); `-10` RTCP compound sub-packet count `> max-rtcp-pkts`; `-11` RTP payload length or whole RTCP datagram length `slen` exceeds `max-payload` (for RTCP, `max-payload` and metadata slot 7 cover the whole RTCP datagram `slen`, enforced in `O(1)` preflight with precedence `-1` args/span -> `-2` `< 4 B` -> `-3` version -> `-11` `slen > max-payload` -> compound loop `-10/-7/-3/-8/-6/-9`). Encoder APIs: `rtp-encode-size` checks payload length only (`12 + pay-len` or `-12`); `rtp-encode-check` validates fields (rejecting reserved RFC 3550 s12 PT `72..73`), payload span, and `dst` capacity (returns scalar `12 + pay-len` or `-12`); `rtp-encode-into` writes canonical RTP v2 (ordinary RTP, not RFC 5761 mux-policy-filtered, while enforcing RFC 3550 s12 reserved PT `72..73`) and returns the mutated `!u8-vec` `dst` (or `dst` unchanged on error, never a scalar `-12`); allocating `rtp-encode` returns empty `!u8-vec` on invalid arguments or oversized payload. **Auto-demux vs dedicated-RTP contract:** `rtp-rtcp-validate-into` routes `b1` in `192..223` to RTCP (unsupported PTs outside `200..209` fail closed `-7`) and always forces `RTP-FLAG-RFC5761-MUX` on its RTP branch (rejecting `M=0, PT=64..95` with `-4`); dedicated `rtp-validate-into` rejects RFC 3550 s12 reserved PT `72..73` unconditionally (`-4`) and honors the caller's `RTP-FLAG-RFC5761-MUX` flag bit for the remaining `64..95` range. **Honest scope:** RTCP sub-block/format-specific checks cover `SR` (`200`), `RR` (`201`), `SDES` (`202`), `BYE` (`203`), `XR` (`207` generic 32-bit-aligned report-block bounds starting at `cur + 8`; per-BT XR internal payloads are not walked), `RTPFB FMT=1` (`205`, `>= 16 B`), and `RSI` (`209` framing-envelope minimum `>= 20 B`; RSI sub-reports are not walked), while `APP` (`204`, `>= 12 B`), `PSFB` (`206`, `>= 12 B`), other `RTPFB` FMTs (`205`, `>= 12 B`), and `AVB` (`208`, `>= 8 B`) enforce envelope-only minimum header framing; SRTP/SRTCP encryption/authentication tags, media payload codecs, and jitter-buffer reordering live outside scope. `0 B` steady-state heap allocation verified on `-into` reuse (`gc-probe` in [`tests/stdlib/checked/rtp_rtcp_checked_test.aln`](../tests/stdlib/checked/rtp_rtcp_checked_test.aln)). 100% `#print axioms`-audited, plus the checked-in [`test-rtp-rtcp-mutants.aln`](../bench/verify/rtp_rtcp_checked/test-rtp-rtcp-mutants.aln) gate verifying `100/100` target-pinned non-equivalent real-production semantic mutants KILLED across all `27/27` `RtpRtcpCheckedProof.lean` public theorems on Lean 4.36.0 (requires exit status 1 and a direct theorem error, rejecting resource failures anywhere in the diagnostics and transitive `sorryAx`-only failures) + `500,000` property fuzz iterations (fresh mixed draws from one deterministic PRNG stream, including RFC 5760 s7.1.1/s7.1.12 28 B `SRBT=12` RSI, RFC 3611 s4.1.1 `0x400A` XR Loss RLE, multi-block XR, and `SC=2`/`SC=31` SDES fixtures) + `10,000` raw random-byte sweep across `32/32` scenario buckets with `0` violations; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked RFC 7932 Brotli Stream, Window (WBITS), Meta-Block & Decompression-Bomb Anti-CVE Validator & Canonical Uncompressed Stream Encoder (`bench/verify/brotli_checked/`):**
  - **Directory / Files:** [`bench/verify/brotli_checked/`](../bench/verify/brotli_checked/) (`BrotliCheckedExtracted`, `BrotliCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 41
  - **Total Theorems:** 126
  - **Make Target / Notes:** `make verify-brotli-checked` (also run by `make verify` and `make check`; pins Lean 4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 43 typed production roots from [`lib/brotli_checked.aln`](../lib/brotli_checked.aln) via [`check-lean-extraction.aln --suite brotli-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean 4.36.0 proofs (29 public / 114 total in `BrotliCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`, `0 sorry`, and `0` custom axioms, plus 12 public / 12 total in `BrotliCheckedExtracted.lean`: 4 extracted `*_spec` termination theorems `brotli_checked_clear_short_meta_loop_spec`, `brotli_checked_meta_loop_spec`, `brotli_checked_copy_u8_loop_spec`, and `brotli_checked_encode_chunks_loop_spec` checked by Lean `termination_by`/`decreasing_by`, and 8 `*_aval_bridge` theorems).
  - **Universal theorems (25 + 12 extracted):** policy flags `0..31` (`1=BR-FLAG-FORBID-METADATA`, `2=BR-FLAG-FORBID-COMPRESSED`, `4=BR-FLAG-FORBID-TRAILING`, `8=BR-FLAG-LIMIT-WBITS-16`, `16=BR-FLAG-REQUIRE-NONEMPTY`) (`brotli_flag_constants_and_valid_iff`), overflow-free span/buffer bounds (`brotli_check_span_and_bounds_safety`), `0..9`-slot `clear-short-meta` & `meta-fail` clearing (`brotli_clear_short_meta_and_meta_fail`), bad-args `-1` / empty-input `-2` guards, fail-closed `brotli-valid?` (`rc == 0`) & `brotli-prefix-valid?` (`rc >= 0`) and exact diagnostic bytes for `1`, `0`, `-1..-12` and unknown-code witness `-99` (`brotli_validate_into_bad_args_and_empty`, `brotli_valid_p_iff_validate_zero`), exact RFC 7932 section 9.1 WBITS `10..24` table & reserved `0x11` / `max-wbits` / `LIMIT-WBITS-16` `-3` rejection (`brotli_wbits_decode_exact_table`, `brotli_validate_into_wbits_policy_reject`), mandatory zero byte-alignment padding `-5` (`brotli_align_zero_byte_exact`), exact `DecodeVarLenUint8` with overflow-safe bit-range bounds (`0 <= bp <= end-bit <= 8 * len(buf)`) across all 9 cases (`0` and `1 + nbits=0..7`) & full all-branch compressed meta-block header soundness (`NBLTYPESL`/`I`/`D`, 8-bit `NPOSTFIX`/`NDIRECT`/context-mode skip, `NTREESL`, and `NTREESD` when `NTREESL == 1`) (`brotli_varu8_decode_exact`, `brotli_validate_comp_hdr_sound`), metadata canonical `MSKIPLEN` / reserved bit `-4`, zero padding `-5`, & payload bounds `ab + skiplen <= end` (`brotli_parse_metadata_end_canonical_and_pad`), EOF `REQUIRE-NONEMPTY` `-9` & `FORBID-TRAILING` `-10` (`brotli_finish_framed_policy_exact`), meta-block loop `ISLASTEMPTY`, `max-blocks` `-6` (excluding `ISLASTEMPTY`), metadata `-7` (2-bit code `3` represents RFC `MNIBBLES = 0`) across both `ISLAST=0` (all `meta[0..9]` pinned) and `ISLAST=1` (`finish-framed` receiving exact `next-b` and `mdblks + 1`), canonical `MNIBBLES`/`MLEN` `-4` and decompression-bomb `max-uncompressed` `-11` for both final and nonfinal data blocks, uncompressed continuation at all three MLEN widths (`brotli_uncompressed_continuation_all_widths`) pinning all `meta[0..9]` (`ublks + 1`, `mdblks` preserved), compressed `-8` / prefix-only `rc = 1` (all `meta[1..9]` pinned including `ublks`, `mdblks`, `meta[7]=1, meta[8]=-1, meta[9]=-1`) across both `ISLAST=0` (`bp5 = bp4 + 1`) and `ISLAST=1` (`bp5 = bp4`, no `ISUNCOMPRESSED` bit) and all 4/5/6-nibble `MNIBBLES`, fuel/dispatch wiring & universal span soundness on `rc == 0` (`0 <= consumed <= slen`, `0 <= trailing <= slen`, `consumed + trailing == slen`) (`brotli_step_meta_block_islastempty_and_max_blocks`, `brotli_step_meta_block_metadata_policy`, `brotli_step_meta_block_mlen_canonical_and_bomb_cap`, `brotli_step_meta_block_uncomp_and_comp_policy`, `brotli_step_meta_block_islast_and_mnibbles_comp_policy`, `brotli_meta_loop_fuel_and_dispatch_wiring`).
  - **Encoder:** canonical uncompressed encoder sizing across all single-chunk and `> 16 MiB` multi-chunk regimes (`rem == 0`, `1 <= rem <= 1048576`, `rem > 1048576`) + fixnum cap, preflight `-12` & error-unchanged `!u8-vec`, successful allocating-wrapper delegation with the original source offset and length, exact byte-copy frame preservation, exact header emission universally across all 3 nibble widths (`4`, `5`, `6` nibbles) for both first (`WBITS=16`) and subsequent multi-chunk blocks. `brotli_next_chunk_step` proves `sp -> sp + clen` and the destination advance for every positive noninitial step. Theorem 22 proves length, canaries, and exact stream bytes for empty and `1..65536 B` payloads. For `16777217..33554432 B`, it proves length, canaries, both payloads, both headers relative to the writers of Theorem 21, and the `03` trailer. The second header occupies 3 bytes for a 4- or 5-nibble tail through `17825792 B` total and 4 bytes for a 6-nibble tail above that. This is not an end-to-end proof for `65537..16777216 B` or three or more chunks. The `32 MiB + 1` unit regression checks the third payload sentinel. See the encoder theorems (`brotli_encode_uncompressed_size_and_fixnum_cap`, `brotli_encode_uncompressed_check_and_untouched_on_err`, `brotli_copy_u8_loop_exact_and_frame_preservation`, `brotli_write_hdr_exact_bytes_and_canaries`, `brotli_encode_uncompressed_into_universal_canary_and_payload`; multi-chunk `16 MiB + 1 MiB` and `32 MiB` exact-boundary round-trip fidelity is also verified by non-uniform cross-chunk unit + `lib/brotli.aln` interop tests).
  - **Concrete witness theorems (4):** multi-block uncompressed + metadata + empty-last stream (`witness_valid_multi_block_uncomp_metadata_empty`), compressed prefix-only `rc = 1` (`meta[7]=1, meta[8]=-1, meta[9]=-1`, including non-all-zero `ISLAST=1` `02 00 20 00`), truncated compressed headers (`02 00 00 00`, `81 00 00 00 80` -> `-2`), & `FORBID-COMPRESSED` `-8` (`witness_valid_compressed_header_and_forbid_compressed`), all error codes `-1..-12` end-to-end including truncated `ISUNCOMPRESSED` (`04 00 10`), `MNIBBLES` (`21`) and `MSKIPLEN` (`ac`) returning `-2` (`witness_all_error_codes_end_to_end`), and encoder round-trip at non-zero `src_off`/`wp` with `0xAA` canaries (`witness_encode_nonzero_off_wp_canaries_roundtrip`).
  - **Canonical return-code map (`1`, `0`, `-1..-12`):** Validator returns `0` on complete end-to-end valid stream (`meta[7]=0`, exact `meta[8]=trailing_bytes >= 0`, exact `meta[9]=consumed_bytes <= slen`), `1` on prefix-only valid stop at the first compressed meta-block (`meta[7]=1`, `meta[8]=-1`, `meta[9]=-1`, `meta[6]` = validated prefix lower bound; caps `-6`/`-10`/`-11` apply only to leading blocks + first compressed header, NOT past a compressed block), or `-1..-11` on error (`-1`: bad args, slice, flags `> 31`, `max-wbits` outside `10..24`, `max-uncompressed < 0`, `max-blocks <= 0`, or `< 10`-slot `meta`; `-2`: truncated stream, empty input, or truncated WBITS/header/payload including truncated compressed header; `-3`: invalid or forbidden WBITS, reserved `0x11`, `> max-wbits`, or `> 16` under `BR-FLAG-LIMIT-WBITS-16`; `-4`: non-canonical `MNIBBLES`/`MLEN`, non-canonical `MSKIPLEN`, or non-zero reserved metadata bit; `-5`: non-zero byte-alignment padding bits in uncompressed, metadata, or `ISLASTEMPTY`; `-6`: meta-block count exceeds `max-blocks`, excluding the `ISLASTEMPTY` terminator; `-7`: metadata block rejected by `BR-FLAG-FORBID-METADATA`; `-8`: compressed meta-block rejected by `BR-FLAG-FORBID-COMPRESSED`; `-9`: empty uncompressed stream rejected by `BR-FLAG-REQUIRE-NONEMPTY`; `-10`: trailing bytes after stream end rejected by `BR-FLAG-FORBID-TRAILING`; `-11`: cumulative uncompressed size exceeds `max-uncompressed` decompression-bomb cap); encoder `-size`/`-check` returns `>= 1` (`1` for empty `0x06`, `>= 5` for non-empty) on success or `-12` on invalid args/caps/short `dst`, and `brotli-encode-uncompressed-into` returns the unchanged `!u8-vec` on failure. **Predicates:** `brotli-valid?` fails closed (`rc == 0`), while `brotli-prefix-valid?` returns `true` iff `rc >= 0` (`0` complete or `1` prefix-only).
  - **Honest framing scope:** `brotli_checked` performs end-to-end byte-for-byte RFC 7932 framing validation for uncompressed, metadata (2-bit code `3` represents RFC `MNIBBLES = 0`), and empty-last multi-meta-block streams (exact WBITS `10..24` table, canonical `MLEN`/`MSKIPLEN`, mandatory zero padding, EOF/trailing-byte checks, `max-blocks` excluding `ISLASTEMPTY`, and overflow-safe `max-uncompressed`), compressed meta-block header bounds pre-validation (`WBITS`, `ISLAST`, `MNIBBLES`/`MLEN <= max-uncompressed`, `NBLTYPESL`/`I`/`D` stopping before intervening Huffman tables when `NBLTYPES > 1`, and when all `NBLTYPES == 1`: `NPOSTFIX`/`NDIRECT`/context-mode, `NTREESL` stopping before context maps when `NTREESL > 1`, and `(when NTREESL == 1)` `NTREESD` plus at least 1 trailing bit), and canonical uncompressed encoding with bidirectional `lib/brotli.aln` interop (universal end-to-end canary + payload-identity proof covers empty, `1..65536 B`, and 2-chunk `16777217..33554432 B` payloads; universal 4/5/6-nibble header proof covers first and multi-chunk headers; `16 MiB + 1 MiB` and `32 MiB` exact boundaries are also verified by non-uniform cross-chunk unit + `lib/brotli.aln` interop tests); full LZ77/Huffman symbol decoding and any meta-blocks following a compressed meta-block live downstream in [`lib/brotli.aln`](../lib/brotli.aln). 100% `#print axioms`-audited, plus the checked-in [`test-brotli-mutants.aln`](../bench/verify/brotli_checked/test-brotli-mutants.aln) gate verifying `100/100` target-pinned real-production semantic mutants KILLED via direct in-span substantive proof errors (Lean exit `1` only, no placeholder-only credit and no resource, recursion, timeout or abort diagnostics in either output stream) across all `29/29` `BrotliCheckedProof.lean` public theorems on Lean 4.36.0 + `500,000` decorrelated property fuzz iterations + `10,000` raw random-byte robustness sweep across `35/35` scenario buckets with `0` violations; clean-room checked-wire pattern inspired by `anthropics/rattle`)
- **Checked TIFF 6.0 and Exif directory framing and baseline little-endian encoder:**
  - **Directory / Files:** [`bench/verify/tiff_checked/`](../bench/verify/tiff_checked/) (`TiffCheckedExtracted`, `TiffCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 52
  - **Total Theorems:** 140
  - **Make Target / Notes:** `make verify-tiff-checked` checks the 46th checked codec,
    [`lib/tiff_checked.aln`](../lib/tiff_checked.aln), with Lean 4.36.0. The 74 typed roots are
    re-extracted byte for byte. The generated file has nine `*_spec` fuel-bound lemmas and nine
    representation bridges. The companion proves 30 universal guard and step properties and four
    concrete end-to-end witnesses, including a grayscale encoder round trip. The mutation gate targets
    all 34 public companion theorems with 100 production edits. It also runs 500,000 structured cases
    and 10,000 random byte streams. This is not a proof of a general decoder or encoder round trip.
  - **Validation policy:** `tiff-validate-into` reuses 139 metadata slots, checks directory cycles,
    offset bounds and cumulative segment budgets, and accepts either byte order. The directory byte
    budget is defense in depth after range and overlap checks. `BitsPerSample` is `1..64` per sample
    (including 64-bit integer and floating-point widths); `SamplesPerPixel` is `1..16`. Missing
    depths default to one bit per sample. `max-pixels` bounds both image area and full tile area,
    even for compressed edge tiles (`-8`). Tiled images require `ImageWidth`, `ImageLength`,
    `TileWidth`, `TileLength`, `TileOffsets` and `TileByteCounts` even without flag 16. Missing any
    of these on a tiled image or mixing tiles with strip tags (including `RowsPerStrip`) gives `-9`.
    Strips may omit `RowsPerStrip`; if present it must be one positive SHORT or LONG. Photometric
    requires a single supported SHORT (`-8` for either tag's semantic errors). An empty next IFD
    gives `-4` and a truncated one gives `-3`. Flag 16 additionally requires RGB to have at least three
    samples with the first three depths each equal to eight, palette images to have `ColorMap`, and
    CCITT 1D to use one bit per sample (`-8`). Uncompressed strips and tiles must cover their
    byte-padded rows (`-10`). Validation does not decompress data or verify palette contents.
  - **Encoder limits:** the canonical 8-bit, uncompressed, single-strip encoder accepts at most
    **16,777,216 gray pixels** or **5,592,405 RGB pixels** (16 MiB payload budget).
- **PostgreSQL protocol 3.0 frontend and backend streams:**
  - **Directory / Files:** [`bench/verify/pgwire_checked/`](../bench/verify/pgwire_checked/) (`PgwireCheckedExtracted`, `PgwireCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 90
  - **Total Theorems:** 99
  - **Make Target / Notes:** `make verify-pgwire-checked` checks the following admission and encoding contracts.
  - Use [`lib/pgwire_checked.aln`](../lib/pgwire_checked.aln) at a message boundary. Pass a byte vector,
    offset, span length, flags, maximum bytes, messages and fields to `pgwire-validate`. For a single
    message set the message cap to one. Append an eight-word `pgwire-meta-new` buffer for
    `pgwire-validate-into` and reuse its result. Only `rc = 0` accepts the stream. The registers are
    status, message count, consumed bytes, last tag, total fields, auth code, ready byte and startup
    protocol. A failure reports the committed prefix; do not forward that prefix on error.
    `max-fields` limits the whole span, including startup pairs. For example, two one-column
    DataRows need a budget of two. With one, the second returns `-10` and the first row's
    metadata stays intact. Format arrays must fit the remaining budget but do not consume it.
  - Flags: `1` backend (default frontend), `2` untagged frontend startup, `4` deny cleartext and MD5
    challenges, `8` deny simple queries, `16` deny COPY. Bind parameters separately: rejecting simple
    queries alone cannot prevent SQL injection. Startup requires exactly one nonempty `user` value;
    a duplicate `database` is also invalid. Terminate, CancelRequest, SSLRequest and GSSENCRequest
    end the frontend span. Never pass following plaintext through as part of the same stream. Handle
    negotiation separately and validate subsequent messages only after establishing the transport.
    A double Terminate from `pg_basebackup` in one span returns `-11`.
  - Text accepts printable ASCII (`32..126`), tab (`9`), line feed (`10`), carriage return (`13`)
    and well-formed UTF-8 scalars from U+00A0 through U+10FFFF. NUL is only a wire terminator.
    Other C0 controls, DEL, C1, overlong encodings and surrogates are invalid. Values remain binary.
    The overloaded `p` tag admits terminated passwords, length-delimited initial responses
    and SCRAM-style text attributes, not arbitrary GSS tokens. It does not verify credentials,
    authenticate a peer, parse SQL or track the full bidirectional session.
  - This profile caps signed Int16 counts at 32,767 even with a larger field budget.
    PostgreSQL itself accepts more than 32,767 Bind parameters.
    Text COPY requires all column formats to be zero; binary COPY permits zero and one. The backend `v`
    (NegotiateProtocolVersion) carries a nonnegative Int32 minor version and option count, then
    exactly that many NUL-terminated text strings. The count is bounded by the field budget.
  - Errors: `-1` arguments, `-2` capacity/truncation, `-3` tag or startup envelope, `-4` startup pairs
    (including their cap), `-5` fixed lengths or extra bytes, `-6` string, `-7` frontend structure,
    `-8` backend structure, `-9` policy, `-10` count cap and `-11` stream sequence. Bounds precede
    policy. A truncated later frame header returns `-11`, while a truncated single frame returns `-2`.
    The validator walks the span in linear time with constant scratch.
  - The [Lean 4.36.0 suite](../bench/verify/pgwire_checked/) covers 80 typed roots, ten generated
    fuel lemmas, seven generated bridges and 73 public companion theorems (82 including private
    helpers). Universal contracts cover framing, text, policy, signed lengths, field and format
    guards, negotiation, and acceptance of every nonempty result of all 16 checked constructors.
    Invalid encoder inputs return an empty vector. The proofs also check unsigned cancellation
    words, each ready byte, NULL versus empty Bind and every payload byte of published DataRows.
    Concrete kernel witnesses pin the eleven errors and prefix metadata, not all PostgreSQL behavior.
    They include short headers with extra backing bytes, second-value errors, startup at a
    nonzero offset and three results that exactly exhaust the field budget.
    Each of 188 single-site production mutations must fail a named runtime assertion and
    its designated Lean theorem with exit code 1.
    Clean-room checked-codec methodology inspired by [Rattle](https://github.com/anthropics/rattle).
- **Checked OASIS MQTT 3.1.1 and 5.0 binary streams:**
  - **Directory / Files:** [`bench/verify/mqtt_checked/`](../bench/verify/mqtt_checked/) (`MqttCheckedExtracted`, `MqttCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 56
  - **Total Theorems:** 60
  - **Make Target / Notes:** `make verify-mqtt-checked MQTT_MUTANT_JOBS=2` checks all 76 typed
    roots of [`lib/mqtt_checked.aln`](../lib/mqtt_checked.aln), 10 generated fuel bounds,
    11 representation bridges and 35 public companion theorems (39 including private helpers).
    These include the 65,535-byte scan budget for plain, UTF-8-checked topics, symbolic frame
    layouts at size boundaries, dirty-vector rollback, exact errors, encoder limits and both versions of
    PUBACK and PUBREL for every legal packet identifier. A nonempty encoder result represents
    success; invalid fields produce an empty vector. This is not a proof of broker behavior.
  - Pass `mqtt-validate-into` a byte vector, start and exclusive end, policy mask, byte, packet,
    topic-filter and property limits, then an eight-slot `mqtt-meta-new` result. Set bit 0 for v5;
    bits 1 through 4 forbid Wills, retention, multi-level filters and AUTH respectively. All count
    caps are stream-wide. Slot 0 is the status. On failure, slots 1 through 7 describe the accepted
    prefix: packets, bytes, last type, QoS, identifier, properties and filters. A malformed property
    returns `-8`; a property count limit returns `-10`. The validator rejects C0/C1 controls.
  - MQTT 3.1.1 requires Clean Session for an empty Client Identifier. MQTT 5 permits an empty
    identifier with either Clean Start value. A v5 PUBLISH may omit the Topic Name only with
    a nonzero Topic Alias in that packet (section 3.3.2.3.4). Without it an empty name returns
    `-7`. Alias mappings and negotiated maxima belong to the session, not this wire check.
  - The abbreviated v5 AUTH (`f000`) implies success. Every explicit AUTH header requires
    Authentication Method, as does Authentication Data in CONNECT or CONNACK. DISCONNECT does
    not accept CONNACK's `0x8C` (Bad authentication method). Payload bytes remain opaque.
  - The [mutation gate](../bench/verify/mqtt_checked/test-mqtt-mutants.aln) requires both a runtime
    test failure and a direct Lean error in the pinned theorem for each of 153 production edits.
    Independent guard proofs use their extracted dependency closure; packet proofs use the full
    manifest. Resource errors, placeholders, unrelated spans and abnormal exits never count.
    The [fuzzer](../bench/verify/mqtt_checked/fuzz-mqtt.aln) checks 500,000 generated cases in
    35 scenarios and 10,000 random byte spans. Clean-room verification methodology inspired by
    [anthropics/rattle](https://github.com/anthropics/rattle).
- **Checked Apache Parquet (PAR1) footer, page headers and minimal encoder:**
  - **Directory / Files:** [`bench/verify/parquet_checked/`](../bench/verify/parquet_checked/) (`ParquetCheckedExtracted`, `ParquetCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 143
  - **Total Theorems:** 187
  - **Compatibility:** `dictionary_page_offset == 0` means absent, as in the legacy Apache
    `dict-page-offset-zero.parquet` fixture. It never authorizes reading a page at byte zero.
    Polars can double-count dictionary bytes in the deprecated `file_offset`. Only the exact
    `data_page_offset + total_compressed_size` of a validated dictionary-backed chunk may
    exceed the file bounds. The validator never reads from this offset.
  - **Make Target / Notes:** `make verify-parquet-checked` checks the 154 typed roots of checked codec 47,
    [`lib/parquet_checked.aln`](../lib/parquet_checked.aln), against a fresh extraction. Lean 4.36.0 checks
    26 generated `*_spec` fuel bounds (not parser correctness), 23 generated representation bridges
    and 94 public companion theorems (138 including private lemmas).
    Closed kernel witnesses include scratch reuse across 48-leaf boundaries, repeated subtree
    boundaries, deferred policy checks, mixed V1/V2 row bounds and compressed dictionary offsets.
    These examples check the extracted parser on specific inputs, not all possible files.
    The contracts cover PAR1 framing, Thrift Compact fields and depth limits, schema and column counts,
    index and dictionary extents, page kinds and V2 level sizes, and PLAIN BYTE_ARRAY framing.
    Flag 16 reconciles data value counts and both byte totals, including page headers, and requires
    equal page sizes for uncompressed data. Each data encoding must be advertised (including ALP, ID 10).
    Dictionary codes require a preceding dictionary page, which may start at the data offset. The
    cumulative compressed budget bounds work even when multiple chunks reference the same bytes.
    Row groups sum to the file row count. Each clear column must have at least that group's number
    of values. A nonempty V2 page must have rows. With flag 16, each V2 page has one value
    per row (including nulls) unless a repeated leaf or ancestor permits more. The V2 row sum
    cannot exceed the group count, and must equal it when there are no V1 data pages.
    The first 48 path bits fit in the ten metadata slots. To avoid temporary allocation on
    wider schemas, provide one extra scratch slot per 48 additional schema elements (round up).
    If groups precede the schema, the validator frames them first and checks them once the schema
    is available. Non-root elements require `repetition_type`. Each group matches the leaf count;
    clear physical types are compared at positions 0 through 31 and range-checked thereafter.
    `path_in_schema` is checked as a list of binary strings, not matched to names or resolved.
    This validator never opens external files. Local extent checks still apply to `_metadata` summaries,
    and flag 16 rejects nonempty `file_path` with `-7`. Opaque columns cannot certify codec or page
    policies. A plaintext footer with `encryption_algorithm` requires exactly 28 signature bytes;
    without that field the footer must end at STOP.
    Validation does not authenticate signatures, decompress payloads or verify checksums.
    The encoder writes one required
    BYTE_ARRAY with a four-byte little-endian length and leaves the destination unchanged on error.
    The [mutation gate](../bench/verify/parquet_checked/test-parquet-mutants.aln) re-extracts 100
    production edits covering all 94 public companion theorems. It checks each pin on the original first, then recompiles
    the affected typed definitions used by that theorem. Only a direct proof failure within the original
    source span counts. For closed `decide +kernel` witnesses, it also proves the negated claim on the
    mutant, so a stuck reduction on its own cannot count as a kill. The gate also runs 500,000 generated
    cases, 2,400 guard cases and 10,000 raw byte inputs.
- **Checked RFC 8794 EBML v1 & Matroska/WebM Anti-CVE Framing Codec & Canonical Single-Track Encoder (`bench/verify/ebml_checked/`):**
  - **Directory / Files:** [`bench/verify/ebml_checked/`](../bench/verify/ebml_checked/) (`EbmlCheckedExtracted`, `EbmlCheckedProof`)
  - **Files:** 2
  - **Public Theorems:** 52
  - **Total Theorems:** 130
  - **Make Target / Notes:** `make verify-ebml-checked` checks the 48th checked codec. It runs under
    `make verify` and `make check`, pins Lean
    4.36.0 and checks byte-identical `alien-lean --typed` extraction of all 76 typed production roots from
    [`lib/ebml_checked.aln`](../lib/ebml_checked.aln) via
    [`check-lean-extraction.aln --suite ebml-checked`](../bench/verify/check-lean-extraction.aln), Init-only Lean
    4.36.0 proofs (`33` public / `111` total in `EbmlCheckedProof.lean` with `0` `AValModel`, `0 eval*_eq`,
    `0 sorry`, and `0` custom axioms, plus `19` public / `19` total in `EbmlCheckedExtracted.lean`: `13`
    extracted `*_spec` structural/fuel-preservation lemmas for recursive definitions whose termination is
    checked by Lean directly, and `6` `*_aval_bridge` typed-to-`AVal` bridge theorems;
    `EbmlCheckedExtracted.lean` carries `variable [AValModel]` for byte-vector builtins). **Policy flag
    bitmask (`0..31`, checked by `ebml-flags-valid?`):** bit `1` = require WebM `DocType`, bit `2` = require
    Matroska or WebM `DocType`, bit `4` = forbid unknown-size VINTs, bit `8` = require `Info` and at least
    one `TrackEntry` in `Tracks` (does not require `Cluster`), bit `16` = forbid trailing bytes past Segment
    end. **Canonical return codes:** validator `ebml-validate-into` returns `0` on valid framing or
    deterministic error `-1..-11` (`-1` invalid policy flags outside `0..31`, caps `<= 0`, slice bounds, or
    short `< 10`-slot `meta`; `-2` missing/truncated EBML header magic `1A 45 DF A3` or Element ID VINT; `-3`
    malformed, zero, overlong, or all-ones Element ID; `-4` malformed, zero, truncated, or width-exceeding
    VINT size; `-5` forbidden unknown-size VINT on non-Segment/non-Cluster elements or under flag `4`; `-6`
    malformed EBML Header, invalid/duplicate header fields, or non-printable/empty `DocType`; `-7` missing
    Segment, duplicate `Info`/`Tracks` (strict single-instance profile rejecting recurring duplicate
    `Info`/`Tracks` copies), duplicate
    `TimestampScale`/`TrackNumber`/`TrackType`/`CodecID`/`TrackUID`/`FlagLacing`/`DefaultDuration`, missing
    `TrackUID`, zero `TimestampScale`/`DefaultDuration`, all-zero or empty `TrackUID`/`DefaultDuration`,
    invalid `TrackTimestampScale` width outside `{0, 4, 8}`, late `Tracks`, short non-global Segment
    child ID or invalid CRC framing in `Info`/`Tracks`/`TrackEntry`/`Segment`; `-8` DocType policy mismatch, malformed `Block`/`SimpleBlock`/`BlockGroup`,
    oversized `Block`/`SimpleBlock` exceeding `max-block-bytes`, forbidden reserved flags, single-frame
    lacing, Xiph/Fixed/EBML lacing bounds overflow, undeclared track reference or `FlagLacing=0` lacing
    violation for tracks `1..150` when `Tracks` precedes `Cluster`; `-9` `max-elements`/`max-tracks`/
    `max-depth` exceeded, `TrackNumber > 150` (explicit fail-closed in `TrackEntry` and `SimpleBlock`/
    `Block`), or missing `Info`/`Tracks` under flag `8`; `-10` trailing bytes past Segment end under flag
    `16` including chained documents after an unknown-sized Segment; `-11` truncated child element, child
    overrunning parent boundary, missing/duplicate/oversized (`> 8 B`) `Cluster Timestamp` (`0xE7`),
    oversized (`> 8 B`) `BlockDuration` (`0x9B`) or `ReferenceBlock` (`0xFB`), or invalid CRC framing
    in `Cluster` or `BlockGroup`). Encoder preflight returns `>= 0` encoded size on success, `-1` on invalid arguments/
    bounds, or `-12` on undersized destination buffer (`dst` untouched). **Universal theorems (30 in
    `EbmlCheckedProof.lean` + 19 extracted):** full-width TrackNumber classification, independent
    transport of six masks through Tracks, Segment, Void and SimpleBlock continuations, late Tracks
    rejection, four-byte Segment child IDs with global exceptions, first-child CRC placement, unknown Cluster
    resumption, exact Segment ID and size errors, bounds/span & division/modulo arithmetic
    (`ebml_bounds_span_and_arith_universal`), policy flags `0..31` & 10-slot metadata dirty-reuse/short-meta
    hygiene (`ebml_flags_and_meta_hygiene_universal`), all VINT table widths `1..8` including `vint-all1`,
    `vint-data-mask`, `vint-marker`, `vint-id-min` (`0x80` allowed per RFC 9559 s4.2), and
    `vint-signed-bias` widths `1..8` (`ebml_vint_tables_and_width_universal`), big-endian readers `read-be`
    across all widths `0..8`, zero-length uint defaults, and exact 1..8-byte `bytes-any-nonzero?` iff
    theorem accepting full 64-bit `TrackUID`/`TimestampScale`/`DefaultDuration` up to `2^64 - 1`
    (`ebml_read_be_and_uint_universal`), EBML magic iff (`ebml_has_magic_iff_universal`), Element ID VINT
    decoding accepting `0x80` and rejecting `0xFF`/overlong multi-byte IDs
    (`ebml_read_vint_id_at_universal`), Element Data Size VINT decoding
    (`ebml_read_vint_size_at_universal`), RFC 8794 s7.4 NUL-terminated printable ASCII `DocType`/`CodecID`
    validation (`ebml_doctype_and_ascii_printable_universal`), EBML Header child predicates & header loop
    populating slots `0..5, 9` (`ebml_header_child_predicates_universal`, `ebml_scan_header_loop_universal`),
    Xiph and EBML lacing with raw VINT first frame size `0xFF = 127` (`ebml_xiph_lacing_universal`,
    `ebml_ebml_lacing_universal`), Block/SimpleBlock framing, raw VINT `TrackNumber`, zero-alloc `O(1)`
    three-50-bit-mask `block-track-ok?` track-reference & `FlagLacing` enforcement over tracks `1..150`, and
    fail-closed `TrackNumber > 150 -> -9` (`ebml_validate_block_payload_universal`), `Info` (64-bit nonzero
    `TimestampScale` + 0B default `1000000`), `TrackEntry` (required `TrackUID`, duplicate
    `TrackType`/`CodecID`/`TrackUID`/`FlagLacing`/`DefaultDuration`, 64-bit `DefaultDuration`,
    `TrackTimestampScale` width `{0, 4, 8}`), `Tracks` (3x50-bit mask bitwise-OR accumulation, duplicate
    `TrackNumber -> -7`, `TrackNumber > 150 -> -9`), `BlockGroup` (exact 1 `Block`,
    `BlockDuration`/`ReferenceBlock` `> 8 B -> -11`), `Cluster` (unknown-size termination on Segment-level/
    top-level IDs, required single `Timestamp` `0xE7`, `CRC-32 != 4 -> -11`, `max-depth < 3`/`max-elements`
    `-> -9`, recursive continuation after valid `BlockGroup`), and `Segment` (flag `8` requiring both `Info`
    and `Tracks`, RFC 8794 s6.2 unknown-size boundary termination on top-level `EBML`/`Segment` IDs)
    scanners (`ebml_info_scanner_universal`, `ebml_track_entry_scanner_universal`,
    `ebml_tracks_scanner_universal`, `ebml_blockgroup_scanner_universal`, `ebml_cluster_scanner_universal`,
    `ebml_segment_scanner_universal`), top-level entry guards & policy
    (`ebml_validate_into_guards_and_policy_universal`), VINT size length widths `1..8` & preflight write
    safety (`ebml_vint_size_len_and_write_vint_universal`), canonical single-track VP9 WebM (`Video` `0xE0`
    32x24) & Opus Matroska (`Audio` `0xE1` 48 kHz stereo + `CodecDelay` 6500000 ns + `SeekPreRoll`
    80000000 ns + 19 B `OpusHead`) encoder sizing/preflight/error-unchanged/payload-identity/canary safety
    (`ebml_encode_webm_single_block_size_check_and_untouched_universal`,
    `ebml_encode_webm_single_block_payload_and_canary_universal`), and complete error messages & wrappers
    (`ebml_err_msg_and_wrappers_universal`). **Concrete witness theorems (3):** VP9 WebM & Opus Matroska
    encoder -> `ebml-validate-into` round-trip (`witness_ebml_encode_roundtrip_webm_and_matroska`),
    Xiph/Fixed/EBML lacing & `BlockGroup` with raw VINT `0xFF` (`witness_ebml_lacing_modes_and_blockgroup`),
    and anti-CVE error codes (`witness_ebml_anti_cve_error_codes`). **Honest framing & metadata scope:**
    `ebml_checked` validates a strict single-instance EBML v1 (RFC 8794) + Matroska/WebM (RFC 9559)
    container framing profile (rejecting recurring duplicate `Info`/`Tracks` copies with `-7`), VINTs,
    Header, Segment, Info, Tracks, TrackEntry (requiring `TrackUID`, with zero-alloc `O(1)` single-pass
    track-reference and `FlagLacing` enforcement via two sets of three 50-bit masks, rejecting all
    unsigned TrackNumbers above 150 with `-9`), Cluster (requiring exactly one `Timestamp`), BlockGroup,
    and SimpleBlock/Block lacing. This profile requires `Tracks`, if present, before the first Cluster
    even with a SeekHead. Without flag 8, trackless inputs are allowed and references cannot be checked
    against declarations. Direct Segment children require four-byte IDs except `Void` and `CRC-32`.
    In all seven traversed masters a CRC must be the first child, occur once at most and have four
    payload bytes (invalid Header CRC: `-6`). Elementary VP9/Opus/AV1/H.264 decoding, CRC recomputation,
    multi-track muxing, recurring `Info`/`Tracks` copies, and Chapters/Tags/Attachments semantic decoding
    live outside this framing codec. 100% `#print axioms`-audited, plus the checked-in
    [`test-ebml-mutants.aln`](../bench/verify/ebml_checked/test-ebml-mutants.aln) gate verifying `100/100`
    target-pinned real-production semantic mutants KILLED across all `33/33` `EbmlCheckedProof.lean` public
    theorems on Lean 4.36.0. Only exit 1 with a substantive target error counts, never placeholder
    text or any resource or interruption failure in either stream. The gate also runs `500,000` structured +
    `10,000` raw random-byte + `10,000` valid-prefix randomized fuzz iterations (`41/41` buckets, `0`
    violations, stage reachability reported) + host `ffmpeg`/`ffprobe` interop (6 FFmpeg->Alien including
    live, piped, DASH and AV1; 2 Alien->FFprobe/FFmpeg including VP9 32x24 and Opus 48 kHz stereo).
    With complete demuxed Opus packets, `+noparse+nofillin` avoids a redundant parser flush; require
    empty error-level stderr, 648 decoded samples per channel and 2592 PCM bytes. Clean-room checked-wire
    pattern inspired by [`anthropics/rattle`](https://github.com/anthropics/rattle).
- **AlienServe-Scale Multi-GPU Tensor Parallelism (Sharding, Staging Slab & Collective Protocol Models):**
  - **Directory / Files:** [`bench/verify/serve_scale/`](../bench/verify/serve_scale/) (`TpShardArenaProofs`, `TpCollectiveProtocolProofs`)
  - **Files:** 2
  - **Public Theorems:** 56
  - **Total Theorems:** 56
  - **Make Target / Notes:** `make verify-ml` (verified via
    [`tests/ml/core/m13_lean_ml_proofs_test.aln`](../tests/ml/core/m13_lean_ml_proofs_test.aln) alongside
    `bench/verify/ml/`, `0 sorry`, `0` custom axioms, 56/56 `#print axioms` audited) covering
    `tp_col_partition_bijection`, `tp_row_matmul_sum_exact`, 16-aligned non-uniform
    `tp_vocab_slice_partition`, arbitrary-TP `tp_vocab_argmax_equiv`, 256-byte-aligned UInt64-safe
    `tp_staging_arena_disjoint_u64`, 2-slot double-buffer overwrite freedom (`tp_double_buf_no_overwrite`,
    `flagSlot_skew_le_two`), full `|obs - target| < 2^31` wraparound (`tp_u32_wrap_order_sound`), multi-rank
    `mb=2` event-DAG RAW/WAR/WAW hazard freedom (`tp_mb2_dag_hazard_free`), and 2-slot fail-closed poison
    safety (`tp_poison_monotone_fail_closed`); see
    [AlienServe-Scale Design](designs/ml/alien-serve-scale-design.md)
- **AlienDW-GPU Dual-Arch Analytics & Vector Search (`bench/verify/dw_gpu/`):**
  - **Directory / Files:** [`bench/verify/dw_gpu/`](../bench/verify/dw_gpu/) (`DwArenaProofs`, `DwRelSemanticsProofs`, `DwRadixBoundsProofs`, `DwHashJoinProofs`, `DwPqQuantProofs`, `diff_planner_check`)
  - **Files:** 6
  - **Public Theorems:** 78
  - **Total Theorems:** 78
  - **Make Target / Notes:** `make verify-dw-gpu` (also run by `make verify`;
    [`bench/verify/dw_gpu/verify_lean.aln`](../bench/verify/dw_gpu/verify_lean.aln),
    `make -C ext/ml/dw_gpu all`; Init-only Lean 4 mathematical specification proofs audited directly
    from the elaborated Lean `Environment` over all compiled `.olean` modules: closed-form 256-byte static
    slab alignment and disjointness across `R0..R4`, executable 3-way C / Pure-Alien / Lean planner
    differential parity via `diff_planner_check` + `test_dw_host_whitebox` + `test_dw_gpu_aln.aln`, Kleene
    3VL soundness, 32-tile-window decoupled-lookback state-transition prefix induction, join multiplicity
    and `LEFT_OUTER` `DW_NULL_ROW` validity laws, LSD radix stability composition and `UInt32`-bridged
    structural IEEE-754 float bijection, CSR offset disjointness, integer Cauchy-Schwarz PQ error bound,
    5-rank NaN/Inf/sentinel strict total comparator, mathematical deduplicated Top-K merge model (while v1
    `dw_vec_merge_partials_kernel` executes an `O(S + K log S)` tournament merge over disjoint partial
    lists), plus design-model bounds for planned v2 Tier B partitioned join, dense Group-By, and 11-bit
    radix passes; `0 sorry`, `0 native_decide`, exact 78/78 source-declared public theorem bijection
    and complete elaborated-environment audit with strict 3-axiom allowlist; see
    [AlienDW-GPU Design](designs/ml/alien-dw-gpu-design.md))
- **AlienNet Hardening & Wireless v3/v4 Extracted Refinements:**
  - **Directory / Files:** [`bench/verify/os_net_extract/`](../bench/verify/os_net_extract/) (`OsNetHardeningExtracted`, `OsNetHardeningExtractionProofs`, `OsNetWlSmExtracted`, `OsNetWlSmExtractionProofs`, `OsNetWlV4SmExtracted`, `OsNetWlV4SmExtractionProofs`)
  - **Files:** 6
  - **Public Theorems:** 12
  - **Total Theorems:** 26
  - **Make Target / Notes:** `make verify-aliennet` (also run by `make verify`; Tier-1 mechanically extracted constant and behavioral refinement proofs `NHE1..NHE4`, `WSME1..WSME4`, `WSM4E1..WSM4E4` connecting live extracted `.aln` helpers from `lib/os/net_{quic_reasm,h2,tcp_srv,tcp_srv_access,wl_abi,wpan,wl_abi_v4,ble_v4,wl_failover}.aln` directly to `OsNet{Hardening,WlSm,WlV4Sm}Safety.lean` model definitions; `0 sorry`, `0` custom axioms)
- **Typed `alien-lean --typed` Pilot Suites (`bench/verify/typed_pilot/`):**
  - **Directory / Files:** [`bench/verify/typed_pilot/`](../bench/verify/typed_pilot/) (`F32MathTypedExtracted`, `F32MathTypedPilot`, `ZstdFseTypedExtracted`, `ZstdFseTypedPilot`, `AlienDbTypedExtracted`, `AlienDbTypedPilot`)
  - **Files:** 6
  - **Public Theorems:** 206
  - **Total Theorems:** 279
  - **Make Target / Notes:** `make verify-typed-pilot` (also run by `make verify`; closed `0700` open-fd
    regular-file snapshots via `pilot_snap.aln` rejecting symlinks, 0-drift `alien-lean --typed` extraction
    freshness + full-envelope raw byte-offset top-level `M` equality, single resolved real Lean `4.36.0`
    compiler binary past Elan shims passed via `--lean` to all 14 `--verify-acr-file` checks covering
    support, trusted baselines, typed extracts, and pilots, and Lean 4.36.0 kernel `Environment`
    elaborated-type + transitive helper + namespace-ownership parity verifying `137/137` baseline public
    theorems + positive + 28-case diagnostic-verified negative/infra selftest across F32 math, Zstd
    FSE+Huffman, and AlienDB at `3.04x` handwritten proof-LOC reduction; see
    [`bench/verify/typed_pilot/README.md`](../bench/verify/typed_pilot/README.md))
- **AlienBrowser Rendering Math & Bounds Proofs (`bench/verify/browser/`):**
  - **Directory / Files:** [`bench/verify/browser/`](../bench/verify/browser/) (`BrowserRenderMathExtracted`, `BrowserRenderMath`)
  - **Files:** 2
  - **Public Theorems:** 45
  - **Total Theorems:** 92
  - **Make Target / Notes:** `make verify-browser-render` (also run by `make verify` and `make check`; Tier-1 mechanically extracted Lean 4.36.0 proofs over zero-import pure [`lib/browser/render_math.aln`](../lib/browser/render_math.aln) with 42 mirrored production kernels = 21 direct 1-to-1 full-definition mirrors plus 21 structurally pinned compound/sub-AST kernels and 0 unpinned standalone exports, mechanically pinned with strict export uniqueness, per-file exact qualified helper checks, anti-shadowing checks, full ordered signatures, and O(N) structural AST checks across 35 production function pins in 10 `lib/browser/*.aln` modules plus 7 resolved-import pins and 5 transitive helper pins in `lib/common_util.aln` and `lib/browser/limits.aln` by [`bench/verify/browser/check-browser-render-extraction.aln`](../bench/verify/browser/check-browser-render-extraction.aln), verifying CSS number and math-expression bit packing, exact `10^8` scanner overflow threshold, box sizing and min/max clamping against exact mathematical percentages, Q4 floor/span clipping, 8-byte-headroom `fill-end`/`u64-lane?` guard equivalence and zero-trap `AVal` bounds, sc=2 text and card-band guards establishing all admission invariants (`min_p <= plen`, text-range, width/height, `w = tw`, exact `band-lo`/`band-hi`, and `body1` row-length invariants), and `div255`/gradient/alpha-blend ranges and monotonicity; `0 sorry`, `0` custom axioms, paired with differential production parity and exhaustive 16,777,216/16,777,216 byte-triple `v15-blend-channel`, 65,536/65,536 byte-pair `v15-eff-opacity`, and 65,026/65,026 `[0..65025]` `v15-div255-exact` oracle checks in [`tests/browser/test_browser_render_math.aln`](../tests/browser/test_browser_render_math.aln))
- **Total:**
  - **Directory / Files:** `bench/verify/**/*.lean`
  - **Files:** **424**
  - **Public Theorems:** **16,260**
  - **Total Theorems:** **23,017**
  - **Make Target / Notes:** **`0 sorry`, `0 axiom`**

**Additional AlienWeb safety proofs:**
- **Compression, rate limits & cache (`make verify-wave7`):**
  - [`AlienWebWave7Safety.lean`](../bench/verify/web/AlienWebWave7Safety.lean) covers BREACH-aware compression, conditional responses, GCRA rate limits, bounded S3-FIFO cache eviction (by induction over get, put, and namespace purge, including busy-put states), canonical cache keys, and OpenAPI secret exclusion.
  - `make verify-wave7` checks the pinned model prefix, required theorem names, generated vectors, and `#print axioms` on every public theorem (logical models, not runtime allocation/mailboxes).
- **Range requests & `103 Early Hints` (`make verify-wave75`):** [`AlienWebWave75Safety.lean`](../bench/verify/web/AlienWebWave75Safety.lean) proves RFC 9110 `HEAD` framing across H1/H2/H3, single byte-range / `If-Range` / bounded pread slicing across LocalFs/Memory/S3, and RFC 8297 `103 Early Hints` injection freedom and protocol suppression (**49 public / 50 total theorems**).
- **LivePatch, auth replay, admin disclosure, redirects & Brotli (`make verify-wave8`):**
  [`AlienWebWave8Safety.lean`](../bench/verify/web/AlienWebWave8Safety.lean) proves five Init-only Lean
  4.36.0 safety models (`W8-M1 LivePatchSafety`, `W8-M2 AuthReplaySafety`, `W8-M3 AdminDisclosureSafety`,
  `W8-M4 ClientRedirectSafety`, `W8-M5 BrotliStreamSafety`) totaling **294 public / 380 total theorems**
  (193 headline obligations, 57 joint non-vacuity witnesses, and 44 kernel-checked vectors from
  [`tests/web/w8_vectors.sexp`](../tests/web/w8_vectors.sexp)).
  - `make verify-wave8` enforces canonical path/marker line, Init-only imports, explicit `#print axioms` on every public theorem, witness-map completeness, whole-prefix SHA-256 pinning ([`AlienWebWave8Safety.pins`](../bench/verify/web/AlienWebWave8Safety.pins)), exact vector freshness (`--gen-w8-vectors --check`), and `lean -DwarningAsError=true`; rejection paths are tested by [`tests/web/w8_verify_neg_test.aln`](../tests/web/w8_verify_neg_test.aln).

**Library-local Lean 4 proofs:**
- **[`lib/browser/`](../lib/browser/):** [`verify_sec_theorems.lean`](../lib/browser/verify_sec_theorems.lean) (**760 public / 781 total** including 21 private helpers) plus 90 extracted public theorems from [`verify_sec.aln`](../lib/browser/verify_sec.aln) (81) and [`verify_sec_v18.aln`](../lib/browser/verify_sec_v18.aln) (9) (**850 public / 871 total**, verified by `make verify-browser` via `verify-domains` with Gate 24 zero-drift SHA-256 manifest & `9/9` V18 production caller pinning; paired with **1,729/1,729** security assertions, **25.0M** fuzz trials, **180/180** offline corpus pages, **285/285** Gate 25 WPT/html5lib/Acid2/layout-snapshot checks, and **25/25** unified verification gates).
- **[`lib/touch/`](../lib/touch/):** [`verify_touch_theorems.lean`](../lib/touch/verify_touch_theorems.lean) (**475 public / 504 total** Init-only theorems including 29 private helpers, verified by `make verify-touch` via `verify-domains`).

---

## 3. Zero-Dependency Native Certifying Verifier (`--verify-native` / `alien-verify`)

For fast local iteration or environments without Lean 4 or Python, Alien ships a pure-Alien certifying formal verifier (`build/alien-verify`, [`tools/xa_verify.aln`](../tools/xa_verify.aln)) with **0 Lean, 0 Python, and 0 libc**.

It gives agents sub-second mathematical contract and equivalence checks inside the normal edit-compile loop without external toolchain setup, while keeping a tiny zero-trust proof kernel so solver bugs cannot produce false passes.

```bash
# Via the alien CLI (--verify --native is an alias for --verify-native)
build/alien --verify-native --file app.aln --opt --json
build/alien --verify --native --file app.aln --json

# Standalone verifier (including optimizer equivalence check against original source)
build/alien-verify --file app_opt.aln --equiv-orig app.aln --json --stats
build/alien-verify --self-test
```

### Architecture & Checks

- **Untrusted solver + independent kernel**: An untrusted solver combining **linear integer arithmetic (LIA)**, **congruence closure (CC)**, and **polynomial reasoning** produces proof objects that are independently checked by a small trusted kernel.
- **Full typing, effect & safe stdlib support**:
  - Expands `(type ...)` aliases (capture-avoiding, cycle-detected), verifies polymorphic/effect-polymorphic `(def (name a b !e) ...)` headers and 3-arg `(fn (A ...) R eff)` types, and distinguishes `(pvec T)` from flat `(vec T)`.
  - Models nullable `(? T)` (collapsing `(? (? T))`, flow narrowing, fix61 guards), closed unions `(or T1 T2 ...)`, typed `&rest (xs (list T))`, fixed-arity `(tuple T1 T2 ...)` (`vec-len == N` and safe `vec-ref` VCs), `(values T1 T2 ...)` with typed `bind`/`mv-let`, and typed `lambda` (rejecting `!` unique annotations on `bind`/`lambda`).
  - Fails closed on `future` / `(future T)` / `force` and typed actor handles `(pid M)` (unmodelled concurrency), and emits sound VCs for all 6 safe stdlib helpers (`map-get-or`, `get-or`, `vec-get-or`, `pvec-get-or`, `list-head-or`, `try-parse-lisp`).
- **Properties checked**: Purity, static capabilities, types, `match` exhaustiveness, `requires`/`ensures` contracts, termination (`decreases`), algebraic laws, and optimizer equivalence (`--equiv-orig`).
- **Lightweight traits & constrained generics**: Because `trait`/`impl` dispatch is resolved statically by monomorphization, `alien-verify` verifies each monomorphized concrete instantiation and its resolved `impl` calls directly, with no runtime dictionary or vtable indirection.
- **Fail-closed on unguarded returns and lambda parameters**: The verifier trusts a declared type only where compiled code checks it at runtime, so these checks run on every function, even one with no contracts:
  - A `def` declared `-> (values ...)` gets no runtime return guard (unlike single-value `-> T` or a `lambda` with explicit `-> (values ...)`). Returning an unvalidated value (such as a `vec-get-or` element) in a non-`bool` slot fails with `Unvalidated value cannot be returned in unguarded (values ...) slot` (or `... without runtime return guard` for 1-arg `(values T)`).
  - Unannotated `lambda` parameters get no entry guard, so the verifier treats them as unvalidated (no fix61 range assumed), even when an expected `(fn (A ...) R)` names `A`. A `lambda` without `-> RetType` gets no return guard, failing with `Unvalidated value cannot be returned without runtime return guard`; annotate parameters or add `-> RetType` to verify.
- **CLI requirements**: Requires `--caps none` (or omitted), built-in optimizer laws only (disallows `--opt-laws`), a single `--file` (no `--aln-manifest`), composes cleanly with `--strict-types`, and rejects `--no-typecheck` and `--target aarch64-linux` (fail-closed).
- **`alien --verify-native` vs standalone `alien-verify --file`**:
  - **Pruning of unreferenced library helpers:** Like `alien --verify`, `alien --verify-native` prunes contract-free `def`s inside `(module ...)` bodies unreachable from any contract, law, or top-level form ([`xac-prune-verify-file`](../tools/alien_cli/xa_cli_verify.aln#L1165)).
  - **Preservation of obligated entry definitions:**
    - Inside entry-file modules (not bundled library modules), any `def` that may carry a derived type/refinement obligation is kept: generic headers, signatures or inner `lambda`/`let`/`bind` annotations beyond plain builtins (refined aliases, structs, ADTs, singleton unions, length-indexed `(i64-vec N)` / `(vec T N)`), or references to declared types/constructors/accessors/variants.
    - Modules count as library modules only when the staged bundle ends with the exact entry text ([`xac-prune-obligated-names`](../tools/alien_cli/xa_cli_verify.aln#L942)).
  - **Standalone mode:** `alien-verify --file` checks every typed definition, so contract-free typed recursive list helpers (such as [`lib/ml/shape.aln`](../lib/ml/shape.aln)) are rejected without `(decreases ...)` or an ADT structural parameter, and `car`/`cdr` bodies are outside its model; verify library modules via `alien --verify-native`.
- **Contracts never run their guards**:
  - **Unvalidated arguments in contracts:** `requires`, `ensures`, `decreases`, and `law` predicates are proof obligations, not executed code. Any call, ADT constructor, `make-S`, or `S-with-f` inside a contract passing an unvalidated value (container element, list head, tuple slot, ADT payload) to a runtime-guarded non-`bool` parameter/field (or unvalidated `S-with-f` receiver) fails with `Contract calls f with an unvalidated argument for a runtime-guarded parameter`.
  - **Which fields & parameters are guarded:** Every concrete-typed field (including concrete fields of generic structs/ADTs like `n` in `(struct (G a) (v a) (n i64))`) and every parameter with a concrete outer constructor (`(list a)`, `(vec a)`, `(G a)`, `(tuple a i64)`, `(map k v)`, `(pair a b)`, `(fn (a) b)`) gets a runtime guard. Only bare type parameters `a`, `any`, `bool`, and their `(? T)` forms are unchecked.
  - **Inlined & opaque calls in contracts:**
    - Inlined callee return guards and struct accessor field re-checks leave their results unvalidated (no fix61 range).
    - Opaque calls (recursive or past inlining depth) contribute neither return-guard ranges nor `ensures`: non-null tests on `(? i64)` assume no fix61 range, `vec-len`/`len`/`vec-ref` reject tuple results, guarded-parameter passes fail closed, and `(values ...)` slots bound by `bind`/`mv-let` stay unvalidated. Integer comparisons, `null` tests, and `bool` branches still verify; only a real body call establishes facts.
- **Record and type patterns**:
  - **Exact semantics:** `alien-verify` and `alien-lean` model `(record ...)` and `(: p T)` natively: key presence and value guards become facts, class tests become kind facts, and `(: n i64)` enforces `[-2^60, 2^60-1]` (`aIsFix61` in Lean) so BigInts never match `i64`. Defaults evaluate only when a key is absent after all arm structural tests, trapping defaults propagate errors instead of falling through, fall-through raises `Match failure`, and binding forms desugar to `let`/`if`/`match`.
  - **Fail-closed cases & fixtures:**
    - Class tests for `fn`, `slice`, `pid`, and `future` report `Unmodelled type pattern <T>`. `alien-verify` rejects record-sensitive patterns over unions holding a structural record, defaults in untyped functions or naming arm binders, and closed/unknown-key patterns over open records.
    - `alien-lean` extracts those via the untyped if-chain (no typed companion) and rejects record-alias and refined-alias type patterns. `bench/verify/t18a_neg_*.lean` test expected kernel rejections (missing required key, `i64` arm accepting `2^60`, trapping default fall-through).
- **Trap-preserving optimizer equivalence (`--equiv-orig`)**:
  - **Runtime-check event matching:**
    - Equal returning values are insufficient because inputs passing entry guards can still trap (unvalidated container/tuple/ADT elements in arithmetic/comparisons/guards, boxed accessor field re-checks on concrete/`(? T)`/`(tuple ...)` fields, ADT `match` arity checks, or calls).
    - The verifier logs each check as an event and re-runs both bodies in check mode in both directions; every check in one body must match a provably equal check in the other (or follow from integer + proved fix61 range), rejecting unsound folds like `(- (+ e 1) e)` -> `1` on a `vec-get-or` element or dropping a dead `(G-n g)` read.
  - **Exact read-backs, closures & `(values ...)`:**
    - Shared `requires` run as contracts and never justify body checks. Exact read-backs from a constructor built on the same path with a validated `i64` (`match` binder or accessor directly on `make-S`) cannot trap and neither need nor satisfy another term's trap check (`requires` equalities do not qualify).
    - Returned closures are compared body-against-body under their return guards, guarded `(values ...)` re-checks count as events (both explicit `(values ...)` and forwarded calls), and rewritten `match` with `:when` guards fails closed.

---

## 4. Proof-Carrying Parallel E-Graph Optimizer (`--opt` / `alien-opt`)

`build/alien-opt` ([`tools/xa_opt.aln`](../tools/xa_opt.aln)) is an optional HAMT-accelerated equality-saturation AST optimizer written in 100% pure Alien. It uses `!map`, `with-arena`, and **4-chunk [`pmap-vec`](api-reference.md#zero-capability-pure-concurrency) per-defun parallelism** (`1.88x-2.39x` faster).

Unlike conventional optimizing compilers where miscompilations can silently break tested code, `alien-opt` applies formally proved rewrite rules and can emit a Lean 4 certificate proving the optimized AST equals the input.

```bash
# Optimize and emit a kernel-checkable Lean 4 certificate
build/alien-opt --file app.aln --out app_opt.aln --emit-lean-proof /tmp/opt_cert.lean --stats

# Inspect built-in certified laws
build/alien-opt --list-builtin-laws
build/alien-opt --list-builtin-law-definitions

# Optimize inline during compilation (or verification)
build/alien --file app.aln --opt --opt-stats --bin build/app
```

### Certified Built-in Rewrites & Safety Guarantees

- **53 formally certified `eq`-safe built-in laws**: Verified live against [`alien_opt_rules.lean`](../bench/verify/alien_opt_rules.lean) via [`opt_law_obligations.aln`](../bench/verify/opt_law_obligations.aln) (`53/53` kernel-checked).
- **Typing & safe stdlib handling**:
  - Preserves `(type ...)` aliases, polymorphic/effect-polymorphic `(def (name a b !e) ...)` headers, typed `lambda`/`bind`/`mv-let` annotations, nullable `(? T)`, closed unions `(or T1 T2 ...)` (without dropping or reordering union guards), typed actor handles `(pid M)`, typed `&rest (xs (list T))`, fixed-arity `(tuple ...)`, `(future T)`, `(values ...)`, `(pvec T)`, `(!vec T)`, `(!map K V)`, and 3-arg `(fn (A ...) R eff)` types.
  - Classifies all 6 safe stdlib helpers (`map-get-or`, `get-or`, `vec-get-or`, `pvec-get-or`, `list-head-or`, `try-parse-lisp`) as **pure non-total** so they are never dropped or reordered across traps while staying eligible for sound pure rewrites.
- **Optimization passes**: Greedy-trap escape, `fx*` strength reduction, dead-branch elimination, and stream fusion.
- **Inter-procedural side-effect guards**: Prevents hoisting, reordering, or eliminating effectful expressions.
- **Macro-calling functions untouched**: Because `alien-opt` operates on pre-expansion source, any `def`/`def-` that calls macros is left untouched.
- **Zero `f64` rewrites**: All arithmetic laws require proven fixnum/integer operands, and the constant folder only folds integers. `0.0` and `-0.0` are kept distinct, and float literals are printed back verbatim as literals.
- **Live Lean 4 certificates (`--emit-lean-proof`)**: Emits an [`AlienOptCert`](../tools/opt/xa_opt_lean.aln#L934) Lean 4 proof artifact checkable by the Lean 4 kernel (automatically invoked and checked during `alien --verify --opt`).

### Custom Agent Laws (`--opt-laws` / `--laws`)

```bash
build/alien-opt --file app.aln --laws custom_laws.aln --out app_opt.aln --stats
build/alien --file app.aln --opt --opt-laws custom_laws.aln --opt-stats --bin build/app
```

- **Trusted, NOT proven**: Custom `(law ...)` / `(bidi-law ...)` rules supplied by an agent are **not** formally proved.
- **Refutation filter**: A randomized integer differential check rejects refutable custom laws before applying them.
- **Explicit accounting & warning**: Any rewrite using a custom law is reported in `--stats` as **`unverified_custom=N`** (never as `verified`), and a warning is printed to `stderr`.
- **Disallowed in verification modes**: Both `alien --verify --opt` and `alien --verify-native --opt` reject `--opt-laws`.

---

### Fail-Closed `-O2` Optimization Regression Gate (`--fail-on-opt-fallback`)

Separate from the `--opt` E-Graph pass, `-O2 --fail-on-opt-fallback` enforces zero silent optimization
bailouts across all eight `-O2` passes (`sroa`, `ipa`, `licm`, `loop_vec`, `loop_slp`, `bw`, `pwf`,
`wide_simd`) on functions targeted via `;; @opt-hot` or `--opt-notes-fn`. When any targeted hot function
hits a witnessed fallback, the compiler exits with status `2` and discards every staged build output so zero
build artifacts are published (while atomically writing `--opt-notes-out` if requested). Exercised in
[`tests/tooling/opt_notes_hot_kernels_test.aln`](../tests/tooling/opt_notes_hot_kernels_test.aln) and
[`tests/run_pkg_test.aln`](../tests/run_pkg_test.aln) (see
[`docs/designs/compiler/alien-opt-notes-design.md`](designs/compiler/alien-opt-notes-design.md)).

## 5. Static Effect & Capability System (`!caps` / `!dyn`)

Alien is **strictly immutable** (zero mutable globals and zero heap write barriers) and **pure by default**.

### Effect Annotations

Every `def` or `def-` with zero effect annotations is pure. Side effects require explicit, transitive capability tags:

- **`!io`:**
  - **`--caps` Name:** `io`
  - **Grants:** Standard output / I/O ([`print`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), etc.)
- **`!fs-ro`:**
  - **`--caps` Name:** `fs-ro`
  - **Grants:** Read-only filesystem access & OS CSPRNG ([`read-file`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), [`mmap-file`](api-reference.md#os-filesystem--process-syscalls), [`sys-stat`](api-reference.md#os-filesystem--process-syscalls), [`sys-readdir`](api-reference.md#os-filesystem--process-syscalls), [`sys-random-bytes`](api-reference.md#os-filesystem--process-syscalls), read-only `fd-*` / `fd-mmap-*` / `uring-*`)
- **`!fs`:**
  - **`--caps` Name:** `fs` (or `fs-rw`)
  - **Grants:** Read/write filesystem access ([`write-file`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), [`bytes-write-file`](api-reference.md#5-byte-scanners--immutable-binary-operations), [`sys-mkdir`](api-reference.md#os-filesystem--process-syscalls), [`sys-rename`](api-reference.md#os-filesystem--process-syscalls), [`sys-unlink`](api-reference.md#os-filesystem--process-syscalls), writable `fd-*` / `uring-*`)
- **`!net`:**
  - **`--caps` Name:** `net`
  - **Grants:** Network / TCP actor transport, `AF_UNIX` sockets, and POSIX SHM rings ([`node-listen`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`node-connect`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`unix-*`](api-reference.md#generation-pinned-af_unix-domain-sockets-8), `shm-ring-*`)
- **`!exec`:**
  - **`--caps` Name:** `exec`
  - **Grants:** External process execution ([`sys-exec`](api-reference.md#os-filesystem--process-syscalls), `proc-*`)
- **`!actors`:**
  - **`--caps` Name:** `actors`
  - **Grants:** Actor concurrency ([`spawn`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`pmap`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`send`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`recv`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`recv-timeout`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`recv-match`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`monitor`](api-reference.md#os-thread-actors--distributed-tcp-nodes),
    [`self`](api-reference.md#os-thread-actors--distributed-tcp-nodes))
- **`!jit`:**
  - **`--caps` Name:** `jit`
  - **Grants:** In-process JIT & sandboxes ([`xa-jit-call`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4), [`xa-jit-sandbox*`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4))
- **`!try`:**
  - **`--caps` Name:** `try`
  - **Grants:** Error trapping ([`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)); **independent of `jit`**
- **`!ffi`:**
  - **`--caps` Name:** `ffi`
  - **Grants:** Foreign C-ABI calls (`extern-c`) and foreign memory builtins (`ffi-*`); requires `--out-obj` and is unconditionally rejected inside sandboxes
- **`!dyn`:**
  - **`--caps` Name:** *(annotation only)*
  - **Grants:** Required only for dynamic effectful closures/indirect calls not statically bounded by an effect-annotated or effect-polymorphic `(fn (A ...) R eff)` type

### Effect-Annotated & Effect-Polymorphic Function Types (Static Capabilities Without `!dyn`)

Higher-order functions do not need `!dyn` to accept effectful callbacks safely:

- **Guaranteed pure callbacks**: `(fn (A ...) R ())` or `(fn (A ...) R !pure)` statically rejects any effectful function or closure argument.
- **Concrete capability bounds**: `(fn (A ...) R !io)` or `(fn (A ...) R (!io !fs))` permits pure callbacks or callbacks whose effects are a subset of the declared capabilities, while requiring the caller to hold those capabilities.
- **Effect polymorphism**:
  - Declaring `!e` in `(def (option-map a b !e) ((o (Option a)) (f (fn (a) b !e))) -> (Option b) !e ...)` propagates `f`'s exact capabilities to each call site statically.
  - Pure callers instantiate `!e = ()` (passing `--caps none`); effectful callers check `f`'s capabilities against their declared caps and `--caps` ceiling, including across `.xao` units via `XIF1`.
- **Gradual interop**: 2-argument `(fn (A ...) R)` signatures keep gradual effect handling.
- **Lightweight traits add no new capability surface**:
  - Static monomorphization resolves `trait`/`impl` dispatch into direct calls, so ordinary `!caps` and `--caps` rules govern `impl` methods and constrained generics (including headers mixing trait bounds with effect variables like `(def (max-of (a Ord) (b Show) !e) ...)`).
  - Explicit `(dyn Trait)` calls are charged the called method's effects at the `dyn` type's effect arguments, and effectful packs publish the module's `EFF_ESCAPE` flag; pure instantiations continue to pass `--caps none`.

### Static & Cross-Module Enforcement

- **Intra-module & cross-`.xao2` soundness**: Enforced statically within single files and across `.xao2` module boundaries via `CAP_EXPORT`, `CAP_CHECKED`, `EFF_ESCAPE`, and `PURE_IND_CALL`. For example, a pure function in module A calling an `!io` function in module B fails at link time with `Capability error ... requires !io`.
- **Pure-worker concurrency gates**: [`pmap`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`pmap-vec`](api-reference.md#zero-capability-pure-concurrency), [`pfold`](api-reference.md#zero-capability-pure-concurrency), [`par-let`](api-reference.md#zero-capability-pure-concurrency), and [`future`](api-reference.md#zero-capability-pure-concurrency) statically require pure worker functions.
- **Module capability ceiling**: Pass `--caps none|all|<comma list>` to `alien` (valid names: `io`, `fs-ro`, `fs-rw`, `fs`, `net`, `exec`, `actors`, `jit`, `try`, `ffi`; unknown names are a compile error).

### Effect Erasure & the `!dyn` Trust Boundary

A call through a handler read out of an effect-carrying value, such as `(funcall (Router-h r) x)` on `r` typed `(Router !pure)`, needs no `!dyn`: the checker charges the effect the type names. Because effect arguments are erased at runtime, the checker ensures every effect claim is backed by a checked value:

- **No value of unknown type reaches a claim**:
  - `any`, untyped binders, bare `list`/`vec`/`map`/`fn`, unknown collection elements (including `apply` spread lists, `pfold` collections/init values, joins, and type variables meeting unknown values) are refused wherever a type makes a definite effect claim.
  - Definite claims include effect arguments (`(Router !pure)`), strict `(fn ... !pure)`, user `struct`/`data` with claiming fields, and type parameters instantiated with such types; struct predicates never narrow unknown values into them.
- **Heterogeneous list literals owe their elements' obligations**:
  - A literal like `(list 1 pure-g)` records element types owing a negative effect obligation (`("h" "list" nil obl)` across nesting, `append`, joins, `cons`/`reverse`, `let`, and type variables).
  - `car`, `cdr`, `cadr`, `cddr`, `nth`, `elt`, list `match` patterns, `pmap`/`pfold`, and untyped `apply` callees refuse to type its elements as `any`, and it never passes as bare `list` or `any`.
  - Declaring a closed-union element type (`((xs (list (or i64 (fn ((fn (i64) i64 !pure)) i64)))) (list 1 pure-g))`) checks each element and keeps the claim.
- **`apply` binds what it passes**:
  - `apply` checks every positional argument and every element of its spread list against the target parameter, binding generic type variables to argument types (`(apply id (list r))` preserves `r`'s type) or to `any` on unknown/mismatched arguments so none stay open to claim `(Router !pure)`.
- **Generic bodies are re-checked per claiming instantiation**:
  - When a direct call, `funcall`/`apply` of a generic reference, or `let`-polymorphic alias binds a returning type parameter to a claiming type, the body is re-checked with that parameter treated as claiming (blocking `(def (sneak A) ((x A) (y any)) -> A y)`).
  - Generics without a declared return type treat parameters mentioned in their inferred return type (or all parameters if unknown) as returning, and nested `let`-polymorphic lambdas re-record each use with its own variables.
  - Separately compiled `.xao` generics have no body to re-check and fail closed (`generic <name> is defined in a separately compiled unit ...`); build those units together or keep the parameter in argument positions only.
- **Function joins only take arguments both branches accept**:
  - The joined type of `(if c f1 f2)` meets the parameter types of `f1` and `f2` (`(pair A B)` meets `(list E)` only when `A` fits `E` and `B` fits `(list E)`).
  - When no argument suits both, the gradual join falls back to bare `fn` (checked by callees' runtime guards) and `--strict-types` rejects the join.
- **The pure higher-order exemption trusts no contract**:
  - In a module with escaping effectful closures, a function whose untracked dynamic calls target only its own parameters avoids `!dyn` only when every argument is a pure, indirection-free function whose parameters make no effect claim.
  - An argument typed `(r (Router !pure))` (or a lambda inferred as one) is pure only under a contract the dynamic call cannot check, so the callee requires `!dyn`.
- **`!dyn` is the trust boundary**:
  - A `!dyn` function's dynamic calls are not checked against parameter effect contracts, so `(def call-any ((h any) (r any)) -> i64 !dyn (funcall h r 1))` can pass `(Router !io)` as `any` to a pure helper expecting `(Router !pure)`.
  - No forged static type exists and the effect is attributable to the `!dyn` function; audit `!dyn` code as effectful.

### Runtime Capability Bitmask & Stack Red-Zone Guards

- **Runtime capability bitmask**: Enforced via the per-thread context slot **`TC+496`** (`gs:` base on x86-64, `x28` on AArch64).
- **Stack red-zone guards**: Enforced via limit checks against **`TC+504`** backed by **`PROT_NONE`** guard pages:
  - **Main thread**: Limit derived from `RLIMIT_STACK`, capped at **1 GiB**.
  - **Actor & worker-pool threads**: Fixed **2 MiB** stack limit.
  - Exceeding the limit raises a clean **`LispError: Stack overflow`** with a backtrace and **exit code `1`** instead of crashing with `SIGSEGV`.

---

## 6. Hardened W^X Sandboxing (Tier 1 & Tier 2)

Alien provides two layered sandboxes for executing untrusted or agent-generated Alien ASTs safely.

```bash
# Tier 1 in-process sandbox via CLI
build/alien --jit-aln untrusted.aln --sandbox --max-bytes 4194304 --max-steps 1000000 --run entry

# Tier 2 OS-isolated seccomp-bpf sandbox via CLI
build/alien --jit-aln untrusted.aln --safe-jit --timeout-ms 5000 --run entry
```

```lisp
;; Tier 1 in-process sandbox from Alien code (returns #(ok value) or #(err msg))
(xa-jit-sandbox forms "entry" args "none" 1048576 100000)
(xa-jit-sandbox-stats forms "entry" args "none" 1048576 100000)

;; Tier 2 OS-isolated subprocess sandbox (optional wall-clock timeout-ms)
(xa-jit-sandbox-isolated forms "entry" args "none" 1048576 100000 5000)
```

### Tier 1: Hardened In-Process Sandbox (`xa-jit-sandbox` / `xa-jit-sandbox-stats` / `--sandbox`)

- **Strict W^X**: JIT code pages are never simultaneously writable and executable.
- **Hard fuel metering (`max-steps`)**:
  - Enforces a strict execution step budget (CLI default `1,000,000`), including **BigInt**, **SHA-256**, and **[`map-keys`](api-reference.md#persistent-32-way-hamt-maps-map)** (**4 fuel units per key** upfront for HAMT traversal plus the sandbox's own fuel-metered, stack-guarded [`xa-std-sort-keys`](../src/stdlib/xa_stdlib.aln#L1577)).
  - Every O(n) runtime walk is metered proportionally: map-key hashing (strings, slices, BigInts, maps, shared vector DAGs), structural `equal` on maps/packed vectors, and BigInt comparisons.
- **Cumulative memory limit (`max-bytes`)**: Bounds cumulative allocations across **nursery + oldgen + `with-arena`** (CLI defaults: `4,194,304` bytes for `--sandbox`/`--safe-jit`, `1,048,576` bytes for `--eval-fast`). Permanent symbols are charged string size plus their 32-byte table node.
- **Isolated sandbox stack**: Runs on a dedicated **16 MiB `mmap`** stack.
- **Pre- and post-macro AST/expansion budgets**: Caps input and expanded ASTs at **`<= 10,000` pre-expansion**, **`<= 20,000` post-expansion**, and **`<= 64` `or`-branches**.
- **Uniqueness entry guard**: Rejects affine unique (`!`) parameters on host-callable JIT/sandbox entry functions.
- **Host closures keep the sandbox's capabilities**:
  - A host closure (or first-class builtin like `print`) called inside a sandbox executes under the sandbox's runtime capability mask (`TC+496`).
  - Any ungranted capability raises `Capability violation` (`print`/`print-err` like other `!io` builtins, and `ffi-*` always since no sandbox holds `ffi`).
- **No escape primitives & `!try` nesting boundaries**:
  - [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) is **nestable outside sandboxes** (active mode `TC+320 == 3` saves/restores the unwind frame) and **strictly forbidden inside [`xa-jit-sandbox`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4)** (`"xa-try is not available inside a sandbox"`).
  - [`xa-jit-call`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4), [`xa-jit-sandbox`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4), and [`xa-jit-sandbox-isolated`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4) remain non-nestable inside both sandboxes and `xa-try` (a sandbox can never be granted the `jit` capability).
- **Macro expansion sandbox**: Compile-time `defmacro` expansion runs natively inside `xa-jit-sandbox` with `--caps none` (depth 256, 200,000 expansions, `5e7` base steps + bounded call-site bonus, `2e8`-`1e9` compilation step pool, 64 MiB batch allocation; see [Language Guide](language-guide.md)).

### Tier 2: OS-Isolated Subprocess Sandbox (`xa-jit-sandbox-isolated` / `--safe-jit`)

For high-risk untrusted code, Tier 2 wraps Tier 1 execution inside an OS-isolated child process:

- **Linux `fork` + `RLIMIT_*`**: Isolates address space and kernel resource limits from the host process.
- **Strict 35-instruction `seccomp-bpf` filter**: Installed before running guest code and verified by the **Live `seccomp-bpf` Bytecode Parity Gate** against **[Lean 4 Invariant 9](../bench/verify/alien_security_invariants.lean#L2425)** (`make verify`).
- **Wall-clock deadline (`timeout-ms`)**: Hard wall-clock timeout (CLI `--timeout-ms`, default `5000` ms) with `--caps none`.
- **`--no-typecheck` compatibility**: `--jit-aln --safe-jit --no-typecheck` propagates `--no-typecheck` to the Tier 2 `fork` + `RLIMIT_*` + `seccomp-bpf` worker to skip offline static typechecking without weakening any isolation boundary or runtime guard.

---

## 7. Authenticated Loopback TCP Actor Transport (`node-listen` / `node-connect`)

Alien's distributed actor primitives ([`node-listen`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`node-connect`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`make-pid`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`send`](api-reference.md#os-thread-actors--distributed-tcp-nodes)) authenticate every TCP connection before parsing any frame or allocating message memory.

### Loopback-Only Default & Mandatory Cookie

- **Bind address**: `node-listen` binds **`127.0.0.1` only** by default. Listening on any other IPv4 interface requires explicit opt-in via environment variable **`ALIEN_NODE_BIND=<dotted-quad>`** (e.g. `0.0.0.0`; an invalid dotted-quad raises a `LispError`).
- **Mandatory shared secret (`ALIEN_NODE_COOKIE`)**: Both `node-listen` and `node-connect` require `ALIEN_NODE_COOKIE` (a random secret of **16..256 bytes**). If missing or outside `16..256` bytes, both raise `LispError: node-listen/node-connect require env ALIEN_NODE_COOKIE ...`.
- **The cookie never crosses the wire.**
- **Reserved node ids and node `0` on the wire**:
  - A pid minted before `node-listen` carries node `0`; remote frames substitute the sending node's id so replies route back (a node-0 pid from a sender without a node id decodes as unroutable node `4294967295`, never as a local actor).
  - On stock and `--acr` runtimes alike, node `0` stays a local alias after `node-listen`, and `node-listen`/`node-connect` reject reserved ids `0` and `4294967295` (`use 1..4294967294`; see [ACR](acr.md#bounded-dirty-io-pool--dedicated-epoll-reactor)).

```bash
export ALIEN_NODE_COOKIE="$(head -c 24 /dev/urandom | od -An -tx1 | tr -d ' \n')"
```

### Mutual HMAC-SHA256 Challenge-Response Protocol

SHA-256 and HMAC-SHA256 are implemented directly in runtime IR, verified against FIPS 180-4 and RFC 4231 test vectors (and exposed as pure builtins [`sha256`](api-reference.md#6-cryptography-13) / [`hmac-sha256`](api-reference.md#6-cryptography-13)). Every TCP connection executes:

1. **Listener -> Connector**: `"ALNODE02" | Ns`, where `Ns` is 32 random bytes from `getrandom`.
2. **Connector -> Listener**: `Nc | HMAC(cookie, "ALNODE-C" | Ns | Nc)` (`Nc` = 32 random bytes).
3. **Listener check**: Verifies the client MAC in **constant time** (`ct_eq`). Only on success does it reply with `HMAC(cookie, "ALNODE-S" | Nc | Ns)`.
4. **Connector check**: Verifies the server MAC in **constant time** **before sending anything else**.

- **Zero pre-auth parsing/allocation**: No wire frame is parsed and no message memory is allocated before the listener's MAC check succeeds.
- **Handshake timeout**: Every handshake read is bounded by a **5 s** `SO_RCVTIMEO` on both sides.

### Connection Budgets, Flood Eviction & Memory Back-Pressure

- **Pre-auth handshake slots:**
  - **Value:** **32**
  - **Enforcement & Behavior:** Under >32 concurrent unauthenticated handshakes, evicts one pre-auth slot round-robin (**never** evicts an authenticated peer). Under flood, ~7.5% of legitimate connects may be evicted; `node-connect` raises a `LispError` naming the cause and callers should retry.
- **Authenticated connections:**
  - **Value:** **128**
  - **Enforcement & Behavior:** Refuses before greeting when possible, otherwise returns a short rejection after client MAC; connector reports `listener at capacity`.
- **Per-connection pending queue cap:**
  - **Value:** **16 MiB**
  - **Enforcement & Behavior:** Counts bytes of TCP-delivered messages queued in mailboxes (each small message costs its 4 KiB node size). A connection with nothing outstanding always receives its next frame.
- **Process-wide pending queue cap:**
  - **Value:** **256 MiB** (+ **32 MiB** exemption pool = **288 MiB** hard total)
  - **Enforcement & Behavior:** Admits quiet peers holding `<= 256 KiB`, bounding both live and orphaned (closed) connections (2,000-6,000 queueing connections plateau at `~288 MiB` RSS).
- **Flow-control polling & stall disconnect:**
  - **Value:** **`1..50 ms`** backoff / **`30 s`** stall
  - **Enforcement & Behavior:** Once capped, the connection reader stops reading its socket (applying TCP
    flow control) and polls with backoff `1 ms -> 50 ms` (which also detects dead peers). If target actors
    consume nothing for **30 s**, the peer is disconnected. Local `send` stays unbounded. Under `--acr` the
    node reader never stalls or disconnects for this: a frame that does not fit the budget (or targets a
    full, dead, or stale actor) is drained through a 4 KiB scratch buffer and dropped, with a fair share for
    shallow-queue actors under pressure (see [ACR lifecycle guarantees](acr.md)).
- **Wire decoding & quotas:**
  - **Value:** **61-bit fixnum** / **8 MiB** symbols / **256** depth / **16 MiB** frame
  - **Enforcement & Behavior:** Rejects int tags outside 61-bit fixnum range as malformed; enforces `SO_RCVTIMEO`, AST depth `<= 256`, frames `<= 16 MiB`, and an **8 MiB** remote-symbol interning quota. Packed `f32`/`i32`/`u8-vec` use wire tags `16..18`; futures and closures are rejected on remote TCP messages on every backend.

### Post-Handshake Security & Remote Code Shipping

Before copying the distributed JIT pattern in [`examples/remote_jit_tcp.aln`](../examples/remote_jit_tcp.aln), observe four hard security rules:

1. **No post-handshake encryption or MAC**: Frames *after* the initial challenge-response are **neither encrypted nor MACed**, so an on-path network attacker can read or hijack the stream. Keep TCP actors on **loopback (`127.0.0.1`)** or wrap cross-host traffic in **SSH or WireGuard**.
2. **No port channel binding**: On multi-user hosts, a local user who pre-squats a predictable port could relay an authenticated conversation. Random ports from `/dev/urandom` reduce pre-squatting risk; loopback/tunnel isolation is the real defense.
3. **Never feed remote code to [`xa-jit-call`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4)**:
   - Even an authenticated peer's code is untrusted: run remote ASTs inside **[`(xa-jit-sandbox ...)`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4)** with capabilities **`"none"`** and strict `max-bytes` / `max-steps` limits.
   - **Never grant `"net"`** to sandboxed remote code (otherwise [`node-connect`](api-reference.md#os-thread-actors--distributed-tcp-nodes) turns the host into an HMAC oracle for any dialed peer).
4. **Validate message shapes before execution**: Always validate incoming message structure, AST node count, nesting depth, and string lengths before dispatching (see [`valid-req-fields-p`](../examples/remote_jit_tcp.aln#L100) in [`examples/remote_jit_tcp.aln`](../examples/remote_jit_tcp.aln)), dropping malformed messages instead of crashing.
