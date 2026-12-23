# Wave-T15 Design: Multi-Parameter Traits, Associated Types and Typed Structural Records

Status: **Shipped / Archived Historical Design Record** (fully implemented on `main`; extended by [Wave-T18](wave-t18-design.md) for record patterns, effect-polymorphic traits, and `dyn` existentials; see live language docs in [`docs/language-guide.md`](../../language-guide.md)).

Scope: Feature A (multi-parameter traits and associated types) and Feature B (typed structural record maps), Stage-0 module plan, per-tool parity, test plan, and Wave-T16 porting targets.

## Table of Contents

- [0. Decision Summary](#0-decision-summary)
- [1. Ground Truth: What Exists Today](#1-ground-truth-what-exists-today)
- [2. Feature A1: Multi-Parameter Traits](#2-feature-a1-multi-parameter-traits)
- [3. Feature A2: Associated Types](#3-feature-a2-associated-types)
- [4. Feature B: Typed Structural Record Maps](#4-feature-b-typed-structural-record-maps)
- [5. Pipeline Placement](#5-pipeline-placement)
- [6. Toolchain Parity (14 Tools and Stage-0)](#6-toolchain-parity-14-tools-and-stage-0)
- [7. Module and Zero-Ratchet Implementation Plan](#7-module-and-zero-ratchet-implementation-plan)
- [8. Test and Verification Plan](#8-test-and-verification-plan)
- [9. Wave-T16 Porting Targets](#9-wave-t16-porting-targets)
- [10. Documentation Updates](#10-documentation-updates)
- [11. Non-Goals, Risks and Rejected Alternatives](#11-non-goals-risks-and-rejected-alternatives)
- [12. Round-1 Findings Resolution Map](#12-round-1-findings-resolution-map)

---

## 0. Decision Summary

- **Feature A1 (Multi-parameter traits):** `(trait (Convert a b) ...)`, non-empty `:where` clauses in generic headers, concrete & parameterized impls, overlap/coherence checking locally and manifest-wide in `alien-link`, bidirectional expected-type resolution for return-only parameters, zero runtime overhead (fully monomorphized in Pass A/B).
- **Feature A2 (Associated types):** `(:type Elem)` / `(:type Elem Show ...)` in traits, `(:type Elem T)` bindings in impls, projection syntax `(Elem c)` sharing the trait member namespace, equality constraints `(= (Elem c) i64)`, and header ambiguity rejection.
- **Feature B (Typed structural records):** `(record (:host str) (:port Port) (:timeout :opt i64))` with closed default, `&open` / `&open r` row polymorphism (with lacks sets), distinct rigid annotated vs growable literal inference, persistent 32-way HAMT `map` representation (`0` new runtime tags), `(!record ...)` FBIP support over `!map`, and `(rec "<canon>")` runtime guards at gradual boundaries.

---

## 1. Ground Truth: What Exists Today

Checked against `main` at `86b6ec7ef` across `src/xa_comp_traits.aln` (Pass A), `src/xa_comp_traits_mono.aln` (Pass B), gradual type languages, and HAMT map representation (`subtag 168`).

---

## 2. Feature A1: Multi-Parameter Traits

Supports `N >= 1` distinct type parameters (preserving `N = 1` byte-identically), `:where` constraints, parameterized impls with anchored variables, local + `alien-link` manifest-wide non-overlap coherence, bidirectional expected-type propagation in Pass B, canonical monomorphization keys, and exact compile-error diagnostics.

---

## 3. Feature A2: Associated Types

Declares `(:type Name Bounds...)` inside traits and binds `(:type Name Type)` in impls; normalizes projections `(Name T...)` during Pass B and equality constraints `(= (Elem c) T)`, serializes bindings in XIF1, and composes cleanly with Wave-T14 symbol folding.

---

## 4. Feature B: Typed Structural Record Maps

Defines `(record ...)` and `(!record ...)` over persistent HAMT `map`s (encoding `("g" " rec:<shape>" (T1 ... Tn ROW MODE))` plus `"ruv"` row variables with lacks sets).
Distinguishes optional keys `(:k :opt T)` from nullable keys `(:k (? T))`, enforces rigid declared records vs growable literal records, and supports `rt_fbip_map_put` on `!record`.
Emits first-class `(rec "<canon>")` runtime entry/return guards (preserving direct self/same-descriptor tail calls and `--no-typecheck` / `--sandbox` / `-O1` / `-O2` / `GC64K` / AArch64 parity).

---

## 5. Pipeline Placement

Runs multi-parameter and associated-type resolution inside trait Pass A/B before typechecking, and record typing/guard lowering inside the typechecker and H2L guard emitter.

---

## 6. Toolchain Parity (14 Tools and Stage-0)

Achieved full parity across all 14 native tools (`alien-fmt`, `alien-eval`, `alien-air-eval`, `alien-render`, `alien-verify`, `alien-lean`, `alien-link`, etc.) and `tools/bootstrap/stage0_vm.c`, including `xa_lean_prelude.aln` record helpers (`aMapHasB`) and XAO record descriptors.

---

## 7. Module and Zero-Ratchet Implementation Plan

Added four Stage-0 compliant compiler modules (`xa_comp_traits_mp`, `xa_comp_traits_at`, `xa_comp_rec`, `xa_comp_rec_ty`), raising `COMPILER_MODULES` from 159 to 163 with zero `tools/size_ratchet.sexp` waivers.

---

## 8. Test and Verification Plan

Verified via `tests/regress/` `COMPILE-ERROR` and runtime suites, `xaf-run-wave-t15-self-tests`, `Stage-2 == Stage-3`, `-O1 == -O2 == GC64K`, and Lean 4 extraction tests.

---

## 9. Wave-T16 Porting Targets

Tracked follow-on adoption of multi-parameter traits, associated types, and typed records across `lib/` and `examples/`.

---

## 10. Documentation Updates

Updated [`docs/language-guide.md`](../../language-guide.md) and [`docs/api-reference.md`](../../api-reference.md).

---

## 11. Non-Goals, Risks and Rejected Alternatives

First-class `(dyn Trait)` existentials (subsequently implemented in [`wave-t18-design.md`](wave-t18-design.md)), records as impl targets, and FBIP `del` remained out of scope in Wave-T15.

---

## 12. Round-1 Findings Resolution Map

Archived: all review resolutions were folded into the shipped implementation on `main`.
