# AIR: The Alien Intermediate Representation

AIR is the IR at the center of the Alien compiler. Every program, and the runtime it links against, is
lowered through AIR across **10 targets** spanning three architectures: x86-64 (`x86-64-linux`,
`x86-64-linux-android`, `x86-64-pc-windows-msvc`), AArch64 (`aarch64-linux`, `aarch64-apple-darwin`,
`aarch64-apple-ios`, `aarch64-apple-ios-sim`, `aarch64-linux-android`), and WebAssembly
(`wasm32-unknown-unknown`, `wasm32-wasi`), emitting static zero-libc Linux ELF64 executables by default as
well as relocatable ELF64, Mach-O 64, and COFF64 objects or final `.wasm` modules
([Multi-Target Guide](multi-target.md)). AIR is built around Alien's semantics (immutable values, purity by
default, tagged words, a precise copying GC, guaranteed tail calls, actors), so the optimizer, register
allocator, runtime and GC protocol are shared, and each architecture supplies a compact backend kit.

This page specifies the IR: the pipeline around it, the value model, both IR levels and their operations, the GC and calling-convention contracts every backend implements, and the checks that guard them. For the module layout, optimization tiers and runtime internals, see [Compiler Internals](internals.md).

## Contents

1. [Pipeline](#1-pipeline)
2. [Design Principles](#2-design-principles)
3. [Structure and Text Form](#3-structure-and-text-form)
4. [Value Model](#4-value-model)
5. [Operations](#5-operations)
6. [GC Model](#6-gc-model)
7. [Calls, ABI and Register Allocation](#7-calls-abi-and-register-allocation)
8. [Memory Model and Atomics](#8-memory-model-and-atomics)
9. [The Runtime in Alien-S v2](#9-the-runtime-in-alien-s-v2)
10. [Passes](#10-passes)
11. [Backend Kits](#11-backend-kits)
12. [Verification](#12-verification)
13. [Open Design Questions](#13-open-design-questions)
- [Appendix A: Header Kinds](#appendix-a-header-kinds)
- [Appendix B: Thread Context Slots](#appendix-b-thread-context-slots)

---

## 1. Pipeline

```text
 .aln source
   |  reader (parse-lisp), hygienic defmacro, struct/data/match expansion,
   |  type aliases, gradual typechecker, !T uniqueness, static capabilities,
   |  -O2 AST rewrites                         (source level: src/comp/xa_comp_*.aln)
   v
  AST --lower--> AIR-H --H passes--> AIR-H' --legalize--> AIR-L --L passes--> AIR-L'
                 (xa_air_lower)      (xa_air_opt)         (xa_air_lower)      (xa_air_opt)
                                                            ^
       Alien-S v2 + Typed Alien-S runtime routines ---------+  (src/air/rt/xa_air_rt*.aln)
                                                                      |
                      +-----------------------------------------------+ per target
                      v                                               v
          x86-64 kit (xa_be_x64)                         AArch64 kit (xa_be_a64)
          isel -> MIR with vregs                         isel -> MIR with vregs
          shared hole-aware linear-scan RA (xa_air_ra)   shared RA (xa_air_ra)
          frames, peephole, encode (xa_ir_asm)           frames, far branches, encode
          ELF64 / XAO7 / W^X JIT                         ELF64 / XAO7 / W^X JIT
```

- **Source-level layers stay on the AST.** The Lean 4 extractor (`alien-lean`), the native verifier (`alien-verify`), the proof-carrying E-graph optimizer (`alien-opt`) and the capability/uniqueness checkers reason about source semantics, so nothing below the AST changes what they prove.
- **`-O2` AST rewrites** (CSE, copy propagation, SRA, BCE, inlining and peeling, FBIP ownership tables) run before lowering; see [Internals: Optimization Tiers](internals.md#optimization-tiers--o1-vs--o2).
- **Instrumentation** (`--trace <fn|*>`, `--profile`, `--profile-json`, `--check-contracts`) is applied while lowering. Instrumented builds keep calls as written (no inlining), so every function boundary stays observable. `--profile` reads the cycle counter (`rdtsc` on x86-64, `CNTVCT_EL0` on AArch64).
- **Module-level facts** (function signatures and resolved result arities) are computed once per module before per-function codegen, so parallel workers never depend on each other's output.
- **Deterministic parallel codegen.** On x86-64, modules with at least 64 functions (outside sandbox and
  `--caps` builds) are split into 4 chunks (8 at 160+ functions); each
  [`pmap-vec`](api-reference.md#zero-capability-pure-concurrency) worker lowers, optimizes, selects and
  allocates its slice with a disjoint label range, and chunks merge in a fixed order. AArch64 uses the same
  fused per-chunk pipeline outside sandbox builds (4 workers at 64+ functions, 8 at 160+). Output is
  byte-identical regardless of core count, and the Stage-2 == Stage-3 fixed point holds (compiling the
  compiler with itself twice produces byte-identical outputs, proving deterministic self-hosting).
- **Separate compilation.** `XAO7` objects (with `BTBL` backtrace tables) and the `XSG8`/`XIF1`/`XPL2` caches carry an explicit target-architecture tag, so x86-64 and AArch64 artifacts can never be mixed. Calls into other modules are treated conservatively (`may-safepoint`, `div`, `trap`, `write`).
- **The runtime is AIR too.** Alien-S v2 routines and [Typed Alien-S](alien-s.md) leaves expand to `routine` forms and lower to AIR-L like user code. On x86-64, every reachable routine is linked from the preassembled template shards read by [`src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln`](../src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln) instead of being lowered on each compile; AArch64 lowers the reachable routines during compilation.
- **Opt-in ACR (`--acr`).** The [ACR](acr.md) green-actor runtime adds one AIR-L pass ([`src/acr/xa_acr_pass.aln`](../src/acr/xa_acr_pass.aln)) that rewrites actor builtins and inserts reduction-budget preemption polls, plus a post-RA x86-64 and AArch64 machine-CFG verifier that rejects poll-free loops. Default builds never run it.

---

## 2. Design Principles

1. **Alien is functional, so SSA is free.** User code has no `setq`/`defvar`/`while`: `let` is an SSA value, an `if` join is a block parameter, and a self tail call is a jump to the loop header. Compiler-internal mutable locals (`__xa_setq`/`__xa_while`, produced by expansions such as [`recv-match`](api-reference.md#os-thread-actors--distributed-tcp-nodes)) are threaded through lowering as implicit block parameters, so there is no mem2reg pass. Captured or boxed locals stay heap cells, and non-local exits ([`catch-return`](language-guide.md#conditionals-branching--non-local-return-catch-return)/[`return-val`](language-guide.md#conditionals-branching--non-local-return-catch-return), [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)) are modelled explicitly (§3.3, §5.6).
2. **One IR, two levels.** `H` ops speak Alien semantics ([`cons`](api-reference.md#pairs--lists-15), generic `+`, checked [`car`](api-reference.md#pairs--lists-15)); `L` ops speak portable machine words (`load`, `add.ovf`, `alloc`). Both levels share one data structure, verifier, printer and interpreter.
3. **The data model is part of the IR.** Tags, header word and GC protocol are fixed by this spec, not by a backend (§4).
4. **Nothing implicit.** Traps, effects, safepoints, memory ordering, overflow, shift, division and conversion semantics are explicit and fully defined. No target behaviour leaks (§5.3).
5. **Facts travel with values, pinned to their proofs.** Type, range and uniqueness facts live on SSA values, so guard elision, BCE, unboxing and FBIP are IR passes. A fact can never move above the check that justifies it (§4.2).
6. **Backends are small.** Instruction selection produces target MIR with explicit register constraints; liveness, register allocation, frame layout, spilling and parallel-copy resolution are shared (§7.3).
7. **Stage-0 friendly.** Build-once vectors, persistent side tables, worklists instead of recursion and deterministic iteration order, so the compiler stays cold-bootstrappable through `tools/bootstrap/stage0_vm.c` and Stage-2 == Stage-3 holds.
8. **One Reader.** The text form is plain S-expressions read by the builtin [`parse-lisp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15).

---

## 3. Structure and Text Form

### 3.1 Module, function, block

Given

```lisp
(def sum-list (xs acc)
  (if (null xs) acc (sum-list (cdr xs) (+ acc (car xs)))))
```

<details>
<summary>View in Alien-H (<code>.alh</code>)</summary>

```rust
pub fn `sum-list`(xs, acc) { if null(xs) { acc } else { `sum-list`(cdr(xs), acc + car(xs)) } }
```

</details>

`build/alien --emit-air --file sum.aln` prints the verified AIR-H (excerpt; the module also carries the embedded stdlib):

```lisp
(func sum-list ((xs val) (acc val)) -> (val)
  (attrs (effects read alloc move hp trap div))
  (block entry ((xs val) (acc val))
    (attrs loop-header)
    (= (c0 b1) (h.null? xs))
    (br c0 thn_0 els_1))
  (block thn_0 ()
    (ret acc))
  (block els_1 ()
    (= (v1 val) (h.cdr xs))
    (= (v2 val) (h.car xs))
    (= (v3 val) (h.add acc v2))
    (jump entry v1 v3)))
```

The self tail call is a `jump` back to the entry block. `--emit-air-l` prints the same function after legalization: tag tests become word compares, [`car`](api-reference.md#pairs--lists-15)/`cdr` become tag-folded loads (`[xs+7]`, `[xs+15]`), and generic `+` becomes an inline fixnum fast path with a cold BigInt slow path:

```lisp
(func sum-list ((xs val) (acc val)) -> (val)
  (attrs (effects read write alloc move hp trap div noreturn))
  (block entry ((xs val) (acc val))
    (attrs loop-header)
    (= (l_0 i64) (l.val.bits xs))
    (= (c0 b1) (l.eq l_0 (i 7)))
    (br c0 thn_0 els_1))
  (block thn_0 ()
    (ret acc))
  (block els_1 ()
    (= (l_2 i64) (l.and l_0 (i 7)))
    (= (l_3 b1) (l.eq l_2 (i 1)))
    (br l_3 lb_0 lb_1))
  (block lb_0 ()
    (= (v1 val) (l.load (type val) xs (i 15)))
    (= (v2 val) (l.load (type val) xs (i 7)))
    (= (l_4 i64) (l.val.bits acc))
    (= (l_5 i64) (l.val.bits v2))
    (= (l_6 i64) (l.or l_4 l_5))
    (= (l_7 i64) (l.and l_6 (i 7)))
    (= (l_8 b1) (l.eq l_7 (i 0)))
    (br l_8 lb_5 lb_3))
  (block lb_5 ()
    (= ((l_9 i64) (l_10 b1)) (l.add.ovf l_4 l_5))
    (br l_10 lb_3 lb_2))
  (block lb_2 ()
    (= (l_11 val) (l.fix.word l_9) (attr tag0 t))
    (jump lb_4 l_11))
  (block lb_3 ()
    (attrs cold)
    (= (l_12 val) (call.rt (sym rt_add2) acc v2))
    (jump lb_4 l_12))
  (block lb_4 ((v3 val))
    (jump entry v1 v3))
  (block lb_1 ()
    (attrs cold)
    (trap (sym pair))))
```

- A module holds `data` items and functions. A function is a list of basic blocks; the first is the entry and its parameters are the function parameters.
- Each block has typed parameters (no phi nodes), straight-line instructions and one terminator.
- An instruction is `(= (DST TYPE) (OP ARG...))`, multi-result `(= ((D1 T1) (D2 T2)) (OP ...))`, or `(OP ...)` with no result. Trailing `(facts ...)` and `(attr ...)` clauses annotate the result (for example, `(attr bmask B)` on an AIR-H direct `call` records the callee's verified 60-bit `&` read-only borrow mask so `xa-air-sbf-fn` preserves zero-copy `rt_fbip_strbuf_to_str`, and is stripped during H->L lowering).
- Immediates: `(i 42)`, `(f ...)` (a number, a `#x...` bit pattern, or a special float), `(sym NAME)`, `(data LABEL)`, `(type T)`, `nil`, `t`. Heap constants are code immediates **only** when they live in static or perm memory; otherwise they are loaded from a scanned module root (JIT symbols can move or be swept).
- Block attributes: `cold`, `loop-header`, `handler`.
- An optional `(src ID)` clause maps an instruction back to its source form (errors, optimizer certificates, contracts).

### 3.2 In-memory representation (Stage-0)

- [`vec-set`](api-reference.md#flat-vectors--vec--fixed-arity-tuples-tuple-t1-t2-) copies in [`stage0_vm.c`](../tools/bootstrap/stage0_vm.c) and is in-place natively only under FBIP, so AIR **never updates vectors per instruction**. Each pass builds new instruction vectors once (from lists) and keeps mutable-looking state in persistent side tables (AVL/HAMT).
- Values are dense per-function ids with a side table `id -> (type facts def-site)`.
- Passes are worklist loops; there is no non-tail recursion.
- All iteration is in id/block order, never hash order.

### 3.3 SSA construction

- `let`, `if`, `cond`, `case`, `and`/`or` and self tail calls map directly to values, block parameters and loop jumps.
- **Internal mutable locals** (`__xa_setq`/`__xa_while`) become implicit block parameters threaded through every join and loop header, so AIR needs no mem2reg pass. Captured or boxed locals stay heap cells.
- **Non-local exits:** [`catch-return`](language-guide.md#conditionals-branching--non-local-return-catch-return)/[`return-val`](language-guide.md#conditionals-branching--non-local-return-catch-return) is **dynamically scoped across functions** and forwards multiple values (§5.6). Inside a lexically enclosing catch region (`h.catch.enter` ... `h.catch.exit`), every call and every `h.catch-ret` has an abnormal edge to the region's handler block, and calls in the region are **not** tail calls. An unenclosed `h.catch-ret` (in a helper function) is a `noreturn` terminator that unwinds dynamically through the TC `catch-top` chain. [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) is a `call.rt` that takes a thunk (§5.6).

---

## 4. Value Model

Every target uses the same tagged-word model.

- **0:** fixnum `n<<3` (61-bit)
- **1:** pair
- **2:** string
- **3:** symbol (`t` = interned)
- **4:** closure
- **5:** boxed other (kind)
- **6:** BigInt
- **7:** immediate (`nil` = 7)

- **Heap pointer** = address + tag. Fields use tag-folded displacements: `car = [p+7]`, `cdr = [p+15]`, `header = [v-5]`, `vec[i] = [v+11+8i]`. AIR exposes these as `(l.load T base OFF)` / `(l.loadx ...)` where `base` is a `val`. Backends lower them to native addressing modes:
  - **x86-64** folds them directly into ModRM/SIB (`[p+7]`, `[v-5]`, `[v+11+8i]`).
  - **AArch64**: scaled `ldr` accepts only non-negative multiples of 8, so small tagged offsets (`-256..+255`) use unscaled **`ldur`/`stur`**, offsets above 255 untag first (`sub tmp, v, #tag`) and then use a scaled `ldr`, and indexed `l.loadx` adds the displacement first (`add tmp, v, #11; ldr d, [tmp, i, lsl #3]`). AArch64 atomics take `[Xn]` only (zero offset).
- **Header word** = `size<<8 | kind | flags`, with `kind` a multiple of 8 (Appendix A).
- **Forwarding**: the collector replaces a moving object's header with the new untagged address OR 1. `header & 1 != 0` means forwarded.
- **Generations and freezing by address range**: nursery, old, perm (frozen constants, symbols) and static data are told apart by address.
- **Shared transfer leaves**: bit 2 marks a nonmoving string or packed vector outside the GC heap.
  It never appears on nursery or old-generation objects; copying a packed value into the heap must clear the
  flag. Its mapping starts 16 bytes before the object, with its length and an atomic reference count.
  The transfer image holds one reference per distinct leaf; receivers register their own holds before
  dropping the image. Major GC marks live holds and releases the others. These leaves can never be reused in
  place by FBIP. Capped receivers instead copy them into their own heap so they remain charged to the cap.
- A word is **GC-safe** if its tag is 0 or 7, or it is a valid tagged pointer, or it points outside every heap ([`rt_gc_copy`](../src/air/rt/xa_air_rt_core.aln#L326) and [`rt_rem_slot`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L252) both skip tags 0 and 7).

### 4.1 Representation types

- **`val`:** tagged word, GC-traced
- **`i64` `i32` `i16` `i8`:** raw integers
- **`f64` `f32`:** raw floats
- **`ptr`:** raw address, untraced
- **`b1`:** condition
- **`(vec T N)`:** SIMD vector of `N` lanes of `T` (`i8`..`i64`, `f32`, `f64`)

- `val` is the only traced type and is always GC-safe.
- `ptr` covers interior or derived pointers, mmap memory, stack addresses and code. **Rule P1:** a `ptr` derived from a `val` (or from `l.alloc`) must not be live across a safepoint (§6.1). The verifier enforces it, also through memory: only privileged modules may load or store a `ptr`-typed word, and there a `ptr` stored before a safepoint and reloaded after it counts as live across it.
- Raw values are never stored where the GC scans (GC slots, root registers, scanned TC areas).
- `b1` is produced by compares and consumed by `br`, `l.select` and `l.zext`; backends fuse compare and branch.
- `i8`/`i16`/`i32` appear at loads and stores and in a few 32-bit ops (`l.rotr32`, `l.bswap` for SHA-256); general arithmetic is on `i64`.

### 4.2 Facts

- **`(kind K)` `(tag T)`:**
  - **Dyn-checkable:** yes
  - **Used by:** guard elision
- **`fix`:**
  - **Dyn-checkable:** yes
  - **Used by:** inline fixnum ops
- **`(range LO HI)`:**
  - **Dyn-checkable:** yes
  - **Used by:** BCE, overflow
- **`(len-of V)`:**
  - **Dyn-checkable:** yes
  - **Used by:** BCE
- **`(len-is K)`:**
  - **Dyn-checkable:** no
  - **Used by:** BCE (an exact element count, imported on `def-` parameters)
- **`(len-class ID)`:**
  - **Dyn-checkable:** no
  - **Used by:** BCE (block parameters sharing `ID` are equally long, imported on `def-` parameters)
- **`(len-lin K (C peer) ...)`:**
  - **Dyn-checkable:** no
  - **Used by:** certified linear length relations (`len(p) = K + sum C*len(peer)`, `1 <= C <= 65536`) for verified twin guard elision
- **`shape`:**
  - **Dyn-checkable:** no
  - **Used by:** certified struct and vector shape facts for verified twin guard elision
- **`nonzero`:**
  - **Dyn-checkable:** yes
  - **Used by:** division check
- **`immutable`:**
  - **Dyn-checkable:** no
  - **Used by:** load CSE
- **`unique`:**
  - **Dyn-checkable:** no
  - **Used by:** FBIP reuse
- **`young`:**
  - **Dyn-checkable:** no
  - **Used by:** barrier skip
- **`noescape`:**
  - **Dyn-checkable:** no
  - **Used by:** SRA

Rules:

- **Pinned refinement.** Flow-sensitive facts are introduced only by `(= x1 (h.refine x F))` placed at the start of the successor block of the justifying check edge. `h.refine` is **pinned**: no pass may move it out of that block. Every op whose safety depends on the fact takes `x1` (not `x`) as operand, so data dependence keeps it below the check. A fact-dependent op may be hoisted only together with a hoistable copy of its check.
- **`young`** means "allocated in this function by a constant-size `l.alloc` of at most `YOUNG_MAX` (32 KiB,
  half the 64 KiB minimum nursery; the runtime asserts `nursery-size >= 65536` on every thread kind: main,
  actor and pool scratch heaps), with no safepoint and no arena boundary since". Coalescing keeps the merged
  size at or below `YOUNG_MAX` or drops `young`. Every safepoint and arena enter/exit kills it (a minor GC
  promotes all survivors; large allocations go to the old generation). The verifier recomputes it;
  it is never imported.
- **`unique`** (from `!T` and the AST linear-ownership tables) permits *attempting* reuse only. The runtime checks the current nursery range above the arena floor, or, for packed vector sets outside arenas and sandboxes, the current heap's allocated old range. It falls back to a copy otherwise. The fact is never granted to constants, static or perm objects.
- **`immutable`** makes field loads (`l.load.imm`) CSE-able across ordinary writes (§5.5). Because Alien values are immutable except at FBIP reuse, AIR needs no alias analysis to keep this sound: **every** reuse op and **every** call passing a `!T` argument is a hard scheduling barrier for all `l.load.imm`. Objects allocated from `h.const` or perm memory are always `immutable`.
- **Certified `len-lin` / `shape` facts and verified twins.** A `len-lin` or `shape` parameter fact is an
  untrusted claim until certified at the end of AIR-H by
  [`xa-air-wproof-certify-fns`](../src/air/xa_air_lower_tvec.aln) (before any parallel chunk split).
  Only kill-free constructors (`*-vec-make`, `h.vec.new`, tagged struct allocation), dominating guard
  success edges (`h.num.eq` linear relations or struct guards), or forwarded twin entry facts count as
  evidence (`h.refine`, source types, and parsed facts are never evidence). Guard elision happens only
  inside a cloned verified twin `__air_u_<name>` (same representations, entered solely from certified
  `(wproof ...)` direct call sites), while `<name>` retains every check.
  [`xa-air-wproof-l-check`](../src/air/xa_air_lower_tvec.aln) re-derives every clause on final AIR-L and
  demotes any weakened call site back to `<name>`.
- Every fact producer is justified by a dominating check, a type rule or an imported AST proof, and is a review target.

---

## 5. Operations

The authoritative table is `xa-air-op-info` in `src/air/xa_air.aln` (level, arity, effect mask and flags for every op).

### 5.1 AIR-H (Alien semantics)

Constants, checks and predicates:

- **`h.const`:** literal or quoted data
- **`h.is K x`:** tag/kind test, returns `b1`
- **`h.null?`:** `nil` test
- **`h.check K x`:** returns `x` refined, or traps
- **`h.refine x F`:** pinned fact (§4.2)

Numbers:

- **`h.add` `h.sub` `h.mul`:** generic, BigInt promotion
- **`h.div` `h.mod`:** floored, trap `div0`
- **`h.fx.add/sub/mul/div/mod`:** fixnum, wraps at 61 bits
- **`h.fx.and/or/xor`:** fixnum bitwise
- **`h.fx.shl/shr`:** count mod 64
- **`h.fx.eq/lt/le/gt/ge`:** fixnum compare
- **`h.lt` `h.le` `h.gt` `h.ge` `h.num.eq`:** numeric compare
- **`h.eq` `h.ne`:** identity
- **`h.f64.box` `h.f64.unbox`:** representation change

Data (each has a defined trap set):

- **`h.cons` `h.car` `h.cdr`:** checked pair access
- **`h.vec.new/ref/len`:** bounds-checked
- **`h.vec.set`:** copy
- **`h.str.len/byte/cat`:** byte strings
- **`h.map.get` `h.map.put`:** HAMT (inline root probe)
- **`h.struct.new/get`:** including raw `f64`/`i64` fields; a `(dyn Trait)` pack is an ordinary plain vector and its method thunks ordinary function entries (no new kind)
- **`h.clo.new`:** closure plus captures
- **`h.equal`:** structural equality
- **`h.arena.enter` `h.arena.exit`:** [`with-arena`](language-guide.md#scoped-pure-bump-arenas-with-arena) region (§6.1)

Reuse ops `h.vec.set.reuse`, `h.map.put.reuse` and `h.rev.reuse` (FBIP reverse) **consume** their input: the verifier rejects any use of the input value after the op, and the op has a `write` effect on that object.

Calls and control (H and L share these):

- **`call F args`:** multi-result
- **`call.u F args`:** unchecked entry (§7.2)
- **`call.clo c args`:** closure call
- **`call.rt R args`:** runtime ABI call (§7.4)
- **`call.ext (sym S) (i N) args`:** privileged external C-ABI call (`N` = fixed arg count for variadics, `0` = non-variadic); raw scalar operands/return only (never `val`), `may-safepoint`, flushes `hp`/`hl`, chains FP-segment, clobbers caller-saved + root regs
- **`call.ext.raw (sym S) (i N) args`:** privileged host-ABI raw C call (`nogc`); emits a plain C call without touching TC, `gs:`/`x28`, `hp`/`hl`, or FP-segment (used inside `--lib` lifecycle routines running on host TLS)
- **`tailcall` `tailcall.u` `tailcall.clo` `tailcall.rt`:** guaranteed, terminators
- **`h.mv.call`:** dynamic-arity values
- **`h.catch.enter` `h.catch.exit` `h.catch-ret`:** [`catch-return`](language-guide.md#conditionals-branching--non-local-return-catch-return) region (§5.6)
- **`h.case`:** dense/symbol switch
- **`h.fuel`:** sandbox fuel tick

Everything else (actors, [`par-let`](api-reference.md#zero-capability-pure-concurrency), [`pmap`](api-reference.md#os-thread-actors--distributed-tcp-nodes), [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), I/O, [`sha256`](api-reference.md#6-cryptography-13)) is a `call.rt` to a runtime routine with an ABI descriptor (§7.4) and an effect mask.

#### `par-let` Read-Only Borrow Runtime Contract (Invariants I1 to I7)

Read-only borrows of outer `!T` owners and `&T` parameters inside pure `par-let` rely on the following runtime invariants of the stock `rt_b_par_run` pool path ([`src/air/rt/xa_air_rt_w2_par_pool.aln`](../src/air/rt/xa_air_rt_w2_par_pool.aln)) and FBIP routines (`src/xa_air_rt_w1_sys.aln`):

- **I1 (Caller-heap quiescence)**: From `rt_w2p_pool_enter_steal` to `rt_w2p_pool_exit_steal`, the caller allocates only on its steal scratch heap and runs no GC of its own heap; workers allocate and collect only on their own scratch heaps, leaving pointers into the caller's heap untouched.
- **I2 (Join completeness)**: Every task finishes, and on nested L1 jobs every helper leaves (`rt_pool_l0_done` low 30 bits against its high-32-bit published `nw` snapshot; per-slot `done` at `slot+320` and `helpers` at `slot+384` under the `rt_pool_l1_job` active-slot bitmask), before `exit_steal` returns.
- **I3 (Happens-before)**: `store-rel` / `load-acq` on the job and done words order every caller write before worker reads and every worker read before the caller's post-join writes.
- **I4 (No copy, freeze, or pin of inputs)**: Thunks are passed by pointer (`kind 1`) and only outputs are packed; `rt_w2p_enter_multicore` promotes symbols and JIT constants only and updates roots if its one-time major GC promotes a young borrowed `!T`.
- **I5 (FBIP after the join)**: Every `rt_fbip_*` routine re-checks the object's heap region after the join (nursery/arena in place; non-permanent old space outside arenas in place with the generational write barrier; otherwise copy).
- **I6 (Sequential path)**: Single-branch, sandbox, and JIT fallbacks execute on the caller's heap where GC updates both caller bindings and closure-environment roots.
- **I7 (No reordering across the join)**: `rt_b_par_run` carries `read write alloc` effects, preventing AIR passes from hoisting or sinking container reads/writes across the join.

Nested L1 pool state and ownership protocol:

- **`TC+70000` (`wid`)**: Worker slot index: `0` for the main thread or a spawned actor, `1..15` for pool workers.
- **`TC+70008` (`j0_n`)**: Active outer L0 task count (`> 0` while executing an L0 task, `0` when idle or inside a future, `-1` while a helper executes a stolen L1 task so depth-2 `par-let` stays serial). Lockless `rt_w2p_pool_grow` on the L1 path is permitted only when `TC+70008 > 0` (the enclosing L0 job strictly pins `rt_pool_l0_gen`); when `TC+70008 == 0`, growth acquires `rt_pool_l0_lock` via CAS and skips growth on contention.
- **`save_buf+2992`**: Active L1 slot pointer owned by the current steal frame so `rt_w2p_actor_catch` drains only its own L1 slot on unwind.
- **`rt_pool_l1_inline_job` (8 B)**: Pointer lazily initialized via page-aligned `mmap(0, 8192, ...)` + CAS to 16 x 512 B cache-line-isolated slots (`64 B` header + `16` in + `16` out + `done@320` + `helpers@384` + `active@448`), freed and zeroed in `rt_lib_stop_pool`.
- **`rt_pool_l1_scratch` (8 B)**: `rt_pool_l0_lock`-owned L1 scratch heap used when `is_nest != 0` and `wid == 0`, freed alongside `rt_pool_l0_scratch` in `rt_lib_stop_pool`. Workers (`wid 1..15`) keep their persistent `TC+69640` scratch heap.
- **`rt_pool_l1_rsv` (8 B)**: Reserved zero slot keeping `rt_listen_fd` at `rt_semi_size + 336` for `--gc-size` ELF patching.
- **Slot-0 `rt_pool_l0_lock` invariant**: Only the main thread or a spawned actor holding `rt_pool_l0_lock` enters L1 with `wid == 0` (`non-main == 2`, `sb_cur != 0`, `sb_cur[2376] == 0`), so slot 0 and `rt_pool_l1_scratch` are exclusively owned.
- **L1 lifecycle**: Before committing to L1, `rt_b_par_run` lazily allocates `rt_pool_l1_inline_job` and reserves the L1 scratch slot, falling back to serial execution on allocation failure. It publishes `done@320 = 0`, `active@448 = j1`, sets bit `wid` in `rt_pool_l1_job` via `xbor`, and clears bit `wid` via `xband` as soon as `idx >= n` (and idempotently on retire before clearing `active@448` and draining `helpers@384`). Helpers prefilter on `active@448 != 0`, increment `helpers@384`, and revalidate `active@448 == j1` before reading `n` (`j1+8`) or `next` (`j1+16`).

Under `--acr`, `par-let` lowers to the same `rt_b_par_run` call, which the ACR pass renames to `rt_acr_par_run` ([`src/acr/xa_acr_par.aln`](../src/acr/xa_acr_par.aln)) after the AIR optimizations ran on it, so I7 still holds. Branches 2 to n run as green-actor futures and branch 1 runs inline on the caller's heap, under these invariants instead of I1 to I4:

- **A1 (Private deep copies)**: `rt_acr_future` copies each spawned thunk's capture graph before branch 1
  starts (`rt_acr_copy_capture` into one pooled block, else the memoized graph copy `rt_w2p_copy_capture`).
  Every object in the caller's nursery `[nursery-start, hp)`, which holds every open `with-arena` frame, or
  old space `[old-start, old-bump)`, which holds `rt_w2s_alloc_old_large` blocks and a green actor's own
  capture block, is copied with all its pointer fields (the GC's subtag rules; `strbuf` and packed vectors
  are pointer-free and copied whole). Only permanent data, refcounted shared binaries (registered with the
  child) and futures (marked shared) are referenced in place, and a mutable cell is refused
  (`Task value holds a mutable cell`). A collection, arena reset or unwind on the caller therefore never
  reaches a running branch, and dynamically nested `par-let` copies from the branch's own heap the same way.
- **A2 (Read-only source)**: The copy writes nothing into the caller's objects except a pending future's shared flag, so a borrowed `!T` keeps its region and `rt_fbip_*` (I5) updates it in place after the join.
- **A3 (Unwind safety)**: When branch 1 raises, the error propagates without forcing branches 2 to n; they finish on their copies and their refcounted future cells are released by the workers and the GC. A later branch's error is raised by its `force` in branch order, as in stock.
- **A4 (Soft OOM)**: When the copy space or a shared-binary or future registration table cannot be mapped (the copy routines return -3), `rt_acr_par_spawn_green` releases the child's registrations, reports a soft failure and the branch becomes a lazy future evaluated on the caller's heap at the join, with the same result.

### 5.2 AIR-L (portable machine)

Integer (all on `i64` unless typed):

- **`l.add` `l.sub` `l.mul`:** wrapping
- **`l.add.ovf` `l.sub.ovf` `l.mul.ovf`:** `(res b1)` overflow pair
- **`l.add.c` `l.sub.c`:** unsigned carry
- **`l.and` `l.or` `l.xor` `l.not` `l.neg`:** n/a
- **`l.shl` `l.shr` `l.sar`:** count mod 64
- **`l.sdiv` `l.udiv` `l.srem` `l.urem`:** §5.3
- **`l.mulh` `l.umulh`:** high half
- **`l.eq` `l.ne` `l.lt` `l.le` `l.gt` `l.ge`:** signed
- **`l.ult` `l.ule` `l.ugt` `l.uge`:** unsigned
- **`l.select c a b`:** branchless
- **`l.zext` `l.sext` `l.trunc`:** width change

Words, pointers and tags:

- **`l.val.bits` `l.val.from.i64`:** `val` ↔ raw word
- **`l.fix.word`:** raw `i64` → fixnum `val`
- **`l.tag p T`:** `ptr` → `val`
- **`l.addr v`:** `val` → `ptr` (P1)
- **`l.ptr.add` `l.ptr.to.i64` `l.i64.to.ptr`:** raw pointer math (privileged)
- **`l.sym.addr`:** address of a runtime symbol (privileged)
- **`l.clo.self`:** current closure

Memory:

- **`l.load T b OFF`:** `b` is `val` or `ptr`
- **`l.load.imm T b OFF`:** immutable field
- **`l.load.vol T b OFF`:** volatile read; never merged, discarded, or hoisted
- **`l.store.vol T b OFF v`:** volatile write; never merged, discarded, or hoisted (used by [Typed Alien-S](alien-s.md#checked-mmio-and-hardware-fences) 8/16/32/64-bit checked MMIO `mmio-load-u8`, `mmio-load-u16`, `mmio-load-u32`, `mmio-load-u64`, `mmio-put-u8!`, `mmio-put-u16!`, `mmio-put-u32!`, and `mmio-put-u64!`, with natural-alignment checks for 16/32/64-bit accesses)
- **`l.store T b OFF v`:** plain store
- **`l.loadx` `l.storex`:** `b + i*scale`
- **`l.store.wb o OFF v`:** barrier store (§6.4)
- **`l.alloc N HDR`:** bump plus header (§6.3)
- **`l.alloc.fill N HDR v`:** pre-filled allocation
- **`l.alloca`:** raw frame bytes (privileged)
- **`l.memcpy` `l.memset`:** n/a
- **`l.tc.load` `l.tc.store`:** thread-context slot (Appendix B)
- **`l.hp.get/set` `l.hl.get/set` `l.fp.get`:** pinned registers (privileged)

Atomics (Section 8): `l.load.acq`, `l.load.sc`, `l.store.rel`, `l.store.sc`, `l.cas`, `l.xchg`, `l.xadd`,
`l.xbor`, `l.xband` (each with an ordering: `rlx`, `acq`, `rel`, `acqrel`, `sc`; `l.xbor` and `l.xband` are
strictly restricted to `(type i32)` or `(type i64)`, carry effect mask `read|write|sync`, and require an
explicit valid `(ord ...)` clause), `l.fence`, `l.spin-hint`. `l.fence` also accepts `io-acq`, `io-rel`, and
`io-seq` for the native hardware barriers documented in
[Typed Alien-S](alien-s.md#checked-mmio-and-hardware-fences).

Floats: `l.fadd`, `l.fsub`, `l.fmul`, `l.fdiv`, `l.fsqrt`, `l.fneg`, `l.fabs`, `l.ffloor`, `l.fceil`, `l.ftrunc`, `l.fma`, `l.fmsub`, `l.fmin`, `l.fmax`, `l.fcmp`, `l.cvt.i64.f64`, `l.cvt.f64.i64`, `l.cvt.f32.f64`, `l.cvt.f64.f32`, `l.f16.widen` (low 16 bits of `i64` to `f32`), `l.f16.narrow` (`f32` to `i64` in `0..65535`), `l.bitcast`.

Bits and CPU: `l.popcnt`, `l.clz`, `l.ctz`, `l.bswap`, `l.rotr32`, `l.cycles`, `l.cpu.has FEATURE`, `l.icache.flush`, `l.sys NAME args`, and privileged `l.isa` (`(attr isa KIND)` with optional `(attr sysreg NAME)`, all `i64` operands and destinations, validated fail-closed by [`xa-air-v-check-isa-inst`](../src/air/xa_air.aln)):
- **x86-64 `l.isa` kinds:** port I/O (`x64-in8`, `x64-in16`, `x64-in32`, `x64-out8`, `x64-out16`, `x64-out32`), MSRs (`x64-rdmsr`, `x64-wrmsr`), `x64-cpuid`, `x64-rdtsc`, hardware entropy (`x64-rdrand`, `x64-rdseed`), and `x64-hlt`.
- **AArch64 `l.isa` kinds:** allowlisted system registers (`a64-mrs` / `a64-msr` checked against
  [`xa-air-a64-sysreg-info`](../src/air/xa_air.aln) read/write permissions covering timers
  `CNTVCT_EL0`/`CNTFRQ_EL0`/`CNTV_*_EL0`, `MPIDR_EL1`, `ID_AA64ISAR0_EL1`, `RNDR`/`RNDRRS`, and GICv3
  `ICC_*_EL1` registers), entropy (`a64-rndr`, `a64-rndrrs`), SMCCC calls (`a64-hvc0`, `a64-smc0`),
  `a64-wfi`, VA cache maintenance (`a64-dc-cvac`, `a64-dc-civac`, `a64-dc-ivac`, `a64-ic-ivau`), and
  explicit barriers (`a64-dsb-sy`, `a64-dsb-ish`, `a64-dsb-ishst`, `a64-isb`).

SIMD over `(vec T N)`: `v.load`, `v.store`, `v.add`, `v.sub`, `v.mul`, `v.div` and `v.sqrt`
(`(vec f64 2|4|8)` and `(vec f32 4|8|16)`, each lane exactly `l.fdiv` / `l.fsqrt`: x86-64
`divpd`/`divps`/`sqrtpd`/`sqrtps`, AArch64 `fdiv`/`fsqrt`, wasm32 `f64x2`/`f32x4` `div`/`sqrt`), `v.min`,
`v.max`, `v.umin`, `v.umax` (unsigned `(vec i8 N)` lane-wise min/max), `v.sad` (unsigned `(vec i8 16|32|64)`
8-byte absolute-difference sums into `(vec i64 2|4|8)`), `v.and`, `v.or`, `v.xor`, `v.fma`
(`(vec f64 2|4|8)` and `(vec f32 4|8|16)` exact single-rounding fused multiply-add plus wrapping integer
lanes), `v.sdot` (accumulates signed `(vec i16 8)` or `(vec i8 16)` dot products into `(vec i32 4)`),
`v.f16.widen` (half-index `0` or `1` of `(vec i16 8)` to `(vec f32 4)`), `v.f16.narrow` (two `(vec f32 4)`
halves to `(vec i16 8)`), `v.broadcast`, `v.cmpeq` and `v.cmpgt` (ordered IEEE-754 equality / greater-than
on `f32`/`f64` where NaN yields `0`, signed comparison on integer lanes, producing canonical all-1s / all-0s
lane masks), `v.select` (`(v.select mask v_true v_false)` lane-wise blend requiring a canonical all-1s /
all-0s lane mask of matching lane count and lane byte width, allowing cross-domain masks such as
`(vec f32 N)` selecting `(vec i32 N)`), `v.movemask` (extracts each lane's MSB into the low `N` bits of an
`i64`, upper bits zero), `v.reduce`, `v.widen` (low lanes to double width), `v.extract` (one lane) and
`v.zeroupper` (end of a 256-bit/512-bit region; `vzeroupper` on x86-64, a no-op elsewhere).

Terminators: `jump B args`, `br c B1 B2`, `switch v (k B)... default`, `ret vals`, the four `tailcall` forms, `trap KIND`, `unreachable`.

Ops marked privileged are accepted only in modules carrying the `privileged` attribute (the runtime).

### 5.3 Defined semantics (no target leakage)

- **shift count:** masked mod 64
- **`h.fx.*` ops:** wrap at 61 bits
- **`l.sdiv x 0`:** trap `div0`
- **`l.sdiv MIN -1`:** MIN (`l.srem` 0)
- **f64→i64 NaN/range:** MIN
- **`v.select` canonical lane-mask contract:** every lane of `mask` in `(v.select mask v_true v_false)` MUST
  be canonical all-0s (`0`) or all-1s (`-1` / `0xFF..FF`), statically enforced by both AIR verifiers
  (`src/air/xa_air_verify.aln` and [`tools/ir_verify/xa_irv_air.aln`](../tools/ir_verify/xa_irv_air.aln)
  requiring provenance from `v.cmpeq`, `v.cmpgt`, bitwise `v.and`/`v.or`/`v.xor`/`v.select` over canonical
  masks, or `v.broadcast` of an all-0s/all-1s constant) and dynamically checked by `alien-air-eval`
  (trapping on any non-canonical lane). This guarantees bit-exact parity across MSB-keyed blends (AVX2
  `vblendvps`/`vblendvpd`/`vpblendvb`) and bitwise blends (SSE2 `pand`/`pandn`/`por`, AVX-512 `vpternlogd`,
  AArch64 NEON `bsl`, Wasm32 SIMD128 `v128.bitselect`).
- **`l.clz`/`l.ctz` of 0:** 64
- **`l.fma`:** always fused (`a*b + c`) with one IEEE-754 round-to-nearest-even step
- **`l.fmin a b` / `l.fmax a b` (`f32` and `f64`):** exactly `(a < b) ? a : b` / `(a > b) ? a : b`: `b` when either is NaN or they compare equal (`-0.0` vs `+0.0`)
- **`v.min a b` / `v.max a b`:** lane-wise signed min/max on integer lanes; lane-wise exact `(a < b) ? a : b` / `(a > b) ? a : b` on `f32`/`f64` lanes (`b` when either lane is NaN or they compare equal, matching `l.fmin`/`l.fmax`)
- **`l.fmsub`:** `c - a*b` with one round-to-nearest-even step (hardware-fused on AArch64 and FMA3-gated x86-64; exact single-rounding software fallback `rt_fmsub_soft_{f64,f32}` on x86-64 without FMA3 and on wasm32)
- **Explicit FMA and FP16 builtins & `--fp-contract=fast|off`:** pure builtins `f64-fma`, `f32-fma`,
  `f16-bits->f32`, and `f32->f16-bits` lower to `l.fma` / `l.f16.widen` / `l.f16.narrow` (with exact
  software helpers `rt_fma_soft_{f64,f32}` / `rt_f16_to_f32` / `rt_f32_to_f16` when hardware FMA3 or F16C is
  unavailable or on wasm32; `f16-bits->f32` preserves signed zeros, subnormals, and NaN payloads while
  quieting sNaNs, and `f32->f16-bits` maps overflow to infinity and all NaNs to `0x7e00`). Floating-point
  contraction defaults to `--fp-contract=off` (strict separate IEEE-754 multiply and add/sub);
  `--fp-contract=fast` contracts single-use `l.fmul` products feeding `l.fadd` / `l.fsub` into `l.fma` /
  `l.fmsub` (`c - a*b` only) before AIR-L optimization
  ([`xa-air-h2l-contract-fn`](../src/air/xa_air_lower_h2l_ops.aln)) so scalar remainders and vectorized
  lanes agree (`--jit-aln` rejects `--fp-contract=fast`).
- **unaligned plain access:** allowed
- **unaligned atomic:** forbidden

- `l.add.ovf` is signed overflow (x86-64 `jo`, AArch64 `adds` + `b.vs`). AArch64 has no multiply overflow flag, so `l.mul.ovf` is `mul` + `smulh` + a compare with `asr #63`. Unsigned carry uses `l.add.c`/`l.sub.c` (AArch64's inverted borrow is the backend's job).
- The generic `h.mul` fast path multiplies the tagged word by an untagged constant `c` only when its other
  operand passed a tag check in the same function. An operand trusted by a fact alone (a typed call result,
  a closed-world `def-` parameter) is untagged first and multiplied by the tagged constant, `(w >> 3) * 8c`:
  the same product and overflow flag for every fixnum, with the low 3 bits zero whatever `w` holds, so
  `alien-ir-verify` proves the result a fixnum (R1) without the interprocedural fact.
- A product of two variable fixnums (`h.fx.mul`, and the generic `h.mul` fast path) is `(a >> 3) * b`,
  tag-correct only because `b` is a fixnum. The lowering prefers as the tagged factor `b` an operand that is
  a fixnum by construction (an inline word load, byte or packed-vector read or `fxshr`), but AIR-L passes
  may still fold, hoist, merge or wrap the factors afterwards, and register allocation decides whether a tag
  guard or the decoded `sar r, 3` form stays visible to `alien-ir-verify`. So both backends run a last
  legalization on each function's final AIR-L before instruction selection
  ([`xa-air-l-r1w-fn`](../src/air/xa_air_lower_h2l.aln)). A product counts as a proven fixnum only when a
  factor is one whatever the register allocation: a constant multiple of 8, or an `i64` left shift by 3 or
  more or an `l.and` / `l.mul` by a multiple of 8 defined with no call, allocation or barrier store before
  the multiply (and no fused high multiply). Any other product taints every `i64` value computed from it
  (through ALU ops, selects and block parameters) up to a proof-restoring mask or shift, and each
  `l.fix.word` of a tainted value loses `tag0`, so the backend emits its `and -8`. GC-root rule R1 thus
  never rests on a compiler fact the verifier cannot check.
- Division has three distinct layers:
  - `h.div` (generic) promotes `-2^60 / -1` (`2^60`, which exceeds a 61-bit fixnum) to BigInt;
  - `h.fx.div` is floored 61-bit fixnum division and wraps at 61 bits (`-2^60 / -1` wraps to `-2^60`);
  - `l.sdiv` (raw `i64`) gives `MIN / -1 -> MIN` (`srem 0`). x86-64 must guard `MIN/-1` (`idiv` faults); AArch64 must guard `0` (`sdiv` returns 0). `nonzero` and range facts remove the guards.
- f64->i64 `MIN` matches x86-64 `cvttsd2si`, which returns `INT64_MIN` for `NaN`, `+/-Inf`, `>= 2^63` and
  `< -2^63`. The runtime's [`rt_b_int`](../src/air/rt/xa_air_rt_w1_num_big.aln#L858) relies on `INT64_MIN`
  as the overflow sentinel to promote large floats to BigInt, so AArch64 (`fcvtzs` gives `0` on `NaN` and
  `INT64_MAX` on `>= 2^63`) remaps both cases to `INT64_MIN`. `clz/ctz 0 = 64` matches AArch64 `clz` and
  x86-64 `lzcnt`/`tzcnt`; x86-64 without them (`bsr`/`bsf`) gets a zero fixup. `l.fma` and `l.fmsub` without
  hardware FMA3 (and on wasm32) call the exact single-rounding software helpers (`rt_fma_soft_{f64,f32}`,
  `rt_fmsub_soft_{f64,f32}`).
- `l.fmin` / `l.fmax` and float `v.min` / `v.max` are the ordered strict select `(a < b) ? a : b` /
  `(a > b) ? a : b`, not IEEE `minNum` / `maximum`: x86-64 `minss`/`maxss` and `minsd`/`maxsd`
  (`minps`/`maxps`/`minpd`/`maxpd` for vectors) with `a` as the destination, AArch64 `fcmp a, b` +
  `fcsel d, a, b, mi|gt` on `s`/`d` registers (`fcmgt` + `bsl` for vectors; an unordered compare clears N
  and sets V, so `mi` and `gt` are false on NaN) and wasm32 `select` on `f32.lt`/`f32.gt` and
  `f64.lt`/`f64.gt`. AArch64 `fmin`/`fmax` and wasm `f32.min`/`f32.max`/`f64.min`/`f64.max` propagate NaN
  and order `-0.0` below `+0.0`, so they are never used.
- Floats are IEEE-754, round-to-nearest. Both scalar (`l.fadd`/`l.fsub`/`l.fmul`/`l.fdiv`) and SIMD
  (`v.add`/`v.sub`/`v.mul`/`v.div`) float binary ops preserve exact AIR operand order (`a op b`, never
  commuting operands when `dst` aliases `b`). For `f32` (both scalar and `(vec f32 4)` SIMD), AArch64 quiets
  non-provably-quiet second operands via [`xa-be-a64-neon-f32-quiet-fn`](../src/be/a64/xa_be_a64_api_b.aln),
  so operand NaN payload selection is bit-identical across `-O1`, `-O2`, and `-Os`, across scalar and SIMD,
  and across x86-64 and AArch64 (including mixed `(QNaN, sNaN)` pairs). For `f64`, `(QNaN, QNaN)`,
  `(sNaN, QNaN)`, and `(sNaN, sNaN)` match bit-for-bit across targets, while `(QNaN, sNaN)` follows hardware
  sNaN priority on AArch64. The sign of a newly generated default NaN (e.g. `0.0 / 0.0`) still differs by
  target and is observable only through `l.bitcast`; printing canonicalises NaN, and bitcasts of computed
  default NaNs are excluded from cross-target differential tests.
- Atomics and shared words must be naturally aligned (AArch64 `ldar`/`cas` fault; x86-64 split locks raise `#AC`).
- Loads and stores to `val` bases must stay within the object (the verifier checks constant offsets against known kinds).
- The Lean AVal model's [`aFxDiv`](../tools/lean/prelude/xa_lean_prelude.aln#L1601) returns `AVal.err "div0"` for `b = 0` matching AIR's division-by-zero trap (whereas total typed/native helpers such as `aFx61Div` use Lean's total `Int.fdiv _ 0 = 0`, requiring a non-zero premise in partial bridge theorems).

### 5.4 Traps

- Kinds: `type`, `pair`, `int`, `i64`, `bounds`, `div0`, `arity`, `overflow`, `cap`, `stack`, `fuel`, `oom`, `user`.
- `h.check`, checked data ops and divisions have an implicit edge to a **trap stub**. In AIR-L these become `(br c trap-block ok)` with `cold` trap blocks ending in `(trap KIND args)`, which lower to the runtime's `rt_err_*` stubs.
- A trap may be deleted only by proving it cannot fire. Two different traps may not be reordered, and side effects may not move across a trap.
- Every non-tail call may trap `stack` (prologue check against the TC `stack-limit` slot).

### 5.5 Effects and memory ordering

- **`read` / `write`:** mutable memory
- **`alloc`:** allocates
- **`move`:** may move or free objects
- **`hp`:** writes hp/hl/floor
- **`trap`:** may raise
- **`div`:** may not terminate
- **`sync`:** atomic or fence
- **`noreturn`:** never returns

Capabilities (§5.6) are tracked as a separate mask.

- Function effects are the union over the body plus callees (a call-graph fixpoint computed before codegen splits).
- **Memory order.** All ops with `read`, `write`, `sync`, `alloc`, `move` or `hp`, plus all calls, are ordered by an implicit memory token in each block. An `l.load` may merge with an earlier load only if no ordered op that may write sits between them. `l.tc.load` never merges across a call. `l.load.imm` (fields of `immutable` objects) is free of the token. `l.load.vol` and `l.store.vol` are never merged, discarded, or hoisted.
- **DCE** needs ¬write ∧ ¬trap ∧ ¬sync ∧ ¬div. A call is removable only if the callee is proven total.
- **CSE/GVN** needs ¬write ∧ ¬alloc ∧ ¬sync ∧ ¬move, plus the memory rule above. Allocations are never merged (identity, `unique`). No value is reused across an `h.arena.exit`: the exit kills every `val` its region defined, even a pure one such as the `h.car` of an outer pair, so GVN drops every available entry there.
- **Code motion** needs the CSE conditions plus: the op cannot trap (or its check moves with it), and it is not `alloc`. Moving an allocation for any reason drops `unique` and `young`.
- **Allocation coalescing** may not cross `move`, `hp`, `trap` (a coalesced bump could trip the sandbox memory budget before an earlier trap) or a safepoint.

### 5.6 Capabilities, try, fuel

- Caps: 10-bit capability mask (`0..1023`, rejecting bit 10+ fail-closed): `io` (1), `fs-ro` (2), `fs-rw` (4), `net` (8), `exec` (16), `actors` (32), `jit` (64), `try` (128), `dyn` (256), `ffi` (512), using the source lattice (`fs` = `fs-ro|fs-rw`, and `fs-rw` grants `fs-ro`; `xa-air-cap-allowed-p`), not a plain bit subset. `dyn` attaches to effectful indirect calls; `ffi` attaches to `(extern-c ...)` and foreign-memory `ffi-*` ops and is unconditionally denied inside sandboxes.
- Caps stay attached to `call.rt`/`l.sys` even after a runtime body is inlined. Runtime code is an explicitly privileged module.
- The AIR verifier re-checks caps containment after optimization **in addition to** the source checkers and the runtime mask in the TC `caps-mask` slot. A violation reports the `(src ID)` location as a normal compile error.
- [`catch-return`](language-guide.md#conditionals-branching--non-local-return-catch-return)/[`return-val`](language-guide.md#conditionals-branching--non-local-return-catch-return) is dynamically scoped across functions.
  - `h.catch.enter` opens a region whose handler is entered from abnormal edges (§3.3): every call in the region and any enclosed `h.catch-ret`.
  - An unenclosed `h.catch-ret` is a `noreturn` terminator that jumps to [`rt_unwind_return`](../src/be/a64/xa_be_a64_prog_a.aln#L512) through TC `catch-top`. The handler edge is a safepoint with `move` and `hp` effects, because unwinding also unwinds arenas ([`rt_arena_unwind_to`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L308)).
  - Catch regions and `h.catch-ret` forward **multiple values** (`h.catch-ret` rewrites `mv-marker` to the target record's `sp`, and a tail-position catch adjusts `mv-marker` to the caller's post-return `sp`).
- At region entry the catch frame saves **every callee-saved register** (root registers into GC slots, `rawsave`/`fpsave` into the raw area) and restores them on the handler edge, because unwound callees may have clobbered them without running their epilogues. Values live into the handler are spilled the same way: `val`s to GC slots, raw and float values to the raw area.
- `hp`/`hl` are never restored from the catch record; the sandbox unwinder restores the lowered `hl`.
- The runtime `caps-mask` check is a plain bit subset (`and; cmp`; `fs-rw` does not include `fs-ro`). That is stricter than the static lattice, not a hole, so the two checks are not interchangeable.
- [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) is `call.rt rt_b_xa_try` with a thunk. It saves and restores its TC slots and JIT state, and catches runtime traps. Effects: `hp`, `move`, `try` cap.
  - On AArch64, [`rt_b_xa_try`](../src/be/a64/xa_be_a64_prog_a.aln#L374) and the sandbox unwinder save and restore `rawsave` (`x23..x25`) and `fpsave` (`d8..d15`) in the frame's raw area alongside the 4 root registers in GC slots.
- **Fuel and pre-fuel compile DoS:** in sandbox compiles, lowering inserts `h.fuel` at every function entry and loop back edge, and the per-iteration charge is identical at `-O1` and `-O2`. Because [`xa-jit-compile-sandbox`](../src/xa_comp_mod_b.aln#L568) runs **before fuel applies**, sandbox compiles skip the optimization passes and use the guaranteed `O(N)` single-pass allocator (Section 7.3), so hostile 10K-element CFGs cannot cause super-linear compile time.

---

## 6. GC Model

### 6.1 Safepoints

- **A safepoint is any op that may move or free objects or write hp/hl**: `l.alloc` slow paths, calls to routines that may GC, arena exit ([`rt_arena_exit`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1093) evacuates and resets the heap pointer without a GC on the common young-fitting path, and may run a fail-open Path-B minor GC on outermost grown-nursery shrink or nursery-full fallback), [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), and sandbox entry/exit.
- **Arena exit** takes **all** result values `(v0..v(k-1) -> v0'..v(k-1)')` without relying on the dynamic
  `mv-marker`, so exact multiple values work inside
  [`with-arena`](language-guide.md#scoped-pure-bump-arenas-with-arena). It kills every other `val` defined
  inside the arena region, and no load (including token-free `l.load.imm`) may move across an arena exit or
  unwind edge. For single-value exits (`k == 1`),
  [`rt_arena_exit`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1093) rewinds immediately on non-arena results or
  calls `rt_w1s_arena_exit_evac`, whose nursery-compacting evacuation (`rt_w1s_arena_evac_nur`) lays out the
  compacted return graph parents-first (reverse of bump allocation order) and defensively aborts to old-gen
  `rt_w1s_arena_evac_val` whenever it encounters any HAMT map (`hdr == 6312`), returning `2` on a root hit
  or small (`< 4 KiB`) unwound child prefix, or `3` after unwinding a `>= 4 KiB` child prefix (using two
  dedicated `TC+73816` / `TC+73824` exponential-backoff + 55-bit full-period LCG jitter slots partitioned by
  arena-frame flag bit 2 set on map allocation, so map-free streaming exits never reset map-frame cooldown
  while temporary-map exits returning non-maps clear the map slot once probed at `sk == 0`), preserving
  `rt_fbip_map_put`'s `own_lo = m + 1` nursery-address monotonicity invariant. For multi-value exits
  (`k > 1`, nogc contract across x86-64, AArch64, and Wasm32), the backend stages returned values in the
  caller's counted GC slots `[cfp-(nslots+1)*8, cfp-8)` (`nslots` at `[cfp-8]`), scrubs dead arena-born
  slots, and calls frameless `rt_arena_exit_mv`: arenas `<= 4 KiB` (`<= 8 KiB` on Wasm32) or exiting under
  active MV cooldown take an immediate dirty no-rewind exit (zero calls when ungrown, or a depth-0
  `rt_w1s_nursery_shrink` tail-call when `TC+73768 != 0`); larger scopes tail-call
  `rt_w1s_arena_exit_mv_slow` (preserving caller FP at `[fp+0]` across all three targets), verify
  `ent+24 == [fp+0]`, rewind via `rt_w1s_arena_do_reset` on immediate/pre-arena results, or attempt
  nursery-only multi-root evacuation (`rt_w1s_arena_evac_nur_mv`) capped at
  `min(avail, 1 MiB, arena_bytes/4)`, falling back directly to dirty no-rewind exit (never promoting
  short-lived MV returns into old-gen and never running GC) and arming the dedicated MV cooldown slots
  `TC+73920` / `TC+73928` on HAMT-map hits or live-cap overflow.
- **Arena-exit scrubbing (mandatory):** killing an SSA value stops user reads but does NOT stop a later GC from scanning stale pointers left in dead GC slots or root registers after `hp` is rewound. Right before `rt_arena_exit`, the register allocator's scrub plan writes `nil` (`7`) to every GC slot and root register that may hold a dead arena value.
- There are no asynchronous safepoints: in the stock runtime, actors are kernel threads with private heaps and nothing preempts mid-function; under opt-in `--acr`, green-actor preemption runs only at explicit synchronous reduction-budget polls (`rt_acr_poll`) inserted at function entries and loop headers, never via asynchronous mid-instruction signals.
- **Frame decisions:** a function needs a counted frame only if it contains a frame-live safepoint (a non-tail call that may GC, an allocation slow path, or an arena exit); pure tail dispatchers and leaf functions stay frameless. Calls to runtime routines proven `nogc` (§7.4) are not safepoints, and neither are direct calls to module functions proven no-heap-regs (x86-64 and AArch64, §11).
- Hand-written target stubs declare their conventions through ABI descriptors (§7.4); external `.xao` calls default conservatively (§1).

### 6.2 Roots: the counted-slot frame protocol

The protocol is precise **without stack maps**, and the GC walker is tiny:

- A GC-visible frame has a frame-pointer link, a header word `N` at `[fp-8]`, then `N` GC slots (`[fp-8(k+1)]`), then an unscanned raw area.
- The GC walks the frame-pointer chain from `rt_gc`'s caller to `fp = 0` and scans each frame's `N` slots.
- **R1:** at a safepoint, every live `val` is in a GC slot or a **root register**, never in scratch.
- **R2:** GC slots and root registers always hold GC-safe words.
- **R3:** after a safepoint, `val`s are reloaded from their slots, since objects move.
- **R4 (root-register save rule):** a frame that writes a root register saves the caller's value into one of its **GC slots** and restores it from that slot in the epilogue, so a GC updates it (x86-64 uses slots 1-3 for `rbx/r14/r15`; AArch64 uses 4 slots for `x19-x22` and never saves roots with an AAPCS `stp` into the raw area). Routines that call `rt_gc` save every root register this way. Frameless functions never write root registers.
- Raw values live across a safepoint go to the raw area or to `rawsave`/`fpsave` registers, never GC slots.
- A function with no safepoint gets no counted frame (derived `noalloc` and leaf frames). Such a frame may save root registers in its raw area, since no GC can run while it is live. Every frame that links `fp` has a valid `N`.
- At `-O2`, the x86-64 kit turns `[fp-8]` into a running slot count (`xa-gcd-run` in [`src/ir/xa_ir_asm.aln`](../src/ir/xa_ir_asm.aln)): instead of nil-filling every slot in the prologue, it raises the count before each safepoint whose live slots need it, nil-filling only slots that may not yet hold a GC-safe value.

The register allocator and frame builder implement R1-R4; the front end never thinks about them.

### 6.3 Allocation

- `(= p (l.alloc N HDR))` bumps `hp` by `N`, compares against the pinned `hl` (never a TC slot: the sandbox lowers `hl`), takes a cold slow path (`rt_alloc_slow`, a safepoint) on overflow, writes the header, and returns a `ptr`.
- The object is initialised by plain stores and tagged with `l.tag` **before the next safepoint** (P1), and every `val` field holds a GC-safe word by then (otherwise use `l.alloc.fill`); the verifier checks both. The initialising stores may skip the barrier only if `p` is `young` (constant `N` at most `YOUNG_MAX`); a large or variable-size allocation may come from the old generation, so it uses `l.alloc.fill` and `l.store.wb` for `val` fields.
- `l.alloc.fill N HDR v`: `v` is stored into the new object *after* the allocation slow path, so the backend keeps `v` rooted across that safepoint and reloads it before the fill loop.
- `hp`/`hl` are pinned registers on every target (x86-64 `r12`/`r13`, AArch64 `x27`/`x26`), so the fast path is 3-5 instructions.
- **Cold-safepoint `l.alloc` (x86-64 & AArch64):** plain `l.alloc` carries MIR flag `256` (cold safepoint).
  Its inline bump fast path clobbers only `rax`/`rcx` (`r11` stays reserved) on x86-64 and `x0`/`x16`/`x17`
  on AArch64, so other caller-saved registers stay live across allocations on the hot path. The out-of-line
  [`rt_alloc`](../src/air/rt/xa_air_rt_core.aln#L315) slow path saves every caller-saved register live
  across the safepoint into RA-planned save slots
  ([`xa-air-ra-res-save-plan`](../src/air/xa_air_ra_alloc.aln#L325): counted GC slots for `val`, raw slots
  otherwise), calls `rt_alloc`, reloads those registers, and resets the GC save slots to `nil` (`7`).
- **Cold-block calls (x86-64 & AArch64):** a `call`, `call.u`, `call.rt` (and `call.clo` on x86-64) inside a
  `cold` block (a slow path) is a cold safepoint too (MIR flag `256`, no clobber set) in any function
  without a catch region or arena (and outside sandbox/ISR/ACR compiles on AArch64); in an x86-64
  no-heap-regs function only a nogc call is (a GC-capable one stays an ordinary call). Only a cold safepoint
  that may GC (MIR flag `257`) counts the frame and saves a `val` into a GC slot; a nogc one (flag `256`
  alone) saves into raw slots, so a no-heap-regs function keeps its uncounted frame and its `r12`/`r13`
  unlock. Values live across it keep their caller-saved registers on the hot path; the call itself stores
  the live caller-saved registers into the RA save slots before its argument setup, and reloads them and
  resets the GC save slots to `nil` after receiving its results. An `f64` loop variable that a cold slow
  path (such as a packed setter's FBIP fallback) crosses therefore stays in an XMM or D register instead of
  being spilled for its whole lifetime. Before allocation, the x86-64 RA also marks loop-exit call blocks
  `cold` ([`xa-air-ra-xc-mark-exit-calls`](../src/air/xa_air_ra.aln#L1862)): a call block that no loop
  contains, that every path from the entry reaches through a loop (so it runs at most once per invocation),
  and that reads a raw (`f64` or raw integer) value from outside the exit region after its first call has
  its calls turned into cold safepoints when such blocks hold at most two calls in all (blocks ending in
  `trap` or `unreachable` aside). A loop value used after such a call (a loop result consumed after a
  runtime call) then keeps its register through the hot loop instead of a stack slot reloaded and stored on
  every iteration; a `val` is left alone, since it already has callee-saved root registers.
- **No-heap-regs save slots (x86-64):** a no-heap-regs function that borrows `r12`/`r13` runs in an
  uncounted frame whose `[rbp-8]` header `0x5A5A5A00 | (q12 << 4) | q13` names their `[rbp-8q]` save slots,
  and on every error trap `rt_restore_heap_regs` walks the `rbp` chain and reloads `hp`/`hl` from each such
  slot. Those slots are read even when the body never reloads them (the forward peephole drops the epilogue
  reload of a never-written `r12`), so dead-slot-store elimination keeps their saves
  ([`xa-be-x64-dss-nhr-mark`](../src/be/x64/xa_be_x64_opts_a2.aln#L375)); `alien-ir-verify` rejects a call
  or trap before a declared save (R4), a `0x5A5A5A__` header `push-i` in any function its no-heap-regs
  analysis does not prove (an invalid sentinel is refused too, never read as a slot count, and so is a
  prologue count of 65536 or more, whose frame the GC skips), and in a no-heap-regs function any load that
  may read a live save slot other than its exact restore, or its saved `rbp` (R4). `pop`, `add rsp` and
  `mov rsp, rbp` leave the bytes they free in place (a popped save slot, a torn-down frame, a dead callee's
  frame, any of which may hold a caller's `r12`/`r13`), so no function may read stack bytes it has not
  written since `sub rsp` allocated them, by any load, `pop` or `lock xadd`/`xchg`/`cmpxchg` and on any
  path, load through a SIB or unknown-offset frame address, or load its caller's frame above the return
  address outside its verified Tier-2 incoming stack-argument window (R4). The only exception is the
  integer-lane load of [`xa-be-x64-emit-v-extract-mem`](../src/be/x64/xa_be_x64_isel_b.aln#L2487), whose
  8-byte load of a high lane runs past the end of the staged 16-byte vector: its next instruction must be a
  `shl` that discards every such byte, and an ALU instruction must rewrite the flags (whose `CF`, and the
  `OF` a multi-bit shift leaves undefined, may hold such a bit) before anything reads them or control leaves
  the block. Its no-heap-regs callee proof accepts a header prologue wherever the function pushes it (behind
  the entry stack and fuel guards that guard sinking leaves in front of the frame push, after a
  shrink-wrapped prefix of argument checks and early-exit branches, or on a cold-call bridge): the header
  binds only when it is pushed in prologue position, the path-sensitive checks refuse every heap-register
  use outside its frame (a flags-only `cmp` or `test` of `r12`/`r13` included), and a trap before the frame
  unwinds with the caller's heap registers. Because the walk acts on whatever `[rbp-8]` word each frame on
  the chain holds, no trap may be reached while `rbp` names a frame whose `[rbp-8]` lies below `rsp` (R4):
  between `mov rbp, rsp` and the prologue `push-i` only the `call` of a trap frame may run (its return
  address fills the word), and between `mov rsp, rbp` and `pop rbp` no call or trap may.
- **Coalescing** (an L pass) merges consecutive constant allocations with no safepoint, `move`, `hp` or `trap` between them into one bump.

### 6.4 Write barrier

- The language is immutable, so barriers are needed only for in-place stores (FBIP self-stores, runtime routines) and non-young initialisation (§6.3). Lowered user code emits none.
- `l.store.wb obj OFF v` lowers to the [`rt_rem_slot`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L252) barrier: store, set the arena dirty bit if needed (this check runs **before** the slot-in-nursery test), then record the slot address if `obj` is outside the nursery and `v` is a nursery pointer.
- It is elided only when `v` is known not to be a heap pointer, or when `obj` is `young` (which already
  excludes arena boundaries). Packed vector sets write only raw scalar lanes, which the GC does not trace,
  so they can also reuse writable old objects without a barrier. A flat `!vec` set reuses a vector in the
  thread's old space outside arenas and sandboxes by storing through `rt_rem_slot`
  ([`rt_w1s_fbip_vec_set_old`](../src/xa_air_rt_w1_sys.aln#L211)); a slot that already holds a nursery
  pointer takes a plain store, since the barrier store that put it there was remembered and a minor
  collection empties the nursery and the remembered set together. HAMT map updates still copy old nodes:
  their in-place test relies on nursery allocation order.
- A nursery pointer is never written into perm memory (shared across threads).

### 6.5 Thread context

- Each thread owns a **thread context** block (TC) with named slots (Appendix B).
- AIR code names slots: `(l.tc.load catch-top)`.
- x86-64 addresses the TC through the `gs:` base. AArch64 uses a **pinned `x28` + offset** (the TC is hit constantly, and the runtime installs no signal handlers beyond `SIGPIPE -> SIG_IGN`). Offsets above the `ldr` immediate range (catch records, arena stack, 65472+) use a materialised offset in the reserved temps `x16`/`x17` (§7.3). The thread entry stub sets `x28` and `x29 = 0` (`clone` copies the parent's registers) and mirrors the TC base into `TPIDR_EL0` for debuggers.

---

## 7. Calls, ABI and Register Allocation

### 7.1 Abstract calling convention

- **Results:** up to 8, parameterized by `MV_REG_COUNT`: x86-64 uses `MV_REG_COUNT = 4` (`rax rdx rcx r8`) plus TC `mv-roots` (val only); AArch64 uses `MV_REG_COUNT = 8` (`x0-x7`, no TC `mv-roots` needed). Raw results past the register count are boxed. `h.mv.call` keeps the dynamic protocol; its marker is "the caller's `sp` after return" (x86-64 `rsp+8`, AArch64 `sp`).
- **Extra arguments** past the register limit go to the TC extra-argument area (`[tc+512+8i]`, count in
  `extra-argc`), which is GC-scanned and portable. Their stores are part of the call op, emitted after every
  argument is evaluated, so no nested call can overwrite them. The callee copies them into GC slots and
  zeroes the count in its prologue, before any call. **Every target uses this TC area** (no stack
  arguments), which keeps guaranteed tail calls with extra arguments simple. Raw extra arguments are always
  boxed (the area is scanned).
- **Closures, variadics (`&rest`) and [`apply`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15):** the closure is a hidden first argument (x86-64 `r10`, code `r11`; AArch64 `x9`/`x10`).
  - For variadic calls (`arity == -1`), indirect slow-path [`rt_call_clo`](../src/be/a64/xa_be_a64_prog_a.aln#L316), and `apply`, the caller stages evaluated arguments in a contiguous counted-GC-slot array (or TC `extra-args`) and passes `(argc, argv_ptr)` in arg0/arg1; the dispatch stub is `nogc` until it jumps to the target.
- `tailcall`, `tailcall.clo` and `tailcall.rt` are **guaranteed**: the verifier requires tail position
  outside catch **and arena** regions, and every backend implements them without stack growth, including
  with extra arguments. Return-guarded functions use the O(1)-stack `rt_tail_guard` trampoline (see
  [Language Guide: Tail Calls](language-guide.md#tail-calls)). A tail call hands its target's results to the
  caller's caller unchanged, so the verifier also requires the caller's return types to take them: a direct
  or module-defined `tailcall.rt` callee's types (or no more `val`s than an all-`val` caller returns), one
  or more `val`s for a closure or a tagged-`val` runtime target (every `rt_b_*` routine but the
  never-returning `rt_b_error`, and the closure dispatchers), and a single `val` for a ret-guarded one.

### 7.2 Entries and representations

- **Checked and unchecked entries:** the IR distinguishes a checked entry `F` (parameter guards) from an unchecked entry reached through `call.u`/`tailcall.u`, which is legal only when argument facts prove every guard. Parameter guards and return guards come from the AST signatures; lowering drops guards it proves away, for example for closed-world `def-` functions (§10).
- **Representations:** runtime routines take and return raw `i64`, `f64` and `ptr` values directly.
  In user code, `f64` values stay unboxed inside a function (block-local values, loop-carried block
  parameters and the parameters of `if`/`cond` join blocks) and are boxed only where they escape to a `val`
  position; a value that escapes only on a path leaving the function (a `ret`, tail call or trap that never
  re-enters a loop) is boxed once at the top of that exit block. A value whose box was elided is boxed at
  most once per path, so `eq` identity is kept: when two such boxings (re-boxes or returns) may meet one
  value, its origin keeps its box (a flow-sensitive alias check over loop-carried parameters, so a running
  best shifted into a runner-up stays unboxed). A `h.check` of a value the legalization kind map already
  proves (an `f64` or a fixnum, such as an inlined helper's parameter guard on a typed-vector element read)
  emits nothing and counts as no use. Constant `f64` literals lower to raw bit patterns (`l.bitcast` of an
  integer immediate; x86-64 materialises `+0.0` with `pxor`, never `-0.0`).
- **Unboxed `f64` internal calling convention:** a closed-world `def-` (not exported, never used as a
  first-class value, any number of parameters) passes a parameter as a raw `f64` register when its `f64`
  guard is proven at every call site and every use takes it unboxed (directly or through the arms of an
  `if`/`cond` and the tail of a `let` in an unboxed position; a binary `f64` operand counts when the other
  operand is a proven parameter or a `let`-bound local every binding of which is statically `f64`, followed
  through chains of such locals up to 32 deep, as in a 4-way `if`-selected tournament of loaded keys).
  At most the first 8 such positions are raw (6 on Windows x64), so every raw value travels in an FP
  argument register (`xmm0..xmm7`, `xmm0..xmm5` on Windows x64, `d0..d7`) and never in the GC-scanned TC
  extra-argument area; later `f64` positions and `val` arguments past the GPR limit keep the boxed
  convention. A `-> f64` function returns a raw `f64` when every function that tail-calls it also returns
  raw (a greatest fixpoint), so tail calls keep matching return representations and stay constant-space.
  A closure, `funcall`, `apply` or `dyn` method call in tail position of a raw-return function is an
  ordinary call followed by the return check and the unbox before `ret`, since its target returns a tagged
  `val`; no tail-call cycle passes through such a call, because a function that a closure body tail-calls
  never returns raw. Callers unbox arguments and box results only where a boxed value is needed.
  The convention is off under `--trace` and `--no-typecheck`.
- **Extended `f64` parameters (`raw-f64-v2`, Tier 1 and Tier 2) and unboxed multi-value returns
  (`raw-mv`):** in closed-world whole-program builds (outside `.xao`, `--lib`, Win64, sandbox, `--trace`,
  and `--no-typecheck`), signature-derived layout
  ([`xa-air-l-dual-fp-cap`](../src/air/xa_air_lower_dual.aln)) extends scalar `f64` parameters (in functions
  without SIMD parameters) past the legacy 8-register cap up to 32 raw `f64` parameters: Tier 1 assigns
  extra caller-saved FP registers (`xmm8..xmm14` for 15 total on x86-64 SysV/Android; `d16..d23` for 16
  total on AArch64; Win64 stays at 6), Tier 2 passes positions `fcap..31` in dedicated caller stack slots
  `(tier2 J)` (callees reached by a non-self tail call are capped at the Tier-1 register limit so guaranteed
  tail calls remain constant-space), and positions `>= 32` keep the boxed convention. Under `raw-mv`,
  closed-world multi-value functions returning `2..8` typed lanes return directly in GPR and FP registers
  without touching TC `mv-roots`, `mv-count`, or `mv-marker`.
- **Dual entries for exported functions:** a function visible outside its module (a public `def`, or a
  `def-` named by `(export ...)`) with an `f64` parameter guard or a single `-> f64` return guard joins the
  same analysis when the program calls it directly. Its body becomes a private worker `__air_lam_<name>_f64`
  under the chosen representation, without the guards every direct call proves, and all direct calls,
  including calls from other modules of the program, go to the worker. The function's own name becomes a
  boxed wrapper that runs every original parameter guard, calls the worker and boxes a raw result, so
  `--call`, `--lib` exports, JIT host calls, closures, `funcall` and `apply` raise exactly the errors of the
  boxed convention. A function also used as a value keeps a boxed return (its wrapper tail-calls the
  worker), and so does one whose result may be an existing object rather than a fresh float: only the `f64`
  arithmetic, `f64-fma`/`f32-fma`, scalar FFI float reads (`ffi-read-f64`/`ffi-read-f32`) and packed-vector
  read builtins, `f64` of an integer, raising calls and tail calls of fresh functions (or of functions that
  hand back only fresh arguments) count as fresh, while a literal (one shared constant), a parameter
  (through `if`, `cond`, `case`, `when`, `let`, `mv-let`, `bind`, `and`, `or` or `->>`, as `max`, `clamp` or
  a NaN pass-through return one), a local used other than as the result, an unboxed `f64` operand (including
  the value operand of `ffi-write-f64`/`ffi-write-f32`/`f64-vec-set`/`f32-vec-set` and non-shadowed calls to
  pure/`!ffi` module helpers whose target parameter feeds only unboxed `f64` builtins), a struct field or
  container read, `f64` of a float, a call of a user function named like a builtin and every form the
  analysis does not follow do not, and neither does a function with non-`!ffi` effects or one that may
  return a parameter it also uses another way (it could have stored it). A private function that a
  dual-entry function reaches through tail calls keeps the boxed return it has without dual entries unless
  its result is fresh. So a result is `eq` to an argument, to another read of the same field or to another
  return of the same literal exactly when it is under the boxed convention and `alien-eval`. A function that
  binds its worker's name or an `f64` builtin name locally (a parameter, a `let`, `bind`, `mv-let` or
  `lambda` binder, a `match` pattern variable) gets no dual entry. One with no direct call that is never a
  value stays boxed and, when its results are fresh, does not keep its tail callees from returning raw (it
  may hold one frame while they run). At `-O2` on x86-64 the AIR-level inliner takes a thin function's
  worker at its direct calls, so a call site it skips (budget, cold block) still enters the worker rather
  than the boxed wrapper. The worker follows its wrapper and is labelled like a lambda lifted from it, also
  in the parallel fused lowering, so backtraces and `-g` symbols (`<name>.lambda<N>`) show its frames under
  the function's name, and its self tail calls loop to the self-tail header of that name. Dual entries are
  also off for `.xao` units, sandboxes, `--profile` and `--check-contracts`.

<a id="73-register-allocation-shared-mir-allocator-srcxa_air_raaln"></a>
### 7.3 Register allocation (shared MIR allocator, `src/air/xa_air_ra.aln`)

Instruction selection runs **before** register allocation and produces target MIR with virtual registers (MIR is not strict SSA, because x86-64 has 2-address ops and implicit flags). The shared allocator is a **constraint-driven, hole-aware linear scan on post-isel MIR** over a block linearisation (reverse post-order, cold blocks last), with liveness from a backward worklist.

- **MIR operand constraints** (target-supplied per MIR op): `Use(vreg, class|fixed)`, `Def(vreg, class|fixed|tied-to-use-i)` (2-address), `EarlyDef(vreg, class)` (clobbered before inputs end), `Clobber(preg-set)` (`syscall`, `idiv`, `call.rt`), and `FlagDef`/`FlagUse` (CPU flag live ranges).
- **Flag liveness invariant:** no flag-clobbering op (spill offset arithmetic, parallel-copy `add`/`xor`) is inserted between a `FlagDef` and its `FlagUse`.
- **Exact live ranges with lifetime holes:** intervals record the calls, safepoints and clobbering
  instructions they are actually live across ([`xa-air-ra-xp-context`](../src/air/xa_air_ra_live.aln#L1602):
  positions where the vreg has a later use in that block or is live-out), so two values share a register
  whenever their ranges are disjoint, and a value crossing no call may stay in a caller-saved register.
  Pure copies may share their source's register (copy classes), and fixed-operand uses (a variable shift
  count in `rcx`) are soft clobbers the allocator avoids when another register fits.
- **Reserved reload/cycle temps:** each target reserves intra-instruction scratch registers that the
  allocator never assigns, used for spill loads/stores, large-offset materialisation (>32 KiB TC/frame
  offsets on AArch64) and parallel-copy cycle breaking: AArch64 `x16`, `x17` (also veneer temps;
  never live across instructions); x86-64 uses memory operands for spills where legal plus one temp register
  (`r11` outside `call.clo` staging). x86-64 parallel copies break cycles in registers
  ([`xa-air-ra-resolve-parcopy-fp`](../src/air/xa_air_ra_alloc.aln#L237)): a GPR cycle through `r11` unless
  one of its copies is slot-to-slot (which needs `r11` itself; a frame scratch slot then holds the broken
  value), and, in a function without SIMD values
  ([`xa-be-x64-parcopy-fpo`](../src/be/x64/xa_be_x64_peep_b.aln#L153)), a scalar FP cycle through the
  reserved free FP scratch `xmm15` on SysV and Android (`r11` on Win64, where `xmm15` is callee-saved,
  falling back to `fp-tmp` when a cycle has a slot-to-slot copy), with FP slot-to-slot moves through `r11`;
  SIMD cycles keep their 16-, 32-, and 64-byte frame temps (`simd-tmp`, `ymm-tmp`, `zmm-tmp`) and any x86-64
  in-memory FP/SIMD cycle breaks at an FP/SIMD register destination (`xa-air-ra-parcopy-find-reg-pair`) so a
  full-width reload never reads unwritten stack bytes. A GPR value never passes through an XMM register, so
  a `val` keeps its GC-root provenance (R1).
- **Register classes** (supplied by the target):

- **`root`:** callee-saved, `val` only
- **`rawsave`:** callee-saved, raw
- **`scratch`:** caller-saved, any
- **`fp` / `fpsave`:** floats
- **`pinned`:** `hp` `hl` `tc`
- **`reserved`:** reload/cycle/veneer temps

- At a safepoint or call, live `val`s are in `root` registers or GC slots, and live raws in `rawsave`/`fpsave` or the raw area (except across a cold safepoint, an `l.alloc` or on x86-64 and AArch64 a call in a `cold` block, whose slow path spills and reloads live caller-saved registers per the RA save plan; §6.3). Spill slots are typed and recycled; 16-byte SIMD raw slots are tracked separately. SIMD values always spill around calls (only the low 64 bits of AArch64 `d8..d15` are callee-saved).
- Before `h.arena.exit`, the scrub plan zeroes every dead GC slot and root register that may hold an arena pointer (Section 6.1). The TC `mv-roots` are scanned by every collection but never cleared after a receive, so [`rt_arena_exit`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1093) resets them to `nil` before it can rewind the heap over the region.
- **Loop-weighted spill costs and eviction:** every operand, block parameter and edge-copy end of a vreg
  costs its block's weight ([`xa-air-ra-compute-weights-tgt`](../src/air/xa_air_ra_alloc.aln#L963)): 1 in a
  cold block, else `10^(min(d, 4) + 1)` at natural-loop nesting depth `d`
  ([`xa-air-ra-loop-depths`](../src/air/xa_air_ra.aln#L1587); a loop with several latches counts once, and
  an exit path laid out inside a loop counts not at all). When no candidate register is free, the scan first
  moves a lone blocking occupant to another register of its own pool that stays free for the occupant's
  whole life ([`xa-air-ra-lx-reloc-pick`](../src/air/xa_air_ra_live.aln#L2711), for example a `val` into a
  free root register). Failing that, it evicts the occupant with the lowest spill cost per register time it
  frees from the current position, provided that density is no higher than the interval's and its cost is at
  most twice the interval's ([`xa-air-ra-evict-one-w`](../src/air/xa_air_ra.aln#L2507)); a fixed-register
  hint is only a preference and shields no occupant. Inside loops where the raws and the `val`s live across
  no call or safepoint outnumber the registers raws may use, a `val` takes the root registers first
  ([`xa-air-ra-raw-pressure-maxp`](../src/air/xa_air_ra_alloc.aln#L1251)), leaving the caller-saved
  registers to the raws. Elsewhere a `val` whose copy class has a raw member (an `l.val.bits` copy) takes
  only caller-saved register hints and is never relocated into a root register, so the raw copy keeps
  sharing its register.
- Block-parameter edges become parallel copies on MIR edges, resolved by a class-partitioned, cycle-safe
  resolver using the reserved temp. Edge-copy partner maps (`ein`/`eout`) guide coalescing
  ([`xa-air-ra-lx-partner-pick`](../src/air/xa_air_ra.aln#L2096)): among the registers of already allocated
  partners that fit the interval (its candidate class, unclobbered at its crossed positions, free over its
  live ranges), the allocator prefers the one whose copies carry the largest total edge weight, each copy
  weighing its source block's spill weight (so a loop backedge outranks the preheader copy and a hot join
  arm outranks its cold slow-path arms), breaking ties by edge order. A source that dies at its block's last
  position can share a register with the successor's block parameter, so a coalesced backedge copy is a
  self-move the resolver drops.
- **Loop-carried update chains** keep their parameter's register: a single-use `l.fix.word` (a move, or an
  in-place tag mask) prefers its source's register on both targets, AArch64 three-address ALU and float ops
  prefer their first, then second operand's register (soft hints, taken only when the interval fits there,
  that is when the operand dies at the update)
  ([`xa-air-ra-a64-hint-kind`](../src/air/xa_air_ra.aln#L2136)), and on AArch64 (no two-address ties) an
  edge-copy partner outranks those soft hints. When an interval's own hints fail, a lookahead hint
  ([`xa-air-ra-lx-chain-partner-core`](../src/air/xa_air_ra.aln#L2455)) takes the register of the block parameter
  that a value tied to it (transitively) is copied into. An interval live across a call or cold safepoint
  prefers a callee-saved edge-copy partner over a caller-saved tie (no save-plan traffic around the call),
  and a free register that would be a fresh callee-saved one gives way to a free callee-saved register
  already in use ([`xa-air-ra-lx-pick-free-cs-u`](../src/air/xa_air_ra_live.aln#L2690)), so call-free leaf
  functions still take caller-saved registers first and gain no saves.
  `--call xa-air-ra-loop-stats --aln-file-arg <air-l>` reports, per function of an `--emit-air-l` dump and
  per target, MIR-level estimates of the edge-copy moves, the register moves and stack-slot references
  inside hot loop blocks, the slots, the callee-saved registers, the frame size and a loop-weighted move
  cost (gated by [`tests/compiler/codegen/p11_ra_loop_opt_test.aln`](../tests/compiler/codegen/p11_ra_loop_opt_test.aln)).
- Sandbox JIT compiles use a guaranteed `O(N)` single-pass local allocator with no backward liveness fixpoint (§5.6).
- **Constant rematerialization** (`xa-air-ra-remat-*` in
  [`src/air/xa_air_ra_alloc.aln`](../src/air/xa_air_ra_alloc.aln), driven by `xa-be-x64-ra-remat` /
  `xa-be-a64-ra-remat`): an `h.const` of `nil` or of a fixnum whose tagged word is one instruction (a
  sign-extended imm32 on x86-64, one `movz`/`movn` on AArch64) is cloned right before each of its uses when
  its value is live across a call or safepoint, so it takes no root register, GC slot or spill store.
  `f64` constants (`(l.bitcast (type f64) (i bits))`) that one register instruction rebuilds are
  rematerialized too ([`xa-air-ra-remat-f64-p`](../src/air/xa_air_ra.aln#L2111)): `+0.0` on both targets
  (`pxor`, `movi`) and every AArch64 `fmov` 8-bit immediate; before allocation only on x86-64, which has no
  callee-saved FP register, while AArch64 keeps such a constant in a callee-saved FP register unless the
  scan spills it. If the linear scan still spills such a constant, the function is lowered once more with
  the spilled constants rematerialized at their uses, kept only when the frame is no larger (and only while
  the function has at most 48 vregs per rematerialized constant, which bounds the extra allocation time).
  Constants are never pointers, so GC root maps and arena scrub plans only lose entries. On x86-64 arena-free
  functions with a loop, the same retry ([`xa-air-ra-remat-vb-x64`](../src/air/xa_air_ra.aln) and
  [`xa-air-ra-spill-candidates`](../src/air/opt/xa_air_opt_dense.aln)) also clones three cross-block families:
  `(l.val.bits x)` of an owned-`fix` `val` held in a GPR (up to 6 uses when an `i64` spills, freeing the
  copy's register while `x`'s root-map entries only ever hold a fixnum), plus at `-O2` spilled literal
  `(l.cvt.f32.f64 (f imm))` narrowings (lowered via `.rodata` pool loads; no spilled `i64` required) and
  spilled `(l.fix.word x) (attr tag0 t)` aliases of an already-spilled non-`l.val.bits` `i64` (up to 16 uses,
  excluding fact-pinned values and sources simultaneously selected for splitting). Operands of an
  adjacent `l.mul` + `l.umulh`/`l.mulh` pair are never split, so the pair still fuses into one `mul`.
  The sandbox `O(N)` allocator does neither.
- A post-RA checker ([`xa-air-ra-check-result`](../src/air/xa_air_ra_emit.aln#L1145)) independently re-verifies hole-aware crossing and interference over every block.

### 7.4 Runtime ABI descriptors

Each `call.rt` target has a **per-routine descriptor** `(rt-name fixed-arity variadic-p gc-p clobbers entry-kind)`:

- argument registers follow the target's argument order, or the variadic `(argc, argv_ptr)` ABI for routines such as `rt_b_list`, `rt_b_vec`, `rt_b_apply`, `rt_b_funcall` and `rt_b_print`;
- the clobber set defaults to every caller-saved GPR and vector register;
- the GC class lets call sites to proven `nogc` routines skip safepoint flags and avoid forcing a counted frame. A routine that raises or charges sandbox fuel but never allocates can be `nogc`, such as the frameless raw-`f64` reductions `rt_b_f64_vec_dot_u` and `rt_b_f64_vec_sum_u`;
- the fixed arity counts general-purpose argument registers only: an `f64` argument of a raw-scalar entry travels in the first FP register (x86-64 `xmm0`, AArch64 `d0`), so `rt_b_f64_vec_axpy_u ((sc f64) (x val) (y val))` and `rt_fbip_f64_vec_axpy_u` have arity 2 and `rt_b_f64_vec_scale_u ((v val) (sc f64))` has arity 1. H2L calls these entries when the scalar is an unboxed or proven `f64` value, so the scalar is never boxed;
- the entry kind is `call` or `jmp` (tail). Traps lower to `cold` blocks ending in `(trap KIND args)`, then argument moves and a jump to an `rt_err_*` stub;
- call-outs into AIR code (closure calls, pool workers, JIT entry) require root registers to hold GC-safe words at the call-out, and thread and JIT entry stubs zero them, since R4 saves them into GC slots.
- **Shared preserve-all cold soft-FMA leaves (`rt_fma_soft_{f32,f64}_pa`, `rt_fmsub_soft_{f32,f64}_pa`, SysV
  x86-64 `-O2` only, [`src/comp/xa_comp_cnt_bce.aln`](../src/comp/xa_comp_cnt_bce.aln)):** in functions
  without catch/arena regions (`csp-off` bit 4096 clear, so unwind/scrub invariants stay untouched), cold
  scalar `rt_fma_soft_*` / `rt_fmsub_soft_*` CPUID fallbacks are tagged with MIR flag `32768`
  (`csp-xmm012-only`) so RA saves only live `{xmm0, xmm1, xmm2}` inline and records sites with `>= 4`
  eliminated caller-saved GPR or `xmm3..xmm15` saves (`ra-result` slot 18; sites with `< 4` removable saves
  keep direct calls and inline saves). ISel rewrites only those profitable sites to call the shared
  module-level leaf (preserving all 9 caller-saved GPRs including `r11` plus `xmm3..xmm15`, clobbering only
  `{xmm0, xmm1, xmm2, RFLAGS}` with result in `xmm0`, and preserving exact 16-byte SysV stack alignment
  before `call rt_fma_soft_*`), and every linker emits leaves strictly from actual emitted `_pa` references
  (`0` bytes on `-O0`/`-O1`/`-Os`/Win64/freestanding/AArch64/Wasm32; full JIT hosts keep them in
  `rt_jit_symtab` for runtime `-O2` JIT unless built `-Os`).

A handful of hand-written target stubs use the same descriptors: on x86-64, the process start, CLI dispatch, closure call, [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) unwind, parallel/sandbox and SHA-NI trampolines in [`src/xa_comp_mod.aln`](../src/xa_comp_mod.aln); on AArch64, the program builder in `src/be/a64/xa_be_a64.aln`. Every other runtime routine is portable Alien-S v2 (Section 9).

### 7.5 Target register maps

x86-64:

- **args:** rdi rsi rdx rcx r8 r9
- **results:** rax rdx rcx r8
- **closure / code:** r10 / r11
- **hp / hl:** r12 / r13
- **tc:** `gs:` base
- **root:** rbx r14 r15
- **fp link:** rbp
- **scratch:** rax rcx rdx rsi rdi r8-r10
- **reserved:** r11, xmm15 (FP lowering scratch)
- **fp args:** xmm0-7
- **fp loop:** xmm8-14 (caller-saved)

AArch64:

- **args/results:** x0-x7
- **syscall nr / scratch:** x8
- **closure / code:** x9 / x10
- **scratch:** x11-x15
- **veneer:** x16 x17 (never live)
- **platform:** x18 (unused)
- **root:** x19-x22
- **rawsave:** x23-x25
- **hl / hp:** x26 / x27
- **tc:** x28
- **fp link / lr:** x29 / x30
- **fp args:** d0-d7
- **fp scratch:** d16-d29 (and d0-d7)
- **fpsave:** d8-d15 (low 64)

- AArch64 frames keep `sp` 16-byte aligned. Frame record `[fp]=prev fp, [fp+8]=lr`; `N` at `[fp-8]`; GC slots below (4 of them hold the root registers, per R4).
- AArch64 has more callee-saved registers, so float loop state survives calls.
- JIT code calling the runtime may exceed `bl`'s ±128 MiB reach and uses `x16`/`x17` trampolines.

### 7.6 Target-specific routine bodies and CPU features

Runtime routines may carry per-target bodies. The runtime lowerer picks the arm matching the target and falls back to `portable`, the scalar AIR-L version that also serves as the reference behaviour:

```lisp
(routine "rt_w1d_f64_dot_chunk" ((a val) (b val) (start i64) (m i64) (has_avx i64)) -> (f64)
  (attrs noguard)
  (impl
    (x86-64 ...)     ; tail-calls the AVX2+FMA or SSE2 kernel
    (aarch64 ...)    ; 128-bit NEON kernel
    (portable ...))) ; scalar 16-accumulator FMA loop
```

- The runtime sets feature flags at startup: `rt_has_avx2_fma` (CPUID + XGETBV on x86-64, so AVX state is OS-enabled) and `rt_has_sha_ni`. On AArch64, `rt_has_avx2_fma` is the constant `1`, because 128-bit NEON with FMA is baseline.
- Hot routines read the flag once and branch to a 256-bit AVX2+FMA path or a 128-bit SSE2 path on x86-64; the same `v.*` ops lower to 128-bit NEON on AArch64. The AVX2+FMA and NEON `f64-vec-*` kernels share one FMA reduction order, and reductions over vectors of at least 128 KB use a fixed 4-chunk split, so results match bit-for-bit; the SSE2 fallback may differ in the last bits ([Language Guide: Numeric & Vector Semantics](language-guide.md#numeric--vector-semantics)).
- `l.cpu.has FEATURE` exposes the same tests to AIR-L code.

---

## 8. Memory Model and Atomics

Plain accesses are unordered between threads (like C11 relaxed, but with no tearing of aligned words).

- **load.acq:**
  - **x86-64:** mov
  - **AArch64:** ldar
- **load.sc:**
  - **x86-64:** mov
  - **AArch64:** ldar
- **store.rel:**
  - **x86-64:** mov
  - **AArch64:** stlr
- **store.sc:**
  - **x86-64:** xchg
  - **AArch64:** stlr
- **cas.acqrel:**
  - **x86-64:** lock cmpxchg
  - **AArch64:** casal / LL-SC
- **xadd.acqrel:**
  - **x86-64:** lock xadd
  - **AArch64:** ldaddal / LL-SC
- **xchg.acqrel:**
  - **x86-64:** xchg
  - **AArch64:** swpal / LL-SC
- **xbor.acqrel / xband.acqrel (`i32` or `i64` only, effect mask `read|write|sync`, explicit `(ord ...)` required):**
  - **x86-64:** `lock cmpxchg` retry loop (32-bit dword or 64-bit qword)
  - **AArch64:** LSE `ldsetal` / (`mvn w` or `mvn x`) + `ldclral`, or ARMv8.0 `ldaxr` + `orr`/`and` + `stlxr`
  - **Wasm32:** single-threaded read-modify-write (`i32`/`i64` load + `or`/`and` + store)
- **fence.sc:**
  - **x86-64:** mfence
  - **AArch64:** dmb ish
- **spin-hint:**
  - **x86-64:** pause
  - **AArch64:** yield

- `load.sc` is never `ldapr`. An acq_rel RMW is **not** a StoreLoad fence on AArch64: where code relies on a `lock` op as a full fence (Dekker or futex-waiter patterns), the runtime writes RMW + `fence.sc`. On a failed compare-and-swap, `l.cas` follows C11/Linux `cmpxchg` acquire-on-failure semantics (`casal` performs an acquire load without a trailing release/full fence on mismatch); callers requiring a full StoreLoad fence after a CAS emit `fence.sc` explicitly.
- **AArch64 LSE & CRC32 selection (compile-time)**:
  - Baseline AArch64 (`aarch64-linux`, `aarch64-linux-android`, and `aarch64-apple-ios` with `--minos < 26`, including default `16.0` for A9 iPadOS 16 and `17.x`/`18.x` for A10/A10X iPadOS 17/18) defaults to ARMv8.0 LL/SC loops (`ldaxr`/`stlxr`).
  - ARMv8.1-A LSE atomics (`casal`/`ldaddal`/`swpal`/`ldsetal`/`ldclral`) auto-enable on `aarch64-apple-darwin`, `aarch64-apple-ios-sim`, and `aarch64-apple-ios` with `--minos >= 26` (Apple A12+ floor matching Apple Clang).
  - Pass `--a64-lse` (or `ALIEN_A64_LSE=1`) to force LSE, or `--no-a64-lse` (or `ALIEN_A64_LSE=0`) to force ARMv8.0 LL/SC on any AArch64 target (CLI flags override `ALIEN_A64_LSE`).
  - Static ARMv8.0 CRC32 (`rt_has_sse42=1`) requires `aarch64-apple-darwin`, `aarch64-apple-ios-sim`, or `aarch64-apple-ios` with `--minos >= 17` (A10+ floor; iOS `< 17` uses software CRC32C, `rt_has_sse42=2`, for A9/A9X safety).
- **Ordering obligations the runtime makes explicit** (each is an ordered AIR op, never an x86-64 TSO assumption):
  1. spinlock unlock → `store.rel`
  2. mailbox push CAS → release; drain xchg → acquire
  3. pool job generation and descriptor reads → `load.acq`
  4. double-checked init (pool init, [`rt_multicore_active`](../src/be/a64/xa_be_a64_prog_a.aln#L178), [`rt_const_frozen`](../src/be/a64/xa_be_a64_prog_a.aln#L178)) -> acquire/release
  5. future or result publish before a counter bump or futex wake → release; joiner → acquire
  6. refcount decrement → acq_rel before free
  7. `lock` ops used as full fences near futex wait/wake → RMW + `fence.sc`
  8. symbol interning: inserts run under [`rt_sym_lock`](../src/be/a64/xa_be_a64_prog_a.aln#L178) while lookups read the table lock-free -> `store.rel` publish and `load.acq` reads (never `load.vol`, which does not guarantee optimizer dependency preservation)
  9. perm-heap objects ([`rt_perm_alloc`](../src/air/rt/xa_air_rt_w2_par_lock.aln#L30), frozen
     [`spawn`](api-reference.md#os-thread-actors--distributed-tcp-nodes) arguments, a top-level `--jit-aln`
     unit's constants frozen via [`rt_w2s_freeze_chain_gc`](../src/xa_air_rt_w2_sb.aln#L705) on first
     [`rt_w2p_enter_multicore`](../src/air/rt/xa_air_rt_w2_par_lock.aln#L55) or via
     [`rt_w2s_jit_init_freeze`](../src/xa_air_rt_w2_sb.aln#L715) when already multicore) published to other
     threads -> release/acquire
  10. JIT code handed to another thread: the consumer runs `isb` (or `membarrier` SYNC_CORE) before executing it
  11. error/sandbox lock release ([`rt_sb_unlock_locks`](../src/air/rt/xa_air_rt_w2_sb_iso.aln#L28)) unlocks [`rt_perm_lock`](../src/be/a64/xa_be_a64_prog_a.aln#L178), `rt_sym_lock` and the pool locks (`TC+432` bits) -> `store.rel`, and pool scratch-heap publication is ordered the same way
- JIT on AArch64: after writing code, `dc cvau` / `dsb ish` / `ic ivau` / `dsb ish` / `isb` over the range (line sizes from `CTR_EL0`, `l.icache.flush`), then the W^X `mprotect`.

---

## 9. The Runtime in Alien-S v2

The whole runtime (GC, allocator, numerics, collections, strings, SIMD kernels, I/O, actors, pools, sandbox, JIT) is written in **Alien-S v2**, a privileged dialect compiled by [`src/air/rt/xa_air_rt.aln`](../src/air/rt/xa_air_rt.aln) straight to AIR-L:

- Locals are typed virtual registers, for example `(let ((has_avx i64 (load i64 (i64->ptr (sym-addr "rt_has_avx2_fma")) 0))) ...)`. Routines never name machine registers.
- GC-ness is computed, not declared: the allocator spills `val`s around safepoints (R1-R4) and rejects live `ptr`s across them (P1).
- Heap bumps, TC slots and the pinned registers are AIR-L ops (`l.alloc`, `l.tc.load`/`l.tc.store`, `l.hp.get`/`l.hl.set`).
- System calls are `(sys NAME args...)`, mapped through the target table (§9.1).
- Tail calls between routines are explicit (`(tailcall "rt_w1x_f64_add_sse" dp pa pb n)`).
- The collector itself (`rt_gc`, copy and scan loops) runs with no `val` locals (raw `ptr`/`i64` only) in an `N = 0` frame.
- **Typed Alien-S** ([ALIEN-S.md](alien-s.md)) is a no-GC typed subset (`i64`, borrowed byte slices, checked `at`/`put!`) that `xa-air-rt-s-expand` turns into ordinary `routine` forms, for leaf routines that should read like Alien.
- **x86-64 templates.** The generated shards
  `src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl_{core,num,data,sys,sb,par,pal}.aln`, read through
  [`src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln`](../src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln), hold every
  portable runtime routine preassembled for x86-64 (including Typed Alien-S leaves and `-O2` GC-slot
  variants) as static string tables, so normal x86-64 compiles and cold C-VM bootstraps never re-lower the
  runtime. One self-contained shard per portable runtime source module keeps an edit to one runtime module
  out of the other shards. The region between a shard's `BEGIN GENERATED` / `END GENERATED` markers is
  generated from the live backend by `make templates`, which rewrites only the shards whose bytes changed
  (`make templates-check` verifies they are fresh); never edit or merge one by hand, and regenerate after
  any change to the runtime, the AIR pipeline or the x86-64 kit (the runtime self-tests fail while a shard
  is stale).
- Runtime modules are checked by the same verifier as user code, with privileged ops allowed (`xa-air-verify-mod-opts`).

### 9.1 System interface

The runtime uses the asm-generic syscall set, which exists on both targets:

- **open:** openat
- **stat / lstat:** newfstatat / statx
- **poll:** ppoll
- **dup2:** dup3
- **fork:** clone(SIGCHLD)
- **mkdir / unlink:** mkdirat / unlinkat
- **chmod:** fchmodat
- **arch_prctl:** per-target TLS stub

- `l.sys` abstracts names, **argument order** (`clone` tls/child_tid order differs on arm64) and **struct layouts** (`struct stat`: `st_mode` at 24 on x86-64, 16 in the generic layout). `dup3` fails when old == new.
- Flag values: CLOEXEC/NONBLOCK/CREAT/TRUNC match; `O_DIRECTORY`/`O_NOFOLLOW` differ, so they come from the target table.
- seccomp: `AUDIT_ARCH` (x86-64 `0xC000003E`, AArch64 `0xC00000B7`), syscall numbers **and** argument checks in the whitelist come from the target table.

---

## 10. Passes

- **Inline Optimization-Bailout Observation ([`src/comp/xa_opt_notes.aln`](../src/comp/xa_opt_notes.aln)):** When `--opt-notes` or `--fail-on-opt-fallback` is active, the eight `-O2` passes (`sroa`, `ipa`, `licm`, `loop_vec`, `loop_slp`, `bw`, `pwf`, `wide_simd`) record deterministic per-function bailout notes inline during the real compile with `0 B` emitted binary overhead (see [`docs/designs/compiler/alien-opt-notes-design.md`](designs/compiler/alien-opt-notes-design.md)).

- **AST (`-O2`):**
  - **Module:** [`src/comp/xa_comp_o2.aln`](../src/comp/xa_comp_o2.aln)
  - **Passes:** constant folding and short-circuit simplification, dominating pure-call/pure-read CSE, copy propagation, trap-free total-function DCE, call-count-guided inlining and 1-level self-recursive peeling, SRA for [`cons`](api-reference.md#pairs--lists-15)/`vec`/structs, slice fusion, `mv-let` of `values` to `let`, interprocedural BCE ranges, `noalloc` and total-function tables, FBIP linear-ownership tables
- **Lowering:**
  - **Module:** [`src/air/xa_air_lower.aln`](../src/air/xa_air_lower.aln)
  - **Passes:** self-TCO to loop jumps, closed-world `def-` parameter and return guard elision (including proven nullable, tuple and future kinds), the unboxed `f64` internal calling convention and dual entries for exported `f64` functions (§7.2), ADT parameter guards as direct branches, dense/balanced-BST `case` switches and perfect-hash symbol `case`, raw `f64`/`i64` struct fields (unchecked unboxed reads, also behind a struct guard that stays), FBIP reuse ops from `!T` and linear ownership, `rt_tail_guard` classification, interprocedural effect fixpoint, result-count inference
- **AIR-H:**
  - **Module:** [`src/air/opt/xa_air_opt.aln`](../src/air/opt/xa_air_opt.aln), [`src/air/opt/xa_air_opt_sroa.aln`](../src/air/opt/xa_air_opt_sroa.aln), [`src/air/opt/xa_air_opt_ipa.aln`](../src/air/opt/xa_air_opt_ipa.aln), [`src/air/opt/xa_air_opt_ipa_ret.aln`](../src/air/opt/xa_air_opt_ipa_ret.aln)
  - **Passes:** bounded inlining (known-closure specialization at `-O2`), `-O2` interprocedural HOF
    specialization and return-value SROA (unboxed `f64` return slots included), `-O2` scalar replacement of
    non-escaping fresh records (SROA), constant-tag dispatch threading and `f64` box forwarding, passthrough
    and fact-based jump threading, fact propagation and check elision, availability-based GVN (including
    proven-fixnum comparisons and immutable string byte reads), read-only PRE, constant folding,
    unreachable-block pruning, DCE, and further fact rounds while threading, folding or pruning changes the
    CFG
- **Legalize:**
  - **Module:** [`src/air/xa_air_lower.aln`](../src/air/xa_air_lower.aln), [`src/air/opt/xa_air_opt_pwf.aln`](../src/air/opt/xa_air_opt_pwf.aln)
  - **Passes:** consumed-builder `strbuf-to-str` freeze-site validation, tag/kind checks to word tests, inline fixnum fast paths with cold generic slow paths, unboxed loop-carried and join `f64` block parameters, boxing elision, vector shape facts (dominator-tree CSE of length and constant-index reads; proven plain vectors with known in-bounds indices use unchecked reads)
- **AIR-L:**
  - **Module:** [`src/air/opt/xa_air_opt.aln`](../src/air/opt/xa_air_opt.aln),
    [`src/air/opt/xa_air_opt_kb.aln`](../src/air/opt/xa_air_opt_kb.aln),
    [`src/air/opt/xa_air_opt_licm.aln`](../src/air/opt/xa_air_opt_licm.aln),
    [`src/air/opt/xa_air_opt_loop.aln`](../src/air/opt/xa_air_opt_loop.aln),
    [`src/air/opt/xa_air_opt_loop_vec.aln`](../src/air/opt/xa_air_opt_loop_vec.aln),
    [`src/air/opt/xa_air_opt_loop_vec_u8.aln`](../src/air/opt/xa_air_opt_loop_vec_u8.aln),
    [`src/air/opt/xa_air_opt_loop_slp.aln`](../src/air/opt/xa_air_opt_loop_slp.aln),
    [`src/air/opt/xa_air_opt_loop_bw.aln`](../src/air/opt/xa_air_opt_loop_bw.aln),
    [`src/air/opt/xa_air_opt_pwf.aln`](../src/air/opt/xa_air_opt_pwf.aln)
  - **Passes:** kind-contradicted guard folding, exact `f64` constant folding and power-of-two division
    strength reduction, known-bits folding (constant-table bounds checks, decided comparisons, tagged
    shift/mask chains), strength reduction, jump threading, CFG/parameter simplification, availability-based
    GVN (arithmetic, shift, width-change, bitcast and float ops included), repeated-condition diamond
    fusion, pruning, DCE, allocation coalescing, cold-path `f64` box sinking (unboxing-read forwarding, loop
    memo edges), branchless `f64` min/max fusion, register-pressure-budgeted natural-loop invariant code
    motion, `-O2` nested fact propagation, affine and writable loop BCE versioning, 128-bit SIMD
    auto-vectorization, IV strength reduction and counted-loop unrolling, straight-line bounds-check window
    versioning, packed-put writable flags (carried across loop back edges), effect fixpoint
- **MIR + RA:**
  - **Module:** [`src/air/xa_air_ra.aln`](../src/air/xa_air_ra.aln)
  - **Passes:** RPO linearization (cold last), backward liveness with packed bitmask fast paths, hole-aware linear scan, small-constant rematerialization, parallel-copy resolution, frame layout and arena scrub plans, post-RA check
- **x86-64:**
  - **Module:** [`src/be/x64/xa_be_x64.aln`](../src/be/x64/xa_be_x64.aln)
  - **Passes:** streaming peephole (constant and copy propagation across forward edges, redundant compare/test/move/reload/store removal, copy+load folding, `lea`/SIB folding, branch cleanup), cold-safepoint `l.alloc` and cold-block calls, masked jump-table indexing, optimistic frameless emission with framed retry, `-O2` running GC-slot counts
- **AArch64:**
  - **Module:** [`src/be/a64/xa_be_a64.aln`](../src/be/a64/xa_be_a64.aln)
  - **Passes:** fused compare-and-branch, branch-to-select conversion, short loop rotation (disabled in the presence of jump tables), scaled-address folding, redundant frame reload removal, four-slot GC root initialization, jump tables, far-branch widening

- **Scalar replacement of aggregates** ([`xa-air-opt-sroa-fn`](../src/air/opt/xa_air_opt_sroa.aln), at the
  start of the per-function AIR-H pipeline, so after module-level inlining, only on `loop-opt` functions): a
  fresh raw `i64`/`f64` struct (`l.alloc` of subtag 152 or 120 with its in-block `l.store`s and single
  `l.tag`), boxed struct, tuple or ADT payload (`h.vec.new`) or pair (`h.cons`) is replaced by the SSA
  values stored into it when its value, its `h.refine` / `h.check` results and every block parameter all of
  whose incoming arguments are aliases of it are used only by constant-offset field reads (`l.load` of a
  stored slot with the stored type, `h.car`/`h.cdr`, `h.vec.ref` with a known index), header and length
  reads, and kind or nil tests, decided exactly as H-to-L lowers them (`vec` holds for a raw struct).
  Any other use (a return, any call, a store of the record, an identity `h.eq`, a merge at a block parameter
  with a value that is not a fresh record of the same shape, `h.vec.set`) keeps the allocation.
  Header, field and length facts of the candidates also decide branches (the accessor slow paths, a `match`
  on the ADT tag), and uses in blocks only decided edges reach do not count: until a record escapes, no read
  of it can disagree with its stores, so those blocks never run and are dropped. Candidates whose escaping
  use survives leave the set until a fixed point, and up to four rounds replace a record that only escaped
  into another record's fields (a `Point` inside a `Rect`). To feed it, the AIR-H inliner also admits `-O2`
  user callees that reference boxed `f64` literals or call the scalar boxing/checked-read slow-path runtime
  routines of typed struct code, and clones their `trap` exits when those are all `cold` (typed-parameter
  unboxing), when the callee returns a record it allocates (a constructor or wrapper), or when it has at
  most 40 instructions (`xa-air-opt-sroa-inl-kinds`); generated accessors keep their out-of-line cold error
  call. Imported module functions are ordinary candidates there, so exported constructors, wrappers and
  consumers of other modules inline in whole-program `-O2` builds (the defining module still emits them;
  `--xao-cache` builds reject `-O2`).
- **Phi-group SROA** (same pass, `loop-opt` functions only): a group of block parameters is scalarized when
  every incoming edge argument of every member is either a fresh record of one exact shape (kind, pointer
  tag, header and slot types) or another member of the group, found as a greatest fixed point over the
  parameter graph. The group may be loop-carried or acyclic (an `if` or `match` whose arms each build the
  record, such as a `Result` built in both arms); only a loop-carried group may be fed by an unknown entry
  value (see the loop versioning below). Each member becomes one scalar parameter per varying field (`val`,
  `i64` or `f64`), slots every feeding record stores the same symbol or fixnum constant into stay constants
  (so the accessor's struct symbol check folds), every edge passes the field values instead of the pointer,
  and the feeding allocations and their stores disappear. The escape rules are the ones above, applied to
  the members and their feeding records together: any escaping use (a return at loop exit, a call, a store,
  an identity `h.eq`, an `h.case` target argument, an edge into a parameter outside the group) drops the
  whole group. Loops whose state enters from the function's parameters (every tail-recursive `-O2` loop) are
  versioned first (functions up to 400 instructions without handlers or instruction-level block targets): a
  loop through the entry block gets a fresh entry block, and each entry edge feeding an unknown value to a
  group parameter runs a guard chain (kind test, exact header word, constant slots) that loads the fields
  into a fresh copy and enters the loop, while a failed guard enters a renamed copy of the original loop, so
  ill-typed or foreign values keep their exact behavior. The versioned function is kept only when SROA then
  replaces every copy; nested records (a `rect` of two `pt`s) extend the guard chains of the same invocation
  for the fields an earlier copy loaded.
- **`f64` box forwarding** ([`xa-air-opt-sroa-fn-dk`](../src/air/opt/xa_air_opt_sroa.aln), right after SROA
  on `loop-opt` functions without catch or arena regions; the backends pass the module's data kinds, so
  boxed `f64` literals count as proven `f64`): inlining a `def-` whose `f64` parameters and result use the
  raw calling convention leaves an `h.f64.box` / `h.f64.unbox` round trip at every bound argument and at the
  result join, and SROA leaves the same pairs on scalarized `f64` fields. An `h.f64.unbox` whose operand is,
  through `h.check` / `h.refine` aliases, an `h.f64.box` of a raw value reads that value (exact for every
  bit pattern, signed zeros and NaN payloads included); when the boxed value is itself an unbox of a value
  whose raw payload H-to-L keeps in a register in every block (a join or loop parameter, a constant, a box
  or an `f64` arithmetic or vector-read result), the unbox reads that value instead and stays in its block.
  A re-box `(h.f64.box (h.f64.unbox v))` of such a proven `f64` value is replaced by `v` only when no use
  can observe the new box's identity: every use, followed through aliases and block parameters, unboxes it,
  reads its payload, passes it to an `f64` arithmetic, ordered-compare or conversion routine or a generic
  numeric op, stores it as the lane value of a packed `f64` / `f32` setter (which reads only the payload),
  or tests its kind; a join or loop parameter of a block reachable from entry (along terminator RPO) that
  every reachable incoming edge feeds a proven `f64` (a greatest fixpoint over the reachable parameter
  graph, excluding unreachable blocks and dead cycles, in functions without `h.case`, catch or handler
  blocks) counts as proven. A box that is returned, passed to a call, stored, consed, compared by `eq` /
  `equal`, or merged into a parameter with any other use keeps its allocation, and so does a box or
  parameter with a `unique` or `young` fact, or any box whose forwarding would cause an `f64` payload load
  (including through `h.refine` chains) to violate the verifier's constant-offset window. Boxes left without
  uses, and unboxes of proven `f64` values left without uses (they cannot trap), are deleted.
  A re-box of a function argument, field read or call result stays: H-to-L elides it and reuses its unboxed
  register, which beats reloading the boxed value in every block. An inline raw box
  (`l.alloc (i 16) (i 4312)`, its payload store at offset 8 and `l.tag` 5, as a raw-f64-struct field read
  emits it) whose pointer has no other use is first rewritten as `h.f64.box`, so the boxes of scalarized
  raw-struct fields forward the same way. An inlined `max-f`, `min-f` or `clamp` therefore reaches `l.fmin`
  / `l.fmax` fusion with raw operands, and a hot loop over inlined `lerp`, `clamp` or `V3` helpers allocates
  nothing per iteration ([`bench/f64_inline_bench.aln`](../bench/f64_inline_bench.aln)).
- **Escape-free local closure devirtualization** (module level, before the AIR-H inliner, `loop-opt` callers
  only): an `h.clo.new` of a known lambda whose value (directly or through block parameters every edge feeds
  with it) is only the callee of `rt_b_funcall`, `call.clo` or `tailcall.clo` with the lambda's exact arity
  and semantic-free attributes (`pure`, `cap`, `ret-guard any`), or an argument of a known small
  higher-order function that itself only calls it that way, is replaced: the lambda is copied with its
  captures as leading parameters (every `l.clo.self` capture load reads them; any other closure use rejects
  it), each call site calls the copy directly with the captured operands (a higher-order callee is
  specialized for the closure and inlined first), every copy is inlined, and the dead closure allocation is
  dropped. A function is left unchanged when any copy would stay out of line, and a tail site is only
  rewritten for a lambda without tail calls.
- **R8 `noguard` leaf passes ([`src/air/opt/xa_air_opt_r8.aln`](../src/air/opt/xa_air_opt_r8.aln)):** For
  `noguard` functions, runs canonical 8B+1B copy/zero-fill 16B SSE2 SIMD acceleration with disjointness
  guard and copy+zero scheduling (`xa-air-opt-r8-memloop-fn`, skipped on
  freestanding/ISR/`no-loop-vec`/`opt-size`), intra-block indexed `l.loadx`/`l.storex` folding
  (`xa-air-opt-r8-fold-idx-mem-fn`), intra-module constant-argument cloning for loopy `no-tc` leaves
  (`xa-air-opt-r8-constprop-mod`, skipped on freestanding modules), leading bitfield-extract sinking into
  single-pred cold children (`xa-air-opt-r8-sink-extract-fn`), duplicate constant-return merging and `<= 0`
  cold sinking (`xa-air-opt-r8-cold-ret-fn`), and branchless `if (c) x += 1` conversion
  (`xa-air-opt-r8-ifconv-inc-fn`).
- **Interprocedural HOF specialization & return-value SROA**
  ([`xa-air-ipa-spec-hof`](../src/air/opt/xa_air_opt_ipa.aln) and
  [`xa-air-ipa-ret-sroa`](../src/air/opt/xa_air_opt_ipa_ret.aln), module level, `loop-opt` callers only):
  Pass A (`xa-air-ipa-spec-hof`, up to 2 rounds before the AIR-H inliner) clones eligible higher-order
  callees (including looping and self-recursive helpers, `<= 180` insts, `<= 4` clones/callee, `<= 24`
  clones/module total across rounds) for known local closures (`0..4` non-unique captures) at both `call`
  and `tailcall` sites, replacing `call.clo`/`tailcall.clo`/`rt_b_funcall` and self-recursive calls with
  direct calls to the lambda (or its capture-unpacked copy) and dropping dead `h.clo.new` allocations so the
  subsequent inliner can splice the lambda into the callee body. Pass B (`xa-air-ipa-ret-sroa`, right after
  the AIR-H inliner) specializes the `val` returners (`<= 600` insts, cyclic helpers included) that a
  `loop-opt` function calls. Their return sites are `ret` terminators and the `jump`s into empty return
  joins; a `tailcall` with no attributes forwards to its target, whose spec must agree (a fixed point over
  forwarders). When every site returns a fresh record of one shape (a pair, a tuple or ADT payload of `1..8`
  elements, or a raw `i64` / `f64` struct of `1..4` fields), each field gets a class: a constant agreed on
  by every site (not returned), a proven fresh `f64` box on every site (returned as a raw `f64` lane), a raw
  struct word, a `mix` field that holds a fresh `f64` exactly on the sites whose constant tag is one of up
  to 4 tags (a `val` lane plus an `f64` lane, as in `(Ok x)` against `(Err msg)`), or a plain `val` lane.
  Otherwise a slot that every site fills with a fresh `f64` box (an `h.f64.box`, an `f64` arithmetic or
  vector read) returns raw. A box that already exists (a parameter or field passed through) stays boxed,
  since unboxing it would only add a re-box at the call site. The clone returns `1..4` GPR-class and up to 4
  `f64` lanes, which every backend returns in registers (x86-64 `rax`/`rdx`/`rcx`/`r8` and `xmm0..3`,
  volatile under both SysV and Win64; AArch64 `x0..x3` and `d0..d3`; wasm32 native multi-results).
  A call site rebuilds the record from the lanes in place (re-boxing `f64` fields); a `mix` record rebuilds
  through a tag dispatch whose arms each build the record with a constant tag, so the caller's `match`
  folds, which needs a destination that does not escape and a caller without handlers, catch or arena
  regions or `h.case`. Up to 64 clones and 24000 cloned instructions per module are made, call sites in
  loops first, and clone bodies are rewritten as callers too.
- **Known-fixnum IPA specialization & direct-TC overflow arguments**
  ([`xa-air-ipa-spec-fixnum`](../src/air/opt/xa_air_opt_ipa.aln),
  [`xa-be-x64-fwd-imm-ovf-stores`](../src/air/opt/xa_air_opt_ipa.aln), and
  [`xa-be-x64-tc-ovf-leaf-fwd`](../src/air/opt/xa_air_opt_ipa.aln), `-O2`): `xa-air-ipa-spec-fixnum` clones
  pure single-return callees whose entry block has at least two `h.check (kind fix)` parameter guards and
  zero incoming CFG predecessors into private workers carrying `"fix"` parameter facts (up to 64
  clones/module), rewriting eligible direct `call` sites whose corresponding arguments are provably `"fix"`
  while keeping dynamic/untyped calls on the original checked entry. On x86-64,
  `xa-be-x64-fwd-imm-ovf-stores` folds caller spilled signed-32-bit immediates directly into `tc_store_imm`
  (`op 150`) stores into `tc[512..]`, and `xa-be-x64-tc-ovf-leaf-fwd` eliminates eager
  `tc[512..] -> [rbp-k]` prologue copies in acyclic, call-free, uncounted leaves (gated by a fail-closed
  `rbp` opcode allowlist) by reading overflow arguments directly via `tc_load` (`op 70`).
- **Constant-tag dispatch threading & Result-arm region-parameter lifting**
  ([`xa-air-sroa-tt-clean`](../src/air/opt/xa_air_opt_ipa_ret.aln) and
  [`xa-air-sroa-tt-try-lift`](../src/be/xa_be_leaf_unwind.aln), run by `xa-air-opt-h-fn-dk` on `loop-opt`
  functions after their first AIR-H pipeline round, which then reruns SROA, box forwarding and the pipeline
  on a threaded result): a join that merges records SROA has split, or a Pass B dispatch, still merges the
  payload box of one arm with the other arms' values. An edge whose arguments decide every `br` of the
  blocks after its target (each later block has the previous one as its sole predecessor and holds only
  constants and `h.eq` / `h.ne` tests) is retargeted to the block the decided branches reach when neither
  the skipped chain nor the target holds a loop header (functions of at most 600 blocks without handlers, up
  to 8 edges). When no block reachable from the target without re-entering the skipped chain reads a value
  the chain defines (in an instruction, a terminator or a `len-of` parameter fact), the edge threads
  directly; when reachable blocks read up to 4 safe (non-unique, non-`len-of`) join parameters, every
  predecessor of the target lies inside the skipped chain, and the target dominates every reading block,
  `xa-air-sroa-tt-try-lift` lifts those payload parameters onto the target block so the threaded edge passes
  the outside value directly (with per-target cached single-BFS analysis). Block parameters of blocks left
  with one predecessor are then replaced by its edge arguments (fact-free parameters only; every chain of
  such replacements is resolved to its final operand first, however long), and constant folding and pruning
  drop the dispatch arms that became dead, so the payload reaches its consumer directly and box forwarding
  removes the box: a hot `match` on a `Result` built in two arms, or returned by a Pass B clone, allocates
  nothing. The module optimizer behind `--emit-air-l` (`xa-air-opt-h-mod`) runs the same per-function
  pipeline (`xa-air-opt-h-fn-dk-lit`), so the dump shows the code native lowering emits.
- **Small fixed-size `f64-vec` inline gating & SROA**
  ([`xa-air-sroa-f64v-inl-dk`](../src/be/xa_be_leaf_unwind.aln) and
  [`xa-air-sroa-f64v-fn`](../src/be/xa_be_leaf_unwind.aln), run right before `xa-air-sroa-bx-fn` on
  `loop-opt` functions without handlers or catch/arena regions): small non-`-Os`/non-`--wasm-compact` `-O2`
  callees (`<= 16` blocks, `<= 120` instructions) whose `rt_b_f64_vec_make` sites all use constant lengths
  in `[0, 16]` qualify for caller-gated AIR-H inlining alongside `rt_b_f64_vec_ref`/`len`/`set`.
  Non-escaping fixed-size `f64-vec` chains (strictly linear `rt_fbip_f64_vec_set` verified across
  `h.check`/`h.refine`/param aliases, or COW `rt_b_f64_vec_set`) with constant-index `rt_b_f64_vec_ref` /
  `rt_b_f64_vec_len` / `h.is` / `h.null?` uses are scalar-replaced (including under `-Os` and
  `--wasm-compact`) with unbounded O(N) path-compressed substitution resolution, while any `f64-vec-ref`
  whose destination may have its `eq` box identity observed is rewritten to `h.f64.unbox` + `h.f64.box` to
  preserve `-O1 == -O2` `eq` semantics. Multi-predecessor join phis whose constant-index reads stay in one
  dominated block split into `(kind f64)` lane parameters under non-`-Os`/non-`--wasm-compact` `-O2` (with a
  trap-order-preserving `U_cold`/`U_join` bridge and `(cold)` edge-trampoline splitting for multi-successor
  cold predecessors).
- **Leaf-loop inlining, generalized `pair-first`, and post-join string-byte bypass** (Passes C, D, and E in [`src/air/opt/xa_air_opt_ipa_ret.aln`](../src/air/opt/xa_air_opt_ipa_ret.aln)):
  - **Pass C** ([`xa-air-opt-h-inline-leaf-loops-fns`](../src/air/opt/xa_air_opt_ipa_ret.aln#L1723), `-O2`, 2 rounds in `xa_air_opt_airh.aln`): inlines small pure (`caps == 0`, zero calls, zero allocations, zero stores) cyclic leaf loops directly into callers after checking caller argument facts and callee return-fact coverage.
  - **Pass D** ([`xa-air-opt-l-pair-first`](../src/air/opt/xa_air_opt_ipa_ret.aln#L1815), AIR-L): extends pair-first tag-check specialization from function entry block `0` to all loop headers, halving per-iteration tag checks in inlined and inner list-traversal loops.
  - **Pass E** ([`xa-air-opt-l-str-bypass-fn`](../src/air/opt/xa_air_opt_ipa_ret.aln#L2463), AIR-L via `xa_air_opt_airl_b.aln`): threads preloaded immutable string-byte reads past hot parser join blocks with a cold fallback to the join, paired with immutable string `+6`/`sar+d` BCE windowing (`src/air/opt/xa_air_opt_loop_bw.aln`).
- **Read-only PRE (partial redundancy elimination)**: If AIR-H GVN/jump threading changes CFG edges, the optimizer can reuse an available first instruction on some incoming edges and compute it only on the others. This is limited to `h.str.byte`, `h.str.len`, `h.vec.len`, `h.car`, and `h.cdr`, subject to edge and operand checks.
- **Known-bits folding** ([`xa-air-opt-kb-fn`](../src/air/opt/xa_air_opt_kb.aln), right after
  kind-contradicted guard folding): a forward walk over live edges gives every `i64` value an abstract
  value, `(src s m lo hi)`: bit `j` of the value is bit `j + s` of SSA value `src` (sign-extended past
  bit 63) masked by the possible-ones word `m`, within signed bounds `lo`..`hi`. Masks, constant shifts,
  `l.rotr32` (exact constant tracking for downstream folds when both operands are constant, otherwise
  `[0, 4294967295]`), and bounded non-negative variable `l.shl` (`0 <= lo_b <= hi_b <= 60` with
  `hi_a * 2^hi_b <= 2^62 - 1`, eliminating redundant `u8-vec-set` range guards on bitset masks like
  `(fxshl 1 (fxand p 7))`) are bounded cleanly; add, sub, mul, or, xor and the narrow extensions are bounded
  conservatively (an add or product that may wrap gets no bounds); `l.fix.word` is `AND -8`; a fixnum
  `h.const` is its tagged word; and the length word `(l.load (type i64) s (i 6))` of a string literal is its
  byte length, from the `(attr slen N)` lowering puts on every literal's `h.const` (inlined copies keep it).
  A join keeps a bitfield's source only when every incoming edge agrees on source, shift and mask.
  Loop headers and other back-edge targets are always live, and they, handler blocks and `h.case` /
  `h.catch.enter` targets (pre-scanned before the walk) start from their declared facts. A comparison the
  abstract values decide becomes a `b1` constant and a `br` on it becomes a jump, the orphaned blocks being
  pruned at once so the CFG matches the walk's live edges (so `(byte tbl (fxand x 255))` on a 256-byte
  literal reads without its bounds check, while an index that can reach `len - width + 1`, a possibly
  negative index or a non-string base keeps its checked path). A value whose abstract value is a
  fixnum-sized constant becomes that constant, and an and/shift chain whose dying links cost more than its
  canonical form is rebuilt as at most one shift and one fixnum-range mask of its source, which removes the
  untag/retag pairs of tagged fixnum arithmetic (`sar 3; sar k; shl 3; and m` becomes `sar k; and m`);
  a tagged result always ends in a tag-clearing mask or a left shift by 3 or more, the fixnum witness the
  MIR verifier's GC-root rule R1 needs. Functions with no string-literal length load, no link fed by another
  link and no comparison decided by the instructions just before it are skipped.
- **Demanded-lo32 and 32-bit rotate recognition**
  ([`xa-air-opt-kb-lo32-fn`](../src/air/opt/xa_air_opt_kb.aln), `-O2` in both the AIR-L and M4b pipelines):
  tracks proven `u32` (`bits 32..63 == 0`) values and a reverse-RPO `need64` demand map (skipping functions
  with `h.case`, seeding all terminators, non-RPO blocks, instruction/parameter facts, and relational fact
  names as 64-bit demanded). Rewrites complementary 32-bit shift-or rotates `((u << k) | (u >>> (32 - k)))`
  on proven `u32` operands into native `l.rotr32`, strips redundant `l.and _ 4294967295` masks (including
  hoisted `0xffffffff` constants) whose upper 32 bits are unobserved and unpinned by facts, and folds
  `(l.sar (l.shl u32 3) 3)` to `u32`.
- **Exact `f64` folding and strength reduction**
  ([`xa-air-opt-kb-f64-fn`](../src/air/opt/xa_air_opt_kb.aln), first on `loop-opt` functions, before
  known-bits folding): only bit-exact rewrites. `l.fdiv x c` with `c = +-2^k` for `-1022 <= k <= 1022`
  becomes `l.fmul x c'` with `c' = +-2^-k`: both factors are normal, so `x / c` and `x * c'` are the same
  real number rounded once under every rounding mode, on every input (signed zeros, subnormals, overflow to
  infinity, NaN propagation) and with flush-to-zero too; `k = +-1023` (a subnormal reciprocal or divisor)
  keeps the division. `l.fmul x 2.0` (either operand order) becomes `l.fadd x x`, exact for the same reason.
  `l.fadd`, `l.fsub`, `l.fmul`, `l.fdiv`, `l.fsqrt` and `l.fcmp` of two constants fold to the IEEE-754
  result of the compiler's own binary64 arithmetic (round to nearest even on every host), the constant bits
  being read and written with exact integer arithmetic, except when an operand or the result is a NaN (the
  sign and payload of a created NaN differ between x86-64 and AArch64); arithmetic folds skip blocks on a
  cycle, where LICM already hoists the constant expression and a folded constant could stay in the loop
  under its FP register-pressure budget. `x * 1.0`, `x + 0.0` and `x - 0.0` are not identities (signaling
  NaNs and `-0.0`) and stay.
- **SWAR byte-swap recognition** ([`xa-air-opt-l-bswap-fn`](../src/air/opt/xa_air_opt_sroa.aln), in `xa-air-opt-l-fn`): recognizes tagged and untagged 32-bit and 16-bit SWAR byte-swap `or`/`xor` trees into `l.bswap`, verifying upper-bit bounds (`xa-air-bsw-ubound-p`) on any unmasked high-byte shift lane so unbounded `x >= 2^32` or negative values are never miscompiled, and folds redundant `(sar (shl (zext x) 3) 3)` and `(trunc (zext x))` round-trips.
- **Inline HAMT root-probe `map-get` fast paths**
  ([`xa-air-h2l-emit-map-get-fix`](../src/air/xa_air_lower_h2l_ops.aln),
  [`xa-air-h2l-emit-map-get-str`](../src/air/xa_air_lower_h2l_ops.aln),
  [`xa-air-h2l-emit-map-get`](../src/air/xa_air_lower_h2l_ops.aln)): inlines 1-level HAMT root lookup for
  proven symbol, fixnum (SplitMix64 using RIP-relative `rt_w1d_hash_seed`), short string (`<= 16B`, 128-bit
  `l.umulh` wyhash and `i64`-widened overlapping equality outside sandbox mode 2), and dynamic symbol/fixnum
  keys with a direct full-node (`bm == 0xffffffff`) path; depth-1 sub-nodes continue non-cold via frameless
  `rt_b_map_get_id_sub` / `rt_b_map_get_str_sub`
  ([`src/xa_air_rt_w1_data_hamt_a.aln`](../src/xa_air_rt_w1_data_hamt_a.aln)) reusing the already-computed
  64-bit hash with straight-line sparse depth-1 probing.
- **Loop-invariant code motion** ([`xa-air-opt-licm-fn`](../src/air/opt/xa_air_opt_licm.aln), preceded by
  zero-speculation read-only vector-sum hoisting
  [`xa-air-opt-licm-vsum-fn`](../src/air/xa_air_lower_dual.aln) and followed by the `-O2` counted-loop pass
  and the writable-flag pass): natural loops come from dominator backedges, and a loop is transformed only
  with a unique outside predecessor (the preheader) or when its header is the entry block, which then gets a
  fresh `licm_pre` entry block (the old entry parameters are renamed). Functions with handler blocks or
  `h.case` are skipped, as are loops holding arena or catch region ops. Hoisted are single-result, non-`b1`
  instructions whose operands are defined outside the loop (or are header parameters every latch passes back
  unchanged, recovering proven tag/subtag facts from strict dominating guards via
  [`xa-air-opt-licm-facts-at-pre-p`](../src/air/xa_air_lower_dual.aln)): total, non-trapping ALU, float,
  width-change and constant ops; pure inline `rt_w1d_hash_seed` reads; division by a non-zero immediate;
  and header `l.load`/`l.load.imm` ahead of any effect, only when the preheader jumps straight to the header
  and the loop has no write, call, safepoint, volatile or atomic op. Pure read-only `*_vec_sum` calls in
  counted read-only loops whose container kind is explicitly proven at the preheader (never via the
  parameter `pre-jump` shortcut) hoist into a zero-speculation guarded preheader (`vsum_g` -> `vsum_e` |
  `vsum_h`) so 0-trip loops never call the sum routine. A raw result of a `val` operand leaves a loop with a
  safepoint only when the operand is a proven non-pointer (a moving GC changes pointer bits), and `ptr`
  results leave only safepoint-free loops (rule P1). The immutable length word of an invariant packed vector
  (`(l.load (type i64) v (i 3))`) or string (offset 6) with a proven `kind` also moves from any body block
  of a loop without calls outside its `cold` blocks: the object exists wherever the value does, so the load
  cannot fault, and no store, call or moving GC changes that word. Constants and free re-tags (`l.val.bits`,
  `l.fix.word`) move only to feed another hoisted instruction, except `f64` constants
  (`(l.bitcast (type f64) (i bits))`, a `movabs` plus `movq` per use on x86-64) of non-cold blocks of loops
  without any call or safepoint, which move on their own; `cold` blocks are otherwise left alone.
  Identical hoisted instructions (same opcode, preheader operands, type, facts and attributes) are merged
  into one, and every use of a duplicate is renamed. The optional moves (those lengths and constants) answer
  to a target-aware register-pressure budget: on native targets, a backward liveness fixpoint over the loop
  body (an invariant read anywhere in the loop is live around the whole cycle, folding zero-cost copy/refine
  aliases while preserving raw non-`val` GP class across `l.val.bits` in counted x86-64 frames) gives the
  peak number of simultaneously live GP, raw-GP, and FP values with every candidate moved out.
  Caps match each backend's register file: x86-64 uses GP 11 clean (reflecting SysV; 10 GP registers are
  allocatable on Win64/Android-x64) / 9 with safepoint or hot call (with raw non-`val` GP `<= 8` in counted
  frames selected by declared `alloc`/`move`/`hp` effects), FP 14 clean / 2 hot-call (applied only when
  optional FP moves exist), and `dconst` LUT cap 2 (on loops with a safepoint or hot call, including
  `call.ext.raw`); AArch64 uses GP 20 clean / 14 safepoint-only / 10 hot-call, FP 26 clean / 8 hot-call
  (applied only when optional FP moves exist), and `dconst` LUT cap 3 hot-call (including `call.ext.raw`) /
  6 cold-safepoint-only (and `sv-nomv-a64` promotes call-free length loads only when `tgt-a64` is also set).
  While a peak exceeds its cap, the latest optional move of that class whose value the loop reads stays in
  the loop instead, except optional GP `l.load` hoists whose root base has zero remaining uses across the
  loop body and all post-loop reachable blocks (hot and cold, bounded at 64 blocks / 512 instructions /
  1,024 operand or edge visits and failing closed on budget or 64-hop alias overflow); native loops
  exceeding `xa-air-opt-licm-small-hot-p` (64 hot blocks, 700 hot instructions, or 220 total blocks) keep
  optional moves in the loop without measuring. On `wasm32`, LICM skips register-pressure trimming and
  oversized-loop pressure drops because Wasm uses virtual SSA locals with zero hardware register spill cost
  (note engines such as V8/Node enforce a 50,000-local per-function limit). Every other move always happens:
  an invariant chain moved out saves its work on every iteration even when its result is spilled, at one
  reload per use.
- **Cold-path `f64` box sinking** ([`xa-air-opt-licm-sink-fn`](../src/air/opt/xa_air_opt_licm.aln), on
  `loop-opt` functions right after the cleanup pipeline): H-to-L lowering boxes an `f64` where it is
  computed (`l.alloc` 16, `l.store` of the payload, `l.tag 5`), so a box that only a rare path reads (an
  error message, the ninth and later `f64` arguments of a cold call, a cold generic slow path) is made on
  every iteration. Only a box whose raw pointer has no use but its store and tag (no alias, no later store)
  qualifies. A box whose every read is an unboxing load `(l.load (type f64) R (i 3))` has those reads
  replaced by the raw value and is deleted (the box is immutable); a box nothing reads is deleted;
  any other box moves to the top of the nearest common dominator D of its reads when D lies strictly below
  the box's block B, every cycle through D passes through B, and some hot path from B (one that avoids
  `cold` blocks and traps) returns to B or leaves the function without reaching D. Each run of D then still
  sees one fresh box of the same value, so payloads and `eq` identity are unchanged. A box coalesced with
  another allocation of B moves only with its whole batch or into a surely colder block (`cold`, ending in a
  trap, or a loop exit), so no hot path pays a second heap-limit check. A moved allocation is a new
  safepoint, so it never lands at the top of a block where a raw word derived from pointer bits is live
  ([`xa-air-pwf-gc-unsafe`](../src/air/opt/xa_air_opt_pwf.aln): a backward liveness over `l.val.bits` of
  `val`s not proven non-pointers, `l.ptr.to.i64` and their arithmetic, loads and tag-bit masks excluded),
  since a moving GC there would leave that word with the object's old address. Loop memo edges
  ([`xa-air-pwf-memo-run`](../src/air/opt/xa_air_opt_pwf.aln)): an unboxed loop-carried `f64` that can reach
  an exit carries a memo parameter (its box or nil) that only the exit's single re-boxing site reads;
  a back edge passing a box that nothing else on its path reads passes nil instead, so a loop whose
  accumulator escapes only in a rare branch allocates only there. The parameter must carry no fact, every
  edge passing it back must also pass the raw value unchanged (a user parameter that keeps an older box
  while the value moves on is not a memo), and the re-boxing site must be safe for a new safepoint.
  Functions with handler blocks, `h.case`, catch or arena regions, `young` facts or a `ptr` read outside its
  block are skipped, and a rewrite is kept only if SSA dominance still holds.
- **Arithmetic GVN** ([`xa-air-opt-gvn-arith-key`](../src/air/opt/xa_air_opt_airl_b.aln)): AIR-L
  availability GVN also keys the total, trap-free arithmetic, bitwise, shift, width-change, bitcast (`f64`
  constants included), int/float conversion and float ops by opcode and operand fragments, so a dominating
  computation replaces a recomputation, such as the untag `l.sar i 3` that each of several vector reads at
  one index repeats behind its own bounds check (the cold negative-index fixup rejoins the fast path, so the
  reads sit in different blocks). These entries are `#`-keyed: like raw results they never survive a barrier
  (a call, allocation, safepoint or write, after which raw pointer bits may be stale), and as with every
  entry, a loop header starts empty, so no raw value is ever reused across the preemption poll the ACR pass
  later puts at each cycle header. A `cold` block neither reuses nor records them, so no hot value's live
  range is stretched across the hot path (into a spill slot stored on every iteration) for work that rarely
  runs, such as a negative-index fixup. Float operands keep their order (an IEEE NaN payload depends on it).
- **Counted-loop pass** ([`xa-air-opt-loop-fn`](../src/air/opt/xa_air_opt_loop.aln), after LICM, only on
  functions carrying the `loop-opt` attribute that `-O2` lowering stamps on user definitions;
  the runtime never gets it): a loop qualifies when it is innermost with a single latch and a unique outside
  predecessor (an entry-block header first gets an empty `licm_pre` preheader) and its header ends in
  `br (l.lt X L) T E` (or `l.gt L X`), or in the inverted `br (l.ge X L) E T` (or `l.le L X`) that
  `(if (>= i n) done ...)` lowers to, with T in the body entered only from the header, E outside, L
  invariant, and X an `i64` header parameter or the raw bits of a `fix` `val` parameter that the latch
  advances by a small positive constant (plain wrapping `l.add`, or the `l.add.ovf` fast path whose overflow
  edge reaches a slow block only). An invariant operand the pass recomputes in front of the loop may read
  the raw bits of a `val` (`l.val.bits`) in a loop with a safepoint only when that value is proven an
  immediate, by a `fix` or immediate tag fact or by a dominating tag test (such as the entry check of a
  public function's `i64` parameter) whose true arm alone enters the loop, since a collection moves heap
  objects. Five steps run in order (each rewrite at most once per loop), and the result goes back through
  the AIR-L core pipeline and LICM:
  - *Nested fact propagation*: propagates `kind`, `fix`, and dominating `len-of` facts across loop-invariant header parameters so inner loops inside 2D/nested loop nests retain vector kind and length facts for BCE and vectorization.
  - *Affine loop BCE versioning*: in-body `br (l.ult I N)` checks (at most 64, in loop bodies of up to 128
    blocks) become jumps in a cloned fast loop (the IV overflow slow path too). I is a linear form
    `s * u * S + sum(k_j * t_j) + c` of the untagged IV u (or of the raw tagged IV, untagged by
    `(l.sar E 3)`, including shifted multi-word offsets `(l.sar (l.add|l.sub X (8*q)) 3)` via
    `xa-air-opt-loop-lin-sar-u`, or, for a raw tagged index, compared as is against the length word shifted
    left by 3), with S an optional invariant stride and t_j invariant terms: sums, differences, shifts and
    constant multiples decompose, so stencils `i-1`/`i+1`/`i+w`, reverse scans `n-1-i`, strided `i*k+c`, 2D
    `r*cols+c`, nested offsets `base + j + 3q` and FFT twiddles `3 * j * step` all qualify, and an invariant
    index (s = 0) is checked once. N is the immutable length word of an invariant packed vector or string
    (loaded or carrying a propagated `len-of` fact), or of a *length-stable* loop-carried packed vector (a
    header parameter with a packed kind fact whose latch argument is the parameter itself, the result of a
    packed setter routine, including `rt_*_u8_vec_set_u{16,32,56}`, on it, or a body join of such values).
    Besides the counted-loop guard, BCE accepts inclusive and offset guards (`(<= (+ i 4) n)`, as
    `X < L - k + 1`), `l.ne`/`l.eq` guards (`(= i n)`, with a power-of-two step and
    `(L - init) & (c - 1) = 0` tested), a guard below the header on its spine of invariant exits (each spine
    block leaves the loop on one arm and alone enters the next; only checks past the guard move), and, in a
    later phase that runs after vectorization and only when the vectorizer (whose two-latch trace and SLP
    forms serve those loops better) rewrote nothing in the function, headers of 2 to 4 latches: the latches
    first merge into one forwarding latch (all advancing the IV by one step, plain or overflow-checked,
    through any body joins, with every overflow arm forced in the clone; a header parameter that every path
    passes back unchanged through those joins stays invariant), else, for two latches, each latch in turn,
    largest natural loop first, closes an inner loop of its own behind a fresh outer header (as LLVM's
    loop-simplify separates nested loops) when that inner guard's exit reaches the separated outer latch,
    which needs at least four checks since its dispatch runs on every outer iteration (splitting three or
    more latches, as the radix-4 FFT stage loops, nests short inner trips behind such a dispatch and
    measured slower). A dispatch in front of the header first sends short trips (`L - init < 8c`, at most
    eight iterations) to the original loop, then picks the clone only when `init < L`, `L + c` does not
    wrap, and every check holds over the IV range, computed with overflow-checked arithmetic (the last IV
    value below L is exact for a power-of-two step); checks of one container and index form that differ only
    in c share one range test (`lo + c_min >= 0`, `hi + c_max < N`, exactly their conjunction), so it never
    traps: a 0-trip loop with an out-of-bounds limit stays silent and an out-of-bounds run takes the
    original loop and traps where it always did. The clone covers every block the header dominates when that
    subtree is small (at most 40 blocks and 400 instructions); otherwise terminal exits entered only from
    the body are cloned with the loop, loop values read after an exit entered only from the guard block
    become exit-block parameters, terminal trap blocks shared with code outside the loop stay shared, and
    any other shared exit leaves the loop alone. A rewritten function is accepted only when every reachable
    use is still dominated by its definition and every edge matches its target's arity and parameter types.
  - *Writable versioning* (part of loop BCE): when every inline packed setter site of the body has a
    fact-proven container kind and, once the setters' `sandbox != 2` and ownership (`rt_w1d_vec_writable`)
    checks, the bounds checks and the IV overflow branches are forced, every body block still reachable from
    the header runs only instructions that preserve a writable proof (`xa-air-pwf-safe-inst-p`: no call,
    allocation, GC safepoint or thread-context write) and every setter container and carried latch argument
    is, on those paths, a length-stable header parameter itself, the dispatch also tests `sandbox != 2` and
    the setters' own probe on each container's entry value, and the clone drops those checks: no collection,
    arena or sandbox transition can happen between the dispatch probe and any store, and every store hits
    the very object the dispatch probed (a collection inside a `with-arena` scope does make a promoted
    vector unwritable, which is why a loop that allocates keeps its checks). The dispatch's second block
    carries `lv-wdisp` and the clone header `lv-wfh`; before the ACR pass puts its preemption polls (GC
    safepoints) at cycle headers it revokes every such dispatch to the original loop
    (`xa-air-opt-loop-unforce-fn`, failing closed if a marked clone stays reachable).
  - *128-bit SIMD auto-vectorization*
    ([`xa-air-opt-loop-vec-phase`](../src/air/opt/xa_air_opt_loop_vec.aln), on every target including
    `wasm32`, whose SIMD128 lowering covers every `v.*` op; a `no-loop-vec` function attribute still opts a
    function out): unit-stride counted loops with pure headers are vectorized into a 128-bit SIMD main loop
    (`X <= L - W*step`) in front of the untouched original scalar loop as remainder epilogue, covering (1)
    16-wide `v16i8` byte-equal-count reductions (`v.load`, `v.cmpeq`, `v.movemask`, `l.popcnt`, guarding
    tagged targets with `(l.eq (l.and tgt 7) 0)`), (2) 2-wide `v2i64` integer reductions (`+`, `xor`, `and`,
    `or`) with branchless 61-bit fixnum range tracking (`v_ovf`) for exact trap parity on `i64-vec-ref`
    loops, and (3) elementwise contiguous maps (`f64-vec` add/sub/mul/div/sqrt/axpy in `v2f64` preserving
    exact AIR operand order so NaN payload selection is bit-identical to scalar `-O1` on both x86-64 and
    AArch64, `u8-vec` xor/and/or including scalar broadcasts and masked wrapping add `((a + b) & 255)` in
    `v16i8`, and `i64-vec` add/sub/xor/and/or in `v2i64`) guarded by bounds, pointer-disjointness
    (`dst != src`), and FBIP writability (`sandbox != 2` and `rt_w1d_vec_writable`; the in-place map family
    is disabled under preemptive `--acr` via `acr-preempt` because header preemption polls are GC
    safepoints; a map loop qualifies only when every path from the header to the latch runs its single store
    and no block makes a call other than the writability probe, except the stored container's own setter
    slow path entered only on guards the vector loop proves, so a conditional store such as
    `(if c (f64-vec-set v i x) v)` or a raising generic `vec-ref` beside the map stays scalar;
    a second loop-carried value of a float `min`/`max` reduction is accepted only as the boxed-`f64` cache
    of the accumulator), and (4) hot-path traces and 5-type SLP
    ([`xa_air_opt_loop_slp.aln`](../src/air/opt/xa_air_opt_loop_slp.aln)): a source-unrolled loop whose
    header picks a 4x main arm or a one-step remainder arm (two latches, so the single-latch phases skip it)
    and single-latch loops the other families miss (including fills, copies, in-place updates, offset
    stencils, and `pwfc-` flagged setters) are walked along their hot path (every branch a bounds check, a
    sandbox test, a writability probe, or an `i32`/`u8` range check with a cold failure arm).
    Stores to consecutive `f64`, `i64`, `f32`, `i32`, or `i8` elements of one to four distinct vectors (one
    lane group per stored vector) whose values are isomorphic trees of offset loads, invariants, and
    lane-exact ops (`f64` `+ - * / sqrt fma`, `i64` `+ - xor and or`, single widened `f32` `+ - * min max`,
    explicit `f32` `fma`, `i32` `xor and or`, `i8` `xor and or` and masked wrapping `+`; widened-narrowed
    `f32` copies add hoisted `-0.0f` to quiet sNaN identically to `cvt.f32.f64(cvt.f64.f32 x)`) become
    128-bit SLP vector code (2/4/16 lanes per step) with every load before every store (a load from a stored
    vector may not read an element an earlier lane wrote; a group whose vector no later group reads stores
    right after its own values), and other two-latch main arms (reversed copies, interleaving steps) run as
    the scalar trace with every check removed, except loops that carry `f64` accumulators (reversed FIR
    taps, multi-accumulator dot products), whose floating-point dependence chains bound them either way.
    The dispatch requires at least one (`i8`), two (other SLP), or three (trace) vector iterations,
    evaluates each check's index base at both IV endpoints with `.ovf` arithmetic (exact and monotone in
    between, with the index below `N <u 2^58` at the bounding corners), probes writability once per stored
    vector (such a dispatch is an `lv-wdisp` block in front of an `lv-wfh` vector header, so ACR revocation
    routes it to the checked loop like a writable-versioned BCE loop), checks exact `f32` round-trip and
    `i32`/`u8` scalar ranges once in D2, and tests pointer inequality between each stored vector and every
    other loaded or stored `val` vector (raw `ptr` bases are never vectorized, and a vector stored at two
    roots stays scalar); vector bases are rebound in the dispatch so the vector loop keeps them in
    registers. Each invariant leaf is broadcast once in the dispatch: an `f64`/`f32` add or mul whose first
    operand is invariant takes that broadcast as its second operand once the dispatch has checked the scalar
    is not a NaN (with at most one NaN operand both orders give the same bits; integer add and bitwise ops
    commute unconditionally), while other invariant first operands are re-broadcast in the body, because the
    x86-64 two-address float ops keep operand order and would otherwise tie the result to the dying second
    operand. A body of several lane groups, or one with commuted broadcasts, is kept only when its peak
    register demand (after merging the repeated pure index computations the cleanup removes) fits 14 XMM
    and, for several groups, 11 GPR values, since a spilled vector base forces memory-staged SIMD;
    otherwise a commuted body falls back to re-broadcasts.
  - *`u8-vec` signed-byte / masked-u7 dot reductions* (Family 4b,
    [`src/air/opt/xa_air_opt_loop_vec_u8.aln`](../src/air/opt/xa_air_opt_loop_vec_u8.aln)): unit-stride and
    invariant-offset (`off + j`) `u8-vec` dot loops whose operands decode signed bytes (`(b ^ 128) - 128`,
    `l.sext`, `(b << 56) >> 56`) or masked unsigned 7-bit values (`b & m`, `0 <= m <= 127`) lower 16
    bytes/iteration to `v.load (vec i8 16)` + optional `v.and` + `v.sdot (vec i32 4)` with a preheader
    trip-count guard (`tc <= 524,272` bytes = `32,767` vector iterations, guaranteeing
    `|lane| <= 32,767 * 4 * 16,384 = 2,147,418,112 < 2^31` with zero signed 32-bit overflow) and exact
    endpoint offset/overflow bounds checks before any 16-byte load, horizontally sign-extending and summing
    the four `i32` lanes in `i64` into `acc0` before jumping to the untouched scalar loop as the remainder
    epilogue. Lowered on x86-64 (`punpck{l,h}bw` + `psraw 8` + `pmaddwd`), AArch64 (baseline ARMv8.0-A NEON
    `smull`/`saddlp`/`addp` by default on every target; opt-in ARMv8.2-A `sdot vD.4s, vA.16b, vB.16b` via
    `--a64-dotprod`), and `wasm32` SIMD128 (`i16x8.extend_{low,high}_i8x16_s` + cached `i32x4.dot_i16x8_s`).
  - *`u8-vec` multi-accumulator reductions & stencil unboxing*
    ([`xa-air-opt-lv-try-u8-mred`](../src/air/xa_air_ra_emit.aln),
    [`xa-air-opt-u8-tree-unbox-fn`](../src/air/xa_air_ra_emit.aln)): 1..5 accumulator unsigned `u8-vec`
    reduction loops over 1..2 sources vectorize via centered-byte `x^0x80` + 16-wide `v.sdot` with
    32,767-iter strip-mine chunking and exact bias folding (plus x86-64 square-dot fusion
    [`xa-be-x64-sdot-i8-sq`](../src/be/x64/xa_be_x64_leaf.aln)), with single-source unit-stride sums routed
    through the `v.sad` reduction pipeline across all targets (64-wide AVX-512BW, 32-wide AVX2, and 16-wide
    SSE2 `psadbw` + `paddq` cascade on x86-64; 16-wide ARMv8.0 NEON `uabd` + `3x uaddlp` on AArch64;
    and 16-wide SIMD128 `v.sad` on Wasm32, since `xa-be-a64-w256-inst-ok-p` and `xa-be-wasm-w256` strip the
    256/512-bit tiers for `v.sad` and keep the 16-wide loop). Wide `u8-vec-ref` pure fixnum arithmetic trees
    stay untagged under `i8`-gated signed bit-width bounds (`<= 58` bits), sink pure `i8` `l.loadx`+`l.zext`
    loads before first use, and share commutative `var+var` row bases in checked-index folding.
  - *Min/max tree maps* (Auto-Vectorizer v4, family 6 of
    [`xa_air_opt_loop_vec.aln`](../src/air/opt/xa_air_opt_loop_vec.aln)): a map whose stored value is a
    depth 1 or 2 tree of min/max nodes over contiguous loads and loop-invariant scalars (ternary clamps
    `min(max(a[i], lo), hi)` and `max(min(a[i], hi), lo)`, scalar-broadcast `min(a[i], c)` / `max(a[i], c)`
    and elementwise `min(a[i], b[i])`) becomes 4-wide `v4i32` / `v4f32` or 2-wide `v2f64` `v.min` / `v.max`
    code. `f32`/`f64` nodes come from `l.fmin` / `l.fmax` or from a diamond on `olt` / `ogt`
    (`(T < F) ? T : F` is exactly `v.min T F`); `i32` nodes come from diamonds over tagged compares (signed
    `lt`/`le`/`gt`/`ge`, either operand order, constant arms through a forwarding `h.const` block).
    Every lane selects one of its exact inputs, so there is no overflow tracking: `i32` scalars are checked
    to be in `i32` range and `f32` scalars to be exact `f32` values (which rejects NaN) in the preheader,
    and an `f32` node needs its load or inner node first and its scalar second, so a NaN lane is never
    selected and the result is bit-identical to the `f64` scalar path. With an invariant destination the
    tree's diamonds add blocks, so the one store must sit in the latch block.
  - *256-bit and 512-bit multi-tier arms (x86-64 AVX-512/AVX2, AArch64 2x128-bit NEON, and Wasm32 2x128-bit
    SIMD128)*: a family 3/6 map whose lane op has an exact 256-bit form (`f64` add / sub / mul / div / min /
    max / axpy / fma / mmt in `(vec f64 4)`, `f32` add / sub / mul / div / min / max / fma / mmt in
    `(vec f32 8)` including scalar-broadcast operands, `i64` add / sub / mul / and / xor / or / mmt / shifts
    in `(vec i64 4)`, `i32` and / xor / or / mmt / shifts / `i32t` in `(vec i32 8)` and `u8` add / sub / and
    / xor / or / umin / umax / mmt / `u8-sat` / `u8-rng` in `(vec i8 32)`;
    [`xa-air-opt-lv-map-wide`](../src/air/opt/xa_air_opt_loop_vec.aln)), and an SLP plan over `f64`, `f32`
    (`add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max`/`fma`, copies and fills), `i64`
    (`add`/`sub`/`mul`/`and`/`xor`/`or`/`min`/`max`), `i32`
    (`add`/`sub`/`mul`/`and`/`xor`/`or`/`min`/`max`), or `i8` (`add`/`sub`/`and`/`xor`/`or`/`umin`/`umax`,
    copies and fills; [`xa-air-opt-lv-w4-ety-p`](../src/air/opt/xa_air_opt_loop_slp.aln)), emits multi-tier
    vector loops behind one dispatch: for `f64`/`i64` (8-wide), `f32`/`i32` (16-wide), and `i8` (64-wide)
    maps, SLP, and reductions, an `lv-avx512` block selects on `(l.cpu.has (sym avx512vl-dq))` (requiring
    AVX-512F+VL+DQ+BW + OSXSAVE/ZMM, cleared by `ALIEN_NO_AVX512=1`) ahead of an `lv-avx2` block selecting
    on `(l.cpu.has (sym avx2-fma))` (x86-64: the cached `rt_has_avx2_fma` startup flag, cleared by
    `ALIEN_NO_AVX2=1`), with `v.zeroupper` on wide exits and the unchanged 128-bit loop as fallback.
    Each lane op is exact at every width, so all arms and the scalar loop agree bit for bit; an `i32` add,
    sub or mul (overflow tracked) keeps the 128-bit loop only. On AArch64,
    [`xa-be-a64-neon-w256-fn`](../src/be/a64/xa_be_a64_api_a.aln) statically legalizes each dual-width
    `lv-avx2` arm into an unconditional baseline ARMv8.0 2x128-bit NEON loop (after stripping any
    `lv-avx512` tier, zero runtime CPU probe, zero `v.zeroupper`, chaining `vz` into the 128-bit tail arm
    when trip bounds differ and both arms exit identically, or falling back to `xa-air-opt-lv-avx2-strip-fn`
    otherwise), followed by post-isel `ldp`/`stp q` pairing
    ([`xa-be-a64-peep-pair-rq-loop`](../src/be/a64/xa_be_a64_asm_a.aln)) and `f32` sNaN-priority operand
    quieting ([`xa-be-a64-neon-f32-quiet-fn`](../src/be/a64/xa_be_a64_api_a.aln)). On `wasm32`,
    [`xa-be-wasm-w256-fn`](../src/be/wasm/xa_be_wasm_vec.aln) similarly strips `lv-avx512` and legalizes
    dual-width `lv-avx2` arms into unconditional 2x128-bit SIMD128 loops (gated off under `--wasm-no-simd`,
    and failing closed to [`xa-air-opt-lv-avx2-strip-fn`](../src/air/opt/xa_air_opt_loop_vec.aln) on any
    unsupported op or mismatched exit), paired with single 32-byte bounds-checked `offset=16` load/store
    fusion ([`xa-be-wasm-vpair-plan`](../src/be/wasm/xa_be_wasm_vec.aln)). x86-64 also falls back to
    [`xa-air-opt-lv-avx512-strip-fn`](../src/air/opt/xa_air_opt_loop_vec.aln) /
    [`xa-air-opt-lv-avx2-strip-fn`](../src/air/opt/xa_air_opt_loop_vec.aln) for a function whose allocation
    leaves a wide operand or address without a register-resident form
    ([`xa-be-x64-wide-unlowered-p`](../src/be/x64/xa_be_x64_leaf.aln)). Every dispatch folds its `b1`
    conditions and overflow flags into one accumulator right where each is computed
    ([`xa-air-opt-loop-fold`](../src/air/opt/xa_air_opt_loop.aln)), so no flag stays live (and spilled)
    until a final chain, and an SLP body moves the integer items only its latch uses (the IV increment and
    its re-tagging) behind its stores ([`xa-air-opt-lv-u-sink`](../src/air/opt/xa_air_opt_loop_slp.aln)), so
    the vector IV advances in place instead of through a back-edge copy.
  - *Post-`loop_vec` `lv-avx2` inlining & wide-SIMD RA priority scaling*:
    [`xa-lvf-inline-sl-mod-on`](../src/air/opt/xa_air_opt_loop_vec_f32.aln) splices eligible straight-line
    `lv-avx2-sl` helpers (and verified `ptw-wrap` wrappers) into `-O2` callers, and also splices looping
    8-wide `f32` `lv-avx2` leaf callees (`1..4` returns including `raw-mv` multi-value helpers, `<= 4` `ret`
    blocks, `<= 8` `f64` params, no `div`/`sqrt`, positive `(vec f32 8)` witness and no `(vec f64 ...)` ops)
    into looping non-`ptw-wrap` callers under a weighted per-caller budget (`lp0=3` for `<= 3` `f64` params,
    else `lp0=1`; small `'lp-s` costs `1`, heavy `'lp` costs `2`). Heavy `'lp` callees are never spliced at
    `tailcall` sites (only `'sl` and `'lp-s` tailcalls inline) and non-tail-recursive loop callers
    (`'lp-rec`) never full-clone heavy `'lp` callees. For heavy `'lp` callees (`> 16` blocks) at non-tail
    `call` sites when `lp0 >= 2`, [`xa-lvf-fp-analyze`](../src/air/opt/xa_air_opt_vec_outer.aln) /
    [`xa-lvf-fp-emit`](../src/air/opt/xa_air_opt_vec_outer.aln) (memoized per callee across call sites and
    callers, wrapped by [`xa-lvf-inl-try-fast`](../src/air/opt/xa_air_opt_vec_outer.aln)) performs fast-path
    partial inlining (cost `1`), cloning only the pure acyclic entry/guard chain (`pre-set`), store-free
    8-wide vector loop (`vec-set`), post-vector exit check (`href`), and immediate `ret` exit while
    out-of-lining guard failures (`cold_pre`) and non-multiple-of-8 scalar remainders (`cold_rem`) to
    `(attrs cold)` calls to the original callee. Restarting `callee` from `cold_rem` with updated `href`
    state is gated on four strict `O(V+E+I)` preconditions: (1) *taint invariance*: seeding `T` with mapped
    formal parameters and propagating forward in topological RPO across `pre-set`, every `T`-dependent
    `pre-set` branch leaving `pre-set U {p4-id}` must resolve strictly to `(href, fargs)` or a
    compiler-certified `"lv-bce-slow"` semantic twin of `"lv-bce-fh"` `href`, and zero instructions or
    terminators outside `pre-set U vec-set` (excluding a verified `"lv-inv-cp"` slow preheader's loop-entry
    args) may reference any SSA value in `T`; (2) *store-free `vec-set`*: every block in `vec-set` is
    strictly pure (no stores, calls, allocs, or traps), ruling out pre-loop-load vs loop-store RAW hazards;
    (3) *parameter-fact preservation*: no mapped formal parameter may carry any non-`"fix"` fact (such as
    `(range lo hi)` or `(kind ...)`), and `'direct` mappings require `hp` to carry `"fix"` whenever `fp`
    does; and (4) *re-boxing soundness*: every incoming `vec-set -> href` argument is proven mod-8 for
    `'box-val` (`l.fix.word`) and proven within signed 61-bit fixnum range for `'tag-fix` (`l.shl 3` +
    `l.fix.word`). Candidate scanning skips `cold` blocks to prevent re-inlining,
    [`xa-air-r17hl-subloop-arm`](../src/comp/xa_comp_nt_erase.aln) skips sub-loop sinking when the `hot` arm
    is itself `cold` or already in `cm`, and AArch64 NEON / Wasm32 SIMD128 `w256` legalization handles these
    cold-fallback selects via `'keep-vz` ([`xa-be-a64-w256-one-sel`](../src/be/a64/xa_be_a64_api_a.aln)).
    On wide x86-64 AVX2/AVX-512 functions, [`xa-air-ra-wv-depri-pwf`](../src/air/xa_air_ra_alloc.aln)
    applies continuous monotone knees (`65536x` below `2^24`, preserving `cur` above `2^41 - 2^24` on wide
    x86-64; `16x` below `2^26`, preserving `cur` above `2080374784` on non-wide targets) gated by
    single-pass [`xa-air-ra-w-dense-scan`](../src/air/xa_air_ra_alloc.aln), while
    [`xa-air-ra-evict-many`](../src/air/xa_air_ra_live.aln) bails early once conflict weight reaches `iv-w`
    so density and eviction arithmetic stay overflow-free, achieving `0` `x64_wide_vec_unallocated`
    fallbacks on the measured AVX2 workloads.
  - *Exact `i32-vec` dot product*: the 4-wide `v4i32` dot-product reduction tracks its operands' 16-bit
    range (each product within `+-2^30`) and each lane's incoming accumulator as `acc + 2^30` (sign bit set
    when `acc` leaves `[-2^30, 2^30)`), so with both trackers clean every 32-bit lane add is exact;
    otherwise the exit block replays the whole loop in scalar code. On x86-64 a 128-bit register-to-register
    move in a SIMD function is one `movdqa` (MIR opcode 152), so loop-carried vector accumulators no longer
    round-trip through a stack slot.
  - *Strength reduction*: `l.mul X K` and `l.shl X s` (and the tagged `(l.sar X 3) * K` with K a multiple of 8) of a plain-add IV become an additive `i64` header parameter (exact modulo 2^64), at most two per loop and ten header parameters in total.
  - *Unrolling*: loops of at most 4 blocks and 16 code-emitting instructions with no write, call, safepoint,
    region op or cold block, whose only exit is the header test, get a 4x main loop (2x above 10
    instructions) guarded by `X < L - (F-1)c`, entered only when that subtraction does not wrap, in front of
    the unchanged loop as epilogue. Iterations keep their order, so floating-point sums and exit values are
    bit-identical; the `loop-header` marks sit on one block per iteration (copy 0's moves to its guard's
    true block), so sandbox fuel ticks once per iteration exactly as in the original loop.
- **Straight-line bounds-check window coalescing**
  ([`xa-air-opt-bw-fn`](../src/air/opt/xa_air_opt_loop_bw.aln), right after the counted-loop pass on
  `loop-opt` functions): a hot run of element reads or in-place lane writes at constant offsets from one
  index (the lanes `v[3i]`, `v[3i+1]`, `v[3i+2]` of interleaved XYZ data, the terms of an unrolled CSR row,
  the fields of a fixed-size record) lowers to one `br (l.ult A L)` per element, and since a typed read
  accepts a negative index (rebased in its cold arm) no check implies another. The pass groups the checks on
  the hot path below a head check by vector (proven by a packed kind fact or a dominating subtag test, since
  a `(kind vec)` fact also holds for a raw struct whose word at +3 is no length; through setter joins and
  their slow paths, so a chain of `f64-vec-set` calls is one vector, while a parameter of the entry block
  stays its own vector even when a self tail call makes that block a loop header, since the function's
  arguments reach it along no edge), bound shape, index form (tagged word, untagged `sar`, raw word or
  constant) and index root (an SSA name, or the bits of a proven non-pointer value, which no moving GC
  changes; `l.val.bits` of an `l.fix.word` is looked through only when the latter carries `tag0`, as
  otherwise it clears the low three bits), with length-prefixed group keys, keeps the head's check and adds
  a guard that tests each group's greatest offset (`A(kmax) <u L`) and, when the head's own root has members
  below the head's offset that range facts do not cover, that root's least offset (`W + kmin >= 0`, signed);
  a group whose root would need a sign test of its own never joins, since negative indices are legitimate
  (lane -1 of an unused slot) and such a test could fail on every pass. When the guard holds, a hot copy of
  the region with every member check folded runs; otherwise the original region, now cold, runs unchanged,
  so negative, wrapping and out-of-bounds indices produce the same values, traps and trap order as `-O1`.
  A group joins only when it saves more compares than it adds, the region is everything the head's true arm
  reaches before a merge block whose predecessors are all region blocks (the first of the next 4 spine
  blocks past the last member that closes a valid region), no region block dominates the head, and values
  the region defines that later code reads (at most 16) enter the merge block as parameters (dropping any
  `len-of` fact that names a value only the original region defines); a plan is dropped when more than 10
  `f64` values (those live-outs plus the values defined at or above the head that the merge block or later
  code reads) would stay live through both copies, since the register allocator then spills on the hot path;
  a merge block that can reach the original region again without the head (a shared slow path from above the
  head, on a later loop trip) keeps the plan only if every value the original blocks read is still dominated
  by its definition. Soundness rests on element counts below `2^48`: with `W + kmin` and the top member both
  in `[0, 2^63)`, every member's word lies between them. Guard and copy names use a fresh `bw<k>#` prefix;
  the versioned function is cleaned up without rerunning the known-bits passes.
- **Repeated wide-constant CSE** ([`xa-air-opt-l-cse-imm64-fn`](../src/air/opt/xa_air_opt_kb.aln), after the
  counted-loop pass): an `i64` operand outside the signed 32-bit immediate range that repeats within a run
  of a block (a run ends at a call, an allocation, a barrier store or a region op) is materialized once, at
  most two constants per run, so x86-64 emits one `movabs` instead of several. A shared constant never lives
  across a call: a callee-saved register or a spill and reload would cost more than a second `movabs`, and
  `alien-ir-verify` treats a raw slot left unscanned across a GC call as stale, so a fixnum that an `l.and`
  builds with a reloaded mask is no longer proven.
- **Range-proven fixnum round-trip folding** ([`xa-air-opt-rt61-fn`](../src/air/opt/xa_air_opt_b_b.aln),
  `-O2`, inside the cleanup of `loop-opt` functions' loop-header unboxing): unboxing a `val (fix)`
  loop-header slot leaves `(l.sar (l.shl y 3) 3)` on each back edge whose next value is computed untagged,
  the canonical 61-bit view of `y`, and a slot whose back edge keeps such a cast stays boxed (every use then
  pays an untag shift). A dominator-order walk keeps conservative signed `i64` intervals refined by the
  comparisons guarding single-predecessor branch edges. Each edge is first normalized to one relation: the
  comparison itself on the true arm, its negation on the false arm (the false arm of `l.ne` is `l.eq`).
  Signed `l.lt`, `l.le`, `l.gt`, `l.ge` and `l.eq` refine both operands; unsigned `l.ult`, `l.ule`, `l.ugt`
  and `l.uge` bound the operand under the limit to [0, limit - 1] when strict and [0, limit] when not, only
  for a limit proven non-negative. An edge whose normalized relation is `l.ne` (the true arm of `l.ne`, the
  false arm of `l.eq`) or whose condition is no integer comparison refines nothing and runs no interval
  query. The intervals are seeded by `range` facts, string and packed-vector length words loaded through a
  `val` ([0, 2^57); a raw `ptr` base reads other bytes at those offsets) and the `l.val.bits` of a `fix`
  value with a `range` fact (8 times that range); the trailing facts of a multi-result instruction describe
  its first result only and bound no other. Transfer functions (`add`, `sub`, constant shifts, `and` with a
  non-negative operand, `select`, narrow extensions of the operand the backends extend, with or without the
  leading type operand) widen to the full word whenever a 64-bit wrap is possible, an arithmetic right shift
  floors both endpoints exactly (negative bignum endpoints included), integer immediates are read as
  canonical signed words (an unsigned spelling such as `18446744073709551615` is -1, and a literal outside
  [-2^63, 2^64) bounds nothing), and a value that is not `i64` is never bounded. A cast whose shifted value
  and result are both `i64` and that is passed to a loop header folds to its operand when that operand is
  proven in [-2^60, 2^60), so a cursor advanced by a bounded step under `p >= 0` and `p <= end` guards (the
  bit-buffer refill of a decoder, a parser position) stays unboxed. Other casts are left alone. Size-built
  (`opt-size`, `wasm-compact`, `wasm-compact-mod`) functions never reach the pass (the unboxing cleanup does
  not call it for them), and functions with handler blocks, with `h.case` dispatch or with more than 1024
  blocks are returned unchanged. Work is bounded: each block's attributes are scanned once for the
  loop-header mark, however many edges enter it, and an O(I) scan collects the candidate casts before any
  CFG work (a function without one builds no dominator tree); the CFG, RPO, edge counts and dominators come
  from persistent maps only (O((B + E) log B) in both the Stage-0 VM and native code on reducible CFGs;
  irreducible CFGs fall back to iterative dominators bounded by the 1024-block cap), and the closing
  dead-code pass reuses that RPO (its block edits merge through one map in the Stage-0 VM, whose `vec-set`
  copies the whole vector); block environments live in a persistent map, the fact list of each queried SSA
  value is classified in one pass (its `range`, `fix` and length kinds together) and cached once per SSA
  name, and each interval query expands at most 48 operands on an explicit stack.
- **Packed-put writable flags** ([`xa-air-opt-pwf-fn`](../src/air/opt/xa_air_opt_pwf.aln), followed only by
  the back-edge trampoline collapse below): an in-place `put` on a unique `!i64-vec`, `!f64-vec`,
  `!i32-vec`, `!f32-vec` or `!u8-vec` (and a `strbuf-push-*!`, whose value check comes first and whose
  header-subtag guards are skipped when the builder's kind is proven) is lowered as a sandbox-mode check,
  optional header-subtag guards and the inline `rt_w1d_vec_writable` probe before its store, with a cold
  FBIP routine as the slow path. A forward walk in reverse postorder tracks which values are proven, on each
  edge, to be a writable container of the put's kind with sandbox mode not 2: the probe's writable edge
  proves its vector, and the proof follows the put's result into its join parameter and survives only
  instructions that cannot move, share or freeze an object (pure arithmetic and compares, loads, plain
  stores and the inline probes); any other instruction (a call, an allocation, a safepoint, a write barrier,
  an arena or catch op) clears every proof. Where some in-edges of a join prove a value and others do not,
  the join gets an `i64` flag parameter (1 on proving edges, the incoming flag on flagged ones, 0
  elsewhere), so a cold slow path or an overflow diamond between two puts costs one flag instead of the
  whole check. A later put on a proven container jumps straight to its store, and one on a flagged container
  tests the flag and runs the original checks only when it is 0. Loops take three walks: the first starts
  every cycle header empty, so each proof it leaves on a back edge was established inside the loop;
  the second joins those back-edge proofs with the header's entry edges, always as a flag (flag names are
  memoized per join, so a first-walk flag on a back edge is the later walk's flag of the same join);
  and the third walk preserves carried header flags across safe non-writing back-edges (blocks with only
  proof-preserving ops) rather than resetting them to 0. Only proofs of the header's parameters, taken from
  the edge arguments, and of values defined in blocks that strictly dominate the header cross it: a back
  edge's proof of a header parameter or of a value defined inside the cycle describes the previous trip's
  binding (a loop that swaps two containers would otherwise skip the checks of the one it did not just
  append to), and a parameter or instruction that binds a name drops any proof the name had. A tight append
  loop thus tests one loop-carried flag per iteration instead of its sandbox, subtag and ownership checks,
  and a growth call, allocation or other safepoint in the body passes 0 again. A non-versioned header
  carries flags up to 9 GPR parameters (`xa-air-pwf-gp-cnt`, counting only integer/val parameters;
  up to 12 GPR parameters for packed-vector loops via `xa-air-pwf-has-pvec-p`), and wider headers only when
  every trip runs an update's checks (no path from the header back to it avoids all check blocks of the
  update sites), where the flag replaces a sandbox, subtag and ownership check on each trip, and only
  outside a writable-versioned loop pair, whose fast clone runs without checks while a flag in the rarely
  run original would only add register pressure. A loop through the entry block gets a fresh
  parameter-passing entry block first, so the old entry can take the flag. The headers record their flags
  (`pwfc-` block attributes), and the ACR pass revokes them (`xa-air-pwf-uncarry-fn`: the flags become 0 and
  each test jumps to the full checks) before it puts a preemption poll, a GC safepoint, at every cycle
  header. A `switch` edge carries its block's exit proofs like a `jump` when every in-edge of its target
  comes from that one `switch` and the target has no parameters (a `case` jump table in front of a put, as
  in a sparse matrix row loop): such a target never needs a flag, so the `switch` terminator is never
  rewritten. The entry, handler blocks, catch targets, other switch targets and blocks with an unreachable
  predecessor are barriers, and a site is rewritten only when its skipped guard blocks hold nothing but
  guard computations used inside them.
- **Short-circuit BCE conjunction guard splitting**
  ([`xa-air-opt-split-and-guards-fn`](../src/comp/xa_comp_cnt_bce.aln#L940), pre-RA `-O2` non-`-Os` on
  x86-64 and AArch64): splits single-use multi-predicate `(br (l.ne/l.eq (l.and (l.zext b1) ...) 0) T F)`
  and `(br (l.and b1 b1) T F)` dispatch guards (up to 32 conjuncts, including single-use `sat_sub`
  `(l.ult x (l.select (l.uge len K) (l.sub len K) 0))` expansion) into short-circuit `br` chains so x86-64
  (`cmp; jcc`) and AArch64 (`cmp; b.cc`) fuse every compare+branch and drop `setcc`/`cset`/`movzbl`/`and`
  chains. Uses a bounded `O(B)` fast-exit pre-screen, `O(I)` nested-operand use scan (including `'blk-ref`,
  `'sw-arm`, and `'imm-fact` refs such as `h.catch.enter`), strict non-trapping purity (excluding loads,
  `l.tc.load`, div/rem, calls, stores), `O(k + |iv|)` position-marked conjunct ordering, lazy dominator
  checks that reject `"handler"` `sole-t` targets, and preserves `tgtF`'s coldness on shared fail
  trampolines. Wasm32 is intentionally excluded: Wasm32 has no flags register for `cmp+jcc` fusion, and
  splitting into chained blocks adds structured-CFG `block`/`br_if` nesting that increases `.wasm` code
  size.
- **Back-edge identity trampoline collapse**
  ([`xa-air-opt-lv-id-tramp-fn`](../src/air/opt/xa_air_opt_loop_slp.aln), the last AIR-L pass, on `loop-opt`
  functions of at most 600 blocks): an empty non-entry block with parameters and no attributes whose `jump`
  passes exactly its own parameters, in order, to a block that strictly dominates it (a back-edge forwarder,
  such as the merged latch of multi-latch BCE, never a preheader), that no `switch`, catch or case operand
  targets and whose parameters have no other use, is bypassed: its predecessors jump straight to the target
  with their own arguments, and the result is kept only when every reachable use is still dominated by its
  definition.
- **Consumed-builder freeze sites** (`xa-air-sbf-fn` in
  [`src/air/opt/xa_air_opt_pwf.aln`](../src/air/opt/xa_air_opt_pwf.aln), run on AIR-H as
  `xa-air-h2l-fn-with-data` starts): AIR lowering calls `rt_fbip_strbuf_to_str`, which retags a builder's
  block as the result string in place with zero copy and zero allocation (an 8-byte filler, the string with
  its NUL padding, and a filler over the rest or, at the young bump pointer or at an old bump pointer whose
  space is zeroed on reuse, the rest returned to the allocator; main-heap old-gen allocation relies on fresh
  zero-filled memory above the bump pointer), for a `strbuf-to-str` whose builder is uniquely owned.
  `strbuf-to-str` only borrows its builder, so the pass keeps a site only when no value that may hold the
  builder (the class closed over checks, refinements, copies, selects, the builder routines and block
  arguments) escapes through another kind of use or is live after the call; a use reachable from the call
  counts unless the path first re-enters the block that defines the value, which a loop building a fresh
  builder does. Every other site calls the copying `rt_b_strbuf_to_str`, which also takes sandbox mode 2,
  frozen, foreign or pre-arena builders and a tail over 4 KiB that is longer than the string.
- **Branchless `f64` min/max** ([`xa-air-opt-l-fminmax-fn`](../src/air/opt/xa_air_opt.aln), after the
  cleanup pipeline and before LICM): a block ending `br c T F`, where `c` is that block's
  `l.fcmp olt|ogt x y` and the two arms differ only in one `f64` value `t` / `f` with `{t, f} = {x, y}`,
  takes the selected value without branching. The arms either reach one join with arguments equal except at
  that position, or are empty parameterless blocks whose terminators (`ret`, `jump`, `tailcall`,
  `tailcall.u`) are equal but for that operand. `(if (f64< a b) a b)` becomes `l.fmin a b`,
  `(if (f64< a b) b a)` (the same as `(f64> b a)`) becomes `l.fmax b a`, and symmetrically for `f64>`;
  the select is exact for every NaN and signed-zero pair (Section 5.3). `<=` / `>=` shapes are never fused
  (`(a <= b) ? a : b` differs from `minsd` at `-0.0` / `+0.0` and at NaN). Orphaned arms are pruned and the
  dead compare is dropped. A loop-carried reduction keeps its branch: when the selected value flows back
  through block parameters into the parameter that holds one of its operands (a running
  `lo = (x < lo) ? x : lo`), the extreme rarely changes and the branch predicts almost perfectly, while a
  select would add its latency to the dependency chain of every iteration. A select carried through memory
  keeps its branch too ([`xa-air-opt-l-fmm-mem-carried-p`](../src/air/opt/xa_air_opt.aln)): when the
  selected value is stored to an element that a load feeding one of its operands reads a whole number of
  iterations later (affine store and load offsets in one induction variable, as in a projected Gauss-Seidel
  sweep that writes `v[i] = max(obstacle[i], ...)` and reads `v[i-1]`), a select would serialize that
  recurrence, while a predicted branch whose taken arm is a fresh load breaks it. An in-place
  `v[i] = min(v[i], d)` and stores to other elements keep their select. The offset analysis memoizes every
  SSA name it reaches within one query, so a shared index DAG costs linear time, and it treats any
  coefficient or constant of 2^28 or more as unknown, so no product of two terms can wrap.
- **Diamond fusion**: AIR-L combines adjacent diamonds testing the same condition. It rejects unsafe join parameters (such as `ptr` or protected `unique`/`young` facts), arms that kill a carried value, and rewrites that would disturb a pinned `h.refine` prefix.
- **Kind-contradicted guard folding**: legalization emits inline fast paths behind tag and header-subtag
  guards (`at`, `vec-ref`, `car`/`cdr`/`nth`, string, typed-vector, `f64` and symbol-key `get` paths) even
  when the operand's `kind` fact already rules the fast path out (`at` on a value known to be a map).
  AIR-L folds each guard whose tested tag or subtag no value of that kind can pass (the `h.is`
  representation test, so the `vec` family still admits raw structs; never a guard the fact satisfies) to
  its failing branch, so the dead fast path is pruned before the AIR-L verifier and the ACR pass, which
  verifies AIR-L, would see its out-of-bounds constant-offset loads.

- **Portable O(1) `case` dispatch** ([`xa-air-l-emit-case-plan`](../src/air/xa_air_lower_plan.aln#L2773)):
  lowering tag-partitions the scrutinee into (1) multiplicative perfect-hash symbol dispatch (name length
  plus 0-3 sampled ASCII bytes, clamped offsets for mixed-length sets, a power-of-two table of up to 256
  slots lowered to a dense `switch` with an exact `h.eq` slot check; symbols outside the hash fall through
  to a short chain), (2) unboxed fixnum dispatch through dense `switch` jump tables or `O(log n)` balanced
  binary search trees ([`xa-air-l-case-fx-emit-bst`](../src/air/xa_air_lower_plan.aln#L2656)), and (3) a
  linear fallback chain for the remaining keys. On x86-64, a `switch` index proven masked into `[0, span)`
  by a preceding `l.and` that clears the sign bit skips the jump-table bounds check. The symbol partition is
  chosen by an `h.is (kind symbol)` test, so a constant scrutinee (an inlined `nil`, say) folds it and no
  dead symbol block reaches the verifier.
- Sandbox compiles skip the AIR-H/AIR-L optimization passes (§5.6).
- Instrumented builds (`--profile*`, `--trace`, `--check-contracts`) skip inlining.
- At `-O2` on x86-64 (outside sandbox and instrumented builds), small private helpers that pass the AST
  inline screen are also inlined at the AIR level; the compiler keeps the inlined image only if it is at
  most 1% larger than the baseline. Thin callees of any visibility and module (a single-form body of at most
  16 AST nodes lowering to at most 8 AIR-H instructions over 8 blocks: getters, `f64` min/max/abs helpers,
  exported wrappers over a private kernel, a thin-to-thin chain collapsed into one body) are inlined first,
  at up to 16 non-cold sites per caller, loop-carrying functions first, while the module's AIR-H instruction
  count grows by at most 6%; the private helpers then take their remaining sites under the 1% guard.
  Each rewritten caller merges every block that a single unconditional `jump` enters into that jump's block
  (a parameter is bound to its argument only when the argument already carries the parameter's facts), so an
  inlined helper's `f64` result reaches an unboxed join instead of a single-entry `val` parameter.
  A dual-entry function's direct calls enter its raw worker, which inlines under its wrapper's screen.
  Every inlinee must hold no capability: the AIR verifier's capability walk under an empty grant
  ([`xa-air-m4b-inline-capfree-p`](../src/xa_comp_mod_m4b.aln)) finds no `(cap ...)` / `(caps ...)`
  attribute, privileged op, unproven-pure dynamic call or call of a function that holds a capability.
  Since the frontend checks the whole program against a `--caps` grant before lowering, a granted build
  inlines exactly like an ungranted one. Parallel workers otherwise specialize known closures but skip
  general inlining, to bound code size. Inlined leaf private helpers that hit a type-guard trap report the
  caller frame (matching existing x86-64 behavior).
- `-O1 == -O2 == GC64K` value and error parity is a gate for every pass.

---

## 11. Backend Kits

A target supplies:

- **MIR opcode set + encoder:** machine instructions and their bytes
- **instruction selection:** AIR-L to MIR with operand constraints
- **register file + ABI:** classes, pinned registers, runtime descriptors (§7.4-7.5)
- **frame / prologue / tail calls:** counted frames, R4 saves, guaranteed tail calls
- **branch range:** far-branch forms or relaxation
- **object formats:** ELF64, `XAO7` relocations, W^X JIT
- **syscall / TLS / atomics map:** §8, §9.1
- **SIMD lowering:** `v.*` ops

- **x86-64 (`src/be/x64/xa_be_x64.aln`)**: MIR builder, instruction selection (including AVX2/SSE2 SIMD),
  frames, a streaming peephole, and an emitter that lowers MIR to the x86-64 instruction IR (opcodes
  `0..248`, 208 and 209 being the packed `divpd` and `sqrtpd`, 210 and 211 the SIB vector load and store
  `movupd` / `movdqu` / `vmovupd` / `vmovdqu` over `[b + i*2^s + d]`, 212 to 214 the 256-bit `vsubpd`,
  `vdivpd` and `vsqrtpd`, 215 to 226 the scalar/vector FMA, signed dot-product, F16C, pack and compare ops,
  227 to 237 the privileged port I/O, MSR, RDRAND/RDSEED and HLT ops, 238 `div-r32`, 239 to 242 SHA-NI SHA-1
  `sha1rnds4`/`sha1nexte`/`sha1msg1`/`sha1msg2`, 243 and 244 SSE4.2 `crc32` byte/qword, 245 and 246
  zero-extending 16-bit loads `movzwq` `[base+disp]` / `[base+idx*1+disp]`, and 247 and 248 scale-1 SIB
  32-bit `mov` load/store `[base+idx*1+disp]`) that [`src/ir/xa_ir_asm.aln`](../src/ir/xa_ir_asm.aln)
  encodes directly into ELF64 segments, `XAO7` objects or W^X JIT buffers, with no external assembler or
  linker. A post-emission checker (`xa-be-x64-check-ir`) validates emitted code when checking is on, and
  JIT-capable binaries carry an ELF `PT_NOTE` capability marker. A branch on the inline
  `rt_w1d_vec_writable` or `rt_w1d_in_nursery` probe result fuses into the probe's own compare-and-jumps (no
  `setcc`, `test` or materialized flag), with the old-space window kept inline so a frameless function stays
  frameless. The 64-bit rotate idiom, `l.shl x k` and `l.shr x (64 - k)` (constant `1 <= k <= 63`, either
  order, both used only by the combine) combined by `l.or`, `l.xor` or `l.add`, selects one `ror r64, 64-k`
  (IR opcode 183, [`xa-air-rotl-match`](../src/air/xa_air.aln); opcode 182 is the Win64 page-probe pseudo-op
  only the COFF emitter inserts, so it never appears in MIR); AArch64 selects `ror xd, xn, #(64-k)`
  (`EXTR`). A register base plus register offset `i64` load or store selects one scale-1 SIB `mov` (IR
  opcodes 187 and 188); a plain `i64` load whose only use is an `add`/`sub`/`or`/`and`/`xor` stored straight
  back to the same base and offset, with only register-only, non-trapping ops in between, becomes one
  read-modify-write `op qword [b+i], src` (IR opcode 190,
  [`xa-be-x64-rmw-map`](../src/be/x64/xa_be_x64_api.aln)); and an `l.ctz` whose operand is nonzero on every
  path (it sits in the single-entry arm of a dominating `v != k` branch and is v for k = 0, or `v ^ k`,
  `v - k` or `~v` for k = -1) is a bare baseline `bsf` with no `cmov` zero fix-up (IR opcode 78,
  [`xa-be-x64-nz-ctz-map`](../src/be/x64/xa_be_x64_api.aln)), while BMI1 `tzcnt` (IR opcode 189) is emitted
  only inside `rt_has_bmi2` clones. `l.fmin` / `l.fmax` select `minsd` / `maxsd` (IR opcodes 184 / 185,
  `F2 0F 5D` / `F2 0F 5F`). An indexed `f64` / `f32` `l.loadx` (or an `l.load` through a single-use
  `b + i*2^k` pointer) into an XMM register selects one SIB `movsd` / `movss xmm, [b + i*2^s + d]` (IR
  opcodes 196 / 197, `(op xmm base idx disp s)`, `F2` / `F3 [REX] 0F 10 /r`), so a packed float vector read
  needs no address `lea` (`f64-vec` dot product, N = 1024, 50k reps: 426M -> 298M instructions, GCC `-O3`
  scalar 308M). Opcode 186 is the hardware fence. Opcode 191 is `align32`: module leaves that other
  functions of the module call start on a 32-byte boundary, and opcode 267 is `align64`: `-O2` tight
  back-loops align to 64-byte fetch/op-cache boundaries (`xa-align64-pad`). Pass 1 pads them against the
  chunk or stream offset, the chunk relaxer records the exact pad as `(191 n)` or `(267 n)`, the streaming
  encoder counts `align32` as three and `align64` as five alignment directives when bounding short branches,
  its vaddr-relative fast path checks the required base alignment (`xa-align-req-mask`), and a relaxed
  `(191 n)` / `(267 n)` is n fixed bytes everywhere, so the bytes always match the sizes. ELF and COFF
  x86-64 objects and the x86-64 XAO linker declare 64-byte `.text` alignment. Vector ops with no native SSE2
  / AVX2 form (i8 / i16 `v.sub` / `v.min` / `v.max`, and every op on a vector narrower than 16 bytes) run
  lane by lane through the frame's temporary slots with the native semantics (wrapping integer `v.sub`,
  signed integer `v.min` / `v.max`, float `v.min a b` = `a < b ? a : b`), and an op the lane type has no
  emulation for fails closed;
  [`tests/compiler/simd/p13_simd_lane_emul_test.aln`](../tests/compiler/simd/p13_simd_lane_emul_test.aln) checks them
  against AArch64 and alien-air-eval.
- **AArch64 (`src/be/a64/xa_be_a64.aln`)**: ARMv8-A 32-bit encoder, 2-segment ELF64 writer, MIR builder,
  instruction selection (including baseline ARMv8.0 128-bit and 2x128-bit NEON SIMD legalization via
  [`xa-be-a64-neon-w256-fn`](../src/be/a64/xa_be_a64_api_a.aln), `f32` sNaN-priority operand quieting via
  [`xa-be-a64-neon-f32-quiet-fn`](../src/be/a64/xa_be_a64_api_a.aln), and post-isel `ldr-rq`/`str-rq` ->
  `ldp`/`stp q` pairing via [`xa-be-a64-peep-pair-rq-loop`](../src/be/a64/xa_be_a64_asm_a.aln)),
  16-byte-aligned counted frames, fused branches, jump tables, far-branch widening (`adrp`+`add`, inverted
  `b.cond`+`b`), the standalone program builder, W^X JIT with instruction-cache maintenance, `XAO7` emission
  and a post-emission checker (`xa-be-a64-check-ir-opts`). Binaries run natively or under `qemu-aarch64`.
  [`src/be/a64/xa_be_a64_peep.aln`](../src/be/a64/xa_be_a64_peep.aln) adds three pieces. (1) f64 constants:
  `+0.0` is one `movi vN.2d, #0`, a VFP-encodable value (`+/-(1 + f/16)*2^e`, `-3 <= e <= 4`, such as `1.0`,
  `0.5`, `-2.5`) is one `fmov dN, #imm` (MIR `fmov-di`), and a pattern needing three or more `movz`/`movk`
  (`0.1`, `inf`, NaN) is loaded from an 8-byte data-pool record with `adrp`+`add`+`ldur d`
  (`R_AARCH64_ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC` in ELF objects, `PAGE21`/`PAGEOFF12` in Mach-O).
  (2) No-heap-regs (NHR) call facts: a module function that never allocates, never touches `hp`/`hl`/`fp`/TC
  slots or arenas and only calls NHR functions or audited runtime leaves (the x86-64 rules, additionally
  rejecting `l.tc.*`, any `l.arena*` op and `rt_w1d_strbuf_writable`) is proven by a greatest fixpoint over
  the call graph, and a direct `call` to one is not a safepoint, so callers of NHR leaves (and
  self-recursive NHR leaves) drop their counted GC frame, nil-filled slots and root staging (Section 6.1).
  AArch64 keeps `x26`/`x27` pinned in NHR code: its catch path restores neither register, so unlocking them
  would need the x86-64 header-tag restore protocol. (3) Post-RA peepholes: before the main peephole, a
  `cset` is moved past register/flag-neutral moves next to its `cmp #0`, so a boxed `fcmp` result fuses into
  one `csel` on the original condition. After it, self moves and moves overwritten by the next instruction
  are dropped, an `x29`/`sp` frame store immediately reloaded becomes nothing or a `mov`, and
  `cmp xR, #0; b.eq/b.ne` becomes `cbz`/`cbnz` when NZCV is dead on both paths. This runs before LDP/STP
  pairing. `l.fcmp` branches use one `b.<cc>` per IEEE predicate after `fcmp` (`olt`=`mi`, `ole`=`ls`,
  `ogt`=`gt`, `oge`=`ge`, `ult`=`lt`, `ule`=`le`, `ugt`=`hi`, `uge`=`pl`, `ord`=`vc`, `uno`=`vs`;
  `ueq` and `one` take two branches), all false or all true on NaN exactly as IEEE-754 requires.
- **wasm32 (`src/be/wasm/xa_be_wasm.aln`,
  [`src/be/wasm/xa_be_wasm_isel.aln`](../src/be/wasm/xa_be_wasm_isel.aln),
  `src/be/wasm/xa_be_wasm_isel_b.aln`, `src/be/wasm/xa_be_wasm_vec.aln`,
  [`src/be/wasm/xa_be_wasm_diet.aln`](../src/be/wasm/xa_be_wasm_diet.aln))**: a `(vec T N)` of 16 bytes is a
  `v128` local, and every `v.*` op lowers to WebAssembly SIMD128 (`0xFD` prefix; dual-width `lv-avx2`
  256-bit loops legalize to 2x128-bit SIMD128 via [`xa-be-wasm-w256-fn`](../src/be/wasm/xa_be_wasm_vec.aln)
  with paired `offset=16` single-`__wasm_chk32` bounds-checked load/store fusion via
  [`xa-be-wasm-vpair-plan`](../src/be/wasm/xa_be_wasm_vec.aln), while unsupported vector widths fail closed
  and `--wasm-no-simd` strips back to scalar). Reducible 2-block natural loops lower directly to native Wasm
  `loop ... br 0 ... end` across both SIMD and scalar/runtime code
  ([`xa-be-wasm-label-marks`](../src/be/wasm/xa_be_wasm_isel_b.aln)).
  `v.add`/`v.sub`/`v.mul`/`v.div`/`v.and`/`v.or`/`v.xor`/`v.cmpeq`/`v.cmpgt` and `v.sqrt` (`f64x2.sqrt`) are
  one lane instruction each (`i8x16.mul` is two `i16x8.extmul` and an even-byte `i8x16.shuffle`);
  integer `v.min`/`v.max` are `min_s`/`max_s` (`i64x2` as `gt_s` + `v128.bitselect`); float `v.min a b` /
  `v.max a b` are `f32x4`/`f64x2.pmin` / `pmax` applied to `(b, a)`, since `pmin(b, a) = (a < b) ? a : b`
  and `pmax(b, a) = (a > b) ? a : b` are exactly the AIR semantics (Wasm `min`/`max` propagate NaN and order
  `-0.0`, so they are never used). `v.broadcast` is `v128.const` for an integer immediate and a `splat`
  otherwise (i64 sources wrapped to i32 for narrow lanes), `v.extract` an `extract_lane` sign-extended into
  the i64 local, `v.movemask` a `bitmask` zero-extended to i64 (bit i from lane i, as `pmovmskb`), `v.widen`
  `i64x2.extend_low_i32x4_s` / `f64x2.promote_low_f32x4`, `v.reduce` a lane-order fold (the AArch64 NaN rule
  for float min/max), `v.sdot` native SIMD128 dot/widening-shuffle accumulation into `i32x4`, float `v.fma`
  per-lane exact `rt_fma_soft_f64` / `rt_fma_soft_f32`, `l.f16.*` and `v.f16.*` per-lane `rt_f16_to_f32` /
  `rt_f32_to_f16`, and `v.zeroupper` nothing. Linear-memory configuration
  ([`xa-be-wasm-mem-plan`](../src/be/wasm/xa_be_wasm_vec.aln)) supports `--wasm-max-pages <1..65536>`
  (validated to fit the static image plus the runtime startup heap: `--gc-size` nursery and 135,168-byte
  symbol table) and `--wasm-import-memory` (on `wasm32-unknown-unknown` only, importing linear memory 0 as
  `env.memory` and rejecting any colliding `extern-c` `env.memory` import). Every host-to-wasm activation
  entry ([`xa-be-wasm-enter`](../src/be/wasm/xa_be_wasm.aln)) calls `rt_wasm_sync_memlim` to resynchronize
  linear-memory bounds-check globals after any host-side `memory.grow()`, and calls `rt_wasm_reset_state` to
  recover shadow-stack, arena, and FFI state if a prior activation aborted with an uncatchable trap.
  Before encoding, joint function and `.data` reachability shaking
  ([`xa-be-wasm-layout-data-shaken`](../src/be/wasm/xa_be_wasm_vec.aln)) computes a least fixpoint over
  direct calls, `return_call`, `ref.func`, closure thunks, and data-label references (`a32`/`a64`) across
  runtime blocks, raw blocks, closures, and strings, dropping unreachable functions and dead static data
  blocks. The body post-pass ([`xa-obj-wasm-pp-copy-simd`](../src/obj/xa_obj_wasm.aln)) decodes every
  SIMD128 immediate (memargs, lane bytes, the 16 bytes of `v128.const` and `i8x16.shuffle`), and
  `xa-be-wasm-simd-selftest-cli` writes a fixture running every op on every lane shape that
  [`tests/compiler/simd/p11_autovec_v4_wasm_simd_test.aln`](../tests/compiler/simd/p11_autovec_v4_wasm_simd_test.aln)
  checks lane by lane in Node and Bun.
- **XAO linker ([`tools/xa_xao_linker.aln`](../tools/xa_xao_linker.aln))**: arch-tagged `XAO7` objects (with `BTBL` backtrace tables) plus `XSG8`/`XIF1`/`XPL2` caches, typed relocation records for AArch64 split-instruction `ADRP`+`ADD_LO12` and `CALL26`/`JUMP26`/`ABS64`, and range-extension veneers if `.text` exceeds ±128 MiB. For guard-eliding workers exported across separate-compilation units, [`tools/xao_linker/xa_xao_abi_entry.aln`](../tools/xao_linker/xa_xao_abi_entry.aln) vets every XIF1 `abi-entry` record schema and SHA-256 worker digest (`__air_w_<h16>_<name>`) before parsing (`xa-xao-abi-entry-check`), pins each worker alias to one defining object across the final consumed relocation stream (`xa-xao-abi-entry-verify-links`), and accepts relocations against one only as direct calls or jumps (linearly decoding x86-64 `.text` so every `text-rel32` lands on the `rel32` of a 5-byte `E8`/`E9`, or requiring AArch64 `CALL26` on `bl` / `JUMP26` on `b`), failing closed on any `cdata-rel64` data/address reference or provider lacking an emitter `abi-desc`.

---

## 12. Verification

- **AIR verifier** (`xa-air-verify-mod` in `src/air/xa_air.aln`; it checks every `--emit-air`/`--emit-air-l` module, sandbox JIT compiles and the runtime self-tests):
  - SSA dominance, block-parameter arity and types, terminators, tail position (none inside catch or arena regions);
  - P1, alloc → init → tag with full GC-safe initialisation and no safepoint between, `wb` for non-young `val` stores, no use after a reuse op or of arena-region values after arena exit;
  - `h.refine` pinned to its check edge; `young` recomputed and compared;
  - capability containment (a call or closure of a module function charges its effective mask, the least
    fixpoint of what its body uses plus a declared `!dyn`, as the frontend's capability inference computes
    it, so calling a function that declares an unused `!io` needs no `!io`; a function with a direct call
    out of the module charges its declared caps; the `(cap ...)` / `(caps ...)` attributes of a closure of a
    module function may name only valid capabilities that its creator holds or its target declares;
    a `__xa_b_*` or `__acr_b_*` closure is always the builtin's, checked by its attributes, even when a
    module function has that name), effect summaries, trap kinds;
  - constant offsets within known object kinds;
  - call-vs-callee `(attr abi ...)` consistency across direct calls and tail calls ([`xa-air-w13b-verify-abi-mod`](../src/air/xa_air_lower_dual.aln), invoked by [`xa-air-verify-mod`](../src/air/xa_air_verify.aln)), rejecting mismatched `raw-f64-v2`/`raw-mv` signatures or unexpected `(abi ...)` clauses on legacy callees;
  - privileged `l.isa` kind, arity, `i64` operand/destination typing, and AArch64 system-register allowlist and direction checks ([`xa-air-v-check-isa-inst`](../src/air/xa_air.aln));
  - atomics aligned with legal orderings.
- **Post-RA and post-emission checks** (per target, enabled together when checking is on): ABI, frame balance, R1-R4 after allocation, arena-exit scrubbing (§6.1), flag-liveness preservation and reserved-temp discipline (§7.3), pinned registers never written, a valid `N` for every linked frame. `alien-ir-verify --file`/`--air-file` checks AIR-H, AIR-L and MIR CFGs offline (SSA dominance, the op table and privilege across all blocks including unreachable ones, the AIR verifier's per-op operand and result typing, closure and arena-exit value typing, pointer provenance, P1, R1-R4, and MIR frame-address provenance: a copy of `rbp` or `rsp` keeps its provenance through every copy, arithmetic step and join, every frame check resolves its base through it, and it never leaves the register file but for the prologue `push rbp`, the `h.catch.enter` save into the free catch record and the multi-value marker; thread-context pointers are tracked the same way, with every store through one and every direct `gs:` store checked at its exact offset against the few public TC words unprivileged code may write (only values into the GC-scanned mv-roots and extra-args), every TC load outside an allowlist of plain-data words treated as a frame and TC pointer of unknown offset, no `rdgsbase`/`wrgsbase`, and the catch records a function installs kept as a stack: a record is installed only once its four fields are written and its saved `rsp` matches its handler's, the stack is empty again at every `ret` and tail jump, a handler is entered from every call and trap jump inside its record in the state there, never from above the record's saved `rsp`, and a catch-return never delivers a frame or TC pointer, a code label or a raw word; local code labels (catch handlers, jump-table words, code words of the thread context, and any arithmetic on a rip-relative label address) never reach memory, a catch-return or an indirect call or jump outside a verified jump-table dispatch, every label of a dump is defined once and only in the user code namespaces, a rip-relative `lea` takes only the address of a local label, a function entry, a jump table, a static data object (a raw address until its tag) or a ret-guarded tail-call dispatcher, no load or store goes through such an address, no direct call or jump targets a runtime data word or an internal runtime routine, rip-relative loads read only value slots, feature flags and profiling counters, and rip-relative stores write only profiling counters), with a corpus of negative faults. It accepts unprivileged modules only (as `xa-air-verify-str` does), so no `nogc` promise is honored, and it admits no raw `ptr` through memory, the TC block, a closure, a function signature or a call with unchecked result types: the P1 dataflow sees every derived pointer. The one exception to the privileged-op table is the C calls `call.ext`/`call.ext.raw`, typed as the compiler's verifier types them (C callee trusted, no `ptr` result); the FFI thread-context slots stay privileged. Memory contents, `call.rt` arguments and the compiler's value promises (`tag0`, facts) stay trusted, as in `xa-air-verify-str` ([Known Issues](internals.md#known-issues--open-work)).
- **AArch64 versioned `-v2` MIR dumps and strict-by-default `csp-v1` producer-ownership verification**
  ([`tools/ir_verify/xa_irv_a64_csp.aln`](../tools/ir_verify/xa_irv_a64_csp.aln),
  [`tools/ir_verify/xa_irv_a64_csp_bind.aln`](../tools/ir_verify/xa_irv_a64_csp_bind.aln)):
  `alien-ir-verify` requires `xa-air-a64-mir-dump-v2` roots by default (historical `-v1` roots require
  `--legacy-dump`), where every MIR entry carries `(ev 1 (csp-v1 ...))` evidence treated as an untrusted
  claim. Every binding inconsistency is fatal by default (`--strict-binding` is retained for CLI
  compatibility): the verifier independently checks counted-frame footprints and `x29`-derived stores,
  contiguous `imap` tiling of hot/cold/duplicate ranges and `def` anchors against the bound AIR-L function,
  bijection of `(air ...)` and `(rt ...)` call inventories with recomputed `nogc`/NHR safepoint bits,
  abstract value-token liveness across every cold safepoint site, save/reload/nil-scrub match, and
  caller-saved plus `x16`/`x17` scratch discipline.
- **Extended `f64` Tier-2 and `raw-mv` MIR verification**
  ([`tools/ir_verify/xa_irv_a64_tier2.aln`](../tools/ir_verify/xa_irv_a64_tier2.aln)): validates
  `(tier2-v1 ...)` evidence on both x86-64 and AArch64 with fail-closed AIR-L-to-MIR binding, untrusted
  evidence rejection, independent layout recomputation from bound AIR-L headers, derived Tier-2 call and
  entry-copy inventories, value-token dataflow for outgoing stack-slot stores and incoming `copy-def` loads,
  verified `raw-mv` `mvmin` tail-edge fixpoints, and TC `216..263` isolation.
- **x86-64 and AArch64 nursery headroom proofs**
  ([`tools/ir_verify/xa_irv_dataflow.aln`](../tools/ir_verify/xa_irv_dataflow.aln),
  [`tools/ir_verify/xa_irv_a64_frame.aln`](../tools/ir_verify/xa_irv_a64_frame.aln)): every unsaved bump of
  the pinned nursery pointer (`r12` on x86-64, `x27` on AArch64) must be 8-byte aligned, positive, and
  backed by proven headroom below `r13` / `x26` from either a dominating compare-and-branch or an
  immediately preceding `rt_alloc` call whose constant request satisfies `0 < k <= 32768` bytes (requests
  above 32,768 bytes route to old-gen and leave `hp` unchanged, granting zero nursery headroom).
- **Unprivileged AIR-bound MIR rejection of privileged ISA ops**: privileged ISA opcodes (x86-64 `in`/`out`,
  `rdmsr`/`wrmsr`, `hlt` opcodes `227..234` and `237` checked in
  [`tools/ir_verify/xa_irv_mir.aln`](../tools/ir_verify/xa_irv_mir.aln); AArch64 privileged/system ops
  checked in [`tools/ir_verify/xa_irv_a64_frame.aln`](../tools/ir_verify/xa_irv_a64_frame.aln)) are rejected
  fail-closed in unprivileged AIR-bound MIR dumps even in default (non-`--strict-unpriv`) mode, and always
  under `--strict-unpriv`.
- **Byte-grounded linked-image `(fpre avx2-fma)` verification**
  (`alien-ir-verify --image <exe> --air-file <dump>`,
  [`tools/ir_verify/xa_irv_fpre.aln`](../tools/ir_verify/xa_irv_fpre.aln)): grounds production-linked x86-64
  ELF user code via trusted encoder re-encoding and SHA-256 digests, checks runtime data objects/roots and
  `(fpre avx2-fma)` feature preconditions, and decodes all executable bytes fail-closed so no FMA3/AVX2/F16C
  instruction is reachable without a dominating check of the startup feature flag.
- **AIR interpreter** ([`tools/xa_air_eval.aln`](../tools/xa_air_eval.aln), `build/alien-air-eval`) runs **both AIR-H and AIR-L**. Differential runs compare the interpreter on AIR-H (independent of H→L lowering) against native x86-64 and AArch64 (`qemu-aarch64`), and [`xa_fuzz`](../tools/xa_fuzz.aln) feeds all of them. `--check-facts` asserts the dynamically checkable facts (§4.2); `unique`/`young`/`noescape`/`immutable` are verified statically only.
- **Lean:** the source model is unaffected by AIR. Lowering, instruction selection, allocation and the runtime are trusted, checked by the verifiers above and by differential testing, not proved in Lean; this page claims no more than that.

---

## 13. Open Design Questions

- Whether the AST `-O2` passes should move into AIR-H.
- Whether cross-module `noalloc`/`total`/unboxed-signature summaries should be exported in `XIF`/`XAO` instead of the conservative defaults (§1).
- Fact soundness stays the main review focus: an unjustified `unique`, `young` or `range` fact silently miscompiles. Pinned refines, the `young` recomputation, consume-on-reuse and the checking interpreter are the defences, and every fact producer is a review target.

---

## Appendix A: Header Kinds

- **8:** pair (24 B)
- **16:** string (+8 len, +16 bytes)
- **24:** symbol (name, hash, chain)
- **32:** closure
- **40:** cell (runtime only)
- **48:** BigInt (sign, nlimbs, u32 limbs)
- **56:** f64-vec
- **64:** ext-bytes (48 B, 1 GC-traced backing slot at +8, base/off +16, byte_len +24, slot_and_gen +32, owner_id +40)
- **72:** pid
- **88:** f32-vec
- **104:** vec (structs and ADTs too)
- **120:** raw-f64 struct
- **136:** i64-vec
- **152:** raw-i64 struct
- **168:** map (count, HAMT root)
- **176:** future
- **184:** i32-vec
- **200:** slice (base, off, len)
- **216:** boxed f64
- **232:** HAMT node
- **248:** u8-vec

## Appendix B: Thread Context Slots

Slot names and offsets are defined by `xa-air-tc-slot-info` in `src/air/xa_air.aln` and are identical on both targets (x86-64 `gs:` base, AArch64 `x28`). Selected:

- **`base` / `thread-kind`:** 0 / 8
- **`nursery-start/end/size`:** 16/24/32
- **`old-start/end/bump`:** 40/48/56
- **`old-alt-start/end`, `semi-size`:** 64/72, 80
- **`weak-sym-head/dirty`:** 104/112
- **`remset-buf/count/cap`:** 120/128/136
- **`gc-minor/major-cnt`, `gc-bytes-alloc/live`:** 144/152, 160/168
- **`extra-argc`:** 200
- **`catch-top`:** 208
- **`mv-count/marker`:** 216/224
- **`mv-roots` *:** 232-263
- **`jit-roots` *:** 280-295
- **`sandbox`:** 320-399
- **`jit-chain` *:** 400
- **`caps-mask`:** 496
- **`stack-limit`:** 504
- **`extra-args` *:** 512-8703
- **`catch-records`:** 8704-
- **`arena-stack`:** 63424
- **`sb-stack-limit`:** 65472
- **`root-stash` *:** 65480
- **`arena-base/depth`:** 65488/65496
- **`errbuf`:** 65536
- **`ffi-saved-hp` / `ffi-saved-hl`:** 70016 / 70024
- **`ffi-host-gs`:** 70032
- **`ffi-depth`:** 70040
- **`ffi-last-err`:** 70048
- **`ffi-saved-fp`:** 70056
- **`ffi-cleanup-top`:** 70064
- **`ffi-tramp-prev`:** 70072
- **c-str scratch top (raw TC offset):** 70080 (reset on actor exit; scratch arena occupies 70144-72191)
- **wasm32 arena-save / x86-64 standalone thread registry (raw TC offsets):** 70088 (`arena-save` on wasm32; spawned-thread stack top on x86-64 standalone `--out-obj`), 70096 (`next`), 70104 (`prev`)
- **`arena-epoch` / `arena-epoch-gen`:** 70112 / 70120 (active lazy per-arena epoch and monotonic per-TC generator for arena-born old-gen `!strbuf` writability)
- **`arena-epochs`:** 72192-72703 (64 saved outer `arena-epoch` qwords restored on nested `with-arena` exit/unwind)
- **`ext-bytes-owner-id` / `ext-bytes-tab-ptr` / `ext-bytes-tab-cap` / `ext-bytes-live-cnt`:** 73728 / 73736 / 73744 / 73752 (per-thread pinned host-mapping owner ID, private slot-table pointer/capacity, and unreleased slot count; ACR `rt_acr_madvise_pages` starts at 73760)
- **arena prefault high-water mark (raw TC offset):** 73760 (monotonic page-aligned per-TC address limit for
  main-thread non-ACR `rt_w1s_arena_grow_pf` background nursery prefaulting; zeroed by
  `rt_w1s_nursery_unmap` and ACR `rt_acr_madvise_pages` on actor reuse)
- **arena saved nursery-end (raw TC offset):** 73768 (pre-growth `nursery-end` saved on first `rt_w1s_arena_grow` so outermost `with-arena` exit and non-sandbox GC drop region growth back to the active soft young end or `base + nursery-size`, with outermost exit preserving growth state across `rt_w1s_arena_do_reset` so `rt_w1s_arena_shrink_ret` may run a fail-open Path-B minor GC when nursery occupancy is high; zeroed by ACR `rt_acr_madvise_pages` on actor reuse)
- **arena nursery-compaction abort cooldown (raw TC offsets):** 73816 (single-value non-map arena frames)
  and 73824 (single-value map-allocating arena frames, selected when `arena-stack[d].flags` bit 2 is set by
  `rt_b_map_put`, `rt_w1d_map_put_unchecked`, or `rt_w1d_map_alloc`/`_slow`). Both slots are bypassed in
  sandbox mode 2 and cleared when nonzero on every ACR actor retirement in `rt_acr_tc_ffi_release` and on
  every live-parked TC detach in `rt_acr_tc_put`. Each slot packs remaining skips `sk` [`0..47`] in bits
  `0..5`, backoff level `lvl` [`0..7`] in bits `6..8`, and a 55-bit full-period LCG state `s` in bits
  `9..63` stepped via `s' = (25214903917 * s + 19194025463083391) mod 2^55`. When `sk > 0`, exit skips
  `evac_nur` and decrements `sk` in the selected slot; when `sk == 0`, `ok == 1` or an unarmed exit clears
  bits `0..8` of only the selected slot while preserving `s` (so interleaved map-free frames never reset
  `TC+73824`, while frames whose temporary maps do not escape clear `TC+73824` once probed at `sk == 0`;
  if `sk > 0`, the exit decrements `sk` and takes old-gen first); armed aborts escalate the selected slot
  preserving `s`: child-map `ok == 3` [`>= 4 KiB` unwound prefix] jumps from `lvl = 0` to `lvl = 3` [`4`
  skips], `lvl = 5` [`16` skips], then draws `32 + ((s' >> 51) & 15)` [`32..47`], while high-live `ok == 0`
  [`live_cap + 8 >= max(c1, 64 KiB)`] primes for one exit [`lvl = 1`, `0` skips] before escalating `4, 16`
  [`lvl = 3, 5`] and `32..47`; if `u_cap`, `c2`, or a cooldown skip forced old-gen promotion and initial
  old-gen `rt_w1s_old_try_init` fails, exit retries `rt_w1s_arena_evac_nur` with the full active nursery
  scratch `min(hl, nursery-end)` before raising `rt_gc_oom`.
- **multi-value arena nursery-evacuation cooldown (raw TC offsets):** 73920 (MV non-map arena frames) and
  73928 (MV map-allocating arena frames, selected by `arena-stack[d].flags` bit 2), completely disjoint from
  single-value `TC+73816` / `TC+73824`. Bypassed in sandbox mode 2. Each slot packs 7-bit skips `sk`
  [`0..111`] in bits `0..6`, 2-bit level `lvl` [`0..3`] in bits `7..8`, and either 55-bit LCG state in bits
  `9..63` (stock threads / Wasm32) or the 48-bit active ACR actor tag (`AcrActor*`, `TC+122888`) in bits
  `16..63` (auto-invalidating across distinct actor descriptors, while recycled actor descriptors inherit at
  most 111 bounded dirty-exit skips). Checked in frameless `rt_arena_exit_mv` before tail-calling
  `rt_w1s_arena_exit_mv_slow`; armed MV aborts escalate `16 -> 64 -> 96..111` skips (fixed `96` on ACR),
  while successful rewind or `ok == 1` clears bits `0..8` of only the selected MV slot.
- **exclusive-LOS inline writability mask (`wr-los-mask`, raw TC offset):** 73936 (fail-closed `0` by
  default and cleared on every arena/sandbox/steal/re-entrant/EH/ACR transition; self-healed to `2` solely
  by `rt_x64_wr_slow` on a verified regular-thread exclusive LOS hit when `arena-base == 0`,
  `arena-depth == 0`, `sandbox in {0, 3}`, and `non-main != 2`). Paired with object header bit 1 (`2`,
  combined with LOS bit 2 = `4` as `6`) on exclusively owned regular-thread packed-vector LOS slabs
  (`rt_w1s_worker_slab_alloc`, cleared by a single CAS in `rt_w2p_los_share` before any refcount increment
  or exclusive hold transfer in `rt_w2p_xfer_pack_opt`, `rt_w2p_xf_val_slow`, and
  `rt_w2p_sbin_register_tc`, or with `store-rel` on freeze in `rt_w1s_freeze_xf_leaf`, and masked off
  perm/heap copies via `and hdr -7`). Outside `with-arena`, `rt_x64_wr_slow` and the portable
  `rt_w1d_vec_writable` also require the slab owner word (`m+40`) to equal the steal frame in `TC+69632`,
  or the `TC` when it is `0`; `rt_w1s_los_reg` and a sole-hold adoption set it. Hot `-O2` loop-bearing x86-64
  `l.vec.writable` probes test `TC[73936] & [obj]` inline before falling through to `rt_x64_wr_slow`.
- **`--lib` runtime transient init-error slot (raw TC offset):** 73984 (non-spoofable per-TC canonical
  transient message pointer `val->i64 msg`, cleared to `0` before every `rt_lib_run_init_on_tc` /
  `rt_lib_run_mod_init_on_tc` attempt, cleared unconditionally on every user `(error ...)` / `rt_b_error` /
  `rt_b_error_str` / `rt_err_val`, and cleared in `rt_fatal_str` whenever `TC+73984 != msg`; written
  exclusively by runtime `rt_gc_oom` (`rt_d_msg_gc_oom`) and non-sandbox-2 `rt_sb_stack_err`
  (`rt_d_msg_stk_ovf`) on non-wasm32/non-freestanding builds, and saved/cleared/restored across
  `rt_b_unwind_protect` cleanup execution so caught cleanup traps preserve an outer transient rethrow while
  only uncaught non-transient cleanup errors latch permanently at `-1` (uncaught transient OOM /
  stack-overflow errors during cleanup keep retryability), ensuring `--lib` init retry never trusts user
  error text).

`*` = scanned by the GC (extra arguments only up to `extra-argc`). Raw data must never be stored in scanned slots.
