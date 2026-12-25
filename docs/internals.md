# Alien Compiler & Runtime Internals

This document is the engineering reference for Alien's self-hosted compiler: the module layout, the AIR pipeline and native backends, optimization tiers, the memory and concurrency runtimes (including the opt-in ACR green-actor runtime), runtime authoring in Alien-S, and current known issues / open work.

For user-facing documentation, see the [Docs Index](README.md), [Language Guide](language-guide.md), [Concurrency Guide](concurrency-guide.md), [ACR Reference](acr.md), [API & Builtins Reference](api-reference.md), [CLI & Tooling](cli-and-tooling.md), [Verification & Security](verification-and-security.md), and [Benchmarks & Charts](benchmarks.md). The IR itself is specified in [AIR](air.md).

## Table of Contents

1. [Compiler Architecture & Self-Hosting](#compiler-architecture--self-hosting)
   - [Compiler Source Layout (`src/`)](#compiler-source-layout-src)
   - [Bootstrap & Stage-2 == Stage-3 Fixed Point](#bootstrap--stage-2--stage-3-fixed-point)
   - [Typechecker & Frontend Pipeline](#typechecker--frontend-pipeline)
   - [Toolchain Support: Traits & Constrained Generics (`alien-render`, `alien-fmt`)](#toolchain-support-traits--constrained-generics-alien-render-alien-fmt)
   - [AIR Pipeline & Native Backends](#air-pipeline--native-backends)
   - [Deterministic Parallel Codegen](#deterministic-parallel-codegen)
2. [Optimization Tiers (`-O1` vs `-O2`)](#optimization-tiers--o1-vs--o2)
   - [`-O1` (Default Fast Agent Loop)](#-o1-default-fast-agent-loop)
   - [`-O2` (Opt-In Optimizing Tier)](#-o2-opt-in-optimizing-tier)
   - [Semantic Preservation & Differential Verification](#semantic-preservation--differential-verification)
3. [Memory Model, Adaptive 2-Gen GC & Symbol Table](#memory-model-adaptive-2-gen-gc--symbol-table)
   - [Strict Immutability & Const-Frozen Globals](#strict-immutability--const-frozen-globals)
   - [Adaptive 2-Generation Cheney GC & Per-Thread Nurseries](#adaptive-2-generation-cheney-gc--per-thread-nurseries)
   - [Scoped `(with-arena ...)`, Shared Binaries & Persistent Collections](#scoped-with-arena--shared-binaries--persistent-collections)
   - [Lock-Free SWAR Symbol Table](#lock-free-swar-symbol-table)
   - [Nestable `xa-try` Runtime Internals](#nestable-xa-try-runtime-internals)
4. [Concurrency Architecture & Opt-In Green-Actor Runtime (ACR)](#concurrency-architecture--opt-in-green-actor-runtime-acr)
   - [Zero-Copy Borrowed Fork-Join Parallelism](#zero-copy-borrowed-fork-join-parallelism)
   - [Native Linux `clone` Actors & Remote TCP Transport](#native-linux-clone-actors--remote-tcp-transport)
   - [Opt-In M:N Green-Actor Runtime (ACR: `--acr`)](#opt-in-mn-green-actor-runtime-acr---acr)
5. [Runtime Authoring: Alien-S v2 & Typed Alien-S](#runtime-authoring-alien-s-v2--typed-alien-s)
6. [Known Issues & Open Work](#known-issues--open-work)
   - [Correctness & Parity (Open)](#correctness--parity-open)
   - [Intentional, Documented Behaviors](#intentional-documented-behaviors)
   - [Test-Coverage Gaps](#test-coverage-gaps)

---

## Compiler Architecture & Self-Hosting

Alien compiles pure S-expression ASTs through one portable SSA pipeline (AIR) across 10 targets spanning x86-64, AArch64, and WebAssembly (`wasm32`): standalone, static, zero-libc Linux ELF64 executables by default, relocatable ELF64 / Apple Silicon Mach-O 64 / Win64 COFF64 objects, final `.wasm` / WASI modules, `XAO7` objects for incremental builds, strict W^X in-process JIT code, and (through the source-level tools) kernel-checked Lean 4 proofs ([Multi-Target Guide](multi-target.md)). The entire compiler (`build/xa_compiler_all.aln`) and all 17 native tools in [`tools/`](../tools/) (the CLI [`xa_cli.aln`](../tools/xa_cli.aln), parallel HMAC-SHA256-authenticated `XAO7`/`XSG8`/`XPL2`/`XIF1` linker [`xa_xao_linker.aln`](../tools/xa_xao_linker.aln), proof-carrying parallel E-graph optimizer [`xa_opt.aln`](../tools/xa_opt.aln), Lean 4 extractor [`xa_lean.aln`](../tools/xa_lean.aln), native certifying formal verifier [`xa_verify.aln`](../tools/xa_verify.aln), comment-preserving formatter [`xa_fmt.aln`](../tools/xa_fmt.aln), AIR/MIR CFG verifier and encoder cross-checker [`xa_ir_verify.aln`](../tools/xa_ir_verify.aln), translation-validation driver [`tools/tv/alien_tv_driver.aln`](../tools/tv/alien_tv_driver.aln), human code-review & compact renderer [`xa_render.aln`](../tools/xa_render.aln), reference interpreter [`tools/eval/`](../tools/eval/) and its [CLI driver](../tools/xa_eval_ext.aln), AIR interpreter [`xa_air_eval.aln`](../tools/xa_air_eval.aln), differential fuzzer [`xa_fuzz.aln`](../tools/xa_fuzz.aln), self-test harness [`xa_self_test.aln`](../tools/xa_self_test.aln), executable script runner [`xa_run.aln`](../tools/xa_run.aln), parallel test/examples/verify runner [`xa_run_tests.aln`](../tools/xa_run_tests.aln), AlienMVC CLI [`tools/mvc/alien_mvc.aln`](../tools/mvc/alien_mvc.aln), and AlienOS package tool [`tools/scripts/alien-pkg.aln`](../tools/scripts/alien-pkg.aln)) are written in pure-by-default Alien itself (zero mutable variables, dogfooding `!map`, [`with-arena`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15), and [`pmap-vec`](api-reference.md#zero-capability-pure-concurrency)).

Compiled Alien binaries and the compiler itself require **only the Linux kernel**. Day-to-day developer
tooling (incremental XAO cache, script/test runners) additionally assumes a POSIX shell and standard
coreutils/findutils. There are exactly two exceptions in the entire repo: the one-time cold `make bootstrap`
needs a C11 compiler + `libm`, and `make verify`
([`./bench/verify/run_verify.aln`](../bench/verify/run_verify.aln)) needs only `lean` (zero `python3`;
failing closed without `lean`). See [CLI & Tooling](cli-and-tooling.md) for the full dependency matrix.

### Compiler Source Layout (`src/`)

The compiler source is organized into **271 modular `.aln` files** (251 core modules plus 20 opt-in ACR modules) listed in `COMPILER_MODULES` in [`../Makefile`](../Makefile) and concatenated in dependency order (the order below) into build-time `build/xa_compiler_all.aln` via `make assemble` (for out-of-tree scratch assembly into `<dir>/xa_compiler_all.aln`, `build/alien --assemble <dir>`). All compiler modules must remain **Stage-0 compliant** (`def`, `let`/`let*`, `->>`, `cond`, zero non-tail direct self-recursion, `xa-` namespace prefix, no sibling collisions) so they remain cold-bootstrappable through [`tools/bootstrap/stage0_vm.c`](../tools/bootstrap/stage0_vm.c).

- **x86-64 Encoder & Object Emitters:**
  - **Module:** [`src/ir/xa_ir_asm.aln`](../src/ir/xa_ir_asm.aln)
  - **Responsibility:** x86-64 instruction set (opcodes `0..446`), direct ELF64 and W^X JIT streaming assembler, `-O2` running GC-slot counts (`xa-gcd-run`), radix-trie and hash-AVL helpers
- **n/a:**
  - **Module:** `src/xa_obj_{elf,macho,coff,wasm}.aln`
  - **Responsibility:** Relocatable object & binary emitters: `ELF64` (`xa_obj_elf.aln`, sizing unsized code symbols), Apple `Mach-O 64` (`xa_obj_macho.aln`), Win64 `COFF64` + `.pdata`/`.xdata` (`xa_obj_coff.aln`, which fails closed on unwind entries that are out of order, out of `.text` bounds or exceed the one-byte `UNWIND_INFO` prolog fields), and WebAssembly `.wasm` binary encoder (`xa_obj_wasm.aln`)
- **Embedded Standard Library:**
  - **Module:** [`src/stdlib/xa_stdlib.aln`](../src/stdlib/xa_stdlib.aln)
  - **Responsibility:** 100% tail-recursive Lisp parser ([`parse-lisp`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)), `format-sexp`, 88-column `format-program`, canonical [`map-keys`](api-reference.md#persistent-32-way-hamt-maps-map) sort ([`xa-std-sort-keys`](../src/stdlib/xa_stdlib.aln#L1577)), persistent `pvec-*`
- **n/a:**
  - **Module:** [`src/stdlib/xa_stdlib_embed.aln`](../src/stdlib/xa_stdlib_embed.aln)
  - **Responsibility:** Embedded stdlib S-expression AST serialized for standalone ELF64/XAO linking
- **AIR Core, Lowering & FFI ABI:**
  - **Module:** [`src/air/xa_air.aln`](../src/air/xa_air.aln)
  - **Responsibility:** AIR-H / AIR-L data structures, op/type/effect/trap tables (`call.ext`/`call.ext.raw`), 10-bit capability mask (`0..1023`), header kinds and TC slots, parser, canonical printer, verifier
- **n/a:**
  - **Module:** [`src/air/xa_air_lower.aln`](../src/air/xa_air_lower.aln)
  - **Responsibility:** AST -> AIR-H lowering (continuation machine), closed-world `def-` guard elision and the unboxed `f64` internal calling convention, `(pvec T)`, struct and ADT guards, [`rt_tail_guard`](../src/air/rt/xa_air_rt_link_b.aln#L1055) classification, interprocedural effect fixpoint, and AIR-H -> AIR-L legalization (including vector shape facts)
- **n/a:**
  - **Module:** [`src/comp/xa_ffi_abi.aln`](../src/comp/xa_ffi_abi.aln)
  - **Responsibility:** `(export-c ...)` / `(extern-c ...)` parsing, closed v1 FFI type and ABI validation, `--lib-prefix` collision checks, and deterministic C99/C++ `--emit-header` generation
- **Portable Runtime & OS PAL (Alien-S v2):**
  - **Module:** [`src/air/rt/xa_air_rt.aln`](../src/air/rt/xa_air_rt.aln)
  - **Responsibility:** Alien-S v2 privileged compiler, hierarchical `(impl ...)` target-chain dispatch, Typed Alien-S expander (`xa-air-rt-s-*`), and the core runtime (pairs, strings, vectors, symbols, copying GC, `rt_tail_guard`)
- **n/a:**
  - **Module:** [`src/air/rt/xa_air_rt_pal.aln`](../src/air/rt/xa_air_rt_pal.aln)
  - **Responsibility:** OS Platform Abstraction Layer (`rt_pal_*` for Linux static syscalls, Linux `--lib` pthreads, and Apple `libSystem` public ABI). File, process, and `--lib` lifecycle forms live in [`src/xa_air_rt_pal_lib.aln`](../src/xa_air_rt_pal_lib.aln).
- **n/a:**
  - **Module:** [`src/xa_air_rt_w1_num.aln`](../src/xa_air_rt_w1_num.aln)
  - **Responsibility:** BigInt (including 2-limb u64 format and 18-digit chunk parsing), IEEE-754 `f64`, Ryu shortest-decimal printer, Eisel-Lemire parser
- **n/a:**
  - **Module:** [`src/air/rt/xa_air_rt_w1_data.aln`](../src/air/rt/xa_air_rt_w1_data.aln)
  - **Responsibility:** HAMT maps, slices, packed vectors (AVX2/SSE2 and 128-bit NEON kernels, FMA 4-chunk
    `f64-vec` reductions), bytes, SHA-256/HMAC-SHA256; companion data-runtime shards cover
    AEAD/Keccak/NTT/ECC (`xa_air_rt_w1_data_aead.aln`), RFC 8452 AES-256-GCM-SIV, compiled P-256 comb, and
    the `secret-slot-*` non-moving `MADV_DONTDUMP`/`MADV_WIPEONFORK` builtins with expanded AES-GCM key
    cache (`xa_air_rt_w1_data_siv.aln`), BLAKE2b (`xa_air_rt_w1_data_blake2b.aln`), SHA-1/HMAC-SHA1
    (`xa_air_rt_w1_data_sha1.aln`), keyed HMAC and zero-allocation QUIC v1 1-RTT packet protection
    (`xa_air_rt_w1_data_hmac.aln`), and CT Montgomery modexp (`xa_air_rt_w1_data_modexp.aln`).
    Hand-emitted x86-64 hardware crypto leaves live in `xa_comp_aead_x64.aln`, AVX-512 SIMD leaves
    (`rt_aead_aes256_gcm_siv_hw`, `rt_sha512_blocks_avx512`, `rt_aead_chacha20_avx512` with AVX-512 IFMA
    Poly1305, `rt_keccak1x_avx512`, `rt_keccak1x_absorb_avx512`) live in
    [`src/comp/xa_comp_aead_simd_x64.aln`](../src/comp/xa_comp_aead_simd_x64.aln), and AVX-512 IFMA52 +
    BMI2+ADX Montgomery modexp leaves (`rt_mont_amm_ifma20_hw`, `rt_mont_amm_ifma40_hw`,
    `rt_mont_amm_ifma20_x2_hw`, `rt_mont_gather_zmm_hw`) live in
    [`src/comp/xa_comp_modexp_x64.aln`](../src/comp/xa_comp_modexp_x64.aln).
- **n/a:**
  - **Module:** [`src/xa_air_rt_w1_sys.aln`](../src/xa_air_rt_w1_sys.aln)
  - **Responsibility:** Closures, HOFs, arenas, 2-generation GC with remembered set, 16K keyed-wymix symbol table, OS/file/`AF_UNIX` syscalls (`statx -> newfstatat` fallback), CLI driver flags, native S-expression parser/formatter
- **n/a:**
  - **Module:** [`src/xa_air_rt_w2_sb.aln`](../src/xa_air_rt_w2_sb.aln)
  - **Responsibility:** Sandbox, fuel metering, `seccomp-bpf`, W^X JIT
- **n/a:**
  - **Module:** [`src/air/rt/xa_air_rt_w2_par.aln`](../src/air/rt/xa_air_rt_w2_par.aln)
  - **Responsibility:** Work-stealing pool, futures, actors, monitors, 5-class transfer pool, distributed TCP
- **n/a:**
  - **Module:** [`src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln`](../src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln)
  - **Responsibility:** Reader and shard list for the preassembled x86-64 runtime templates (format, decoder, packed record index)
- **n/a:**
  - **Module:** `src/xa_air_rt_x64_tmpl_{core,num,data,sys,sb,par,pal}.aln`
  - **Responsibility:** Generated tables of preassembled x86-64 templates (including `-O2` GC-slot variants), one self-contained shard per portable runtime source module, linked by x86-64 compiles instead of lowering each routine
- **AIR Optimizer & Register Allocator:**
  - **Module:** [`src/air/opt/xa_air_opt.aln`](../src/air/opt/xa_air_opt.aln)
  - **Responsibility:** Target-neutral AIR-H and AIR-L optimization passes (`xa-air-opt-*`)
- **n/a:**
  - **Module:** [`src/air/xa_air_ra.aln`](../src/air/xa_air_ra.aln)
  - **Responsibility:** Shared MIR register allocator: liveness, hole-aware linear scan, parallel-copy resolver, frame layout and scrub plans, `O(N)` sandbox allocator, post-RA checker (`xa-air-ra-*`)
- **Target Backend Kits:**
  - **Module:** [`src/be/x64/xa_be_x64.aln`](../src/be/x64/xa_be_x64.aln)
  - **Responsibility:** x86-64 kit: MIR builder, instruction selection (AVX2/SSE2 SIMD and R4 byte-lane leaves in [`src/be/x64/xa_be_x64_media_leaf.aln`](../src/be/x64/xa_be_x64_media_leaf.aln)), frames, streaming peephole, emitter, checker, W^X JIT
- **n/a:**
  - **Module:** [`src/be/a64/xa_be_a64.aln`](../src/be/a64/xa_be_a64.aln)
  - **Responsibility:** AArch64 kit: ARMv8-A encoder, ELF64 writer, MIR builder, instruction selection (128-bit NEON SIMD and R4 byte-lane leaves in [`src/be/a64/xa_be_a64_media_leaf.aln`](../src/be/a64/xa_be_a64_media_leaf.aln)), frames, emitter, checker, standalone program builder, W^X JIT
- **n/a:**
  - **Module:** [`src/be/a64/xa_be_a64_peep.aln`](../src/be/a64/xa_be_a64_peep.aln)
  - **Responsibility:** AArch64 post-RA peepholes (`cset` sinking, dead/self moves, frame reload forwarding, `cbz`/`cbnz` fusion), no-heap-regs call facts (callers of NHR leaves drop counted GC frames), f64 constants (`movi`, `fmov #imm`, data-pool `adrp`+`ldr d`) ([AIR §11](air.md#11-backend-kits))
- **n/a:**
  - **Module:** [`src/be/wasm/xa_be_wasm.aln`](../src/be/wasm/xa_be_wasm.aln)
  - **Responsibility:** WebAssembly (`wasm32`) kit (`xa_be_wasm.aln`, `xa_be_wasm_isel.aln`,
    `xa_be_wasm_isel_b.aln`, `xa_be_wasm_vec.aln`,
    [`src/be/wasm/xa_be_wasm_media_leaf.aln`](../src/be/wasm/xa_be_wasm_media_leaf.aln),
    [`src/be/wasm/xa_be_wasm_diet.aln`](../src/be/wasm/xa_be_wasm_diet.aln),
    [`src/be/wasm/xa_be_wasm_cfg.aln`](../src/be/wasm/xa_be_wasm_cfg.aln)): verified AIR-L -> Wasm32
    lowering (2x128-bit SIMD128 `v128` auto-vec, native SIMD128 R4 media leaves, and lowering of every `v.*`
    op), shadow-stack copying GC with zero-alloc Jonkers threaded in-place mark-compact fallback under
    `--wasm-embedded`, WASI/host FFI bridge, single-pass closed-world runtime shake, fail-closed stub
    verifier, and flow-sensitive string-print specialization
- **Frontend (42 core `src/comp/xa_comp_*.aln` modules; 56 `xa_comp_*.aln` total across `src/comp/` and held flat `src/xa_comp_mod*.aln` / `src/xa_comp_aead_x64.aln`):**
  - **Module:** [`src/comp/xa_comp_mac.aln`](../src/comp/xa_comp_mac.aln)
  - **Responsibility:** Module/context structs, 484 builtins across `src/comp/xa_comp_mac.aln` (412) + `src/comp/xa_comp_word.aln` (72), gradual type representation and builtin signatures, type-alias expansion, `struct`/`data`/`match` and module-macro expansion with template hygiene
- **n/a:**
  - **Module:** [`src/comp/xa_comp_traits.aln`](../src/comp/xa_comp_traits.aln)
  - **Responsibility:** Wave-T9C traits and constrained generics (`xa-tr-*` passes A and B, separate-compilation metadata), Wave-T14 cross-unit constrained generic templates (`xa-tgx-*`), cross-module `.xao` interface seeding, and the free-var/purity/caps/shake/fixparam prepasses
- **n/a:**
  - **Module:** [`src/comp/xa_comp_traits_mp.aln`](../src/comp/xa_comp_traits_mp.aln), [`src/comp/xa_comp_traits_at.aln`](../src/comp/xa_comp_traits_at.aln)
  - **Responsibility:** Wave-T15 Feature A: multi-parameter traits (trait records, `:where` constraints,
    impl overlap and matching, `__xa_trait_meta2` / `__xa_impl_meta2` interface records) and associated
    types (declarations, impl bindings, projections such as `(Elem c)` and their normalization).
    [`src/comp/xa_comp_traits_xu.aln`](../src/comp/xa_comp_traits_xu.aln) carries parameterized impls and
    trait default methods across separately compiled units (`__xa_pimpl_meta` / `__xa_tdef_meta` records,
    cross-unit instantiation and default inheritance, recursive-group COMDAT identities).
- **n/a:**
  - **Module:** [`src/comp/xa_comp_tref.aln`](../src/comp/xa_comp_tref.aln), [`src/comp/xa_comp_trdyn.aln`](../src/comp/xa_comp_trdyn.aln)
  - **Responsibility:** Wave-T18 Pillar B: effect-polymorphic traits (header effect parameters, effect
    normal form and variance, impl effect arguments, `:where` on parameterized impls, determined effects per
    specialization, the `__xa_trait_meta2` slot 8 / `__xa_impl_meta2` slot 6 effect records) and object-safe
    `(dyn Trait)` existentials (object safety in Pass A, metadata-only `" dyn:<trait>"` structs, `pack-dyn`
    thunks and slot calls in Pass B, the `__xa_dynpack` / `__xa_dynm` / `__xa_dynself` / `__xa_dynabs`
    checker markers, opacity and the capability arms).
- **n/a:**
  - **Module:** [`src/comp/xa_comp_types.aln`](../src/comp/xa_comp_types.aln)
  - **Responsibility:** Bidirectional type inference, the `xa-gtyp-*` gradual and strict unifier, predicate narrowing, closed unions, length vectors, and the `xa-typ-chk-*` static checks
- **n/a:**
  - **Module:** [`src/comp/xa_comp_types_strict.aln`](../src/comp/xa_comp_types_strict.aln)
  - **Responsibility:** Strict-mode typed-`(pid M)` / closure nominal analysis, rigid type-parameter refinement and opaque derived-element helpers, and strict `apply`/`spawn` checks
- **n/a:**
  - **Module:** [`src/comp/xa_comp_newtype.aln`](../src/comp/xa_comp_newtype.aln), [`src/comp/xa_comp_nt_erase.aln`](../src/comp/xa_comp_nt_erase.aln)
  - **Responsibility:** Wave-T21 Pillar A: compiler-native nominal `newtype`. `xa_comp_newtype` desugars
    `(newtype Hdr Base [field])` (top level and module bodies) into a one-field struct carrier
    `(struct Hdr (field (__xa_ntbase Base)))`, collects ` ?ntmeta:` / ` ?ntrep:` (chains, cycles,
    representation classes), emits the cast-based helpers and the seven-element `__xa_newtype_meta` record,
    rejects in the scan pre-pass any other definition of a generated helper name of a local or imported
    newtype in the unit (`xa-nt-chk-helper-redefs`, mirrored by `xae-t21a-chk-helper-redefs` in
    `alien-eval`), types the nominal code `"nt:<n>:<rk>"` in both checkers (`<n>-p` admissibility, equality,
    refined `any` flow) and rewrites `!N` / `&N` / bare affine `N` into `__xa_ntu` / `__xa_ntb`.
    `xa_comp_nt_erase` is the one erasure stage: `xa-infer-types-mod-core` erases every module once
    (` ?nt_erased`), `xa-nte-stage` moves erasure before the `-O2` transforms, helper calls become their
    argument (guarded only when the operand's base kind is not statically known), unreferenced helpers are
    dropped and `xa-nte-assert-done` fails the build on any surviving `nt:` code or cast; it also owns the
    XIF1 newtype records, the `t21` marker, and the per-producer `xif-unit` group check.
- **n/a:**
  - **Module:** [`src/comp/xa_comp_sym.aln`](../src/comp/xa_comp_sym.aln)
  - **Responsibility:** Wave-T12 literal (singleton) symbol types, closed symbol unions, symbol-type
    narrowing on equality tests, the exhaustiveness check behind `case`, closed-world interprocedural
    string-length propagation (`xa-air-opt-prop-sym-len-fns`), the non-negativity GFP / shifted-length edge
    solver (`xa-air-ounn-solve`), 1-hop store-pair BCE helpers (`xa-air-spb-hop-*`), and the `-O2`
    string-index offset-check normalizer and dominated `l.ult` folder (`xa-air-opt-off-ult-norm-fn`).
    Also see cross-target MIR tail-jump block deduplication (`xa-be-x64-dedup-tail-blks` in
    [`src/be/xa_be_leaf_meta.aln`](../src/be/xa_be_leaf_meta.aln) and `xa-be-a64-dedup-tail-blks` in
    [`src/be/a64/xa_be_a64_api_a.aln`](../src/be/a64/xa_be_a64_api_a.aln)).
- **n/a:**
  - **Module:** [`src/comp/xa_comp_vecn.aln`](../src/comp/xa_comp_vecn.aln)
  - **Responsibility:** Length-indexed vector types: kinds and runtime descriptors, literal and generic-parameter lengths, surface parsing and the one-role-per-parameter signature check, length unification in the generic checker, packed-builtin length refinement, and the shared-length runtime entry guard
- **n/a:**
  - **Module:** [`src/comp/xa_comp_vecn_lin.aln`](../src/comp/xa_comp_vecn_lin.aln)
  - **Responsibility:** Canonical linear length arithmetic, collision-free descriptors, and whole-signature guards
- **n/a:**
  - **Module:** [`src/comp/xa_comp_vecn_unify.aln`](../src/comp/xa_comp_vecn_unify.aln)
  - **Responsibility:** Transactional length-equation solving and length inference for vector builtins
- **n/a:**
  - **Module:** [`src/comp/xa_comp_refine.aln`](../src/comp/xa_comp_refine.aln)
  - **Responsibility:** Refinement type aliases, struct/ADT field invariants and static struct encapsulation: desugars refined aliases and refined binders into inline refinements before type-alias expansion, builds the generated constructor/updater/accessor contracts, and seals `vec-set`/`put` writes into declared struct and ADT values
- **n/a:**
  - **Module:** [`src/comp/xa_comp_refine_ctr.aln`](../src/comp/xa_comp_refine_ctr.aln)
  - **Responsibility:** Wave-T18D refinements split out of `xa_comp_refine.aln`: container-element refinements and their generated all-elements loops, element checks on writes into refined containers, and the cross-unit refinement metadata (`__xa_type_meta` slot 5) seeded into the desugaring tables (`xa-ref-build-tabs`)
- **n/a:**
  - **Module:** [`src/comp/xa_comp_rec.aln`](../src/comp/xa_comp_rec.aln), [`src/comp/xa_comp_rec_ty.aln`](../src/comp/xa_comp_rec_ty.aln)
  - **Responsibility:** Wave-T15 Feature B: typed structural record maps. `xa_comp_rec` parses and validates `record` / `!record` types, builds canonical shapes and runtime guard predicates for AIR lowering; `xa_comp_rec_ty` checks records in the generic checker (rows, `&open`, literal versus annotated mode).
- **n/a:**
  - **Module:** [`src/comp/xa_comp_mpat.aln`](../src/comp/xa_comp_mpat.aln), [`src/comp/xa_comp_mty.aln`](../src/comp/xa_comp_mty.aln)
  - **Responsibility:** Wave-T18 Pillar A: record patterns `(record ...)`, type patterns `(: p T)`, typed
    `match` and the binding forms `if-some` / `when-some` / `if-match` / `when-match`. `xa_comp_mpat`
    (expander, `xa-mpat-*`) compiles record arms into one probe expression (one map lookup per field, all
    structural tests before any default, each default at most once) and builds runtime type tests from raw
    types; `xa_comp_mty` (generic-checker half, `xa-mty-*`) runs admissibility, exactness, reachability and
    exhaustiveness over runtime-class atoms and types pattern binders from the 4-slot `__xa_uniq` marker
    specs `__xa_mexh`, `__xa_mty`, `__xa_msrc`, `__xa_mfld`, `__xa_mdflt`, `__xa_nn`, `__xa_many` and
    `__xa_mchk` (a per-position admissibility check of a type pattern, `t` at run time), which the
    annotation strip removes before lowering
- **n/a:**
  - **Module:** [`src/comp/xa_comp_o2.aln`](../src/comp/xa_comp_o2.aln)
  - **Responsibility:** `-O2` free-variable check, weighted parameter ordering, leaf-loop and inline tables, slice deforestation, AST simplification, FBIP linear-ownership, `noalloc`, `$f64` dual-entry and multi-value analyses
- **n/a:**
  - **Module:** [`src/comp/xa_comp_caps.aln`](../src/comp/xa_comp_caps.aln)
  - **Responsibility:** Per-function effect and capability verification (pure-by-default, `!dyn`, `.xao2`), affine `!T` uniqueness and `with-arena` purity checking, and `&rest` runtime lowering
- **Module Driver:**
  - **Module:** [`src/xa_comp_mod.aln`](../src/xa_comp_mod.aln)
  - **Responsibility:** Compiler entrypoints (ELF64, `XAO7`, W^X JIT, sandbox), the AIR driver (frontend prep, lowering, optimization, parallel codegen, runtime selection and linking), x86-64 runtime trampolines, and the warm compile daemon
- **Module Scope:**
  - **Module:** [`src/comp/xa_comp_modscope.aln`](../src/comp/xa_comp_modscope.aln)
  - **Responsibility:** Module-scope trait-capture scanning (which names a `(module ...)` body binds and calls), the module-preserving printer behind the Tier-2 macro cache, and the privacy record that carries a module's private names through a cross-unit `.xme` expansion
- **Word Builtins:**
  - **Module:** [`src/comp/xa_comp_word.aln`](../src/comp/xa_comp_word.aln)
  - **Responsibility:** Builtin table, type and `-O2` purity facts, and the inline AIR-H to AIR-L lowering
    of the fixnum word loads (`bytes-u16-at`, `bytes-u32-at`, `bytes-u56-at`, `bytes-u16be-at`,
    `bytes-u32be-at`), the 64-bit loads with their cold BigInt path (`bytes-i64-at`, `bytes-u64-at`), the
    unboxed float loads (`bytes-f64-at`, `bytes-f32-at`, `bytes-f64be-at`), the
    `strbuf-push-u16!`/`-u32!`/`-u56!`/`-u64!` and `strbuf-push-f64!`/`-f32!` appends, `fxmulhi` and the
    shared in-place ownership guard of the inline FBIP fast paths; type facts for `f64-vec-make`, the ASCII
    case maps (`bytes-ascii-upcase`, `bytes-ascii-downcase`) and the range hashes (`bytes-xxh32`,
    `bytes-xxh64`, `bytes-xxh64-low`)
- **DWARF CFI:**
  - **Module:** [`src/dwarf/xa_dwarf_cfi.aln`](../src/dwarf/xa_dwarf_cfi.aln)
  - **Responsibility:** `-g` unwind tables: a table-driven x86-64 length decoder over the final code, a per-function CFA dataflow shared with AArch64 (frame pointer, return address and callee-saved registers) that emits the `.debug_frame` CIE/FDEs ([DEBUG-INFO.md](debug-info.md#4-cfi-model-for-alien-frames))
- **DWARF Debug Info:**
  - **Module:** [`src/dwarf/xa_dwarf.aln`](../src/dwarf/xa_dwarf.aln)
  - **Responsibility:** `-g` entry (`xa-compile-air-m4b-elf-dbg`) and ELF finisher hook: function model from the final label table, the source definition-line scanner, DWARF 4 `.debug_info`/`.debug_line`/ranges, `.symtab`, and the appended section table ([DEBUG-INFO.md](debug-info.md))
- **DWARF Objects:**
  - **Module:** [`src/dwarf/xa_dwarf_obj.aln`](../src/dwarf/xa_dwarf_obj.aln)
  - **Responsibility:** `-g` for `--out-obj` / `--link-*`: post-pass over the finished x86-64 or AArch64 ELF object that appends the DWARF sections with `.rela.debug_*` relocations, inserts the debug section symbols and renames local functions to source names ([DEBUG-INFO.md](debug-info.md#6-relocatable-objects---out-obj--g---link---g))
- **DWARF Statement Lines:**
  - **Module:** [`src/dwarf/xa_dwarf_stmt.aln`](../src/dwarf/xa_dwarf_stmt.aln)
  - **Responsibility:** `-g` statement-level lines: source position tables, AIR `src` stamping during AST lowering, the x86-64 map from final instructions back to positions (zero-size `xdbg_*` labels) and peephole transparency ([DEBUG-INFO.md](debug-info.md#2-statement-level-lines))
- **DWARF AArch64:**
  - **Module:** [`src/dwarf/xa_dwarf_a64.aln`](../src/dwarf/xa_dwarf_a64.aln)
  - **Responsibility:** `-g` for AArch64: the fixed-width decoder feeding the shared CFA dataflow, the AArch64 linker capture hook and the `xa-compile-air-a64-elf-dbg` entry ([DEBUG-INFO.md](debug-info.md#4-cfi-model-for-alien-frames))
- **DWARF Parameters:**
  - **Module:** [`src/dwarf/xa_dwarf_loc.aln`](../src/dwarf/xa_dwarf_loc.aln)
  - **Responsibility:** `-g` formal parameters: names from the function table, an x86-64 register-effect classifier, entry-region location tracking and `.debug_loc` lists ([DEBUG-INFO.md](debug-info.md#5-formal-parameters))
- **Opt-In ACR Runtime (`--acr`):**
  - **Module:** [`src/acr/xa_acr_driver.aln`](../src/acr/xa_acr_driver.aln)
  - **Responsibility:** ACR compiler bridge: manifest records, native relocation, static-data driver, and rewrite/CFG self-tests
- **n/a:**
  - **Module:** [`src/acr/xa_acr_x64_switch.aln`](../src/acr/xa_acr_x64_switch.aln)
  - **Responsibility:** x86-64 green-context switch (`rt_acr_ctx_switch`), saved-frame layout and fresh-context entry trampoline
- **n/a:**
  - **Module:** [`src/acr/xa_acr_a64_switch.aln`](../src/acr/xa_acr_a64_switch.aln)
  - **Responsibility:** AArch64 green-context switch (`rt_acr_a64_ctx_switch`, TC pinned in `x28`)
- **n/a:**
  - **Module:** [`src/acr/xa_acr_links.aln`](../src/acr/xa_acr_links.aln)
  - **Responsibility:** Links, exit trapping and exit signals for supervision trees
- **n/a:**
  - **Module:** [`src/acr/xa_acr_runtime.aln`](../src/acr/xa_acr_runtime.aln)
  - **Responsibility:** ACR runtime manifest, static data, handwritten x86-64 stubs, and actor ABI routines
- **n/a:**
  - **Module:** [`src/acr/xa_acr_runtime_core.aln`](../src/acr/xa_acr_runtime_core.aln)
  - **Responsibility:** Actor storage, descriptor table, timers, runqueues, and per-worker 256-slot Split Chase-Lev lock-free work-stealing deques (with locked overflow FIFO fallback)
- **n/a:**
  - **Module:** [`src/acr/xa_acr_runtime_sched.aln`](../src/acr/xa_acr_runtime_sched.aln)
  - **Responsibility:** Worker startup and scheduling, message delivery, context handoff, and actor reaping
- **n/a:**
  - **Module:** [`src/acr/xa_acr_dirty_io.aln`](../src/acr/xa_acr_dirty_io.aln)
  - **Responsibility:** Dirty I/O ABI wrappers, static state, and manifest
- **n/a:**
  - **Module:** [`src/acr/xa_acr_dirty_io_pool.aln`](../src/acr/xa_acr_dirty_io_pool.aln)
  - **Responsibility:** Dirty I/O worker pools and job handlers
- **n/a:**
  - **Module:** [`src/acr/xa_acr_reactor.aln`](../src/acr/xa_acr_reactor.aln)
  - **Responsibility:** Non-blocking I/O reactor (`epoll` + `eventfd2` / `io_uring` on Linux, `kqueue` + `EVFILT_USER` on Apple), sharded across `src/xa_acr_reactor_{uring,core,net,node}.aln` and [`src/acr/xa_acr_uring_pbuf.aln`](../src/acr/xa_acr_uring_pbuf.aln) for Unix-domain, IPv4/IPv6 TCP/UDP, and distributed node socket I/O
- **n/a:**
  - **Module:** [`src/acr/xa_acr_reactor_tcp.aln`](../src/acr/xa_acr_reactor_tcp.aln)
  - **Responsibility:** Owned-handle TCP reads into per-worker 64 KiB scratch regions (or a host thread's stack buffer)
- **n/a:**
  - **Module:** [`src/acr/xa_acr_par.aln`](../src/acr/xa_acr_par.aln)
  - **Responsibility:** Structured parallelism on green actors: `future`, `force`, `pmap`, `pmap-vec`, `pfold`, `par-run` and `par-let` run as ACR actors instead of stock OS worker threads
- **n/a:**
  - **Module:** [`src/acr/xa_acr_pass.aln`](../src/acr/xa_acr_pass.aln)
  - **Responsibility:** AIR-L audit, actor rewrite, preemption poll insertion, and the post-RA x86-64 machine-CFG preemption verifier
- **n/a:**
  - **Module:** [`src/acr/xa_acr_compile.aln`](../src/acr/xa_acr_compile.aln)
  - **Responsibility:** x86-64 ACR compile pipeline
- **n/a:**
  - **Module:** [`src/acr/xa_acr_compile_a64.aln`](../src/acr/xa_acr_compile_a64.aln)
  - **Responsibility:** AArch64 ACR compile pipeline

The list above groups the main compiler modules by subsystem rather than listing all 271 modules; `COMPILER_MODULES` in [`../Makefile`](../Makefile) is the authoritative full list.

*(Incremental dev builds of the modular compiler are also supported via `make compiler-fast`, which invokes `build/alien-link` with per-module `.xao` caching.)*

### Bootstrap & Stage-2 == Stage-3 Fixed Point

On a fresh Linux x86-64 (or macOS Apple Silicon) host with no prebuilt `build/alien-compiler`, a single cold bootstrap builds the full self-hosted chain. "Stage-2 == Stage-3 fixed point" means the compiler compiles itself twice and both outputs are byte-identical, proving deterministic, self-consistent builds (Stage 1 is built by the one-time C Stage-0 VM from Alien source, Stage 2 by Stage 1, and Stage 3 by Stage 2):

```text
tools/bootstrap/stage0_vm.c  (C11 + libm, one-time)
        │  make bootstrap
        ▼
  Stage-1 native ELF64   (built by Stage-0 VM from build/xa_compiler_all.aln)
        │  compiles build/xa_compiler_all.aln
        ▼
  Stage-2 native ELF64   ──┐
        │  compiles        ├─► cmp stage2 stage3  ==  EXACT BYTE-FOR-BYTE FIXED POINT
        ▼                  │
  Stage-3 native ELF64   ──┘
```

- `make compiler` (`build/alien-compiler`) always verifies `cmp stage2 stage3` on cache miss and stores the SHA-256-checked binary in `.build_cache/` (`NO_CACHE=1` forces full re-verification).
- **Evicted compiler selftests ([`tests/compiler/selftest/`](../tests/compiler/selftest/) &
  `build/alien-compiler-selftest`)**: The 7 compiler/AIR/backend unit-selftest suites live under
  `tests/compiler/selftest/` rather than `src/`, so `build/alien-compiler` and Stage-1/2/3 bootstrap never
  link test fixtures. On Linux, `make build/alien-compiler-selftest` (invoked automatically by `make test`,
  `make check`, `make test-mt`, `alien-test` Phase 23, and `tk/resolve-selftest-compiler`; override via
  `SELFTEST_COMPILER`) links them on demand into a SHA-256-cached binary; macOS dispatches them via
  [`tests/multi_target/platforms/darwin_portable_test.aln`](../tests/multi_target/platforms/darwin_portable_test.aln).
- The Stage-0 VM runs the same AIR pipeline as the native compiler. Because x86-64 runtime routines come preassembled from the [`src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln`](../src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln) shards, the VM never re-lowers the runtime.
- After Stage-1 exists, `gcc`, `as`, `ld`, `libc`, and Python are never used to compile the compiler or tools.
- **Stage-0 compliance gate (`alien-test` Phase 0)**: scans every compiler defun and checks that the
  compiler modules concatenate to exactly `build/xa_compiler_all.aln` and that the embedded stdlib matches
  its source (`stdlib==embed`), with zero non-tail direct self-recursion, every definition in the `xa-`
  namespace, and no name collisions with the tool sources in `tools/`. It also lints the
  [`tests/regress/`](../tests/regress/) corpus the way Phase 23 prepares it (a valid first-line
  `;; regress:` header with a strict mode list, and a `NAME.expected` per case), so a malformed case fails
  this fast gate instead of only a full corpus run. Finally it holds the compiler's
  [init prefix](#init-prefix-and-static-quote-images) to its budget.
- **Macro expansion under Stage-0**: the compiler's own `defmacro`s expand through the same sandboxed walker
  during the cold bootstrap. [`xa-umac-scratch-caps`](../src/xa_comp_mod_macro.aln#L1485) passes the
  non-forgeable `xa-macro-scratch-caps` vector (its only effect: the scratch compile drops `--strict-types`)
  on native hosts and `"none"` on the Stage-0 VM, whose interpreted `xa-jit-sandbox` accepts only caps
  strings and never type-checks; [`xa-umac-stage0-host-p`](../src/xa_comp_mod_macro.aln#L1480) tells them
  apart by the VM's 2-slot `xa-jit-sandbox-stats` results.
- **Stage-0 C VM & Phase 0 full typing/effect syntax**: Both
  [`tools/bootstrap/stage0_vm.c`](../tools/bootstrap/stage0_vm.c) and Phase 0 of `alien-test` support
  `(type ...)` aliases, explicit function-level type and effect parameters `(def (name a b !e) ...)`, 3-arg
  `(fn (A ...) R eff)`, nullable `(? T)`, fixed-arity `(tuple ...)`, parameterized `(future T)`,
  `(values ...)`, typed `lambda` (params + `-> RetType`) and typed `bind`/`mv-let` binders (rejecting `!`
  unique annotations on `lambda`/`bind`), parameterized containers (`(vec T)`, `(list T)`, `(pvec T)`,
  `(map K V)`, `(!vec T)`, `(!map K V)`), and typed `let`/`let*` annotations so compiler modules
  ([`src/`](../src/)) can adopt them while remaining cold-bootstrappable.

### Typechecker & Frontend Pipeline

Alien's frontend ([`src/comp/xa_comp_mac.aln`](../src/comp/xa_comp_mac.aln), [`src/comp/xa_comp_types.aln`](../src/comp/xa_comp_types.aln), [`src/xa_comp_mod.aln`](../src/xa_comp_mod.aln), [`src/air/xa_air_lower.aln`](../src/air/xa_air_lower.aln)) pairs gradual or strict offline unification checking with unconditionally enforced runtime guards on both targets:

- **Zero-cost nominal newtypes (`xa-nt-*`, `xa-nte-*`)**: `newtype` is desugared before user macros into a
  struct carrier, collected between struct headers and bodies, checked nominally by the mono and generic
  checkers, and erased by one stage owned by `xa-infer-types-mod-core` after the last nominal check and
  before the codegen type table, the let-annotation strip and the unboxed `f64` calling convention, so every
  front end (stock, multi-target object, JIT, per-unit XAO) erases. A newtype program then emits the same
  AIR-L as its hand-written base-type twin (the Phase 21 `t21a_air_identity_*` gate).
- **Type alias expansion (`xa-ta-*`)**: Runs **before [`xa-mac-collect-structs`](../src/comp/xa_comp_mac_struct.aln#L1194)**, validating alias headers, rejecting direct/mutual cycles and arity mismatches, and expanding `(type ...)` references across `struct`, `data`, `def`, `lambda`, `bind`/`mv-let`, and `let`/`let*`/`par-let` annotations before macro/struct expansion.
- **Declaration and expression validation**: The frontend rejects duplicate `struct` or `data` type names and collisions between them. Dotted lists are valid data, but an application or `recv-match` clause list must have a proper argument list. The macro and validation passes diagnose malformed syntax before code generation.
- **Unified generic, nullable, tuple, future, multi-value & effect checker (`xa-gtyp-*`)**: Runs
  unification-based checking ([`xa-gtyp-check-mod-lim`](../src/comp/xa_comp_types_chk.aln#L1399)) over
  parameterized containers (`(vec T)`, `(list T)`, `(pvec T)`, `(map K V)`, `(pair A B)`, `(!vec T)`,
  `(!map K V)`), nullable `(? T)` (collapsing `(? (? T))`) with flow-sensitive predicate narrowing
  (`xa-gtyp-narrow-env-loop` / `xa-gtyp-narrow-pred-type`), fixed-arity heterogeneous `(tuple T1 T2 ...)`
  with constant-index checking and compile-time bounds rejection, parameterized `(future T)` with
  `(force f)` unwrapping and `(futurep x)` narrowing, statically checked `(values T1 T2 ...)` with typed
  `bind`/`mv-let`, optional typed `lambda` (contravariant params, covariant return, inline shadow-proof
  `__xa_b_*` runtime guards), generic `struct`/`data` declarations, explicit function-level type/effect
  parameters (`?gfntp:`), and effect-annotated/effect-polymorphic 3-arg `(fn (A ...) R eff)` without `!dyn`.
- **Bidirectional `(fn ...)` & heterogeneous container tracking**: Checks higher-order calls and `lambda` arguments bidirectionally against `(fn (A ...) R [eff])` signatures, and tracks statically heterogeneous list/vector literals as `("h" C)` so gradual interop with bare `list`/`vec` stays sound without silently unifying conflicting element types into a homogeneous `(list T)`/`(vec T)`.
- **Runtime guards (`opt:*`, `tup:N`, `future`, `pvec`, closed unions) on both targets**:
  - `opt:<inner>` guards short-circuit `nil` (tag `7`) and run the inner guard on non-`nil` values; `tup:<N>` checks `vecp` (tag `5`, subtag `104`) plus exact `vec-len == N`; `future` checks tag `5`, subtag `176` (`futurep`); `pvec` validates the 5-slot `'__pvec` invariants.
  - Closed unions `(or T1 T2 ...)` are represented in the compiler as the `(cons 'or ...)` type form (a list
    headed by the `'or` symbol whose tail holds the alternative member types) and participate in
    flow-sensitive predicate narrowing alongside `(? T)`. During lowering, each `(cons 'or ...)` parameter
    or return annotation lowers to a disjunctive tagged runtime membership guard that checks each
    alternative's tag/predicate guard in order, succeeding as soon as one alternative matches and raising a
    type error otherwise. Typed actor handles `(pid M)` check `send` payloads statically against `M` and
    lower to the runtime `pidp` guard; typed `&rest (xs (list T))` binds the variadic tail as a proper list
    checked against `(list T)`.
  - Effect parameters on `struct`, `data`, and `type` headers (`(struct (Router !e) ...)`, applied as
    `(Router !io)`) are separated from value type parameters by the same partition the effect-polymorphic
    `def` header uses, and the effect argument is erased before lowering: it has no value representation, so
    `(Router !io)` and `(Router !pure)` share one layout and one guard. An effect parameter is **covariant
    exactly when all of its occurrences in the declaration's field types are positive**: a narrower effect
    set then widens into a wider position and a join of two instantiations is the union of their effect
    sets, while the opposite direction is rejected. A single negative occurrence (a `fn` parameter, a `vec`
    or `map` element, or a non-covariant slot of another type) forces an exact match, which is what stops an
    effectful callback from being supplied where a pure one was promised. Value type parameters stay
    invariant. A length-indexed vector annotation (`(vec T N)`, `(f64-vec N)` .. `(u8-vec N)`) likewise
    keeps the unindexed representation and lowers to one entry check, and at `-O2` the exact length it
    proves feeds bounds-check elimination: the H->L vector shape walk (`xa-air-h2l-vs-*`) turns the guard's
    `len == K` edge into an exact-length fact, so constant indices below `K` load unchecked and `len` folds
    to `K`.
  - The three numeric annotations differ only in their guard: `i64` (alias `fixnum`) tests the 61-bit fixnum
    range, `int` tests exact integerhood so an arbitrary-precision BigInt passes, and `num` (alias `number`)
    tests exact integerhood or `f64p`. They are accepted in every type position, including container element
    types, closed-union members, `impl` targets and trait method signatures. An integer literal outside the
    signed 64-bit range infers `int`, never `i64`, in the compiler, `alien-eval`, `alien-verify` and
    `alien-lean` alike, and the `fixnump` builtin is the guard that narrows an `int` or `num` back to `i64`.
    `num` and `number` may be shadowed by an explicit user `struct`, `data`, `type` or `trait` declaration
    (a module-scoped one keeps its module-qualified identity as usual), but neither name may be a trait or
    generic type parameter.
  - Singleton symbol types `'ok` and closed unions of them `(or 'get 'post 'put 'delete)` lower to the
    symbol-equality guard `(and (symbolp x) (eq x 'ok))`, folded into the same disjunctive `(cons 'or ...)`
    membership guard as any other closed union, so a union of singletons costs one tag test plus one
    interned-pointer compare per alternative. Widening `'get -> (or 'get 'post) -> sym` is a no-op;
    the reverse direction is a type error. A `case` whose scrutinee carries such a type is additionally
    checked for coverage before lowering (unknown key, duplicate key, and uncovered member with no
    `t`/`else` arm are all rejected, and a quoted key is rejected because `case` keys are unevaluated datums
    and must be bare symbols), after which the jump table lowers exactly as any other symbol `case`.
  - A length **variable** declared on a generic header
    (`(def (dot N) ((a (f64-vec N)) (b (f64-vec N))) -> f64 ...)`) is erased exactly like a literal length
    index. It binds at the call site, so parameters sharing one length variable get an entry equality check
    (a static rejection when both lengths are known, a trap when one is only known at run time).
    At `-O2` that guard's `len b == len a` edge merges `a` and `b` into one equal-length class
    (`xa-air-h2l-bce-*`), so an index proven non-negative and below the length of any member reads every
    member without a bounds check. A `def-` helper imports the relations its callers prove through the
    inter-procedural `bcetbl` (`xa-o2-bce-*`: `i >= 0`, equal lengths and exact literal lengths of its
    parameters, from caller parameters' length-indexed types), attached to its AIR parameters as
    `(range 0 MAX)`, `(len-class ID)` and `(len-is K)` facts (`xa-air-l-bce-apply`); loop-header parameters
    also get `i >= 0` by induction over their incoming edges. Variable-index reads keep their kind and
    fixnum checks, and only the bounds comparison is dropped.
  - A refinement type (`(i64 p (and (>= p 1) (<= p 65535)))`, named by `(type Port ...)` or written
    anonymously in a field) keeps the base type's guard unconditionally and lowers its predicates into the
    ordinary `requires`/`ensures` contract path, so they are erased unless `--check-contracts` is passed.
    A refined `struct` or `data` field attaches the same obligation to the generated constructor and every
    `-with-` updater, and `vec-set` is rejected statically on any value whose static type is a declared
    `struct` or `data` type, or a union containing one, so no path writes such a field around its invariant
    and a raw-struct forgery is impossible by construction.
  - Lowered once by AIR ([`xa-air-l-emit-one-retguard`](../src/air/xa_air_lower.aln#L2374),
    [`xa-air-l-emit-tup-retguard`](../src/air/xa_air_lower.aln#L2080),
    [`xa-air-l-cmod-struct-guard-expr`](../src/air/xa_air_lower_mod.aln#L259) in
    [`src/air/xa_air_lower.aln`](../src/air/xa_air_lower.aln)), so x86-64 and AArch64 enforce identical
    checks, and mirrored by `alien-eval`
    ([`tools/eval/xa_eval_types.aln`](../tools/eval/xa_eval_types.aln)). Closed-world `def-` functions drop
    guards that every call site provably satisfies.
- **`--no-typecheck` (`cflags` slot 6) & `--strict-types` (`cflags` slot 8)**:
  - [`xa-cflags-with-tc`](../src/xa_comp_mod.aln#L95) manages `cflags` slot 6 (`no-tc`) and slot 8 (`strict-tc`) while preserving slots `0..5` and slot 7 (`pend`). Setting both slot 6 and slot 8 raises `CLI error: --strict-types cannot be combined with --no-typecheck`. `--strict-types` is also whitelisted in portable AIR [`rt_cli_is_bool_flag`](../src/xa_air_rt_w1_sys.aln#L446) ([`src/xa_air_rt_w1_sys.aln`](../src/xa_air_rt_w1_sys.aln)).
  - `--no-typecheck` ([`xa-cmod-no-typecheck-p`](../src/xa_comp_mod.aln#L242)) skips offline type-inference
    rounds ([`xa-typ-infer-round`](../src/comp/xa_comp_types.aln#L1002)), `XIF1` type merges, static
    typechecking ([`xa-typ-chk-defuns`](../src/comp/xa_comp_types_chk.aln#L1429), the `xa-gtyp-*` checker,
    and the `-O2` type precheck), and the `-O2` `f64` dual-entry signature table
    ([`xa-o2-attach-f64abi`](../src/comp/xa_comp_o2_rewrite.aln#L1593)); it also turns off closed-world
    `def-` guard elision and the unboxed `f64` internal calling convention (dual entries included), while
    keeping syntax, arity, `!T` uniqueness, `--caps`, and all runtime guards enabled.
  - `--strict-types` ([`xa-cmod-strict-types-p`](../src/xa_comp_mod.aln#L245)) enables `xa-strict-check-mod` (forbidding unannotated user defs, explicit `any`/`t`, bare containers/generics/`fn`/`future`/`tuple`/`pid`, and unconstrained untyped lambdas). Only the compiler-tagged, capability-free scratch compile for macro expansion drops the strict flag. Strict checking still runs on the resulting program after expansion, including macro-generated definitions.
- **Cross-module `XIF1` effect-polymorphic stubs & `XSG8` cache**: [`tools/xa_xao_linker.aln`](../tools/xa_xao_linker.aln) validates and serializes effect-polymorphic `def` stubs (`(def (name a b !e) ... !e)`) and 3-arg `(fn (A ...) R eff)` types in `XIF1` ([`xal-xif-valid-stub-p`](../tools/xao_linker/xa_xao_interfaces_b.aln#L38), header-fingerprint invalidation on effect changes while skipping body-only edits), backed by the 11-slot HMAC-authenticated `XSG8` signature cache.
- **Lightweight traits & static monomorphization (`trait`, `impl`)**: The frontend checks `trait`
  declarations (one type variable, body-free method headers alongside `def` members that supply default
  bodies, and an optional `:super` clause naming already-declared supertraits with no cycles), `impl` blocks
  (one concrete type or, for a parameterized `impl`, one constrained type constructor, with complete
  matching `def` members once defaults are accounted for and the supertraits' impls present), and
  constrained generic headers (`(a Ord)`, `(a Eq Ord)`, composable with unconstrained type variables and
  effect variables `!e`, and carrying every supertrait of a named bound transitively). Call sites resolve
  required `impl` methods statically and monomorphize each concrete instantiation into direct calls, so no
  runtime dictionaries are emitted; the only runtime trait objects are explicit `(dyn Trait)` packs
  (Wave-T18), each one immutable vector `#(tag self thunk ...)` whose slots are static closures of private
  per-method thunks. A parameterized `impl` monomorphizes per element instantiation, resolving the element's
  own `impl` at the same time, and overlapping impls for one `(Trait TypeConstructor)` pair are rejected for
  coherence. At run time `alien-eval` keeps each dispatch O(1) in container length: directly typed positions
  are checked in full and only the first element of each list, vector, `pvec` or map-valued position is
  probed (recursively through nested parameterized impls), so a later element of the wrong type is rejected
  when a trait method is dispatched on it rather than up front. Newtypes are erased there too, so before
  evaluation `alien-eval` resolves every trait call whose receiver's static type is a newtype as Pass B does
  ([`tools/eval/xa_eval_t21a.aln`](../tools/eval/xa_eval_t21a.aln), T21A.6): the call goes straight to the
  newtype's own impl (a missing one is the compiler's type error, never the base type's impl), constrained
  generics and parameterized impls instantiated at newtype types run as specializations, a `pack-dyn` of a
  newtype builds its vtable from the newtype's impl (and one at a parameterized impl that binds a newtype,
  such as `(list UserId)`, from that impl's specializations), a `->>` step keeps the newtype result of the
  step before it, and inherited default methods run at the newtype; a receiver whose static type it cannot
  infer keeps run-time dispatch. Since the erased value no longer shows its element types to the run-time
  probe, every `pack-dyn`, trait call and constrained generic call whose static type mentions a newtype is
  checked there statically as the compiler checks it, with the compiler's diagnostics: the parameterized
  impl's inline and `:where` constraints at every bound type, newtype or not, recursively through nested
  parameterized impls to the compiler's depth cap, and the supertraits at the receiver type, so
  `(pack-dyn Show xs)` for an empty `xs` of type `(list (Box Bad))`, where `Bad` has no `Show` impl, is
  rejected as in compiled code. Every closed type is judged there: function, option, tuple, record, `dyn`
  and `future` types, `any` and the other built-in type names implement no trait, and a type variable of an
  unconstrained generic implements nothing, so no specialization is ever built at an open binding (an open
  `pack-dyn` receiver gets the compiler's "needs a statically known receiver type" error). Parameterized
  impls over `pvec` and the option constructor `(? a)` are accepted as in the compiler, and an option value
  is erased too (a `(? T)` value is a `T` or nil), so in a program with an impl over `(? a)` the calls,
  constrained generic calls and `pack-dyn`s at option types resolve the same way. A persistent vector
  dispatches only to a `pvec` impl, never to a `vec` one, and a constrained generic called at an erased
  argument type such as `(? str)` or `(Id str)` is checked at the type its binding names (`str`), which the
  erased value cannot show at run time. That binding is matched argument by argument, so an argument whose
  type the pass cannot infer (a `vec` literal) leaves the others checked, and an `any` argument binds `any`,
  which implements no trait, as in the compiler. A type parameter keeps the first type that reaches it while
  later argument types stay consistent with it (`any` and `(? any)` match anything), so `(f u y 2)` with
  `y : any` still specializes at `UserId` and `(P2 (? any) i64)` at `(P2 (? a) a)` is still checked at
  `any`. A `pack-dyn` inside a template at a type that mixes an erased element with a bare type variable,
  such as `(pair (Id a) b)`, dispatches the erased element statically and still checks at run time the
  element `b` stands for. The pass also checks each constrained generic and each parameterized impl's
  methods once against their bounds, as the compiler's abstract check copy does: a trait call, constrained
  generic call or `pack-dyn` at a type over the template's own type variables must be entailed by those
  bounds (supertraits and in-scope `:where` constraints included), so
  `(def (g (a W)) ((xs (list a))) -> i64 (w xs))` is rejected when the list impl of `W` requires `(a S)`.
  The one exception is the cold bootstrap: the Stage-0 C VM
  ([`tools/bootstrap/stage0_vm.c`](../tools/bootstrap/stage0_vm.c)) lowers each `impl` member to its
  `__xat_impl_<trait>_<type>_<method>` global and binds the bare method name to a synthesized forwarder that
  dispatches on the runtime type of its first argument
  ([`s0_impl_emit_dispatcher`](../tools/bootstrap/stage0_vm.c#L9933)), which is enough to run the compiler's
  own sources under the VM. Every compiler-produced binary, including Stage-1, uses full static
  monomorphization instead, so no dispatch forwarder survives into compiled code or into the verified Lean 4
  model.

### Toolchain Support: Traits & Constrained Generics (`alien-render`, `alien-fmt`)

The whole Alien toolchain handles `trait`, `impl`, and constrained generic headers consistently (including
`:super` supertraits, default trait methods, parameterized impls, Wave-T15 multi-parameter traits with
`:where` constraints, associated types `(:type ...)` / `(Elem c)`, and typed structural records
`(record ...)` / `(!record ...)`) across compilation, formatting (`alien-fmt`), multi-target rendering
(`alien-render` across all 10 targets), and verification / Lean 4 extraction of monomorphized instances.

- **Wave-T15 Pass A/B, naming, `meta2`, and records**: Multi-parameter impls use
  `__xat_impl_<trait>_<c1>__<c2>..._<method>` and parameterized templates
  `__xat_bimpl_<trait>_<p1>__<p2>..._<method>` (preserving N = 1 names and XIF1 records byte-for-byte).
  N >= 2 traits and traits with associated types publish `__xa_trait_meta2` / `__xa_impl_meta2` XIF1 records
  for manifest-wide overlap checking in `alien-link`. Structural records encode in the generic checker as
  `("g" " rec:<shape>" (T1 ... Tn ROW MODE))` with distinct row variables `("ruv" id lacks)` and lower to
  object-local pure guard predicates `__xa_recg_<h>` and `(rec "<canon>")` return descriptors (inlined for
  lambdas), reusing HAMT maps with zero new runtime tags.

#### 10-Target `alien-render` Mapping

For human code review, `alien-render` maps `trait`, `impl`, associated types, structural records, and constrained generic functions into each target's idiomatic abstraction across all 10 targets (Python, JavaScript, TypeScript, Rust, Go, Erlang, C++20, Swift, Kotlin, and Compact). The table below illustrates the idiomatic shape produced per target (using `Ord`, `(Convert a b)`, `(:type Elem)`, and `(record (:host str) (:port i64))` as running examples):

- **Python:** `class Ord[A](Protocol)` / `class Convert(Protocol[A, B])` with `:super` inheritance; `impl` methods bound into `class Ord_i64` / `class Convert_i64_str`; defaults as concrete `Protocol` methods; parameterized `impl` as `class Convert_pair_str[A: Show, B: Show]`; associated types as trailing type parameters; records as `Annotated[dict[_AlSym, Any], "record ..."]` (closed) or `Annotated[dict[Any, Any], "record ... open"]` (open).
- **JavaScript:** JSDoc `@typedef` with `@template` and `@property` entries plus `@see` supertraits; frozen impl objects `Convert_i64_str`; defaults in frozen `<Trait>Defaults`; parameterized impls carry `@template`; records as `Map<symbol, *>`.
- **TypeScript:** `export interface Convert<A, B>` (with `extends` for `:super`);
  `export const Convert_i64_str: Convert<bigint, string>`; defaults in `export const OrdDefaults`;
  parameterized impls as generic factories; associated types as trailing type parameters; closed records as
  `AlRecord<{ ":host": string; ":port": bigint }>` (`type AlRecord<T> = ReadonlyMap<symbol, T[keyof T]>`)
  and open records as `ReadonlyMap<unknown, unknown>` with typed accessors where absent optional reads
  return `null` (never `undefined`) and `get-or` stays presence-based (`m.has(k) ? m.get(k) : def`).
- **Rust:** `pub trait Convert<B> { fn convert(x: Self) -> B; }` (first param is `Self`, `:super` as `+` bounds) and `type Elem;` associated types (`<C as Seq>::Elem`); `impl Convert<String> for i64` and `<i64 as Convert<String>>::convert(x)` for return-only calls; `where A: Convert<B>` bounds; records as `HashMap<Val, Val> /* record {...} */` (and `/* open */`).
- **Go:** `type Convert[A any, B any] interface { Convert(x A) B }` with embedded supertraits; witness structs `type convertI64Str struct{}` and explicit `convertI64Str{}.Convert(x)` dispatch so same-input multi-param impls never collide; defaults in embedded `<Trait>Defaults[A]`; records as `map[any]any /* record {...} */` (and `/* open */`).
- **Erlang:** `-callback` blocks with `% Supertraits:`, `% type Elem`, and `% -optional_callbacks([...])`; `impl` methods as prefixed functions (`convert_i64_str/1`) with guard-dispatching forwarders; records as map types `#{':host' := string(), ':port' := integer(), ':timeout' => integer()}` (`_ => term()` for open).
- **C++20:** Primary class templates `template <typename A, typename B> struct Convert;` specialized per concrete or partial impl (`template <> struct Convert<int64_t, std::string>`) with `using Elem = ...;` (`typename Seq<C>::Elem`) and explicit `Convert<int64_t, std::string>::convert(x)` calls; unary traits keep `concept` + overloaded free functions; records as `AlMap /* record {...} */` (and `/* open */`).
- **Swift:** `protocol Convert { associatedtype A; associatedtype B; static func convert(_ x: A) -> B }` (plus `associatedtype Elem` / `W.Elem`) implemented by witness namespaces `enum Convert_i64_str: Convert` so one type can conform across multiple parameter pairs; records as `[AnyHashable: Any] /* record ... */` (`inout` note for `!record`).
- **Kotlin:** `interface Convert<A, B> { fun convert(x: A): B }` with `object ConvertI64Str : Convert<Long, String>` and `ConvertI64Str.convert(x)` dispatch (extra type parameters for associated types); records as `Map<Any, Any?> /* record ... */`.
- **Compact Alien:** Round-trips `trait` (including N-ary headers, `:super`, `(:type ...)`, and defaults), concrete and parameterized `impl`, `:where` generic headers, and `(record ...)` / `(!record ...)` verbatim.

Numeric annotations render as `int` -> Python `int`, JS/TS `bigint`, Rust `AlienInt` (an `i128` alias),
Erlang `integer()`, and a 64-bit `AlInt` alias in Go (`int64`) and C++20 (`int64_t`, because `__int128` is
not integral under strict `-std=c++20`); `num` -> Python `int | float`, JS/TS `(bigint | number)`, Rust an
`AlienNum` enum, Go `any`, Erlang `number()`, C++20 `AlVal`. `number` renders exactly as `num`.
Arithmetic on an `int`-typed value is rewritten into checked helpers in Rust, Go and C++20, so a view fails
loudly (a panic, a `compile_error!`, or `std::overflow_error`) past its native range instead of truncating,
and mixing an exact integer with an `f64` inside a `num` raises in every target, matching Alien's own
`Expected integer`. The aliases, helpers and imports are emitted only from real type and call positions in
the parsed program, never from a name that merely appears in a comment or a string literal.

Default methods are desugared by one shared pre-pass that runs for every target and descends into inline
`(module ...)` bodies: each default's real body goes into one shared module-private function placed beside
the trait's last impl (so docblock positions do not shift, and references from another scope are
module-qualified), and an impl that omits the method gets a small stub calling it. A default whose type
variable appears only in its return type is inlined into each impl instead, since no argument could fix the
type. An impl that supplies the method overrides the default in every target, and `--annotate` shows only
the original user source, never the synthesized stubs or helpers. Every synthesized name (`AlienInt`,
`AlienNum`, `AlInt`, `<Trait>Defaults`, `<trait>-default-<method>`, `<Trait>_<label>`, the Go impl structs)
is checked against the program's declared names and takes a numeric suffix on collision. A trait member
written with `def`, `def-`, `defun` or `defun-local` is recognized as a default when it carries a body, and
as a required method when it does not.

Two target-specific details follow from the languages themselves. A bare trait-method call, meaning one
outside any constrained generic, resolves through a generated forwarder: a direct alias or thin function
where a single impl provides the method, a dispatch on the implementing argument's runtime type where
several do (Python, JavaScript, TypeScript, Go, Erlang), and a trait-bounded generic function in Rust.
C++20 needs no forwarder at all, because each impl is already a plain overload. Rust also moves arguments
while Alien values stay usable after a call, so a Rust constrained generic carries an extra `Clone` bound
and clones the identifier arguments it passes through that bound.

#### Formatter (`alien-fmt`) Guarantees

- **Clean, idempotent formatting**: `alien-fmt` formats `trait` declarations (including a `:super` clause
  and `def` members that carry default bodies), `impl` blocks (concrete and parameterized, including their
  nested `def` methods), and constrained generic headers (`(def (max-of (a Ord) (b Show) !e) ...)`) cleanly
  and idempotently (re-formatting formatted output produces identical source). Header items
  (`:super (Eq a)`, a parameterized impl's constraint list and trait application) are preserved verbatim,
  bodyless method declarations keep their source form, and a default method's body is transformed like any
  other function body.
- **No macro false folding**: `alien-fmt` recognizes `trait`, `impl`, and constrained generic headers as first-class language forms and never falsely folds or discovers macros out of them, including the `:super` and parameterized-impl headers. A type-position `int` or `num` is never mistaken for a call to the `int` builtin, while a call-position `(int x)` keeps formatting and threading normally.

### AIR Pipeline & Native Backends

Every compile, including the runtime itself, flows through AIR ([full specification](air.md)):

```text
.aln source --> AST (reader, macros, typechecker, uniqueness, caps, -O2 AST rewrites)
                  |  src/air/xa_air_lower.aln
                  v
                AIR-H (Alien semantics + pinned type/range/uniqueness facts)
                  |  src/air/opt/xa_air_opt.aln (H passes), then legalize
                  v
Alien-S v2 -->  AIR-L (portable machine words, explicit traps/safepoints/effects)
(src/air/rt/*)    |  src/air/opt/xa_air_opt.aln (L passes)
                  +--> x86-64 kit  (src/be/x64/xa_be_x64.aln)   -> shared RA (src/air/xa_air_ra.aln) -> src/ir/xa_ir_asm.aln -> ELF64 / COFF64 / XAO7 / JIT
                  +--> AArch64 kit (src/be/a64/xa_be_a64.aln)   -> shared RA (src/air/xa_air_ra.aln) -> ARMv8-A encoder      -> ELF64 / Mach-O 64 / XAO7 / JIT
                  +--> Wasm32 kit  (src/be/wasm/xa_be_wasm.aln) -> shadow-stack copying GC           -> src/obj/xa_obj_wasm.aln -> .wasm / WASI
```

- **Targets (10 total)**: all 10 triples across x86-64, AArch64, and `wasm32` (`x86-64-linux`,
  `aarch64-linux`, `aarch64-apple-darwin`, `aarch64-apple-ios`, `aarch64-apple-ios-sim`,
  `aarch64-linux-android`, `x86-64-linux-android`, `x86-64-pc-windows-msvc`, `wasm32-unknown-unknown`,
  `wasm32-wasi`; see [Multi-Target Guide](multi-target.md#1-supported-targets--default-static-invariant)).
  Static zero-libc Linux ELF64 executables are the default (`x86-64-linux` / `aarch64-linux`, with
  `qemu-aarch64` auto-detected for `--run`), while `--out-obj` and `--target wasm32*` emit relocatable
  `ELF64` (`src/obj/xa_obj_elf.aln`), Apple `Mach-O 64` (`src/obj/xa_obj_macho.aln`), Win64 `COFF64`
  ([`src/obj/xa_obj_coff.aln`](../src/obj/xa_obj_coff.aln)), or `.wasm`
  ([`src/obj/xa_obj_wasm.aln`](../src/obj/xa_obj_wasm.aln)) modules with zero external assembler.
- **x86-64 encoding**: the x86-64 kit lowers MIR to an instruction IR that [`src/ir/xa_ir_asm.aln`](../src/ir/xa_ir_asm.aln) encodes directly into ELF64 segments, `XAO7` objects or W^X JIT buffers, with no external assembler or linker. The instruction set (opcodes `0..446`, with `215..226` adding W13-D FMA/SDOT/F16C/pack/compare ops, `227..237` D4a privileged/entropy ops, `238` `div-r32`, `239..242` SHA-NI SHA-1 rounds/schedule ops, `243..244` `rep-stosb`/`rep-stosq`, `245..248` `movzx-rm16`/`movzx-rx16`/`mov-rx32-1`/`mov-xr32-1`, `249..260` first-class 256-bit AVX2 integer ops `vpsubq`/`vpand`/`vpmuludq`/`vpunpcklqdq`/`vpsrlq`/`vpsllq`/`vpshufd`/`vpbroadcastq`/`vinserti128`/`vextracti128` plus VEX.128 `vmovq`, `261` `movsxd-rm32`, `262` SSE4.1 `roundsd-xxi`, `263` `bt-rr`, `264..265` AVX-512VL+DQ 256-bit EVEX `vpmullq-yyy`/`vprolq-yyi`, `266` 32-bit `add32-ri`, `267` `align64`, `268..278` first-class 256-bit AVX/AVX2 compare/movemask/sub/shift/blend ops `vpcmpgtb-yyy`/`vpcmpgtd-yyy`/`vcmppd-yyyi`/`vmovmskps-ry`/`vmovmskpd-ry`/`vpsubd-yyy`/`vpsrld-yyi`/`vpslld-yyi`/`vpblendd-yyyi`/`vpcmpgtq-yyy`/`vpblendvb-yyyy`, `279..288` 32-bit zero-extending scalar ALU & LEA ops `add32-rr`/`sub32-rr`/`or32-rr`/`and32-rr`/`imul32-rr`/`imul32-rri`/`shl32-ri`/`shr32-ri`/`lea32-sib`/`lea32-rm`, `289..290` 256-bit AVX2 `f64` min/max ops `vminpd-yyy`/`vmaxpd-yyy`, `291..318` plus `210`/`211` `kind=4|5` 512-bit AVX-512F EVEX `zmm0..zmm15` 8-wide `f64` & 16-wide `f32` ops `vmovupd`/`vmovups`/`vbroadcastsd`/`vbroadcastss`/`vmovapd`/`vaddpd`/`vsubpd`/`vmulpd`/`vdivpd`/`vsqrtpd`/`vminpd`/`vmaxpd`/`vfmadd231pd`/`vfmadd213pd`/`vextractf64x4`/`vaddps`/`vsubps`/`vmulps`/`vdivps`/`vsqrtps`/`vminps`/`vmaxps`/`vfmadd231ps`/`vfmadd213ps` with compressed `disp8*64`/`disp8*8`/`disp8*4` scaling, `319..320` SSE `divps`/`sqrtps`, `321..325` 256-bit AVX2 `f32` `vsubps`/`vdivps`/`vsqrtps`/`vminps`/`vmaxps`, `326..338` plus `210`/`211` `kind=6` 512-bit AVX-512F EVEX `zmm0..zmm15` 16-wide `i32` ops `vmovdqu32`/`vpbroadcastd`/`vpaddd`/`vpsubd`/`vpmulld`/`vpandd`/`vpord`/`vpxord`/`vpminsd`/`vpmaxsd`/`vpsrld`/`vpslld`, `339..357` & `361` plus `210`/`211` `kind=7` 512-bit AVX-512F+DQ EVEX `zmm0..zmm15` 8-wide `i64` & `i32` ops `vmovdqu64`/`vpbroadcastq`/`vpbroadcastd-zm`/`vextracti64x4`/`vpaddq`/`vpsubq`/`vpmullq`/`vpandq`/`vporq`/`vpxorq`/`vpminsq`/`vpmaxsq`/`vpsrlq`/`vpsllq`/`vpsraq`/`vpsrad`/`vpmovsxdq`, `358..360` 256-bit AVX2 `i32` `vpminsd`/`vpmaxsd`/`vpsrad`, `362..365` baseline SSE2 16-wide `u8` `psubb`/`pminub`/`pmaxub`/`psadbw`, `366..370` 256-bit AVX2 32-wide `u8` `vpaddb`/`vpsubb`/`vpminub`/`vpmaxub`/`vpsadbw`, `371..383` 512-bit AVX-512BW EVEX `zmm0..zmm15` + opmask `k1` 64-wide `u8` ops `vpbroadcastb` (xmm/r32/mem `disp8*1`), `vpaddb`/`vpsubb`/`vpminub`/`vpmaxub`/`vpsadbw`, `vpcmpeqb`/`vpcmpgtb`/`vpmovb2m`/`vpmovm2b`, and VEX `kmovq r64, k1`, `384..386` CPUID-gated 64-bit BMI2 non-destructive 3-operand variable shifts `shlx`/`shrx`/`sarx`, `387` 256-bit AVX2 `vpshufb-yyy`, `388` 64-bit memory-operand `cmp-rm`, `389` 16-bit SIB scale-1 store `mov-xr16`, `390..391` 32-bit memory-operand `cmp-mi32`/`or32-rm`, `392` CPUID-gated 64-bit BMI2 `bzhi-rrr` with BMI1+BMI2 `rt_has_bmi2` detection, `393..404` SSE/AVX2/AVX-512 compare/blend/movemask ops (`vcmpps`/`vblendvps`/`vblendvpd`/`movmskps`/`movmskpd`/`vpternlogd`/`vcmp512`/`vpmovm2*`/`vpmov*2m`), `405` SSE4.2 `crc32c-rr` (`1/2/4/8`-byte) gated by `rt_has_sse42` bit 0, `406..409` 256-bit/512-bit `vfmadd132pd`/`vfmadd132ps` FMA3 ops, `410` CPUID-gated 64-bit BMI2 `mulx-rrr` flag-preserving unsigned widening multiply, `411..412` baseline SSE2 16-wide unsigned saturating byte add/sub `paddusb`/`psubusb`, `413..418` baseline SSE scalar `f32` `subss`/`divss`/`sqrtss`/`ucomiss`/`minss`/`maxss`, `419` AVX2 memory-operand `vex-ym-op` (24 `ps`/`pd` ALU/FMA3/vcmp variants with base+disp and SIB addressing), `420` RIP-relative 256-bit `vbroadcast-yrip` `vbroadcastss`/`vbroadcastsd`, `421..439` freestanding `--allow-priv-isa` OS boot/ISR/MMU/FPU/SMAP ops `sti`/`cli`/`cld`/`swapgs`/`pushfq`/`iretq`/`sysretq`/`str`/`ltr`/`lidt`/`lgdt`/`invlpg`/`mov-rcr`/`mov-crr`/`fxsave64`/`fxrstor64`/`xsave64`/`xrstor64`/`clac` in [`src/ir/xa_ir_asm_enc_p3.aln`](../src/ir/xa_ir_asm_enc_p3.aln), and `440..446` native 8/16/32-bit LOCK atomic ops `lock-xadd-mr8`/`lock-xadd-mr16`/`lock-xchg-mr8`/`lock-xchg-mr16`/`lock-xchg-mr32`/`lock-cmpxchg-mr8`/`lock-cmpxchg-mr16` in [`src/comp/xa_fs_s3_atomics.aln`](../src/comp/xa_fs_s3_atomics.aln)) covers GPR ALU/memory/control flow, `cmovcc`, `setcc`, SIB addressing, `gs:`-relative TC access, full `xmm0..xmm15` scalar `f64`/`f32` (including `minss`/`maxss`, `minsd`/`maxsd`, and `roundsd`), 128-bit SSE2/SSSE3 packed ops, SHA-NI rounds, 32-bit rotate/byte-swap for SHA-256, 64-bit rotate, scalar FMA, and runtime **CPUID+XGETBV-gated 512-bit AVX-512F+VL+DQ+BW / 256-bit AVX2+FMA3 / BMI1+BMI2** 8-wide and 4-wide `f64`/`i64`, 16-wide and 8-wide `f32`/`i32`, and 64-wide and 32-wide `u8` SIMD.
- **Encoding verification**: `alien-ir-verify --check-encoder` size-checks every opcode and, when GNU `as` and `objdump` are installed, cross-checks the direct encoder against them (zero `(bad)` opcodes).
- **AArch64**: the AArch64 kit has its own ARMv8-A encoder and 2-segment ELF64 writer, 128-bit NEON SIMD, far-branch widening, hardware Castagnoli CRC32C (`crc32cb/h/w/x`) runtime-gated by `AT_HWCAP` (`rt_has_sse42` bit 0) on Linux/Android and statically enabled on `aarch64-apple-darwin` and `aarch64-apple-ios-sim` (while `aarch64-apple-ios` requires `--minos >= 17`), and instruction-cache maintenance for the W^X JIT.
- **Portable dispatch, register allocation & allocation fast paths**: AIR lowering emits O(1) multiplicative
  perfect-hash symbol `case` dispatch and dense jump-table / balanced-BST integer `case` dispatch for both
  targets; the shared allocator uses hole-aware call/safepoint crossing, loop-weighted edge-copy coalescing
  (backedge and hot-join copies first, callee-saved affinity for values live across calls),
  rematerialization of cheap `fixnum`, `nil` and `f64` constants, and a post-RA soundness checker;
  and x86-64 `l.alloc` uses a cold-safepoint fast path (only `rax`/`rcx` clobbered on the hot path, with
  RA-planned register saves on the out-of-line slow path); calls in cold blocks use the same save plan, and
  `xmm15` is a reserved FP lowering scratch on SysV and Android x86-64 (never saved around temporaries).
- **Separate compilation**: `XAO7` (carrying `BTBL` backtrace symbol tables) and the `XSG8`/`XIF1`/`XPL2` caches carry an explicit target-architecture tag so x86-64 and AArch64 artifacts cannot be mixed.

### Deterministic Parallel Codegen

- **x86-64**: modules with **`>= 64` functions** (outside sandbox and `--caps` builds) are split into **4 chunks** (8 at `>= 160` functions). Each [`pmap-vec`](api-reference.md#zero-capability-pure-concurrency) worker lowers its slice to AIR, specializes known closures, selects instructions and allocates registers with a disjoint label range; the parent merges chunks in a fixed order and selects the reachable runtime templates.
- **AArch64**: the same fused per-chunk pipeline (AST -> AIR-H -> AIR-L -> AArch64) runs outside sandbox builds on **4** `pmap-vec` workers at **`>= 64` functions** (8 at `>= 160`).
- Output is byte-identical across core counts and under the single-threaded Stage-0 VM, so the **`Stage-2 == Stage-3` fixed point** holds.

---

## Optimization Tiers (`-O1` vs `-O2`)

### `-O1` (Default Fast Agent Loop)

`-O1` is the default tier, tuned to keep the AI-agent edit -> compile -> run loop short while still producing competitive native code. Every `-O1` compile runs the full AIR pipeline:

- **Lowering**: closed-world `def-` guard elision (including nullable, tuple and future kinds when proven) and the unboxed `f64` internal calling convention, which exported `f64` functions reach through a dual entry: a raw worker for direct calls behind a guarded boxed wrapper ([AIR §7.2](air.md#72-entries-and-representations); both off under `--trace` and `--no-typecheck`), and ADT parameter guards lowered to direct branches. A struct parameter guard that stays hands its known-struct fact to the value it refines, so raw `f64`/`i64` struct field reads stay unchecked, unboxed loads.
- **AIR-H**: bounded inlining, fact propagation and check elision, availability-based GVN, passthrough and fact-based jump threading, read-only PRE on eligible joins after CFG changes, constant folding, unreachable-block pruning, DCE, and further fact rounds while threading, folding or pruning changes the CFG (type tests on a join left with one predecessor then fold, through any cascade of such joins).
- **Legalization**: inline fixnum fast paths with cold generic slow paths, unboxed loop-carried and `if`/`cond` join `f64` block parameters (boxed once on exit-only paths; a type check the kind map already proves emits nothing), raw `f64` constants, boxing elision, and vector shape facts (CSE of length and constant-index reads; unchecked reads for proven plain boxed vectors with in-bounds indices).
- **AIR-L**: strength reduction, jump threading, CFG/parameter simplification, GVN (arithmetic and float ops included), repeated-condition diamond fusion, DCE, allocation coalescing, register-pressure-budgeted loop-invariant code motion.
- **Backend**: hole-aware linear-scan allocation with packed liveness fast paths, frameless leaf functions, the x86-64 streaming peephole, and AArch64 fused compare-and-branch, select formation, loop layout and frame optimizations. See [AIR §10](air.md#10-passes) for the pass guards.
- **Warm loops**: `--fast` routes compiles through the persistent `AF_UNIX` compile daemon (supporting `-O1`/`-O2`/`--shake`/`--caps`/`--check-contracts`/`--trace`), and `--eval-fast` evaluates snippets over zero-fork W^X RPC. Measured latencies are in [Benchmarks & Charts](benchmarks.md).

### `-O2` (Opt-In Optimizing Tier)

`-O2` adds the purity-driven AST rewriter in front of AIR, plus target-level extras, while keeping compile times low:

- **Fast `O(AST)` precheck & single-pass pipeline reuse**: validates the un-rewritten module once (preserving exact `-O1 == -O2` soundness), skips redundant post-rewrite capability/type re-checks, and reuses prechecked fixparams/types verbatim when rewriting makes zero changes.
- **Cached per-function analysis & unified FBIP/BCE passes**: builds `(boxed cset mset)` once per function
  across precheck, `totaltbl`, `noalloc`, rewriting, FBIP, and BCE; unifies all four FBIP candidate seeders
  (`cons`, `vec`, `map`, `rev`) behind a single-pass op-mask pre-filter; uses self-excluding monotonic
  upper-bound pre-filtering in `totaltbl` before least-fixpoint rounds; rewrites functions on 4/8/16
  parallel workers; and skips unrelated functions in fixparam, FBIP, and BCE call-site scanners via `O(AST)`
  symbol mention checks.
- **No-op fast paths in the AIR passes** (output byte-identical, gated by [`tests/compiler/inlining/p12_compile_speed_inliner_test.aln`](../tests/compiler/inlining/p12_compile_speed_inliner_test.aln)):
  - The AIR-H inliner rescreens only the callees a pass rewrote ([`xa-air-opt-h-inline-update-cands`](../src/air/opt/xa_air_opt_ipa.aln)) and skips callers with no candidate call site.
  - HOF specialization skips callers that make no closure, and return-value SROA takes its whole-function use count only for a function whose returns can still match.
  - The loop phases share one CFG, RPO and dominator context while none of them rewrites the function, and sandbox loop peeling only walks loop headers with mixed sandbox states.
- **Lexically scoped inline screen**: the private-inlinee AST screen ([`xa-o2-inline-ast-loop`](../src/comp/xa_comp_o2.aln)) treats a `let`/`let*` local that shares the inlinee's own name as a shadow, so `(def- ok (x) (let ((ok ...)) ...))` is inlined and dropped like a fresh-named twin, while a true self-reference (an initializer outside the shadow's scope) still blocks it.

- **Purity-Driven AST & Inter-Procedural:** Constant folding and short-circuit simplification;
  dominating pure-call and pure-read common subexpression elimination (CSE); copy propagation;
  cross-call total-function dead-code elimination (DCE); Lisp-1 shadow-aware rewriting; flow-sensitive,
  inter-procedural `def-` loop-range and refinement bounds-check elimination (BCE); `-O2` known-bits folding
  (including `l.rotr32` and bounded variable `l.shl`) and demanded-lo32 / 32-bit rotate recognition
  ([`xa-air-opt-kb-lo32-fn`](../src/air/opt/xa_air_opt_kb.aln), see [AIR: Passes](air.md#10-passes)).
- **Inlining & Specialization:** Call-count-guided and 1-level self-recursive peel inlining on the AST;
  known-closure specialization on AIR-H (direct calls for closures whose target is known); on x86-64,
  AIR-level inlining of small private helpers, kept only when the binary grows by at most 1%, and of thin
  callees of any visibility and module (getters, `f64` min/max/abs helpers and exported wrappers forwarding
  to a private kernel: at most 8 AIR-H instructions, thin-to-thin chains collapsed) at up to 16 non-cold
  sites per caller, loop functions first, within a 6% AIR-H instruction growth budget, every inlined site's
  split blocks merged back so an inlined helper's `f64` result joins unboxed; AIR-H inlining of `-O2` user
  constructors, wrappers and tiny helpers together with their `trap` exits and typed struct slow paths
  (imported module functions included in whole-program builds); `mv-let` of a matching `values` lowered to a
  plain `let`; boxed struct field accessors (same-module and imported, on any field whose guard the inline
  test checks exactly as the accessor does: scalar kinds, `int`, ADTs, boxed and raw structs, tuples, typed
  vectors, singleton symbols, and nullable or union combinations of them) lowered inline on every target to
  a constant-offset load plus the accessor's own field guard, with the struct shape test skipped when the
  operand is a proven struct parameter, typed call result or checked field, or carries a dominating
  lowering-time shape proof (an earlier inlined accessor of the same value, the non-nil edge of a nil test
  on a `(? S)` call result or field, or the synthesized `(or (null p) S)` guard of an exported `(? S)`
  parameter; [`xa-air-opt-kb-sp-call`](../src/air/opt/xa_air_opt_kb.aln#L2156), checked by a bounded
  backward walk over the finished blocks), and otherwise run inline with a cold call to the accessor on
  failure, so every error is the accessor's own
  ([`xa-air-l-emit-sacc-inline`](../src/air/xa_air_lower_plan.aln#L1146)).
- **Branching TRMC, Fixnum Worker Split & Base-Case Leaf Bypass (AIR-H):** At `-O2`, peeled Tail Recursion
  Modulo associative-commutative wrapping 61-bit `fx+`/`fx*`
  ([`xa-air-opt-trmc-fn`](../src/xa_air_opt_vec_alias.aln)) applies to eligible branching self-recursive
  functions, requiring (among other conditions, such as a single `"val"` return value, no exception
  handlers, arena scopes, stack allocas, or closure-self ops, and disabled under
  `--opt-size`/`--wasm-compact`) a single accumulator operator `fx+` or `fx*` across all matching return
  blocks, bounded CFG size `<= 32` blocks and `<= 128` instructions, no tailcalls, provably-fixnum operands,
  and `>= 2` direct self-calls in the matching block: for eligible functions, it rewrites the trailing
  self-call to reuse the current frame via an accumulator loop with collision-free SSA renaming (`<pfx>v_*`
  vs `<pfx>{acc,a_*,r_*}`) while earlier self-calls still grow the stack, and does not transform single-call
  linear recursion (`1` self-call in the block); self-recursive fixnum worker splitting
  ([`xa-air-ipa-fix-self-split-on`](../src/xa_air_opt_vec_alias.aln)) clones entry-guarded functions into
  unchecked `<fn>__fx` workers and redirects every provably-fixnum direct call site in the module via
  `xa-air-ipa-self-rw-list` (both recursive and non-recursive callers); and base-case leaf bypass
  ([`xa-air-opt-lbyp-fn`](../src/xa_air_opt_vec_alias.aln)) inlines closed pure entry base-case guards
  before self-recursive call sites in small proven-fixnum `"val"` workers to skip leaf call frames.
- **Scalarization, Escape & Allocation:** Escape analysis and Scalar Replacement of Aggregates (SRA) for
  `cons`, `vec`, `struct`, and `data`; interprocedural HOF specialization and unboxed multi-return SROA
  ([`xa-air-ipa-spec-hof`](../src/air/opt/xa_air_opt_ipa.aln) and
  [`xa-air-ipa-ret-sroa`](../src/air/opt/xa_air_opt_ipa_ret.aln)) for higher-order callees (including
  looping and self-recursive helpers) and for returners of one fresh record shape (raw `i64`/`f64` structs,
  pairs, tuples and multi-tag ADTs such as `Result` with an `f64` payload carried as a raw lane) or of fresh
  `f64` values (including cyclic/large helpers and tailcall forwarders) across x86-64, AArch64, and
  `wasm32`; AIR-H SROA after inlining ([`xa-air-opt-sroa-fn`](../src/air/opt/xa_air_opt_sroa.aln), see
  [AIR: Passes](air.md#10-passes)), so records built by inlined constructors (same-module or imported) and
  read by inlined accessors never reach the heap, loop-carried records of one shape become scalar loop
  parameters (loops entered from function parameters are versioned behind an exact-shape guard), and
  escape-free local closures become direct inlined calls, while returned, stored, called-with,
  `eq`-compared, updated or merged-with-another-value records keep their allocation (records of one shape
  merged by an `if` or `match` are scalarized, and constant-tag dispatch threading then hands the matched
  payload straight to its use); `f64` box forwarding right after it, so the argument and result boxes of
  inlined raw-`f64` helpers and of scalarized `f64` fields disappear unless a use can observe their
  identity; escape-eliminated slices (slice fusion); unboxed `RAW_F64_STRUCT` / `RAW_I64_STRUCT` fields;
  allocation coalescing into single bumps.
- **Affine Uniqueness (`!T`) & FBIP:** Explicit affine uniqueness (`!vec`, `!map`, `!i64-vec`, `!f64-vec`,
  `!f32-vec`, `!i32-vec`, `!u8-vec`) enforced at compile time (`XIF1`) and cross-`.xao2` link time
  (`UNIQ_EXPORT`/`UNIQ_CHECKED`); statically proven **Functional But In-Place (FBIP)** reuse ops
  (`h.vec.set.reuse`, `h.map.put.reuse`, `h.rev.reuse`) for flat and packed vectors, 32-way HAMT maps, and
  list reversal, with a dynamic heap-range check that falls back to a copy. Packed vector sets can also
  reuse allocated old space of the current heap outside arenas and sandboxes, since their raw lanes cannot
  contain GC pointers, and flat `!vec` sets reuse it through the generational write barrier. An update whose
  container argument is an `if`/`cond`/`case`/`progn`/`let`/`let*` join whose every arm yields a uniquely
  owned container of one kind is lowered in place too
  ([`xa-air-l-uniq-expr-base`](../src/air/xa_air_lower_expr.aln#L538)). Read-only borrows `(&T)`
  ([`src/comp/xa_comp_borrow.aln`](../src/comp/xa_comp_borrow.aln)) give a `def` parameter the uniqueness
  slot `(bor . base)` (every unique-slot consumer tests `stringp`, so a borrow never counts as unique);
  in a checked body a borrowed read outside a borrow position is the value `(ubor base uid name fname)`,
  which each sink of the affine checker accepts (borrow reads, re-lending, statements, borrowed `let`
  aliases, joins) or rejects as an escape, and a call lending a `!T` variable pushes a `chk-borrows` frame
  so no sibling argument consumes it. Pure `par-let` branches (`xa-borp-*` in
  [`src/comp/xa_comp_borrow.aln`](../src/comp/xa_comp_borrow.aln), invoked from
  `xa-uq-eval-call`/`xa-uq-cont`/`xa-uq-eval-setq`) are checked under the enclosing lambda floor from the
  same pre-`par-let` consumption state so outer `!T` owners and `&T` parameters can be read-borrowed
  concurrently (including dynamic L1 nesting via `&T` callees) and remain FBIP-owned after the join, while
  rejecting branch returns (B1), outer consumption/mutation (B2), outer/global assignment (B3), and
  lexically nested closures/`par-let`; `--acr` builds apply the same checks, and their green-actor branches
  read private capture copies (`rt_acr_copy_capture`). The qualifier adds no runtime tag; verified borrow
  masks travel as `UNIQ_BORROW` / `UNIQ_BORROW_CHECKED` (binary `XAO8`) and annotate direct AIR-H `call`
  sites as `(attr bmask B)` (dropped on H->L) so [`xa-air-sbf-fn`](../src/air/opt/xa_air_opt_pwf.aln#L1327)
  preserves zero-copy `rt_fbip_strbuf_to_str` after `&strbuf` borrows.
- **Counted Loops (AIR-L):** On user definitions only
  ([`xa-air-opt-loop-fn`](../src/air/opt/xa_air_opt_loop.aln),
  [`xa-air-opt-loop-vec-phase`](../src/air/opt/xa_air_opt_loop_vec.aln), and
  [`src/air/opt/xa_air_opt_loop_vec_u8.aln`](../src/air/opt/xa_air_opt_loop_vec_u8.aln), see
  [AIR: Passes](air.md#10-passes)): nested `kind`/`fix`/`len-of` fact propagation, affine and writable loop
  BCE versioning (stencils, reverse scans, strided and 2D indices, nested invariant offsets and strides such
  as radix-4 FFT butterflies, inclusive, offset, `l.eq` and spine guards, multi-latch loops merged or split
  into nested loops, coalesced range tests per container and index form, loop-carried length-stable vectors,
  and hoisted in-place setter sandbox/ownership probes behind a non-trapping dispatch test), 128-bit SIMD
  auto-vectorization (byte-equal-count `v16i8`, `i64-vec` reductions `v2i64` with 61-bit range tracking,
  `i32-vec` sum/dot reductions `v4i32`, Family 4b `u8-vec` signed-byte / masked-u7 dot reductions `v.sdot`
  in `v4i32` with exact `tc <= 524,272` byte overflow guard and offset-indexed bounds/overflow guards
  lowering to x86-64 `pmaddwd`, baseline AArch64 NEON or opt-in `--a64-dotprod` `sdot`, and Wasm32
  `i32x4.dot_i16x8_s`, `f64-vec`/`u8-vec`/`i64-vec` elementwise maps whose store runs on every iteration and
  whose other blocks make no call, with bounds, disjointness and writability guards, and min/max tree maps
  (`f32`/`f64`/`i32` clamps and scalar-broadcast or elementwise `i32` min/max); on every target including
  `wasm32` via SIMD128, map family disabled under preemptive `--acr`; on x86-64 the maps and SLP plans whose
  lane ops have exact AVX2 forms (`f64`, `f32` add/mul, `i64` add/xor/or and fills, `i32`/`u8` xor/or) add a
  256-bit arm selected on the startup AVX2 flag, see [AIR: Passes](air.md#10-passes)), induction-variable
  strength reduction, and 2x/4x unrolling of tiny pure loops with an unchanged epilogue loop;
  bit-identical results, including floating-point sums and NaN payload selection (both scalar and SIMD float
  binary ops preserve exact AIR operand order on x86-64 and AArch64).
- **Frames & Registers:** Running GC-slot counts on x86-64 counted frames (`xa-gcd-run`: nil-fill only the slots a safepoint needs instead of the whole frame), on top of the `-O1` backend.
- **Unsigned `u8-vec` Multi-Accumulator Reductions & Stencil Unboxing:**
  [`xa-air-opt-lv-try-u8-mred`](../src/air/xa_air_ra_emit.aln) vectorizes 1..5 accumulator unsigned `u8-vec`
  reductions over 1..2 sources via centered-byte `x^0x80` + 16-wide `v.sdot` with 32,767-iter strip-mine
  chunking and exact bias folding (with x86-64 square-dot fusion
  [`xa-be-x64-sdot-i8-sq`](../src/be/x64/xa_be_x64_leaf.aln));
  [`xa-air-opt-u8-tree-unbox-fn`](../src/air/xa_air_ra_emit.aln) keeps `u8-vec-ref` fixnum arithmetic trees
  untagged (`<= 58` signed bits), sinks pure `i8` `l.loadx`+`l.zext` loads before first use, and pairs with
  commutative `var+var` base folding for 2D stencils.
- **SIMD Vectors:** 256-bit AVX2+FMA3 (x86-64) and 128-bit NEON (AArch64) runtime kernels with an SSE2 fallback, selected per target by `(impl ...)` routine arms and startup CPU feature flags; reductions over `>= 128 KB` vectors (`f64-vec-sum`/`-dot`, `f32-vec-sum`/`-dot`) use a fixed 4-chunk summation order, so results are deterministic. (The kernels are runtime builtins, available at every tier.)

### Semantic Preservation & Differential Verification

Every `-O2` optimization has **zero impact on pure-by-default semantics or Lean 4 verifiability**:

- Differentially verified for exact value and error parity (`-O1 == -O2 == GC64K`) across the `alien-test` regression phases, on x86-64 and AArch64.
- Continuously checked by the pure-Alien differential fuzzer with live Lean 4 oracle (`alien-fuzz --lean-oracle`) and by the AIR interpreter (`alien-air-eval`).
- Collection-heavy paths are stress-tested by [`tests/air/opus1_r5_air_gc_fuzz.aln`](../tests/air/opus1_r5_air_gc_fuzz.aln), which generates random allocation-heavy programs and requires byte-identical output at `-O1` and `-O2` on x86-64 and AArch64 (AArch64 through `qemu-aarch64` when present), each at the default heap and again under `--gc-size 65536`; the `opus1_r5_gc64k_*` regress cases re-run themselves under `--gc-size 65536`.

---

## Memory Model, Adaptive 2-Gen GC & Symbol Table

### Strict Immutability & Const-Frozen Globals

Alien has no mutable variables and no mutable globals. Because user values are strictly immutable:

- Lowered user code emits **zero heap write barriers**; the few runtime routines that store into possibly-old objects use the `l.store.wb` barrier (`rt_rem_slot`).
- Post-initialization constant globals live in **immortal read-only memory** (`0` static const roots scanned during GC).
  - When deep-copying into the perm heap (AOT `--gc-size 65536` fallback or JIT constant freezing), [`rt_w1s_freeze_val_nolock`](../src/air/rt/xa_air_rt_w1_sys_gc_b.aln#L1725) walks graphs iteratively with an explicit worklist in O(1) native stack.
- A top-level `--jit-aln` unit builds its quote and bigint constants in the main heap at init;
  if the process is already multicore (parallel compile),
  [`rt_w2s_jit_init_freeze`](../src/xa_air_rt_w2_sb.aln#L715) freezes them into the perm heap before
  top-level forms run, and otherwise the first `rt_w2p_enter_multicore` freezes them followed by one forced
  major GC (with `xa-try`'s `sandbox == 3` temporarily cleared across freeze and GC) so no actor, pool
  worker, or future can hold a constant that a main-thread GC moves.

### Init Prefix and Static Quote Images

Everything a program allocates before its first user code runs is its **init prefix**: `xa_init_program` interns every symbol literal and builds quoted constants, then the zero-copy freeze retires that prefix ([`rt_w1s_promote_init_prefix`](../src/air/rt/xa_air_rt_w1_sys_gc_b.aln#L1929)).
It stays resident in every process, setting the startup time and memory floor of `alien-compiler`, the compile daemon, and JIT hosts.

- **Static quote DAG images (x86-64 ELF64, Win64 COFF, Linux AArch64 ELF64, and Apple Silicon Mach-O 64)**:
  pair quotes of at least [`xa-qs-min-cells`](../src/xa_comp_mod_m4b.aln#L16) (4) cons cells skip startup
  construction. They are globally hash-consed into a compact variable-length 1..7-byte-per-cell packed DAG
  (with a 3-byte zero tail pad) in `.data` (`xqp_all`), while the unpacked 24-byte heap cells live in
  zero-on-disk `.bss` (`xa_qs_cells`, `SHT_NOBITS` in ELF64, `IMAGE_SCN_CNT_UNINITIALIZED_DATA` `.bss` in
  Win64 COFF, and `__DATA,__bss` `S_ZEROFILL` in Mach-O 64) and are materialized once on first access via a
  spin-locked lazy unpacker (`xa_qs_chk` / `xa_qs_fix`), costing neither init time nor GC heap.
  On AArch64, [`xa-be-a64-qs-routines-ir`](../src/be/a64/xa_be_a64.aln#L1719) uses acquire/release ordering
  (`ldar`/`stlr`) and ARMv8.0 `ldaxr`/`stlxr` locking while preserving all registers and NZCV flags across
  frameless leaves and `csel` diamonds.
- **Prefault helpers**: only a compiler-sized x86-64 DAG (64Ki unpacked cells or more, [`xa-qs-prefault-p`](../src/xa_comp_mod_m4b.aln#L19)) starts the background helpers that prefault the `.bss` cell buffer and first nursery. Smaller tools and AArch64/Mach-O builds unpack lazily without starting a helper process.
- **Budget**: `alien-test` Phase 0 runs the allocation-free
  `build/alien-compiler --gc-stats --call xa-qs-min-cells` and fails when its `ALLOC_BYTES` exceeds
  [`xat-phase0-init-prefix-budget`](../tools/self_test/xa_st_phase0.aln#L2168) (1.5 MiB) on Linux x86-64 and
  Linux AArch64 hosts (Mach-O 64 compiler builds pack static quote DAGs the same way, while Phase 0's ELF
  `_start` `--gc-stats` probe runs on Linux ELF hosts). Measure trivial-run memory with
  `ALIEN_NO_PREFAULT=1`, which keeps the background prefault helpers out of the peak RSS.

### Adaptive 2-Generation Cheney GC & Per-Thread Nurseries

Each thread owns a private heap and **thread context** (TC: the `gs:` base on x86-64, pinned `x28` on AArch64), eliminating global stop-the-world GC pauses across actors:

- **Main thread**: demand-paged **`32 MiB`** nursery (backed by an adaptive old generation via Cheney
  copying collection; `--gc-size` overrides it). Once the init prefix retires, the program allocates in a
  **soft `1 MiB` young space** at its base
  ([`rt_w1s_nursery_soft0`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1833)) that each minor collection reuses
  while survivors stay few, so a program with a small live set keeps a small resident set.
  [`rt_w1s_nursery_next_end`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1846) grows it after a costly
  collection: `4*surv + 6*stk >= cur` (heap survival `>= 1/4` of `cur`, or main stack bytes / 8 `>= 1/6`)
  doubles `cur`, jumping to the whole nursery only after proven sustained multi-collection survival (either
  no temporary lift with `cur >= 2 MiB`, `surv >= cur/4`, prior old live `prev_gl >= 512 KiB`, and either
  `gl >= 4 MiB` or cumulative `4*gl >= gc-bytes-alloc`; or `surv >= 4 MiB` with `prev_gl >= 4 MiB`, keeping
  one-time fixtures L2/L3-resident on fragmented 4 KiB hosts while sustained promotion reaches the full
  nursery in 3-4 minor GCs), and `32*surv >= cur` doubles `cur` once old live bytes `>= cur` or
  (`gl >= cur/4` and `gc-bytes-alloc >= 8*cur`); when a zero-survivor minor GC with shallow stack
  (`work < 2048`) runs with old live bytes `>= 4 MiB` and `cur >= 4 MiB` below `nursery-size`, it halves
  `cur` so large transient buffers stay L3-resident. A request larger than the soft space lifts it to the
  smallest doubling that fits (or a temporary 1 MiB-aligned ceiling when old live bytes `>= 4 MiB` or
  request span `>= 2.5 MiB`, doubling up to `span` when `gc-minor-cnt >= 16` for medium buffers `<= 4 MiB`
  so repeated medium-buffer loops avoid GC churn without overshooting to `nursery-size`). Programs whose
  startup prefaults the nursery (compiler-sized static quote images of 64Ki+ cells, a large init program,
  or 4+ MiB of constants) prefault growth in a background helper
  ([`rt_w1s_nursery_grow_pf`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1916)); on Linux x86-64/AArch64, bulk
  virgin-page write population in [`rt_w1s_thp_hint`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L410)
  inward-aligns to page granularity (4 KiB x86-64, 16 KiB AArch64) and honors `ALIEN_NO_PREFAULT=1` in O(1)
  via `rt_slab_pool+128` in static binaries (`--lib` objects do not read `ALIEN_NO_PREFAULT`). A compile run
  (`--out-elf` or `--out-elf-hex`, [`rt_w1s_compile_run_p`](../src/xa_air_rt_w1_sys.aln#L639)) starts with
  the whole nursery, since it allocates tens of MiB anyway, and a Tier-1 sandbox lifts the soft limit on
  entry.
- **Fork-join pool workers**: **`16 MiB`** `MAP_NORESERVE` nursery (capped by `--gc-size`) starting at a
  **soft `128 KiB` young space** (`4 MiB` for initial pool workers and caller scratch on compile runs with
  `(rt_const_frozen & 2) != 0`; workers added dynamically via `rt_w2p_pool_grow` start at `128 KiB`), with
  adaptive soft growth via `rt_w1s_nursery_next_end` (jumping directly to `2 MiB` on heavy survival
  `>= 96 KiB` and doubling every 16th minor GC up to `2 MiB` on sustained zero-survival churn),
  temporary-lift restoration on zero-GC per-job scratch-heap reset, and full mapping-end `MADV_DONTNEED`
  release on park trim.
- **Native actors**: **`2 MiB`** private nursery per actor (capped by `--gc-size`).
- **Major-GC non-moving Large-Object Space (LOS) & bounded large-slab pool**: surviving pointer-free leaves
  `>= 256 KiB` (`str`, `u8-vec`, `f64`/`f32`/`i64`/`i32`-vec) promote during major GC into page-aligned
  non-moving `xf_leaf` slabs (`TC+69648`, `m[16]=0`, `obj = m + 48`, element 0 at `m + 64` for 64-byte SIMD
  alignment), avoiding repeated semi-space copying of large buffers. On Linux and Apple, eligible dead leaf slabs
  (`128 KiB..128 MiB`, strictly guarded by `m[16] == 0` so `SHARED_BIN` subtag-144 slabs are never pooled)
  are metadata-scrubbed and returned to a thread-safe bounded process reuse pool
  ([`rt_slab_pool`](../src/be/a64/xa_be_a64_prog_a.aln#L178) /
  [`rt_w1s_slab_pool_op`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1278): normal cap of 256 slabs /
  `<= 72 MiB` single-threaded (and `--lib`/Apple), mixed cap `<= 128 MiB` when holding at most one oversized
  slab in `(36 MiB, 128 MiB]` with normal slabs always `<= 72 MiB`, or 256 slabs / `<= 193 MiB` static
  multicore when `rt_pool_nworkers > 0` (still capped at one oversized slab); supporting best-fit
  `[need, 2 * need]` reuse for arena slabs with single-pass O(N) least-recently-released tail eviction via
  `munmap` outside the spinlock and `MADV_DONTNEED` tail trimming on escape promotion, bypassed under
  `GC64K` / `--gc-max-heap` / sandboxes / ACR actors, and drained on `--lib` shutdown, `(gc-trim!)`, Linux
  static Path C major GC after a `>= 32 MiB` LOS drop when pooled bytes exceed the active pool cap
  (`72 MiB` single-threaded, `193 MiB` when pool workers are active, with `> 1` slab pooled; the pure-LOS
  major sweep does not perform that drain), or Linux/Apple `ENOMEM` for valid sizes).
  [`rt_w1s_worker_slab_alloc`](../src/air/rt/xa_air_rt_w1_sys_gc.aln#L1355) allocates non-moving slabs
  directly both for `pmap-vec` workers (`1..16 MiB` from `rt_slab_pool` or direct `mmap` on pool miss
  without batched `MADV_POPULATE_WRITE` so parallel workers fault under per-VMA locks without `mmap_lock`
  serialization or sparse RSS blowup, enabling zero-copy exclusive hold transfer via `rt_w2p_sbin_take` in
  `rt_w2p_xfer_pack_opt`, O(1) for a sole slab and O(cap) reindex when other holds remain, and hold
  adoption in `rt_w2p_xfer_unpack_refs` with `1..8 MiB + 16 KiB` power-of-two pool buckets) and for non-ACR
  regular-thread pointer-free leaves `>= 12 MiB` (exact page-aligned `rt_w1s_los_map_bytes` slabs reused
  from `rt_slab_pool`, opting out ACR actors/workers/native main via `TC+122888`/`TC+122904`/`TC+123000` so
  linear-send `mremap(MREMAP_DONTUNMAP)` stays zero-copy; `read-file` snapshots and packed typed vectors use
  2 MiB-aligned Linux VMAs (x86-64 and AArch64) above `8 MiB + 16 KiB` with interior object-bounded
  `MADV_HUGEPAGE`, exact-object batched `MADV_POPULATE_WRITE` on fresh Linux x86-64/AArch64 regular-thread
  packed vectors `<= 68 MiB`, OS-zero elision on fresh `mmap`, header bit 1 + fail-closed `TC+73936` inline
  FBIP writability checks backed by an owner word at `m+40` (the `TC`, or the steal frame in `TC+69632`,
  that alone holds the slab; `rt_w2p_los_share` clears it before a second hold exists, so a leaf borrowed as
  a pool task input is copied on write, never updated in place), adaptive `max(24 MiB, (old_live + surviving_los) / 2)` / 128-slab major-GC
  pressure where
  `surviving_los = max(0, TC[69992] - TC[69704])` trading up to half of surviving LOS in dead slabs for
  fewer major GCs, and one non-fatal zero-mmap LOS-only sweep retry on `mmap` OOM for both regular threads
  and pool workers when held slabs exist so live-only misses fall back cleanly to heap allocation).
  Pure-LOS major sweeps (`os == 0` with an empty nursery) sweep in place without mapping an old generation
  and store `0` in `gc-bytes-live` (so `--lib` trim accounting never double-counts `TC[69992]`);
  minor GCs with `os == 0` escalate to major at `>= 512 MiB` of uncollected LOS bytes or on lazy old-gen
  `mmap` OOM when held slabs exist (after draining idle pooled slabs on Linux on the stock path, or on ACR
  when draining freed pooled slabs); and Path-C to-space `mmap` OOM runs one emergency zero-mmap LOS sweep
  (walking roots plus nursery and old-gen objects while skipping freeze-forwarded originals via their perm
  header and aborting fail-closed without sweeping if a region walk does not end cleanly) and drains
  `rt_slab_pool` on Linux `ENOMEM` before retrying (also draining idle pooled slabs on Linux `ENOMEM` in
  `rt_w1s_old_try_init`, `rt_gc_grow_for`, `rt_w1s_los_reg`, and `rt_w2p_sbin_grow`, and trimming idle
  old-gen tail in `rt_w1s_old_trim` strictly after an actual Path-C `ENOMEM` under tight `< 3 * nsz`
  `RLIMIT_AS` so non-OOM collections keep generational minor-GC headroom). ACR actors additionally pool
  power-of-two old-gen slabs up to `2 MiB`.
- **Stack red-zone guards**: TC `stack-limit` (offset `504`) checks paired with `PROT_NONE` guard pages. The main thread limit is derived from `RLIMIT_STACK` (capped at `1 GiB`), and actor/pool stacks use `2 MiB` mappings; overflowing raises `LispError: Stack overflow` with backtrace and exit code `1` instead of `SIGSEGV`.

### Scoped `(with-arena ...)`, Shared Binaries & Persistent Collections

- **Scoped pure
  [`(with-arena ...)`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)**:
  maintains a **64-deep TC bump-allocation stack**. Exiting the scope performs **Cheney evacuation** of the
  live return value into the enclosing region while discarding all intermediate allocations in O(1), with
  safe permanent symbol interning, a dirty-write guard, unwind safety, and cumulative sandbox `max_bytes`
  accounting (nursery + old generation +
  [`with-arena`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15)).
- **Arena region growth**: the main-thread nursery is mapped inside a `MAP_NORESERVE` reservation of 8x its
  size (256 MiB for the default 32 MiB nursery, falling back to 4x / 128 MiB when `RLIMIT_AS`/`RLIMIT_DATA`
  is below 16x the 8x reservation or the 8x mapping fails;
  [`rt_nur_rsv_base`](../src/be/a64/xa_be_a64_prog_a.aln#L178)/[`rt_nur_rsv_end`](../src/be/a64/xa_be_a64_prog_a.aln#L178);
  skipped under sandbox workers or when `RLIMIT_AS`/`RLIMIT_DATA` is below 16x the 4x reservation).
  When the nursery runs out while a `with-arena` frame is open (outside the sandbox),
  [`rt_alloc_slow`](../src/air/rt/xa_air_rt_core.aln#L319) raises the young-space end (TC `nursery-end`,
  mirrored in the pinned heap-limit register) by one nursery size instead of collecting, so scopes whose
  temporaries stay live (e.g. parse-then-walk) are never copied and keep their allocation-order locality.
  Young-range checks use TC `nursery-end`; the outermost scope's normal exit and every non-sandbox GC drop
  that region growth again, back to `base + nursery-size` or to the soft young end while the soft limit is
  in effect (error unwinds leave it to the next GC).
- **Zero-copy ref-counted binaries (`SHARED_BIN`)**: binaries `>= 4 KB` are reference-counted so actor sends
  and slices avoid copying large payloads. Only a collection drops a thread's holds on the binaries and
  future results it no longer references, and a thread that takes holds from off-heap images (task results,
  mailbox messages, spawn arguments) may allocate too little to ever collect. So before taking new holds,
  [`rt_w2p_hold_gc_pressure`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L216) runs a major collection once the
  holds registered since the last sweep reach an adaptive 48-128 MiB (the bytes live after the last
  collection, clamped to that range) or 192 mappings. The mapping limit stays below the slab pool's 256-slab
  cap, so one sweep returns every dead slab for reuse. Heaps with a nursery under 1 MiB (`--gc-size 65536`)
  keep fixed limits of 128 MiB and 256 mappings.
  [`rt_w2p_fut_gc_pressure`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L214), which every future creation
  (stock and `--acr`) also runs, collects once the weak future table holds 64 entries and twice the
  survivors of its last major sweep. Tier-1 sandboxes skip both collections and only free the result images
  earlier sweeps deferred.
- **Immutable file snapshots
  ([`read-file`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15),
  [`mmap-file`](api-reference.md#os-filesystem--process-syscalls))**: both copy a regular file of `st_size`
  bytes into a GC-managed heap string with `read()`, so no live mapping exists and a file truncated
  concurrently can never raise `SIGBUS` (a short read keeps the bytes actually read). Empty or
  `st_size == 0` files such as `/proc/...` fall back to reading to EOF; any other non-regular file raises
  `mmap-file: not a regular file` for `mmap-file`, while `read-file` streams pipes and devices to EOF (64
  MiB cap).
- **Old-generation snapshot pre-tenuring**: on the main heap, before the first major GC,
  [`rt_w1s_file_str_storage`](../src/air/rt/xa_air_rt_w1_sys_io.aln#L251) places a snapshot of 64 KiB up to
  the nursery size directly in the old generation while old-gen occupancy stays within 1.5x the nursery
  (capped at 48 MiB), so a retained batch of snapshots is never copied out of the nursery. Snapshots that
  die young then stay until the first major GC, so a read-and-discard loop can peak up to that budget above
  its nursery-only footprint. The path is skipped for nurseries under 4 MiB, sandboxes and `xa-try` thunks
  (TC `sandbox` != 0), open `with-arena` scopes, pool, actor and `--lib` heaps, and processes without the
  nursery reservation (`RLIMIT_AS`/`RLIMIT_DATA` below 16x the reservation, or sandbox workers).
- **Persistent collections**: built-in 32-way HAMT maps (hardware `popcnt`, zero-alloc no-op `put`, inline empty-map/raw fast paths), persistent 32-way `pvec` vectors (`O(log32 N)`), flat immutable vectors `#(...)`, packed `i64-vec`/`f64-vec`/`f32-vec`/`i32-vec`/`u8-vec`, and zero-copy `slice`.

### Lock-Free SWAR Symbol Table

- Symbol interning ([`rt_intern_buf`](../src/air/rt/xa_air_rt_core_str.aln#L260)) uses a **lock-free read-only hash table** (`65,536` native / `16,384` Wasm32 buckets) with **8-byte SWAR ASCII-lowercase** comparison and keyed `wymix` hashing ([`rt_hash_seed`](../src/be/a64/xa_be_a64_prog_a.aln#L178)).
  - Inserts run under `rt_sym_lock` and publish with release stores, so lock-free lookups on AArch64 see fully initialized symbols ([AIR §8](air.md#8-memory-model-and-atomics)).
- Symbols interned into the young heap mark their bucket in a **young-symbol bitmap** after the table ([`rt_w2p_sym_young`](../src/air/rt/xa_air_rt_w2_par.aln#L1044)), so minor GC sweeps only marked buckets ([`rt_w2p_sym_sweep_table`](../src/air/rt/xa_air_rt_w2_par.aln#L1059)); major GC walks the whole table.
- Remote actor wire decoding enforces an **8 MiB remote-symbol quota** so untrusted or malformed peers cannot exhaust symbol table memory.

### Nestable `xa-try` Runtime Internals

Outside sandboxes, [`xa-try`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) is arbitrarily nestable (`TC+320 == 3`) on both targets (the x86-64 unwind trampoline in [`src/xa_comp_mod.aln`](../src/xa_comp_mod.aln), AArch64 in [`src/be/a64/xa_be_a64.aln`](../src/be/a64/xa_be_a64.aln)), coordinated with the runtime's sandbox/unwind layer ([`src/xa_air_rt_w2_sb.aln`](../src/xa_air_rt_w2_sb.aln)):

- **Per-frame TC save/restore**: Each [`rt_b_xa_try`](../src/be/a64/xa_be_a64_prog_a.aln#L374) frame stack-saves and restores the enclosing unwind and runtime slots on both normal return and error catch:
  - Trap and unwind slots: `TC+320` (active trap/sandbox mode), `TC+344..392` (host `fp`/`sp`, unwind target [`rt_try_catch`](../src/be/a64/xa_be_a64_prog_a.aln#L456), and callee-saved register slots), `TC+208`/`TC+224` (`catch-return` barrier chain), `TC+496` (capability mask), and `TC+504` (stack red-zone limit).
  - Sandbox and JIT slots: `TC+63400` (sandbox [`map-keys`](api-reference.md#persistent-32-way-hamt-maps-map) sorter pointer) and `TC+63408` (per-try JIT arena chain stop pointer).
  - Arena and GC slots: `TC+65496` (arena stack top, unwound on error via [`rt_arena_unwind_to`](../src/air/rt/xa_air_rt_core.aln#L236)) and `TC+65528` / `TC+69656..69696` (evacuation budget & parallel-job tracking).
- **GC-safe callee-saved root reload**: Because allocations or Cheney collections may run inside the `xa-try` thunk before an error unwinds, the catch path reloads GC-updated callee-saved roots from the rooted `rt_b_xa_try` stack frame rather than relying on stale pre-call register copies.
- **Actor selective-receive stash preservation (`TC+65480`)**: When an error inside `xa-try` unwinds and unmaps dying JIT arenas up to the saved `TC+63408` stop marker, any live actor selective-receive stash rooted in `TC+65480` is evacuated out of the expiring arena before unmapping so outer [`recv-match`](api-reference.md#os-thread-actors--distributed-tcp-nodes) state is never lost or left dangling.
- **Sandbox boundary**: Entering `xa-try` when `TC+320` indicates an active sandbox (neither `0` nor `3`) immediately fails closed with `"xa-try is not available inside a sandbox"`.

---

## Concurrency Architecture & Opt-In Green-Actor Runtime (ACR)

### Zero-Copy Borrowed Fork-Join Parallelism

Pure-by-default semantics unlock **zero-copy borrowed fork-join parallelism**:

- Workers directly borrow read-only inputs with **zero `mmap`/`munmap` for `<= 126` items**.
- Caller scratch-heap swap + [`with-arena`](api-reference.md#higher-order-call-parsing-formatting-error-trapping--io-15) frame isolation keep worker allocations isolated while returning results cleanly to the caller.
- Traps in parallel workers are reconciled with **deterministic lowest-index trap capture**.
- **Per-context task output arenas**: each pool worker owns an open chunk in its thread context. The L0
  stealing caller uses one in its scratch block. [`rt_w2p_poa_alloc`](../src/air/rt/xa_air_rt_w2_par_tcp.aln#L174)
  rounds each request including headers to 64 bytes. When it needs a new chunk, it requests 64 KiB, 256 KiB,
  1 MiB or 4 MiB from the transfer block cache for aligned requests up to 16 KiB, 64 KiB, 349504 bytes or
  1398080 bytes, respectively. An empty arena can start with a seeded 1 MiB chunk for a flat result up to
  512 KiB plus 64 bytes of headers. Requests above 1398080 bytes bypass the arena. A chunk holds one
  reference while open and one per live image. An idle open chunk rewinds; a closed chunk returns to the
  cache on its last release.
  For eligible graphs with no shared references, the packer copies stack images and spilled images with
  `plen <= 256 KiB` into the arena. This lets the worker reuse its spill block immediately instead of holding
  one mapping per result until decode. Larger spills transfer the block directly. Nested L1 callers keep the
  small-message slab and block paths.
- **Deferred-copy result handoff**: when every task of a `pmap`, `pmap-vec` or `par-let` job has its own lane
  (`job[16] == -2`), a worker whose result is one pointer-free leaf (`str` or a typed numeric vector) from
  16 KiB up to 1 MiB publishes a tagged pointer into its own heap instead of packing an image. Smaller leaves
  are packed into the result image, which measured faster at 8 to 12 KiB.
  - The worker keeps that heap frozen until the caller runs a copy job or releases the L0 lock, then resets it.
    [`rt_w2p_pool_decode_par`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L191) keeps the lock, reserves
    one caller-heap block for all deferred leaves and copies each payload once. At 32 KiB or more in total, the
    workers do the copying. Only batches of 512 KiB or more may lift the caller's soft nursery, so small
    batches stay in its 1 MiB young space.
  - A trap in any task, or in the caller before the copy starts, just releases the lock. Workers then drop their
    leaves and nothing leaks.
  - The copy job itself must not trap: its workers read and write caller memory with no steal frame for an
    unwinder to drain. [`rt_w2p_pool_run_copy`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L174) and all its callees
    are `noguard`, so they run inside the stack reserve and always join the workers, even at the stack limit.
  - Zero-copy adoption applies to eligible typed numeric vectors of 1 MiB or more that a pool worker allocates
    directly in a non-moving LOS slab: the slab changes owner and no payload moves. Other leaves of 1 MiB to
    512 MiB (such as strings, or vectors built in the worker heap) fall back to a snapshot: one copy into a
    slab, which the caller then adopts. When no slab is available either, the leaf is packed like any other
    value. A heap cap (`--gc-max-heap`) turns deferral and snapshots off.
- **Parallel result decode**: after a `pmap`, `pmap-vec` or `par-let` job, when the reference-free result images
  hold at least 256 KiB, the pool has two or more workers and no heap cap is set, the caller reserves one heap block for all
  their payloads and a second L0 job copies and relocates every image into place across the pool
  ([`rt_w2p_pool_decode_par`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L191)). The caller stores every placed
  value before it allocates again (nothing else roots the block), then decodes the remaining images (those
  holding shared leaves) one by one. This second job is the copy step of the deferred handoff above:
  [`rt_w2p_pool_run_dec`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L181) runs all three primitives through one
  decoder, which first copies deferred leaves, or else qualifying images.
- **Idle-worker grace period**: a parked worker trims its dead heap with `MADV_DONTNEED` (and closes its output arena) only after 250 ms without a new job ([`rt_w2p_pool_park`](../src/air/rt/xa_air_rt_w2_par_pool.aln#L144)), so back-to-back jobs no longer fault the trimmed huge pages back in on every call; an idle pool still returns its memory.
- **Primitives**:
  - [`pmap`](api-reference.md#os-thread-actors--distributed-tcp-nodes): parallel map over lists (powers the `parallel-batch` benchmark).
  - [`par-let`](api-reference.md#zero-capability-pure-concurrency): zero-annotation structured concurrency with 2-level nested divide-and-conquer, `!T` unique bindings, and direct Lean 4 extraction.
  - [`pmap-vec`](api-reference.md#zero-capability-pure-concurrency): chunked parallel map over vectors (also drives the compiler's own parallel codegen and `alien-opt`'s per-defun E-graph saturation).
  - [`pfold`](api-reference.md#zero-capability-pure-concurrency): deterministic parallel fold.
    For `(pfold f c e xs)` with `n = len(xs)`: `n = 0` returns `e`; otherwise `K = clamp(n / 32, 1, 4096)`
    chunks `[floor(j*n/K), floor((j+1)*n/K))` are each folded left from `e` as `c(acc, f(x))`, and the chunk
    results are folded left with `c`. Because this reduction tree depends only on `n` (never on CPU count or
    thread scheduling), the result is bit-identical on every machine and in `alien-eval` for any combiner,
    and equals the plain left fold `c(...c(c(e, f(x0)), f(x1))..., f(xn-1))` whenever `n < 64` or `c` is
    associative with identity `e`.
  - [`future`](api-reference.md#zero-capability-pure-concurrency) / [`force`](api-reference.md#zero-capability-pure-concurrency) / `futurep`: lazy async tasks with deterministic sandbox fallback.
- **`catch-return` barrier invariant**: a task body (`pmap`, `pmap-vec`, `pfold`, `par-let`, `future`) is a hard barrier for `catch-return`: `return-val` inside a task body cannot exit an enclosing `catch-return` and raises `return-val outside catch-return` in every mode. The barrier does not count toward the `1709`-level `catch-return` nesting limit.

### Native Linux `clone` Actors & Remote TCP Transport

- **OS-thread actors**: spawned directly via Linux `clone`, each with a private 2 MiB nursery, its own 128 KiB thread context (zero global STW pause), and a 2 MiB stack with a `PROT_NONE` guard page.
- **Lock-free mailboxes**: MPSC queues built on CAS/exchange atomics (`lock cmpxchg`/`xchg` on x86-64, LL/SC or LSE on AArch64) paired with `futex` blocking for `recv`, `recv-timeout`, and selective **[`recv-match`](api-reference.md#os-thread-actors--distributed-tcp-nodes)** (GC-rooted FIFO stash, `:when` guards, monotonic `:after`), plus `monitor` and zero-copy ref-counted `>= 4 KB` binaries.
- **Selective-receive stash envelopes (TC slot `65480`)**: The stash is a proper list of per-message
  envelopes `(msg . nil)`, one fresh cons per message, which `recv-match` (the shared front-end expansion in
  `src/comp/xa_comp_mac.aln` and `alien-eval`) creates when it first stashes a mailbox message or exposes it
  to a `:when` guard, and then carries unchanged through every skip, rebuild and unwind. `recv` /
  `recv-timeout` pop the head envelope and return its message (`rt_b_recv` / `rt_b_recv_timeout`), and
  `rt_b_recv_stash_put` rejects any element that is not a pair. Before a guard runs, the stash holds the
  skipped envelopes, then the peeked one, then the rest; afterwards `recv-match` reconciles the stash purely
  by envelope identity (`eq` on envelopes), so a guard's nested `recv`, `recv-match` or `xa-try` can never
  make equal (`eq` symbols, fixnums, `nil`) messages stand in for one another: survivors of the skipped
  prefix stay tested, a consumed peeked message is "stolen" (a truthy guard still fires its arm, a falsy one
  skips the remaining arms), and everything after it, including messages newly stashed by the guard, is
  still untested.
- **Deadlock-free subprocesses**: `pipe2(O_CLOEXEC)` concurrent [`sys-exec`](api-reference.md#os-filesystem--process-syscalls).
- **Authenticated loopback TCP**: [`node-listen`](api-reference.md#os-thread-actors--distributed-tcp-nodes)
  binds `127.0.0.1` by default with mandatory `ALIEN_NODE_COOKIE` mutual HMAC-SHA256 challenge-response
  (including packed `f32`/`i32`/`u8-vec` wire tags `16..18`), bounded/recoverable remote decoding
  (`SO_RCVTIMEO` + depth/cursor/symbol quotas), and sandboxed remote code shipping
  ([`xa-jit-sandbox`](api-reference.md#9-live-wx-jit--hardened-sandboxes-4), caps `none`). See
  [Verification & Security](verification-and-security.md) for the full transport threat model.

### Opt-In M:N Green-Actor Runtime (ACR: `--acr`)

Lean native OS-thread (`clone`) actors are the default, so CLI tools, scripts, and pure fork-join workloads
pay zero scheduler or preemption overhead. For massively concurrent server workloads, **ACR (Alien
Concurrent Runtime)** is a **first-party opt-in runtime** selected with `build/alien --acr` (or
`--runtime=acr`) on both `--target x86-64-linux` and `--target aarch64-linux`. Because actors communicate
only through immutable messages (`spawn`, `send`, `recv`, `recv-timeout`,
[`recv-match`](api-reference.md#os-thread-actors--distributed-tcp-nodes), `monitor`, `self`), existing actor
programs run on it with little or no code rewrite.

- **Zero stock cost**: Default builds without `--acr` never invoke ACR codegen or runtime lowering. [Eligible single-file x86-64 builds](acr.md#1-zero-stock-cost--repository-layout) can delegate to stock compilation.
- **Core architecture**: M:N preemptive reduction scheduling (default budget `2000`), private actor heaps and guarded stacks, ref-counted actor descriptors, off-stack TC clearing and pooling, and zero-syscall context switches on AArch64 and x86-64 with FSGSBASE. The dirty pool handles file, stdin, and subprocess I/O; one `epoll` reactor handles TCP/UDP/Unix sockets. Structured parallelism runs on the same green-actor scheduler.
- **Documentation & gates**: See the **[ACR Runtime Reference](acr.md)** for per-TC offsets, compiler pass details, and benchmarks (`make test-acr`, `make test-acr-a64`, `make bench-acr`), and the **[Concurrency Guide](concurrency-guide.md)** for usage patterns and guidance on choosing stock vs. ACR.

---

## Runtime Authoring: Alien-S v2 & Typed Alien-S

The runtime is written in two layers that both lower to AIR-L ([AIR §9](air.md#9-the-runtime-in-alien-s-v2)):

- **Alien-S v2** (`src/air/rt/xa_air_rt*.aln`, compiled by [`src/air/rt/xa_air_rt.aln`](../src/air/rt/xa_air_rt.aln)): a privileged, unsafe dialect with typed virtual-register locals (`i64`, `f64`, `ptr`, `val`), explicit loads/stores, `(sys NAME args...)` system calls, TC slot access, and explicit tail calls. It never names machine registers: the shared allocator spills `val`s around safepoints and rejects raw pointers live across them, so GC rooting is computed rather than hand-annotated.
- **Typed Alien-S** ([guide](alien-s.md)): a no-GC typed subset (`i64`, borrowed `(slice u8)` / `(slice u8 mut)`, bitwise/shift ops, checked `at`/`put!` with automatic bounds-check elision) that `xa-air-rt-s-expand` turns into ordinary `routine` forms, for leaf routines that should read like Alien.
- **x86-64 template table**:
  [`src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln`](../src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl.aln) reads the
  generated shards `src/air/rt/x64_tmpl/xa_air_rt_x64_tmpl_{core,num,data,sys,sb,par,pal}.aln`, which hold
  every runtime routine preassembled for x86-64, so normal static `--out-elf` compiles and the cold C-VM
  bootstrap do not re-lower the runtime. One self-contained shard per portable runtime source module (its
  own dictionary, pool and records) keeps a change to one runtime module out of the other shards, so
  parallel branches never conflict over the table. The region between a shard's `BEGIN GENERATED` /
  `END GENERATED` markers is generated from the live backend by `make templates`, which rewrites only the
  shards whose bytes changed (`make templates-check` verifies they are fresh). Never edit or merge one by
  hand; regenerate after any change to the runtime, the AIR pipeline, or the x86-64 kit (the runtime
  self-tests fail while a shard is stale). Relocatable `--out-obj` compiles on x86-64 (and all AArch64/Apple
  compiles) lower the reachable runtime routines and OS PAL
  ([`src/air/rt/xa_air_rt_pal.aln`](../src/air/rt/xa_air_rt_pal.aln)) live through AIR-L so relocations and
  `--lib` TLS/FFI hooks are emitted cleanly into `.o` via
  [`src/obj/xa_obj_elf.aln`](../src/obj/xa_obj_elf.aln) or
  [`src/obj/xa_obj_macho.aln`](../src/obj/xa_obj_macho.aln) (see
  [Multi-Target & C-ABI Guide](multi-target.md)).
- **Raw syscall lowering:** The Typed Alien-S driver derives an ABI from `--allow-syscall` and the explicit
  triple. `linux-syscall`, `a64-svc0`, and `x64-syscall0` lower to numeric `l.sys` with an ABI selector;
  the compiler's AIR verifier treats that selector as a claim, not a permission. The backend reserves the
  ABI's register set at the trap, and standalone MIR verification recomputes that set from its own CLI
  target.
- **Trust boundary**: both layers are authoring disciplines for **trusted compiler source**, not sandboxes for hostile input. Runtime modules pass the AIR verifier with privileged ops allowed, and the AIR interpreter plus differential tests check behaviour across both targets.

---

## Known Issues & Open Work

- **Legacy `append` on flat vectors**: An untyped call such as `(append (vec 1 2) (vec 3))` may return only the second vector. Use [`vec-append`](api-reference.md#family-preserving-vector-operations), which checks that both operands belong to the same vector family and copies both payloads.

### Correctness & Parity (Open)

- **Request decoder scratch allocation**: Wave 7 bounds input bytes, decoded bytes and block work. Dynamic DEFLATE and compressed zstd blocks still allocate entropy tables and zstd literal storage per block. The single-workspace allocation bound in §3.6 of the [Wave 7 design](designs/web/alien-web-wave7-design.md#36-bounded-request-body-decoding-webcompress_req) is not established; size worker concurrency accordingly. Wave 8 adds the pure RFC 7932 Brotli decoder ([`lib/brotli.aln`](../lib/brotli.aln), [`lib/brotli_huff.aln`](../lib/brotli_huff.aln), [`lib/brotli_dict.aln`](../lib/brotli_dict.aln), [`lib/brotli_xform.aln`](../lib/brotli_xform.aln)), which caps peak per-meta-block auxiliary tables plus construction scratch at `1,048,576` entries (8 MiB) before every allocation, alongside the resumable O(1)-memory DEFLATE inflater ([`lib/inflate_stream.aln`](../lib/inflate_stream.aln)) and bounded-chunk streaming/sidecar modules ([`lib/web/compress_stream.aln`](../lib/web/compress_stream.aln), [`lib/web/compress_stream_io.aln`](../lib/web/compress_stream_io.aln)).
- **`equal` on maps past the 512-level nesting cap in `alien-eval`**: AOT map equality defers an undecided
  key lookup (a compound key nested past 512 levels whose hashed prefix matches) and a `NaN` reachable only
  past the cap until every other entry is checked. `alien-eval` raises at such a key lookup (after every
  scalar-keyed entry) and treats a map holding any `NaN` as unequal at once, so the two differ only when
  such a map also has another, definitely unequal entry, or when its `NaN` lies past the cap.
- **Trusted memory, `call.rt` arguments, and value promises in AIR-L** (shared by `xa-air-verify-str` and
  `alien-ir-verify`): memory is untyped and its contents are trusted (a word stored with one `(type T)` and
  reloaded with another is not tracked); `call.rt` arguments are not type-checked against per-runtime-helper
  signatures (for example, `(call.rt (sym rt_b_cons) x_i64 nil)` is accepted and places a raw word into a
  GC-scanned cons cell); and the compiler's value promises are trusted too: both backends move the operand
  of an `l.fix.word` carrying `(attr tag0 t)` into the val unmasked, and lowering derives those promises
  from heap layout (object header fields), runtime return contracts and facts, which neither verifier
  models. Unprivileged AIR-L that abuses them can still forge a val.

- **Tail calls from `struct`/`data`/`pvec` (or multi-value) return-guarded functions to unverified
  callees**: [`rt_tail_guard`](../src/air/rt/xa_air_rt_link_b.aln#L1055) gives O(1)-stack tail calls on both
  targets for all primitive return guards (`-> any`, `-> i64`, `-> f64`, `-> str`, `-> list`, `-> vec`,
  `-> map`, packed vectors, etc.), including dynamic `funcall`/`apply` and multi-value callees, and direct
  mutual `struct`/`data`/`pvec` tail recursion sharing the same guard also runs in O(1) stack.
  Only tail calls from a `struct`/`data`/`pvec` (or multi-value) return-guarded function to a callee that
  does not statically prove the same guard (for example, an opaque closure via `funcall`/`apply`) still
  check the return value after the call and grow the stack.
- **AEAD and `secret-slot-*` builtins in `alien-eval`**: the `bytes-aes128-*` / `bytes-aes256-gcm-*` /
  `bytes-aes256-gcm-siv-*` / `bytes-chacha20-poly1305-*` and `secret-slot-*` builtins (including
  `secret-slot-quic-1rtt-{seal,open}-into`; hardware leaves in
  [`src/xa_comp_aead_x64.aln`](../src/xa_comp_aead_x64.aln), `src/comp/xa_comp_aead_simd_x64.aln`, and
  [`src/comp/xa_comp_aead_a64.aln`](../src/comp/xa_comp_aead_a64.aln); portable runtime in
  [`src/air/rt/xa_air_rt_w1_data_aead.aln`](../src/air/rt/xa_air_rt_w1_data_aead.aln),
  [`src/air/rt/xa_air_rt_w1_data_siv.aln`](../src/air/rt/xa_air_rt_w1_data_siv.aln), and
  [`src/air/rt/xa_air_rt_w1_data_hmac.aln`](../src/air/rt/xa_air_rt_w1_data_hmac.aln)) are compiled-code
  only: `alien-eval` reports them unbound. The same holds for the Keccak builtins (`bytes-keccak-f1600`,
  `bytes-keccak-absorb`, `bytes-keccak-sponge`), `bytes-blake2b` / `bytes-blake2b-param`
  ([`src/air/rt/xa_air_rt_w1_data_blake2b.aln`](../src/air/rt/xa_air_rt_w1_data_blake2b.aln)), `bytes-sha1`
  / `bytes-hmac-sha1` ([`src/air/rt/xa_air_rt_w1_data_sha1.aln`](../src/air/rt/xa_air_rt_w1_data_sha1.aln)),
  `bytes-hmac-sha256-init` / `bytes-hmac-sha256-mac` (`src/air/rt/xa_air_rt_w1_data_hmac.aln`),
  `bytes-modexp-ct` / `bytes-modexp-ct-x2`
  ([`src/air/rt/xa_air_rt_w1_data_modexp.aln`](../src/air/rt/xa_air_rt_w1_data_modexp.aln)) and
  `i64-vec-ntt` in the runtime, so [`lib/crypto_sha3.aln`](../lib/crypto_sha3.aln) and the ML-KEM / ML-DSA /
  SLH-DSA modules run only as compiled code. Compiled code is tested across optimization levels, GC sizes
  and targets against OpenSSL.

- **Refinement type aliases and the struct-write seal across the four readers**: the refined alias form
  `(type Port (i64 p (and (>= p 1) (<= p 65535))))` is desugared inside the compiler
  (`src/comp/xa_comp_refine.aln`), which is what gives `--check-contracts` builds their synthesized
  `requires` / `ensures`. `alien-verify`, `alien-lean` and `alien-eval` each read the form too: they accept
  a refined alias target, discharge or check its predicates, and apply the unconditional struct-write seal,
  so `--verify`, `--verify-native` and `alien-eval` all handle such a program instead of failing closed on
  it. Since Wave-T21 both proof tools also accept anonymous inline refinements in parameter and return
  position and predicates that bind names with `let` or reduce `(funcall (lambda ...) ...)` (see
  [Verification & Security](verification-and-security.md#1-contracts--inline-refinements)).
- **`alien-eval` mirrors the Wave-T12 static rejections it can decide with certainty and stops laundered
  effects at run time**: besides the whole-program Wave-T12 declaration audits (singleton `case` coverage
  and key shape, length-variable scope, refinement shape, alias cycles, the refinement-predicate capture and
  self-reference checks, and the struct-write seal on `vec-set` / `put`) and the ordinary runtime guards, a
  static audit ([`tools/eval/xa_eval_t12s.aln`](../tools/eval/xa_eval_t12s.aln),
  [`tools/eval/xa_eval_t12e.aln`](../tools/eval/xa_eval_t12e.aln),
  [`tools/eval/xa_eval_caps.aln`](../tools/eval/xa_eval_caps.aln)) refuses, with the compiler's wording and
  before anything executes, singleton-symbol and length-index violations (all twelve formerly static-only
  Wave-T12 rejection cases now run in `eval` mode), values whose effect is definitely non-empty flowing into
  a `!pure` effect argument or pure `fn` parameter, definitely gradual `any` values flowing into a positive
  effect claim (struct effect parameters claim only where they occur positively), and typed or
  capability-annotated definitions and concrete impl methods whose own body, lambda bodies included, uses a
  capability their clause does not grant (effect variables and `!dyn` grant nothing concrete;
  `!fs-rw` grants `!fs-ro`). Because effects are erased at run time, the evaluator also keeps a capability
  context. Calling a typed or capability-annotated definition, impl method or trait default method narrows
  it to the declared capabilities, and an effect-polymorphic definition narrows to its concrete capabilities
  plus the effect bounds of the arguments bound to its effect variables. `par-let`, futures and `pfold` /
  `pmap-vec` / `pmap` workers run with no capabilities, a spawned actor starts under its spawner's context,
  and a `!dyn` definition opens a region whose callees keep its capabilities. Every effectful builtin checks
  the context (a mirror of the compiler's `xa-op-required-cap`) before it runs, so an effect laundered past
  the static audit (for example the bare `vec` laundered into `(vec (Router !pure) N)` of
  `t12_vecn_eff_router_rej`) raises a capability error before it happens. The compiler refuses every route
  by which an effect reaches a function that does not declare it, except the documented `!dyn` boundary, so
  neither check refuses a program the compiler accepts. Open: wholly untyped definitions without a
  capability clause are neither checked nor narrowed; an effect-polymorphic call whose effect-variable
  argument is a struct or an unbounded lambda keeps its caller's context; static capability checks skip impl
  methods with compound or parameterized headers and trait default bodies (run-time narrowing still covers
  them); the capability table is a hand-kept mirror of the compiler's; and the static audit does not model
  effects of lambdas a definition creates and passes on, rigid effect variables, heterogeneous vector
  literals or `!vec`. 125 of 147 `tests/regress/t12/*/t12_*.aln` cases still omit `eval` in their mode header.
- **`alien-eval` and the Wave-T15 static audit**: the evaluator runs a whole-program Wave-T15 audit
  ([`tools/eval/xa_eval_t15.aln`](../tools/eval/xa_eval_t15.aln),
  [`tools/eval/xa_eval_t15_rec.aln`](../tools/eval/xa_eval_t15_rec.aln)) that types struct accessor results,
  `car` / `cdr` / `nth` / `at`-style projections of typed containers and associated-type generic returns
  flowing into row-polymorphic record parameters and typed record binders, rejects structural record impl
  targets with the compiler's wording, checks impl method signatures (multi-parameter impls included) with
  impl type variables shadowing same-named `(type ...)` aliases (as the compiler does), and rejects a rigid
  type variable returned at a scalar return type. The audit runs only for programs that use a Wave-T15
  construct (`record`, `:where`, `:type` or a multi-parameter trait), and it does not model negative effect
  claims, `has` / `del` narrowing through rows, open-type trait resolution, constraint entailment, generic
  struct constructor instantiation or `pvec-push` chains, so 65 of 181 `tests/regress/t15/*/t15*.aln` cases
  still omit `eval` from their mode header (9 of them `*_live` or XAO cases that need the compiler).

- **What the struct-write seal covers**: `vec-set` / `put` into a value whose *static* type is a declared
  struct or ADT (including a closed union with such a member) is rejected, and the generated
  `<T>-with-<field>` updater needs no exemption because it rebuilds the value with the type's constructor op
  instead of storing into it. The check lives in the two typecheckers, so three routes still reach a raw
  store: a value laundered through an `any`-typed helper or a `vec`-typed parameter (a struct is a `vec` at
  run time, and that subtyping is older than this seal), a higher-order `(funcall vec-set ...)` /
  `(apply vec-set ...)`, and `--no-typecheck`. The seal is static encapsulation, not a sandbox boundary:
  forging a struct by hand (`(vec '__struct_pt ...)`) was already possible and is still caught only by the
  accessor and return guards.
- **Container-element contract cost**: container-element refinements (`(list Port)`, `(vec Port)`, `(pvec Port)`, `(map K Port)`) run on every call under `--check-contracts`, in compiled builds and `alien-eval` alike, self-recursive calls included, so a recursive walk over a refined list costs quadratic time there (zero cost otherwise).
- **Element checks on writes into refined containers skip the use-site hygiene check**: a binder typed with a refined container, `(v (vec Even))`, is rejected beside a local `even-p` in its own scope, but the element check a write such as `(vec-set v 0 1)` runs at the write itself (`xa-ref-wr-body`), so a `let` binding `even-p` between the binder and the write still answers that check under `--check-contracts`.
- **Record guard cost (Wave-T17 RT-2)**: closed: record parameter and return guards run one object-local
  predicate (`__xa_recg_<h>`) whose required non-nullable fields cost one HAMT lookup each (a missing key
  reads as `nil`, which the field guard rejects; `bool`, `any`, `(? T)`, `list`, `sym` and union fields keep
  a separate presence test). A record parameter guard also refines the parameter to AIR kind `map`, so
  `get`/`put` on it take the inline 1-level HAMT path. The closed-world pass tracks exact record kinds
  (`(M "<canon>")` for guarded parameters, guarded returns and field-preserving keyword `put`s, `(L ...)`
  for keyword `map` literals) and drops the guard of a `def-` helper only when every call proves the same
  canonical record; `any`, plain `map`, another shape or an unproven value keeps it. A self-recursive
  guarded definition gets a second loop header after its struct, record and length-indexed vector guards,
  taken only by self tail calls that forward the guarded parameters unchanged (`xa-air-l-s1-*`);
  compound linear-length `(vec T (+ M N))` guards qualify too, since their arithmetic aliases are in the
  pure guard set (Wave-T23: a `(+ M N)` read loop bounded by its own length, 2.99 -> 1.21 ns per element,
  the plain `i64-vec` loop's speed). Closed-world parameter kind hypotheses (Wave-T18F1,
  [`xa-cwh-solve`](../src/comp/xa_comp_rec.aln)) also infer an unguarded (or `map`-guarded) `def-`
  parameter's record kind from its call sites: a first walk seeds the record every record-passing call
  agrees on, later walks assume it inside the helper and check every direct call, self calls included,
  dropping it when any call passes `any`, a plain map or another shape, or when the helper escapes.
  A verified record parameter gets a `(kind map)` fact, and the typed helper an untyped loop calls drops its
  entry guard (an untyped 8-field record loop calling a typed helper: 164M -> 35M instructions for 500k
  steps, the fully typed loop runs 33M). The same machinery proves a self-tail loop's unguarded or
  `vec`-guarded parameter a plain subtag-104 vector at every call; such a loop gets a never-failing
  `__xa_plain_vec_p` entry check that the self-tail bypass runs once per outer call, so its length and
  element reads skip the per-iteration subtag test (`(vec i64 N)` dot product, N = 1024, 50k reps: 1,488M ->
  771M instructions).
- **Dyn-typed fields of a sibling unit's generic ADT**: in a separately compiled unit, a variant binder holding a dyn element of another unit's generic ADT (`(LCons h tl)` over `(LSeq (dyn Show))`) reads as `any` in a typed `let` or as a dyn receiver, so `(let (((d (dyn Show)) h)) ...)` and `(shw h)` are refused there (they compile in one unit). This is the cross-unit limit on generics instantiated at effect-carrying types; compile the units together.
- **Exhaustiveness of mixed typed matches in `alien-eval`**: a typed match mixing variant arms with type or `nil` arms (`(match b ((Fu v) v) ((: s str) (len s)))` over `(or Bx str)`) that misses a variant is refused by compiled builds and runs in `alien-eval`, which raises `Match failure` only when the missing variant arrives.
- **Record field reads in `alien-eval` contracts**: `alien-eval` reads each record field of a record contract with a plain `map-get`, which a local of that name captures, where compiled code reads it through a shielded builtin.
- **Local functions named `data`, `struct`, `trait` or `impl` in `alien-eval`**: `alien-eval` evaluates a `data`, `struct`, `defstruct`, `trait` or `impl` head as a declaration wherever it appears, so a parameter or local function of one of those names cannot be called there (`(data y)` beside a parameter `data` fails), while every compiled build calls the local. A local `type` is callable in both, and the refinement checks treat every such head in an expression as a call.
- **Trait contracts whose refinement binder names the trait parameter**: inside a trait method's contract or spec predicate, a nested refinement binder named after the trait's type parameter (`(let (((b (i64 a (> a 0))) y)) b)` under `(trait (C a) ...)`) is accepted by every compiled build and rejected by `alien-eval` at the trait declaration as the type application it spells.
- **Malformed types inside an erased binder check**: without `--check-contracts`, the check of a refined typed `let` / `bind` binder is erased before types are validated, so a malformed type nested in that binder's inline spec predicate (a `(lambda ((b (i64 E (> E 0)))) ...)` under `(def (f E) ...)`) is reported by compiled builds only under `--check-contracts`, and by `alien-eval` in both modes.
- **`--emit-air-l` and `wasm32` reject some `with-arena` + `catch-return` functions**:
  [`tests/regress/sol/sol_r5_compspeed_flow.aln`](../tests/regress/sol/sol_r5_compspeed_flow.aln) and
  [`tests/regress/sol/sol3_r19_arena_bigint_evac.aln`](../tests/regress/sol/sol3_r19_arena_bigint_evac.aln)
  compile and run on the native x86-64 and AArch64 paths, but `--emit-air-l` and the `wasm32` backend, which
  re-verify the lowered AIR-L module with `xa-air-verify-mod-opts`, reject it with
  `Use of killed arena val ... after h.arena.exit` on the catch handler edges, so both fail closed on these
  programs.
- **Remaining quantized-ML SIMD gaps (`ml_mobile` Wave 7)**:
  - **Landed**: Family 4b `u8-vec -> v.sdot` auto-vectorization (signed-byte and masked-u7 dot reductions with a `tc <= 524,272` byte overflow guard, x86-64 `pmaddwd`, opt-in AArch64 `--a64-dotprod` `sdot`, and Wasm32 `i32x4.dot_i16x8_s`), fixed-trip `v.sdot` straight-line unrolling and fast-path partial inlining, unboxed scalar IEEE-754 `f32-round`, and closed-world `--lib` arena/runtime shaking in [`src/air/opt/xa_air_opt_loop_vec_u8.aln`](../src/air/opt/xa_air_opt_loop_vec_u8.aln).
  - **Current performance (`Active WIP`)**: Resident `Q8_0` dot (`K=2048`) runs in `412 ns` on x86-64 vs C11 `365 ns` (`25.4 us` vs `23.1 us` GEMV) and `843 ns` on Wasm32 Node vs C11 `804 ns` with `O(1)` zero-allocation loops (see [`bench/ml_mobile/w7_kernel_measurements.json`](../bench/ml_mobile/w7_kernel_measurements.json)).
  - **Remaining 5 compiler-gap reproducers** in
    [`tests/ml_mobile/w7_compiler_gaps.aln`](../tests/ml_mobile/w7_compiler_gaps.aln): `gap-q4-0-nibble-dot`
    (`Q4_0` nibble unpack shifts), `gap-q4-k-nibble-dot` (`Q4_K` paired nibble shifts + 6-bit scales),
    `gap-i8mm-smmla-tile` (2x8 x 8x2 signed int8 tile writing 4 distinct `i32` lanes for ARMv8.6 `+i8mm`
    `smmla`), `gap-wasm-relaxed-u4s8-dot` (Wasm32 `i32x4.relaxed_dot_i8x16_i7x16_add_s`, currently lowered
    via portable `v.sdot`), and `gap-runtime-dispatch-q8` (AArch64 runtime `AT_HWCAP` multi-versioning).
- **Wasm32 `i32-vec` arena-spill FBIP copy-on-write memory growth (resolved)**:
  [`rt_w1d_vec_writable`](../src/air/rt/xa_air_rt_w1_data.aln#L476) and its Wasm32 inline fast path
  ([`xa-be-wasm-emit-call-inline`](../src/be/wasm/xa_be_wasm_cfg.aln#L1841)) now accept mutable thread-local
  old-space scalar packed vectors (`[old-start, old-bump)`) even when `arena-depth != 0` on single-threaded
  Wasm32 (every caller is a certified affine scalar-leaf mutation with zero GC pointers, while
  `rt_w1d_in_nursery` for boxed vectors still enforces `[max(ns, ab), ne)`). This eliminates the `O(N^2)`
  copy-on-write cloning on large `!i32-vec` allocations inside `with-arena` (e.g., `Havlak.aln` and
  [`tests/ml_mobile/w7_lib_entry.aln`](../tests/ml_mobile/w7_lib_entry.aln)).

### Intentional, Documented Behaviors

- **Constrained generics across separately compiled units**: a trait-constrained generic is monomorphized by
  its caller, so a unit's `XIF1` interface publishes one `__xa_tgen_meta` record for every template a public
  constrained generic reaches ([`xa-tgx-plan`](../src/comp/xa_comp_traits.aln#L2124)): the template exactly
  as Pass B of the defining unit sees it (module-flattened, alias- and macro-expanded, so no private macro
  is needed by the caller), a link list naming each ordinary function of the defining unit the body calls
  (with its arity, unique-parameter and capability masks and a signature stub), and the body's other free
  references. A caller's Pass B instantiates the imported templates at its own impls, unit-local structs
  included ([`xa-tgx-inject`](../src/comp/xa_comp_traits.aln#L2303),
  [`xa-tr-pass-b-x`](../src/comp/xa_comp_traits_mono.aln#L1619)), and its compile type-, uniqueness- and
  capability-checks each instance like its own code, so `str/sort-ord` called from another manifest entry
  links and runs on both targets. The defining unit compiles the private functions on that list as linkable
  symbols kept out of the name-addressable export table, and link-time `CAP_EXPORT`/`UNIQ_EXPORT` equality
  re-checks every promised mask. Module privacy is preserved: a caller's own code may not name a private
  template or a private linked function, and it may not privately define (`def-`, a private stdlib override)
  any name an imported template calls, so every instance of one specialization calls the same functions.
  Instances keep the template's deterministic `<fn>__xat_<types>` name, and the linker folds two units'
  definitions of one instance when their exports agree
  ([`xal-check-dup-syms`](../tools/xao_linker/xa_xao_build_b.aln#L1186)), while any other `xfn:`/`xclo:`
  symbol two user units define is a link error. A template whose closure calls a private top-level
  (unqualified) helper, or a variadic or effect-polymorphic helper, is not published: its unit publishes an
  `__xa_tgen_none` record instead, and a sibling that calls it gets a compile-time error naming the helper
  (move the helper into a `(module ...)` or make it public). Parameterized `impl`s and trait default methods
  travel the same way ([`xa-trxu-plan-xu`](../src/comp/xa_comp_traits_xu.aln#L300)): a unit publishes one
  `__xa_pimpl_meta` record per parameterized impl (its expanded `__xat_bimpl_` method templates, targets,
  impl variables with their constraints, owning module, link and free lists) and one `__xa_tdef_meta` record
  per default method (a constrained generic `__xat_tdef_<trait>_<method>` over the trait's own parameters,
  which Pass A synthesizes and the declaring unit never compiles). A sibling's Pass B instantiates an
  imported parameterized impl at its own types, unit-local structs included
  ([`xa-trxu-seed-b`](../src/comp/xa_comp_traits_xu.aln#L370)), and an impl in a sibling unit that omits a
  defaulted method inherits it through a forwarding helper
  ([`xa-trxu-inherit-x`](../src/comp/xa_comp_traits_xu.aln#L324)), for single-parameter and `meta2` traits
  alike; every instance is type-, uniqueness- and capability-checked like the caller's own code.
  A template that cannot be published yields a `__xa_pimpl_none` / `__xa_tdef_none` refusal whose reason the
  sibling's diagnostic names. The compiler
  ([`xa-trxu-valid-meta-p`](../src/comp/xa_comp_traits_xu.aln#L571)) and the linker
  ([`xal-xu-valid-p`](../tools/link/xa_xao_xu.aln#L186)) validate every record, and the linker also checks
  each transport against its own unit's impl record and runs the manifest-wide overlap pass over concrete
  and parameterized impls ([`xal-xu-coherence`](../tools/link/xa_xao_xu.aln#L438)). Members of a self- or
  mutually recursive group of generated functions record one group identity
  ([`xa-trxu-gid-ctx`](../src/comp/xa_comp_traits_xu.aln#L776)), so two units' groups fold only when every
  member agrees. Two limits remain: a caller annotates a value whose type comes from a sibling's generic
  struct or function (`((b (Box i64)) (bx 5))`), and a unit that itself declares a Wave-T15 trait does not
  import a sibling's parameterized impl of that same trait (declare the impl in the trait's unit or in the
  caller).
- **Separately compiled generics fail closed on claiming instantiations**: the generic checker re-checks a
  generic body whenever a call binds a type parameter that can carry a value back to the caller to a type
  making a definite effect claim (`(Router !pure)`, a strict `(fn ... !pure)`, or a struct whose fields
  claim one), so a body casting an unknown value into that parameter is refused. A generic imported through
  `XIF1` from a separately compiled `.xao` unit has no body in the importing unit, so such an instantiation
  is a compile error (`generic <name> is defined in a separately compiled unit ...`) rather than an
  unchecked cast; parameters met only in argument positions, and every non-claiming instantiation, are
  unaffected. Whole-program builds re-check normally, and `alien --file --xao-cache` (which compiles
  imported modules as separate units) automatically falls back to a bundled whole-program build when a
  claiming cross-unit generic instantiation is encountered.
- **`!dyn` dynamic calls bypass parameter effect contracts**: a `!dyn` function may dynamically call a 0-capability function that trusts a `(Router !pure)` parameter on an `(Router !io)` it received as `any`. The effect is attributed to the `!dyn` caller, which could call the handler directly, and no value with a forged static type escapes it (see [Effect Erasure & the `!dyn` Trust Boundary](verification-and-security.md#effect-erasure--the-dyn-trust-boundary)).
- **A local or user-defined `map` does not shadow the `(map k v ...)` constructor in compiled code**: the macro rewriter expands an even-argument `(map ...)` call into the HAMT constructor before name resolution, so `(let ((map f)) (map 1 2))` or a top-level `(def map ...)` builds a map in native code while `alien-eval` calls the binding. First-class uses (`(funcall map ...)`, `(apply map ...)`, passing `map`) agree on every backend.

- **AArch64 no-heap-regs keeps `x26`/`x27` pinned**: on AArch64 the NHR analysis ([`src/be/a64/xa_be_a64_peep.aln`](../src/be/a64/xa_be_a64_peep.aln)) only turns direct calls to NHR functions into non-safepoints, so their callers drop counted GC frames. Unlike the x86-64 `r12`/`r13` unlock, `hp`/`hl` stay reserved because the AArch64 catch path restores neither register ([AIR Section 11](air.md#11-backend-kits)).
- **AlienLive live-ns brokers are split across two modules**: [`mvc.stream`](../lib/mvc/stream.aln) keeps
  the broker, its shared types and lane messages, the enablement purge and `stream-op->sse-bytes-ex`, while
  [`mvc.stream_live`](../lib/mvc/stream_live.aln) (which imports `mvc.stream`, so `mvc.stream` cannot
  re-export it) owns the live lane actor and the live-ns client API (`stream-broker-enable-live-ns!`,
  `stream-broker-opts-live-default`, `stream-grant-mint-live`, `stream-publish-live` and the record calls).
  `stream-broker-enable-live-ns!` carries the effect row `!io !actors !fs-ro !try` because it reads
  `ALIEN_ACR_MAX_MBOX` once from `/proc/self/environ`, matching the name only at a NUL-delimited entry start
  (first entry wins) and failing closed when the value is malformed or the file is unreadable.
- **Wave 8 Track D auth flows are split across six modules**: the pure cores
  [`mvc.auth_cbor`](../lib/mvc/auth_cbor.aln), [`mvc.auth_core`](../lib/mvc/auth_core.aln) (key schedule,
  envelope, WebAuthn, assurance table), [`mvc.auth_mfa_core`](../lib/mvc/auth_mfa_core.aln) (TOTP, lockout,
  recovery codes, table layouts and the batch planner) and [`mvc.auth_oidc`](../lib/mvc/auth_oidc.aln) all
  compile under `--caps none --strict-types` and `--target wasm32`; the ACR shells
  [`mvc.auth_session`](../lib/mvc/auth_session.aln) (the state machine seam of design section 9.1: reads,
  challenges, rotation, revocation, the privilege-change barrier, the maintenance and JWKS actors) and
  [`mvc.auth_flows`](../lib/mvc/auth_flows.aln) (configuration, macros, routes and helpers) do the I/O.
  The `on-revoke` and app account hooks are actor pids speaking plain-data protocols, not closures: storing
  an effectful closure in a configuration struct needs `!dyn`, which no auth path may use. Every write is
  planned purely (`mf/Plan`) and mapped one to one onto `RepoWriteOp`s, and every counter shard is written
  once per batch with its net delta.
- **Resilient outbound HTTP/1.1+TLS client split**: [`web.client_core`](../lib/web/client_core.aln) (pure,
  wasm32) owns config/request validation, the single cross-origin redirect state machine, idempotent retry
  classification, IPv4-mapped IPv6 normalization, exact-integer circuit breakers, and the pure gate
  accounting state machine (reservations, 256-entry early-cancel tombstones, per-scope physical keys, fenced
  leases, 2-entry completed rings, and pinned wedged-worker retirement entries).
  [`web.client`](../lib/web/client.aln) (`--acr`) layers one gate actor and a fixed `K`-worker pool (zero
  `monitor` calls, liveness via `__acr_rt_pid_alive`) over `acr_http_pool/http-pool-request-pinned-ex`.
- **The AlienMVC admin console is split into a pure core and an ACR shell**:
  [`mvc.admin_core`](../lib/mvc/admin_core.aln) (`--caps none --strict-types`, `--target wasm32`) validates
  the `defadmin` registry, projects rows to allowlisted non-secret cells, filters submitted fields, and
  plans each write as pure data (`AdminPin`, `AdminOp`) in the fixed 403, 404, 405, 428, 400, 412, no-op
  order, with the step-up `OpAssertNotExpired` checks first in `ops`. [`mvc.admin`](../lib/mvc/admin.aln)
  (`--acr`) holds the `defadmin` macro, which expands into a single-dependency `defcontroller`, maps plans
  one-to-one onto `RowPrecondition` and `RepoWriteOp`, and runs them with `repo-write-batch-pinned`.
  The planner passes no closures across modules: page reads and projections are the `ReadKind` data type,
  and the typed `:edit`-only changeset runs between `admin-plan-check` and `admin-plan-finish`.
  The registry is rebuilt purely from `defschema` metadata on each request, and `<Name>-boot-check` compares
  it with the live `repo-table-info` schemas once at boot.
- **AlienLive is four modules over the live lane**: the pure [`mvc.live_core`](../lib/mvc/live_core.aln)
  (grammar, trees, schema, channels, the two browser assets) and [`mvc.live_diff`](../lib/mvc/live_diff.aln)
  (keyed diff) compile under `--caps none --strict-types` and `--target wasm32`;
  [`mvc.live_registry`](../lib/mvc/live_registry.aln) holds the registry core and its two ingress lanes, and
  [`mvc.live`](../lib/mvc/live.aln) the session actor, the generated controller bodies, `deflive`, the
  `BootCell` and the H1 boot. Three shapes follow from the checkers rather than taste: `LiveSpec` carries
  only pure callbacks and the effectful `:commit` travels beside it as a function argument (storing an
  effectful closure in a struct is an escape); `live-revoke-hook` is the hook body taking the registry, not
  a returned closure; and `:handle`, `:size`, `:render` and `:commit` all run inside `xa-try` in the generic
  session (a raise answers `500` and the session retires: queued calls `404`, record tombstoned, `LrGone`),
  where `:size` and `:render` are first probed inside the try and the pure `:render` is re-run outside it to
  build the snapshot, because a `SafeHtml`-carrying value never leaves an `xa-try` result under
  `--strict-types`. Session lane calls are synchronous with absolute deadlines, so one call is in flight by
  construction; a lost answer is recovered by at most two `LsLaneProbe`s (one re-arm after 2 s, never
  bypassed by a render or grant, which otherwise waits for the late acknowledgement until its own deadline),
  and a late `StreamLivePubAck`, `LiveLaneAck` or `StreamLiveMintAck` is applied when it arrives.
  The `(:live "/seg" Name)` path is one literal segment so a mount derives `<scope>/_live/<mount>` from its
  own request path, and the browser applier is split into `alien_live.js` (`<= 4,096` bytes) and
  `alien_live_ev.js` (`<= 2,048` bytes) by the size rule of the Wave 8 design.
- **Futures in actor messages**: local `send`/`spawn` accept futures (bare or nested); remote TCP messages reject them with `Unserializable message value`.
- **Pointer identity & handle ordering**: `eq` on bignums, strings, floats, and other heap values is implementation-defined (use `equal`); [`map-keys`](api-reference.md#persistent-32-way-hamt-maps-map) relative order among closures (`#<fn>`), futures (`#<future>`), or distinct `NaN` keys is unspecified (every other key kind, including `f64-vec`, `f32-vec`, `i32-vec`, and `u8-vec`, has a strict total order; see [Language Guide](language-guide.md#canonical-map-keys-order)).

### Test-Coverage Gaps

- AIR lowering, instruction selection, and register allocation are machine-checked (the AIR verifier, `alien-ir-verify`, the post-RA checker) and differentially tested on both targets, but not formally proved in Lean; the Lean suites model source semantics, optimizer laws, and selected runtime/security invariants.
- **`alien-ir-verify` value-kind model**: closed: header-untag laundering of words that never hold an Alien
  value (R2-03: frame header and caller-frame words, unframed unaligned or return-address-overlapping
  `[rsp+off]` loads, loads through `rbp`/`rsp`-derived pointer copies via
  `mov`/`lea`/`add`/`sub`/`cmovcc`/`lea-sib`/bitwise ops tracked in `fp-map`, never-written frame slots
  outside running-count frames, non-value or unaligned thread-context words, and loaded heap-object header
  words are now raw in the AIR MIR checker, so they can neither be untagged into a "tagged" header size nor
  rooted), immediate-multiplier `imul` soundness (`any * odd_imm` is raw; 64-bit BigInt immediates handled
  via `mod`), the decoded-fixnum `imul` idiom through register copies (a `sar r, 3` of a tagged or any word
  not known to be a non-fixnum marks `r` decoded in `aux` bits 48..59 for `rax..r11`, a `mov` copies the
  mark and any other write clears it, and a decoded word times such a word is tagged: the trust of the
  adjacent `sar d, 3; imul d, s` idiom, no longer broken when the allocator copies the untagged factor into
  the product's register before a GC call), per-table `.data` jump-table verification in `xa-air-mir-dump`
  (with conservative all-arms fallback when metadata is absent), and conditional tail `jcc` R3 checking.
  Precision without new trust: a fixnum guard (or a 64-bit `test r, r`/`cmp r, 0` zero-equality branch on
  its `ZF=1` edge, or `and r, imm; je`/`jne` on its `ZF=1` edge, which proves only the `and`'s own result
  `r == 0` and none of its copies) retags the registers it proves (never `rsp`/`rbp`, unborrowed
  `r12`/`r13`, or frame- and allocation-derived copies, in both `vk` and `aux.fx`); a tagged proven fixnum
  survives an 8-byte frame spill (`'fx` slots, met only with `'fx`), and a guard on a fresh reload proves a
  slot that held a tagged value; a must pre-pass (meet = intersection, identity at address-taken blocks)
  carries register copies and `sete` fixnum-test flags across joins into guard edges; same-block `lea`-rip
  provenance survives independent instructions before a static tag; the Rule P1 worklist budget scales with
  the block count and the number of `ptr` names; and a macro-only dump (empty AIR modules, no MIR) passes;
  R2-03 address provenance (frame/TC/code-label/alloc/untag plus packed slot-13 `cd` bits `21..36` `adr`,
  kept outside `fpm` so empty-`fpm` fast paths survive, respecting Wave-10 borrowed `r12`/`r13` via `fpm`
  keys 38/39 while seeding `cd.adr` on save and marking `'adr` on save-slot reload so unsaved,
  pre-overwrite, one-arm, and restored `r12`/`r13` stay tracked as addresses, with borrowed `r12` `lea`
  treated as an ordinary GPR; sticky per-function channel taints in `cd` bits `53..55` (`k57..59`) for
  XMM/YMM `movq`/`cvtsi2sd`/`cvttsd2si`/`pmovmskb`/`vpmovmskb`/multi-lane loads/spills, `xpc_*` profiling
  counters, and writable TC words `gs:[216..232)`/`gs:[328..336)` direct or through `'tcb` including lock
  RMW and XMM loads/stores, and `'adr` spill slots preserving `'adr` across partial overwrites,
  unaligned/partial address stores, lock RMW `xchg`/`xadd`/`cmpxchg`, and frame-slot reuse via `pop` or
  `add`/`sub rsp`, plus marking non-running-count `'uninit` reloads/pops in `cd.adr` so frame teardown and
  re-entry reloads stay raw; cleared on `rax` at catch-handler entry while refusing `cd.adr` catch-return
  delivery) also blocks address re-tagging via `shl`, `ror`, `imul`, `lea-sib` scale 3, `and -8`/`and-rr`,
  `sub`/`neg`, or `push`/`pop` of `r12`; separately, the known non-nil non-fixnum pointer mask (`cd` bits
  `37..52` `ptr60`, paired with `'nfx` vs `'nfx-nil` stack slots) keeps direct tag-clearing
  `and-ri`/`and-rr` masks on known non-nil pointers raw (and taints `k57..59` if moved through XMM, `xpc_*`,
  or writable TC channels) while letting `nil & mask` stay fixnum 0 (it does not propagate through general
  arithmetic or lock RMW, nor block `shl`/`imul`/`lea-sib` on tagged pointers); in a function that tracks
  it, a signed `cmp r, imm32; jcc` edge that excludes `7` (`xav-nonnil-guard-edge`:
  `e`/`ne`/`l`/`le`/`g`/`ge`, never unsigned conditions or `cmp r, r`) clears a nil-only `nfx` (`ptr60(r)`
  clear, so every source of `r` was `nil`), never on an R2-03 address-provenance register; in closed,
  heap-free freestanding `[x64-alien-s MIR]` dumps (zero AIR modules, not linked `--image`, zero GC
  roots/frames, zero TC accesses, zero tagged static objects, and zero non-trap runtime or cross-unit
  transfers, gated by [`xav-amir-raw-alien-s-dump-p`](../tools/ir_verify/xa_ir_verify_r2_03.aln)), raw
  integer `sub`/`add`/`lea` by `-1`/`-2`/`-5` suppresses only `aux.untag` while keeping all non-heap R2-03
  provenance checks (`r12`/`r13`, frame, code-label, and return-address) active. Open: a load through a heap
  field address or a reload of a running-count frame slot left unscanned across a GC call stays "any" rather
  than raw (non-value or unaligned thread-context and catch-record loads, direct or through `'tcb`/catch
  pointers and atomic RMW, load raw); the running-count-frame teardown/re-entry variant, XMM reloads of
  never-written or torn-down frame words, and never-written slots below the `-408` `'uninit` floor stay open
  for the same address-to-fixnum class; the R2-03 channel taints (`cd` bits `53..55` for XMM, `xpc_*`, and
  writable TC words `gs:[216..232)`/`gs:[328..336)`) are per-function (a callee's or an earlier function's
  store into those channels is not seen at function entry or after a call); and `ret` does not check `rax`
  for a raw word although callers treat a non-`$f64` user function's result as tagged (a raw-result rule
  needs the callee's result kinds: `-O2` return splitting returns raw words by design,
  `__ipa_ret_N ... -> (i64 i64)`, and the checker cannot prove the fixnum results of some `i32-vec` folds,
  together 28 of the 9,040 corpus dumps).
- **`alien-ir-verify` frame-address provenance**: closed: a frame address (`rsp`, `rbp` and every register
  derived from them) keeps its provenance through copies, `lea` and immediate arithmetic, `lock cmpxchg`
  (preserving `rax` rawness and provenance when it may remain unchanged), joins and every other ALU op
  (`xor`/`sub`/`or`/`and`/`adc`/`sbb` on either operand, `imul`, shifts, partial moves, and the
  destination-preserving `setcc`, which writes only the low byte, and `bsf`/`bsr`, which keep the
  destination for a zero source, unless an adjacent `movzx` of the `setcc` byte or `cmove` after `bsf`/`bsr`
  overwrites the old value: the result is a frame address of unknown offset); every frame check (stack
  bounds, the `[rbp-8..+inf)` header and return address, saved callee-saved slots, R2 float writes into GC
  slots, running-count header stores, slot reads, and uncounted GC-slot address checks across `lea`, `add`,
  `sub`, `mov`, `cmovcc`, and GC calls) resolves the access base through it; an indexed store with a
  frame-derived base or index and a store at an unknown frame offset are rejected; a frame address never
  leaves the register file (stores of any width, including `gs:`, rip-relative, indexed and atomic ones,
  `push`, GPR-to-XMM moves, `rep movs`, syscall arguments) except for the prologue `push rbp`, the
  `h.catch.enter` save of exactly `rbp` and `rsp` into the free catch record (an exact `'cslot`, see the
  thread-context bullet below), and the multi-value marker `gs:[224]` set to the caller's post-return `rsp`;
  and every thread-context load outside the plain-data allowlist of the thread-context bullet below (among
  them `gs:[224]`, the xa-try / Tier-1 sandbox unwind record `gs:[344..400)` from which `rt_sb_longjmp`
  restores `rbp`, `rsp`, `rbx`, `r14` and `r15`, the arena stack `gs:[63424..65472)` where `rt_arena_enter`
  saves the caller's `rbp`, both catch-record stacks, the ACR stack words, bytes past the 128 KiB block, and
  any load through a TC pointer other than the exact TC base) yields a `'raw` frame address. A catch handler
  is entered from every throw point inside its record (each call, each call or jump to a trap label, the
  inline catch-ret tail) in the state there, joined with the state where its address was materialized (so a
  label no record names is verified too): `rbx`, `r14` and `r15` as the thrower left them (the unwind
  restores only `rbp` and `rsp`) reach it raw, dirty (restored before `ret`) and as frame and TC pointers of
  unknown offset, as do `r9` and `r10` (the popped record and its prev link) and every caller-saved register
  that held a frame or TC pointer before a throwing call, and a throw from above the record's saved `rsp`,
  whose frame the call's return address or a callee frame would overwrite, is rejected. A load that may read
  a saved frame link yields a `'raw` frame address and such an XMM load is rejected: the saved `rbp` while
  it is saved, any word of the caller's frame above the return address (its saved `rbp`, and under a runtime
  caller any stack address), and any word read through a frame address of unknown offset or with a frame SIB
  base or index, so no function can write its caller's frame or return address through the saved `rbp` of
  its own frame record (R141, `xav-amir-link-load-p`). Open (the provenance is intra-procedural): a frame
  address read back from stack bytes the function never wrote (stale bytes a callee left below `rsp`, such
  as a returned callee's saved `rbp`, which is this function's own `rbp`, read after the function lowers
  `rsp` again with `sub rsp` and a load or `pop`, and never-written local slots; closing this needs
  must-initialized slot tracking), one handed across a call or return in a register (argument and
  callee-saved registers can bring a caller's frame address, such as a staged argument array, and a callee
  can leave `rsp + 8`, the caller's stack top, in a scratch register), and information carried only by flags
  or branches.
- **`alien-ir-verify` thread-context provenance**: closed: a pointer into the thread-context (TC) block
  keeps an exact offset from its base (the TC base `gs:[0]`, the innermost catch record `gs:[208]`, the free
  catch-record slot `'cslot`, which is `gs:[208] + 32` only on the non-zero edge of a `gs:[208]` test (on an
  empty chain it is the NULL-page address `0x20`) and `gs:[0] + 8704` only on its zero edge, or the previous
  record `[ctop+0]`) through copies, `lea`, immediate `add`/`sub`, `cmovcc` and joins, the same way frame
  addresses do. Every other ALU result, a join with an untracked or different value, an indexed `lea`, and a
  TC load outside an allowlist of plain-data words give a TC pointer of unknown offset. The allowlist holds
  the nursery start and size `gs:[16]`/`gs:[32]`, extra-argc `gs:[200]`, mv-count `gs:[216]`, mv-roots
  `gs:[232..264)`, the sandbox mode and fuel `gs:[320..336)`, extra-args `gs:[512..8704)`, the root stash
  `gs:[65480]`, the arena depth `gs:[65496]`, the reader cache `gs:[69744..69800)` and the FFI heap pointer
  and limit `gs:[70016..70032)`; besides the self-pointer `gs:[0]` and the catch chain `gs:[208]`, which
  give exact pointers, every other load of the 128 KiB block or past it (direct `gs:`, through the TC base
  or any TC pointer, XMM, partial or unaligned) gives a frame and TC pointer of unknown offset (and, outside
  the words that never hold a code address, a local code label: see the local-code-label bullet), so no
  private word (the catch-record and arena stacks, the sandbox state and unwind record, the GC heap words,
  the ACR actor, saved-try, stack-base, TC free-list and dirty-I/O words, the JIT root range, the FFI host
  TC) can serve as an address or be published, and neither FSGSBASE instruction is admitted (`rdgsbase`
  would hand out the TC base without provenance and `wrgsbase` would swap the whole thread context;
  only the runtime runs them). A store through a TC pointer is checked at its exact offset and fails closed
  when the offset is unknown, and direct `gs:` stores are checked the same way: unprivileged code may write
  only extra-argc `gs:[200]` (an immediate count in 0..1024, since every collection scans
  `gs:[512 .. 512 + 8*count)` as roots), mv-count and mv-marker `gs:[216..232)` (forgetting the multi-value
  proofs, through the TC base too), mv-roots `gs:[232..264)`, the sandbox fuel `gs:[328]` (only through the
  compiler fuel tick, see the closure-CFI bullet), extra-args `gs:[512..8704)` (mv-roots and extra-args,
  which every collection scans as roots, only as aligned qwords of values) and, as direct stores of exactly
  `r12`/`r13`, the FFI heap pointer and limit `gs:[70016]`/`gs:[70024]`; never `gs:[0]`, `gs:[208]` (but for
  the rules below), the GC heap words, the sandbox state and unwind record `gs:[320..512)`, the capability
  mask, the stack limits, either catch-record stack, an active record or bytes outside the 128 KiB block.
  The free record takes only the four `h.catch.enter` fields (the exact catch chain top as prev link, `rbp`,
  `rsp`, and as handler a local code label that a rip-relative `lea` materialized in the same block), and
  only once the free slot is proven inside the catch-record stack (the chain is empty, or the depth check
  `cmp slot, tcb + 63392` then `jae` passed). Every call, syscall or `gs:[208]` write turns pointers
  relative to the old chain top (`'ctop`, `'cslot`, `'cprev`) into TC pointers of unknown offset, ends the
  emptiness and bounds proofs and forgets which fields of the free record were written. An indexed store
  with a TC base or index is rejected, and a TC pointer never leaves the register file (stores of any width,
  `push`, GPR-to-XMM moves, XMM loads of TC pointer words, `rep movs`, syscall arguments) except for the
  record's prev link and a catch record installed as `gs:[208]`; `gs:[208]` takes only an exact `'cprev`
  (popping the innermost record the function installed) or an exact `'cslot` whose four fields were all
  written since `gs:[208]` last changed and whose saved `rsp` is the `rsp` at its handler's rip-relative
  `lea` (pushing it), never 0 or another immediate. The records a function installs form a catch stack that
  must agree at every join and be empty at every `ret` and tail jump, so every verified function leaves
  `gs:[208]` as it found it and a handler is entered only from the throw points inside its own record (see
  the frame-address bullet). A catch-return may not deliver a frame or TC pointer, a code label or a raw
  word in `rdi` (which becomes the handler's `rax`) or in `rdx`/`rcx`/`r8` when the value count makes them
  live, at the inline catch-ret tail (whose `r9` proof clears on every `gs:[208]` write and `syscall`), its
  arena-unwind block (accepted only when its sole fallthrough successor is an immediate catch-ret tail), and
  every call or jump to `rt_unwind_return` (no trap/unwind/internal-trampoline or non-local dot-label
  address may be materialized via `lea`-rip or named by a quad-label data word, and indirect transfers to
  code labels are restricted as the local-code-label bullet below describes); running-count GC calls,
  `add rsp`, `pop`, and catch unwinds all enforce `rsp <= -8*(nhi+2)` against maximum `nhi`; a proven
  multi-value clamp gives its register only the fallback's provenance. Open (intra-procedural, as for frame
  addresses): a TC pointer handed across a call or return in a register, or read back from memory other than
  the TC words above, is untracked.
- **`alien-ir-verify` local code labels**: closed for every label source a function's own code exposes in a
  register. A register holds a local code label (fpm key 36) after a rip-relative `lea` or `mov` of a
  non-entry local label, of an `xjtbl_*` jump table or of a `.Lctbl_*` case table (which AIR MIR never
  emits); after a rip-relative `lea` of a static data object (`xstr_*`, `xbx_*`, `xclo_*`, `xclo:*`,
  `rt_clo_*`, but the code routines `rt_clo_name` and `rt_clo_name_in_table`) until the static-object tag
  the backend adds right after it makes an ordinary value, so a data object's raw address is never called,
  jumped to, stored or handed to a trampoline; after any GPR load (plain, partial or indexed) of a
  thread-context word that may hold a code address: a byte outside `[0..24)` of a catch record (its handler
  word, and the neighbouring records of the contiguous catch-record stack, so `[cslot-8]` is `[ctop+24]` and
  `[ctop-8]` the previous record's handler), any word outside the code-free allowlist (the plain-data words
  of the TC bullet above plus `gs:[0]`, `gs:[208]`, the multi-value marker `gs:[224]` and the stack limit
  `gs:[504]`, so the xa-try / sandbox unwind rip `gs:[360]` that holds `rt_try_catch` or `rt_sb_catch` and
  the actor catch hook `gs:[63392]` are code), and a TC pointer of unknown offset; after any load through
  such a register; as `r11` on entry to a catch handler (both unwind paths jump through it); as `rcx` after
  a `syscall` (the kernel's return address); as any copy or ALU result of such a register; and as any
  computation from an exact label address other than a copy. An exact label address (fpm key 37) is the raw
  address a rip-relative `lea` gives of any other label it may take (a function entry, or `rt_b_apply` /
  `rt_b_funcall`, which a ret-guarded `tailcall.rt` hands `rt_tail_guard`): `mov`, `cmovcc` and
  `lea r, [s+0]` keep it, as does `lock cmpxchg` for `rax` (left unchanged when the memory word equals it);
  it may be called, jumped to and stored to memory other than the frame, the thread context and a global (a
  closure's code word), but it may not be pushed, stored to a frame slot, a thread-context word or a global,
  moved to an XMM register, read or written through (no load, store, indexed access, XMM access or
  `rep movs` source or destination, so no code byte is a user load or store target) or passed to a `syscall`
  (whose result the kernel may set to it), and every other computation from it (an added or subtracted
  immediate, a displacement, register ALU, shifts, `lea`-sib, and `rep movs`, which leaves `rsi + n*rcx` and
  `rdi + n*rcx` behind, the address itself with `rcx = 0` and no memory touched, so a marked `rcx`, `rsi` or
  `rdi` marks all three) gives a local code label instead, so `entry + offset` never reaches an indirect
  transfer. A rip-relative `lea` takes the address only of a label of the current function, a function entry
  (of the dump, or another unit's externally callable `xav-env-ext-call-p` entry: `xfn:*`, `<pfx>xfn:*`, or
  non-lambda `<pfx>xfn_*`), a jump table, a static data object or the two dispatchers above, never another
  runtime routine or data word (`rt_sa_main_tc`, `rt_val_t`, `rt_has_fsgsbase`, `rt_b_cons`, ...), a value
  slot or counter (`xsym_*`, `xq_*`, `xpc_*`), a runtime-reserved namespace (`acr_*`, `xa_*`, `m4b_*`, `_*`,
  dot-labels) or a numeric label the function does not define, and no direct call or jump targets a runtime
  data word (the data tables `rt_d_*`, the static closures `rt_clo_*` and `rt_acr_clo_*`, `rt_val_t`,
  `rt_val_empty_str`, the flags `rt_has_*`, the main-thread saves `rt_sa_*`, `rt_opt_*` and the runtime
  globals the JIT symbol table exports). Each of these label classes is read from the namespace that starts
  the label, bare or right behind one XAO object prefix (`std_`, `o<hash>_`, `o<hash>_<idx>_`), never from a
  namespace spelled inside a user function name or a C export: `xclo:foo_xfn_1` is the static closure of a
  function named `foo_xfn_1`, `xfn:foo_xsym_1` and `alien_xq_1` are code, and `std_xjtbl_1` is another
  unit's jump table (a local code label), through which no dump dispatches, since a dump lists only its own
  bare `xjtbl_*` tables. A call keeps every mark but `rax`, the return value, since a callee need not
  overwrite a scratch register (`rt_tail_guard_chk` returns `rax` unchanged, so that mark survives too), and
  a CFG join keeps a mark that either side carries. A marked register is always a raw word: no fixnum guard
  proves it a value and no GC root slot, callee-saved root or header untag may take it. `mov`-rip reads only
  a tagged value slot (the `t` and empty-string singletons and the interned symbol, bigint and
  quoted-constant slots `xsym_*`, `xbig_*`, `xq_*`) or a raw word (the feature flags `rt_has_avx2_fma` and
  `rt_has_fsgsbase` and the profiling counters `xpc_*`), never runtime code, a code label of the dump, a
  static object header or another runtime global (so neither `_start` nor `rt_sa_main_tc` loads as a value),
  and `mov` to rip writes only a profiling counter. A local code label may not reach `call r`/`jmp r`, a
  direct transfer to `rt_tail_guard` (which jumps or calls through `r11`) or to `rt_clone_thread`,
  `rt_jit_invoke_tramp`, `rt_pal_spawn_thread`, every `rt_pal_thread_spawn*` routine (`rt_pal_thread_spawn`,
  `rt_pal_thread_spawn_tc`, `rt_pal_thread_spawn_tc_opts`, `rt_pal_thread_spawn_tc_lib`) or `rt_alloc_clo`
  (which run the entry passed in `rdi`, or keep it as the code pointer `rt_call_clo` jumps to), memory (any
  store, `push` or GPR-to-XMM move, except the handler into `[cslot+24]`), a catch-return delivery, or serve
  as a store address, a `rep movs` pointer or a `syscall` argument. The only exemption is a recognized
  jump-table dispatch, `lea` rip of an `xjtbl_*` table, a 4-operand indexed load of the target and `jmp`
  through it with no call, `call r`, `syscall`, `rep movs` or other write of the target register in between,
  whose targets come from the function's verified table metadata; every other `jmp r` is an indirect tail
  jump with all R3 checks. An XMM load of a handler word or through such a register is rejected outright, as
  are a rip-relative reference to another function's internal label, a quad-label data word naming any
  non-entry code label or a label `lea`-rip may not materialize (trap, unwind and internal runtime labels,
  which also include the actor catch hooks, the thread starts and every thread, worker and pool-job entry
  `rt_*_entry`, `rt_*_main`, `rt_*_job`, every OS-thread or collector loop `rt_*_loop` and ACR worker
  routine `rt_*_worker`, the ACR green-thread switch `rt_acr_ctx_*`, every `--lib` routine `rt_lib_*` (they
  switch the GS base), the ACR thread-context and descriptor lifecycle that wipes, frees, parks or finishes
  the context it is handed (`rt_acr_clear_tc`, `rt_acr_clear_desc`, `rt_acr_scrub_*`, `rt_acr_tc_*`,
  `rt_acr_desc_*`, `rt_acr_init_tc`, `rt_acr_park_*`, `rt_acr_reactor_wait_park`, `rt_acr_actor_finish`,
  `rt_acr_finish_handoff`, `rt_acr_sys_mremap`, `rt_acr_madvise`), the Tier-1 JIT installers
  (`rt_w2s_jit_*`, `rt_w2s_install_jit`, `rt_w2s_unpack_chunks`, `rt_w2s_cleanup_jit_chain`),
  `rt_m4b_ur_arena_r15`, the thread-context setup `rt_init_main_tc`, `rt_init_main_stk` and
  `rt_pal_init_fsgsbase` and every dotted runtime sublabel, none of which a direct call or jump may target
  either; the trampolines above; the M4b trampoline code only the runtime enters: `_start`, `m4b_*`,
  `xa_init_program`, `xa_qs_*`; and the C-ABI entries `main` and `alien_*`), a data pseudo-op reached by
  control flow, a function whose first label is not its own name, any label defined twice in a dump (in one
  function, in two, as another function's entry, as a code label named like a metadata jump table, or as a
  table two functions claim) and any label defined in a namespace the runtime defines labels in (`rt_*`,
  `_start` and every `_` name, `xa_*`, `m4b_*`, `acr_*` and the trampoline, C `main`, JIT veneer and
  switch-lowering dot-labels `.Lm4b_*`, `.Lrt_*`, `.Lxa_*`, `.Lx64_*`, `.Ljit_*`, `.Lswd_*`, `.Lswdr_*`,
  `.Lctbl_*`) or outside the user code namespaces (function entries `xfn_*`/`xfn:*` bare or object-prefixed
  as a function's first label only, jump-table arms and defaults `xjta_*`/`xjtd_*`, numeric block labels and
  other local `.L*` labels), so no dump defines `main`, an `alien_*` export or a `.data` object (`xstr_*`,
  `xclo_*`, `xjtbl_*`, `xsym_*`, ...) in `.text`: the direct ELF assembler keeps one label table for the
  whole program and a later definition overwrites an earlier one. The entry block is never a catch handler,
  so a `lea`-rip of the function's own entry (a guarded self tail call) adds no handler edge.
  Open (intra-procedural, as for frame and TC provenance): a code address handed across a call or return in
  a register (a callee can call a label its caller left in an argument or scratch register, and `rax` after
  a call is trusted to be the callee's result), one that never was a label (a return address read from the
  stack, an absolute immediate, bytes read through an untracked pointer, including a label address stored to
  memory outside the frame, a heap object or a global, and modified or reloaded there), arithmetic on a
  tagged static object (an ordinary value once tagged), a value rebuilt from the flags a comparison or test
  of a marked register sets (`setcc` and conditional branches carry no mark, as for frame and TC
  provenance), and what a `syscall` does beyond its pointer arguments (its number and result are not
  tracked) are outside this check.
- **`alien-ir-verify` closure CFI and sandbox fuel integrity
  ([`tools/ir_verify/xa_irv_mir_policy.aln`](../tools/ir_verify/xa_irv_mir_policy.aln) Section 9d,
  `tools/ir_verify/xa_irv_a64.aln`)**: closed (W7-4): on x86-64 every `call-r`/`jmp-r` outside a verified
  jump-table dispatch and every `rt_tail_guard` target must be the code word `[c+4]` of a closure `c` that
  passed the compiler's inline tag-4 guard while not forged, with that very closure as the environment `r10`
  (W8-1: the code word's closure must be bit-identical to `r10`, tracked through `r10` copies, `cmov` and
  joins in state slot 17, so the code word of one guarded closure can no longer run with another guarded
  closure as its environment; AArch64 `blr`/`br`/`rt_tail_guard` likewise against `x9`, state slot 30), or
  the exact `lea-rip` address of a user function entry; the closure dispatchers (`rt_call_clo*` in `rdi`,
  `rt_b_funcall`/`rt_b_apply` in `argv[0]`) and the closure arguments of `rt_b_xa_try`, `rt_b_map_fold`,
  `rt_b_spawn`, `rt_b_pmap`, `rt_b_pmap_vec`, `rt_b_pfold`, `rt_b_future` and their `rt_acr_*` forms take
  only unforged closures, and `rt_alloc_clo` only a function entry. A forged word (a constant with tag 4, an
  ALU result that is no proven fixnum, a label address, a partial or XMM load, a word read through a
  static-data or absolute address, an inline tag-4 object) is tracked through frame slots, push/pop,
  thread-context words, XMM registers, `cmov` and joins (state slots 14..17), and a guard on a block-local
  constant that can never match prunes its edge. A function whose inter-procedural live-on-entry mask holds
  `r10` (AArch64: an `x9` liveness summary; an entry-block save of `x9` to an unaliased frame slot restored
  only in epilogue tails, `xav-a64-x9-slot-ok-p`, does not count as an `x9` closure-environment read) reads
  its closure environment there and is entered only through the code word of its own closure (an indirect
  closure transfer whose environment is that very closure). W9-3: a direct call, a direct or conditional
  tail jump, an `rt_tail_guard` or `call-r` transfer to its exact entry address (resolved to its same-block
  `lea-rip` / `adr-lbl`, failing closed when unresolved) and a jump back to its own entry block are refused
  unless the transfer is the reader's own and `r10` (`x9`) is still the unmodified closure it was entered
  with (the EN bit, bit 32 of state slot 17; AArch64 bit 58 of slot 30, a self-entry marker for
  `adr-lbl x10`), so another function's guarded heap closure, a guarded parameter, or a static record
  laundered through a call return or the heap never becomes its environment. A function that reads `r10`
  (`x9`) on entry must have a verified producer of that environment: some function that does not read it
  reaches it through direct transfers or entry addresses, so a root entrypoint, a reader-only cycle of any
  length, a reader reached only from dead code and the named program entry `xfn___air_top_init*` /
  `xa_top_*` / `xfn_xa_top_*` are rejected (W8-1; a lifted lambda body referenced only by other dead lambdas
  is dead code, exempt, and grounds nothing). Externally callable entries (`xfn:*`, `<pfx>xfn:*`, non-lambda
  `<pfx>xfn_*`, and `alien_*`, [`xav-env-ext-entry-p`](../tools/ir_verify/xa_irv_mir_interproc.aln#L1031))
  and bare whole-program top-level functions (non-lambda `xfn_*`,
  [`xav-env-ungrounded`](../tools/ir_verify/xa_irv_mir_interproc.aln#L1122)) may never read `r10` (`x9`) on
  entry even when grounded locally, because another unit can invoke them or materialize their 0-capture
  static closure record without seeing their body, and in whole-program builds the host enters exported
  functions through their 0-capture static closure records (`rt_call_clo`) or directly via
  `export-c`/`--lib` trampolines; dually, in Tier A any cross-unit direct transfer (AArch64
  `b`/`bl`/`bcond`/`cbz`/`cbnz`/`tbz`/`tbnz`) or entry address (AArch64 `adr-lbl`, x86-64
  `lea-rip`/`quad-label`) naming a code label the dump does not define must satisfy
  [`xav-env-ext-call-p`](../tools/ir_verify/xa_irv_mir_interproc.aln#L1042) (never a private
  `xfn_lam_*`/`<pfx>xfn_lam_*`, bare `xfn_*`, `alien_*`, runtime-reserved, or non-namespace label), and
  AArch64 enforces the same user-namespace restrictions on function/local label definitions and `adr-ldr-x`
  targets. A static closure record (W8-7: the compiler's 40-byte `.data` record with no captured slot that
  every lifted lambda and top-level function gets, named after the function it holds: `xclo_lam_t_<k>` /
  `xclo_lam_f<f>_<k>` hold `xfn_lam_<k>`, `xclo_<x>` holds `xfn_<x>`, `xclo:<n>` holds `xfn:<n>`, behind any
  object prefix) never reaches such a reader: materializing (`lea-rip`, `adr-lbl`, `adr-lbl-add`) the record
  of a function that reads `r10` (`x9`) on entry, itself or by forwarding it, is refused, so is any lambda
  (`xclo_lam_*`, `<pfx>xclo_lam_*`) or unprefixed `xclo_*` record (in Tier B any record) whose function the
  dump does not define, and so is a direct, `rt_tail_guard` entry or back-edge transfer into a reader whose
  environment is static-derived (the S mark on x86-64, `sa-m` on AArch64, kept through copies, frame spills
  and `cmov`), since the reader would take its captured values from the words past the record
  ([`xav-sclo-err`](../tools/ir_verify/xa_irv_mir_interproc.aln#L1208)). An `rt_alloc_clo` of a reader
  allocates at least the captured slots its body reads (W9-3): a per-dump forward may-analysis over each
  reader's blocks (`xav-amir-env-extents`, `xav-a64-env-extents`) tracks the registers that may hold the
  entry environment at a known byte offset (copies, `lea` / `add` / `sub` immediates, `cmov` / `csel` joins)
  and takes the last slot any load or store through one touches (slot k is `[env + 36 + 8k]`);
  an indexed or atomic access, an unknown or below-head offset, an environment pointer stored to memory (as
  the stored value even when it is also the base, `mov [r10 + 36], r10`), pushed, passed to the kernel or
  moved into a vector register, or a call result dereferenced after the environment was passed to that call
  (in a register the callee reads: a runtime routine's arguments, a user function's live-on-entry mask, a
  closure call's guarded arity) makes the extent unbounded. The code pointer must then be a same-block
  `lea-rip` (`adr-lbl`) of a function the dump defines (or, in Tier A, another unit's export), `nenv` in
  `rdx` (`x2`) a same-block constant of at least the extent, and the declared arity in `rsi` (`x1`) a
  same-block constant covering every argument register the body reads on entry (its live-on-entry mask;
  AArch64: a new argument-liveness fixed point, `xav-a64-arg-masks`), because a closure call behind an arity
  guard passes only the registers the closure's arity word declares. Static closure records carry the
  compiler's arity like their 0-capture layout (W8-7's trust in `.data`). A `movk` on an AArch64 register
  holding a code-address marker no longer yields an exact constant (W9-3: the 48-bit complement mask of the
  `movk` step dropped the marker's high bits, so `adr-lbl` + `movk` passed a whole code address to
  `sub-ext sp, sp, x` as a 16-byte adjustment). The closure CFI words are computed only in functions with a
  CFI sink (an indirect transfer, a fuel store, a closure-taking runtime call, or a direct transfer, self
  transfers and jumps back to the entry included, into an `r10` reader); every other function keeps the
  fail-closed constants, which no check consults. The sandbox fuel `gs:[328]` (AArch64 `[x28 + 328]`) takes
  only the compiler fuel tick: a load of the current fuel, one subtraction of a positive immediate
  (`sub`/`subs-i`), the store, and directly after it `jl`/`b.lt` to `rt_sandbox_fuel_err` (or its cold
  stub), so guest code can neither reset nor raise its budget nor run it past zero into a signed wraparound.
  Open (the memory-trust boundary, as before): a word stored to the heap and loaded back through a value
  pointer (an environment pointer a callee stores and the reader later reloads from the heap included),
  values passed to or returned by another function or unit, and closure arguments of other runtime routines
  are trusted; the verifier does not require sandbox code to tick at all.
- **`alien-ir-verify` jump-table bounds & `call.rt` policy (`tools/ir_verify/xa_irv_mir_policy.aln`)**:
  closed: `xa-dump-air-mir-extract-jtbls` now emits the full ordered `.data` slot manifest
  `(xjtbl_N slot0 ... slotK-1)` (preserving duplicates so exact `span = len(slots)` is derived directly from
  the table), `alien-ir-verify` fails closed on any `xjtbl_*` dispatch without metadata (no 5-element
  fallback), tracks per-GPR exclusive unsigned upper bounds (`fpm` keys `40..55`) across `mov-ri`, `mov-rr`,
  `and-ri` (`op 31`), `shr-ri` (`op 35`, logical right shift), `movzx-rb` (`op 141`), self-zeroing idioms,
  and adjacent `cmp-ri` + unsigned `jcc` edges (`ae`/`a`/`b`/`be`/`e`; never `test-ri`, `sar-ri`, or signed
  branches; the edge bound also covers a same-block `mov` copy of the compared register when neither
  register changes before the compare, as the x86-64 peephole compares the copy source after forwarding a
  spilled index into `mov rax, r11`), and proves `0 <= unsigned(idx) < span` pre-step at the matched
  `(44 dst base idx)` load. Every user-callable `rt_b_*` helper has its exact SysV GPR arity (no
  `rt_b_f64_*` / `rt_b_f32_*` / `rt_b_i64_vec_*` / `rt_b_i32_vec_*` prefix default and no six-register
  default for the `rt_b_fd_*` / `rt_b_uring_*` helpers or the IEEE-754 bit casts), so a call checks, and a
  live-on-entry summary counts, exactly its argument registers. Direct calls/jumps to `rt_*` enforce an
  explicit Tier A user-callable allowlist (`xav-amir-rt-callable-p`, rejecting `rt_pal_*`, `rt_gc_run`,
  `rt_old_alloc`, `rt_w1s_*`, `rt_w2s_*`, `rt_w2p_*`, `rt_acr_reactor_*`, `rt_acr_slab_*`, `rt_acr_uring_*`,
  `rt_perm_*`, `rt_clone_thread`, `rt_jit_invoke_tramp`, etc.) plus optional Tier B `--strict-unpriv`
  capability-free mode (also rejecting `rt_ffi_*`, `rt_acr_*`, effectful `rt_b_*`, and
  `lea-rip`/`quad-label` of effectful `rt_clo_*` closures), together with intra-procedural argument
  provenance checks across live `rt_*` argument registers, indirect `call-r`/`jmp-r` targets, and counted
  GC-slot window footprint checks for variadic staged-array helpers (`rt_call_clo`, `rt_b_vec`, `rt_b_list`,
  `rt_b_funcall`, etc.). V2 hardening (`tools/ir_verify/xa_irv_mir_interproc.aln`): a module-wide Analysis 1
  pre-pass runs before any dataflow; inter-procedural summaries give every function a conservative
  live-on-entry GPR mask (`fn-amasks`, a least fixed point that fails closed to all GPRs; an entry-block
  save of one of the eight caller-saved GPRs `rcx`/`rdx`/`rsi`/`rdi`/`r8`..`r11`, never `rax`, to an
  unaliased frame slot restored only in epilogue tails in a function with zero `gs:` accesses,
  `xav-amir-isr-slot-ok-p`, does not mark that register live-on-entry, and neither does a spill of one of
  them in any block to an aligned frame slot below every GC slot a collection may scan (the declared GC
  slots and every push-i or running-count header value, so the parked word, which may be any caller's dead,
  frame or thread-context value, is never a root) that nothing else can reach (no `rsp`/`rbp` copy or `lea`,
  `rsp`-based access, other `pop`, `mov rsp, rbp; pop rbp` not followed at once by `ret` or a jump out of
  the function, `add rsp` or negative `sub rsp`) when it is reloaded at least once after the function's only
  frame setup (which no label or local transfer may bypass, so a counted reload never reads the caller's
  frame) and every reload leaves the register dead on all paths, `xav-amir-tsv-save-p` (the RA's temporary
  save around a hoisted value, such as `rcx` in the loop preheader of
  [`lib/sat_gen.aln`](https://github.com/alienlang/alien-sci/blob/main/lib/sat_gen.aln) `shuffle`);
  there a `ret` of a function that may write the multi-value count or marker returns `rdx`/`rcx`/`r8` (any
  direct `gs:` store overlapping `gs:[216..232)` but the clear `gs:[224] = 0`, or any load of the
  thread-context base `gs:[0]`, through which a store may reach those words), such a store reads them as
  well (in a function that loads the TC base, any store through a base other than `rsp`/`rbp`), a transfer
  to `rt_unwind_return` reads every register, and `rt_tail_guard` reads all nine registers it forwards
  (`rdi`..`r9`, `r10`, `rax`, `r11`); the destination of an adjacent `setcc` + `movzx` or `bsf`/`bsr d, s` +
  `cmove d, t` pair (`s` and `t` distinct from `d`, as the clz/ctz lowering emits) is a definition, not a
  read; a closure call reads only the argument registers its exact arity guard proves, which a backward scan
  finds through register copies, frame-slot reloads and numeric block labels that only the scanned path
  enters (no other branch, jump-table arm, `lea-rip` or data word names the label and the function has no
  `jmp-r`), else all six) and a proven multi-value return count (`fn-mv-min`, a greatest fixed point;
  an indirect tail jump proves none); direct user calls and tail jumps check the callee's live-in registers
  for TC, frame, code-label and call-clobbered provenance; `ret` checks `rax` and the published multi-value
  registers; after a user call every caller-saved GPR it may leave behind is dead (state slot 13, kept out
  of `fpm` so the empty-`fpm` fast paths survive) until overwritten, so it may not be dereferenced, escape
  (frame spills are tagged `'clob` in `rslots`; an aligned 8-byte `movsd` store overwrites such a slot with
  raw bits, `t`, or `'adr` under `k57`, while partial, vector and unaligned accesses and loads of it stay
  rejected), feed an indirect branch, `rep movs`, `syscall`, a catch delivery or a `rt_tail_guard` tail
  callee that reads it; catch handlers start with rcx/rdx/rsi/r8 dead. Tier A excludes raw-pointer runtime
  internals (`rt_call_clo_vec`, `rt_sha256_blocks_shani`, `rt_crc32c_hw`, raw ACR TCP/node/mailbox and FFI
  helpers), `--strict-unpriv` rejects raw `syscall` and every cross-unit label (XAO-prefixed, `xfn_`/`xfn:`
  or bare `xclo:` outside the dump), staged arrays must lie above the allocated `rsp` and hold initialized
  tagged slots, and every load through a same-block jump-table `lea-rip` is bounded by its span.
  `--verify-elf-mir` binds jump-table bytes for the
  [closed packed x86-64 ELF profile](cli-and-tooling.md#packed-elf-to-mir-binding) without trusting the dump
  serializer. The native assembler remains trusted, and `--air-file` alone does not bind bytes.
  Open: pointers reloaded from heap/globals, stale callee stack residue read after the caller lowers `rsp`,
  and runtime scratch registers left by non-user `rt_*` calls are untracked. A staged-array count without a
  proof in `ubnds` is rejected.
- **`alien-ir-verify` preserve-all cold soft-FMA leaves (`rt_fma_soft_{f32,f64}_pa`,
  `rt_fmsub_soft_{f32,f64}_pa`, [`xav-rt-fpx-pa-pairs`](../tools/ir_verify/xa_ir_verify_r2_03.aln))**:
  closed: direct x86-64 calls (`op 9`) require exact 16-byte SysV alignment (`rsp == -8 mod 16`) on both
  framed and unframed callers (`xav-amir-step-call`), model `nogc`/strict-noalloc arity `0` with clobber
  mask `(0 0 6 1)` (preserving all 16 GPRs including `r11` and `xmm3..xmm15`, writing `xmm0`, clobbering
  `{xmm1, xmm2, RFLAGS}`), and fail closed on tail jumps, conditional branches, `lea-rip`, direct AIR calls,
  and AArch64 references. Only catch-free and arena-free functions (`csp-off` bit `4096` clear) are tagged
  in the compiler, so catch-chain unwind and arena-scrub proofs remain invariant.
- **`alien-ir-verify --arch aarch64` and GC roots**: open: the AArch64 MIR verifier
  ([`tools/ir_verify/xa_irv_a64.aln`](../tools/ir_verify/xa_irv_a64.aln)) checks opcode and operand bounds,
  frame balance, the heap and thread-context registers, the runtime call allowlist, closure CFI and branch
  targets, but has no value-kind model for the GC-root rules R1-R4, so a raw word saved into a counted GC
  slot or root register across a safepoint passes. AArch64 relies on the target-neutral lowering and
  allocator that the x86-64 MIR verifier checks, on MIR inspection and on 64 KiB-heap runs under
  `qemu-aarch64`: before the variable fixnum product fix,
  [`tests/regress/r16-r94/air_passes_and_f64/r16_air_gcroot_r1_slowpath.aln`](../tests/regress/r16-r94/air_passes_and_f64/r16_air_gcroot_r1_slowpath.aln)
  stored a raw word times a fact-trusted fixnum into a GC slot on both targets, and only the x86-64 check
  rejected it.
- **`alien-ir-verify --arch aarch64` frame-pointer provenance**: the AArch64 MIR verifier tracks the stack,
  frame, TC and catch-record pointers a function holds in registers (`stk-ptrs`, `tc-ptrs`, `unk-m` and the
  catch masks) and refuses stores through or of them. Closed (R141,
  [`tools/ir_verify/xa_irv_a64_frame.aln`](../tools/ir_verify/xa_irv_a64_frame.aln)): a load that may read a
  saved frame link (the saved `x29` while the frame record is pushed, any word of the caller's frame, a
  stale word below `sp`, any word through `x29` of an unframed function, a catch record or another
  unknown-offset pointer, or with a frame register-offset base or index) yields an unknown-offset pointer
  and an FP/SIMD load of one is rejected, so no function can write its caller's frame record or saved `x30`
  through the saved `x29` of its own frame record; and `ret` may not return a frame, stack or TC pointer in
  `x0`. Thread-context loads follow the same rule (R141b): a load whose bytes leave the plain-data ranges
  (the GC counters `[x28 + 144..176)`, extra-argc `[200..208)`, mv-count `[216..224)`, mv-roots
  `[232..264)`, the sandbox mode, fuel and memory budget `[320..344)`, the capability mask `[496..504)`,
  extra-args `[512..8704)` and the arena depth `[65496..65504)`, checked over the load's whole width) yields
  an unknown-offset pointer in every load form (single, pair, partial, acquire or exclusive) and is rejected
  as an FP/SIMD load, and a register-offset load with `x28`, a TC pointer or an unknown-offset pointer as
  base or index counts as such a load. The multi-value marker `[x28 + 224]` may therefore take an
  unknown-offset pointer (the compiler publishes the caller's frame pointer there, loaded from the saved
  `x29`), since no load form reads it back as anything else, and the xa-try / sandbox unwind record
  `[x28 + 344..400)` (the host `x29`, `sp` and catch address) loads the same way. An `adr-lbl` result is a
  symbolic code-address marker, never a byte offset (R141c): adding or subtracting one to or from `x28`,
  `x29`, `sp` or an exact stack or TC pointer yields an unknown-offset pointer, since the markers of two
  labels cancel in the verifier while the address moves by their distance at run time. A catch handler,
  which the unwinder enters restoring only `x29` and `sp`, starts with every `x1..x25` as an unknown-offset
  pointer (R159b): `x9` and `x10` hold the popped record and its prev link (which `rt_unwind_return` leaves
  pointing at the live outer record), `x19..x25` what the thrower left, and the caller-saved `x8` and
  `x11..x18` whatever the thrower or the unwinder left there (`rt_arena_unwind_to` leaves the TC pointer
  `x28 + 61440` in `x17`, and a thrower may leave `x28` or its catcher's `x29` in any of them);
  `x26`/`x27` keep their pre-throw pointer facts, and `x16` (the handler address) and every `x8..x27` or
  FP/SIMD register that held a static label address before the throw are static-address tainted.
  Its multi-value lanes `x1..x7` are dead (R159,
  [`tools/ir_verify/xa_irv_a64_frame.aln`](../tools/ir_verify/xa_irv_a64_frame.aln)): unknown-offset
  pointers that are no closures, whatever this function, the thrower or the unwinder left there
  (`rt_arena_unwind_to` may leave the popped record in `x1`). Only the compiled multi-value receive revives
  a lane: every path into a user handler writes the TC marker `[x28 + 224]` last (`rt_unwind_return` clears
  it; the inline multi-value catch unwind publishes the record's `x29` with the count `[x28 + 216]` after
  delivering its values in `x0..x7`), so a `csel k k s "gt"` whose flags prove that the marker loaded since
  entry equals `x29` and the count loaded since entry exceeds `k` (with no store to `[x28 + 216..232)` and
  no call since entry, and `x_k` untouched) selects a delivered value or the plain `s`; these facts end at a
  frame teardown or any `x29` move, since the marker names the handler's own frame. A trap edge (a branch to
  a trap label, or a direct call of `rt_unwind_return`) hands over this function's own `x0` with its
  pointer, static-address and closure facts, and every delivery is checked like `ret`'s `x0`: the `x0` a
  branch to or call of `rt_unwind_return` hands over and the `x0..x7` of an inline catch unwind tail may not
  hold a frame, stack, TC or catch pointer, nor a forged closure constant (an exact constant with the
  closure tag 4, R159b; R159c: `movz`, `movn` and `movk` keep a word exact while its bits 48..63 are all 0
  or all 1, so `movn x0, #3` and a `movk` at halfword 3 count). The handler's `x8` and `x11..x17` that held
  no pointer before the throw, and `x16`/`x17` after any call (the large-offset and veneer temporaries, in
  which a runtime routine leaves TC pointers such as `x28 + 61440`), are dead scratch: unknown-offset
  pointers that may only be spilled whole to an own stack word (the compiler saves and restores a dead `x11`
  around a TC extra-argument store after a handler joins, and a dead `x16` around a large-offset frame
  store). The word is marked (stack-word bit 4, kept by partial writes and joins), and every reload of it
  (whole, partial, pair or FP/SIMD) is a dead or refused unknown-offset pointer again. A stack word that
  `sp` rises over (an `add` to `sp`, `ldp` post-index, `mov sp, x29`, a frame teardown), that lies below
  `sp` at a call or below the record's `sp` when the unwinder lands keeps its dead-scratch and
  static-address marks and loses only its closure eligibility (R159c), since lowering `sp` again exposes the
  same bytes; a reload of a marked word below `sp` grants no spill permission. Open: a static label address
  delivered as a caught value (as one returned in `x0`), any other forged closure word delivered as a caught
  value (an ALU result or a constant with other high bits, trusted like one returned in `x0`: requiring
  closure eligibility there false-rejects compiled code that delivers a tagged fresh allocation or a fixnum
  arithmetic result), a dead scratch word spilled to a counted GC slot (visible to the collector like any
  raw word, the GC-root item above), a frame address read back from stack bytes the function never wrote
  (stale bytes a callee left below `sp`, such as the frame record a returned callee pushed, which holds this
  function's own `x29`, or a dead scratch register a callee spilled, read after the function lowers `sp`
  again, and never-written local slots; closing this needs must-initialized slot tracking), information
  carried only by flags or branches, and every call boundary: no callee arity or live-in mask is applied, so
  the argument registers at a call or tail branch and `x1..x17` at `ret` are not checked (compiled code
  stages argument vectors on the stack for runtime calls and leaves dead catch-chain and stack addresses in
  them; a stack pointer handed to a runtime routine that reads such a vector, such as `rt_b_vec` or
  `rt_b_list`, therefore gets any own frame word back as a heap value, the frame record and a spilled dead
  scratch word included), callee-saved registers can bring a caller's frame address into a function, and the
  registers a call clobbers (but `x16`/`x17`, which come back dead) come back untracked, so a frame address
  can still cross a call or return in a register.
- **`alien-ir-verify` compiler<->verifier parity, AArch64 `raw-mv` `cd-m`, and Wasm32 `--verify-ir`**:
  - Helper-table parity ([`xat-phase0-irv-parity`](../tools/self_test/xa_st_phase0.aln#L2048)): `build/alien-test --only 0` checks bidirectional equality between `src/` (`xa-be-a64-rt-nogc-p`, `xa-air-ffi-nogc-p`, `xa-word-rt-*`, `xa-be-x64-fpx-soft-nogc-p`, `xa-air-rt-bclo-table-*`) and [`tools/ir_verify/`](../tools/ir_verify/).
  - Covered `tools/ir_verify/` tables: `xav-a64-csp-rt-nogc-names`, `xav-rt-strict-noalloc-set`, and `xav-air-builtin-clo-names`.
  - AArch64 `raw-mv`: [`xav-a64-exit-ptr-err`](../tools/ir_verify/xa_irv_a64_frame.aln#L882) rejects call-clobbered dead registers (`cd-m`) on every returned lane including `raw-mv` `x1..x7`, alongside inter-procedural callee live-in argument masks (`xav-a64-arg-masks`) on direct calls and tail branches.
  - Wasm32 `--verify-ir` (`wasm32-wasi`, `wasm32-web`): runs user AIR checks plus [`xa-be-wasm-verify-ir-mod`](../src/be/wasm/xa_be_wasm_vec_b.aln#L2540) for target-sized shadow-stack frame caps over compacted interference-graph slots and independent binary section/function/code-framing/import/memory/data validation.
- `rt2_symbol_intern_hash_pattern` is skipped on AArch64 (a timing-based self-check under `qemu`), while its deterministic companion `rt2_symbol_intern_hash_safety` runs in every mode.
