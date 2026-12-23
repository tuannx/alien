# Alien Translation Validation (`--verify-compile`)

Alien provides per-compile **Translation Validation** (`build/alien --verify-compile`) backed by an independent, `Init`-only **Lean 4.36.0** proof kernel (`bench/verify/tv/*.lean`, `0 sorry`, standard axioms only). Every certified compilation produces an executable or Wasm32 binary **only after** Lean 4.36.0 kernel-checks an unconditional refinement certificate (`TvCert.lean`) proving that the compiled artifact preserves the source AIR-H semantics. On any rejection, miscompile, CLI error, or infrastructure error, **zero output artifact is published**.

This guide covers developer usage, CLI flags, exit codes, certificate bundles, guarantee boundaries, and verification targets. For the full formal semantics, cutpoint symbolic-simulation proof architecture, and threat model, see [Alien Translation Validation Design](designs/compiler/alien-tv-design.md).

---

## 1. Quickstart

### Verify an x86-64 ELF64 binary (`-O1` or `-O2`)

```bash
build/alien --verify-compile -O2 --caps none --strict-types \
  --file my_kernel.aln --out-elf build/my_kernel \
  --tv-emit-cert build/my_kernel.cert
```

On success, `build/alien` atomically publishes `build/my_kernel` (mode `0755`) and writes the standalone certificate bundle into `build/my_kernel.cert/` (mode `0700`).

### Verify an AArch64 ELF64 binary

```bash
build/alien --verify-compile -O2 --caps none --strict-types \
  --target aarch64-linux \
  --file my_kernel.aln --out-elf build/my_kernel_a64
```

### Verify a Wasm32 binary (standalone or `--lib` `export-c`)

```bash
build/alien --verify-compile -O2 --caps none --strict-types \
  --target wasm32 --wasm-compact --lib \
  --file my_lib.aln --out-obj build/my_lib.wasm \
  --tv-emit-cert build/my_lib.cert
```

### Re-verify an emitted certificate bundle offline

```bash
# Re-check the emitted Lean 4.36.0 certificate directly via the proof gate
./bench/verify/run_verify.aln --lean "$(command -v lean)" \
  --verify-acr-file build/my_lib.cert/TvCert.lean
```

---

## 2. How Translation Validation Works

Rather than trying to formally verify the entire optimizing compiler (`src/xa_*.aln`), `--verify-compile` treats the compiler as untrusted and validates every single compile end-to-end inside an isolated private staging directory (`0700`, same filesystem as the destination):

- **Stage 1 (`AIR-H -> Opt AIR-H -> AIR-L`, [`TvStage1.lean`](../bench/verify/tv/TvStage1.lean)):** Captures canonical unoptimized source `tv_hmod_src.sexp` and post-optimization `tv_lmod.sexp`, then proves unconditional cutpoint symbolic-tree equivalence (`RefinesModH2L`) across inlining, constant folding, CSE, DCE, bounds-check elimination, and ownership-aware FBIP rewrites.
- **Stage 2 (`AIR-L -> Physical MIR`, [`TvStage2.lean`](../bench/verify/tv/TvStage2.lean)):** Converts x86-64 or AArch64 MIR into Lean 4 (`MirMod`) and proves unconditional refinement (`RefinesModL2Mir`), including SysV/AAPCS64 calling conventions, callee-saved register save/restore across all CFG joins (`O(1)` per instruction via bounded association lists), 16-byte call-site stack alignment, frame-pointer validity, RFLAGS preservation, and reserved-slot protection.
- **Native x86-64 Binary Binding ([`tv_native_bind.aln`](../tools/tv/tv_native_bind.aln)):** Cross-checks the staged ELF64 `.text` and `.data` bytes independently via GNU `as`/`ld`/`objdump` congruent-VA instruction matching (including Wave-2C streaming fusions), `build/alien-ir-verify --image` static layout checks, and direct ELF64 inspection of `xa_exports_table`, `xclo_*` closures, `BTBL2`/`BTBL3` tables, and compact 4-byte `rel32`/`u32` static data records.
- **Stage 3 (`AIR-L -> Exact Wasm32 Bytecode`, [`TvWasmDecode.lean`](../bench/verify/tv/TvWasmDecode.lean) + [`TvStage3Wasm.lean`](../bench/verify/tv/TvStage3Wasm.lean)):** Loads the exact candidate `.wasm` bytes into a `ByteTree`, runs full linear-time `O(I)` operand-stack and control-frame type validation across all Section 10 bodies (embedded in [`tv_wasm_validate.aln`](../tools/tv/tv_wasm_validate.aln) and proved in Lean), verifies Section 6 global roles, Section 11 static data transcripts and immutable ranges, verified runtime stubs, export wrappers (`-O1`, `-O2`, `--wasm-compact`, `--wasm-no-eh` outlined and inlined leaves, `rt_wasm_exp_init_cold`), `alien_last_error`, and `alien_exit_code`, and proves unconditional `WasmRefinesAirH`.
- **End-to-End Composition ([`TvCompose.lean`](../bench/verify/tv/TvCompose.lean) + [`TvElfObj.lean`](../bench/verify/tv/TvElfObj.lean)):** Composes Stage 1 + Stage 2 (`source_to_mir_sound`) for native executables, Stage 1 + Stage 2 + strict ELF64 `ET_REL` commitment (`source_to_mir_elf_committed_sound`, proving `MirRefinesAirH_ElfCommitted`) for native `--lib --out-obj` C-ABI `.o` libraries, and Stage 1 + Stage 3 (`source_to_wasm_sound` and `source_to_wasm_export_refines`) for Wasm32 with zero hypotheses and zero `sorry`.

---

## 3. CLI Reference and Exit Codes

`build/alien --verify-compile` dispatches to the standalone compiled driver `build/alien-tv` ([`tools/tv/alien_tv_driver.aln`](../tools/tv/alien_tv_driver.aln)). The driver enforces a strict flag allowlist and rejects unknown, duplicate, or out-of-scope flags before running the compiler.

### Supported Flags

- **`--verify-compile`:** Enables fail-closed Translation Validation and atomic publication on pass.
- **`--file <src.aln>`:** Input Alien source module (single file; duplicates rejected).
- **`--out-elf <path>` / `--bin <path>`:** Native ELF64 executable output path (`x86_64-linux` or `aarch64-linux` without `--lib`; published mode `0755`).
- **`--out-obj <path>`:** Relocatable ELF64 `ET_REL` C-ABI `.o` output path (native `x86_64-linux` / `aarch64-linux` with `--lib`; published mode `0644`) or Wasm32 `.wasm` output path (`wasm32` / `wasm32-unknown-unknown`; published mode `0644`).
- **`--target <triple>`:** Target triple: `x86_64-linux` (default), `aarch64-linux`, `wasm32`, or `wasm32-unknown-unknown`.
- **`-O1` / `-O2`:** Optimization level (`-O0` is disallowed under `--verify-compile`).
- **`--lib-dir <dir>`:** Library search directory (repeatable; value tokens like `-h` never bypass `--verify-compile`).
- **`--caps none` / `--strict-types`:** Pure capability restriction (`--caps none` is auto-enforced even when omitted) and strict static typing.
- **`--lib` / `--lib-prefix <pfx>`:** C-ABI `export-c` library mode for native ELF64 `.o` (`--lib --out-obj <path.o>`) and Wasm32 (`--lib --out-obj <path.wasm>`). `--lib-prefix` requires `--lib` and must be empty or a valid ASCII C identifier `[A-Za-z_][A-Za-z0-9_]*`. Native `--lib` rejects `--out-elf` and `--lib-shared-rt` with exit `2`.
- **`--wasm-compact`, `--wasm-no-eh`, `--wasm-strip`, `--wasm-max-pages <N>`, `--wasm-stack-size <KiB>`:** Supported Wasm32 compilation modes (`--wasm-embedded` is rejected with exit `2`).
- **`--a64-lse`, `--a64-dotprod`:** Supported AArch64 ISA feature flags.
- **`--verify-compile-fn <name>`:** Repeatable root filter certifying a selected subset of functions or C-export symbols (`SCOPE=PARTIAL`; native `--lib --out-obj` emits narrowed `(certified-exports ...)` alongside inventory `(all-exports ...)` in `tv_obj_manifest.sexp`; Wasm32 rejects non-exported `def-` roots with exit `2`).
- **`--verify-compile-stage 1|2|3|all`:** Diagnostic stage selector (`!= all` never publishes an output binary; stage `2` is native-only, stage `3` is Wasm32-only).
- **`--tv-emit-cert <dir>`:** Emits the complete mode `0700` certificate bundle (`TvCert.lean`, `tv_report.sexp`, `tv_obj_manifest.sexp` for native `.o`, snapshots, SHA-256 digests); fails closed with exit `2` if `<dir>` already exists or collides with or contains the output path.
- **`--tv-lean <path>` / `--tv-lean-sha256 <hex>`:** Explicit Lean 4.36.0 executable path (also honored via `TV_LEAN`) and optional SHA-256 executable pin. Non-explicit `PATH` lookup rejects `/tmp` and `/var/tmp` executables and prerelease versions like `4.36.0-rc1`.
- **`--tv-timeout <sec>`:** Per-step wall-clock timeout in seconds (default `60`; raise e.g. `--tv-timeout 180` for large 300+ function modules). Hung compiler subprocesses and process groups are reaped cleanly.
- **`--tv-no-cache`:** Bypasses the `.olean` cache in `build/.tv_olean_cache` and rebuilds Lean 4.36.0 `.olean` modules from scratch in isolated staging.

### Standalone Diagnostic Modes (`build/alien-tv`)

- **`build/alien-tv --check-tcb-closure [--strict]` / `--print-tcb-closure`:** Audits the exact 29-file pinned driver TCB closure (rejecting unpinned imports, `src/` imports, and symlinks outside the repo).
- **`build/alien-tv --check-obj-cert <obj.o> <cert-dir> [--integrity-only]`:** Standalone native ELF64 `.o` certificate checker. Re-parses `<obj.o>` against the strict 12-section positive allowlist and ELF policy, verifies `tv_obj_manifest.sexp` (including `tmpl-shards-sha256` and `cpu-isa-profile`), `tv_report.sexp` (`scope` and `verify-fns` reconciled against `certified-exports`/`all-exports`/`verified-fn-syms`), and comment-stripped structural `TvCert.lean` bindings (exact `certArtifactSha256`, `certObjLen`, `certObjBT`, `tv_cert_main` goal, plus two-way `certifiedExports` and `verifiedFnSyms` anchored strictly inside the unique `certObjSpec` definition), and by default replays Lean 4.36.0 (`0 sorry`, standard axioms only) on `TvCert.lean`. Pass `--integrity-only` for fast manifest/ByteTree integrity checking without Lean replay. Note that standalone checking proves the `.o` matches the Lean-committed `certObjSpec` and that Lean proves `MirRefinesAirH_ElfCommitted`; machine-code correspondence between MIR and `.o` bytes is established during `--verify-compile` by the trusted binary binder (`tv_elf_obj_bind.aln` + `tv_elf_obj_arch.aln`).
- **`build/alien-tv --check-wasm-bin <path.wasm>`:** Runs the embedded pure-Alien Wasm32 structural and linear-time stack/type validator standalone (enforcing the Wasm 2.0 baseline SIMD128 allowlist and 65,536-page memory limit).
- **`build/alien-tv --check-x64-bind <elf> <rt_air> <img> <data> <gas> <meta> <lmod> <hmod>`:** Runs the x86-64 GNU binutils + `alien-ir-verify --image` + ELF64 static-data/exports/BTBL3 binding check standalone (requiring verified `tv_meta.sexp`, `tv_lmod.sexp`, and `tv_hmod_src.sexp`).
- **`build/alien-tv --check-witness <wit.sexp>`:** Validates a serialized witness file.

### Exit Codes

- **`0`:** Verification succeeded and the output binary (and optional `--tv-emit-cert` bundle) was atomically published (diagnostic `--verify-compile-stage != all` exits `0` without publishing).
- **`1`:** Verification failed, soundness check rejected a miscompile, or the program uses an out-of-scope construct (such as closures or `xa-try`). Zero output published.
- **`2`:** CLI usage error: disallowed flag (`-O0`, `-g`, `--no-typecheck`, `--profile`, `--freestanding`, `--wasm-embedded`, `--caps fs`, `--lib --out-elf`, `--lib-shared-rt`, invalid `--lib-prefix`), duplicate flag, target/stage mismatch, symlinked output path, or output/cert path collision. Zero output published.
- **`3`:** Infrastructure error: missing or wrong-version Lean 4.36.0, `--tv-lean-sha256` mismatch, unsafe `/tmp` Lean path, missing GNU binutils on x86-64, missing pinned template shards, timeout, or unsafe `umask`/permissions. Zero output published.

---

## 4. Guarantee Boundaries and TCB

- **What is proved unconditionally in Lean 4.36.0 (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):**
  - **x86-64 executable (`x86_64-linux`):** `AlienTV.RefinesModH2Mir certSrcMod certMirMod AlienTV.x64Abi`, bound to the exact staged ELF64 `.text`, `.data`, `xa_exports_table`, `xclo_*`, and `BTBL2`/`BTBL3` bytes via GNU `as`/`ld`/`objdump` and `alien-ir-verify --image`.
  - **x86-64 C-ABI library (`--lib --out-obj`, tag `X64_ELF64_OBJ_BIN_AND_LEAN_TCB`, CPU profile `x86-64-v2` with `CPUID.01H:ECX.POPCNT`):** `AlienTV.MirRefinesAirH_ElfCommitted certSrcMod certMirMod AlienTV.x64Abi certObjBT certObjLen certObjSpec` (Source AIR-H -> AIR-L -> Physical MIR refinement plus strict worst-case `O(B_names log N log |strtab|)` Lean commitment using zero-copy `.strtab` byte spans to the exact ELF64 `ET_REL` header, 12-section positive allowlist, mandatory NX `.note.GNU-stack`, section alignments/`.bss`/bytes, unique `.symtab`, full target-pinned `.rela.text`/`.rela.data`, and certified exports). The TCB binary binder (`tv_elf_obj_bind.aln` + `tv_elf_obj_arch.aln` + sanitized GNU `as`/`objdump`) independently binds every verified MIR function directly to `.text`, verifies 100% of the template runtime tail against SHA-256-pinned template shards (and prevents placing pinned routines below `rt-base`), validates `export-c` wrapper per-branch CFG dataflow, exact spill-slot provenance, `:on-error` sentinels, and leaf clones, and proves 100% static-data/`.bss`/relocation coverage.
  - **AArch64 C-ABI library (`--lib --out-obj --target aarch64-linux`, tag `A64_ELF64_OBJ_BIN_AND_LEAN_TCB`, CPU profile `aarch64-v8.0`):** `AlienTV.MirRefinesAirH_ElfCommitted certSrcMod certMirMod AlienTV.a64Abi certObjBT certObjLen certObjSpec`, paired with the TCB 32-bit word-exact AArch64 instruction, operand-range, relocation-target, per-branch CFG wrapper-ABI, leaf-clone, and static-data binder in `tv_elf_obj_arch.aln` plus `alien-ir-verify --arch aarch64`.
  - **AArch64 executable (`aarch64-linux`):** `AlienTV.RefinesModH2Mir certSrcMod certMirMod AlienTV.a64Abi`.
  - **Wasm32 (`wasm32`, `wasm32-unknown-unknown`):** `AlienTV.WasmRefinesAirH certSrcMod certWasmBT certWasmLen certManifest certGlobalRoles` over the exact candidate `.wasm` bytes, including whole-module Section 0..13 structural/type validation, Section 6 global roles, Section 11 static data, verified runtime stubs, and verified export wrappers.
- **Direct-only v1 subset (fail-closed rejection with exit `1`):**
  - Certifies first-order direct calls, non-tail and tail recursion, conditionals (including multi-branch `cond` folding into chained `l.select` and factored shifts), loops, bit/integer arithmetic (`popcnt`, zero-safe `bsf`+`cmove` `l.ctz`, branch-free `bsr`+`cmove`/`cmovne`+`xor 63` `l.clz`, sign-flag `cmovs`/`cmovns`/`js`/`jns`), runtime kind checks and predicates (`h.check` / `h.is` for tags and single-subtag heap kinds such as `i32-vec`, `i64-vec`, `u8-vec`, `f64-vec`, `f32-vec`, `map`, `f64`), bounds-checked memory/vectors/strings, static `export-c` wrappers, and FBIP/SROA/CSE/inlining optimizations.
  - Rejects closure creation/calls (`h.clo.new`, `call.clo`, `apply`, `funcall`), exception handling (`xa-try`), `with-arena` regions, unguarded BMI1 `tzcnt`, untyped/BigInt `rt_b_i64_{popcnt,clz,ctz}`, Wasm/AArch64 static `xq_*` quoted aggregates, and user mutable globals (`xa_mut_globals`).
- **Trusted Computing Base (TCB):**
  - Lean 4.36.0 kernel, the 8 Init-only proof modules in [`bench/verify/tv/`](../bench/verify/tv/), the exact 29-file pinned driver import closure (`build/alien-tv --check-tcb-closure --strict`, `0` `src/` imports), the SHA-256-pinned x86-64 template shard tables (`src/xa_air_rt_x64_tmpl_*.aln`), the frontend parser/typechecker producing `tv_hmod_src.sexp`, GNU binutils (`as`, `ld`, `objdump -d -z --insn-width=16`) for x86-64 native binding (with TCB whole-line positive-grammar GAS sanitization), and unverified runtime helper implementations outside the pinned x86-64 template tail: specifically the compiler-emitted x86-64 `ncode` trampoline/lifecycle helpers (`__xa_x64_tramp_*`, `rt_pl_*`), the exact 33 `--lib` `ncode` overrides strictly confined to `[0, ncode-sz)` when the template tail is non-empty (`rt_gc_entry`, `rt_x64_wr_slow`, `rt_call_clo`, `rt_bad_ret`, `rt_sb_longjmp`, `rt_jit_invoke_tramp`, `rt_w1s_slab_pool_op`, `rt_w1s_perm_alloc_grow_try_nolock`, `rt_str_cache_ensure`, `rt_pal_init_fsgsbase`, `rt_pal_auxv_query`, `rt_pal_stack_limit_raw`, plus the 21 explicit `rt_lib_*` library lifecycle/ext-bytes helpers), and AArch64 `code-ir` runtime helpers (all verified for exact word/instruction parity and structural/CFG ABI invariants rather than re-proved from source semantics).
  - Native x86-64 certificates assume the `x86-64-v2` CPU ISA profile (`CPUID.01H:ECX.POPCNT[bit 23]`); AArch64 certificates assume `aarch64-v8.0` (both recorded in `tv_obj_manifest.sexp` under `(cpu-isa-profile ...)`).
  - For the complementary clean-room Lean 4.36.0 x86-64 Tier-1 machine-code codec and packed ELF64 model ([`bench/verify/tv/x86/`](../bench/verify/tv/x86/)), see [Alien TV x86-64 & Validators Design](designs/compiler/alien-tv-x86-validators-design.md).

---

## 5. Verification Gates and Test Suites

- **`make verify-tv`:** Kernel-checks and `#print axioms`-audits all 8 Init-only Lean 4.36.0 modules in [`bench/verify/tv/`](../bench/verify/tv/) (`TvSemantics`, `TvStage1`, `TvStage2`, `TvWasmDecode`, `TvStage3Wasm`, `TvElfObj`, `TvCompose`, `TvMutantsNeg`; **155 public / 431 total theorems**, `0 sorry`, `0` custom axioms; also run automatically by `make verify` and `make check`).
- **`make test-tv`:** Runs all end-to-end Translation Validation suites including [`tests/tv/tv_lib_obj_test.aln`](../tests/tv/tv_lib_obj_test.aln) and [`tests/tv/tv_lib_obj_tamper_test.aln`](../tests/tv/tv_lib_obj_tamper_test.aln) (requiring Lean 4.36.0, GNU binutils, `qemu-aarch64`, and `node`; `make check` always runs `verify-tv` and runs `test-tv` when optional runtime oracles are installed):
  - [`tests/tv/tv_suite_test.aln`](../tests/tv/tv_suite_test.aln): 72 CLI, security, `-O1`/`-O2` parity, `umask`, timeout/process-group reaping, `k=32` sequential-branch scaling, 70-function parallel `pmap`, and live Stage 1/2/3 miscompile-rejection checks across x86-64, AArch64, and Wasm32.
  - [`tests/tv/tv_diff_fidelity_test.aln`](../tests/tv/tv_diff_fidelity_test.aln): 58 exact per-vector cross-target observations checking bit-for-bit parity across `TvSemantics`, `TvStage2` (x86-64/AArch64), `TvStage3Wasm`, native x86-64 ELF, `qemu-aarch64`, and Node.js Wasm32.
  - [`tests/tv/run_tv_negatives.aln`](../tests/tv/run_tv_negatives.aln): Gate A (`51/51` frozen catalog mutants + live binary/GAS/ELF/certificate/TCB exploits killed at `100%`) and Gate B (positive 200-cycle Wasm32 EH recovery + `4/4` type-preserving runtime-premise mutations).
  - [`tests/tv/run_tv_pilots.aln`](../tests/tv/run_tv_pilots.aln): Pilot Groups 1 to 4 ([`lib/crypto_mlkem_ntt.aln`](../lib/crypto_mlkem_ntt.aln) all 5 roots, [`lib/crypto_aes_ct.aln`](../lib/crypto_aes_ct.aln) on all 3 targets, [`lib/zstd_fse.aln`](../lib/zstd_fse.aln), `K1..K4` incl. `--wasm-compact` and `export-c`, and 70-function scaling) verifying exact byte parity and runtime output equality across x86-64, AArch64, and Wasm32.

---

## See Also

- [Alien Translation Validation Design](designs/compiler/alien-tv-design.md)
- [Verification & Security](verification-and-security.md)
- [CLI & Tooling Reference](cli-and-tooling.md)
- [Alien TV x86-64 & Validators Design](designs/compiler/alien-tv-x86-validators-design.md)
