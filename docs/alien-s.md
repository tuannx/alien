<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-lang-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/alien-lang-banner-light.svg">
    <img src="assets/alien-lang-banner-light.svg" alt="Typed Alien-S: No-GC Native Systems & Runtime Leaf Subset" width="440">
  </picture>
</p>

# Typed Alien-S: No-GC Systems & Runtime Leaf Subset

[Docs Index](README.md) · [AIR Reference](air.md) · [Compiler Internals](internals.md) · [Why Alien Is Fast](why-alien-is-fast.md) · [Dual-Body Verified Hardware Leaves](verified-hardware-leaves.md) · [AlienOS Design](designs/os/alien-os-design.md) · [Freestanding & Lean Design](designs/compiler/alien-s-freestanding-lean-design.md) · [All Benchmarks](benchmarks.md)

**Typed Alien-S** is Alien's no-GC, unboxed, bounds-checked native leaf dialect for writing runtime hot paths, freestanding Ring-0 microkernels, hardware abstraction layers (HALs), storage leaves, and interrupt handlers. It is designed to feel like Alien at the source level and like C at the memory boundary: unboxed 64-bit scalars, borrowed byte slices, automatic bounds-check elimination, zero implicit heap allocation, and zero register or instruction-encoding boilerplate.

> **Trust Boundary:** Typed Alien-S is a **trusted runtime and kernel authoring interface**, not a standalone CLI language or a sandbox for untrusted code. Bounds and alignment checks defend against logic bugs and malformed buffer data, while callers remain responsible for passing valid live memory spans and appropriate hardware mappings.

## Table of Contents

1. [Where Typed Alien-S Fits in the Alien Stack](#where-typed-alien-s-fits-in-the-alien-stack)
2. [Types, Borrowed Slices, and Calling ABI](#types-borrowed-slices-and-calling-abi)
3. [Surface Language Reference](#surface-language-reference)
4. [Multi-Leaf Modules: `struct-layout` and `call-leaf`](#multi-leaf-modules-struct-layout-and-call-leaf)
5. [Bounds-Check Elimination and Leaf Codegen](#bounds-check-elimination-and-leaf-codegen)
6. [Checked MMIO and hardware fences](#checked-mmio-and-hardware-fences)
7. [Checked 64-Bit Atomic Slice Operations and ISR Leaves](#checked-64-bit-atomic-slice-operations-and-isr-leaves)
8. [Privileged and ISA Intrinsics](#privileged-and-isa-intrinsics)
9. [Real-World Leaf Patterns and Verified Performance](#real-world-leaf-patterns-and-verified-performance)
10. [Compilation Pipeline, Runtime Integration, and Verification](#compilation-pipeline-runtime-integration-and-verification)

---

## Where Typed Alien-S Fits in the Alien Stack

Alien separates high-level application code from low-level runtime, bare-metal, and GPU code through four cleanly layered dialects that share the same S-expression tooling and verification discipline:

- **Ordinary Alien ([`language-guide.md`](language-guide.md)):**
  - Pure, immutable, GC-managed language with tagged values, gradual-to-strict types, affine `!T` in-place reuse, scoped `(with-arena ...)`, capabilities, green actors, and 12 hosted native/WebAssembly/AlienOS targets (16 canonical targets total including the four freestanding targets below).
  - Best for applications, standard libraries, compilers, databases, web services, UI, and pure decision kernels.
- **Typed Alien-S (this page; [`xa_air_rt_expand.aln`](../src/xa_air_rt_expand.aln)):**
  - No-GC, allocation-free, safepoint-free leaf subset over unboxed `i64` scalars and borrowed `(slice u8)` / `(slice u8 mut)` views, lowered directly through `AIR-L` to x86-64, AArch64, and WebAssembly 32-bit relocatable objects (including first-class freestanding bare-metal targets `x86-64-none`, `aarch64-none`, `aarch64-apple-none`, and `wasm32-none`).
  - Enforces checked memory, alignment, MMIO, and atomic access with automatic difference-constraint bounds-check elimination, verifiable under `alien-ir-verify --strict-unpriv`.
  - Best for runtime byte/string/numeric leaves, freestanding Ring-0 KVM microkernels, NVMe/ACPI/FDT/GICv3 HAL drivers, AlienFS data-plane leaves, and bare-metal verified-boot Stage-1 kernels.
- **Alien-S v2 ([`xa_air_rt.aln`](../src/xa_air_rt.aln), [`air.md`](air.md#9-the-runtime-in-alien-s-v2)):**
  - Lower-level, unsafe privileged runtime `routine` DSL supporting `ptr`, `val`, `f64`, explicit tag/header manipulation, GC safepoints, Thread Context (`TC`) slots, and raw `(sys ...)` syscalls.
  - Typed Alien-S expands into a safe, restricted subset of Alien-S v2 `routine` forms; Alien-S v2 itself is reserved for the allocator, GC, runtime syscalls, and tagged-value intrinsics.
- **Alien-S-GPU ([`lib/ml/gpu_ir.aln`](../lib/ml/gpu_ir.aln), [`lib/ml/defkernel.aln`](../lib/ml/defkernel.aln)):**
  - Pure (`--caps none`) GPU kernel IR compiling to PTX, Metal, Vulkan, and C11 with static 32-bank shared-memory verification and 0-spill `ptxas` gating.

---

## Types, Borrowed Slices, and Calling ABI

Typed Alien-S intentionally keeps its type universe minimal so every value maps directly to general-purpose CPU registers with zero boxing or GC metadata:

- **Scalar type (`i64`):**
  - Unboxed 64-bit two's-complement integer (wrapping arithmetic, no BigInt promotion).
  - All local variables, intermediate expressions, and the single return value have type `i64`.
  - Integer literals must fit within signed 64-bit range (`-2^63 .. 2^63 - 1`).
- **Borrowed byte slices (`(slice u8)` and `(slice u8 mut)`):**
  - Valid in parameter positions only (never stored in locals or returned).
  - `(slice u8)` is read-only: any `put*!`, `field-put!`, `mmio-put-*!`, or mutating `atomic-*!` form on it is rejected at expansion time.
  - `(slice u8 mut)` opts into checked in-place writes and narrows automatically to `(slice u8)` when passed to a read-only `call-leaf` parameter.
  - Slices are borrowed views, not heap-allocated Alien `slice` objects: passing one copies zero bytes and performs zero allocation.
- **Two-word flattened ABI:**
  - Every `(slice u8)` or `(slice u8 mut)` parameter flattens into two consecutive 64-bit ABI arguments: a raw base address word (`base`) followed by a signed byte length (`len`).
  - Under `xa-air-rt-s-expand-mod`, module leaves use a raw single-result ABI (`no-tc`, compatible with C SysV x86-64 and AAPCS64 register conventions) and never touch Alien's Thread Context or multiple-value slots.
  - Every module leaf signature is capped at **16 flattened ABI words** (each `i64` or `(ptr ...)` counts as 1 word; each `(slice u8)` / `(slice u8 mut)` flattens to 2 words `(base, len)`). Up to 6 words pass strictly in integer argument registers on SysV x86-64 (`rdi, rsi, rdx, rcx, r8, r9`) and up to 8 words on AAPCS64 (`x0..x7`), with words beyond the register count passed in order on the 16-byte-aligned outgoing stack (`[rsp + 8*j]` / `[sp + 8*j]`, read by the callee at `[rbp + 16 + 8*j]` / `[x29 + 16 + 8*j]` under the `fs-stack` Tier-2 ABI; standalone runtime leaves have no 16-word cap).
  - Target & tool scope: Typed Alien-S (`--alien-s` and `*-none`) targets x86-64 ELF (`x86-64-none`, `x86-64-linux`), AArch64 ELF/Mach-O (`aarch64-none`, `aarch64-linux`, `aarch64-apple-none`, `aarch64-apple-darwin`, `aarch64-apple-ios`, `aarch64-linux-android`), and freestanding LLVM WebAssembly relocatable `.o` (`wasm32-none`), failing closed on Win64 and hosted `wasm32-unknown-unknown` / `wasm32-wasi`. Direct Lean 4 extraction (`alien-lean --alien-s`) supports `i64`, `(slice u8)`, and `(slice u8 mut)` up to 16 flattened ABI words and fails closed on raw `(ptr ...)` parameters.
  - Standalone runtime leaves expanded via `xa-air-rt-s-expand` retain Alien's internal runtime ABI.

```lisp
;; Counts zero bytes in a borrowed buffer with zero GC, zero allocation, and elided bounds checks.
(def count-zero ((bytes (slice u8))) -> i64
  (let* ((i i64 0)
         (count i64 0))
    (while (< i (len bytes))
      (if (= (at bytes i) 0)
        (set! count (+ count 1)))
      (set! i (+ i 1)))
    (return count)))
```

---

## Surface Language Reference

The expander ([`xa_air_rt_expand.aln`](../src/xa_air_rt_expand.aln)) is a strict **whitelist**, not a general macro system: any unrecognized form, allocation, tagged value, closure, raw pointer cast, or inline assembly is rejected at expansion time. Identifiers must be nonempty symbols other than `nil` and `t`, and the `xa-s-` prefix is reserved for compiler-generated temporaries.

### Bindings and Control Flow

- **`(let ((x i64 init) ...) body...)`:** Binds scalar `i64` locals in parallel (all initializers evaluate in the enclosing scope; duplicate names in one binding list are rejected).
- **`(let* ((x i64 init) ...) body...)`:** Binds scalar `i64` locals sequentially.
- **`(let-mv ((r0 i64) (r1 i64) ...) <mv-isa-intrinsic> body...)`:** Binds all `i64` outputs of a multi-result ISA intrinsic in parallel.
- **`(set! x expr)`:** Mutates a scalar `i64` local in place.
- **`(if cond then [else])` and `(cond (test1 body1...) ... [(else|t fallback...)])`:** Statement conditionals (`cond` also works in expression position when ending with `(else ...)` or `(t ...)`). Conditions must be boolean expressions (`bool`), never integer truthiness.
- **`(while cond body...)`, `(break)`, and `(continue)`:** Structured loop (including empty-body spin loops `(while cond)`). `(break)` exits the innermost enclosing `while`; `(continue)` jumps to the loop condition header and propagates backedge bounds facts soundly.
- **`(local-buf name N)`:** Allocates a 16-byte-aligned, zero-initialized fixed stack byte buffer of compile-time constant size `1 <= N <= 65536` bytes (per-leaf total `<= 65536` bytes; frames exceeding 4096 bytes emit top-down 4 KiB stack-clash probes from `[fp - 4096]` down to `[sp]`) and binds `name` as a non-escaping `(slice u8 mut)` for the remainder of the enclosing block.
- **`(slice-sub name src off len)`:** Bounds-checks `0 <= off <= len(src)` and `0 <= len <= len(src) - off` without overflow and binds `name` as a borrowed subslice preserving `src`'s mutability and alias root (also accepted inside `(let ((name (slice u8 [mut]) (slice-sub src off len))) ...)`).
- **`(secure-wipe! dst)`:** Non-elidable volatile byte-zeroing loop (`l.store.vol`) over a `(slice u8 mut)` (`[0..len)`), retained across `-O2` and `-Os` even on dead `(local-buf ...)` scratch buffers.
- **`(progn stmt...)`, statement-position `(call-leaf fn args...)`, and `(return expr)`:** Sequential grouping, void leaf calls, and `i64`/`u64` routine return.

### Arithmetic, Bit Manipulation, Hardware CRC32C, and Comparisons

- **64-bit wrapping arithmetic & hex literals:** `+`, `-`, `*`, unary `(neg x)`, 64x64->128 high-word multiplies `(umulh a b)` and `(mulh a b)`, plus `0x...` / `-0x...` hex literals (including full unsigned 64-bit values up to `0xffffffffffffffff`).
- **64-bit signed truncating division and remainder (`(/ a b)`, `(mod a b)`):** Binary signed `i64` quotient and remainder truncating toward zero (exact arity 2; rejects non-`i64` operands; nonzero remainder has the sign of dividend `a` so `a = (+ (* (/ a b) b) (mod a b))` holds in wrapping 64-bit arithmetic for all `b != 0`).
  - Division or remainder by zero (`b = 0`) traps fail-closed via the `bounds` trap target (`rt_prim_oob`, honoring `--trap-mode inline|extern|sym:NAME` and modeling as `SRes.trap` in Lean 4 extraction alongside `AlienSModel.sDiv`/`sRem`).
  - Signed overflow `INT64_MIN / -1` (`-9223372036854775808 / -1`) wraps deterministically in two's complement to `INT64_MIN` (`-9223372036854775808`) and `(mod INT64_MIN -1)` returns `0` across native x86-64 (explicit guard, never hardware `#DE`), native AArch64 (`sdiv`/`msub`), freestanding `wasm32-none` (branch-free guard on `i64.div_s`, architectural `i64.rem_s`), `alien-air-eval`, and Lean 4 (`BitVec.sdiv`/`BitVec.srem`). Hosted Wasm32 targets (`wasm32-unknown-unknown`, `wasm32-wasi`) are rejected fail-closed by `--alien-s` (use `--target wasm32-none` for freestanding Wasm32 relocatable `.o`).
  - Neither `/` nor `mod` is ever speculatively evaluated across short-circuit `and`/`or` or `if` branches; positive constant divisors `d > 1` strength-reduce automatically to shifts or `mulh` magic sequences, and range-proven non-negative operands refine to unsigned `l.udiv`/`l.urem` at `-O2` and `-Os`.
- **Checked 64-bit integer division & remainder (`udiv`, `urem`, `sdiv`, `srem`):** Uniformly trap `bounds` (`rt_prim_oob`, zero `rt_div_zero` undefined symbols) on `divisor == 0` across all targets and on `INT64_MIN / -1` for signed `sdiv`/`srem`, while constant non-zero divisors strength-reduce automatically at `-O2`.
- **Hardware Castagnoli CRC32C (fail-closed CPU-feature baseline):** `(crc32c-u8 crc b)`, `(crc32c-u16 crc h)`, `(crc32c-u32 crc w)`, `(crc32c-u64 crc q)` lower directly to SSE4.2 `crc32` / ARMv8.1 `crc32c{b,h,w,x}`, and `(crc32c-slice seed s)` runs an inline bounds-checked 8B/4B/2B/1B incremental Castagnoli CRC32C loop with zero external symbols. Architectural on Apple ARM64 (`aarch64-apple-none`, `aarch64-apple-darwin`, `aarch64-apple-ios-sim`, and `aarch64-apple-ios` with `--minos >= 17`); generic `x86-64-none` and `aarch64-none` fail closed in both compiler and `alien-ir-verify` unless `--allow-crc32` is explicitly passed.
- **64-bit bitwise operations:** `bit-and`, `bit-or`, `bit-xor`, and unary `(bit-not x)`.
- **64-bit shifts (count masked modulo 64, `0..63`):** `shl`, `shr` (logical unsigned), and `sar` (arithmetic signed).
- **Bit counting and byte swapping:**
  - `(ctz x)` and `(clz x)`: trailing/leading zero counts returning `64` when `x = 0` (baseline x86-64 `bsf`/`bsr` with zero-check, requiring no `TZCNT`/`LZCNT`; `rbit`+`clz` / `clz` on AArch64).
  - `(bswap64 x)`: 64-bit byte-order reversal.
  - `(popcnt x)`: population count (`0..64`; uses hardware `POPCNT` on x86-64 and FP/SIMD `cnt` on AArch64, so it is normal-context only and rejected in `(attrs isr)` leaves).
  - `(popcnt-swar x)`: branchless 64-bit SWAR Hamming weight using pure integer ALU instructions only (zero CPUID `POPCNT`, zero FP/SIMD, 100% ISR-safe on both x86-64 and AArch64).
- **Comparisons and boolean logic (producing `bool`):**
  - Signed comparisons: `=`, `!=`, `<`, `<=`, `>`, `>=` (always signed two's-complement even on `u64`-typed parameters/locals; use `u<`, `u<=`, `u>`, `u>=` for unsigned 64-bit ordering).
  - Unsigned comparisons: `u<`, `u<=`, `u>`, `u>=`.
  - Short-circuit connectives: `and`, `or`, `not`.

### Checked Slice Loads and Stores

All multi-byte slice accesses are unaligned little-endian and fail closed with a `bounds` trap (`rt_prim_oob`) on out-of-range indices or negative slice lengths:

- **`(len s)` / `(slice-len s)`:** Returns the supplied signed byte length of `s` (or element count for a typed `const-table`).
- **`(slice-null? s)`:** Returns `bool` (`t` iff the base pointer word of slice `s` is `0` / `NULL`). Accepts a borrowed `(slice u8)` or `(slice u8 mut)` parameter in a single compare instruction without exposing raw pointer addresses, allowing freestanding C-ABI leaves to fail closed on hostile `(NULL, non_zero_len)` inputs natively.
- **`(at s i)` / `(slice-ref s i)` / `(table-ref t i)`:** Checks `0 <= i < len` and returns the zero-extended byte (`0..255`), or the bounds-checked element of a read-only `const-table`.
- **`(load-u16 s i)`, `(load-u32 s i)`, `(load-u64 s i)`:** Check `len >= w` and `0 <= i <= len - w` without wraparound; `load-u16` and `load-u32` zero-extend to `i64`, while `load-u64` returns the raw 64-bit word.
- **`(put! dst i val)` / `(slice-set! dst i val)`, `(put-u16! dst i val)`, `(put-u32! dst i val)`, `(put-u64! dst i val)`:** Require a `(slice u8 mut)` binding, verify the `w`-byte index range, and for sub-64-bit widths (`1`, `2`, `4` bytes) also verify `0 <= val < 2^(8*w)` before storing.
- **`(at-unchecked s i)`:** Unchecked byte load reserved strictly for trusted runtime code that has already proven the bound externally (avoid in OS/HAL leaves; checked `at` with BCE eliminates the guard automatically when provable).

### Read-Only `.rodata` Constant Tables and Static Byte Literals

- **Module-level constant tables:** `(const-table Name (array u8|u16|u32|u64|i64 N) (v0 v1 ...))` and `(const-bytes Name "literal")` emit aligned, immutable bytes into `.rodata` (ELF64 `x86-64-none` / `aarch64-none`) and `__TEXT,__const` (Mach-O64 `aarch64-apple-none`) with PC-relative `R_X86_64_PC32` or `ADRP+ADD` (`R_AARCH64_ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC`, `ARM64_RELOC_PAGE21`/`PAGEOFF12`) addressing, zero writable `.data` relocations, and zero undefined symbols.
- **Inline static byte literals:** `(bytes "...")` evaluates to an immutable `(slice u8)` backed by deduplicated `.rodata` / `__TEXT,__const` storage and can be indexed or passed directly to read-only `call-leaf` parameters. Any mutation attempt on a constant table or `(bytes ...)` literal is rejected at compile time.

---

## Multi-Leaf Modules: `struct-layout` and `call-leaf`

Multi-leaf systems modules expanded via [`xa-air-rt-s-expand-mod`](../src/xa_air_rt_expand.aln) add fixed-layout plain-data records and acyclic cross-leaf calls while keeping every routine allocation-free and safepoint-free:

### Fixed-Layout Plain-Data Structs (`struct-layout`)

- **Declaration:** `(struct-layout [:packed] Name (field u8|u16|u32|u64|i64) ...)` with `sizeof <= 65536` bytes. Without `:packed`, fields use natural alignment and tail padding; `:packed` lays out fields at byte granularity.
- **Compile-time layout queries:** `(sizeof Name)` and `(offsetof Name field)` fold to exact integer constants and feed directly into difference-constraint bounds proofs.
- **Checked field accessors:**
  - `(field-get Name field slice base-off)` loads the field at `base-off + offsetof(Name, field)`.
  - `(field-put! Name field mut-slice base-off val)` stores `val` into the field after verifying both bounds and sub-64-bit value range.
  - Both validate `base-off` against `offset + width` **before** adding `offset` so integer wraparound cannot forge an in-bounds address.

### Acyclic Leaf Calls (`call-leaf`) and Cross-Module Linking (`extern-leaf`)

- **Call form:** `(call-leaf callee arg ...)` invokes either another Typed Alien-S leaf defined in the same module or an external leaf declared via `(extern-leaf ...)` in a separately compiled `.o` module.
- **Cross-module external leaf declaration (`--out-obj` only):**
  - Direct form: `(extern-leaf name ((p1 ty1) ...) -> ret-ty)` declares an external Typed Alien-S leaf whose link symbol is `name`.
  - Aliased form: `(extern-leaf local-name "link_sym" ((p1 ty1) ...) -> ret-ty)` binds `local-name` to an explicit external link symbol `"link_sym"` (preserving exact ASCII case, e.g., when the defining module was compiled with `--sym-prefix`).
  - Uses the exact same type/ABI/mutability/alias rules as local `def` leaves (`<= 16` flattened GPR parameter words, `<= 8` FP parameter registers, `i64`/`u64`/`f32`/`f64`, `(slice u8|f32|f64 [mut])`, `(ptr u8|u16|u32|u64|i64|f32|f64 [mut])`, and `--allow-fp-simd` gating).
  - Emits standard relocatable external symbol references (`R_X86_64_PLT32` on ELF64 x86-64, `R_AARCH64_CALL26` on ELF64 AArch64, and `ARM64_RELOC_BRANCH26` with `_`-prefixed `N_UNDF|N_EXT` symbols on Apple Mach-O64) only for external leaves actually referenced by emitted code; unused `extern-leaf` declarations emit zero `UND` symbols and never appear in `--emit-header`.
  - **Link-time ABI/signature enforcement:** Every public `def` leaf also defines a zero-size companion symbol `xa_leafsig_<emit_sym>_<sha256_16>` keyed by its canonical parameter kinds (including element types and `ro`/`mut` qualifiers) and return type, and every importing module referencing an `extern-leaf` emits a linker-enforced dependency on that exact companion symbol (`R_X86_64_NONE` / `R_AARCH64_NONE` on ELF64 with zero extra `.text` bytes; unreachable `brk #0` + `b` `ARM64_RELOC_BRANCH26` trailer on Mach-O64) so mismatched declarations (such as `(slice u8 mut)` vs `(slice f32 mut)`) fail closed at link time across both direct `.o` links and `ar` archives.
  - `--hidden` applies only to defined globals of the module (`STV_HIDDEN` / `N_PEXT`), leaving external `UND` imports linkable across separately compiled `.o` objects or static archives (`ar`).
  - Conservatively propagates synchronization effects (`sync`), preserves full ABI caller-saved register clobbers (never IPRA-narrowed), forbids `(attrs isr)` on `extern-leaf` and forbids `(attrs isr)` leaves from calling external leaves, requires strict C/linker identifiers `[A-Za-z][A-Za-z0-9_]*`, rejects reserved namespaces (`rt_`, `_`, `xa_`, `m4b_`, `acr_`, `xfn_`, `xfn:`, `alien_`, `xbx_`, `xjtbl_`, `xstr_`, `xglb_`, `xpc_`, `l_xa_`, `main`) and local-leaf/`.rodata`/`--trap-mode` collisions, and fails closed on `--out-elf`, `--out-bin`, `wasm32-none`, hosted `wasm32`, Win64, and direct `--lean --alien-s` extraction.
  - **Tier-B opt-in trust boundary (`--verify-ir` + `--allow-extern-leaf`):** Under `--verify-ir`, `build/alien` NEVER auto-approves `(extern-leaf ...)` declarations from the source file. The integrator must explicitly pass `--allow-extern-leaf <sym[:ngpr[:gpr|fp]],...>` (every allowlisted symbol is part of the TCB). `build/alien` reads `--file` once into an immutable private snapshot (zero TOCTOU re-read), cross-checks every source `(extern-leaf ...)` against the caller's allowlist (failing closed on any unauthorized symbol, GPR count mismatch, return-class mismatch, or malformed/over-budget `--quoted-def`), and forwards exact `sym:ngpr:gpr|fp` specs to `alien-ir-verify --strict-unpriv`, which enforces raw-only Alien-S gating, exact Tier-2 stack-argument slots, 16-byte framed/unframed SP alignment, GPR + XMM caller-saved liveness and return-register class binding, closed ISR boundaries, and `.rodata`/`local-buf` non-escape across registers, stack slots, and local wrappers.
- **Compile-time safety checks:**
  - Inherits the module leaf `<= 16` flattened ABI word cap (6 register words + up to 10 ordered stack words on x86-64; 8 register words + up to 8 ordered stack words on AArch64; sibling tail-call elimination is disabled for `fs-stack` callees).
  - Allows narrowing `(slice u8 mut) -> (slice u8)` automatically, while rejecting `(slice u8) -> (slice u8 mut)`.
  - Rejects direct or mutual recursion cycles statically within each module (guaranteeing bounded per-module stack depth; across separately compiled `.o` modules linked via `extern-leaf`, whole-program acyclicity, no-GC behavior, and total cross-module stack depth are link-time trust assumptions, while `(attrs isr)` leaves stay isolated by the ISR-to-extern ban).
  - Rejects passing the same mutable slice variable twice as `(slice u8 mut)` in one call (preventing same-parameter mutable aliasing).
- **Lowering:** Compiles to `call.rt` with `(nogc t)` and zero MIR safepoints on both x86-64 and AArch64.
- **Verification suite:** [`tests/multi_target/alien_s_xmod_call_leaf_test.aln`](../tests/multi_target/alien_s_xmod_call_leaf_test.aln) verifies separate compilation, linking (`ld`/`clang`/`ar`/`ld.lld`/`ld64.lld`), native x86-64 and `qemu-aarch64` execution, ELF64/Mach-O64 relocations and link-time ABI signature enforcement, `--hidden`/`--sym-prefix`/`--emit-header`/`--verify-ir`/`--allow-extern-leaf`, fail-closed `wasm32-none`/Win64 `--alien-s` rejection (plus hosted Win64 COFF `extern-c` regression), and exhaustive fail-closed compile-time and IR-verifier negatives.

```lisp
;; Fixed 32-byte capability slot and bounds-check-elided lookup using sar-scaled entry count.
(struct-layout CapSlot
  (obj_id u64)
  (epoch  u64)
  (rights u64)
  (flags  u64))

(def cap-slot-rights ((caps (slice u8)) (slot i64) (expect-epoch i64)) -> i64
  ;; sizeof(CapSlot) == 32 == (1 << 5); sar proves 0 <= slot*32 <= len(caps)-32 without overflow.
  (if (or (< slot 0) (>= slot (sar (len caps) 5)))
    (return -1))
  (let ((off i64 (shl slot 5)))
    (if (!= (field-get CapSlot epoch caps off) expect-epoch)
      (return -2))
    (return (field-get CapSlot rights caps off))))

(def cap-has-right ((caps (slice u8)) (slot i64) (expect-epoch i64) (need i64)) -> i64
  (let ((r i64 (call-leaf cap-slot-rights caps slot expect-epoch)))
    (if (< r 0) (return 0))
    (return (if (= (bit-and r need) need) 1 0))))
```

---

## Bounds-Check Elimination and Leaf Codegen

Typed Alien-S closes the gap with `gcc -O3` without disabling safety checks by combining a sound difference-constraint solver during expansion with specialized AIR-L and x86-64/AArch64 leaf codegen:

### Difference-Constraint Bounds Proofs (`a - b <= c`)

- The expander tracks exact mathematical-integer constraints `a - b <= c` over scalar locals, slice lengths (`xa-s-len-NAME`), and `0` (`xa-s-zero`) across `if`, `and`/`or`/`not`, `let`/`let*`, `set!`, and validated inductive `while` steps.
- Recognized idioms include `(sizeof S)`, `(offsetof S f)`, non-wrapping index arithmetic, and `sar`-scaled table entry counts such as `(>= slot (sar (len table) 5))` for 32-byte struct or page-table indexing.
- **Canonical sum atoms, 3-variable exact sum invariants, and Zero-Trip Witness (`src/xa_air_opt_r8.aln`):** Tracks wrapping 64-bit sums of pipe-free locals (`xa-s-sum|a|b`) with the exact signed non-overflow theorem (`0 <= a`, `0 <= b`, `0 <= a +_64 b` implies `a + b <= INT64_MAX`), verifies exact mod-2^64 `a + b == c` loop invariants (`xa-air-rt-s-sum3-after-while`) with loop-invariant bounds, single-increment inner scans, and strict `let`-shadowing/scope checks, and uses post-loop zero-trip returns (`xa-air-rt-s-while-nonzero-trip`) to establish `1 <= bnd` and entry lower bounds.
- A successful checked access establishes bounds facts for subsequent accesses on the same slice; any unproven lower or upper check stays emitted, and sub-64-bit `put*!` value checks are retained unless storing an in-range literal.

### Loop Versioning, Inversion, Unrolling, Hoisting, and Branchless Conditions

- **Nonnegative & bounded-length loop versioning:** An outermost `while` whose remaining guards vanish when slice lengths lie in `[0, 2^62 - 1]` (or monotonic induction variables start `>= 0`) splits on `(!= (shr (or l1 ...) 62) 0)` (and `(< i 0)` for unclamped monotonic IVs). Hostile negative or near-`INT64_MAX` inputs stay on the fully checked slow path, while the fast arm runs guard-free. For module leaves whose body unconditionally reaches a checked slice access before any observable effect, zero-slow-loop lowering replaces the duplicate slow copy with an exact entry/wraparound `bounds` trap.
- **Bottom-tested inversion & 2x read-only scan unrolling (`xa-air-rt-s-try-invert-versioned`, `xa-air-rt-s-try-unroll-2x`):** Eligible loops starting at `0` with non-wrapping `<= bound - K` (`1 <= K <= 4096`) invert into a single pre-entry guard plus a bottom-tested loop. Small pure read-only early-exit stride-`K` scans (`1 <= K <= 4096`) on module leaves ending strictly in `(set! i (+ i K))` additionally unroll 2x (`stride = 2*K`, strictly allowlisted against calls, writes, MMIO, atomics, ISA intrinsics, and `i`-shadowing) before falling into the 1x cleanup loop.
- **Constant-trip & GF(2) LFSR/CRC unrolling:** Constant-bound `<= 8` loop counters seed relevance automatically so fixed-trip bit loops unroll cleanly; 1-bit shift-xor LFSR/CRC loops compose over GF(2) into a single parallel 2-accumulator XOR tree.
- **Range fusion, 1-bit case-fold, and branchless conditions:** Adjacent signed range checks `(or (< e 0) (> e K))` / `(and (>= e 0) (<= e K))` fuse bit-exactly into `(u> e K)` / `(u<= e K)` for `0 <= K <= 2^31 - 1`, 1-bit-differing constant equalities (such as `'e'`/`'E'`) fuse into a single masked compare, `(if c (- 0 x) x)` lowers to branchless `select` (`cmov`), and eager `{0, 2^k}`, `{-1, 1}`, and 3-way `(-1, 1, 0)` conditionals lower branch-free.
- **Freestanding `-O2` AIR-L optimization & constant hoisting:** Freestanding `-O2` leaves run `xa-air-opt-l-mod` (with `"loop-opt"` and `"no-loop-vec"`), hoist non-imm32 `i64` constants out of call-free natural loops and across dominating blocks, fold `mul 10 + add` into 2-cycle `lea` pairs, thread 1-2-instruction `jmp` trampolines, invert top-tested loop preheaders into fallthrough entry guards, and tail-merge duplicate return stubs.

### Backend Leaf Optimizations

- **Address-base reuse:** Checked struct accesses with a variable `base-off` compute `ptr + base` once and fold each constant field offset directly into the ModRM/SIB or `ldur`/`stur` memory operand along dominating guard chains.
- **No-heap-regs (`r12`/`r13`) propagation:** On x86-64, [`xa-be-x64-leaf-call-p`](../src/xa_be_x64_api_b.aln) treats `call-leaf` edges as call-graph leaves so callers of NHR leaves also unlock pinned GC heap registers `r12` and `r13` (and AArch64 unlocks `x26`/`x27`).
- **Intra-module IPRA clobber masks:** Leaves compiled earlier in the same module record the exact caller-saved GPRs and XMM clobber bit (bit 16) their final code writes ([`xa-be-x64-ipra-ir-mask`](../src/xa_be_x64_api_b.aln)), so later callers preserve all untouched caller-saved registers across `call-leaf` without spilling (any unaudited op or untracked XMM write falls back conservatively to the full caller-saved set).
- **Compact `noguard` leaf codegen & layout (`src/xa_be_x64_isel_c.aln`, `src/xa_be_x64_peep.aln`):** 64-bit `bt` bit-test branch fusion (`bt-rr` + `jb`/`jae`), REX-free 32-bit `mov` encoding for low GPRs, volatile-safe R2 store-to-load forwarding, bitfield/byte-store/ALU peepholes, shallow-DAG block ordering (`nb >= 80`), dead callee-saved `push`/`pop` stripping, single-`mov` trampoline tail-merging, compact loop-latch tail-duplication, and 16-byte backedge loop alignment.
- **32-byte hot-leaf alignment (`align32`):** Module-internal leaves align on 32-byte boundaries (and Ring-0 KVM handlers align on 64-byte cache lines) to avoid front-end decode starvation.

---

## Checked MMIO and Hardware Fences

On x86-64 and AArch64, typed leaves access caller-supplied device register mappings through byte slices using explicit volatile MMIO operations (never ordinary `at`, `load-u*`, `put*!`, or `field-get`/`field-put!`):

- **`(mmio-load-u8 regs off)`:** Zero-extended `i64` (`0..255`, 1-byte volatile load).
- **`(mmio-load-u16 regs off)`:** Zero-extended `i64` (`0..65535`, 2-byte aligned volatile load).
- **`(mmio-load-u32 regs off)`:** Zero-extended `i64` (`0..4294967295`, 4-byte aligned volatile load).
- **`(mmio-load-u64 regs off)`:** Raw 64-bit `i64` word (8-byte aligned volatile load).
- **`(mmio-put-u8! regs off val)`:** 1-byte volatile store (`0 <= val <= 255`).
- **`(mmio-put-u16! regs off val)`:** 2-byte aligned volatile store (`0 <= val <= 65535`).
- **`(mmio-put-u32! regs off val)`:** 4-byte aligned volatile store (`0 <= val <= 4294967295`).
- **`(mmio-put-u64! regs off val)`:** 8-byte aligned volatile store (any `i64` bit pattern).

Loads accept `(slice u8)` or `(slice u8 mut)`; writes require `(slice u8 mut)`. Both the slice base address and byte offset `off` must be multiples of the register width, and `len >= width` and `0 <= off <= len - width` must hold. Misalignment, out-of-range offsets, or out-of-range narrow store values trap fail-closed with `bounds` **before** touching the device register. Every valid access emits exactly one little-endian, exact-width volatile AIR-L op (`l.load.vol` / `l.store.vol`) that the compiler can never merge, eliminate, or hoist.

### Hardware Memory Fences

- **`(fence-acq)`:** `lfence` on x86-64; `dmb oshld` on AArch64.
- **`(fence-rel)`:** `sfence` on x86-64; `dmb osh` on AArch64.
- **`(fence-seq)`:** `mfence` on x86-64; `dsb sy` on AArch64.

Use `(fence-acq)` after reading device status before consuming DMA data, and `(fence-rel)` before writing a device doorbell. On x86-64, `sfence` orders stores (including write-combining stores); regular write-back loads stay ordered before later stores under TSO, while `(fence-seq)` (`mfence`) provides a full load/store barrier. On AArch64, `dmb oshld` orders prior loads and `dmb osh` orders loads and stores at Outer Shareable scope; use `(fence-seq)` (`dsb sy`) when full-system completion is required. Synchronization effects propagate transitively across `call-leaf` only for callees that perform MMIO, fences, atomics, or privileged ISA ops.

```lisp
;; VirtIO-MMIO queue doorbell publication (x86-64 & AArch64).
(def notify-queue ((regs (slice u8 mut)) (queue i64)) -> i64
  (fence-rel)
  (mmio-put-u32! regs 80 queue) ;; VirtIO-MMIO QueueNotify at byte offset 0x50
  (return 0))
```

Production ARM64 GICv3 Redistributor and VirtIO-MMIO HAL drivers written entirely in Typed Alien-S live in [`examples/alien_os/unified_a64/a64_hal_leaves.aln`](../examples/alien_os/unified_a64/a64_hal_leaves.aln).

---

## Checked 64-Bit Atomic Slice Operations and ISR Leaves

Typed Alien-S provides naturally 8-byte-aligned 64-bit atomic operations over byte slices on both x86-64 and AArch64:

- **`(atomic-load-acq-u64 s off)`** (`(slice u8)` or `(slice u8 mut)`): Acquire 64-bit load (`mov` + compiler barrier on x86-64 TSO; `ldar` on AArch64).
- **`(atomic-store-rel-u64! s off val)`** (`(slice u8 mut)`): Release 64-bit store (`mov` + compiler barrier on x86-64 TSO; `stlr` on AArch64).
- **`(atomic-cas-u64! s off expected desired)`** (`(slice u8 mut)`): Seq-cst compare-and-swap returning the previous 64-bit word (`lock cmpxchg` on x86-64; baseline ARMv8.0 `ldaxr`/`stlxr` retry loop on AArch64).
- **`(atomic-xadd-u64! s off delta)`** (`(slice u8 mut)`): Seq-cst atomic fetch-add returning the previous 64-bit word (`lock xadd` on x86-64; baseline ARMv8.0 `ldaxr`/`add`/`stlxr` retry loop on AArch64).

Every 64-bit slice atomic enforces 8-byte alignment on both slice base and `off` plus `len >= 8` and `0 <= off <= len - 8`, trapping fail-closed with `bounds` on misalignment or out-of-bounds access. Proven bounds and 8-byte alignment facts reuse cleanly across subsequent operations.

### Checked 32-Bit Lock-Free Atomics and Raw Pointer Atomics

Typed Alien-S also provides six naturally 4-byte-aligned 32-bit lock-free atomics across `x86-64-none`, `aarch64-none`, `aarch64-apple-none`, and hosted `--alien-s` targets (results zero-extend to unsigned `0..0xFFFFFFFF` in `i64`):

- **`(atomic-load-acq-u32 target idx)`** (`(slice u8 [mut])` or `(ptr u32 [mut])`): Acquire 32-bit load (`mov` + compiler barrier on x86-64 TSO; `ldar w` on AArch64).
- **`(atomic-store-rel-u32! target idx val)`** (`(slice u8 mut)` or `(ptr u32 mut)`): Release 32-bit store (`mov` + compiler barrier on x86-64 TSO; `stlr w` on AArch64).
- **`(atomic-cas-u32! target idx expected desired)`** (`(slice u8 mut)` or `(ptr u32 mut)`): Seq-cst 32-bit compare-and-swap returning the previous unsigned 32-bit word (`lock cmpxchg` dword on x86-64; ARMv8.1-A `casal w` or ARMv8.0 `ldaxr`/`stlxr` on AArch64).
- **`(atomic-xadd-u32! target idx delta)`** (`(slice u8 mut)` or `(ptr u32 mut)`): Seq-cst 32-bit atomic fetch-add returning the previous unsigned 32-bit word (`lock xadd` dword on x86-64; `ldaddal w` or `ldaxr`/`add`/`stlxr` on AArch64).
- **`(atomic-fetch-or-u32! target idx mask)`** (`(slice u8 mut)` or `(ptr u32 mut)`): Seq-cst 32-bit atomic fetch-OR returning the previous unsigned 32-bit word (`lock cmpxchg` retry loop on x86-64; `ldsetal w` or `ldaxr`/`orr`/`stlxr` on AArch64).
- **`(atomic-fetch-and-u32! target idx mask)`** (`(slice u8 mut)` or `(ptr u32 mut)`): Seq-cst 32-bit atomic fetch-AND returning the previous unsigned 32-bit word (`lock cmpxchg` retry loop on x86-64; 32-bit `mvn w` + `ldclral w` or `ldaxr`/`and`/`stlxr` on AArch64).

Pointer targets, range rules, and codegen flags:

- **Raw pointer atomics:** All six `*-u32` atomics accept `(ptr u32 [mut])` and all four `*-u64` atomics accept `(ptr u64 [mut])` with element indexing `p[idx]` at `base + idx * sizeof(T)`. Mutating ops require `mut`, element width must match (`u32` vs `u64`), and every call traps fail-closed on `NULL`, misaligned base (`base & 3 != 0` / `base & 7 != 0`), or negative/overflowing `idx`. Slice forms enforce 4-byte/8-byte alignment on both slice base and byte offset `off` (rejecting misaligned literal offsets at compile time for `u32`, while `u64` traps at runtime) plus `0 <= off <= len - w`.
- **Unsigned u32 range-trap vs modulo-`2^32` rules:** `atomic-store-rel-u32!` (`val`) and `atomic-cas-u32!` (both `expected` and `desired`) trap fail-closed on values outside `[0, 0xFFFFFFFF]`, matching `put-u32!` and `ptr-put-u32!` so out-of-range inputs cannot silently truncate into a spurious CAS match. Arithmetic and bitmask RMW ops (`atomic-xadd-u32!`, `atomic-fetch-or-u32!`, `atomic-fetch-and-u32!`) use standard wrapping modulo-`2^32` low-32-bit semantics.
- **AArch64 LSE selection & freestanding `-Os`:** Pass `--a64-lse` or `--no-a64-lse` on AArch64 Typed Alien-S targets to force ARMv8.1-A LSE (`casal`/`ldaddal`/`ldsetal`/`mvn w` + `ldclral`) vs ARMv8.0 LL/SC (`ldaxr`/`stlxr`). Pass `-Os` to optimize freestanding codegen for size (attaching `opt-size`, eliding internal 16-byte loop alignment padding on x86-64, and setting default `--leaf-align` to `1` on x86-64 and `4` on AArch64 instead of `32`); a later `-O1` or `-O2` clears `-Os`.
- **Verification boundary:** Native codegen and post-RA MIR are verified end-to-end via `--verify-ir` (`alien-ir-verify --strict-unpriv`) and [`tests/multi_target/alien_s_u32_atomics_test.aln`](../tests/multi_target/alien_s_u32_atomics_test.aln). Direct Lean 4 extraction (`alien-lean --alien-s`) currently supports 64-bit slice atomics and fails closed on 32-bit atomics and `(ptr u32|u64)` atomic forms.

### Interrupt-Safe Leaves (`(attrs isr)`)

Interrupt service routines declare `(attrs isr)` immediately after `-> i64`:

```lisp
;; Interrupt-safe bitmask counter update: zero red-zone, zero FP/SIMD, full GPR preservation.
(def irq_tick ((counters (slice u8 mut)) (mask i64)) -> i64 (attrs isr)
  (let ((bits i64 (popcnt-swar mask)))
    (return (atomic-xadd-u64! counters 0 bits))))
```

- Statically rejects non-ISR-safe `(popcnt x)` (requiring `(popcnt-swar x)`) and rejects `call-leaf` calls to any leaf lacking `(attrs isr)`.
- On the normal non-trapping path on both x86-64 and AArch64, emits zero red-zone dependency, preserves every clobbered GPR other than the return register (`rax`/`x0`, never touching platform register `x18` on AArch64), and uses strictly integer ALU instructions (zero FP/SIMD state clobber).
- Verified on x86-64 and AArch64 (`qemu-aarch64`) by [`tests/alien_s/run_alien_s_s2_atomics_test.aln`](../tests/alien_s/run_alien_s_s2_atomics_test.aln) (alignment/OOB traps, 4-thread spinlock/xadd contention, GPR preservation, disassembly hygiene, and `alien-ir-verify --strict-unpriv`).

---

## Privileged and ISA Intrinsics

For freestanding OS kernels and bare-metal HALs, Typed Alien-S exposes architecture-gated hardware ISA intrinsics. Every intrinsic lowers to the single privileged AIR-L opcode `l.isa` (`eff = read|write|sync`, `flags = mem-ordered|volatile|privileged`, zero GC safepoints), propagates synchronization effects across `call-leaf`, disables constant loop unrolling, and fails closed on unprivileged AIR modules, wrong architectures, and `wasm32`.

### x86-64 Intrinsics

- **Port I/O** (`port` in `dx` low 16 bits; reads zero-extend to `i64`):
  - `(x64-in8 port)`, `(x64-in16 port)`, `(x64-in32 port)` -> `i64`.
  - `(x64-out8! port val)`, `(x64-out16! port val)`, `(x64-out32! port val)`.
- **Model-Specific Registers:** `(x64-rdmsr msr)` -> `i64` (`(edx << 32) | eax`) and `(x64-wrmsr! msr val)`.
- **Timestamp Counter & Halt:** `(x64-rdtsc)` -> `i64` and `(x64-hlt)`.
- **CPUID** (preserves caller `rbx`): `(let-mv ((eax i64) (ebx i64) (ecx i64) (edx i64)) (x64-cpuid leaf subleaf) ...)` (four zero-extended 32-bit outputs).
- **Hardware RNG with Carry Flag:** `(let-mv ((val i64) (ok i64)) (x64-rdrand) ...)` and `(let-mv ((val i64) (ok i64)) (x64-rdseed) ...)` (`ok = 1` when `CF = 1`, `ok = 0` and `val = 0` on retry).

```lisp
;; Reads 64 bits of hardware entropy via RDRAND with bounded retries and writes to out[0..8).
(def read-hw-entropy ((out (slice u8 mut))) -> i64
  (if (< (len out) 8) (return -1))
  (let ((tries i64 0))
    (while (< tries 16)
      (let-mv ((val i64) (ok i64)) (x64-rdrand)
        (if (= ok 1)
          (progn
            (put-u64! out 0 val)
            (return 1))))
      (set! tries (+ tries 1)))
    (return 0)))
```

### AArch64 Intrinsics

- **Allowlisted System Registers (`(a64-mrs REG)` -> `i64`, `(a64-msr! REG val)`):** Enforced fail-closed at both expansion time and in `alien-ir-verify` (case-insensitive matching; unlisted registers or invalid directions are rejected):
  - **Read-only (`mrs` only):** `CNTVCT_EL0`, `CNTFRQ_EL0`, `MPIDR_EL1`, `ID_AA64ISAR0_EL1`, `RNDR`, `RNDRRS`, `ICC_IAR0_EL1`, `ICC_IAR1_EL1`, `ICC_HPPIR0_EL1`, `ICC_HPPIR1_EL1`, `ICC_RPR_EL1`.
  - **Write-only (`msr` only):** `ICC_EOIR0_EL1`, `ICC_EOIR1_EL1`, `ICC_DIR_EL1`, `ICC_SGI1R_EL1`, `ICC_ASGI1R_EL1`, `ICC_SGI0R_EL1`.
  - **Read-write (`mrs` and `msr`):** `CNTV_CTL_EL0`, `CNTV_CVAL_EL0`, `CNTV_TVAL_EL0`, `ICC_PMR_EL1`, `ICC_BPR0_EL1`, `ICC_BPR1_EL1`, `ICC_CTLR_EL1`, `ICC_SRE_EL1`, `ICC_IGRPEN0_EL1`, `ICC_IGRPEN1_EL1`.
- **Hardware RNG with Validity Flag:** `(let-mv ((val i64) (ok i64)) (a64-rndr) ...)` and `(let-mv ((val i64) (ok i64)) (a64-rndrrs) ...)` (`ok = 1` when `Z = 0`, else `ok = 0` and `val = 0`).
- **Hypervisor & Secure Monitor Calls (SMCCC `x0..x3` -> `x0..x3`):** `(let-mv ((r0 i64) (r1 i64) (r2 i64) (r3 i64)) (a64-hvc0 a0 a1 a2 a3) ...)` (`hvc #0`) and `a64-smc0` (`smc #0`).
- **Wait, Cache Maintenance by VA, and Explicit Barriers:** `(a64-wfi)`, `(a64-dc-cvac addr)`, `(a64-dc-civac addr)`, `(a64-dc-ivac addr)`, `(a64-ic-ivau addr)`, `(a64-dsb-sy)`, `(a64-dsb-ish)`, `(a64-dsb-ishst)`, `(a64-isb)`.

Verified on x86-64 and AArch64 (`qemu-aarch64`) by [`tests/alien_s/run_alien_s_s2_mmio_test.aln`](../tests/alien_s/run_alien_s_s2_mmio_test.aln).

---

## Real-World Leaf Patterns and Verified Performance

Typed Alien-S powers real production data-plane and bare-metal OS leaves across the repository, frequently beating matched `gcc -O3` C11 twins while keeping bounds and alignment checks enabled:

### Proven Authoring Patterns

- **8-byte SWAR zero-byte scanning ([`bench/alien_os/alienhal_s2_leaves.aln`](../bench/alien_os/alienhal_s2_leaves.aln)):** `fdt_walk_64k_s2` peels two 8-byte `load-u64` SWAR zero-byte probes (`(w - 0x0101..01) & ~w & 0x8080..80` + `(shr (ctz m) 3)`) before falling into its loop, beating fair SWAR C11 `-O3` on 64 KiB Device Tree parsing.
- **Zero-spill bitwise-fold validation ([`bench/alien_os/alienfs_s2_leaves.aln`](../bench/alien_os/alienfs_s2_leaves.aln)):** `os_acc_fs_allowed_s2` checks 43 packed `u64` provenance/lease/capability fields by folding XOR/range bits into one accumulator inside small `let` scopes (`<= 4` live registers, zero stack spills).
- **Zero-SIMD constant-time bare-metal cryptography ([`tools/crypto/mldsa65_leaf.aln`](../tools/crypto/mldsa65_leaf.aln)):** Freestanding Stage-1 `cap_mldsa65_verify` (20 `--strict-unpriv` leaves linked into `examples/alien_os/unified_x64/`) compiles with zero SSE/AVX/x87/AMX instructions so Ring-0 boot kernels never touch FPU state.

### Checked-In Benchmarks vs C11 `-O3`, Clang `-O3`, and Rust `#![no_std]` `-O3` (`AMD EPYC Genoa`, x86-64)

- **Canonical bare-metal byte-slice suite ([`bench/alien_s/results.json`](../bench/alien_s/results.json), [`bench/alien_s/README.md`](../bench/alien_s/README.md), 5/5 bit-exact parity, `--verify-ir`):**
  - `cmp_bytes` (256 B): **13.95 ns** (`18.35 GB/s`) vs Clang `14.94 ns`, GCC `16.06 ns`, Rust `20.74 ns` (**1.07x to 1.49x** faster).
  - `eq_bytes` (256 B): **10.17 ns** (`25.16 GB/s`) vs Clang `13.95 ns`, GCC `15.89 ns`, Rust `20.58 ns` (**1.37x to 2.02x** faster).
  - `find_byte` (256 B): **22.20 ns** (`11.53 GB/s`) vs Clang `26.79 ns`, GCC `26.92 ns`, Rust `28.97 ns` (**1.16x to 1.31x** faster).
  - `scan_dec_exp` (10 B batch): **5.94 ns** (`168.24 Mcalls/s`) vs Clang `6.33 ns` (**1.05x** faster), Rust `6.75 ns` (**1.14x** faster), and GCC `5.68 ns` (within 0.27 ns).
  - `crc32c_sw` (256 B, zero LUT): **1,271.98 ns** (`201.26 MB/s`) vs Rust `1,476.73 ns` (**1.16x** faster), Clang `1,583.94 ns` (**1.24x** faster), GCC `2,994.74 ns` (**2.35x** faster).
  - **Compiled `.text` footprint:** **1,295 B** on `x86-64-none -O2` (`0` undefined symbols, 60 B smaller than Rust `no_std -O3` `1,355 B` which pulls `2` panic relocations) and **1,340 B** on `aarch64-none -O2`; GCC `-O3` `1,243 B`, Clang `-O3` `995 B`.
- **Ring-0 KVM microkernel syscalls ([`bench/alien_os/kvm/results.json`](../bench/alien_os/kvm/results.json)):**
  - Beats bare-metal GCC `-O3` on all 5 functional Ring-0 workloads: `cap_check` (**49.12** vs `53.63 cyc`), `pte_map` (**48.72** vs `52.24 cyc`), `ipc_send_recv` (**97.10** vs `101.83 cyc`), `frame_alloc_free` (**109.63** vs `115.37 cyc`), and `cap_mint_check_revoke` (**140.75** vs `143.70 cyc`); the `null` round-trip control is at parity (`55.73` vs `55.78 cyc`).
  - Hardware-isolated CR3+PCID multi-domain vs Linux ([`kvm_md_results.json`](../bench/alien_os/results/kvm_md_results.json)): IPC **261.6 ns** (**9.28x** faster than Linux `pipe2`, parity with bare-metal C `261.7 ns` at `10/27` paired wins) and hardware `#PF` fault + domain respawn **914.5 ns** (**106.9x** faster than Linux `fork`+`waitpid`, `#1` vs bare-metal C `918.4 ns` at `17/27` paired wins).
- **SMP + VirtIO-Net direct leaves ([`bench/alien_os/results/smp_net_results.json`](../bench/alien_os/results/smp_net_results.json)):**
  - Beats the matched hardened C11 `-O3` twin across all 7 direct-call leaf workloads (`arp`, `http_get`, `rpc_add`, `sched_tick`, `udp_echo_64`, `udp_echo_1472`, `udp_echo_64_x32`).
- **HW-HAL data-plane leaves ([`bench/alien_os/alienhal_results.json`](../bench/alien_os/alienhal_results.json)):**
  - `nvme_4k_qd1`: **38.69 ns** p50 vs C11 `-O3` `47.00 ns` (**1.21x** faster).
  - `fdt_64k`: **11.75 us** p50 vs C11 `-O3` `12.83 us` (**1.09x** faster).
  - `acpi_walk`: **0.30 us** p50 vs C11 `-O3` `0.33 us` (**1.10x** faster).
  - `timepage_seqlock`: **2.08 ns** p50 (within 2% of C11 `-O3` `2.04 ns`, C leads).
- **AlienFS storage & access leaves ([`bench/alien_os/alienfs_results.json`](../bench/alien_os/alienfs_results.json), 5/5 #1 vs GCC `-O3`, 40 Lean 4.36.0 proofs in [`AlienFsS2Proofs.lean`](../bench/verify/alien_s/AlienFsS2Proofs.lean)):**
  - `cow_snapshot_pin`: **5.64 ns** vs GCC `-O3` `6.64 ns` (**1.18x** faster).
  - `os_acc_fs_allowed`: **11.56 ns** vs GCC `-O3` `12.38 ns` (**1.07x** faster).
  - `aoslog_frame_verify`: **88.43 ns** vs GCC `-O3` `93.84 ns` (**1.06x** faster).
  - `hot_log_append`: **9.15 ns** vs GCC `-O3` `9.61 ns` (**1.05x** faster).
  - `hot_log_read_4k`: **698.63 ns** vs GCC `-O3` `700.58 ns` (**1.00x**, parity at the 2,048-cycle FNV-1a latency floor).

---

## Compilation Pipeline, Runtime Integration, and Verification

### How Typed Alien-S Lowers Through AIR-L

```text
Ordinary Alien  ──► AIR-H ─── legalize ──┐
                                         ├─► AIR-L ──► MIR / RA / ASM ──► ELF / Mach-O / KVM
Typed Alien-S   ──► Alien-S v2 `routine` ┘
```

[`xa-air-rt-s-expand`](../src/xa_air_rt_expand.aln) (single runtime leaves) and [`xa-air-rt-s-expand-mod`](../src/xa_air_rt_expand.aln) (multi-leaf modules) validate the typed surface subset, run difference-constraint BCE and loop versioning, split slice parameters into `(base, len)` ABI words, and emit ordinary portable Alien-S v2 `routine` forms. The standard runtime lowerer ([`xa_air_rt.aln`](../src/xa_air_rt.aln)) lowers those forms to AIR-L, and the existing x86-64 and AArch64 backends select instructions, allocate registers, and encode machine bytes with zero separate backend.

### Runtime Core Leaves & x86-64 Template Shards

Typed Alien-S already implements hot portable runtime routines shared across all native builds:

- **Byte & string primitives ([`xa_air_rt_w1_data.aln`](../src/xa_air_rt_w1_data.aln)):** `rt_w1d_cmp_bytes` (unsigned lexicographic comparator for `map-keys` strings, symbols, and slices), `rt_w1d_eq_bytes_raw` (slice/string equality), and `rt_w1d_find_byte_raw` (`u8-vec-find`).
- **Numeric scanning ([`xa_air_rt_w1_num.aln`](../src/xa_air_rt_w1_num.aln)):** `rt_w1n_scan_dec_exp` (shared by Eisel-Lemire `rt_el_scan` and `rt_f64_parse_exact`; verified by [`tests/alien_s/run_alien_s_num_selftest.aln`](../tests/alien_s/run_alien_s_num_selftest.aln)).

On x86-64, all portable runtime routines (including Typed Alien-S runtime leaves) are preassembled into template shards read by [`src/xa_air_rt_x64_tmpl.aln`](../src/xa_air_rt_x64_tmpl.aln). After editing a runtime leaf, regenerate shards with `make templates` and check freshness with `make templates-check`; AArch64 builds lower reachable runtime routines directly during compilation.

### Machine-IR Verification (`--strict-unpriv`) and Fuzzing Gates

Every unprivileged Typed Alien-S systems module is checked mechanically by `build/alien-ir-verify --strict-unpriv` ([`tools/xa_ir_verify.aln`](../tools/xa_ir_verify.aln), [`tools/ir_verify/xa_irv_mir_policy.aln`](../tools/ir_verify/xa_irv_mir_policy.aln)), which enforces:

- Zero GC safepoints, zero `val`/tagged-heap operations, zero allocation, and zero forbidden runtime/FFI/capability calls (external `extern-leaf` calls fail closed unless explicitly authorized via `--allow-extern-leaf`, and every allowlisted symbol is part of the TCB).
- Fail-closed rejection of privileged ISA opcodes (`in`/`out`, `rdmsr`/`wrmsr`, `hlt`, AArch64 system instructions) in unprivileged dumps.
- Frame, callee-saved register, and jump-table bounds discipline across both x86-64 and AArch64 (tested against 1,058 x86-64 and 874 AArch64 negative exploit fixtures in `alien-ir-verify --self-test`).
- For freestanding linked KVM/bare-metal images, build drivers additionally audit final linked `.alien.leaves` bytes against expected symbol maps, zero indirect calls, zero constant-pool leaks, and zero unexpected SIMD/FP opcodes.

Verified leaf & fuzz coverage across the repository:

- **Differential fuzzing against C references (x86-64 & AArch64):**
  - [`tests/run_alien_s_s1_fuzz.aln`](../tests/run_alien_s_s1_fuzz.aln): differentially fuzzes all arithmetic, bit, slice, struct, trap-boundary, and BCE forms against [`tests/alien_s_s1_fuzz_ref.c`](../tests/alien_s_s1_fuzz_ref.c).
  - [`tests/alien_s/run_alien_s_s2_p1c_fuzz.aln`](../tests/alien_s/run_alien_s_s2_p1c_fuzz.aln): differentially fuzzes 2,048 generated leaves exercising checked MMIO, fences across `call-leaf` chains, loop versioning/hoisting, read-modify-write, proven-nonzero `tzcnt`, and eager conditions.
  - [`tests/alien_s/run_alien_s_s2_atomics_test.aln`](../tests/alien_s/run_alien_s_s2_atomics_test.aln) and [`tests/alien_s/run_alien_s_s2_mmio_test.aln`](../tests/alien_s/run_alien_s_s2_mmio_test.aln): verify checked 64-bit atomics, `(attrs isr)` hygiene, MMIO alignment traps, and privileged x86-64/AArch64 ISA intrinsics.
- **Production `--strict-unpriv` bare-metal leaf suites (both x86-64 & AArch64):**
  - Layer-0 OS self-test ([`tests/alien_s/run_alien_s_os_selftest.aln`](../tests/alien_s/run_alien_s_os_selftest.aln)): **31/31** leaves.
  - K1 Ring-0 syscall microkernel ([`bench/alien_os/kvm/README.md`](../bench/alien_os/kvm/README.md)): **28/28** leaves.
  - K4 1,000-domain density KVM ([`bench/alien_os/density/README.md`](../bench/alien_os/density/README.md)): **9/9** leaves.
  - SMP + VirtIO-Net guest ([`alien-os-smp-net.md`](designs/os/alien-os-smp-net.md)): **45/45** leaves.
  - Boot image & Stage-1 KVM ([`os-boot.md`](os-boot.md), [`stage1_kvm_leaves.aln`](../examples/alien_os/boot_stage1/stage1_kvm_leaves.aln), [`alien-os-boot-pkg-keystore-design.md`](designs/os/alien-os-boot-pkg-keystore-design.md)): **33/33** kernel + **3/3** user leaves, plus **13/13** freestanding Stage-1 TPM 2.0 CRB MMIO leaves (`149,632 B` / `~146 KiB` fixture peak RAM).
  - Hardware Desktop compositor (`examples/alien_os/desktop_hw/desktop_hw_leaves.aln`): **11/11** leaves (`5` decision + `6` compositor/strip) on x86-64 and AArch64.
  - Unified Capstone & AArch64 HAL ([`a64_hal_leaves.aln`](../examples/alien_os/unified_a64/a64_hal_leaves.aln), [`alien-os-hw-hal-design.md`](designs/os/alien-os-hw-hal-design.md)): **60/60** unprivileged + **6/6** privileged x86-64 leaves, **20/20** freestanding `cap_mldsa65_verify` PQ leaves, and **13** AArch64 GICv3/VirtIO-MMIO HAL leaves (`8` `--strict-unpriv` + `5` privileged D4a).

### Freestanding Bare-Metal Targets & Direct Lean 4 Extraction

Both freestanding bare-metal compilation and direct mechanized Lean 4 extraction are built directly into the native toolchain (full architecture and invariants in [`alien-s-freestanding-lean-design.md`](designs/compiler/alien-s-freestanding-lean-design.md)):

- **First-class freestanding & native Typed Alien-S targets (`x86-64-none`, `aarch64-none`, `aarch64-apple-none`, `wasm32-none`, and `--alien-s --target ... --out-obj`):**
  - Compile Typed Alien-S modules directly via `build/alien --target x86-64-none`, `--target aarch64-none`, `--target aarch64-apple-none` (ARM64 Mach-O64 `.o`), `--alien-s --target wasm32-none [--lib --freestanding] --out-obj <path.o>` (standard LLVM WebAssembly relocatable `.o` with `linking` v2 + `reloc.CODE` + per-constant `.rodata.<sym>` segments, linkable directly by `wasm-ld --gc-sections` alongside Clang/Rust `.o` files with `0` Wasm imports, `0` `memory.grow`, `0` GC, and exact Clang Wasm32 C-ABI parity: pointer = `i32`, slice = `(i32, i64)`, `i64`/`u64` = `i64`, `env.__stack_pointer` imported only when `local-buf` is used), or `--alien-s --target aarch64-apple-{darwin,ios,ios-sim} --out-obj [--minos ...]` and `--alien-s --target aarch64-linux-android --out-obj [--android-api ...]` with zero hosted runtime, zero libc, zero TLS (`gs:` / `x28`), zero Apple/Android `x18` (the compiler forbids `x18` reads and writes while the standalone MIR verifier checks `x18` writes), zero external assembler/linker, and zero per-example compiler-concatenation glue.
  - On `wasm32-none`, leaf `local-buf` functions (no `call-leaf`) compute their local frame directly from `env.__stack_pointer - fsz` without mutating `env.__stack_pointer` (matching Clang leaf frames: `0` bytes leaked on caught traps); non-leaf `local-buf` functions commit `env.__stack_pointer` across calls and restore it on both normal returns and direct explicit traps. Hosts that catch `WebAssembly.RuntimeError` from any callee (even one call level deep) inside a non-leaf `local-buf` frame or from unrelated Wasm engine memory faults and reuse the instance must follow standard Wasm C ABI stack-pointer reset semantics (saving/restoring exported `__stack_pointer` or re-instantiating, matching Clang non-leaf frames). All compiler-checked bounds, NULL-ptr, arithmetic, and 32-bit effective-address wraparound guards (for both literal and dynamic offsets) dispatch through `--trap-mode`, whereas unrelated engine-level memory faults trap directly in the Wasm engine. A slice with a valid length does not implicitly check its base pointer for NULL, and linear address `0` is mapped in WebAssembly so dereferencing a NULL-base slice does not inherently trap; callers requiring NULL rejection must check `(slice-null? s)` explicitly (whereas `(ptr T)` performs explicit NULL checks routed through `--trap-mode`). Functions exceeding Wasm's 50,000-local engine limit fail closed at compile time.
  - Supports both 2-word borrowed slices (`(slice u8)` / `(slice u8 mut)`, with `len` and memory-safe `(slice-null? s) -> bool` null-base checks on byte slices, plus opt-in `(slice f32 [mut])` and `(slice f64 [mut])` under `--allow-fp-simd` on native x86-64/AArch64; `_len` on `(slice f32|f64 [mut])` is an **element count** of `float`/`double` elements, NOT bytes, while `(slice u8 [mut])` remains a byte count) and 1-word null-checked raw C pointers (`(ptr u8|u16|u32|u64|i64 [mut])`, plus opt-in `(ptr f32 [mut])` and `(ptr f64 [mut])` under `--allow-fp-simd` on native x86-64/AArch64, trapping on `NULL` with zero bounds metadata beyond non-null, strictly element-width matched to `ptr-load-*` / `ptr-put-*!` / `load-*` / `put-*!`, element-indexed `p[idx]` at `base + idx * sizeof(T)` trapping on negative or overflowing `idx`, plus `ptr-null?`, `ptr-addr`, and `call-leaf` mut-to-ro narrowing).
  - **Opt-in unboxed FP & portable `v128` SIMD (`--allow-fp-simd`):**
    - Off by default and always rejected in `(attrs isr)` leaves at both compile time and independent `alien-ir-verify --strict-unpriv` (even when `--allow-fp-simd` is passed).
    - Enables unboxed `f32`/`f64` scalar parameters, return types (`-> f32`, `-> f64`, up to 8 FP ABI registers on SysV AMD64 `XMM0..XMM7` and AAPCS64 `V0..V7`), `let`/`let*` locals, float literals (`0.0`, `1.5`, `-3.25`, `(f32 1.5)`, `(f64 1.5)`), arithmetic/math (`f32+`/`-`/`*`/`/`/`-neg`/`-abs`/`-min`/`-max`/`-sqrt` and `f64*`), NaN-safe ordered comparisons returning `i64` `0`/`1` (`f32-eq`/`-ne`/`-lt`/`-le`/`-gt`/`-ge` and `f64*`), conversions and bitcasts (`f32->f64`, `f64->f32`, `i64->f32`, `f32->i64`, `i64->f64`, `f64->i64`, `f32->bits`, `bits->f32`, `f64->bits`, `bits->f64`), checked scalar loads/stores (`load-f32`, `put-f32!`, `load-f64`, `put-f64!`, `ptr-load-f32`, `ptr-put-f32!`, `ptr-load-f64`, `ptr-put-f64!`), and C99/C++20 `--emit-header` `float`/`double` prototypes (noting element-count `_len` for `(slice f32|f64)`).
    - Semantics notes: `f32-min`/`f32-max` and `f64-min`/`f64-max` follow `a < b ? a : b` / `a > b ? a : b` (matching baseline SSE2 `minss`/`maxss`/`minsd`/`maxsd` and AArch64 `fcmp+fcsel`; on NaN or signed-zero ties the second operand is returned); `v128-f32x4-hsum` accumulates all 4 lanes left-to-right in `f64` precision before narrowing to `f32`; `i64->f32` and `f32` float literals round through `f64` first (exact for integers `|n| <= 2^53` and binary-exact literals, with double rounding possible near `f32` half-ULP midpoints).
    - Enables portable 128-bit baseline SSE2 (x86-64) and NEON (AArch64 ELF64 + Mach-O64) `v128` SIMD locals (`v128`, `f32x4`, `u8x16`) with bounds-checked 16-byte `load-v128`/`put-v128!` (and explicit `-f32`/`-u8` variants) on `(slice u8|f32 [mut])` and `(ptr u8|f32 [mut])`, `v128-splat-f32`, `v128-splat-u8`, `v128-f32x4-{add,sub,mul,min,max,extract,hsum}`, and `v128-u8x16-{add-sat,sub-sat,and,or,xor,min,max}` (lowering to `paddusb`/`psubusb` on x86-64 and `uqadd.16b`/`uqsub.16b` on AArch64 with zero `.rodata` constant pools, zero libc math calls, zero `gs:`, and zero `x18`/`x28`). On `wasm32-none`, `--allow-fp-simd` enables `popcnt` while unboxed `f32`/`f64`/`v128` fail closed.
  - Emit relocatable ELF64, Apple ARM64 Mach-O64, or LLVM Wasm32 `.o` objects (`--out-obj`), standalone W^X callable ELF64 leaf containers (`--out-elf` with `--base-addr`, `--phys-addr`, `--entry` on ELF64 `*-none` targets only), position-independent flat machine-code binaries (`--out-bin` on native `*-none` targets only), freestanding C99/C11/C++20 headers (`--emit-header`, with `const uint8_t *<name>_base, int64_t <name>_len` for `(slice u8)` and `uint8_t *<name>_base, int64_t <name>_len` for `(slice u8 mut)`, opt-in `--header-size-t` on 64-bit native targets emitting `size_t <name>_len` with `+0 B` object parity and a C11/C++11+ `sizeof(size_t) == sizeof(int64_t)` check for `-Wconversion`/`-Wsign-conversion` callers -- callers must pass lengths in `0..INT64_MAX`, as values `> INT64_MAX` are reinterpreted as negative `int64_t` where checked element/subslice/wipe/crc accesses trap fail-closed with zero OOB reads/writes while `(len s)` observes a negative value and `(< i (len s))` loops run 0 times and return normally -- and a built-in C99/C11/C23/C++20/GNU denylist rejecting keywords, `std`, `linux`/`unix`, `<stdint.h>`/`<stddef.h>` including `unreachable`, standard-library functions including `<math.h>`/`<complex.h>` `f`/`l` variants, common standard-header macros/types such as `assert`/`EOF`/`FILE`/`INT_MAX`, and `__`; use `--sym-prefix` for portable collision-free exports against platform/third-party headers), deterministic JSON/S-exp symbol/relocation/SHA-256 manifests (`--emit-symmap`), and canonical post-RA MIR dumps (`--emit-mir` on x86-64/AArch64) in a single invocation. Mach-O targets (`aarch64-apple-none` and hosted `--alien-s --target aarch64-apple-{darwin,ios,ios-sim}`) emit Mach-O64 `.o` via `--out-obj` (`aarch64-apple-none` also accepts `--out-bin`; `--out-elf` is rejected on all Mach-O targets, and hosted `--alien-s` targets reject both `--out-bin` and `--out-elf`). `wasm32-none` emits relocatable Wasm32 `.o` via `--out-obj` (accepting `--lib`, `--freestanding`, `--hidden`, `--emit-header`, `--emit-symmap`, `--trap-mode`, `--sym-prefix`, `--quoted-def`, `--allow-fp-simd`, `-O1`/`-O2`/`-Os`, and failing closed on `--out-elf`, `--out-bin`, `--section`, `--leaf-align`, `--header-size-t`, `--allow-priv-isa`, `--emit-mir`, `--verify-ir`, MMIO, atomics, hardware I/O fences, `(attrs isr)`, and hosted `wasm32`/`wasm32-wasi` targets).
  - Support `--quoted-def <d1,d2,...>`, `--section <name>`, `--sym-prefix <pfx>`, `--leaf-align <1|4|16|32|64>`, `--trap-mode <inline|extern|sym:NAME>`, `--hidden` (marks public `def` exports `STV_HIDDEN` on ELF64, `N_PEXT` private external on Mach-O64, or `WASM_SYM_VISIBILITY_HIDDEN` on `wasm32-none` with `--out-obj`, while `def-` private helpers stay `STB_LOCAL` / non-external `N_SECT` / `WASM_SYM_BINDING_LOCAL` and are omitted from `--emit-header`), `--header-size-t` (with `--emit-header` on 64-bit native targets), opt-in `--allow-priv-isa` and `--allow-fp-simd`, and full Tier-B MIR verification via `--verify-ir` (invoking `build/alien-ir-verify --target <target> --strict-unpriv [--allow-priv-isa] [--allow-fp-simd]` on native targets before atomic publication; see [`multi-target.md`](multi-target.md) and [`cli-and-tooling.md`](cli-and-tooling.md)).
- **Direct mechanized Lean 4 extraction (`build/alien --lean --alien-s` and `build/alien-lean --alien-s`):**
  - Translates Typed Alien-S modules and standalone portable runtime leaves directly into Init-only Lean 4 (`AlienSModel.lean`, three-way `SRes` outcomes, `Flow`, unified stepped `IoEnv` device/ISA transaction traces, checked RAM/struct/MMIO/atomic semantics, and `(attrs isr)` discipline) with byte-exact `--check` drift detection and `--verify-lean` elaboration checks.
  - Supports `--file` + `--quoted-def`, multi-source `--source <path[:defs]>`, `--standalone-leaves`, `--roots`, `--emit-prelude` / `--import-prelude` / `--prelude-module`, `--mmio-model <trace|ram>`, `--isa-oracle <x86-64|aarch64>` (auto-forwarded from `--target *-none` on `build/alien --lean --alien-s`), and `--model-unchecked-as-checked`. Note: `alien-lean --alien-s` currently fails closed on 32-bit atomics (`atomic-*-u32*`) and `(ptr u32|u64)` atomic forms.
  - Backs the Init-only extracted Lean 4 proof suites under `bench/verify/alien_s/`, extending [`os-formal.md`](os-formal.md) and [`alien-os-formal-extract.md`](designs/os/alien-os-formal-extract.md).

```bash
# Compile AArch64 HAL Typed Alien-S leaves to a relocatable ELF64 object + C header + strict MIR verification
build/alien --target aarch64-none --allow-priv-isa \
  --file examples/alien_os/unified_a64/a64_hal_leaves.aln \
  --quoted-def xa-a64-hal-all-src \
  --out-obj /tmp/a64_hal.o --emit-header /tmp/a64_hal.h \
  --emit-symmap /tmp/a64_hal.json --verify-ir

# Emit the shared Init-only AlienSModel.lean prelude and extract AArch64 HAL leaves to Lean 4
build/alien --lean --alien-s --emit-prelude --out /tmp/AlienSModel.lean
build/alien --lean --alien-s --target aarch64-none \
  --file examples/alien_os/unified_a64/a64_hal_leaves.aln \
  --quoted-def xa-a64-hal-all-src --module ExtractedA64Hal \
  --import-prelude --mmio-model trace --out /tmp/ExtractedA64Hal.lean
# Verify 0-byte extraction drift against the existing file
build/alien --lean --alien-s --target aarch64-none \
  --file examples/alien_os/unified_a64/a64_hal_leaves.aln \
  --quoted-def xa-a64-hal-all-src --module ExtractedA64Hal \
  --import-prelude --mmio-model trace --out /tmp/ExtractedA64Hal.lean --check

# Extract standalone portable runtime leaves into Init-only Lean 4
build/alien --lean --alien-s --standalone-leaves --import-prelude \
  --source src/xa_air_rt_w1_data_hamt_a.aln:xa-air-rt-w1d-cmp-bytes-routine,xa-air-rt-w1d-eq-bytes-raw-portable \
  --source src/xa_air_rt_w1_data_pvec.aln:xa-air-rt-w1d-find-byte-raw-routine \
  --source src/xa_air_rt_w1_num.aln:xa-air-rt-w1n-scan-dec-exp-routine \
  --module ExtractedRuntimeLeaves --out /tmp/ExtractedRuntimeLeaves.lean
```
