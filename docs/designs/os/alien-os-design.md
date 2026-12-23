<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/alien-os-icon-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../../assets/alien-os-icon.svg">
    <img src="../../assets/alien-os-icon.svg" alt="AlienOS icon" width="44">
  </picture>
</p>

# AlienOS: Capability-Actor Microkernel Architecture, Typed Alien-S Evolution, MIR Verifier Hardening & Wasm32 Prototype Design

- **Status**: Approved v2.1 (unanimous cross-model convergence).
- **Scope**: clean-slate OS on a full Alien stack (Section 2); Phase S1 **Typed Alien-S** upgrades (Section 3, plus `docs/alien-s.md`, `tests/alien_s/`, `tests/alien_s_*`); Phase V1 **`alien-ir-verify`** hardening (Section 4: `tools/ir_verify/`, `src/xa_comp_mod_mprelude.aln`, `docs/internals.md`); prototype (Section 5: `examples/alien_os/`, `tests/alien_s_os_selftest.aln`, **`--target wasm32-web`** demo).
- **App API & SDK**: Tier 1 `os` / Tier 2 `os.sys` over the 15 Layer-0 syscalls of Section 2.2, the reference microkernel driver, kernel-service ABI and host adapter are specified in [`docs/os.md`](../../os.md); sample apps `app-cat`, `app-pipe`, `app-monitor` run in the Section 5 shell and Wasm demo via `apps` and `run <app> [args]`.
- **Hardware KVM Guests & Formal Verification** (checked S2 MMIO/fences, 8/16-bit checked MMIO & privileged ISA intrinsics; K1/K3/K4 in Section 5.1):
  - [`docs/os-boot.md`](../../os-boot.md) (Ring-3 ELF64 + AlienFS + warm replay), [`docs/designs/os/alien-os-smp-net.md`](alien-os-smp-net.md) (1-4 vCPU SMP + VirtIO-Net), [`examples/alien_os/unified_x64/README.md`](../../../examples/alien_os/unified_x64/README.md) (SMP + XSAVE + ELF64 spawn + VirtIO-Blk/Net/GPU 2D/Input + 32-slot `CapHandle`).
  - [`docs/os-formal.md`](../../os-formal.md) (Init-only Lean 4.36.0 proofs: 38/38 headline invariants, 215 public / 389 total theorems, 0 `sorry`) and [`docs/designs/os/alien-os-formal-extract.md`](alien-os-formal-extract.md) (extracted S1 refinement & SMP proofs).
- **Verified OS Subsystems** (on `lib/os/sys.aln`): [`docs/designs/os/alien-fs-proven-access-design.md`](alien-fs-proven-access-design.md) (`AOSP1`, `make verify-alienfs`), [`docs/designs/os/alien-os-hw-hal-design.md`](alien-os-hw-hal-design.md) (`AOSH1`, `DevOutcome`, `make verify-alienhal` / `make test-os-hal`).
  - [`docs/designs/os/alien-os-boot-pkg-keystore-design.md`](alien-os-boot-pkg-keystore-design.md) (`AOSC`, `make verify-alienboot`), [`docs/designs/os/alien-os-desktop-shell-design.md`](alien-os-desktop-shell-design.md) (`AOSD1`, domains 14..17, `make verify-os-ui` / `make test-os-desktop`), [`docs/designs/os/alien-os-networking-design.md`](alien-os-networking-design.md) (`AOSN1`, `make verify-aliennet`).
- **Core Alien Impact**: no runtime regressions (measured before merge); zero new external dependencies; strict Wave R0 size caps (`max-waivers 0`); exact Stage-2 == Stage-3 fixed point.

## 1. Motivation, Architectural Thesis, Threat Model & Non-Goals

### 1.1 Architectural Thesis

- A POSIX monolithic kernel in high-level Alien fights the language (61-bit tagged fixnums, copying GC, safepoints, boxed structs, hosted PAL). A capability + actor microkernel on two tiers fits it: Typed `Alien-S` (`noguard` `AIR-L`, unboxed 64-bit scalars, zero GC/implicit allocation, BCE) for the kernel; high-level Alien (`--strict-types`, linear `!T`, effects `!io`/`!ffi`/`!pure`, ACR actors, Lean 4 `--verify`, `alien-ir-verify`) for services.
- Alien owns its toolchain (`AIR-H -> AIR-L -> x86-64 / AArch64 / Wasm32`, zero LLVM/GCC/libc), so the OS controls calling conventions, trap frames, per-CPU registers and image layout; linear `!T` turns Linux `MREMAP_DONTUNMAP` zero-copy move into a page-ownership transfer syscall; `crypto`, `acr_tls`, `acr_quic`, `db`, `acr_http`, `touch` seed userspace.

### 1.2 Threat Model

- **In scope:** faulty/compromised drivers (crashes, leaks, rogue DMA, OOB access); distrusting domains attempting unauthorized syscalls, capability forgery/escalation, or use-after-move on IPC buffers; `Alien-S` leaf memory bugs (slice OOB, negative-index offset bypass, read-only slice mutation, allocation/GC safepoints).
  - Adversarial or miscompiled unprivileged x86-64 MIR jumping outside a jump table (`xjtbl_*`), calling `rt_pal_*`, `rt_gc_run`, `rt_w1s_*`, `rt_acr_reactor_*`, or passing forged frame/TC/code-label pointers.
- **Non-goals:** POSIX binaries, `fork()`, `/proc` / `ioctl`; GC-managed Alien in Ring-0/EL1 ISRs or frame allocators; dropping MMU/IOMMU isolation on Day 1 (language-only SIPs wait for Layer 2); general hardware bring-up (ACPI/PCI, firmware), freestanding `*-none` targets, atomic slice ops, ISR calling conventions (follow-up); physical side channels (DPA, EM, speculation beyond architectural isolation); CompCert-level verification of all optimizer passes.

## 2. Three-Layer AlienOS Architecture

Targets `x86-64`, `AArch64`, `Wasm32`, zero `libc`:
- **`LAYER 2` Verified-MIR SIPs (future, optional):** Section 2.3; in-address-space linear `!T` handoff (zero copies, no cross-address-space TLB shootdown).
- **`LAYER 1` MMU + IOMMU domains (ACR):** Init & Supervisor (`cap` / restart), Drivers (`UART`, Timer, `Net`), Storage (`RamFS`, `AlienDB`), Shell & UI (`os`, `touch`), linked by Layer-0 IPC rings over the `~15`-syscall PAL with zero-copy `!u8-vec` / `!dma-buf` transfer (Section 2.2).
- **`LAYER 0` Typed `Alien-S` microkernel (`~10-25 KLOC`, zero GC):** Section 2.1. **`VERIFICATION & WASM32`:** `alien-ir-verify` (Section 4), Lean 4, `Stage-2 == Stage-3`, and the same model on `wasm32-web` (Section 5.3).

### 2.1 Layer 0: Tiny Bare-Metal `Alien-S` Microkernel

- Typed `Alien-S` plus minimal ISA/trap shims (`iretq`/`eret`, `cr3`/`ttbr`, `swapgs` on x86-64 / `TPIDR_EL0` & `TPIDR_EL1` on AArch64, port/MSR access); **zero GC, zero heap allocation on trap paths, `noguard` leaves, statically bounded call depth** (no `val` tags, BigInt promotion or `xa-try` unwinding).
- **Core Kernel Objects (4 primitives)**:
  1. **Physical Frame Allocator**: bitmap of 4 KiB pages via `ctz`/`clz` on 64-bit words; per frame: owning `domain_id`, pin/DMA refcount, linear transfer state.
  2. **Address Space & IOMMU Domain**: page tables (`PTE` 64-bit bitfields, `R/W/X/USER/NX/DMA`) and pinned, physically contiguous non-GC DMA slabs (`!dma-buf`).
  3. **Object Table & Capability Table (Explicit Lineage & ABA-Free Epochs)**:
     - Kernel `ObjectTable` (by `obj_id`: `obj_epoch:u64`, `kind:u16`, `state:u16`, `owner_dom:u32`) holds authoritative **64-bit monotonic epochs**; saturation (`UINT64_MAX`) permanently retires the object, failing closed (no ABA resurrection).
     - Per-domain `CapTable` slots (`CapSlot`: `obj_id:u64`, `obj_epoch:u64`, `rights:u32`, `slot_epoch:u32`, `kind:u16`, `flags:u16`). **Derivation** adds a slot on the same `(obj_id, obj_epoch)` with `child_rights = parent_rights & mask`, requiring `GRANT` on the parent.
     - O(1) *per-object revoke-all* increments `ObjectTable[obj_id].obj_epoch` (all caps fail next lookup: `cap.obj_epoch != obj.obj_epoch`); O(1) *per-slot revoke* clears one `CapSlot` and bumps `slot_epoch` (retiring the slot fail-closed at `UINT32_MAX`). Subtree (CDT) revocation is omitted from Layer 0 v1 to stay O(1) and bounded-memory.
  4. **Zero-Copy Linear IPC Ring** (power-of-two, `IpcRingHdr` + `IpcDesc`): sending a linear page unmaps it from the sender MMU (and IOMMU if DMA-mapped), runs SMP **TLB shootdown** + **IOMMU IOTLB invalidation**, waits for **DMA quiescence** (pin refcount == 0), then maps it into the receiver and publishes the descriptor. Later sender access hits a moved-tombstone PTE and raises a domain-visible `ERR_MOVED` trap (typed Alien also rejects it statically via `!T`).

### 2.2 Layer 1: Hardware-Isolated Actor Domains & Cross-Domain Transport

- A **Domain** is an MMU/IOMMU boundary with its own address space, `CapTable` and quotas, running the normal **ACR runtime** (`src/xa_acr_runtime*.aln`: workers, TCs, per-actor heaps, mailboxes, supervision) over a ~15-syscall **AlienOS PAL** replacing host syscalls in `src/xa_air_rt_pal*.aln`:
  - `os_mem_alloc_pages`, `os_mem_unmap`, `os_dma_alloc_pinned`, `os_cap_derive`, `os_cap_revoke`, `os_cap_inspect`, `os_ipc_send_move`, `os_ipc_recv`, `os_ipc_wait`, `os_domain_spawn`, `os_domain_kill`, `os_irq_register`, `os_irq_ack`, `os_clock_ns`, `os_yield`.
- **Cross-domain communication** never shares ACR queues or TCs: it uses Layer 0 `IpcRing` endpoints, surfaced as typed proxy `(pid M)` channels over `os_ipc_send_move` / `os_ipc_recv`.
- **Crash isolation**: on a domain fault (trap, OOM, fuel exhaustion, bad capability, invalid DMA) Layer 0 halts its threads, quiesces/cancels its IOMMU DMA, runs TLB/IOTLB shootdown, revokes its slots, reclaims its frames and notifies the parent supervisor (typed exit), which respawns it while siblings continue.

### 2.3 Layer 2: Verified-MIR SIPs (Explicit Readiness Gate)

Co-locating distrusting services in one address space is ONLY permitted once **all four** hold:
1. `alien-ir-verify` enforces a closed unprivileged MIR TCB (capability-indexed `rt_*` allowlist, verified argument/window provenance, jump-table bounds bound to emitted table bytes, closed frame/TC/memory provenance).
2. `--strict-types` closes gradual/effect leaks into capability-bearing types (no `any`/`!dyn` laundering, typed `spawn`/`self`/`recv`, typed `get`).
3. Deterministic fuel/stack/memory budgets enforced across back-edges and allocations.
4. Formally verified kernel/runtime boundary routines (`alien-verify` / Lean 4 `0 sorry`).

## 3. Proposed Typed `Alien-S` Upgrades (Phase S1: This PR; Phase S2: Roadmap)

S1 fulfills the [`docs/alien-s.md`](../../alien-s.md) roadmap, lowers through `AIR-L` on **both x86-64 and AArch64**, and passes `xa-air-verify-mod-opts` (`noguard`, zero `val`/GC/caps).

### 3.1 Phase S1 Specification (`src/xa_air_rt_expand.aln`, `src/xa_air_rt.aln`, `src/xa_air_rt_link.aln`, `src/xa_be_a64_abi.aln`)

#### S1.1 Total 64-bit ALU Intrinsics & Hardware Prerequisites

Seven total, non-trapping `i64` ops in `xa-air-rt-s-expr-type`, on existing `AIR-L` ops (`src/xa_air_rt.aln`):
- **ISR-safe (no FP/SIMD, no optional CPUID bits):** existing `(ctz x)` (`64` for `0`; `bsf` + zero check / `rbit` + `clz`) and new `(clz x)` (`64` for `0`; `bsr` + `cmove 127` + `xor 63` / `clz`; no `LZCNT`/`TZCNT`); `(bswap64 x)` -> `l.bswap` i64 (`bswap` / `rev`); `(bit-not x)` -> `(xor x -1)`; `(neg x)` -> wrapping `l.neg`; `(umulh a b)` / `(mulh a b)` -> high 64 bits of the unsigned/signed 64x64->128 product (`l.umulh` / `l.mulh`: `mul`/`imul` / `umulh`/`smulh`). Pairs are x86-64 / AArch64.
- **Normal-context only:** `(popcnt x)` (`0..64`, `l.popcnt`): x86-64 `popcnt` (`op 69`, CPUID `ECX[23]` `POPCNT`); AArch64 (`src/xa_be_a64_isel_b.aln`) needs FP/SIMD via `v31` (`fmov`/`cnt.8b`/`addv.8b`); not ISR-safe without FP/SIMD save or a Phase S2 SWAR fallback.

#### S1.2 Checked Multi-Width Little-Endian Slice Loads & Stores with BCE

Generalize `xa-air-rt-s-check-mode` (`src/xa_air_rt_expand.aln`), `xa-air-rt-s-idx-specs` (`src/xa_air_rt.aln`) and the shaker (`src/xa_air_rt_link.aln:735`) to `w in {1, 2, 4, 8}`:
- **Loads** (`(slice u8)` or `(slice u8 mut)`; check `len >= w`, `0 <= i <= len - w`): `(load-u16 s i)` (`0..65535`), `(load-u32 s i)` (`0..4294967295`) zero-extended; `(load-u64 s i)` (`i64` bit pattern). As `op 143` (`movsx-rm16`) sign-extends in `xa-be-x64-load-i16-safe`, `load-u16` emits `(zext i64 (load i16 ...))` (`0xFFFF` mask / `ldrh`), tested with `0x8000` (`32768`), `0xFFFF` (`65535`), and `0x80000000` / `0xFFFFFFFF` for `load-u32`, on both targets.
- **Stores** (`(slice u8 mut)` only; rejected on `(slice u8)`): `(put! s i v)` `w=1` `0 <= v <= 255`; `(put-u16! s i v)` `w=2` `0 <= v <= 65535`; `(put-u32! s i v)` `w=4` `0 <= v <= 4294967295` (each traps `bounds` otherwise); `(put-u64! s i v)` `w=8` takes any `i64` bit pattern.
- **Overflow-safe index guard rule** (`"sub8"` in `xa-air-rt-s-guards-loop` generalized to `("subk" len k)`, `k >= 2`):
  1. `has-end` (`mode` in `{"both", "end"}`) and `k > 1`: trap `bounds` if `len < k` (signed); `lim = len - k` (no wrap); trap `bounds` if `idx u> lim` (unsigned, also rejecting negative `idx`).
  2. `mode == "neg"`: trap `bounds` if `idx < 0`.
  3. `mode == "none"`: no index guards (value-range guard kept for `put!`/`put-u16!`/`put-u32!`).
- **Hooks:** `xa-air-rt-s-flow-syms` / `xa-air-rt-s-rel-pass` seed BCE for `load-u16`, `load-u32`, `put-u16!`, `put-u32!`, `put-u64!`, `field-get`, `field-put!`; `xa-air-rt-raw-scan-body` (`src/xa_air_rt_link.aln:735`) retains `rt_prim_oob` for `xa-s-load-w`, `xa-s-put-w`, `xa-s-field-load`, `xa-s-field-put` (checked-only tree-shaking test).

#### S1.3 Plain-Data Fixed-Layout Structs over Normal-Memory Slices (`struct-layout`)

Fixed-layout records over normal-RAM/wire/IPC byte slices in a Typed Alien-S module (`xa-air-rt-s-expand-mod`):
```lisp
(struct-layout CapSlot
  (obj-id     u64)   ;; offset 0,  size 8
  (obj-epoch  u64)   ;; offset 8,  size 8
  (rights     u32)   ;; offset 16, size 4
  (slot-epoch u32)   ;; offset 20, size 4
  (kind       u16)   ;; offset 24, size 2
  (flags      u16))  ;; offset 26, size 2 -> natural align 8, padded sizeof = 32

(struct-layout :packed RawHdr
  (tag u8)           ;; offset 0, size 1
  (len u32))         ;; offset 1, size 4 -> align 1, sizeof = 5
```
- `:packed` / unaligned accesses target **normal RAM, wire formats and IPC rings only**, NEVER AArch64 Device/MMIO memory (Phase S2 volatile aligned views).
- Fields `u8` (1B), `u16` (2B), `u32` (4B), `u64` / `i64` (8B); natural alignment (`sizeof` rounded to max field align), `1` under `:packed`; reject duplicate struct/field names, empty structs, unknown types, `sizeof > 65536` (keeping `offset + w` far below `2^31` for `xa-air-rt-s-small-p` and `imm32`).
- `(sizeof StructName)`, `(offsetof StructName field)`: compile-time `i64`. `(field-get StructName field slice base-off)` / `(field-put! StructName field mut-slice base-off val)` run `xa-air-rt-s-check-mode` on **`base-off`** with `span = offset + w` (NOT on `(+ base-off offset)`):
  - Bellman-Ford facts proving non-wrapping `0 <= base-off` and `base-off <= len - span` (e.g. `len >= sizeof && 0 <= base-off && base-off <= len - sizeof`, never wrapping `base + sizeof <= len`) give `mode` `'none` (checks elided).
  - Otherwise `base-off` is checked BEFORE adding `offset` (`both`/`end`: `len < span`, then `base-off u> len - span`; `neg`: `base-off < 0`), closing the `base-off = -4`, `offset = 8` (`(+ -4 8) >= 0`) bypass; only the guarded continuation accesses `(+ base-off offset)`.

#### S1.4 Typed Leaf Calls (`call-leaf`) with No-GC / Acyclic DAG Enforcement

`def` leaves of one module (`xa-air-rt-s-expand-mod forms`) call each other via `(call-leaf callee arg...)`:
- **Expansion checks:** `callee` is a `def` in the same module; names reject prefixes `rt_`, `_`, `xa_`, `m4b_`, `acr_`, `xfn_`, `main`, `alien_` and duplicates; exact arity/type (`i64` takes `i64`; `(slice u8)` accepts `(slice u8)` or `(slice u8 mut)`; `(slice u8 mut)` only `(slice u8 mut)`); **ABI register cap** `<= 6` flattened `i64` words per `def` (register-passed under x86-64 System V and AArch64 AAPCS64).
- **Aliasing (caller-hygiene lint):** reject the same slice variable twice in one `call-leaf` when either parameter is `mut`; distinct external `(slice u8 mut)` arguments MAY overlap and no `noalias` is assumed or emitted. **DAG check:** reject direct/mutual recursion among `noguard` leaves (DFS), bounding stack depth.
- **Lowering & `nogc`:** slice bindings carry `base` (`(list ptr len mut base)`), passed as `(base, len)`; `call-leaf` -> AIR `call.rt` via `xa-air-rt-emit1-attrs` with `(list (list "nogc" t))`, so `src/xa_be_a64_abi.aln:1668` sets `nogc-call-p = t` (`safepoint-p = nil`) with full caller-saved clobbers and ordinary `call` unchanged. Tests assert on both targets: `safepoint-p = nil`, `noguard`, zero `val` types and GC/caps effects.

### 3.2 Phase S2 Status & Roadmap (Bare-Metal Enablement)

- **Shipped**: [checked volatile MMIO accessors and hardware fences](../../alien-s.md#checked-mmio-and-hardware-fences) (`l.load.vol` / `l.store.vol`, `l.fence`); freestanding x86-64 KVM microkernel/boot images from Typed Alien-S leaves; Lean 4.36.0 proofs of 38/38 headline invariants (Layer-0, hardware paths, SDK, Layer-1 snapshot validator).
- **Remaining**: `--target x86_64-none` / `--target aarch64-none` with linker layout control and no hosted runtime; `cas-u64!`, `load-acq-u64`, `store-rel-u64` and SWAR ISR-safe `popcnt`; privileged ISA intrinsics and `attrs (isr)` (`iretq`/`eret`, `-mno-red-zone`, FP/SIMD save, `swapgs`/`TPIDR_EL1`); a Lean 4 extractor for Typed Alien-S.

## 4. Proposed Verifier Hardening (Phase V1: This PR; Phase V2: Roadmap)

V1 closes two soundness gaps of `alien-ir-verify` ([`docs/internals.md`](../../internals.md)) in new shards `tools/ir_verify/xa_irv_mir_policy.aln` and `tools/ir_verify/xa_irv_tests_policy.aln`.

### 4.1 V1.1 Jump-Table Ordered Slot Manifest & Index-Bounds Verification (`xjtbl_*`)

- **Gap** (`src/xa_comp_mod_mprelude.aln:1863`): deduplicated `.data` targets lost `span`; no `0 <= unsigned(idx) < span` check before `(44 dst base idx)` + `(60 dst)`; metadata-less dumps fell back to all `xjta_*` arms. Opcodes below follow `src/xa_ir_asm.aln`.
  1. **Slot manifest:** `xa-dump-air-mir-extract-jtbls` emits `(jtbl-lbl slot_0 slot_1 ... slot_{K-1})` with **every** `.data` `op 47` (`quad-label`) slot in order (duplicates kept); `span = len(slots)`. The serializer (`xa-dump-air-mir-fns-loop`) and ELF assembler stay in the TCB until `.data` bytes are bound.
  2. **Fail closed:** every `xjtbl_*` dispatch in `xav-amir-block-succs` MUST have `has-jtbl-meta == t`, `span >= 1`; 5-element dumps without metadata are rejected.
  3. **`ubnds` in `fpm` keys `40..55`:** exclusive `0 <= unsigned(r) < U`, `U > 0`, at `40 + r` (`r in 0..15`) in `xav-amir-mk-st`, `xav-amir-st-merge` (`max(U1, U2)` if both edges bounded, else drop) and `xav-amir-st-eq-p`. Transfers:
     - `op 4` (`mov-ri`, `0 <= imm < 2^31`) -> `imm + 1`; `op 24` (`sub-rr dst dst`), `op 27` (`xor-rr dst dst`), `op 163` (`xor-rr32 dst dst`) -> `1`; `op 1` (`mov-rr dst src`) copies `ubnds[src]`; `op 31` (`and-ri dst mask`, `0 <= mask < 2^31`) -> `mask + 1`; `op 35` (`shr-ri dst k`, logical, `33 <= (k mod 64) <= 63`) -> `1 << (64 - (k mod 64))`; `op 141` (`movzx-rb dst`) -> `256`.
     - `op 13` (`test-ri`) / `op 10` (`cmp-ri`) NEVER modify `ubnds`. `op 34` (`shl-ri`), `op 36` (`sar-ri`), `op 37` (`imul-rr`) and **every other GPR write** (`xav-gpr-write-superset`) clear written GPRs; `op 9` (`call`), `op 59` (`call-r`), `op 53` (`syscall`, incl. `rax`, `rcx`, `r11`) clear caller-saved GPRs; catch-handler entries clear all.
  4. **Edge refinement** only when block `[s, e)` ends `ins1 = (10 r K)` (`0 <= K < 2^31`) at `e - 2`, `ins0 = (5|6 cc tgt)` at `e - 1`, AND `taken_blk != fall_blk`: `cc == "ae"` (`K >= 1`) fallthrough `ubnds[r] = min(old, K)`; `"a"` fallthrough `min(old, K + 1)`; `"b"` (`K >= 1`) taken `min(old, K)`; `"be"` / `"e"` taken `min(old, K + 1)`. **Signed `"l"`, `"le"`, `"g"`, `"ge"` NEVER refine** (negatives are `>= 2^63` unsigned).
  5. **Termination:** values come only from function constants (`1`, `256`, `imm+1`, `mask+1`, `K`, `K+1`, `1 << (64-k)`) with no `add`/`sub` updates.
  6. **Pre-step check:** `ubnds[idx] <= span` **before** stepping the `(44 dst base idx)` matched by `xav-amir-jtbl-find-mov` (`xa-be-x64-emit-switch-jtbl-tmp` reloads `t0` before `(60 11)`); a corpus audit keeps every `xa-be-x64-switch-masked-p` switch passing (else tighten that predicate).

### 4.2 V1.2 Two-Tier `call.rt` Allowlist & Intra-Procedural Argument Provenance

- **Gap** (`tools/ir_verify/xa_irv_mir.aln:418`): a denylist (`xav-amir-internal-unwind-p` + `xav-amir-rt-data-lbl-p`) let MIR call `rt_pal_mmap`, `rt_pal_mprotect`, `rt_pal_read`, `rt_gc_run`, `rt_old_alloc`, `rt_w1s_*`, `rt_w2s_*`, `rt_w2p_*`, `rt_acr_reactor_*`, `rt_acr_slab_*`, `rt_acr_uring_*`, `rt_perm_*`, and call arguments were unchecked.
- **Fix (`tools/ir_verify/xa_irv_mir_policy.aln`)**, allowlists on `call` (`op 9`), `jmp` (`op 7`/`8`), tail `jcc` (`op 5`/`6`):
  - **Tier A (default):** ONLY audited `rt_*` emitted by `src/xa_air_lower*.aln`, `src/xa_be_x64*.aln`, `src/xa_acr_pass.aln` (plus `xav-trap-label-p`); rejects `rt_pal_*`, `rt_gc_run`, `rt_old_alloc`, `rt_perm_*`, `rt_w1s_*`, `rt_w2s_*`, `rt_w2p_*`, `rt_acr_reactor_*`, `rt_acr_slab_*`, `rt_acr_uring_*`, `rt_acr_ctx_*`, `rt_lib_*`, `rt_clone_thread`, etc.
  - **Tier B (`--strict-unpriv`):** the `caps == 0` builtin set (`src/xa_comp_caps*.aln` / `xa-builtin-info` pure entries); rejects `rt_ffi_*`, `rt_fbip_ffi_*`, `rt_b_sys_fd_*_ptr`, `rt_b_xa_jit_*`, `rt_b_write_elf_raw`, `rt_b_mmap_file` and all `!io`, `!fs`, `!net`, `!exec`, `!actors`, `!ffi`, `!jit` calls.
  - Tier B also rejects `lea-rip` / `op 47` of effectful `rt_clo_*` (e.g. `rt_clo_write_file`, `rt_clo_sys_exec`, `rt_clo_ffi_*`), closing the `rt_call_clo`/`rt_b_apply`/`rt_b_funcall` bypass; an effectful closure passed in from outside the module needs inter-procedural typing.
  - Both tiers match the runtime emission tables with 0 false rejections in a corpus sweep (`tools/`, `tests/`, `lib/`, `examples/` at `-O1`, `-O2`, `air-m4b`).
- **Argument provenance** on `op 9`, `op 7`/`8`, `op 5`/`6`, `call-r` (`op 59`), `jmp-r` (`op 60`):
  - Checked: SysV args (`rdi=7, rsi=6, rdx=2, rcx=1, r8=8, r9=9`) per helper mask (full `rdi..r9` for variadic/indirect), `r10` on `rt_call_clo`, `rt_call_clo_vec`, `rt_tail_guard`, `call-r`, `jmp-r`, and `rax` + `r11` on `rt_tail_guard`; `gs:[512..8704)` stores are covered by `xav-amir-escape-err` / `xav-amir-tc-escape-err` / `xav-amir-llbl-escape-err`.
  - **TC pointers (`fpm` keys `16..31`):** forbidden except `rt_arena_unwind_to` (`src/xa_be_x64_term.aln:1547`; catch record in `rsi`, saved frame in `rdi`, matched by `tools/ir_verify/xa_irv_mir_step.aln:911`). **Local code labels (`fpm` key `36`):** always forbidden (incl. `r10`, `r11`, `rax` for `rt_tail_guard`).
  - **Rip-relative labels (`fpm` key `37`):** forbidden except `rt_alloc_clo` function entry in `rdi` (`(fn_ptr, arity, nenv, self_val)`, `src/xa_air_rt_w1_sys.aln:135`) and `rt_tail_guard` `rt_b_apply`/`rt_b_funcall` or function entry in `r11`.
  - **Frame pointers (`fpm` keys `0..15`):** forbidden except `rt_arena_unwind_to` (`rdi`) and staged-array helpers with audited `(base_reg, count_reg)` (`src/xa_air_rt*.aln`, `src/xa_comp_mod_tramp.aln`): `rt_call_clo` (`base=rdx`, `count=rsi`; `rt_call_clo_vec` takes a tagged vector in `rsi`), `rt_b_vec` / `rt_b_list` / `rt_b_cat` (`base=rsi`, `count=rdi` or verified per-helper ABI), corpus-verified variadic builtins (NOT `rt_alloc_clo`).
  - There `base_reg` MUST be `rbp + off` with `off >= -8*(nslots+1)` and `off < -8`, and for a `ubnds`-proven count `N` the footprint `[off .. off + 8*N)` MUST lie below `-8` (never `[rbp-8..+inf)`); other dynamic `N` is disclosed open in `docs/internals.md`. Provenance is intra-procedural: heap/global reloads and user `xfn_*` crossings are Phase V2.

### 4.3 Phase V2 Roadmap (Future SIP Readiness)

- `alien-ir-verify --verify-elf-mir` binds code and ordered jump-table slots for the [closed packed x86-64 ELF profile](../../cli-and-tooling.md#packed-elf-to-mir-binding) (native encoder trusted, dump serializer not); runtime-linked executables are outside it. Binding is a file check, not admission: shared address spaces still need [Layer 2 readiness](#23-layer-2-verified-mir-sips-explicit-readiness-gate).
- The x86-64 verifier computes live-on-entry/multi-value summaries across user calls, rejects tracked frame, TC and local code pointers at checked returns and staged arrays without a proven count and frame window; positive ABI guarantees for SIP-crossing values (incl. memory reloads) remain open.
- Close `--strict-types` gaps (`spawn`/`self`/`recv` protocols, `get` -> `(? V)` not `any`, `match` ADT effects); Lean 4 extraction of Typed `Alien-S` modules into the `docs/os-formal.md` suite (38/38 headline invariants, 0 `sorry`).

## 5. Prototype & Interactive Wasm32 Demo Design

### 5.1 Part A: Hosted Native `Alien-S` Layer-0 Microkernel Primitives (`tests/alien_s_os_selftest.aln`) & KVM Microkernel Harnesses

Typed `Alien-S` leaves using every S1 feature, AIR-verified (`noguard`, `safepoint-p = nil`, zero `val`/GC/caps), run on **x86-64 and AArch64 (`qemu-aarch64`)**:
1. **Frame bitmap** (`phys_alloc_frame`, `phys_free_frame`): `load-u64`/`put-u64!`/`ctz`/`bit-not`, returns the index or `-1` on OOM; scans bounded by signed `sar(len, 3)` so short, partial and negative lengths (incl. `INT64_MIN`) never touch the bitmap.
2. **PTE codec** (`pte_encode`, `pte_phys`, `pte_check`): bit-63 NX, 52-bit frame addresses, no BigInt boxing.
3. **Object + capability tables** (`ObjEntry` + `CapSlot`; `obj_get_epoch`, `obj_init`, `obj_revoke_all`, `cap_mint`, `cap_check`, `cap_derive`, `cap_revoke_slot` via `call-leaf`): `sar (len objs) 4` / `sar (len caps) 5` bounds before scaling; fresh slots start at epoch 1, re-init bumps `epoch + 1`, retired `< 0` or saturated `INT64_MAX` slots fail closed `-2` and stay retired; monotonic attenuation; O(1) revocation.
   - `cap_check` rejects forged `-1`/zero/negative epochs before lookup (a rights failure maps to epoch `0`; non-positive results reject); Lean 4 T19: accepts exactly when all required rights are held and the positive slot epoch equals the object's.
4. **IPC ring** (`IpcRingHdr` + `IpcDesc`; `ipc_ring_push`, `ipc_ring_pop`): `used = (tail - head) & 0xffffffff`, modulo-`2^32` wrap; push rejects `used > mask`, pop rejects `used == 0 || used > mask + 1`.
5. **`--strict-unpriv` gates** ([`tests/alien_s/run_alien_s_os_selftest.aln`](../../../tests/alien_s/run_alien_s_os_selftest.aln), `os_hardening_e2e` on both targets): **31/31** AArch64 functions (19 kernel + 11 p1c + 1 bounded), **13/13** x86-64 leaves (12 + 1 bounded) under `build/alien-ir-verify --strict-unpriv`.

The leaves also run in x86-64 `/dev/kvm` guests (hardening details in each README):
- **K1 Ring-0 syscall microkernel** ([`bench/alien_os/kvm/README.md`](../../../bench/alien_os/kvm/README.md)): `EFER.NXE`, `G_PT0` NULL page `0x0000` unmap, W^X, fail-closed `KVM_EXIT_IO`, `leaf_security_checks`; **28/28** x86-64 & **28/28** AArch64 MIR `--strict-unpriv`; 5/5 wins (`< 1.000x`) vs GCC `-O3` ([W12-4 run](../../../bench/alien_os/README.md#w12-4-layer-0-leaf-tightening-historical-snapshot)).
- **K3 multi-domain HW-MMU microkernel** ([`bench/alien_os/kvm_md/README.md`](../../../bench/alien_os/kvm_md/README.md)): `CR3`+PCID IPC, demand paging, respawn teardown + OOM rollback, VirtIO-MMIO 1.2 DMA confinement. **K4** ([`bench/alien_os/density/README.md`](../../../bench/alien_os/density/README.md)): 1,000 domains, `K4_PT0` unmap, `k4_write_pte`; **9/9** x86-64 & **9/9** AArch64 `--strict-unpriv` in `kvm_build.aln` / `run_density_bench.aln`.
- **SMP + VirtIO-Net guest**: links `pte_encode`, `obj_init`, `obj_revoke_all`, `cap_mint`, `cap_check`, `cap_revoke_slot`; **45/45** x86-64 & **45/45** AArch64 `--strict-unpriv`. [`leaf_security_test.aln`](../../../examples/alien_os/smp_net_x64/leaf_security_test.aln) requires it and the C twin ([`net_c.c`](../../../examples/alien_os/smp_net_x64/net_c.c)) to reject resurrection, `INT64_MAX` wrap, forged epochs, missing rights, bad slices and corrupted rings byte-identically (plus seeded fuzz).
  - Alien-S wins 7/7 leaves vs the hardened twin (`0.936x`, uncommitted; [`smp_net_results.json`](../../../bench/alien_os/results/smp_net_results.json) predates hardening).

Measured status ([`bench/alien_os/README.md`](../../../bench/alien_os/README.md#current-refreshed-snapshot-resultsjson); boot per [`docs/os-boot.md`](../../os-boot.md#warm-vm-reset---bench-and---bench-warm)):
- **Layer-0** ([`results.json`](../../../bench/alien_os/results/results.json)): x86-64 IPC beats GCC `-O3` (`6.69 vs 7.04 ns/op`); CapSlot (`7.27 vs 7.25 ns/op`) and Frame (`3.13 vs 2.84 ns/op`) are `Active WIP (optimization in progress)`; AArch64 arms beat Clang `-O3`. SDK 100-cycle crash/reclaim: **0.724 ms** native, **7.416 ms** Wasm32.
- **Boot image** ([`examples/alien_os/boot_x64/`](../../../examples/alien_os/boot_x64/README.md)): **33/33** kernel and **3/3** user leaves pass `--strict-unpriv` on both targets, enforced fail-closed by [`tests/os/run_os_boot_test.aln`](../../../tests/os/run_os_boot_test.aln); warm KVM reset ([`bench/alien_os/warm_kvm/results.json`](../../../bench/alien_os/warm_kvm/results.json)) **17.5 us** restore, **154.1 us** to banner.
- **Pure VFS** ([`bench/alien_os/vfs.aln`](../../../bench/alien_os/vfs.aln), digests `38400 2269`): 1.388 -> 1.138 ms native `-O2`, 38.288 -> 23.573 ms Node WASI (uncommitted).

### 5.2 Part B: Pure-Alien Layer-1 Microkernel Model & Services (`examples/alien_os/`)

`--caps none` functional core (Wave R0: `<= 2,000` LOC/file, `<= 150` LOC/fn):
- `examples/alien_os/os_kernel.aln`: pure `OsState -> Cmd -> (OsState, Output)` over domains, supervision, `ObjectTable` + `CapTable` (attenuation, revoke-all, per-slot revoke), frame ownership (linear transfer, `ERR_MOVED` on use-after-move), IPC log, UART, ticks, snapshot IDs `< 10^9`, 256 B `utf8-safe-cut` audit log.
  - `os.vfs` RamFS: canonical paths, list-only root, file/dir non-overlap, 64 KiB / 256-file / 512 KiB quotas; `crash <svc>` reclaims frames & caps, bumps the restart counter and respawns.
- `examples/alien_os/os_shell.aln`: `help`, `status`, `ps`, `caps`, `grant <cap> <to-dom> <mask>`, `revoke-obj <obj>`, `revoke-slot <cap>`, `frames`, `ipc-send <src> <dst> <msg>`, `uam-demo` (rolls back on failure), `ls`, `cat <path>`, `write <path> <text>`, `crash <svc>`, `tick [n]`, `mir-demo <case>` (**educational simulation of the V1 MIR policy rules**, not the CI-tested `alien-ir-verify`), `reset`.
- `apps` / `run <app> [args]` run capability-checked `app-cat`, `app-pipe`, `app-monitor` with loader-derived capabilities only; [`examples/alien_os/os_apps.aln`](../../../examples/alien_os/os_apps.aln) + [`examples/alien_os/os_app_driver.aln`](../../../examples/alien_os/os_app_driver.aln) are the Tier 1 SDK conformance driver (`test_os_apps.aln`, `docs/os.md` section 11).

### 5.3 Part C: Zero-Server Interactive Wasm32 Demo (`examples/alien_os/os_wasm.aln` + `web/`)

- Build: `build/alien --target wasm32-web -O2 --lib-dir lib --lib-dir examples/alien_os --file examples/alien_os/os_wasm.aln --out-obj alien_os.wasm`.
- **Idempotent snapshot ABI**: thin `!ffi` adapter over `os_kernel` + `os_shell`; `os_boot_json` / `os_step_json` map `(state_json, cmd)` bytes to `{state, output}` bytes with **zero hidden mutable global state** (so `playground_engine.mjs:105` resize retries are idempotent); null output with nonzero capacity -> `-1`, zero-capacity size probes allowed.
- `examples/alien_os/build_os_wasm.aln` (`#!/usr/bin/env alien-run`) builds `dist/alien-os-demo/` and single-file `dist/alien-os-demo/alien_os_standalone.html` (inlined base64 `.wasm` + JS + CSS).
- `examples/alien_os/test_os_wasm.aln` and `tests/os/os_wasm_live_test.aln` (`[SKIP]` without `node`) verify boot, attenuation, both revocations, linear IPC, `ERR_MOVED`, crash recovery, RamFS, null/resize guards and GC stress (60 iterations, up to 80, forced GCs `>= 60,000`).

## 6. Wave R0 Size Plan, File Ownership & Verification Gates

### 6.1 Modular File Plan (`max-waivers 0` in `tools/size_ratchet.sexp`)

- **Design & Docs:** `docs/designs/os/alien-os-design.md`, `docs/alien-s.md`, `docs/internals.md` (synced `#L` links, zero em dashes, zero Meta strings).
- **Typed Alien-S (S1)**, cap 3,000 LOC / 150 fn: `src/xa_air_rt_expand.aln` 839 -> ~1,250; `src/xa_air_rt.aln` 2,381 -> ~2,470; `src/xa_air_rt_link.aln` and `src/xa_be_a64_abi.aln` +~5 each.
- **MIR Verifier (V1)**, cap 3,000 LOC / 150 fn: NEW `tools/ir_verify/xa_irv_mir_policy.aln`, `tools/ir_verify/xa_irv_tests_policy.aln` (<= 700 LOC each); hooks in `xa_irv_mir.aln`, `xa_irv_mir_step.aln`, `xa_irv_selftest.aln`, `src/xa_comp_mod_mprelude.aln`, `Makefile` (`IR_VERIFY_MODULES`).
- **Native Alien-S OS Tests**, cap 3,000 / 2,000 LOC: `tests/alien_s_os_selftest.aln`, `tests/alien_s/run_alien_s_os_selftest.aln`, `tests/alien_s/alien_s_typed_selftest.aln` (x86-64 AND AArch64 `qemu-aarch64`).
- **S1 Differential Fuzz**, cap 3,000 LOC: `tests/alien_s_s1_fuzz_test.aln`, `tests/run_alien_s_s1_fuzz.aln`, `tests/alien_s_s1_fuzz_ref.c`; o0/opt/fast-RA ELFs on both targets vs `gcc -O2` + `clang` ASan/UBSan.
- **S2/P1c Differential Fuzz**, cap 3,000 LOC: `tests/alien_s/alien_s_s2_p1c_fuzz.aln`, `tests/alien_s/run_alien_s_s2_p1c_fuzz.aln`; 2,048 leaves x 16 inputs, o0/opt/fast/peep ELFs vs generated `gcc -O2` and ASan/UBSan oracles, strict MMIO access counts, transitive sync call effects, `S2P1C_MUTANT` mutation-score mode.
- **AlienOS Prototype + Wasm Demo**, cap 2,000 LOC / 150 fn: `examples/alien_os/{os_kernel,os_shell,os_wasm,build_os_wasm,test_os_native,test_os_wasm}.aln`, `examples/alien_os/web/{index.html,os_demo.mjs,os_demo.css}`.

### 6.2 Mandatory Verification Gates

1. **Fixed point**: `make -B assemble && NO_CACHE=1 make compiler` (Stage-2 == Stage-3) + `make templates && make NO_CACHE=1 templates-check` + `NO_CACHE=1 make tools`.
2. **Stage-0 & Wave R0**: `./build/alien-test --only 0` (zero-waiver size caps, module list parity).
3. **Regression**: `build/alien-test` (`-O1 == -O2 == GC64K`, AArch64 via `qemu-aarch64`, `[SKIP]` if absent), `make examples`, `make verify` (`[SKIP]` without `lean`).
4. **MIR verifier**: `./build/alien-ir-verify --self-test` + corpus sweep (`tools/`, `tests/`, `lib/`, `examples/`; `-O1`, `-O2`, `air-m4b`; 0 false rejects).
   - Fail-closed PoCs: `test`/`sar`-then-dispatch, signed `jge` guard, missing metadata, `rt_pal_mprotect` / `rt_gc_run` calls, `--strict-unpriv` `rt_ffi_*`, leaked TC/frame/local-label args (direct, indirect, `rt_tail_guard` `r10`/`rax`), out-of-window `rt_b_vec`, closure-environment entry, capture-extent, `rt_alloc_clo` arity, AArch64 `movk` laundering; `--self-test` rejects all 1,058 x86-64 and 874 AArch64 negatives.
5. **Typed Alien-S**: `./build/alien-run tests/alien_s/run_alien_s_selftest.aln`, `./build/alien-run tests/alien_s/run_alien_s_num_selftest.aln`, `./build/alien-run tests/alien_s/run_alien_s_os_selftest.aln` (`load-u16` `0x8000`/`0xFFFF`, negative `base-off` `field-get` trap, `rt_prim_oob` retention, `call-leaf` DAG + `safepoint-p = nil`); `./build/alien-run --lib-dir lib tests/run_alien_s_s1_fuzz.aln` (`S1_FUZZ_SEED` / `S1_FUZZ_SCALE`).
6. **Prototype & Wasm32**: `./build/alien-run --lib-dir lib examples/alien_os/test_os_native.aln`, `./build/alien-run --lib-dir lib examples/alien_os/build_os_wasm.aln`, `./build/alien-run --lib-dir lib examples/alien_os/test_os_wasm.aln`.
7. **Hygiene & review**: `./build/alien-fmt --check`, `make render-src`, `./tools/scripts/sync-doc-links.aln --check`, `IP_HITS=0`, zero perf regression, cross-model adversarial review.

## 7. Open Risks & Mitigations

- **`call.rt` allowlist false-rejects a legitimate `rt_*`**: derive it from `rt_*` literals in the emitting sources and sweep all dumpable `.aln` (`-O1`, `-O2`, `air-m4b`).
- **Unmodeled instruction before `xjtbl_*`** (spill/reload, `movsx`): model it or tighten `xa-be-x64-switch-masked-p`. **`call-leaf` on AArch64 gets `safepoint-p = t`**: lower as `call.rt` with `(nogc t)` and assert on both targets.
- **Peer merges in `tools/ir_verify/`** (`alien crypto` CT-taint, `alien perf` op 183): isolate V1 in the new shards; rebase on `origin/main`.

## Building Userspace Apps on AlienOS with AlienMVC

Apps can use **[Universal AlienMVC (`mvc.os`)](../../mvc.md#95-alienos-capability-isolated-domains-mvcos)** to share pure `--caps none` schemas, `Changeset` validators and `defui-view` screens across disjoint `app` and `compositor` domains.

See the **[Alien App Builder Guide](../../app-builder.md)**, **[AlienOS App API](../../os.md#building-capability-isolated-alienos-apps-with-alienmvc-mvcos)** and **[Universal AlienPic on AlienOS](../../../examples/alienpic/mvc/alienos_app.aln)**.
