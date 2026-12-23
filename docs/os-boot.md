# AlienOS x86-64 Bare-Metal KVM Boot Guide

This guide documents the freestanding x86-64 AlienOS kernel image (`alienos-x64.elf`), its standalone Linux `/dev/kvm` launcher (`kvm_boot`), its end-to-end verification script ([`tests/os/run_os_boot_test.aln`](../tests/os/run_os_boot_test.aln)), and its combined (`--bench`), cold (`--bench-boot`), warm-VM (`--bench-warm`), and Ring-3 workload (`--bench-user`) benchmarks.

For the overarching three-layer architecture see [`docs/designs/os/alien-os-design.md`](designs/os/alien-os-design.md). For the Typed Alien-S systems subset used by the kernel leaves see [`docs/alien-s.md`](alien-s.md). For the Ring-3 to Ring-0 syscall microbenchmark see [`bench/alien_os/kvm/README.md`](../bench/alien_os/kvm/README.md).


![AlienOS vs. Linux: 1:1 Real-Time Bare-Metal /dev/kvm Boot Comparison](assets/alien-os-metal-boot-showcase.gif)

*1:1 real-time bare-metal `/dev/kvm` side-by-side capture (`800x440`, reproducible via [`examples/alien_os/desktop_hw/render_metal_boot_gif.aln`](../examples/alien_os/desktop_hw/render_metal_boot_gif.aln)): AlienOS cold shell (**2.54 ms**, **0.28 ms** warm reset) + live `1280x800` VirtIO-GPU hardware desktop (**174 ms**, `8/8` scenarios) vs a minimal `3.9 MB` Linux `7.1` kernel on the same `/dev/kvm` CPU (**1,257 ms** cold / **495x** slower; **330 ms** / **130x** slower post-decompression kernel init alone) to reach text-only `/init`.**2.54 ms** cold, **0.28 ms** warm reset = **5.38x** Linux `unshare`), live `COM1` Ring-3 W^X + VirtIO-Blk shell, and live `1280x800` `desktop_hw_guest.elf` VirtIO-GPU hardware scanouts (`8/8` scenarios pass).*
---

## 1. Architecture and Component Split

The bootable x86-64 image separates verified Typed Alien-S Layer-0 leaves from minimal freestanding assembly and C platform glue, running inside a single-compilation-unit Linux `/dev/kvm` VMM.

- **`examples/alien_os/boot_x64/kernel_emit.aln`:**
  - Expands and verifies the combined S1 Layer-0 and S2 VirtIO-MMIO Typed Alien-S module via the privileged AIR-L verifier and x86-64/AArch64 backends, inlining scalar `obj_get_epoch` into `cap_check` (`xa-boot-inline-cap`).
  - Emits `.alien.leaves` at the compiler's checked text VMA (`0x4000c0`, or `0x4000b0` before 32-byte alignment) and dumps `--strict-unpriv` MIR for all 33 kernel and 3 user leaves on both x86-64 and AArch64.
- **`examples/alien_os/boot_x64/boot_entry.S`:**
  - Provides Multiboot2 and Xen PVH `PT_NOTE` (`XEN_ELFNOTE_PHYS32_ENTRY`) headers, boot-protocol validation (Multiboot2 `EAX` magic or PVH `hvm_start_info` in `EBX`), 32-bit to 64-bit long-mode transition, and explicit 4-level page-table setup without touching idle domain frames or unused stack pages.
  - Installs GDT/TSS descriptors, dedicated IST stacks for `#PF`, `#DF`, `#DB`, NMI, and `#MC` (IST1 through IST5 in `.bss.cold`), the Ring-3 probe trampoline (`enter_probe`), 32 distinct exception-vector stubs, and position-independent Ring-3 fault probes.
- **`examples/alien_os/boot_x64/guest.c`:**
  - Freestanding C11 (`-ffreestanding -fno-stack-protector -mno-red-zone -mgeneral-regs-only`) glue implementing 16550A COM1 UART (`0x3f8`), PVH `start_info` validation (`memmap_paddr != 0`), 64-bit TSS/IDT setup, and `kernel_fault`.
  - Manages the 8-slot domain table, 8-frame pool (`.bss.cold`), 8,704-byte pipelined VirtIO-MMIO DMA buffer, boot self-tests (`boot_pte_map` >52-bit PA rejection and `alienfs_crc_selftest` KAT `0xCBF43926`), clean ACPI shutdown (`0x604`), QEMU-only `isa-debug-exit` panic fallback (`0xf4`, rejected by `kvm_boot`), and serial shell.
- **`examples/alien_os/boot_x64/user_domain.c`, `user_entry.S`, `user_abi.h`:** Bounded ELF64 loader, per-process address spaces and kernel stacks (`.bss.cold`), `SYSCALL`/`SYSRETQ` entry, capability tables, and cooperative dispatch.
- **`examples/alien_os/boot_x64/user_program.c`, `user_start.S`, `user.ld`, `boot_user_extra.aln`:** Freestanding wrappers for three user ELFs, each linking the verified Typed Alien-S user leaf module (`3/3` `--strict-unpriv` MIR leaves on x86-64 and AArch64) plus `boot_user_extra.aln` (`4/4` `--strict-unpriv` x86-64 MIR leaves for KV request zeroing, demo loop, and pointer checks).
- **`examples/alien_os/boot_x64/boot_extra_leaves.aln`, `boot_extra_leaves_2.aln`:** Freestanding Typed Alien-S Ring-0 leaves (`99/99` `--strict-unpriv` x86-64 MIR leaves, `boot-extra-leaves.o`) covering the AlienFS v1 replay/codec/table/get/list (256-entry IEEE CRC-32 lookup table `afs_aln_ensure_tab`/`afs_aln_crc32_at`/`afs_aln_crc32_in` and KAT `afs_aln_kat_ok`), user ELF64 planner/loader/mutator/W+X verifier, process/capability/syscall/move-page/trap/CPUID/arch-check leaves, per-process page-table/frame-alloc/user-span/RX-alias/KV-reply checks, kernel W^X page tables, MB2/PVH header/memmap/cmdline validators, TSS64/IDT256/IST/fault-classification leaves, and the guest shell command planner/dispatcher/formatters.
- **`examples/alien_os/boot_x64/alienfs.c`:**
  - Bounded CRC32-checked persistent key-value log backed by the S2 block leaf and `afs_aln_*` Typed Alien-S leaves (with `entries` in `.bss.cold`).
  - Replays the journal in 8 pipelined 8 KiB VirtIO-Blk batches (`os_block_read8k`, one `QueueNotify` per batch) plus one post-replay `os_block_ack_isr` wrapping `boot_blk_ack_isr` (10 MMIO exits total), using a runtime-initialized 256-entry IEEE CRC-32 table (`afs_aln_ensure_tab`/`afs_aln_crc32_at`, + KAT `afs_aln_kat_ok` `0xCBF43926`), 64-bit `afs_aln_zero_bytes`, lazy `high_slot` scans, and a 1-byte `khash` key tag.
- **`examples/alien_os/boot_x64/kernel.ld`:**
  - Identity-linked ELF64 linker script keeping `.multiboot2` and `.note.Xen` in the first 32 KiB.
  - Splits hot `.data` + `.bss` into a 92 KiB `:data` `PT_LOAD` (`ASSERT <= 96 KiB`), places cold `SHT_NOBITS` `.bss.cold` in a 488 KiB `:cold` `PT_LOAD` (dirty-logged in Slot 2), and maps `.alien.leaves` at the emitter's address within 8 MiB RAM.
- **`examples/alien_os/boot_x64/kvm_boot.c`:**
  - Standalone Linux `/dev/kvm` launcher combining Pure-Alien CLI parsing, COM1 UART state machine, vCPU orchestration, SHA-256 warm-checkpoint auditing, POSIX/Linux syscall orchestration, and benchmark orchestration (`kvm_boot_{main,cli,com1,vmm,warm,bench,bench_fmt,sys}.aln`) with thin C KVM/syscall shims (`kvm_boot.c`) and shared headers `kvm_boot_elf.h`, `kvm_boot_policy.h`, `kvm_boot_warm_cpu.h`, `kvm_boot_virtio.h`, and `boot_bench_protocol.h`.
  - Configures 8 MiB guest RAM, pre-KVM ELF64/PVH staging with strict 4 KiB page-level W^X, fail-closed COM1/ACPI port policy, polled COM1 UART with stage-boundary checks and bounded `poll()` EOF drain, interactive/scripted execution, test-only quirks, and cold, warm-VM, and user-ELF benchmarks.
- **`examples/alien_os/boot_x64/vmm_policy_test.aln`:** Pure-Alien host unit test exercising `kvm_boot_policy.h` port allowlist boundaries, `kvm_run` payload overflow checks, dirty-bitmap bounds, hybrid span bounds, and CLI path guards with fail-closed `check!` assertions (`VMM-POLICY PASS`).
- **`examples/alien_os/boot_x64/boot_probe.S`:** Static, libc-free x86-64 Linux binary emitting `"ready\n"` via raw `write`/`exit` syscalls as the readiness baseline for `--bench-boot`.
- **`examples/alien_os/boot_x64/build_boot.aln`:** Pure-Alien build driver that unlinks stale outputs before building and requires `--strict-unpriv` MIR verification on both targets and wrapper export parity before guest linking.
- **[`tests/os/run_os_boot_test.aln`](../tests/os/run_os_boot_test.aln):** Pure-Alien E2E harness validating build/MIR guards (including independent `alien-ir-verify --strict-unpriv` and tamper controls), 27 malformed-ELF rejections, CLI/port policies, live KVM boot/fault transcripts (including Ring-3 `AC`/`DF` and UMIP witnesses), AlienFS persistence, and benchmark reports.

### Verified Typed Alien-S Leaves

The probe shell's capabilities, object epochs, frame bitmap, IPC ring, PTE codec, and shared VirtIO-MMIO transport execute machine code emitted by `kernel_emit.aln` from [`tests/alien_s_os_selftest.aln`](../tests/alien_s_os_selftest.aln) and [`tests/alien_s/run_alien_s_s2_mmio_test.aln`](../tests/alien_s/run_alien_s_s2_mmio_test.aln).

- **Dual-target MIR verification:** All **33/33** kernel leaves (12 exported S1/S2 entrypoints plus 21 internal helper leaves) and **3/3** user leaves (`user_word`, `user_pattern`, `user_key`) pass `alien-ir-verify --strict-unpriv` on **both x86-64 and AArch64** with zero exclusions.
- **Frameless inlining & build gates:** `kernel_emit.aln` inlines scalar `obj_get_epoch` into `cap_check` (`xa-boot-inline-cap`) so `cap_check` stays frameless. `build_boot.aln` checks function counts, name parity, `.globl` exports, and alias bounds, failing closed if `build/alien-ir-verify` is absent.
- **Physical frame allocator:** `phys_alloc_frame`, `phys_free_frame` over an 8-frame bitmap pool.
- **Object table and capability slots:** `boot_mint`, `boot_revoke`, `cap_check` enforcing 64-bit monotonic object epochs across slot reuse and atomic invalidation of root and derived child capabilities on revocation.
- **Bounded IPC ring:** `boot_ipc` pushing and popping descriptors through `IpcRingHdr`, rejecting non-empty rings up front (`head != tail`) and verifying popped frame identity and u32-wrapped cursor advancement.
- **Page-table entry codec:** `boot_pte_map` mapping or clearing the Ring-3 read/execute probe alias, rejecting negative, misaligned, or `>52`-bit physical addresses (`> 0x000ffffffffff000`) so high bits never truncate to PA 0 (checked in `os_debug_gate_ok`).
- **Modern VirtIO-MMIO v2 block driver:**
  - `boot_blk_init`, `boot_blk_request`, `boot_blk_read8k`, `boot_blk_ack_isr`, `boot_blk_capacity` use checked `mmio-load-u32`/`mmio-put-u32!` and `fence-acq`/`fence-rel`/`fence-seq`.
  - `boot_blk_init` reads `MagicValue`, `Version`, and `DeviceID == 2` before any register write, rejects DMA buffers under 8,704 bytes (checked via `_Static_assert` in `guest.c`), negotiates `VIRTIO_F_VERSION_1`, and verifies `QueueReady` and `DRIVER_OK`.
  - `boot_blk_request` submits 3-descriptor split-queue chains for 512 B and 4 KiB transfers; `boot_blk_read8k` pipelines two 4 KiB read chains (`0..2` and `3..5`) per `QueueNotify`, deferring ISR ack to one post-replay `os_block_ack_isr` (`boot_blk_ack_isr`).
  - Completions check descriptor heads, status bytes (preset to `255`), and `used.len` (with or without the status byte for legacy transports). Timeouts or malformed completions reset the device (`Status = 0`) so late DMA cannot touch later requests.

---

## 2. Boot Headers and Guest Memory Map

`alienos-x64.elf` is an identity-linked little-endian ELF64 `ET_EXEC` (`EM_X86_64`) image with two 32-bit flat protected-mode entry headers inside the first 32 KiB:

- **Xen PVH ELF Note (`PT_NOTE` / `.note.Xen`):** Owner `"Xen"`, type `18` (`XEN_ELFNOTE_PHYS32_ENTRY`), 4-byte little-endian descriptor equal to `boot32`.
- **Multiboot2 Header (`.multiboot2`):** 8-byte aligned within the first 32 KiB, magic `0xE85250D6`, architecture `0`, 32-bit zero-sum checksum, entry tag (`type = 3`, `size = 12`) equal to `boot32`, and terminating end tag (`type = 0`, `flags = 0`, `size = 8`).

[`tests/os/run_os_boot_test.aln`](../tests/os/run_os_boot_test.aln) validates these binary headers directly. Live boot verification runs on `kvm_boot`; external hypervisors (QEMU, Firecracker) are not invoked by this suite.

**Pre-KVM ELF staging and PVH entry:**

- `kvm_boot` validates the static ELF and stages checked bytes before opening `/dev/kvm`. Each `PT_LOAD` must be identity-linked, readable, aligned to a power of two `>= 4 KiB` with congruent file/load offsets, and never W+X on any segment or page.
- Page zero, the PVH page, and the low and high warm-witness pages are reserved from ELF loads. Entry must come from `XEN_ELFNOTE_PHYS32_ENTRY`, match `e_entry`, and lie inside file-backed executable bytes.
- Entry runs in flat 32-bit protected mode (`CR0 = PE`, `CR4 = 0`, `RFLAGS = 2`, 32-bit TSS limit `0x67`) with `EBX = 0x6000` pointing to `hvm_start_info` v1 (`magic = 0x336ec578`) and a two-entry memory map at `0x6040` (8 MiB RAM plus reserved VirtIO-MMIO aperture).
- The kernel accepts either Multiboot2 `EAX = 0x36d76289` or a valid PVH pointer in the 8 MiB map; otherwise it prints `AlienOS: bad boot info` on COM1 and halts. Under PVH, `kernel_main` also requires `version >= 1`, `memmap_paddr != 0`, and a RAM entry covering `0x100000` through `__image_end` (reported by `bootinfo`).

**Guest physical and virtual memory layout:**

- **`0x00000000 .. 0x007fffff`:** 8 MiB identity-mapped supervisor RAM. Four bootstrap 2 MiB pages become 4 KiB mappings before userspace starts: RX kernel text and leaves, RO/NX constants and embedded images, RW/NX data, and RO/NX aliases for live user text.
- **`0x00006000 .. 0x00006fff`:** PVH `hvm_start_info` (`0x6000`), two-entry memory map (`0x6040`), optional command line (`0x6080`), and low host warm-reset canary (`0x6ff8`), reserved from `PT_LOAD` segments.
- **`0x00007000 .. 0x00007fff`:** Low guest warm-witness page (`WARM_GUEST_LOW_GPA`), written by `warm-dirty-probe` in Slot 1; reserved from ELF `PT_LOAD` segments.
- **`0x00100000 .. < 0x00400000`:**
  - `.multiboot2`, `.note.Xen`, `.text`, `.rodata`.
  - Hot file-backed `:data` (`92 KiB`, link-time `ASSERT <= 96 KiB`: `.data`, shell stack, page tables, IDT, TSS, 8,704-byte DMA buffer).
  - Cold `SHT_NOBITS` `:cold` (`488 KiB`, `.bss.cold`: exception/IST stacks, 8-frame pool, user page tables/frames/stacks, `elf_test_copy`, AlienFS `entries`).
- **Emitted text VMA (`0x004000c0` or `0x004000b0`) to `0x007fdfff`:** Supervisor-only `.alien.leaves` verified Typed Alien-S machine code blob.
- **`0x007fe000 .. 0x007fffff`:** High warm-witness pages: guest Slot 2 witness (`WARM_GUEST_HIGH_GPA = 0x7fe000`) and top host warm-reset canary (`0x7ff000 .. 0x7fffff`), kept in dirty-logged Slot 2 and reserved from ELF loads.
- **`0x40000000 .. 0x4000ffff`:** Process-local static ELF `PT_LOAD` window (under the shell's CR3, the first page is the legacy temporary RX probe alias).
- **`0x40010000`:** Process-local 4 KiB moved-page slot (empty, RW/NX, or non-present `MOVED` tombstone).
- **`0x4001f000 .. 0x4001ffff`:** Process-local RW/NX user stack with unmapped space below it.
- **`0xc0000000 .. 0xffffffff`:** 1 GiB uncached supervisor MMIO aperture. `kvm_boot` exposes the VirtIO-MMIO v2 block device in 512-byte slot 0 of `0xfeb00000` (guest scans eight 512-byte slots from `0xfeb00000` and eight 4 KiB slots from `0xd0000000`; other `0xfeb00000` slots read as empty or virtio-net decoys).

---

## 3. Prerequisites and Build

Build prerequisites:

- Built Alien toolchain (`build/alien-compiler`, `build/alien-run`, `build/alien-ir-verify`)
- Host C11 compiler (`cc`), GNU assembler (`as`), and GNU linker (`ld`)

Optional runtime and verification prerequisites:

- **Linux `/dev/kvm` read/write access:** required for live KVM execution and benchmarks. `kvm_boot` exits `77` on `ENOENT`/`ENODEV`/`EACCES`/`EPERM` or when a benchmark cannot pin its CPUs; unexpected KVM API versions or failed ioctls exit `1`.
- **SHA-256 hashing:** warm audits use Linux `AF_ALG` SHA-256, falling back to `sha256sum` outside measured intervals.
- **GNU `readelf`:** optional cross-check in the E2E script (pure-Alien ELF/PVH/Multiboot2 validation runs without external tools).

Build the kernel, the three user ELFs, `kvm_boot`, and `boot_probe` into a working directory:

```bash
PATH="$PWD/build:$PATH" build/alien-run --lib-dir lib \
  examples/alien_os/boot_x64/build_boot.aln /tmp/alienos-boot
```

If `build/alien-compiler`, `cc`, `as`, or `ld` is missing, `build_boot.aln` prints `[SKIP] boot build: <tool> not found` and exits `77`. Once `build/alien-compiler` is present, a missing MIR verifier fails closed with exit `1`.

To re-check artifacts without rebuilding (resolving `build/alien-ir-verify` relative to the repo root), run:

```bash
build/alien-run --lib-dir lib examples/alien_os/boot_x64/build_boot.aln --check-mir /tmp/alienos-boot
```

---

## 4. Running `kvm_boot`

`kvm_boot` supports interactive, scripted, cold-boot, warm-VM, and user-ELF benchmark modes:

```bash
# Interactive serial shell (Ctrl-C or `halt` exits)
/tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/disk.img

# Scripted non-interactive execution
/tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/disk.img \
  --script commands.txt

# Seed a 131,072-byte (256-sector) clean AlienFS disk for cold+warm benchmarking
truncate -s 131072 /tmp/alienos-boot/bench.img
printf 'fs-put warm-reference initialized\nhalt\n' > /tmp/alienos-boot/seed.txt
/tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/bench.img \
  --script /tmp/alienos-boot/seed.txt

# Combined cold + warm-VM benchmark (--bench is shorthand for --bench-boot --bench-warm)
taskset -c 12-15 /tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/bench.img \
  --bench \
  --baseline /tmp/alienos-boot/boot_probe \
  --json /tmp/alienos-boot/boot_bench.json

# Cold-boot benchmark only
/tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/bench.img \
  --bench-boot \
  --baseline /tmp/alienos-boot/boot_probe \
  --json /tmp/alienos-boot/cold_bench.json

# Warm-VM reset only (requires a clean mountable AlienFS disk with `warm-reset-probe` absent)
/tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/bench.img \
  --bench-warm \
  --json /tmp/alienos-boot/warm_bench.json

# User workload benchmark on an existing sector-aligned image (requires all four CPUs)
taskset -c 12-15 /tmp/alienos-boot/kvm_boot \
  --kernel /tmp/alienos-boot/alienos-x64.elf \
  --disk /tmp/alienos-boot/bench.img \
  --bench-user --json /tmp/alienos-boot/user_bench.json
```

Test-only quirks (interactive and `--script` modes only; rejected in benchmark modes):

- **`--blk-slot N`:** Places the block device in 512-byte slot `N` (`0..7`) of `0xfeb00000`, behind empty and decoy windows that reject every write.
- **`--blk-legacy-used`:** Reports `used.len` without the status byte, like legacy transports.
- **`--blk-stall`:** Never completes a request. At shutdown, `kvm_boot` fails unless the guest reset the device after the stall, otherwise printing how many stalled requests were reset.
- **`--no-start-info`:** Enters the PVH entry point with `EBX = 0` to test boot-protocol rejection.

Backing disk behavior (`kvm_boot_virtio.aln` for `kvm_boot`; `kvm_boot_virtio.h` for `warm_kvm_bench.c`):

- Interactive, scripted, and standalone cold-boot (`--bench-boot`) modes create or extend a missing or empty `--disk FILE` to 1 MiB (2,048 sectors of 512 bytes).
- Combined (`--bench` / `--bench-boot --bench-warm`) and warm-only (`--bench-warm`) modes open an existing image `O_RDONLY` and reject report paths aliasing the disk or kernel ELF. The volume must be a clean AlienFS disk of at least 256 sectors with free log space and no `warm-reset-probe` key; guest writes are rejected.
- User-workload mode (`--bench-user` / `--bench-user-fallback`) opens an existing, non-empty sector-aligned image `O_RDONLY`.
- Existing non-empty disk files must have a non-zero size that is a multiple of 512 bytes.
- Every VirtIO block write calls `fdatasync()` so committed sectors survive VM shutdown and reboots.
- Out-of-range LBAs return VirtIO I/O error status (`error: block I/O failed`) while keeping the virtqueue operational; malformed descriptors or out-of-bounds guest-RAM ranges fail closed and stop the virtqueue.
- Write-site DMA dirty tracking (`vblk_mark_dirty` / `mark_host_dirty`) marks every guest page modified by userspace VirtIO I/O (used ring, status byte, read-transfer descriptors) in the host dirty bitmap.
- Any device register write before reading `MagicValue`, `Version`, and `DeviceID`, or any write to an empty or decoy slot, stops the VM with an error. Under `-DALIENOS_TEST_WARM_FAULTS`, `--test-stall-after-fs-replay` injects a stall on the first request after the 8 batched 8 KiB replay reads.

---

## 5. Serial Console Protocol and Shell Commands

On boot, the guest initializes COM1, installs the 64-bit TSS and IDT, verifies the boot IPC ring, probes VirtIO-MMIO, and emits:

- **Banner:** `AlienOS x86-64 blk=ok\n` (or `AlienOS x86-64 blk=none\n` when no VirtIO-MMIO block device is attached).
- **Prompt:** `os> ` before each command line.
- **Input handling:** raw UART bytes are **not echoed**; lines terminate on `\n` or `\r` (255-byte cap; overlong lines print `error: line too long`).

Shell commands:

- **`help`:** Prints the supported command list.
- **`uname`:** Prints `AlienOS x86-64`.
- **`bootinfo`:** Prints `bootinfo proto=pvh memmap=<N> ram=<bytes>` from validated PVH `start_info` (or `bootinfo proto=multiboot2`).
- **`spawn <name>`:** Allocates the lowest free domain slot and physical frame, mints root and attenuated child capabilities preserving object epoch, and prints `spawn slot=<S> frame=<F> name=<name>`.
- **`ps`:** Prints `ps active=<N>` followed by `slot=<S> frame=<F> cap=1 name=<name>` for each active slot.
- **`send <src> <dst> <message>`:** Checks capabilities on active slots `<src>` and `<dst>`, routes the frame through the Layer-0 IPC ring, and prints `ipc <src> -> <dst>: <message>` (inactive slots return `error: usage: send <active-src> <active-dst> <message>`).
- **`blk-write <sector> <text>`:** Writes a 512-byte block via VirtIO-MMIO and prints `blk-write ok` (or `error: block I/O failed`). After a device timeout or malformed completion, the driver resets the device and prints `error: virtio queue stopped` once, then `error: no virtio-mmio block device`.
- **`blk-read <sector>`:** Reads a 512-byte block via VirtIO-MMIO and prints `blk-read: <text>` (or `error: block I/O failed`).
- **`blk-write4k <sector> <text>`:** Writes a 4,096-byte (8-sector) block starting at `<sector>` and prints `blk-write ok`.
- **`blk-read4k <sector>`:** Reads a 4,096-byte block starting at `<sector>` and prints `blk-read: <text>`.
- **`revoke <slot>`:** Increments the object's authoritative epoch (`epoch=2` on first revoke, `epoch=3` on reuse revoke), frees the frame, calls `cap_check` on root and child slots, and prints `revoke slot=<S> epoch=<E> root=<R> child=<C>` (panics if either is nonzero).
- **`fault <slot> [pf|gp|ud]`:** Maps a probe (`pf`: supervisor read at `0x100000`; `gp`: Ring-3 `cli`; `ud`: Ring-3 `ud2`) RX at `0x40000000`, enters Ring 3 via `iretq`, catches `#PF` (IST1) or `#GP`/`#UD` (`rsp0`), unmaps, revokes, frees, and prints `fault #PF|#GP|#UD slot=<S> reclaimed frame=<F>`.
- **`kfault <pf|df>`:** Breaks the CPL0 stack to test IST1 (`pf` unmapped stack -> `kernel panic: kernel trap vector=14 error=2 addr=<cr2>`) and IST2 (`df` non-canonical stack -> `kernel panic: double fault`). Both write port `0xf4`, which `kvm_boot` rejects with exit `1`, never a triple fault.
- **`mem`:** Prints `mem used=<U> free=<F>` for the 8-frame physical pool.
- **`halt`:** Prints `halt` and triggers clean VM shutdown via ACPI port `0x604` (exit `0` under `kvm_boot`).

### Ring-3 programs and AlienFS

- **`elf-start`, `elf-ps`, `elf-pcid`:** Load `kv-svc` and report its waiting state or whether tagged CR3s are enabled. The service remains resident between requests.
- **`elf-wx`, `elf-invalid`, `elf-arch`, `elf-kv-bounds`:**
  - Check malformed ELF rejection, W^X, canonical syscall returns, kernel PTEs, all 32 IDT exception gates and IST assignments, advertised CR4 protections (`SMEP`, `SMAP`, `UMIP`, `PCIDE`), cross-domain segment state, and bounded service dispatch.
  - `elf-arch` also runs a live Ring-3 `AC`/`DF` flag-leak witness across `SYSRETQ`, `IRETQ`, and `#UD` entries (`elf-arch ok dirty_traps=3 flag_leaks=0`) and verifies Ring-3 `sgdt` raises `#GP` when UMIP is advertised.
- **`elf-pointer-check`:** Runs a temporary ELF with console and FS rights submitting invalid buffer ranges to verify syscall errors without CPU faults (requires a live `kv-svc` for a sibling-only address).
- **`elf-move`, `elf-move-write`:** Run two `mover-worker` processes transferring a 4 KiB page filled with Alien-S code; a subsequent sender read or write traps with `ERR_MOVED`, and the receiver re-verifies after sender retirement.
- **`elf-rogue <kernel|sibling|wx|nx|divide|flags|umip>`:** Runs `rogue-fault` with zero capabilities to trigger `#PF` (supervisor/sibling read, RX write, RW/NX fetch), `#DE` (`divide`), `#UD` after dirty `AC`/`DF` syscalls (`flags`), or `#GP` on Ring-3 `sgdt` under UMIP (`umip`, or `umip=off` without UMIP). `sibling` requires a live `kv-svc`.
- **`fs-put <key> <text>`, `fs-get <key>`, `fs-ls`, `fs-del <key>`:** Operate on the log from the kernel shell; `kv-put`, `kv-get`, `kv-ls`, and `kv-del` run the same operations via Ring-3 syscalls through `kv-svc`.
- **`fs-status`:** Reports `fs ready`, `fs ready: recovered torn superblock`, `fs ready: recovered torn tail`, `fs write-failed`, `fs cached: device unavailable`, or `fs unavailable`.

**User ELF isolation and ABI:**

- **Static ELF64 loader:** Accepts little-endian x86-64 `ET_EXEC` images inside the ELF window, rejects shared/overlapping load pages and W+X segments, requires entry inside file-backed executable bytes, and zeroes BSS and stack frames.
- **Address spaces & CR4 hardening:** Each process owns a 4-level CR3 sharing supervisor-only kernel/MMIO mappings (not KPTI; no microarchitectural side-channel claim). Page 0 is unmapped; text is RX (with no writable supervisor alias), `.rodata` is RO/NX, and `.data`/`.bss` are RW/NX. Advertised `SMEP`, `SMAP`, `UMIP`, and per-slot `PCIDE` (with flushing CR3 entry) are enabled.
- **Syscall registers (`user_abi.h`):** `RAX` holds syscall number/result, `RDI` is the local capability handle, `RSI`/`RDX`/`R10` carry arguments, and `RCX`/`R11` are clobbered. Handles are process-local, peer handles pin one target generation, `mint` attenuates, and revocation invalidates descendants.
- **Syscall operations:** `SYS_CAP_SEND`/`SYS_CAP_RECV` use a one-word mailbox; `SYS_MOVE_PAGE` writes a non-present tombstone and flushes the sender before mapping into the peer; `SYS_CONSOLE_WRITE` and `SYS_FS_*` validate permissions and ranges before reading user buffers; `SYS_YIELD`/`SYS_EXIT` require local run rights.
- **Trap entry & flag discipline:**
  - Boot configures `IA32_STAR`, `IA32_LSTAR`, `IA32_FMASK`, and `IA32_EFER.SCE`, disables inherited `SYSENTER`, and normalizes `RFLAGS = 2` (checked in `kernel_main`).
  - `SWAPGS` selects the process kernel stack; dedicated `#DB`, NMI, and `#MC` ISTs guard the pre-`SWAPGS` window (`#DB` before `SWAPGS` retires the process without touching GS).
  - Trap and syscall stubs clear `DF` and `AC` (`pushfq; andq; popfq` on all CPUs plus `CLAC` under SMAP) before C runs.
  - Before `SYSRETQ`, saved RIP must lie in the mapped lower-half executable range, RSP in the process stack, and flags are reduced to arithmetic flags (avoiding CVE-2012-0217). Scheduling uses `IRETQ`; user faults retire only that process, while CPL0 faults, NMI, `#DF`, `#MC`, and unhandled vectors are fatal.

**AlienFS on-disk log and VFS notes:**

- **Layout & checksums:** Uses 512-byte sectors 128 through 255 on disks with at least 256 sectors (raw shell writes to that range are rejected). Sector 128 is the superblock; up to 127 append records carry a little-endian IEEE CRC32 over the first 508 bytes (`afs_aln_crc32_at`/`afs_aln_crc32_in` 256-entry lookup table initialized by `afs_aln_ensure_tab`, verified at boot via `afs_aln_kat_ok` against KAT `0xCBF43926` over `"123456789"`).
- **Pipelined replay:** Reads the 64 KiB volume in 8 pipelined 8 KiB VirtIO-Blk batches (`os_block_read8k` / `boot_blk_read8k`, two 4 KiB chains per `QueueNotify`) plus one post-replay `os_block_ack_isr` (10 MMIO exits total; append commits remain single-sector writes), paired with 64-bit `afs_aln_zero_bytes`, lazy `high_slot` scans, and a 1-byte FNV-1a `khash` key tag.
- **Keys, values & durability:** A new disk must be zero-filled in the reserved range; the first put writes a versioned superblock and record. Keys are 1..32 bytes of `[A-Za-z0-9._-]` (excluding `.` and `..`); values are at most 256 bytes; deletes append records. On KVM, write acknowledgements follow `fdatasync`.
- **Crash recovery & bounds:**
  - Replay accepts a valid contiguous prefix plus at most one torn tail sector with a zero suffix (or a torn superblock if all record sectors are zero) without altering disk bytes; the next put repairs it.
  - Bad superblocks on used volumes, malformed checksum-valid records, or nonempty sectors past a hole fail closed. Uncertain writes latch `fs write-failed`; device loss after replay enters `fs cached: device unavailable`. `SYS_FS_LIST` pages live keys from cursor 0 (no compaction).
- **Companion pure VFS ([`lib/os/vfs.aln`](../lib/os/vfs.aln)):** Runs under `--caps none` with overflow-safe quotas, `y/os-ctr-next`, `os-vfs-immutable-p`, single-pass `segs-scan`, exact order-independent `max-dir < min-len` ancestor-skip, affine FBIP map builds, and `map-fold`.

---

## 6. Boot Benchmark Methodology

### Cold boot (`--bench` and `--bench-boot`)

`kvm_boot --bench` (shorthand for `--bench-boot --bench-warm`) measures cold and warm VM startup latency against Linux process and namespace baselines using `CLOCK_MONOTONIC_RAW`, writing RFC 8259 JSON (`schema: "alien-os-kvm-boot-bench/1"`):

- **Headline metric (`alienos_kvm_ps`):** Full cold VM creation and boot from before `open("/dev/kvm")` through exact `AlienOS x86-64 blk=ok\nos> ` and the first `ps\n` command through `ps active=0\nos> ` (`halt\n` and teardown excluded).
- **Companion VM metrics:** `alienos_kvm_banner` (cold boot to prompt) and `alienos_kvm_ps_delta` (`t_ps - t_banner`). Combined mode runs the cold arm while warm checkpoint VMs remain allocated; cold-only mode does not.
- **Linux baselines:** Each arm runs static libc-free `boot_probe` until `"ready\n"` arrives on the pipe (`waitpid` excluded):
  - `linux_posix_spawn`: `posix_spawn(boot_probe)`
  - `linux_fork_exec`: `fork()` + `execve(boot_probe)`
  - `linux_unshare_user_mnt_pid`: `unshare --user --map-root-user --mount --pid --fork boot_probe` (optional; marked `"skipped"` with `skip_reason` if unavailable)
  - `linux_clone_user_mnt_pid`: `clone(CLONE_NEWUSER|CLONE_NEWNS|CLONE_NEWPID)` + `execve(boot_probe)` (optional)
- **Packed COM1 and host I/O guards:**
  - Cold, full-wipe, and selective boot arms opt in via PVH to transmitting up to 4 guest bytes per I/O exit (`meta.serial_transport = "pvh-packed-com1"`), avoiding per-byte `rep outsb` exits under nested KVM.
  - The VMM admits only modeled COM1 accesses (2- and 4-byte writes only to THR with DLAB clear) and scalar ACPI shutdown (`0x604`), rejecting stage-boundary overflows, resetting `idle_lsr_polls`/`eof_lsr_polls` on transitions, guarding `STDOUT_FILENO`, and bounding Linux baseline EOF drains with a 5 s `poll()` + `SIGKILL`.
  - Normal boots and `--bench-user` use standard byte-wide UART. Boot measurements defer AlienFS replay, while the untimed witness mounts and exercises it.
- **Sampling and strict CPU pinning:**
  - Runs 1 untimed warmup and 31 rotated rounds (`runs = 31`, `warmup = 1`), recording nearest-rank `min_ns`, `median_ns`, `p95_ns`, `p99_ns`, `max_ns`, `mean_ns`, and raw `samples_ns`.
  - Pins to CPUs `[12, 13]` (`cpu_set_fallback = false`) when available, else the two lowest allowed CPUs (`cpu_set_fallback = true`). Metadata records numeric kernel release (`meta.kernel`), `cpu_model`, pinning fields, `8388608` RAM, and `131072` disk size with zero internal host paths.
- **Skip semantics:** Missing `/dev/kvm` or fewer than two pinnable CPUs prints `[SKIP] ...`, writes no JSON, and exits `77`. Optional namespace arms may downgrade to `"skipped"` only during warmup; a measured-round failure exits `1`. Cold means a fresh VM and vCPU per sample on a reused 131,072-byte disk file; Linux comparisons spawn processes under an already-running kernel.

### Warm-VM reset (`--bench` and `--bench-warm`)

The warm benchmark keeps one single-vCPU VM per checkpoint (PVH entry, pre-banner, and shell-ready) with no in-kernel IRQ chip, LAPIC, or PIT. Timing excludes VM creation, memory registration, disk open, ELF validation, and checkpoint capture.

Both `kvm_boot` and the standalone harness validate the private RAM checkpoint and hot RW slot and reject short, out-of-range, or nonzero-padding dirty bitmaps before copying. The standalone harness accepts `--cpus A,B` (invalid or duplicate indices return `2`).

- **PVH full-wipe baseline arms:**
  - `alienos_kvm_warm_banner` (`timing_scope: "reset-to-banner"`): wipes 8 MiB, reloads ELF/PVH and CPU/device state, and boots through `AlienOS x86-64 blk=ok\nos> `.
  - `alienos_kvm_warm_ps` (`timing_scope: "reset-to-ps"`): full-wipe reset through exact `ps active=0\nos> ` reply.
  - `alienos_kvm_warm_ps_delta` (`timing_scope: "banner-to-ps"`): `t_ps - t_banner` per sample.
- **Selective dirty-page warm-reset arms:**
  - `kernel.ld` splits hot file-backed `.data` + `.bss` into a 92 KiB `:data` `PT_LOAD` (Slot 0, bulk-copied without dirty logging) and cold `SHT_NOBITS` `.bss.cold` into a 488 KiB `:cold` `PT_LOAD` inside dirty-logged Slots 1 and 2.
  - Slots 1 and 2 restore only pages dirtied by `KVM_MEM_LOG_DIRTY_PAGES` or VirtIO write sites (`vm-mark-host-dirty` in `kvm_boot_virtio.aln` / `vblk_mark_dirty` in `kvm_boot_virtio.h`).
  - `alienos_kvm_warm_dirty_banner` (`timing_scope: "pre-banner-reset-to-banner"`): 31 samples of selective restore to pre-banner plus live boot through prompt.
  - `alienos_kvm_warm_dirty_reset` (`timing_scope: "ready-reset"`): 31 samples of selective restore to shell-ready (RAM, vCPU, MSRs, devices).
  - `alienos_kvm_warm_dirty_ps` (`timing_scope: "ready-reset-to-ps"`): 31 samples of selective restore to shell-ready plus live `ps\n` reply (strictly exceeds `ready-reset` on every sample).
- **Out-of-band isolation witness (`meta.warm_witness = "ring0-ring3-alienfs-read-only"`):**
  - Every warmup and measured round pairs with an untimed dirty/restore audit (32 per checkpoint, 96 total). Timed restores check four canary words; the paired audit verifies full 8 MiB SHA-256 and byte equality against the immutable snapshot and confirms the IPC secret is absent.
  - The witness spawns a Ring-0 domain, sends an IPC secret, runs Ring-3 `kv-svc` and `mover-worker`, mounts AlienFS, confirms `warm-reset-probe` is absent, requires `kv-put` to fail on the read-only disk, and verifies clean `ps`, `mem`, `elf-ps`, and re-execution after restore.
  - State replay runs through Pure-Alien [`kvm_boot_warm_cpu.aln`](../examples/alien_os/boot_x64/kvm_boot_warm_cpu.aln) in `kvm_boot` (and [`kvm_boot_warm_cpu.h`](../examples/alien_os/boot_x64/kvm_boot_warm_cpu.h) for standalone [`bench/alien_os/warm_kvm/warm_kvm_bench.c`](../bench/alien_os/warm_kvm/warm_kvm_bench.c) alongside [`kvm_boot_elf.h`](../examples/alien_os/boot_x64/kvm_boot_elf.h)), invalidating MMU state (skipping `flat_sregs` flush when `CR0.PG == 0`).
  - Under strict pinning with Invariant TSC (`CPUID 0x80000007:EDX[8]`) and a verified capture match, `warm_rewind_tsc` rewinds vCPU TSC in one `KVM_SET_DEVICE_ATTR` ioctl.
  - Warm VMs mask paravirtual CPUID, hide nested virt and PMU, probe MSRs on a disposable vCPU, fail closed if required syscall/SYSENTER/EFER/PAT/APICBASE/TSC_AUX/MISC_ENABLE/events/debug/XCR/MP/XSAVE/TSC controls are missing, and dirty `TSC_AUX`, `DR0`, `XMM0`, and a 2 s TSC offset during audits.
  - Disk length and SHA-256 are verified unchanged by both the VMM and the E2E runner.
- **Schema `/1` warm metadata:**
  - `meta.warm_witness`: `"ring0-ring3-alienfs-read-only"`
  - `meta.warm_verified_rounds`: `96`
  - `meta.warm_dirty_slots`: `3`
  - `meta.warm_msr_count`: integer `>= 14`
  - `meta.warm_restored_pages_max`: integer strictly in `(0, 2048)`
- **Sampling and fork isolation:** Warm RAM and its snapshot use `MADV_DONTFORK` to stay out of subprocesses. Selective arms resume after kernel init while full wipe reruns PVH init, making this an end-to-end checkpoint latency comparison rather than a generic snapshot format.
- **Committed JSON capture ([`boot_results.json`](../examples/alien_os/boot_x64/boot_results.json), AMD EPYC Genoa nested KVM, CPUs `[12, 13]`, 31 runs, 96 witness rounds):**
  - Selective ready reset: **78.3 µs** median.
  - Selective pre-banner to banner: **203.5 µs** median.
  - Selective ready reset to `ps`: **221.2 µs** median.
  - Full-wipe PVH reset: **761.5 µs** to banner, **869.4 µs** to `ps`.
- **Committed standalone `warm_kvm_bench` JSON capture ([`bench/alien_os/warm_kvm/results.json`](../bench/alien_os/warm_kvm/results.json), AMD EPYC Genoa nested KVM, CPUs `[24, 25]`, 31 runs, 37/37 SHA-256 RAM+vCPU+54 MSRs+disk witness rounds PASS, 0 leaks, `pvh-packed-com1`, shared busy host):**
  - Selective ready reset: **17.5 us** median (`31.0 us` p95; **10.4x** `linux_posix_spawn` `180.9 us`, **52.4x** `linux_unshare_user_mnt_pid` `916.3 us`; up from `8.98 us` prior baseline while end-to-end boot/banner/`ps` medians dropped `6-44%`, including `14-44%` on selective pre-banner/ready paths).
  - Selective pre-banner to banner: **154.1 us** median (`234.8 us` p95, `8` I/O exits; **1.17x** `linux_posix_spawn`).
  - Selective ready reset to `ps`: **222.9 us** median (`264.9 us` p95, `12` I/O exits; pre-banner to `ps` **299.8 us**).
  - Full-wipe PVH reset: **697.3 us** to banner, **807.1 us** to `ps`; cold KVM boot: **2.94 ms** to banner.
- **Earlier local verification (AMD EPYC Genoa nested KVM, CPUs `16,17`, 31 runs, 37/37 standalone and 96/96 integrated SHA-256 witnesses PASS, 0 leaks):**
  - Standalone `warm_kvm_bench` ready reset: **13.5-14.3 us**
  - Standalone `warm_kvm_bench` pre-banner to banner: **102.0-103.3 us**
  - Standalone `warm_kvm_bench` ready reset to `ps`: **134.1-136.1 us** (vs `linux_posix_spawn` **190.3 us**)
  - Integrated `kvm_boot` ready reset: **52.6-53.1 us**
  - Integrated `kvm_boot` pre-banner to banner / ready reset to `ps`: **170.4-174.8 us** / **189.0 us**
  - Note: local `make test-os-boot` runs leave committed `boot_results.json` and [`bench/alien_os/warm_kvm/results.json`](../bench/alien_os/warm_kvm/results.json) untouched; the E2E suite checks samples, metadata, and witnesses rather than host-dependent thresholds.

### Ring-3 syscall and moved-page workloads (`--bench-user`)

One booted single-vCPU VM runs an untimed warmup pair and 31 alternating measured pairs. `taskset -c 12-15` pins the process to CPUs 12..15 (`--bench-user` checks the inherited mask; `--bench-user-fallback` pins to the lowest four allowed CPUs when 12..15 are unavailable and records `cpu_set_fallback`).

The disk opens read-only, and `CLOCK_MONOTONIC_RAW` times from queuing each command to receiving its exact reply and prompt (including COM1 and ELF setup/teardown, excluding VM boot/halt). Both arms load and retire two ELF processes: `elf-bench-sys` runs 512 `SYS_YIELD` calls, and `elf-bench-move` moves one 4 KiB page back and forth 512 times with Ring-3 marker updates and yields.

Recorded whole-command latencies on CPUs 12..15 with standard COM1 ([`boot_results.json`](../examples/alien_os/boot_x64/boot_results.json) `user_elf`, 62 samples):

- **`elf-bench-sys`:**
  - **Median:** 915.6 µs
  - **p95:** 977.1 µs
  - **p99:** 981.7 µs
- **`elf-bench-move`:**
  - **Median:** 1,042.4 µs
  - **p95:** 1,066.0 µs
  - **p99:** 1,083.3 µs

---

## 7. End-to-End Verification

Run the full pure-Alien E2E suite to validate ELF64/PVH/Multiboot2 headers, golden transcripts, Ring-3 ELF execution and hardware fault isolation, AlienFS persistence across cold reboots, and benchmark reports:

```bash
# Strict pinned E2E + benchmarks on CPUs 12-15 (preferred [12, 13] boot pair, [12..15] user set)
taskset -c 12-15 env PATH="$PWD/build:$PATH" build/alien-run --lib-dir lib \
  tests/os/run_os_boot_test.aln

# Portable fallback E2E + benchmarks on CPUs 16-19 ([16, 17] boot pair, [16..19] user set)
taskset -c 16-19 env PATH="$PWD/build:$PATH" build/alien-run --lib-dir lib \
  tests/os/run_os_boot_test.aln

# Explicit workdir and benchmark JSON output path
PATH="$PWD/build:$PATH" build/alien-run --lib-dir lib \
  tests/os/run_os_boot_test.aln /tmp/alienos-boot /tmp/alienos-boot/boot_results.json

# Functional E2E only (skip benchmarks)
PATH="$PWD/build:$PATH" build/alien-run --lib-dir lib \
  tests/os/run_os_boot_test.aln --no-bench /tmp/alienos-boot

# Fail-closed CI gate (fails on any skip, including missing /dev/kvm or disabled benchmarks)
PATH="$PWD/build:$PATH" build/alien-run --lib-dir lib \
  tests/os/run_os_boot_test.aln --require-kvm /tmp/alienos-boot
```

CLI options (`[--require-kvm] [--no-bench] [WORKDIR [RESULTS_JSON]]`):

- **Default working directory:** omitting `WORKDIR` creates a temporary directory removed on exit.
- **Benchmark harness validation:**
  - When `RESULTS_JSON` is omitted, `--bench` writes `<WORKDIR>/boot_bench.json` (user report goes to `<WORKDIR>/user-bench.json`).
  - The suite seeds a fresh 131,072-byte `bench.img`, checks report-alias rejection and reason-specific disk guards (missing, 65,536-byte non-AlienFS, corrupt superblock, `warm-reset-probe` present), validates `--bench`, `--bench-boot --bench-warm`, and `--bench-warm` reports, and confirms `bench.img` stays byte-identical.
  - A test-only launcher rejects six deliberate restore omissions (`slot1`, `slot2`, `host-bitmap`, `dr0`, `tsc`, `xsave`) and invalid fault names with zero JSON emitted. Strict affinity rejection is checked in both reference and fallback modes.
- **Skip handling:** KVM exit `77` counts as a skip only when `/dev/kvm` is absent or inaccessible and `--require-kvm` is unset. Under `--require-kvm`, every skip fails closed (except pre-UMIP CPUs reporting `skip-host` on the UMIP check).
- **Skipping benchmarks:** pass `--no-bench` or set `ALIEN_OS_BOOT_NO_BENCH=1` (prints `[SKIP]` and `[PASS-WITH-SKIPS]`; incompatible with `--require-kvm`).

Scripted KVM and host verification coverage:

1. **VM #1 (65,536-byte zeroed disk, 128 sectors):**
   - Runs `uname`, `bootinfo` (`proto=pvh memmap=2 ram=8388608`), `spawn alpha`/`beta`, `ps`, `send 0 1 ping`, `blk-write`/`blk-read` at sector 3, oversized LBA recovery, `blk-write4k`/`blk-read4k` at sector 8, and exact capacity boundary checks (`127` ok / `128` fail; 4 KiB `120` ok / `121` fail).
   - Verifies `revoke 0` (`epoch=2`), stale `send` rejection, Ring-3 `#PF`/`#GP`/`#UD` fault isolation, slot reuse `spawn gamma` + `revoke 0` (`epoch=3`), `mem`, `ps`, and `halt`.
2. **Disk bytes:** verifies `disk.img` on the host is 65,536 bytes with `hello-sector-3` at byte 1536, `hello-4k-block` at byte 4096, and zeroes elsewhere.
3. **VM #2 (cold reboot on the same disk):** verifies clean `ps active=0` and `mem used=0 free=8`, persisted 512 B sector 3 and 4 KiB sector 8 data, and `halt`.
4. **Regression VMs:**
   - `kfault pf` and `kfault df` (IST1/IST2 panic diagnostics, exit `1` on port `0xf4`, never triple fault).
   - `--no-start-info` (`AlienOS: bad boot info`), `--blk-slot 3 --blk-legacy-used`, `--blk-stall`, fail-closed port probes (`0x80` OUT, `0x21` IN, `0x3fd` OUT, unnegotiated 4-byte `0x3f8`), and interactive piped-stdin mode.
5. **Host-only guards:**
   - Verifies stale-output/dangling-symlink cleanup, independent `alien-ir-verify --strict-unpriv` on all four `work/*.mir` dumps (`33/33` kernel + `3/3` user on x86-64 and AArch64) with canonical `.elf.map`/export parity, and pristine vs tampered/missing/fake-verifier `--check-mir` checks.
   - Verifies the hot/cold `PT_LOAD` split (`<= 96 KiB` `:data` + `SHT_NOBITS` `:cold`), **27 malformed-ELF rejections** before opening `/dev/kvm` (`--kvm-dev /nonexistent/...` exits `1`, never `77`), `O_NONBLOCK` FIFO/regular-file guards, `EXIT_NO_KVM = 77`, `--timeout` watchdog, strict CLI exit-2 parsing, and `vmm_policy_test.aln` (shared by `kvm_boot.c` and `warm_kvm_bench.c`).
6. **User ELF and AlienFS:**
   - Verifies all 32 exception descriptors, advertised CR4 protections (`SMEP`, `SMAP`, `UMIP`, `PCIDE`), `--nosmap`/`--noumip` negative controls, Ring-3 `AC`/`DF` flag-leak witness (`dirty_traps=3 flag_leaks=0`), and Ring-3 UMIP `sgdt -> #GP` (`umip_vec=13`).
   - Exercises user faults (`kernel`, `sibling`, `wx`, `nx`, `divide`, `flags`), moved-page transitions, exact disk bytes across clean replay, torn-write recovery, and post-replay stalls, and read-only rejection of bad magic/version/bounds, noncanonical keys, corrupt data, and holes.

---

## 8. Scope and Non-Goals

This is a single-vCPU cooperative demonstration with four process slots and synchronous polled I/O. Only the three embedded programs may run; there is no API to install arbitrary ELFs.

A process that never returns to the kernel can starve its peers, so the scheduler is not a preemptive resource-isolation boundary. The integer-only user ABI omits FPU/SIMD context, dynamic linking, and a general-purpose allocator.

AlienFS is a fixed-size key-value log, not a POSIX filesystem, and its durability guarantee applies to the write-through KVM launcher. SMP, APIC/IRQ-driven devices, PCI enumeration, networking, filesystem compaction, and external hypervisors are out of scope.
