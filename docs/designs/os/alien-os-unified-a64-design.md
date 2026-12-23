# AlienOS Unified AArch64 Design: Dual-Tier Capstone Bring-Up on `examples/alien_os/unified_a64/`

- **Status**: approved per [`docs/design-review.md`](../../design-review.md).
- **Profile**: `CAPSTONE-A64-V1` brings AlienOS Capstone to AArch64 via a dual-tier strategy.
  - Tier 1: native `EM_AARCH64` execution of the shared `--strict-unpriv` MIR-verified Capstone leaves under `qemu-aarch64` or native `ubuntu-24.04-arm`.
  - Tier 2: freestanding EL1/EL0 bare-metal AArch64 microkernel in `examples/alien_os/unified_a64/` targeting `qemu-system-aarch64 -M virt-8.2,gic-version=3 -cpu max` and native Linux KVM-arm64 `-cpu host` for the reduced Verified Boot + FloorPort + `blk_drv` + `files` CoW + `nic_drv`/`NetBroker` profile.
  - VirtIO-GPU/Desktop is explicitly deferred to `CAPSTONE-A64-V1.1`.
- **Builds On (Coordinated Owned Tool Edits Only; Zero Peer Edits)**:
  - [`docs/designs/os/alien-os-capstone-design.md`](alien-os-capstone-design.md) (`CAPSTONE-KVM-V1` on `examples/alien_os/unified_x64/`).
  - [`examples/alien_os/unified_x64/capstone_leaves.aln`](../../../examples/alien_os/unified_x64/capstone_leaves.aln) (owns the shared Capstone leaf list),
    [`examples/alien_os/unified_x64/capstone_net_leaves.aln`](../../../examples/alien_os/unified_x64/capstone_net_leaves.aln),
    [`examples/alien_os/unified_x64/test_capstone_leaves.aln`](../../../examples/alien_os/unified_x64/test_capstone_leaves.aln) (owns the leaf test vector count),
    and [`examples/alien_os/unified_x64/unified_abi.h`](../../../examples/alien_os/unified_x64/unified_abi.h) (all consumed unmodified; zero edits to `examples/alien_os/unified_x64/*`).
  - Coordinated owned tool edits: `tools/ir_verify/xa_irv_a64_frame.aln` (extended with fixed D4a opcodes in `A64-W2`) and `tools/os_capstone_pack.aln` (extended with `--arch aarch64` in `A64-W3`); zero edits to peer `lib/os/*` or `lib/crypto*`.
  - Alien AArch64 compiler backend (`--target aarch64-linux`), MIR verifier (`build/alien-ir-verify`), and CI matrix (`.github/workflows/multi-target.yml` with `qemu-aarch64` on x86-64 and native `ubuntu-24.04-arm`).
- **Hard Boundaries**:
  - **`CRYPTO_HITS = 0`**: zero edits to crypto-owned files (`lib/crypto*`, `lib/acr_tls*`, `lib/acr_quic*`, `lib/asn1.aln`, `lib/webauth.aln`, `tools/ir_verify/xa_irv_ct*`, `bench/verify/crypto/`).
    SHA-256 and Ed25519 leaves exercised in Tier 1 are the existing Capstone leaves in `examples/alien_os/unified_x64/capstone_leaves.aln` (not `lib/crypto*.aln`).
    AArch64 MIR verification checks memory safety, frame discipline, and unprivileged-ISA confinement (not constant-time taint, which remains crypto-owned).
  - **Peer Ownership Respect**: zero edits to peer-owned `lib/os/{fs,hal,boot,ui,net}_*.aln` or `lib/os/keystore*.aln` internals.
  - **Pure ASCII, Zero Tables, Zero Em Dashes**: strictly open-source; zero Markdown pipe or HTML tables, em dashes, or fabricated benchmark claims.

---

## 1. Goals, Dual-Tier Execution Strategy & Explicit Non-Goals

### 1.1 Dual-Tier Execution Strategy

To guarantee real AArch64 machine-code execution on x86-64 developer/CI hosts AND bare-metal EL1/EL0 microkernel execution on `qemu-system-aarch64` / native KVM-arm64 hosts, `CAPSTONE-A64-V1` splits into two complementary tiers:

1. **Tier 1 (Native AArch64 Leaf Execution via `qemu-aarch64` & Native ARM64)**:
   - Adds a new AArch64 Typed Alien-S object emitter (`xa-capstone-emit-a64-obj` in `examples/alien_os/unified_a64/build_a64_leaves.aln`, distinct from existing A64 MIR-dump coverage `xa-capstone-emit-a64-dump` in `capstone_leaves.aln`) targeting Alien's real `--target aarch64-linux` backend, producing freestanding `.o` objects (zero GC or `rt_*` runtime dependencies for pure Typed Alien-S leaves), and providing `--emit-vectors` and `--check` modes for the SHA-256-pinned vector manifest.
   - Partitions leaves into three disjoint classes: (a) **ISA-independent policy leaves** (`capstone_leaves.aln`, `capstone_net_leaves.aln`), (b) **legacy-format test subjects** (`elf_hdr_check` x64 `e_machine == 62`), and (c) **new AArch64 platform leaves** (`elf_hdr_check_a64` requiring `e_machine == 183`, rounded `PT_LOAD` overlap checks, and file-backed `PF_X` `e_entry`, plus AArch64 PTE/tombstone encoders) with explicit Lean refinement obligations.
   - Verifies every compiled leaf with `build/alien-ir-verify --strict-unpriv` on AArch64 MIR.
   - Records a **per-symbol byte-for-byte provenance receipt** across BOTH Tier 1 (`unified_a64_leaf_harness`, W1 `A64-T1a`) and Tier 2 (`unified_a64.elf`, W2 `A64-T1b` and W3 release `A64-T1c`).
     It compares the actual resolved instruction bytes of each leaf symbol in the `.o` file directly against the final linked ELF symbol bytes (asserting exact byte equality, with an explicit relocation allowlist of zero external symbols and only intra-object PC-relative `BL` resolved identically).
   - Links the `.o` objects with a Linux-ABI AArch64 C test harness (`unified_a64_leaf_harness`) and executes an independently reviewed, SHA-256-pinned vector manifest (`examples/alien_os/unified_a64/leaf_vectors.bin`) as real `EM_AARCH64` machine code (`make test-os-unified-a64`) on both mandatory CI lanes (`qemu-aarch64` and `ubuntu-24.04-arm`).
   - Legacy `elf_hdr_check` (Class (b)) is linked ONLY in the Tier-1 differential harness, NOT in the production Tier-2 `unified_a64.elf` kernel (Section 3 gives per-class linkage).
2. **Tier 2 (Freestanding EL1/EL0 AArch64 Microkernel: `CAPSTONE-A64-V1` Reduced Profile)**:
   - Implements a freestanding EL1/EL0 AArch64 microkernel (`entry_a64.S`, `mmu_a64.c`, `gicv3_a64.c`, `virtio_mmio_a64.c`, `kernel_a64.c`, `user_a64_start.S`) sharing the full `unified_abi.h` syscall surface (`0..26`) and wire formats.
   - Pins a reduced, self-consistent vertical-slice profile (`CAPSTONE-A64-V1`: Verified Boot + FloorPort + `blk_drv` + `files` CoW + `nic_drv`/`NetBroker`, deferring VirtIO-GPU/Input/Desktop to `CAPSTONE-A64-V1.1`) with its own signed `AOSI1-A64` IPC/requires graph (preserving `lib/os/boot_policy.aln` bijection), `AOSH1-A64` `0x200`-stride VirtIO-MMIO selectors, and `AOSN1-A64` direct-export UDP policy (explicit non-consent export rule since desktop consent is deferred to V1.1).
   - Targets ARMv8.1+ with mandatory `FEAT_PAN` and PSCI secondary-CPU startup under pinned QEMU TCG and local KVM-arm64 launcher commands.

### 1.2 Pinned Launcher Commands & Honest Host-Toolchain / CI Gating

- **Tier 1 (`--require-a64-user`)**: Supported on x86-64 hosts with `qemu-aarch64` and native `aarch64` Linux runners (`ubuntu-24.04-arm`). Prints `[SKIP]` if absent or unusable; fails closed under `--require-a64-user`.
- **Tier 2 Build (`clang --target=aarch64-unknown-none-elf` + `ld.lld`)**: Preflighted in `tools/scripts/setup-deps.sh --check`. Host-runnable C harness code is covered by `make test-sanitizers`; freestanding bare-metal EL1 kernel C sources are explicitly exempt from Linux ASan/UBSan and built with `-Wall -Wextra -Werror`.
- **Tier 2 Pinned System Launchers & Qualification Targets (`--require-a64-qemu` / `--require-a64-kvm`)**:
  - **QEMU TCG Qualification Profile (CI & x86-64/ARM64 hosts; pinned target `qemu-system-aarch64` 8.2.x / 9.x with `-M virt-8.2,gic-version=3`, strictly non-vhost, non-iothread software VirtIO with `cache=writethrough,aio=threads` honoring `fdatasync`)**:
    the launcher opens `floor_a64.img` (`O_RDWR | O_NOFOLLOW`), takes `flock(LOCK_EX | LOCK_NB)` on that open descriptor (`fd=3`), and launches:

    ```sh
    qemu-system-aarch64 -M virt-8.2,gic-version=3 -cpu max -smp 4 -m 256M -nographic \
      -global virtio-mmio.force-legacy=false -kernel unified_a64.elf \
      -device loader,file=boot_info_a64.bin,addr=0x40006200,force-raw=on \
      -add-fd set=1,fd=3 -drive file=/dev/fdset/1,if=none,id=d2,format=raw,cache=writethrough,aio=threads \
      -device virtio-blk-device,drive=d2 -netdev user,id=n0 -device virtio-net-device,netdev=n0 \
      -drive if=none,id=d0,format=raw,cache=writethrough,aio=threads,file=capstone_a64_disk.img \
      -device virtio-blk-device,drive=d0
    ```

    The 3 VirtIO-MMIO devices are attached in deterministic reverse order for QEMU `virt-8.2` slot allocation (`slot 0 = d0`, `slot 1 = n0`, `slot 2 = d2`), with `d2` bound directly to the locked FD rather than reopened by pathname.
  - **Local KVM-arm64 Qualification Profile**: identical pinned `-M virt-8.2,gic-version=3` reverse-order device/loader topology with `-accel kvm -cpu host`, `-global virtio-mmio.force-legacy=false`, and `cache=writethrough,aio=threads` (local-only since GitHub `ubuntu-24.04-arm` runners lack `/dev/kvm`; fails closed under `--require-a64-kvm` and never reports PASS without observed guest completion markers).
    Out-of-process / `vhost` / `iothread` VirtIO backends are explicitly forbidden under `CAPSTONE-A64-V1`.
  - **Honest Qualification Target**: this topology is a **qualification target** (not a pre-certified universal claim) until W2/W3 executes the qualification gates on a specific host QEMU build and KVM kernel.
    The gates are `A64-T7`/`A64-T9` on QEMU TCG and `A64-T8` with `--require-a64-kvm` on local KVM, verifying exact published launcher command topology, per-role live IRQ delivery, and permanent DMA aperture quarantine on reset/death.

### 1.3 Explicit Non-Goals

- **No AArch32 / EL2 Hypervisor Mode**: `unified_a64` executes strictly in AArch64 EL1 (kernel) and EL0 (domains).
- **No VirtIO-GPU / Desktop in `CAPSTONE-A64-V1`**: Display/Input/Consent UI is deferred to `CAPSTONE-A64-V1.1`.
- **No `C-PQ1` In-Guest ML-DSA-65 in `CAPSTONE-A64-V1`**: Stage 1 on AArch64 uses classical Ed25519 in-guest (with offline hybrid verification in `tools/os_capstone_pack.aln`); `C-PQ1` remains explicitly open until the freestanding AArch64 ML-DSA-65 leaf lands.

---

## 2. ISA Parity, Memory/Quiescence/ABI Contracts & D4a MIR Scope

### 2.1 Complete EL1/EL0 Memory, PAN, ASID, Syscall, VirtIO-MMIO & GICv3 Contracts

- **Mandatory `FEAT_PAN` & Fault-Safe User-Copy Cleanup**:
  - Boot fails closed if `ID_AA64MMFR1_EL1.PAN == 0`.
  - `SCTLR_EL1.SPAN = 0` automatically sets `PSTATE.PAN = 1` on every EL1 exception entry. User-copy helpers bracket EL0 accesses with `MSR PAN, #0` / `MSR PAN, #1` rather than `LDTR`/`STTR` so byte and multi-byte copy paths stay uniform without duplicating unprivileged instruction variants, paired with an exception fixup table that unconditionally re-asserts `PAN = 1` on every fault or IRQ return inside user-copy cleanup and returns `AOS_EFAULT` (tested in `A64-T5`).
- **Address Map, `TCR_EL1`, `MAIR_EL1`, W^X & Timer Policy**:
  - `TTBR1_EL1` kernel VA base: `0xffff_0000_4000_0000` (with early identity-map teardown immediately after MMU enable so `U_LO = 0x40000000` never collides with QEMU `virt` RAM PA `0x40000000`).
  - `TCR_EL1`: `T0SZ = 16`, `T1SZ = 16`, 4 KiB granule (`TG0 = 0`, `TG1 = 2`), `A1 = 0` (ASID in `TTBR0_EL1[63:48]`), 8-bit ASID (`AS = 0`).
  - `MAIR_EL1`: `Attr0 = 0xFF` (Normal WB-WA RAM), `Attr1 = 0x00` (`Device-nGnRnE` for PL011 `0x09000000`, GICv3 `0x08000000`/`0x080a0000`, VirtIO-MMIO `0x0a000000` stride `0x200`, all `PXN=1, UXN=1`), `Attr2 = 0x44` (Normal Non-Cacheable for VirtIO DMA apertures, paired with `DSB OSHST`/`DSB OSHLD`).
  - **Strict W^X**: kernel text (`AP=EL1-RO, PXN=0, UXN=1`), kernel data (`AP=EL1-RW, PXN=1, UXN=1`), user text (`AP=EL0-RO, PXN=1, UXN=0, nG=1`), user data (`AP=EL0-RW, PXN=1, UXN=1, nG=1`).
  - **Timer Side-Channel Policy**: `CNTKCTL_EL1.EL0VCTEN = 0` traps EL0 `CNTVCT_EL0` reads, forcing domains through `SYS_CLOCK_NS`.
  - **Strict Break-Before-Make (BBM)**: Every live PTE mutation (`SYS_MEM_UNMAP`, `SYS_IPC_SEND_MOVE` tombstone, W^X change) writes an invalid PTE, executes `DSB ISHST; TLBI VAE1IS, Xt; DSB ISH`, and only then writes the replacement PTE.
- **Two Distinct SMP Cuts (Live-Sender Move Cut A vs Domain-Death Cut B)**:
  - Every EL0 PTE sets `nG = 1`. Each domain slot `s in 0..15` (`ST_ND = 16 <= 255`) is pinned to `ASID = s + 1`.
  - **Cut A (Live-Sender `SYS_IPC_SEND_MOVE` Page Cut, Shared Arbitration Lock Order & Exactly-Once Finalizer)**: under `FrameLock -> SchedLock` (strictly matching V1 Section 2.3 lock order), BEFORE releasing locks for the SGI TLB-sync wait, validate and reserve BOTH sides:
    - (a) Capture `recv_slot`, `recv_gen = doms[recv_slot].dom_gen`, verify `!doms[recv_slot].ipc_closed && doms[recv_slot].D_STATE != DS_DYING`, and reserve a `MOVE_SLOT_RESERVED` slot (`move_slot_owner_gen[k] = recv_gen`) and a `ring32` reservation credit (`ring_reserved++`) on `recv_slot`.
    - (b) Set the source frame `frame_owner = KERNEL_MOVE_INFLIGHT` with `(move_src_slot = sender_slot, move_src_gen = sender_gen)`, increment `sender.move_inflight_cnt++`, perform BBM invalidation (`PTE = 0; DSB ISHST; TLBI VAE1IS, va; DSB ISH`), write `PTE_MOVED_TOMBSTONE` into the sender's L3 PTE, and snapshot `sender.loaded_cpu_mask`.
    - While the SGI TLB-sync wait runs outside `FrameLock` and `SchedLock`, any concurrent `SYS_MEM_UNMAP` on `va` observes `KERNEL_MOVE_INFLIGHT` and returns `AOS_EBUSY`.
      Any concurrent sender Cut-2 sees `sender.move_inflight_cnt > 0` / `KERNEL_MOVE_INFLIGHT` and defers freeing that frame to the move finalizer.
    - Cut 1 sets `DS_DYING` under `SchedLock` (and sets `doms[r].ipc_closed = 1` under `FrameLock -> SchedLock` BEFORE Cut 2 runs).
    - Upon SGI completion (or 500 ms timeout), Cut-A publication acquires the exact same `FrameLock -> SchedLock` lock order and resolves via ONE **exactly-once finalizer** `move_inflight_finalize_locked(pa, recv_slot, recv_gen, sender_slot, sender_gen, outcome)` under `FrameLock`:
      - **Publish (`outcome == OK` and `doms[recv_slot].D_STATE != DS_DYING && !doms[recv_slot].ipc_closed && doms[recv_slot].dom_gen == recv_gen && doms[sender_slot].D_STATE != DS_DYING && doms[sender_slot].dom_gen == sender_gen`)**:
        atomically transfer `frame_owner` to `(recv_slot, recv_gen)`, publish `pa` to `MOVE_SLOT_PUBLISHED`, enqueue the descriptor using the reserved `ring32` credit, and decrement `sender.move_inflight_cnt--` while holding `FrameLock` (preventing a receiver from crossing Cut 1 between revalidation and queue publication).
      - **Abort (`receiver` dead/respawned, `sender` dead/respawned, or both endpoints dead mid-move)**: authorize releasing receiver slot `k` and `ring_reserved--` ONLY when ALL THREE hold: `doms[recv_slot].dom_gen == recv_gen && doms[recv_slot].move_slot_state[k] == MOVE_SLOT_RESERVED && doms[recv_slot].move_slot_owner_gen[k] == recv_gen` (zero cross-generation credit corruption).
        Scrub and free `pa` back to `G_POOL` exactly once and decrement `sender.move_inflight_cnt--`; if `sender` is `DS_DYING` and `move_inflight_cnt == 0`, wake the Cut-2 reaper so both-endpoints-dead reclamation completes cleanly without deadlock or leak.
        Return `AOS_ESTALE` when the sender is still live.
      - **Timeout (`outcome == TIMEOUT`)**: authorize releasing receiver slot `k` and `ring_reserved--` ONLY when ALL THREE Abort generation conditions hold, transition `pa` to permanent `KERNEL_QUARANTINE` (never returned to `G_POOL`), decrement `sender.move_inflight_cnt--`, and set `sender.quarantined = 1`.
        Timeout then acquires `SchedLock` to call the shared `cut1_end_locked(sender_slot, sender_gen)` primitive below.
        ONLY if `cut1_end_locked` returns `1` (first transition for `(sender_slot, sender_gen)`) does timeout submit the post-unlock Cut-2 drain handoff.
        If it returns `0` (already `DS_DYING` or stale generation), timeout submits ZERO drain work and simply signals the existing Cut-2 reaper if `sender.move_inflight_cnt == 0`.
  - **Cut B (Domain-Death Two-Cut Quiescence & Kernel Continuation Drain)**:
    - **Scheduler Switch & Continuation Tracking**: Every CPU maintains `percpu[c].loaded_dom = (slot, gen)` (published under `SchedLock` before `ERET` only when `D_STATE == DS_RUNNABLE && dom_gen == expected_gen`) AND `percpu[c].in_dom_syscall` (marking any active EL1 syscall/continuation holding a reference to `(slot, gen)`).
    - **Cut 1 (`cut1_end_locked(slot, expected_gen) -> int`, Single-Owner Close & Drain Contract)**: EVERY Cut-1 caller (ordinary fault, exit, kill, AND Cut-A move timeout) MUST call the shared `cut1_end_locked(slot, expected_gen)` under `SchedLock`.
      - Inside `SchedLock`, `cut1_end_locked` checks **`doms[slot].used && doms[slot].dom_gen == expected_gen && (doms[slot].D_STATE == DS_RUNNABLE || doms[slot].D_STATE == DS_RUNNING || doms[slot].D_STATE == DS_BLOCKED)`** (strictly requiring a currently published, live, retirable incarnation -- rejecting `DS_DYING`, `DS_FREE`, unused slots, and stale generations):
        - If false, it returns `0`, leaves slot state untouched, and the caller submits ZERO drain work.
        - If true, it atomically marks `DS_DYING` AND sets `g_health_state = HEALTH_DEGRADED` when `(slot, expected_gen)` is a critical `AOSI1-A64` service, returning `1` as the **sole authority** to enqueue the post-unlock Cut-2 drain handoff for `(slot, expected_gen)`.
      - This guarantees at most one Cut-2 drain per incarnation across the entire slot lifecycle, NO CPU can commit a pending switch to `(slot, gen)`, and NO `SYS_FLOOR_OP(ADVANCE)` can authorize after Cut 1.
      - Every EL1 IRQ/syscall exit checks `percpu[c].cur_dom_dying`, switches `TTBR0_EL1` to the idle kernel PT + `ISB`, and redirects `ELR_EL1`/`SPSR_EL1` away from the retiring domain BEFORE `ERET`.
      - Clearing `percpu[c].loaded_dom` and `percpu[c].in_dom_syscall` happens **strictly AFTER** `TTBR0_EL1` + `ISB` + exception-frame switch-away AND completion of any active kernel continuation referencing `(slot, gen)`, so SGI ack certifies BOTH zero EL0 resumption AND zero active kernel continuations holding retiring resources.
    - **Cut 2 (Quiesce & Invalidate) & Monotonic Boot-Wide Generation Counter**: release `SchedLock`, send GICv3 SGI 0 kick outside `SchedLock`, and wait for every CPU to clear `(slot, gen)` from both `percpu[c].loaded_dom` and `percpu[c].in_dom_syscall` (bounded 500 ms -> quarantine on stall).
      - Clear all receiver move reservations under `FrameLock` (`move_slot_state[k] = MOVE_SLOT_FREE; move_slot_owner_gen[k] = 0; ring_reserved = 0` so a late finalizer can never debit a replacement incarnation's ring).
      - Execute `DSB ISHST; TLBI ASIDE1IS, asid; DSB ISH; ISB` before reusing any frame or ASID.
      - Finally, atomically invalidate the slot under `SchedLock` (`doms[slot].dom_gen = 0; doms[slot].used = 0; doms[slot].D_STATE = DS_FREE`) so no delayed retirement request can ever match a freed slot before respawn.
      - On respawn (`SYS_DOMAIN_SPAWN_CERT (25)`), published `dom_gen` values are allocated strictly monotonically from a separate boot-wide 52-bit counter `g_next_dom_gen` (`1 .. (1ull << 52) - 1`, independent of cleared slot fields, never zero and never reused for any slot during a boot, failing closed with `AOS_ENOMEM` on exhaustion).
      - Gated in `A64-T6`.
- **Complete `0..26` Syscall Register Contract (Exact Parity With `unified_abi.h`), Synthetic Timeout vs Error Distinction & Split Return Paths**:
  - **Authoritative Numbering (`examples/alien_os/unified_x64/unified_abi.h`, `0..26`, `SYS_COUNT = 27`)**: `SVC #0` with `X8 = nr`, `X0..X5 = args` matching `unified_abi.h` (`rdi, rsi, rdx, r10, r8, r9`), `X0 = primary return`, `X1..X4 = secondary outputs` (unused outputs zeroed), and **`X8` explicitly zeroed on `SVC #0` return**. `X8 >= SYS_COUNT (27)` or `SVC #imm` with `imm != 0` is rejected (`AOS_ENOSYS` / fault, `X1..X4 = 0`).
  - **Reduced-Profile Syscall Policy**:
    - **`SYS_DOMAIN_SPAWN (9)` & `SYS_DOMAIN_SPAWN_ELF (18)`**: explicitly disabled (`AOS_ENOSYS`, `X1..X4 = 0`) in Capstone release mode (`G_A64_BOOT_INFO_FLAG_CAPSTONE`) so ALL domain creation MUST go through `SYS_DOMAIN_SPAWN_CERT (25)` backed by kernel-held authenticated snapshots and the signed `AOSI1-A64` graph (gated in `A64-T4b`/`A64-T7`).
    - **`SYS_BLK_IO (19)`**: carries BOTH block ops (`BLK_OP_READ/WRITE/STATUS/FLUSH/INIT`) AND NetBroker index ops (`NET_OP_TX_IDX = 7`, `NET_OP_RX_IDX = 8`), matching `unified_abi.h` exactly (no separate unnumbered `SYS_NET_IDX` syscall).
    - **`SYS_CAP32_OP (20)`**: enables ONLY the Space-Epoch subops (`CAP32_OP_SPACE_MUT_BEGIN`, `CAP32_OP_SPACE_MUT_END`, `CAP32_OP_SPACE_MUT_RECOVER`, strictly restricted to `files (3)`) while returning `AOS_ENOSYS` for desktop consent subops (`TICKET_CREATE`, `MINT`, `CONSUME`, `REVOKE`, `SNAPSHOT_EGRESS`).
    - **`SYS_GPU_COMMIT (21)` & `SYS_INP_RECV (22)`**: return `X0 = AOS_ENOSYS` with `X1..X4 = 0`.
  - **Explicit Per-Op Contracts**:
    - `SYS_IPC_SEND_MOVE (6)`: inputs `X0 = dst_cap`, `X1 = msg_word`, `X2 = page_va`, `X3 = send_flags` (bit 0 = `IPC_F_MOVE_PAGE`, bit 1 = `IPC_F_REPLY`, bits `2..63` MUST be `0` else `AOS_EINVAL`), `X4 = reply_tok_in` (`0` for non-reply); outputs `X0 = 0` on success (`X1 = reply_tok_out`, `X2..X4 = 0`) or `X0 = negative AOS_E*` (`X1..X4 = 0`).
    - `SYS_IPC_RECV (7)` (non-blocking) & `SYS_IPC_WAIT (8)` (blocking): input `X0 = self_cap`, `X1 = wait_flags` (bit 0 = blocking; `SYS_IPC_WAIT (8)` forces bit 0 = 1).
      - On **immediate or resumed message**: `X0 >= 0` (`msg_word`), `X1 = ((u64)src_dom_id << 32) | (u64)recv_meta_flags` (`recv_meta_flags` bit 0 = `has_moved_page`, bit 1 = `synthetic_timeout`), `X2 = moved_page_va`, `X3 = src_dom_gen`, `X4 = reply_token`.
      - On **synthetic timeout reply from `DOM_KERNEL`**: `X0 >= 0` with `CAP_MSG_ERR` bits set, `X1 = ((u64)1 << 32) | 2u` (`src_dom_id == 1 (DOM_KERNEL)`, `recv_meta_flags` bit 1 set), `X2 = 0`, `X3 = 0`, `X4 = expired_reply_token`.
      - On **syscall error**: `X0 < 0` (negative `AOS_E*`) and `X1..X4 = 0`.
    - `SYS_DOM_IDENT (23)`: input `X0 = out_va`; output `X0 = 0` or negative `AOS_E*`, `X1..X4 = 0`.
    - `SYS_FLOOR_OP (24)`: inputs `X0 = floor_cap`, `X1 = op`; outputs `X0 = status/floor`, `X1 = OutcomeCode`, `X2..X4 = 0`.
    - `SYS_DOMAIN_SPAWN_CERT (25)`: inputs `X0 = spawn_cap`, `X1 = dom_id`; outputs `X0 = (slot_idx << 52) | dom_gen` (or negative `AOS_E*`), `X1..X4 = 0`.
    - `SYS_SVC_READY (26)`: inputs `X0 = dep_obs_va`, `X1 = store_gen`; outputs `X0 = ready_ver` (or negative `AOS_E*`), `X1..X4 = 0`.
  - **Split Return Contracts**:
    - **Synchronous `SVC #0` Syscall Return**: Preserves callee-saved `X19..X30` and `SP_EL0`, writes defined return regs `X0..X4`, and zeroes `X5..X18` (including `X8`) before `ERET`.
    - **Asynchronous IRQ / Preemption / Fault Return**: Saves and restores ALL EL0 GPRs `X0..X30`, `SP_EL0`, `ELR_EL1`, and `SPSR_EL1` transparently without scrubbing live EL0 state.
  - **Concrete V1 FP/SIMD Policy**: `CPACR_EL1.FPEN = 0b00` traps all EL0 FP/SIMD instructions cleanly in V1, `user_a64_start.S` advertises `AOS_HW_FP = 0` in `X3`, and any EL0 FP attempt faults/kills the domain (eliminating hidden FP context corruption until V1.1 adds lazy FP save/restore).
- **Sub-Page VirtIO-MMIO Mediation, Role-Verified Dual Block Slots, Exact SPI vs GICv3 INTID Mapping & Exclusive DMA Apertures**:
  - **Pinned QEMU `virt` Topology (Distinguishing SPI Index `0..987` vs Architectural GICv3 `INTID = 32 + SPI_index` returned by `ICC_IAR1_EL1`)**:
    - `slot 0 = 0x0a000000` (`blk_drv`, `VIRTIO_MMIO_DEVICE_ID == 2`, superblock magic `"AOSC"`): `SPI 16` = **`INTID 48`**.
    - `slot 1 = 0x0a000200` (`nic_drv`, `VIRTIO_MMIO_DEVICE_ID == 1`): `SPI 17` = **`INTID 49`**.
    - `slot 2 = 0x0a000400` (kernel-only `floor_blk`, `VIRTIO_MMIO_DEVICE_ID == 2`, superblock magic `"AOSFLR1"`): `SPI 18` = **`INTID 50`**.
    - Boot Stage 1 reads QEMU's DTB (`X0` at boot) and probes `0x0a000000..0x0a003e00` (`force-legacy=false`), matching `(mmio_base, GICv3 INTID, DEVICE_ID, superblock_magic)` (`"AOSC"` on release disk `slot 0` vs `"AOSFLR1"` on floor disk `slot 2`) against the signed `AOSH1-A64` table.
      It fails closed (`ERR_CORRUPT`) on ANY slot, role, or INTID mismatch before ANY floor write (`A64-T9`).
      `A64-T7`/`A64-T9` boot the exact published QEMU command line and verify live attachment and at least one live IRQ delivery per role.
  - **Zero Direct EL0 MMIO Mapping**: Because 8 x `0x200` VirtIO-MMIO slots share a single 4 KiB page (`0x0a000000..0x0a000FFF`), **EL0 domains NEVER map `0x0a000000` directly**. All device MMIO is mediated by EL1 `SYS_BLK_IO (19)` (`BLK_OP_*` and `NET_OP_{TX,RX}_IDX`) gated by signed `AOSH1-A64` selectors.
  - **Exclusive Generation-Owned DMA Apertures & Permanent Quarantine on Stock QEMU `virt`**: each VirtIO-MMIO device is bound to a strictly disjoint, generation-owned DMA aperture (`G_A64_DMA_BLK`, `G_A64_DMA_NET`, `G_A64_DMA_FLOOR`, zero overlap with `G_A64_POOL`) with every queue and buffer span bound to its live aperture generation.
    - Under stock `qemu-system-aarch64` (`aio=threads`), `STATUS == 0` cannot formally prove every asynchronous host worker completion has retired from guest RAM.
    - EL1 therefore writes `STATUS = 0` and polls `STATUS == 0` under a `500 ms` total wall guard (paired with a host/VMM watchdog covering BOTH an unresponsive MMIO write AND the `STATUS == 0` poll).
    - On ANY device reset or driver death, EL1 **PERMANENTLY QUARANTINES the retired DMA aperture** (`DMA_QUARANTINED = 1`, ZERO aperture reuse for the lifetime of the boot), eliminating unsafe post-reset DMA reuse by construction.
    - Aperture reuse is permitted ONLY under a future custom VMM backend with a certified synchronous worker-drain proof.
    - `A64-T9` verifies permanent quarantine, zero aperture reuse, and canary immutability in **adjacent non-quarantined memory outside the retired aperture** on both reset and timeout.
  - **GICv3 SPIs**: `GICD_IROUTER` + per-domain INTID ownership table (`INTID 48/49/50`); EL1 acknowledges via `ICC_IAR1_EL1` and deactivates via `ICC_EOIR1_EL1` (`EOImode = 0`), ignores spurious IRQ `1023`, and rejects cross-domain INTID ack with `AOS_EPERM`.
- **Stage R Trusted Inputs, Complete `AOSFLR1` Dual-Mirror Commit Protocol & Observable Space-3 Recovery**:
  - **Trusted Boot Info & Authenticated ELF Snapshots**: Launcher loads read-only `G_A64_BOOT_INFO` at GPA `0x40006200` containing host-computed `kernel_sha256` and boot flags. Subsequent domain spawns load from kernel-held non-DMA ELF snapshots (`g_snaps`) authenticated against the `AOSB1` Merkle root before spawn via `SYS_DOMAIN_SPAWN_CERT (25)`.
  - **Complete `AOSFLR1` Dual-Mirror Commit Protocol (`slot 2`)**: persisted inside dedicated kernel-only VirtIO-Blk `slot 2` (`0x0a000400`, negotiating `VIRTIO_BLK_F_FLUSH` with QEMU `cache=writethrough,aio=threads` honoring `fdatasync`).
    - **FD-Bound Same-Inode Exclusion**: the host launcher opens `floor_a64.img` (`O_RDWR | O_NOFOLLOW`), takes exclusive `flock(LOCK_EX | LOCK_NB)` on that exact open descriptor (`fd=3`), and passes `-add-fd set=1,fd=3 -drive file=/dev/fdset/1,if=none,id=d2,format=raw,cache=writethrough,aio=threads` to QEMU.
      This guarantees **same-inode single-writer exclusion** (including across hard-link aliases) and that the running QEMU never switches to a different inode if the pathname is replaced.
      Operational host policy explicitly forbids replacing the floor-image pathname while a VM is live (just as x64 V1 assumes a non-rewound floor store).
    - Inside the guest, `SYS_FLOOR_OP(ADVANCE)` is serialized by a kernel `FloorAdvanceLock` (atomic busy-flag, IRQs enabled, returning `AOS_EBUSY` on concurrent call).
    - **Exact Cut-1 Health Ordering Under `SchedLock`**: Cut 1 sets `DS_DYING` AND sets `g_health_state = HEALTH_DEGRADED` inside ONE `SchedLock` critical section.
      Inside `FloorAdvanceLock`, `ADVANCE` acquires `PermitLock -> SchedLock`, revalidates `g_health_state == HEALTH_LIVE` AND all critical `AOSI1-A64` service incarnations (`dom_is_live_slot` and `ready_ver > 0`), AND atomically latches `g_floor_advancing = 1` BEFORE releasing `SchedLock`/`PermitLock` and issuing the mirror write.
      Both orderings are explicitly defined:
      - (a) If Cut 1 runs **before** that `SchedLock` critical section, `g_health_state` is already `HEALTH_DEGRADED` and the critical incarnation is `DS_DYING`, so `ADVANCE` returns `AOS_EPERM` + `OUTCOME_CLEAN_NONE` with ZERO mirror writes.
      - (b) If Cut 1 runs **after** that critical section, the already-authorized `ADVANCE` is permitted to complete its mirror write+flush cleanly (matching x64 V1 Section 3.1 Dekker cut), and any subsequent `ADVANCE` is rejected (`A64-T10`).
    - The protocol uses two alternating CRC32C mirrors (sectors `0` and `8`):
      - **Read/Recovery**: Read both mirrors, validate `"AOSFLR1"` magic + CRC32C, and select the valid mirror with highest `seq` (fail closed `ERR_CORRUPT` if both are invalid OR both have equal `seq` with differing bytes -> `NEG-3b`).
      - **`SYS_FLOOR_OP(ADVANCE)`**: Write `seq + 1` with the new floor to the inactive mirror, issue `VIRTIO_BLK_T_FLUSH` (`fdatasync`), and report `OUTCOME_COMMITTED` ONLY after flush completes.
        On crash BEFORE `ADVANCE` ack (including pre-flush), recovery may legitimately observe **either `old_floor` or `new_floor`** (because a complete CRC-valid inactive mirror may reach disk before flush completes), NEVER corrupted or `< old_floor`.
        AFTER acknowledged `OUTCOME_COMMITTED`, restart MUST observe `>= new_floor` (`A64-T10`).
  - **Observable Reconciled Space-3 Recovery & Export**: Stage R verifies `kernel_cid` match and enforces rollback floor + health-election advance.
    On odd `space_epoch[3]`, `files` replays `AOSLOG1` to the last valid CRC32C block, writes a clean even-epoch checkpoint mirror, flushes, and calls `SYS_CAP32_OP (20)` `CAP32_OP_SPACE_MUT_RECOVER` (`space_epoch[3]` becomes even).
    NetBroker rejects all Space-3 exports (`ERR_STALE`) until `space_epoch[3]` is even and matches the post-recovery `export.log` CID, then serves connected UDP export under `AOSN1-A64` (direct-export policy since desktop consent is deferred to V1.1).

### 2.2 D4a AArch64 MIR Verification Scope (Aligned With `xa_irv_a64_frame.aln`)

- `tools/ir_verify/xa_irv_a64_frame.aln` already implements AArch64 D4a verification (`xav-a64-d4a-priv-op-p` allowed in non-strict mode and rejected under `--strict-unpriv`; there is NO `--privileged-a64` flag).
- Wave `A64-W2` extends `xav-a64-d4a-priv-op-p` strictly with fixed-operation D4a MIR leaves (`a64_ttbr0_switch`, `a64_tlbi_asid`, `a64_tlbi_va`, `a64_sgi_send`, `a64_cntvct_read`, and fixed `a64_irq_disable` / `a64_irq_enable` using immediate `MSR DAIFSet, #2` / `MSR DAIFClr, #2`), all rejected under `--strict-unpriv`.
- **Explicitly Outside MIR Verifier**: Hand-written `entry_a64.S` exception vectors, `VBAR_EL1`/`TCR_EL1`/`MAIR_EL1`/`SCTLR_EL1` MMU bootstrap, `ICC_IAR1_EL1`/`ICC_EOIR1_EL1` IRQ glue, and `CNTV_CTL_EL0`/`CNTV_CVAL_EL0` timer setup live in C/asm outside `alien-ir-verify` and are verified by `A64-T4a..A64-T10`.

---

## 3. Formal Verification Boundary, Provenance & Partitioned Parity

`CAPSTONE-A64-V1` states its assurance boundary across three tiers:

1. **Source/AIR Proofs & New AArch64 Refinement Obligations**: `ExtractedUnified.lean` and `OsCapstoneBridge.lean` (`C1..C7`) prove properties over extracted Typed Alien-S / AIR source leaves (`capstone_leaves.aln`, `capstone_net_leaves.aln`).
   New AArch64 platform leaves (`elf_hdr_check_a64`, AArch64 PTE/tombstone encoders) receive explicit Lean refinement obligations in `A64-W2` covering checked span arithmetic (`PT_LOAD` page-rounded overlap/bounds) and the distinction between invalid, moved-tombstone, and valid mappings.
2. **AArch64 MIR Confinement & Byte-for-Byte Per-Symbol Provenance Across BOTH Tiers (NOT Translation Validation)**: `build/alien-ir-verify --strict-unpriv` checks memory safety, frame discipline, and unprivileged-ISA confinement on AArch64 MIR; it does NOT prove functional equivalence between AIR and final linked AArch64 machine code.
   `A64-T1a/b/c` enforce a **per-symbol byte-for-byte provenance check** across Tier 1 (`unified_a64_leaf_harness`) and Tier 2 (`unified_a64.elf`) comparing the resolved `.o` instruction bytes directly against the final linked ELF `.text` symbol bytes, under the Section 1.1 exact-equality and relocation-allowlist rule.
3. **Independently Reviewed Expected Symbol, Proof-Class & Per-Vector Relational Join (`A64-T1..A64-T3`)**:
   - Checked into `tests/os/run_os_unified_a64_test.aln` (independently reviewed, not self-generated by the emitter; any missing or extra symbol fails closed) and partitioned into three disjoint classes:
     - **Class (a) ISA-independent Capstone policy leaves** (`capstone_leaves.aln` + `capstone_net_leaves.aln`): linked in BOTH Tier 1 and Tier 2; bit-for-bit x64 == a64 empirical parity on both `qemu-aarch64` and `ubuntu-24.04-arm`; each symbol is explicitly tagged either **Lean-extracted+refined** (policy leaves proved in `OsCapstoneBridge.lean`) or **differential-only** (crypto/wire helpers).
     - **Class (b) Legacy x64 format test subject** (`elf_hdr_check`, `e_machine == 62`): linked ONLY in Tier 1 (`unified_a64_leaf_harness`), proof class = **differential-only**, NOT linked into production Tier-2 `unified_a64.elf`; verified in `A64-T1a` and `A64-T2a`.
     - **Class (c) New AArch64 platform leaves** (`elf_hdr_check_a64` requiring `e_machine == 183`, A64 PTE/tombstone encoders): linked in Tier-2 `unified_a64.elf` (and W2 Tier-1 harness), proof class = **Lean-extracted+refined** in `A64-W2`; verified in `A64-T1b/c` and `A64-T2b`.
   - **Exact Relational Set-Equality Join**: `A64-T2`/`A64-T3` assert exact relational set equality between the committed expected table of `(symbol, proof_parity_class, vector_id, lane)` rows and the observed successful execution rows (including the applicable parity or refinement oracle), listing every single required boundary and negative `vector_id` explicitly per symbol on BOTH `qemu-aarch64` and `ubuntu-24.04-arm` lanes (dropping ANY single vector fails closed).

---

## 4. Test Matrix (`A64-T1..A64-T10`), Inherited `NEG-1..NEG-9` Disposition & Wave Plan

### 4.1 Test Matrix

- **`A64-T1a / A64-T1b / A64-T1c` (Staged AArch64 MIR Verification & Byte-for-Byte Provenance)**:
  - `A64-T1a` (W1): `build/alien-ir-verify --strict-unpriv` + byte-for-byte `.o` -> final ELF provenance on Class (a) + Class (b) leaves in Tier-1 `unified_a64_leaf_harness`.
  - `A64-T1b` (W2): adds Class (c) platform leaves (`elf_hdr_check_a64`, A64 PTE leaves) + Lean refinement proofs + Tier-2 `unified_a64.elf` provenance (verifying Class (b) legacy `elf_hdr_check` is absent from Tier-2).
  - `A64-T1c` (W3): re-runs full byte-for-byte provenance against the final release `unified_a64.elf`.
- **`A64-T2a / A64-T2b / A64-T3a` (Staged Tier-1 Execution, Exact `(symbol, class, vector_id, lane)` Join & Cross-Arch Parity)**: `A64-T2a`/`A64-T3a` (W1) assert exact relational set equality against the committed `(symbol, proof_parity_class, vector_id, lane)` table for Class (a) + Class (b) on BOTH `qemu-aarch64` and `ubuntu-24.04-arm`.
  They assert bit-for-bit x64 == a64 parity for Class (a) and require x86-64 `make test-os-capstone` to replay the exact same SHA-256-pinned `leaf_vectors.bin`.
  `A64-T2b` (W2) extends the exact relational table to Class (c).
- **`A64-T4a` (W2: `EM_AARCH64` ELF Admission, Zero W3 Packer Dependency)**: Admits valid `EM_AARCH64` (`183`) domains; rejects `EM_X86_64` (`62`), W+X `PT_LOAD`, overlapping rounded `PT_LOAD`, out-of-window `PT_LOAD`, and non-file-backed `PF_X` `e_entry`.
- **`A64-T4b` (W3: Signed `AOSU1-A64` Boot, Upstream `NEG-1a..e`/`NEG-2` Subcases, Rollback, Legacy Spawn Denial & Packer Negatives)**: boots the full production-signed `AOSU1-A64` release and tests upstream `NEG-1a..e` and `NEG-2` assertions live under A64 Stage 1:
  - `NEG-1a/1b`: bad Ed25519 signature flip, non-canonical `S`, small-order key, below-threshold signature count -> `ERR_SIG`.
  - `NEG-1c` (**positive** mixed-role `SigBlock` control): unknown/wrong-role entry ignored while valid release-role entry meets threshold -> boots cleanly.
  - `NEG-1d`: bad `AOSSLOT1` magic, bad frame length, truncation, unsorted `SigBlock`, AND pre-auth slot-boundary check asserting **zero out-of-slot block reads** -> `ERR_CORRUPT`.
  - `NEG-1e`: offline `os.boot_sig` 1-bit ML-DSA-65 flip in `tools/os_capstone_pack.aln` -> `ERR_SIG`.
  - Signed `AOSU1` checks: signed non-rotation `d_tpkg`/`d_nrec` non-zero, signed payload overflow, Root-3 `tier`/`dev_class`/`trust_epoch` mismatch, `init_cid` mismatch, `kernel_cid` mismatch, and all six policy digest mismatches -> `ERR_CORRUPT`.
  - Bad `AOSC` superblock magic, CRC32C mismatch, and rollback floor rejection (`NEG-3a`).
  - `NEG-2`: bad `AOSB1` bundle Merkle root and malformed `EM_AARCH64` ELF rejected BEFORE `init` publication with **zero domains spawned**.
  - A well-formed unauthenticated AArch64 ELF CANNOT be spawned via legacy `SYS_DOMAIN_SPAWN (9)` or `SYS_DOMAIN_SPAWN_ELF (18)` (both return `AOS_ENOSYS` under `G_A64_BOOT_INFO_FLAG_CAPSTONE`).
  - `tools/os_capstone_pack.aln --arch aarch64` rejects BOTH **pure all-x64** and **mixed x64/a64** bundles with zero signed output emitted on either rejection.
- **`A64-T5` (`UXN` / `PXN` / `PAN` / FP Trap / Privilege & Register Preservation)**: Verifies EL0 execute on writable page (`UXN`), EL0 access to `TTBR1_EL1` (Translation/Permission Fault), EL1 stray EL0 dereference (`PAN` firing) and `PAN` re-assertion across user-copy fault/IRQ cleanup, and EL0 FP/SIMD trap (`CPACR_EL1.FPEN = 0b00`, `AOS_HW_FP = 0`).
  It further verifies EL0 privileged `MSR` / `CNTVCT_EL0` trap, live EL0 register preservation across IRQ/preemption (`X0..X30, SP_EL0, ELR_EL1, SPSR_EL1`), unaligned `SP`, invalid `X8 >= SYS_COUNT` / `SVC #1`, and SError handling.
- **`A64-T6` (W2: BBM, ASID Reuse & Split SMP Cuts A & B)**: `-smp 4` tests verify BOTH Cut A and Cut B, plus `AOS_ERR_MOVED` tombstone fault.
  - Cut A:
    - Live-sender `SYS_IPC_SEND_MOVE` handoff with `KERNEL_MOVE_INFLIGHT` serialization against concurrent `SYS_MEM_UNMAP` returning `AOS_EBUSY`.
    - Shared `FrameLock -> SchedLock` arbitration between Cut-1 retirement and Cut-A publication: the test concurrently **attempts** Cut-1 retirement while Cut-A publication holds `FrameLock -> SchedLock` and asserts Cut 1 cannot cross until publication finishes (or if Cut 1 acquired `SchedLock` first, publication observes `DS_DYING` and aborts cleanly).
    - Generation-qualified receiver/queue reservation with 3-way `(dom_gen, move_slot_state, move_slot_owner_gen)` finalizer guard and Cut-2 reservation clearing.
    - **Receiver-death/respawn-reuse** returning `AOS_ESTALE` with zero frame/credit leak; **sender-death** and **both-endpoints-dead mid-move** interleavings completing `move_inflight_finalize_locked` and Cut-2 reclamation cleanly with zero deadlock or leak.
    - BBM + SGI TLB-sync ack before receiver publication.
    - **ALL FOUR Cut-1 vs move-timeout orderings** through shared `cut1_end_locked(slot, expected_gen)`:
      - (1) ordinary Cut-1 winning while `DS_DYING`.
      - (2) timeout winning while `DS_DYING`.
      - (3) delivering the delayed loser **after Cut 2 completes (`DS_FREE`, `dom_gen = 0`) and before respawn**.
      - (4) replaying the delayed old `(slot, old_gen)` retirement **after the replacement incarnation `(slot, new_gen > old_gen)` is published**.
      - In all four cases the losing/replayed caller receives `0`, submits ZERO drain work, leaves `DS_FREE` / replacement state untouched, exactly one Cut-2 drain completes, and `pa` stays in `KERNEL_QUARANTINE`.
  - Cut B: domain-death pending-switch exclusion under `SchedLock`, `in_dom_syscall` continuation drain + stale exception-return prevention, forced ASID slot reuse after kill/respawn, and delayed SGI ack + timeout quarantine asserting zero frame/ASID reuse.
- **`A64-T7` (`CAPSTONE-A64-V1` Reduced Vertical Slice, Live IRQs & EL0 Wrapper ABI)**: Boots `unified_a64.elf` under the exact published QEMU TCG command line, verifies DTB + `AOSH1-A64` VirtIO-MMIO device-ID + superblock-role + INTID (`48/49/50`) topology and at least one live IRQ delivery per role, and mounts Region 3 via VirtIO-MMIO Blk.
  - Asserts exact `X0..X4` (and zeroed `X8`) register outputs in EL0 wrappers for:
    - `SYS_IPC_SEND_MOVE (6)` (including reserved `X3` flag rejection `AOS_EINVAL`) / `SYS_IPC_RECV (7)` / `SYS_IPC_WAIT (8)` (immediate, blocked wakeup, synthetic `DOM_KERNEL` timeout reply, negative `AOS_E*` error, reply-token correlation, full-queue expiry/quota, late-reply rejection, wait/wake & revocation-at-commit races).
    - `SYS_BLK_IO (19)` (`BLK_OP_*` + `NET_OP_{TX,RX}_IDX`) + `SYS_CAP32_OP (20)` (SpaceEpoch subops for `files (3)`, `AOS_ENOSYS` for desktop consent subops) + `SYS_FLOOR_OP (24)`.
    - `SYS_DOMAIN_SPAWN_CERT (25)` + `SYS_SVC_READY (26)` (stale readiness + readiness/death race) + disabled `9/18/21/22` (`AOS_ENOSYS`).
  - Tests SSRF / untrusted `alien-ai` direct-export denial / direct Space-3 cls-2 denial (`NEG-6a/6b/6c`) and completes connected UDP `NET-OP-REQUEST` under `AOSN1-A64`.
- **`A64-T8` (Honest Gating & Local KVM Qualification Audit)**: Verifies `--require-a64-user`, `--require-a64-qemu`, and `--require-a64-kvm` fail closed when tools/KVM are absent or unusable and print `[SKIP]` in default mode; when `--require-a64-kvm` runs on a KVM-arm64 host, verifies the exact published KVM launcher command passes VirtIO-MMIO topology and per-role live IRQ delivery checks.
- **`A64-T9` (VirtIO-MMIO Mediation, Role Verification, Exclusive DMA Apertures, Live IRQs & Permanent Quarantine)**: Verifies EL0 cannot map `0x0a000000` MMIO, rejects legacy VirtIO v1 (`version != 2`), and rejects swapped block roles (`AOSC` vs `AOSFLR1` magic mismatch) before any floor write.
  It rejects wrong-slot `AOSH1-A64` selector, out-of-aperture DMA across `G_A64_DMA_{BLK,NET,FLOOR}`, malicious descriptor index, and cross-domain INTID ack, and verifies per-role live IRQ delivery.
  It verifies **permanent DMA aperture quarantine (`DMA_QUARANTINED = 1`, zero aperture reuse, and canary immutability in adjacent non-quarantined memory outside the retired aperture)** on both `STATUS=0` device reset / driver death with outstanding in-flight work AND `STATUS=0` reset timeout / watchdog.
- **`A64-T10` (W3: Crash Recovery, 3-Cut `AOSFLR1` Commit, Cut-1 & Move-Timeout Health-Loss Linearization, Same-Inode Lock Exclusion & Observable Space-3 Recovery)**: Tests all 3 `AOSFLR1` dual-mirror crash cuts on `slot 2` asserting `old_floor` OR `new_floor` (never corrupted or `< old_floor`) before ack and `>= new_floor` after acknowledged `OUTCOME_COMMITTED`.
  - Positive authorized `ADVANCE` control plus BOTH Cut-1 retirement orderings around the `PermitLock -> SchedLock` linearization point:
    - Cut-1 retirement of a critical service before linearization sets `DS_DYING` + `HEALTH_DEGRADED` under `SchedLock` -> `ADVANCE` returns `AOS_EPERM` + `OUTCOME_CLEAN_NONE` with zero mirror writes.
    - Cut-1 retirement after linearization -> authorized advance completes cleanly and any subsequent advance is rejected.
  - **Critical-sender move timeout**: verifies `cut1_end_locked` sets `HEALTH_DEGRADED`, hands off to Cut-2 drain, and rejects a subsequent otherwise-authorized `SYS_FLOOR_OP(ADVANCE)` with `AOS_EPERM` and zero mirror writes.
  - Serialized concurrent guest `ADVANCE` (`AOS_EBUSY`) and equal-`seq` differing-bytes `ERR_CORRUPT`.
  - Second-launcher same-inode `flock` exclusion on the FD-bound floor-image inode (`O_RDWR | O_NOFOLLOW`, `-add-fd set=1,fd=3 -drive file=/dev/fdset/1`, symlink rejected, hard-link alias refused by `flock`, AND verifying the running QEMU stays bound to the original locked inode if the pathname is replaced externally) before and after advance (`NEG-3b`).
  - No floor overshoot on cold reboot (`NEG-3d`).
  - `files` death during an odd Space-3 epoch verifying NetBroker rejects export (`ERR_STALE`) until `space_epoch[3]` is even and matches the post-recovery `export.log` CID.
  - Clean-run persistence across reboot (`NEG-9`).

### 4.2 Inherited x64 Capstone `NEG-1..NEG-9` Subcase Disposition (Selected Port & Explicit Exclusions)

Maps the upstream subcases in [`docs/designs/os/alien-os-capstone-design.md`](alien-os-capstone-design.md) to their `CAPSTONE-A64-V1` disposition (with desktop/consent subcases explicitly excluded until V1.1):

- **`NEG-1a..e` (Boot sig / positive mixed-role `NEG-1c` / frame & zero-out-of-slot-reads `NEG-1d` / offline ML-DSA `NEG-1e`)**: **ported** -> `A64-T4b`.
- **`NEG-2` (Bundle Merkle / ELF admission rejected before `init` publication with zero domains spawned)**: **ported** -> `A64-T4a` + `A64-T4b`.
- **`NEG-3a` (Rollback floor rejection)**: **ported** -> `A64-T4b`.
- **`NEG-3b` (Equal-seq corrupt mirror + second-launcher `flock` exclusion before & after advance)**: **ported** -> `A64-T10`.
- **`NEG-3c` (Stale readiness + readiness/death race)**: **ported** -> `A64-T7`.
- **`NEG-3d` (No floor overshoot on cold reboot)**: **ported** -> `A64-T10`.
- **`NEG-4` (VirtIO-GPU / trusted desktop)**: **excluded V1.1** (VirtIO-GPU/Desktop deferred to `CAPSTONE-A64-V1.1`).
- **`NEG-5` (Cap32 consent / input)**: **excluded V1.1** (Desktop consent/input deferred to `CAPSTONE-A64-V1.1`; `AOSN1-A64` explicit direct-export policy active in V1).
- **`NEG-6a / 6b` (NetBroker SSRF & untrusted `alien-ai` direct-export denial)**: **ported** -> `A64-T7`.
- **`NEG-6c` (Consented Space-2 provenance / Space-3 cls-2 denial)**: **consented Space-2 provenance excluded V1.1**; **direct Space-3 cls-2 denial ported** -> `A64-T7`.
- **`NEG-7` / `NEG-7D` (Moved-page Cut A, ReplyTicket token correlation, full-queue/quota, late-reply, wait/wake & revocation-at-commit races)**: **ported** -> `A64-T6` + `A64-T7`.
- **`NEG-8` (DMA / permanent quarantine / canary immutability / swapped block roles)**: **ported** -> `A64-T9`.
- **`NEG-9` (SMP crash / reclaim / respawn + clean-run persistence across reboot)**: **ported** -> `A64-T6` + `A64-T10`.

### 4.3 Wave Plan (`A64-W1 .. A64-W3`)

- **Wave `A64-W1` (Tier-1 AArch64 Object Emitter, Provenance, Leaf Harness & CI Integration)**:
  - Add `xa-capstone-emit-a64-obj` (`--target aarch64-linux`) inside `examples/alien_os/unified_a64/build_a64_leaves.aln` (supporting `--emit-vectors` and `--check` for `leaf_vectors.bin`), `unified_a64_leaf_harness.c`, per-symbol byte-for-byte provenance check, and frozen SHA-256-pinned `leaf_vectors.bin`.
  - Gate: `make test-os-unified-a64` (`A64-T1a`, `A64-T2a`, `A64-T3a` verifying x86-64 `make test-os-capstone` replays the exact same pinned SHA-256 `leaf_vectors.bin`, `A64-T8`), `examples/alien_os/unified_a64/build_a64_leaves.aln --check`, and `git diff --stat -- examples/alien_os/unified_x64/` empty, wired into `.github/workflows/multi-target.yml` (`qemu-aarch64` and `ubuntu-24.04-arm`).
- **Wave `A64-W2` (Tier-2 Freestanding EL1/EL0 Kernel & D4a MIR Leaves)**:
  - Implement `entry_a64.S`, `mmu_a64.c`, `gicv3_a64.c`, `virtio_mmio_a64.c`, `kernel_a64.c`, and `user_a64_start.S` in `examples/alien_os/unified_a64/`.
  - Add Class (c) `elf_hdr_check_a64`, AArch64 PTE/tombstone leaves (+ Lean refinement proofs), and fixed D4a opcodes in `tools/ir_verify/xa_irv_a64_frame.aln`.
  - Gate: `A64-T1b`, `A64-T2b`, `A64-T4a`, `A64-T5`, and `A64-T6` pass under pinned `qemu-system-aarch64 -M virt-8.2,gic-version=3 -cpu max -global virtio-mmio.force-legacy=false`.
- **Wave `A64-W3` (`CAPSTONE-A64-V1` Reduced Vertical Slice & Packer Support)**:
  - Add `--arch aarch64` (`e_machine = 183`, rejecting BOTH pure all-x64 and mixed x64/a64 ELF inputs with zero signed output) and `AOSI1-A64` / `AOSH1-A64` / `AOSN1-A64` policy signing to `tools/os_capstone_pack.aln`.
  - Wire `init`, `files`, `blk_drv`, and `nic_drv` as freestanding `EM_AARCH64` EL0 domains.
  - Gate: `A64-T1c`, `A64-T4b`, `A64-T7`, `A64-T9`, and `A64-T10` pass under pinned `qemu-system-aarch64 -M virt-8.2,gic-version=3 -cpu max -global virtio-mmio.force-legacy=false`, plus `A64-T8` (`--require-a64-kvm` on local KVM-arm64 `-cpu host` qualification hosts); zero regressions on x86-64 `make test-os-capstone`.
