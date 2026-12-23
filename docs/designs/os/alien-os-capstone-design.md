# AlienOS Capstone Design: Unified Boot-to-Desktop-App Vertical Slice on `unified_x64`

- **Status:** Shipped / Archived Historical Design Record (implemented across Waves 1-4 + W23A maturation on `main`; extended by [AlienOS Capstone V2.1](alien-os-capstone-v21-design.md); verified by `make test-os-capstone`, `make verify-os-capstone`, and [`bench/alien_os/capstone/results.json`](../../../bench/alien_os/capstone/results.json)).
- **Profile:** `CAPSTONE-KVM-V1` (KVM virtualized integration profile on [`examples/alien_os/unified_x64/`](../../../examples/alien_os/unified_x64/README.md), `AOSU1` tier `6 = T3-HW`, `device_class = 0x43415031`, `AOSN1` `PROFILE-T3-HW` + `BACKEND-NATIVE`, Ring-3 isolation, one-shot `Cap32`, zero-copy linear moved-page IPC).
- **Builds On (Unmodified Peer Kernels):** [`alien-os-design.md`](alien-os-design.md), [`alien-fs-proven-access-design.md`](alien-fs-proven-access-design.md), [`alien-os-hw-hal-design.md`](alien-os-hw-hal-design.md), [`alien-os-boot-pkg-keystore-design.md`](alien-os-boot-pkg-keystore-design.md), [`alien-os-desktop-shell-design.md`](alien-os-desktop-shell-design.md), [`alien-os-networking-design.md`](alien-os-networking-design.md), [`docs/os-formal.md`](../../os-formal.md).
- **Hard Boundaries:** `CRYPTO_HITS = 0`, zero edits to peer-owned `lib/os_*` decision kernels, Wave R0 caps (`0` waivers), fail-closed `--require-kvm`, pure ASCII, zero tables.

---

## 1. Goals, Profile Scope, Non-Goals & Peer Ownership Boundaries

### 1.1 Goals

1. **End-to-end Boot-to-Desktop-App vertical slice (`CAPSTONE-KVM-V1`):** boot `examples/alien_os/unified_x64/` under rootless `/dev/kvm` (1-4 vCPUs) across certified Boot Stage 1 (`AOSC`/`AOST1`/`AOSU1`/`AOSA1`/`AOSI1`), VirtIO-Blk persistent AlienFS (`40 = blk_drv`, `3 = files`), and VirtIO-GPU/Input trusted desktop (`14 = display`).
   It adds gesture-gated consent + owner-minted one-shot `Cap32` and provenance-checked LAN UDP export (`6 = alien-pic -> 1 = NetBroker -> 46 = nic_drv`) with zero-copy linear moved-page IPC (`ERR_MOVED`).
2. **Offline pure-Alien packer (`tools/os_capstone_pack.aln`) + freestanding Typed Alien-S in-guest leaves:** runs unmodified peer validators offline to emit `capstone_disk.img` and executes `--strict-unpriv` verified freestanding Typed Alien-S decision leaves in guest Ring-0/Ring-3.
3. **Three-tier verification:** Lean 4 extraction + refinement proofs (`make verify-os-capstone`), differential tests against pure `lib/os_*` modules, and live `--require-kvm` adversarial negative tests.

### 1.2 Explicit Profile Scope, Integration Deviations & Non-Goals (`CAPSTONE-KVM-V1`)

- **KVM hardware projections (test-build only, not physical `T3-HW` guarantees):** `kvm_unified` `vd_gpa` per-device DMA bounds stand in for physical IOMMU (`AOSH1` constant `16 = 1`), `1280x800` policy validated over `320x200` scanout, `EV-M` test presentation evidence, and `GSI 17` VirtIO-Net interrupts.
- **Disclosed v1 integration deviations (`D1..D4`):** `D1` host-file writable VirtIO-Blk Region 3 adapter; `D2` host-file `FloorPort` test backend (upgraded to durable vTPM CRB NV in Capstone V2.1); `D3` consented single-datagram LAN UDP export with explicit overlay disclosure, `Cap32 + ConsentBindTable`, and pinned KVM peer MAC (`02:41:4f:53:00:01` -> `10.42.0.1:4242`); `D4` lock-free KVM test session.
- **Residual `C-PQ1` & scope exclusions:** offline packer verifies both Ed25519 + ML-DSA-65 legs (`SIG-HYBRID-1`), while in-guest Stage 1 verifies Ed25519 + `sha256(unified.elf)` (`G_BOOT_INFO`); no POSIX, no dynamic `dom >= 64` app install in v1, single-page `<= 4 KiB` linear moves only.

### 1.3 Peer Ownership Matrix

Consumes AlienFS, HW-HAL, Boot-Pkg, Desktop Shell, AlienNet, and `lib/os/sys.aln` (28 canonical error codes, 52-bit counter bound) strictly read-only with zero edits to peer kernels.

---

## 2. Ratified Domain ID, Trust Topology & Lock/Reclamation Architecture

### 2.1 Canonical Policy Domain IDs vs Layer-0 Scheduler Slots

Separates canonical `dom_id` (`1=kernel`, `2=init`, `3=files`, `6=alien-pic`, `13=alien-ai` adversarial probe, `14=display`, `15` retired, `40=blk_drv`, `46=nic_drv`, `64..2^20-1` reserved) from `unified_x64` scheduler slots (`0..15`). Tracks 52-bit `boot_id`, monotonic `dom_gen`, immutable `untrusted`/`role_kind`, generation-bound `svc_ready`/`ready_ver`, and `FrameLock`-protected `ipc_closed`/`ipc_in_flight`.

### 2.2 Capability Attenuation Graph, `AOSI1` DAG & Boot Chain of Trust

1. **Certified policy bundle (`tools/os_capstone_pack.aln`):** validates `AOSP1`/`AOSBS1`, `AOSH1`, `AOSD1`, `AOSN1` (`PROFILE-T3-HW`, `BACKEND-NATIVE`, `ZONE-LAN`), and acyclic `AOSI1` DAG (`blk_drv 40 <- files 3 <- display 14 <- {alien-pic 6, nic_drv 46}`) through unmodified peer validators.
2. **Boot Stage R -> Stage 1:** reads dual-mirror `AOSC`, verifies pinned `AOST1`, checks bounded `AOSSLOT1` framing and strict RFC 8032 Ed25519 signature, runs Root 3 admission (`os-ba-release-admit-core`) + `FloorPort` anti-rollback + `kernel_cid` match, copies authenticated bundles into non-DMA kernel snapshots (zero DMA TOCTOU), and resets VirtIO-Blk (`HW-HAL V4c`) before spawning `init`.
3. **Least-privilege kernel-provisioned caps & `K18` interlock:** `init` spawns only by `dom_id` (`SYS_DOMAIN_SPAWN_CERT`); kernel enforces `K18` (`net_recv_ok = 1` domains hold zero `CAP_DMA`, disjoint `G_POOL` vs `G_DMA`, joint AlienFS+AlienNet quarantine latch on DMA fault).

### 2.3 Kernel Execution Model, Lock Hierarchy & Two-Cut Quiescence Reclamation

- **Non-blocking event-driven Ring-0 `NetBroker` + one-shot `ReplyTicket`:** bounded operation-specific TTLs, single-winner `FrameLock` retirement, and dedicated Cut-2 kernel reaper context (`k_reaper_stack`, 16 KiB, `sti`).
- **Strict lock hierarchy:** (1) `LifecycleLock` (sleeping mutex, released during CPU/syscall quiescence waits), (2) `NetSlotLock`, (3) `DomainProvLock[dom_id]`, (4) `GpuLock` (sleeping mutex `<= 500 ms`), (5) IRQ-save `FrameLock` / device queue locks (`blk`, `net`, `inp`), (6) disjoint leaf IRQ-save spinlocks (`FocusRecLock -> PermitLock`, `SchedLock`). Hard IRQs acquire only ranks 5-6.
- **Two-Cut Fault Containment:** syscall-entry `seq_cst` `active_syscalls` fence; Cut 1 (under `SchedLock`) marks `DS_DYING`, clears `svc_ready` in BFS dependency order, and shoots down TLBs; Cut 2 (reaper outside `SchedLock`) closes IPC/driver generations, drains syscalls/CPUs, scrubs XSAVE, revokes `Cap32`/epochs under `PermitLock`, resets faulted `HW_DRIVER` devices (`500 ms` VMM drain ack), detaches-then-scrubs frames without lock recursion, and frees the slot.

---

## 3. End-to-End Boot-to-Desktop Vertical Slice Data Flow

### 3.1 Demo Phase 1: Verified Boot & Certified Spawn (Boot Stage 1 -> `2 = init`)

Xen PVH 4-vCPU boot (`SMEP`/`SMAP`/`UMIP`/`PCID`/`XSAVE`, W^X, unmapped page 0) -> Stage 1 verification -> `init` spawns `40, 46, 3, 14, 6` in `AOSI1` DAG order -> `SYS_SVC_READY` -> `FloorPort` advance once critical closure is ready.

### 3.2 Demo Phase 2: Persistent Storage & Provenance (`40 = blk_drv` + `3 = files`)

`blk_drv` initializes `BLKQ` restricted to Region 3 (Regions 0..2 return `ERR_RO`); `files` mounts dual-mirror `AOSB` + CRC32C AlienFS log; `alien-pic` holds `CREATE`-only (`ops = 4`) on `Space 2` (`user_photos`) and cannot directly read or list `Space 2`.

### 3.3 Demo Phase 3: Trusted Desktop, Gesture-Gated Consent & Owner-Minted `Cap32` (`14 = display` + `3 = files` + `6 = alien-pic`)

`alien-pic` moves a `<= 4,024 B` display-list page to `display` (`band = 0`), receives a gesture token (`Root 10`) on paired `KEY_E` press/release, requests consent (`Root 12`), `display` presents the layer-3 overlay (`y in 168..199`, `band = 1`), `--input-delay-ms 450` enforces clean `>= 400 ms` quiet intervals (`Root 11`) across `KEY_TAB` and `Allow`, and `files` (`dom = 3`, sole owner) atomically verifies live metadata and mints one `Cap32` (`Root 13`).

### 3.4 Demo Phase 4: Provenance-Checked UDP Export & Linear IPC (`6 = alien-pic` -> `1 = NetBroker` <-> `3 = files` -> `46 = nic_drv`)

`alien-pic` calls `OP_NET_CONSENT_UDP_SEND`; `NetBroker` fetches the pinned photo version from `files`, runs read-only authority/zone/provenance/epoch checks (Step A) and pre-burn resource reservation (Step B) before atomic `Cap32` burn + TX arm (Step C) inside `NetSlotLock -> DomainProvLock -> FrameLock -> PermitLock`.
It then signals `nic_drv` via one-way `OP_NIC_TX_RX_CTRL`, verifies `"AOSRCPT1"` receipt from `10.42.0.1:4242`, merges `ingress_sinks = 23` provenance into `alien-pic` before publishing the outcome, and renders the final `320x200` scanout PPM.

---

## 4. Public ABI / Wire Contract & Error Semantics

### 4.1 Layer-0 Syscall & Capability Extensions (`examples/alien_os/unified_x64/unified_abi.h`)

Preserves legacy syscalls `0..19` and adds syscalls `20..26` (`SYS_COUNT = 27`), well-known cap slots `CAP_GPU = 11`, `CAP_INP = 12`, `CAP_FLOOR = 13`, and kernel-provisioned service `SEND` caps `16..31` (including `CAP_EP_NETBROKER` -> `OBJ_NETBROKER = 8`).

### 4.2 Cross-Domain IPC Message Framing (`<= 4,096 B` Linear Page Envelope)

Fixed 4 KiB linear-page IPC message opcodes across `files` (`OP_FS_*`), `display` (`OP_UI_*`), `NetBroker` (`0x0300 OP_NET_UDP_DIAL_SEND`, `0x0301 OP_NET_CONSENT_UDP_SEND`), and `nic_drv` (`0x0403 OP_NIC_TX_RX_CTRL` kernel-only one-way word message with 23-bit `slot_gen`).

### 4.3 Deterministic Error Mapping & Outcome Precedence

Zero new `os.sys` error codes (maps Layer-0 `AOS_E*` deterministically onto the 28 canonical codes). Fixed precedence: (1) malformed ABI -> `ERR_ARG`, (2) stale `dom_gen`/`ReplyTicket`/`dep_obs`/`SpaceEpoch` -> `ERR_STALE`, (3) burned/revoked `Cap32` or cancelled ticket -> `ERR_REVOKED` (with anti-oracle `ERR_PERM` for foreign handles), (4) missing cap / `K18` / quarantined -> `ERR_PERM`, (5) quota/saturation -> `ERR_LIMIT`.

### 4.4 Deterministic Limits, Per-Device DMA Isolation & Memory/Page Budgets

64 MiB guest RAM: `0..6 MiB` kernel W^X + leaves; `G_POOL = 0x1000000` (16 MiB, 256-frame per-domain quota); `G_DMA = 0x2000000` (4 MiB partitioned into four strictly disjoint `vd_gpa`-enforced contiguous device apertures for VirtIO-Blk, VirtIO-Net, VirtIO-GPU, and VirtIO-Input). `kvm_unified` executes blocking host disk I/O via private host buffers with 500 ms TSC deadlines and guest-visible reset-ack fault notifications.

---

## 5. Formal Safety Argument & Compositional Proof Plan

### 5.1 Existing Landed Lean 4.36.0 Proof Base & Separate MIR Gate (on `origin/main`)

Composes over the Init-only Lean 4.36.0 suites (`make verify-os`, `verify-os-extract`, `verify-alienfs`, `verify-alienboot`, `verify-alienhal`, `verify-os-ui`, `verify-aliennet`, `verify-os-unified-extract`) plus the separate `alien-ir-verify --strict-unpriv` MIR gate over all unprivileged `unified_x64` Typed Alien-S leaves.

### 5.2 New Compositional Bridge Obligations (Planned in Wave 4, `make verify-os-capstone`)

Wired into `make verify-os-capstone` and `make verify`:
1. `bench/verify/os/extract/UnifiedLeafProofs.lean`: `C1` overlay non-spoofing (`vgpu_rect_safe`), `C2` `Cap32` single-use & ABA immunity (`cap32_mint`), `C3` linear tombstone & W^X exclusivity (`upt_map`), `C4` no grant escalation (`cap_grant`), `C4b` freestanding AlienNet leaf parity with `OsNetAccessExtracted`.
2. `bench/verify/os/OsCapstoneBridge.lean`: `C5` `CAPSTONE-KVM-V1` multi-policy join & role exclusivity across primary and probe bundles, `C6a` mint-gate & live ticket-binding (`capstone_consent_mint_admit`), `C6b` export-admission & single-use burn (`capstone_export_admit`).

### 5.3 Explicit TCB Assumptions & Residuals

Enumerates host Linux + KVM + `kvm_unified` VMM, Xen PVH kernel load, `D1..D4` test-build adapters, `C-PQ1` in-guest ML-DSA-65 deferral, and physical side-channel boundaries.

---

## 6. Security Negative Tests, Hardware Attestation & Benchmark Methodology

### 6.1 Adversarial Security Test Matrix (Live Under `--require-kvm`)

Live 4-vCPU KVM negative suite (`tests/run_os_capstone_test.aln`, 85/0/0 passing under `make test-os-capstone`) testing boot signature/rollback/TOCTOU tampering, Region 0..2 `ERR_RO`, cross-domain handle theft, `Cap32` replay/ABA, sub-400 ms clickjacking, `alien-ai` (`dom = 13`) unauthorized export/DMA probes, `K18` violations, `vd_gpa` DMA fault quarantine, and Two-Cut domain crash/respawn reclamation.

### 6.2 Hardware Attestation & Determinism Checks

Verifies deterministic scanout PPM digests, reproducible `capstone_disk.img` packing, and strict `--strict-unpriv` MIR verification.

### 6.3 Honest Benchmark Methodology (Zero Fabricated Targets)

Reports measured 4-vCPU KVM `CAP-B1..CAP-B3` latencies (`bench/alien_os/capstone/results.json`) with zero fabricated targets and zero speculative Linux ratios (extended with `CAP-B4` vTPM/keystore costs in [Capstone V2.1](alien-os-capstone-v21-design.md)).

---

## 7. Wave-by-Wave Implementation Plan

### Wave 1: Certified Boot (`AOSU1`/`AOSC`/`AOSA1`), `FloorPort`, Two-Cut Reaper & AlienFS on VirtIO-Blk

Landed on `main`.

### Wave 2: Trusted Desktop (`AOSD1`), Gesture-Gated Timed Input & Owner-Minted `Cap32` Consent

Landed on `main`.

### Wave 3: AlienNet (`AOSN1`), Zero-DMA `nic_drv`, Event-Driven `NetBroker` & Full Slice

Landed on `main`.

### Wave 4: Compositional Lean 4 Bridge, Full Adversarial Gate & Quiet-Window Benchmarks

Landed on `main` (`make verify-os-capstone`, `make test-os-capstone`, `bench/alien_os/capstone/`).
