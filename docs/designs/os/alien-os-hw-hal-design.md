# AlienOS Hardware HAL & Universal Device Brokers: Proven Device Access, Embedded `T0`/`T1` HAL & Real-Metal Ring-3 IOMMU Drivers

- **Status**: approved (v1.19, maintainer-after-escalation per `docs/design-review.md`; Appendix A.1 purely additive amendment in `ahal-5`: companion record `PlatformOpsBound` leaving the frozen 13-field `PlatformOps` constructor untouched). All 9 code tracks (`ahal-1` through `ahal-6`, `ahal-8`), `ahal-7-bench`, the bare-metal freestanding `T0` ELF64 builder/auditor (`examples/alien_os/hal/t0_freestanding_build.aln`, `t0_freestanding_leaves.aln`, `tests/os/run_os_hal_freestanding_t0_test.aln` meeting all 3 `T0` `.text <= 24 KiB`, data `<= 8 KiB`, and static stack `<= 4 KiB` budgets on both `x86-64-none` and `aarch64-none`), and the HW-HAL <-> Capstone Unified AArch64 (`CAPSTONE-A64-V1`) leaf integration (`examples/alien_os/unified_a64/a64_hal_leaves.aln`, `a64_hal_emitter.aln`, and `tests/os/run_os_hal_capstone_a64_test.aln`, replacing raw C MMIO and inline `__asm__` in `gicv3_a64.c` and `virtio_mmio_a64.c` with 13 MIR-verified `EM_AARCH64` Typed Alien-S leaves (8 `--strict-unpriv` + 5 privileged D4a) and full Tier-2 EL1 kernel linking with `linker_a64.ld`) are implemented (`20/20` profiles `pending=0` in `examples/alien_os/hal/build_hal.aln`, **13/13** `targets_status` green and **4/4 `#1` S2 leaves** vs. C11 `-O3` in `bench/alien_os/alienhal_results.json`, checked by `make verify-alienhal` and `make test-os-hal`). Remaining open or skipped items: `T1` freestanding incremental budget (`+48 KiB` `.text` / `+16 KiB` data), `D4f`/`D4g`/`D4i` kernel integration, the weak-memory seqlock hardware leg, and the physical NVMe PCIe hardware leg. Raw flash hosts no AlienFS store in v1: by coordination decision, the writable raw-flash journal (`AOSEJ2`) is a separate companion design, the AlienOS HW-HAL Flash Journal design, with its own model-checked proof gate and the AlienFS `D2` ratifications it needs (Sections 6.2, 12).
- **Scope**: One capability-native hardware layer for AlienOS across all tiers (`T0`/`T1` embedded, `T2` server, `T3-Wasm` browser, `T3-HW` desktop, plus the pre-kernel `BOOT-STAGE1` profile): (1) **Universal Device Brokers** for trusted time, hardware entropy feeding the crypto-owned CSPRNG, watchdog/power, root-of-trust devices and sensors; (2) a bare-metal **embedded HAL** (UART, SPI, I2C, GPIO, DMA) whose raw SPI-NOR/SPI-NAND drivers serve boot-slot and signed-image reads in v1, the writable journaled AlienFS backend being a companion design with its own proof gate (Section 6.2); (3) **real-metal Ring-3 drivers** confined by an IOMMU (NVMe, USB xHCI + HID boot protocol) over ACPI static tables, PCIe, Intel VT-d and Arm SMMUv3, plus the Arm64 platform core (DTB, GICv3, generic timer, PSCI); and (4) **Proven Device Access** (`lib/os/dev_access.aln`, normative source in Appendix D), 28 pure scalar `fx*` roots mechanically extracted by `build/alien-lean` into `OsDevAccessExtracted.lean`, with the theorems of Section 4.5 proved in `OsDevAccessSafety.lean` + `OsDevAccessObligations.lean` + `AlienOsDevCert.lean` (`make verify-alienhal`; Section 1.3).
- **Builds On**:
  - [`docs/designs/os/alien-fs-proven-access-design.md`](alien-fs-proven-access-design.md) (v42.0): `FsBackend` (Section 6.1), the erase-evidence invariant (Section 1.2), `AOSB`/`AOSK` mount tables and rollover (Section 5.1), the NOR dirty-tail rule (Section 5.2), `DomainState` and the DMA rule (Section 3.1), quarantine (Section 3.2).
  - [`docs/designs/os/alien-os-design.md`](alien-os-design.md) and [`docs/os.md`](../../os.md): Layer-0 frame/IOMMU/IPC primitives, the 15 syscalls, the error registry and `os-trap` in [`lib/os/sys.aln`](../../../lib/os/sys.aln), domain crash custody (Section 6.4).
  - [`docs/alien-s.md`](../../alien-s.md): checked MMIO accessors and fences; [`docs/os-boot.md`](../../os-boot.md) and [`docs/designs/os/alien-os-smp-net.md`](alien-os-smp-net.md): the shipped KVM guests this layer generalizes.
  - Companion drafts in their own reviews, which evolve independently (cited by name, section and mechanism, not by revision; linked once they land): AlienOS Networking (`docs/designs/os/alien-os-networking-design.md`: global lock order Section 4.1, TLS policy Sections 6.1/6.3, link rules Section 6.6, NIC data path and teardown Sections 7.1-7.2, power transitions Section 7.5), the desktop shell design (`docs/designs/os/alien-os-desktop-shell-design.md`: input router, consent, media broker, capture permits) and the boot/package/keystore design (`docs/designs/os/alien-os-boot-pkg-keystore-design.md`: keystore backend, OTP and TPM use, trial boots, domain ranges).
- **Hard Boundaries**:
  - **`CRYPTO_HITS = 0`**: zero edits to crypto-owned files (`lib/crypto*`, `lib/acr_tls*`, `lib/acr_quic_crypto.aln`, `lib/asn1.aln`, `lib/webauth.aln`, `tools/ir_verify/xa_irv_ct*`, `bench/verify/crypto/`). The DRBG, conditioning, AES-SIV-CMAC and TLS exporter are requested from the crypto owners (`D5`); Roughtime reuses `ed25519-verify` and `sha512` from [`lib/crypto.aln`](../../../lib/crypto.aln) read-only; fingerprints use the zero-import builtin `sha256`.
  - **No compiler or kernel-core edits**: every ISA intrinsic, freestanding target, PAL hook and kernel change is a named dependency (`D4`); HW-HAL tracks never edit `src/`.
  - **Wave R0 (0 waivers)**: `lib/**/*.aln <= 2,000` LOC, tools `<= 3,000` LOC, functions `<= 150` LOC with adjacent `;;` docblocks; no legacy experimental-tier paths or imports; 100% ASCII.

---

## 0. Review Record and Maintainer Decision

The cross-model design review ran 19 rounds (Rounds 0 to 18); reviewers are labeled `A`, `B` and `C`. Rounds 13 to 18, after the raw-flash journal moved to its companion design, found no critical issue, and reviewers `B` and `C` found no high-severity issue in Rounds 17 and 18. Under `docs/design-review.md` the review stopped after Round 18 and escalated, and the maintainer approved v1.19, which folds in these Round-18 fixes:

- `NVMe` erase exclusivity holds for both erase modes (A H2; Section 7.4).
- AlienFS publication re-checks the live attachment generation (A H1; Section 6.5).
- The Stage-1 scrub runs before every hand-off on a reset-phase boot, vendor hand-offs included (A H6; Section 5.5).
- Entropy credit comes from an assessment that covers inter-sample dependence (A H5; Section 5.3).
- `promote-rw` tests no longer mention the anchor (B M1, C M5; Section 11).
- The freshness example is replaced by a stated residual (C M4, A M2; Sections 1.2, 7.5, `D6`).
- A post-burn failure of a command-free operation is `DevErrReset` (B M2; Section 4.2).
- A flush waits for its covered writes before taking any queue barrier (B M3; Section 6.5).
- `H22` states the exact outcome partition (A M15; Section 4.5).

The remaining named findings are recorded with their invariants, tests and owning tracks in Section 13.1.

---

## 1. Thesis, Trust Model, Proof Boundary & Non-Goals

### 1.1 Why a Capability-Native HAL

POSIX-era hardware access (`/dev` nodes, `ioctl`, `mmap` of device files, in-kernel drivers in one address space) creates five failures AlienOS removes by construction:

1. **Ambient device authority**: every MMIO window, interrupt vector, DMA window and device-class service is a kernel-held capability (`DevCap`) with lineage, epochs and attenuation (Section 4); a domain without one cannot name, probe or touch a device.
2. **Drivers inside the TCB**: on the real-metal profiles (`T2`, `T3-HW`), every DMA-capable driver runs as a Ring-3 domain whose DMA is confined by an IOMMU domain, whose interrupts are remapped, and whose only outputs are IPC frames to one broker (Section 7). Section 1.2 states exactly what a compromised driver can and cannot do. Embedded profiles keep their drivers in the kernel, and `T3-Wasm` reaches devices through host bridges; both boundaries are stated per profile (Section 3.1).
3. **Policy scattered across drivers**: time, randomness, watchdog, power and input policy each live in one **Universal Device Broker** whose decision core is a pure, Lean-extracted function shared by every tier (Section 5).
4. **Untested power-loss behavior**: overwritable backends must pass cut injection at every write and flush boundary of deterministic device models before they are enabled (Section 11), and raw flash stays read-only until the companion flash-journal design passes its own model-checked proof gate (Section 6.2).
5. **Embedded bloat**: the import gates keep `T0` to console, GPIO, time, watchdog and reset with `0 B` of PCI, ACPI, IOMMU, USB, NVMe, crypto, UI, browser or DB (Section 3).

### 1.2 Trust Model, Adversaries & Guarantees

- **Trusted Computing Base**:
  - The Layer-0 kernel with the HAL platform core: frame allocator, MMU and IOMMU tables, interrupt routing, PCI configuration space, the raw-flash read paths on `T1`, and the `os.dev_access` roots with their wrappers.
  - The brokers for the property each owns: `timed` (time), `entropyd` (entropy accounting; the DRBG itself is crypto-owned), `powerd` (watchdog, power), `inputd` (input routing), plus the desktop input router and consent manager (`dom=14`, owned by the shell design).
  - `usb_drv` **for input integrity and confidentiality** on `T3-HW`: it runs in Ring 3 so its memory and DMA faults are contained, but it decides which keystrokes exist, so a compromised `usb_drv` can log or forge input, including the secure attention sequence and consent keystrokes.
  - `blk_drv` **for availability and integrity of its whole controller, and for the confidentiality of unencrypted data on it**: it controls every namespace, queue and admin command of the controller it drives and can read every transfer. `os.fs_crypto` AEAD protects encrypted Spaces; unkeyed CIDs detect accidental corruption but not a writer that replaces content and its hash tree together; AlienFS durability and readback claims assume an honest controller and an honest `blk_drv` (whole-image rollback stays an AlienFS non-goal).
  - `nic_drv` and its device **for the confidentiality and destination of `PLAIN` network bytes** (networking Section 7.1): DMA-only lending keeps buffers out of the driver's CPU mappings, but the device can still move them.
  - Lean 4.36.0, `build/alien-lean` and the `make verify-alienhal` gate; firmware tables and DTB as validated data.
- **Untrusted and fault-contained**: application domains and dynamic domains (`>= 2^20`); device DMA (confined to the IOMMU domain); individual network time servers (quorum, Section 5.2); USB and PCI devices and their firmware, except as stated above.
- **Guarantees** (with their basis per Section 1.3):
  1. **No ambient device authority**: device operations pass the Group A roots (`H1`..`H9`) on kernel-held capability state.
  2. **DMA confinement**: with an isolating IOMMU, a device reaches only frames mapped into its domain by Root 5 (`H5`, `H6`); no application frame is ever device-mapped in v1, so the AlienFS Section 3.1 DMA rule holds for every application domain.
  3. **Interrupt integrity**: untrusted MSI vectors exist only with remapping on and compatibility-format interrupts blocked (`H4`); MSI-X tables are never mapped to drivers (`H3`).
  4. **Storage power-loss safety**: on overwritable media the AlienFS erase-evidence invariant holds after any sequence of power cuts at write and flush boundaries (Sections 6.5, 7.4); HAL v1 issues no raw-flash mutation (Section 6.2).
  5. **Time and entropy integrity**: authenticated time never yields to a lower-quality sample (only the explicit holdover rule downgrades it) and never moves below its floor (`H10`..`H13`); DRBG output is released only from a seed of at least 256 health-tested bits in the live boot and restore generation (`H14`..`H16`).
- **Residual risks (explicitly out of scope)**:
  - Platforms without an isolating IOMMU (most embedded SoCs): only the kernel programs DMA there (Section 6.1); an untrusted DMA-capable driver is refused (`H5`).
  - Microarchitectural and timing channels, Rowhammer, physical attacks; coarse time for untrusted domains is best effort (Section 5.2).
  - Firmware below the kernel (SMM, TrustZone, PSCI firmware, option ROMs, BMC), including DMA by bus masters that firmware left enabled before the kernel enables the IOMMU, unless firmware keeps DMA protection through the hand-off (Section 7.1).
  - VM snapshots, clones and warm resets: without `D4g`'s resume barrier and fresh-entropy handoff, no DRBG clone safety is claimed; cold boots rely on fresh physical sources (Section 5.3).
  - Raw flash hosts no AlienFS store in v1; the writable journal's power-loss residuals belong to the companion flash-journal design (Section 6.2).
  - A signed build floor above true time (a misbuilt image), or more than `f` faulty time operators, can make authenticated intervals exclude true time (Section 5.2); a raised or persisted dynamic floor cannot.
  - Input sampled before a secure label appears can be first observed after it (interrupt moderation, `usb_drv` scheduling); HAL offers no sample-time bound, so the desktop's freshness protocol must tolerate this (`D6`, Section 7.5).
  - Repeated `boot_index` values on boards without a hardware boot counter: after a storage rollback, and on every boot of a read-only `T1` board without a pre-boot write path (`D1`).
  - On x86-64, a storm from an untrusted endpoint that ignores its mask bits is stopped host-side by the withheld EOI, which also delays other untrusted groups' interrupts on the designated CPU until the teardown worker runs; retired vectors give each group a finite respawn budget per boot (availability only, Section 7.7).
  - Latent media failures: ECC and CRC detect them with high probability, not with certainty.

### 1.3 Proof Boundary

- **Proved in Lean 4** (`make verify-alienhal`, track `ahal-1`, Section 4.5): every statement `H1`..`H27` over the extracted `_typed` functions of the 28 roots, under explicit `inFix61` hypotheses, plus the manifest properties of the pinned demo profiles (`AlienOsDevCert`), with `0 sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Validated for this revision (evidence, not proof)**: Appendix D compiles under `--caps none --strict-types`; `build/alien-lean` extracts all 28 roots with `_typed` companions and Lean 4.36.0 typechecks the extraction (`0 sorry`); the 117 witnesses of Appendix C.7 (including `erase-misaligned`) hold; 112,000 mutation checks (28 batches of 4,000; the `H22` check includes the invalid-input equivalence in both directions) and 136,432 exhaustive small-domain checks (of Roots 8, 9 and 24 to 26) against the compiled roots found no counterexample. The wrapper, protocol and power-loss properties below are release gates, not evidence of this revision.
- **Wrapper and protocol invariants (to be tested by the suites of Section 11, not proved)**: that wrappers pass truthful inputs (for example frame ownership, IOMMU capability bits, quarantine state), lock discipline, the quarantine and teardown protocols, broker I/O and the transducer drivers. The Section 11 suites must pass, with deterministic models and power-cut injection, before the corresponding profile is enabled; until then these are stated design obligations.
- **Physical and platform assumptions (stated, not tested)**: flash read and ECC behavior as qualified per part (raw flash serves only reads in v1, Section 6.2), IOMMU invalidation semantics per the VT-d and SMMUv3 specifications, honest controllers for durability, vendor RNG quality, and RTC drift within the manifest bound.

### 1.4 Explicit Non-Goals (v1)

- POSIX `/dev`, `ioctl`, Linux driver ABI compatibility, binary blobs, and any ACPI AML interpretation.
- GPU, display and audio drivers (owned elsewhere); real camera and microphone drivers (v1 exposes the sensor interface on a synthetic source, Section 5.6); Wi-Fi/Bluetooth stacks; USB hubs, mass storage and non-boot HID; PCIe hotplug and Thunderbolt; AMD-Vi; interrupt-driven GICv2 (polled instead); GICv3 ITS/LPIs; SR-IOV; ATS/PRI/PASID (disabled for every device); S3/S4 suspend and DVFS; RPMB; NOR with on-die ECC; application-lent DMA (`frame_kind 1`).
- Cortex-M and other microcontrollers: Alien targets x86-64, AArch64 and Wasm32, so "embedded" means headless AArch64 (and x86-64) boards with a bounded static footprint. Execute-in-place from the AlienFS flash chip is unsupported.

---

## 2. Shared Spine Alignment & Domain Registry

- **Error registry**: all results use `os.sys` codes. HW-HAL adds `ERR_DEV_FAULT` (device-reported failure, bus or IOMMU fault, quarantine) and `ERR_DEV_TIMEOUT` (bounded device wait expired) and reuses `ERR_ARG`, `ERR_RIGHTS`, `ERR_REVOKED`, `ERR_STALE`, `ERR_PRINCIPAL`, `ERR_STATE`, `ERR_QUOTA`, `ERR_RO`, `ERR_ONESHOT`, `ERR_LIMIT`, `ERR_NOSYS`, `ERR_KIND`, and the AlienFS `ERR_CORRUPT` (checksum or structure failures in firmware tables, DTB and descriptors).
- **Exact 52-bit integers**: every ID, epoch, sequence number, LBA, IOVA, offset and length crossing a root is in `0 .. ACC_MAX_ID = 2^52 - 1` and checked inside the root. Raw 64-bit hardware values (TSC, `CNTVCT_EL0`, RNG words, BARs above `2^52`) stay inside Typed Alien-S leaves or byte strings and are converted or rejected there. JS bridges reject `!Number.isSafeInteger(x) || x < 0 || x > 4503599627370495` with `ERR_ARG`. The 52-bit bound is the policy limit for root inputs; wire fields and syscalls may be narrower (for example `clock_ns` returns nanoseconds, Roots 12-13 limit elapsed milliseconds to `2^42`, and selector fields have their own wire widths), and each narrower limit is stated where its field is defined.
- **Domain registry** (one registry for all OS tracks):
  - `1..13`: the AlienFS persistent registry verbatim (`1` kernel, `2` init, `3` files, `4` terminal, `5` alien-browser, `6` alien-pic, `7` notes-db, `8` pulse-feed, `11` sec-inspector, the rest as AlienFS assigns).
  - `14..17`: desktop shell domains (`14` display: compositor, input router, window manager, launcher and consent manager; `15` retired, never reused; `16` media broker; `17` ui-decode, a zero-capability decoder sandbox); `18..31` reserved (boot/package design).
  - `32..47`: HW-HAL device domains, ratified by AlienFS (`D1`): `33` timed, `34` entropyd, `35` powerd, `36` inputd, `37` tpm_drv, `40` blk_drv, `41` usb_drv, `46` nic_drv (confirmed by the networking design); `32`, `38`, `39`, `42..45`, `47` reserved.
  - `48..63` reserved and `64..2^20 - 1` installed applications (boot/package design, ratified by AlienFS: allocated by `os.init`, never reused).
  - `>= 2^20`: dynamic domains, which AlienOS core has not yet defined (the networking design keeps browser tabs inside the single `alien-browser` principal). If the core defines them (`D1`), they never appear in boot rows and HW-HAL brokers give them only template caps (Section 5.1); until then the template rows are unused.
- **Boot identity**: every root's `boot` input is the boot design's positive 52-bit `boot_index` (`D1`).
- **Trust binding**: a domain's `untrusted` bit is bound once from the AlienFS `AOSP1` `DomainState`; every `AOSH1` row for that domain must agree (validator `V2`, Section 4.6).
- **Driver-role exclusivity**: a domain holding any `MMIO`, `IRQ` or `DMA` device capability holds no AlienFS capability and no NetCap, and its only IPC endpoints are fixed-format channels to its broker and the kernel, and its `net_recv_ok` is `0` (validators `V4` and `V4b` across `AOSP1`/`AOSN1`/`AOSH1`; the kernel refuses any spawn, respawn or `cap_derive` that would combine the roles). Frames moved into a driver with `sys-ipc-send-move` are never device-mappable (`frame_kind 3`). A domain's role is bound when it is created: changing role needs a fresh generation with an empty capability inventory, and all of a driver's device grants lie in one isolation group (`V4c`). These rules govern driver-role domains; the kernel's NIC mapping-authority row (Section 7.8) is a separate class, one row for the board's single v1 NIC group. A driver's provenance state `(hwm, sinks, frozen)` therefore stays `(0, 63, 0)`; the bytes its device moves are covered by the trust statements of Section 1.2, not by provenance.
- **Sink bitmask**: the AlienFS v42 names, adopted verbatim by the networking design (`1 LOCAL`, `2 UI-RENDER`, `4 IPC-LOCAL`, `8 NET-LOOPBACK`, `16 NET-EXTERNAL`, `32 AI-AGENT`). HW-HAL defines no sink bit.
- **Capability discipline**: depth-8 chains use the `os-acc-chain-alive` hop encoding (Root 1); flag bits align with `os.access` (`1 ONESHOT`: on broker consent caps it is burned immediately before the side effect and never un-burned, and it is never set on device caps in v1; `4 UNTRUSTED`, sticky); derivation is capped at depth 8 and 128 slots per domain.
- **Locks**: HW-HAL device locks are rank 10, the innermost rank of the shared AlienFS/networking order; HAL code never acquires ranks 1 to 9 and never calls up (Section 4.3).
- **Quarantine and digests**: one single-owner `enter-dev-quarantine` per isolation group (Section 4.3); the device policy is pinned by `AOSH1` (Section 4.6) next to `AOSP1`/`AOSBS1` and `AOSN1`.

---

## 3. Profiles, Modules & Import Closures

### 3.1 Profile Closures

`tests/os/run_os_hal_modularity_test.aln` checks every closure recursively, runs negative forbidden-import probes, measures linked deltas (`.text`, `.rodata`, `.data`, `.bss` and worst-case stack) on native ELF and `wasm32-web`, and runs the zero-crypto-edit check; unavailable hardware legs print `[SKIP]`. Every native runtime closure also includes `result`, `os.sys` (which brings `str`) and `os.hal_types`; `BOOT-STAGE1` has no `os.sys` and includes only its leaves' own imports; `os.time_auth` brings the read-only `crypto` module and the networking broker API with their closures. `ahal-2a` publishes the manifest schemas and initial HAL and whole-image manifests per base and optional profile; each owning track appends the exact source and linked-symbol closure of its modules (the `crypto` and networking closures included) before its profile can be enabled. The `BOOT-STAGE1` manifest covers the HAL transport closure, distinct from the full signed boot image. The manifests are a release prerequisite, and every zero-byte claim is tied to the artifact it measures. Each list below is the recursive import allowlist of its base profile; optional variants (TPM and OTP on `T2`/`T3-HW`, the `T1-Enc` options) have their own allowlists, and linked deltas are reported separately for the HAL modules and for the whole-system closure.

- **`T0` (`embedded-min`)**: `os.dev_access`, `os.hal_leaf`, `os.hal_core`, `os.hal_uart`, `os.hal_gpio`, `os.time` (monotonic clock, MMIO/CMOS RTC, floor), `os.power` (watchdog, reset; the PCI watchdog adapter lives in `os.hal_pci` and is not in `T0`), and `os.hal_psci` on AArch64. It also links the read-only boot-slot path (the read subset of `os.hal_flash` with `os.hal_spi` and the board's `os.hal_spinor` or `os.hal_spinand` read paths), which the boot design requires on every v1 `T0` board. Excluded (`0 B`): flash program and erase paths, I2C, DMA, `os.rng`, `os.time_auth`, FDT/ACPI/PCI/IOMMU/GIC/NVMe/xHCI/HID/input/TPM/OTP/sensor modules, `os.hal_sim_*`, `crypto*`, `acr_tls*`, UI, browser, DB, touch.
- **`BOOT-STAGE1`** (freestanding pre-kernel image, no domains, no `os.sys` traps): `os.hal_leaf` (with the watchdog-arm leaves), `os.hal_otp`, the `os.hal_tpm` transport and `os.hal_stage1` (scrub-and-enter, buffer retirement; Section 5.5), checked as source imports and as linked bytes. Everything else is excluded.
- **`T1` (`embedded-io`)**: `T0` plus `os.power_xn`, `os.hal_spi`, `os.hal_i2c`, `os.hal_dma`, `os.hal_flash` and the board's `os.hal_spinor` or `os.hal_spinand`; `os.hal_fdt` when the board boots with a DTB; `os.hal_gic` on GICv3 boards. Excluded: `os.rng` (plain `T1` links no crypto, so it offers no CSPRNG), `os.time_auth`, PCI, ACPI, IOMMU, NVMe, xHCI, HID, `crypto*`, UI.
- **`T1-Enc` / `T1-TLS`**: `T1` plus `os.rng` and the crypto-owned DRBG; `T1-TLS` also links `os.time_auth`, and stays non-deployable until a joint profile amendment with networking and boot/package. Optional on either: `os.hal_tpm`, `os.hal_otp`, `os.hal_rot_drv`.
- **`T2` (`server-hw`)**: `os.dev_access`, `os.hal_leaf`, `os.hal_core`, `os.hal_uart`, `os.time`, `os.time_auth`, `os.rng` + DRBG, `os.power`, `os.power_xn`, `os.hal_fdt`, `os.hal_acpi`, `os.hal_pci`, `os.hal_iommu`, `os.hal_gic`, `os.hal_psci`, `os.hal_nvme`; on boards with a TPM or OTP, the optional variant adds `os.hal_tpm`, `os.hal_otp` and `os.hal_rot_drv`. Excluded: xHCI, HID, input, sensor, UI, browser.
- **`T3-Wasm` (`desktop-wasm`)**: `os.dev_access`, `os.hal_types`, `os.hal_core` (which imports `result`, `os.sys`, `os.dev_access` and `os.hal_types`, never the native leaves), `os.time` and `os.power` through host bridges (no consented `REBOOT`/`POWEROFF`: the host browser owns power, so `os.power_xn` is excluded), `os.rng` + DRBG over the host CSPRNG source, `examples/alien_os/web_hal_bridge.mjs`. Excluded (`0 B`): every bus, flash, platform and driver module.
- **`T3-HW` (`desktop-hw`)**: `T2` plus `os.hal_xhci`, `os.hal_hid`, `os.hal_inputd`, `os.hal_sensor`.

### 3.2 Module Inventory, Imports & Wave R0 Caps

- **`lib/os/dev_access.aln` (28 roots, Appendix D):**
  - **Allowed Imports:** none
  - **Cap:** `1,300`
- **`lib/os/dev_profiles.aln`, `lib/os/dev_cert.aln` (policy rows, validator, `AOSH1`, Lean cert emitter):**
  - **Allowed Imports:** `result`, `str`, `os.dev_access` (cert also `os.dev_profiles`)
  - **Cap:** `1,100` / `700` (profiles raised from 900 for the validator rules of the `ahal-1` review)
- **`lib/os/dev.aln` (Tier-1 typed broker wrappers):**
  - **Allowed Imports:** `result`, `os.sys`
  - **Cap:** `800`
- **`lib/os/hal_types.aln` (pure: `DevOutcome`, `BusOp`, interface record types):**
  - **Allowed Imports:** `result`
  - **Cap:** `400`
- **`lib/os/hal_leaf.aln` (freestanding native leaves: `BusOp` executor, MMIO/PIO and watchdog register leaves):**
  - **Allowed Imports:** `result`, `os.hal_types`
  - **Cap:** `700`
- **`lib/os/hal_stage1.aln` (`BOOT-STAGE1` only: `stage1-scrub-and-enter`, `tpm-retire-buffers`, `otp-uds-read-once`):**
  - **Allowed Imports:** `result`, `os.hal_leaf`, `os.hal_tpm`, `os.hal_otp`, `os.hal_types`
  - **Cap:** `500`
- **`lib/os/hal_core.aln` (registry, interface records, quarantine, installed-authority registry):**
  - **Allowed Imports:** `result`, `os.sys`, `os.dev_access`, `os.hal_types`
  - **Cap:** `1,400`
- **`lib/os/hal_{uart,gpio}.aln`:**
  - **Allowed Imports:** `result`, `os.hal_core`
  - **Cap:** `600` each
- **`lib/os/hal_{spi,i2c,dma}.aln`:**
  - **Allowed Imports:** `result`, `os.hal_core`
  - **Cap:** `800` each
- **`lib/os/hal_flash.aln` (raw-flash reads and the boot-slot reader in v1; the companion design adds the `AOSEJ2` journal and the raw-flash `FsBackend`):**
  - **Allowed Imports:** `result`, `os.sys`, `os.dev_access`, `os.hal_core`
  - **Cap:** `1,900`
- **`lib/os/hal_{spinor,spinand}.aln` (command sets, SFDP, supported-part tables):**
  - **Allowed Imports:** `result`, `os.hal_core`, `os.hal_spi`
  - **Cap:** `1,000` each
- **`lib/os/time.aln`, `lib/os/time_auth.aln`:**
  - **Allowed Imports:** `result`, `os.dev_access`, `os.hal_core`; auth also `os.time`, `crypto` (read-only) and the networking broker API
  - **Cap:** `1,100` / `1,000`
- **`lib/os/rng.aln`, `lib/os/power.aln` (watchdog, reset), `lib/os/power_xn.aln` (consented transitions, quiesce):**
  - **Allowed Imports:** `result`, `os.dev_access`, `os.hal_core`; rng also the crypto DRBG (read-only); `os.power_xn` also `os.power`
  - **Cap:** `1,000` each
- **`lib/os/hal_{fdt,acpi,pci,iommu,gic,psci}.aln`:**
  - **Allowed Imports:** `result`, `os.hal_core` (pci and iommu also `os.dev_access`)
  - **Cap:** `1,000` / `1,300` / `1,400` / `1,900` / `900` / `500`
- **`lib/os/hal_{nvme,xhci,hid,sensor,inputd}.aln`:**
  - **Allowed Imports:** `result`, `os.dev_access`, `os.hal_core`
  - **Cap:** `1,700` / `1,900` / `700` / `500` / `800`
- **`lib/os/hal_{tpm,otp}.aln` (freestanding transport and fuse leaves):**
  - **Allowed Imports:** `result`, `os.hal_types`
  - **Cap:** `900` / `600`
- **`lib/os/hal_rot_drv.aln` (runtime TPM/OTP adapters for `tpm_drv` and the kernel):**
  - **Allowed Imports:** `result`, `os.dev_access`, `os.hal_core`, `os.hal_tpm`, `os.hal_otp`, `os.hal_types`
  - **Cap:** `600`
- **`lib/os/hal_sim_{flash,bus,plat,dev}.aln` (test-only models):**
  - **Allowed Imports:** `result`, `os.hal_core`
  - **Cap:** `1,600` / `1,400` / `1,800` / `1,900`

Every module allowed to import `os.hal_core` may also import `os.hal_types` directly: the frozen types moved to `os.hal_types` when the core API was frozen, and Alien modules do not re-export their imports. Driver families never import each other: they compose through interface records in `os.hal_core` (`FlashChip`, `ClockSource`, `WatchdogOps`, `PlatformOps`, `LinkBackend`, `SensorOps`) wired by the boot image. The `os.hal_sim_*` models are excluded from every deployable profile. The `lib/os/hal_core.aln` cap was raised from `1,300` to `1,400` (within the Wave R0 `2,000`-line limit) for the staged teardown, ticket, vector-identity and `PH-ENABLING` rules of the `ahal-2a` review.

### 3.3 Three-Layer Driver Architecture

1. **Data plane (Typed Alien-S leaves)**: register access with the checked MMIO accessors and fences, ring updates and doorbells; `noguard` and allocation-free; unprivileged leaves are gated by `alien-ir-verify --strict-unpriv` on x86-64 and AArch64, kernel leaves by the privileged AIR verifier (`xa-air-verify-mod-opts`); emitted per track by `examples/alien_os/hal/hal_emit_{bus,plat,drv}.aln`.
2. **Control plane (pure `--caps none` transducers)**: each driver is a total function `(DrvState, DevEvent) -> (DrvState', (list BusOp))` with `BusOp` one of `MmioRd`, `MmioWr`, `Fence`, `WaitEvent(kind, deadline_us)`, `DelayUs`, `DmaSync(iova, len, dir)`, `FwCall(conduit, fid, x1, x2, x3, tag)` (Appendix A.1); read results arrive as events. Returning a non-terminal `DrvStep` with an empty op list (`done = false`, `ops = nil`) leaves any outstanding `WaitEvent` and its original deadline armed. The identical code runs against the deterministic models of Section 11 and against hardware.
3. **Effect adapter (thin)**: executes `BusOp` lists through layer-1 leaves in a domain holding the matching `DevCap`s, using the PAL mapping handles of `D4e` on `T2`/`T3-HW`.

Hot paths (NVMe submission/completion, xHCI transfer events) run entirely in layer 1 over pre-validated ring memory; layer 2 handles setup and exceptions.

---

<a id="4-proven-device-access-libos_dev_accessaln"></a>
## 4. Proven Device Access (`lib/os/dev_access.aln`)

### 4.1 Encodings

- **Capability kinds**: `0 MMIO`, `1 PIO` (kernel-only in v1, never granted), `2 IRQ`, `3 DMA`, `4 CLASS` (broker endpoint), `5 ADMIN` (kernel-only, never delegable or granted to an untrusted domain).
- **Device classes (`u16`)**: `1 BLOCK`, `2 FLASH`, `3 USB-HOST`, `4 INPUT`, `5 CLOCK`, `6 RNG`, `7 WATCHDOG`, `8 POWER`, `9 UART`, `10 SPI`, `11 I2C`, `12 GPIO`, `13 DMA-ENGINE`, `14 NIC`, `15 PCI-HOST`, `16 IOMMU`, `17 IRQCHIP`, `18 TPM`, `19 OTP`, `20 SENSOR`.
- **Operations (6-bit)**: `1 READ` (register read; DMA: the device reads memory), `2 WRITE` (register write; DMA: the device writes memory), `4 MAP`, `8 IRQ`, `16 RESET`, `32 ADMIN`.
- **Device flags (5-bit)**: `1 ONESHOT` (reserved: never set on a device capability in v1, enforced by Root 6 and `V10`), `2 SCOPED-DEV` (bound to one discovered instance), `4 UNTRUSTED` (sticky), `8 NO-ATS` (sticky), `16 REQUIRE-IR` (sticky).
- **DMA frame kinds**: `0` caller-private frame, owned and held by the caller and never moved (a driver's `dma_alloc_pinned` frames; the kernel's own NIC rings, whose CPU alias into `nic_drv` is recorded separately, Section 7.8), `1` application-lent frame (reserved: always denied in v1), `2` kernel I/O buffer lent DMA-only by the in-kernel AlienFS store or network broker, `3` anything else, including every frame received through `sys-ipc-send-move` (never mappable).

### 4.2 `DevOutcome`, Classification & Trap ABI

Every state-changing device or broker operation returns a `DevOutcome`, aligned with `FsOutcome` and `NetOutcome`:

- **`DevOk`**: completed and verified.
- **`DevErrClean`**: rejected before any side effect; a `ONESHOT` cap is not burned.
- **`DevErrReset`**: the burn point was crossed, but Root 23 classifies the operation `NOT-ISSUED` (no command frame reached the device, for example because its deadline expired or a reset or quarantine came first); `ONESHOT` stays burned.
- **`DevErrIndeterminate`**: the operation may have taken effect; `ONESHOT` stays burned and the caller reconciles after recovery.

**Whole-operation classification (Root 23, `H22`)**: an operation is `NOT-ISSUED` only if (a) no mutating command frame of any of its sub-commands may have reached the device (read-only preflight frames such as status reads and blank checks do not count) (SPI: no byte clocked onto the bus; NVMe: no doorbell written; xHCI transfer rings and NIC descriptor rings: no ownership-publishing store written, since a running device may consume entries without a doorbell), (b) no record of the operation may be durable in a raw-flash journal (only under the companion flash-journal design; an `INTENT` or `PROG` whose append was attempted counts), and (c) it was never delivered to an untrusted driver domain, whose own report of progress is not trusted. It becomes issued at the first positive milestone, the OR of the converses: a command frame may have reached the device, a journal record of it may be durable, or it was delivered to an untrusted driver. Once issued it stays issued for its whole remaining lifetime: the milestone is sticky, so a later veto (power-fail warning, quarantine, deadline) can end it only as issued. For the AlienFS `FsBackend`, `NOT-ISSUED` is the AlienFS `"not-issued"` class (definitive zero FS-visible mutation). Every other failure of a mutating operation is issued; a failed read is never a mutation, and an uncorrectable read is `ErrEccFault`. The parent AlienFS stage is AlienFS's to assign (`D2` item a). The token spelling is frozen with `D2`.

**Trap ABI**: `os-trap` restores the input kernel state whenever a driver reports `ok = nil`. Device service calls and broker requests therefore report only pure, state-free pre-validation failures as failed traps; every outcome that burns a cap, latches quarantine or touches a device is a **successful** trap, `(os-ok kst' payload)`, whose returned kernel state `kst'` is authoritative for burns, quarantine latches and device state, so the change survives `os-trap`.
  - The payload is exactly `(tag error_token value diag)`: `tag` is `0 DevOk`, `1 DevErrClean`, `2 DevErrReset` or `3 DevErrIndeterminate`; `error_token` is the `os.sys` error token string (empty on success); `value` is the typed per-service success value defined in `lib/os/dev.aln` (mapping handle, `irq` object, IOVA, time interval, random bytes), or `nil` when absent; `diag` is an `i64` diagnostic (for example a PSCI return code) or `0`.
  - Milestones are projected per operation, as clause (a) states for doorbell-less rings; on overwritable media a write and `write-key-block` project onto Root 23 as operation `2`, a two-phase erase as operation `3`, and a non-empty flush as operation `2`, while a command-free flush (no volatile cache, or nothing left to cover) returns `DevOk` without Root 23; a read's own execution counts for the read; a mutation's read-only preflight (status reads, blank checks) does not count for it; a durability command (`flush`) is issued at its first frame, or at its delivery to an untrusted driver. AlienFS maps them through its Stages 1, 3 and 4 (`D2` item a).
  - Projection of Root 23's outputs: `0` gives `DevOk`; `1` gives `DevErrClean` (or `DevErrReset` when a consent cap was burned) with `ERR_DEV_TIMEOUT` or the refusal's own code. For mutations, `2` gives `DevErrIndeterminate` with `ERR_DEV_FAULT`. For reads, `2` and `3` (uncorrectable ECC) give `DevErrClean` with `ERR_DEV_FAULT`, since a failed read is never a mutation, with the ECC class in `diag`. `-1` is a wrapper bug, reported as `DevErrIndeterminate` with `ERR_STATE`. An atomic-unit erase projects as operation `3`. Operations with no device milestone at all (a time `SET`, a consent-only step) do not use Root 23: every fallible check (Root 9 for a `SET`, for example) runs before the burn, and such an operation ends `DevOk`, `DevErrClean` when it fails before its burn, or `DevErrReset` when it fails after it. A flush follows Section 6.5 rule 5.
  - The payload is a four-element `vec` with an `i64` tag and a `str` token. Per-tag invariants: `DevOk` has an empty `error_token`; the error tags have a non-empty `error_token` and `value = nil`.
  - Only the trusted wrapper builds the outer `os-trap` vector, and the trusted adapter validates the payload. A malformed payload keeps `kst'`, because effects may have happened, and is reported as `DevErrIndeterminate` with `ERR_STATE`.
  - A failed read is never an AlienFS mutation; the parent AlienFS stage is AlienFS's to assign (`D2` item a). The `dev_*` services accept only callers holding a device capability, except `dev_dma_lend`, which only the kernel-side lender calls (Section 7.3), and every other service is default-deny for driver domains, as for `framed_ro` domains. Broker requests arrive only over their broker channels. A regression through `OsDriver` asserts that a burned slot and a quarantine latch persist after a `DevErrIndeterminate`.

### 4.3 Lock Order, Reservations & Single-Owner Quarantine

- **Shared order**: HW-HAL device locks are rank 10 of the single AlienFS/networking order (networking Section 4.1). Inside rank 10: **`PowerResLock -> PetLock -> DevCoordinator -> DevDeliveryGate -> DevQueueBarrier[group, q] -> InstallLock[group] -> FrameLock -> DmaMapLock -> IommuLock[unit] -> IrqChipLock -> HwRegLock[dev]`** (any path may skip; never invert). `PetLock` serializes every hardware watchdog pet with transition admission (Section 5.4). The desktop design's `PermitLock` is a kernel leaf taken after any of these, under which nothing else is acquired: receipt burns and every receipt invalidation run under it (desktop `P8`). Sensor frame delivery to `dom=16` and every capture-permit update or revocation also run under `PermitLock` (Section 5.6), the leaf the desktop design uses for `AOSCP1` revocations.
- **Composition**: storage and network I/O enter HW-HAL holding their own locks (AlienFS `Log/AOSB`; networking `IfcQueueLock[ifc, q]`) and take only shared `DevDeliveryGate` and the locks below it. HW-HAL never acquires a rank 1 to 9 lock, never calls up while holding a HW-HAL lock, and posts completions to driver event queues delivered by IPC. Management paths (attach, reset, quarantine, teardown, power transitions) hold no rank 1 to 9 lock.
- **Wait rules**:
  - Under ranks 4 to 8 no HW-HAL call waits on a device; the only call made there is `dev-dma-freeze(dom, gen)` under `DomainProvLock` (rank 8), which in v1 only sets `dma_frozen[dom, gen]` in `O(1)`. It needs no unmapping because no application frame is device-mapped and driver-role domains never receive AlienFS or network data (Section 2).
  - Under networking's rank-9 `IfcQueueLock`, HW-HAL calls are non-blocking ring and doorbell operations only.
  - The AlienFS storage path is the one path that waits on a device while holding a rank-9 lock (`Log/AOSB`, as AlienFS v42 specifies media I/O under it). Each such wait is bounded by a deadline (supported-part table or device registers) and polls the group's quarantine latch. Networking's `K5` carves out this path (accepted, `D3`).
  - Locks held across a bounded wait are limited:
    - An I/O device wait holds at most shared `DevDeliveryGate` and `DevQueueBarrier[group, q]`.
    - The IOMMU invalidation-completion poll holds `IommuLock[unit]` and nothing below it.
    - No other rank-10 lock (`PowerResLock`, `PetLock`, `DevCoordinator`, exclusive `DevDeliveryGate`, `InstallLock`, `FrameLock`, `DmaMapLock`, `IrqChipLock`, `HwRegLock`) is held across any wait; the final pet's readback under `PetLock` is a single register read, not a wait.
  - Management paths (power, teardown, reset) latch state under their lock, release it, wait, and revalidate after waking. Quarantine latches first and only then drains, so waiters observe the latch, end with the Root 23 classification and release.
- **Reservations**: an I/O submission is reserved while it holds shared `DevDeliveryGate`, observes its isolation group in state `RUNNING`, and holds `DevQueueBarrier[group, q]`; exclusive `DevDeliveryGate` drains earlier reservations.
- **`enter-dev-quarantine(group)`**: the first detector (IOMMU fault interrupt, device fatal status, watchdog miss, interrupt storm, ring invariant violation) wins one atomic transition of the group's state from `RUNNING` or `DRAINING` to `QUARANTINING` and becomes the single owner; later detectors observe `QUARANTINING` and return. Interrupt and fault context does only lock-free work: it latches the transition, masks the group's vectors at lock-free mask points (MSI-X vector-control writes in the kernel-owned table, GIC `ICENABLER` bits) and queues the teardown worker. The worker runs the staged teardown of Section 7.7 holding no rank 1 to 9 lock, including every remapping-entry change, invalidation and wait for in-flight handlers, after draining installer claims (Section 7.3). Only the respawn protocol returns the group to `RUNNING`.

### 4.4 The 28 Extracted Roots

The roots are pure scalar `fx*` functions with zero imports (`--caps none --strict-types`), at most 32 arguments, and every argument a root uses is range-checked inside it. Root 8 ignores the focus and shell inputs on desktop profiles and the router input elsewhere, and off desktop it needs only the shell id for SAK and only the focus id otherwise. Some facts are wrapper inputs (projections) the roots take on trust: focus, leases and physical origin (Root 8), vector identity (Root 6 narrows only counts), frame ownership, and, for the companion flash-journal design, its journal-derived `cert_from` and physical blocks. Appendix D is their normative source: it compiles under `--caps none --strict-types`, `build/alien-lean --roots` extracts all 28 with `_typed` companions (45 extracted definitions including helpers), and Lean 4.36.0 typechecks the extraction (`0 sorry`).

- **1 `os-dev-chain-alive`:** depth-8 ancestor chain, identical to `os-acc-chain-alive`
- **2 `os-dev-lifecycle-ok`:** live cap: active, ancestors, boot, owner, generation, device and slot epochs, lease, not quarantined
- **3 `os-dev-mmio-map-ok`:** page-granular BAR mapping inside a window that ends within 52 bits, permission subset, disjoint from the MSI-X table/PBA pages, no finite lease (as for Roots 4-5)
- **4 `os-dev-irq-allowed-core`:** vector bind/mask/ack; an untrusted or `REQUIRE-IR` MSI needs remapping and blocked compatibility format
- **5 `os-dev-dma-map-allowed-core`:** IOMMU mapping: page-granular IOVA containment, permission, frame kind `0`/`2`, caller provenance, isolating IOMMU
- **6 `os-dev-derive-allowed-core`:** monotonic derivation of MMIO, IRQ or DMA caps only; no `ONESHOT` parent or child; no finite lease; no `RESET`/`ADMIN` ops to untrusted targets
- **7 `os-dev-blk-range-ok`:** one NVMe command of `count = NLB + 1` LBAs inside the store range
- **8 `os-dev-input-route-ok`:** events only from authorized devices, except non-SAK keyboard events during desktop lock bootstrap; desktop: every event to the input router; otherwise SAK to the shell, other events to focus
- **9 `os-time-sample-ok`:** sample acceptance: valid current interval at every quality, no downgrade, quorum for `AUTH`, non-empty merged interval
- **10-11 `os-time-merge-lo`, `os-time-merge-hi`:** merged interval bounds
- **12-13 `os-time-lo-at`, `os-time-hi-at`:** drift-widened interval at an elapsed time
- **14 `os-time-cert-ok`:** certificate valid across the whole interval
- **15-16 `os-rng-rct-next`, `os-rng-apt-next`:** SP 800-90B repetition count and adaptive proportion steps
- **17 `os-rng-release-ok`:** DRBG release gate
- **18-19 `os-wdt-client-alive`, `os-wdt-pet-ok`:** client liveness; no-zombie pet with trial-boot progress
- **20-21 `os-power-admit-ok`, `os-power-commit-ok`:** power request admission (before the burn) and commit (quiesced, or the kernel deadline path)
- **22 `os-flash-op-ok`:** legality of one flash command (program commands stay inside one program page)
- **23 `os-flash-outcome`:** whole-operation outcome: OK, NOT-ISSUED, INDETERMINATE, ECC-FAULT
- **24 `os-ej-blank-cert`:** blank certification of one program unit
- **25 `os-ej-cert-next`:** one journal replay step: `INTENT`, `DONE`, `PROG(start, end)`, `BAD`
- **26 `os-otp-advance-ok`:** monotone OTP counter advance within capacity
- **27 `os-sensor-on-ok`:** sensor power and capture only with a live controlling channel, a guaranteed privacy indicator and a current `AOSCP1` permit for this sensor and session
- **28 `os-consent-ok`:** consent-bound request burn: live caller-held `ONESHOT` cap, argument binding, live minter instance, display epoch and consumer incarnation, no lock fence, unexpired

Roots 22 to 25 serve the raw-flash journal of the companion flash-journal design. In v1 only Root 22's `READ` path and Root 23 run on raw flash; all four stay in the proven set so that design builds on them unchanged.

### 4.5 Lean 4 Theorems & Witnesses

Every theorem carries `inFix61` hypotheses on every `Int` parameter and is stated over the extracted `_typed` functions; `OsDevAccessObligations.lean` checks statement types; `0 sorry`, `-DwarningAsError=true`, name-matched `#print axioms`.

- **`H1_dev_lifecycle_deny`:** If any Root 2 condition fails, Roots 2-6 return `false`.
- **`H2_chain_alive_exact`:** Root 1 is `true` iff `0 <= depth <= 8`, hops below `depth` are `31` and hops at or past it are `0`.
- **`H3_mmio_map_confinement`:** Root 3 `true` implies `lease_exp = 0`, `win_off + win_len <= ACC_MAX_ID`, `cap_kind = 0`, `req_perm in {1, 3}` within `cap_ops`, page alignment, `win_off <= map_off`, `map_off + map_len <= win_off + win_len`, and disjointness from `[msix_lo, msix_hi)`.
- **`H4_irq_remap_required`:** Root 4 `true` implies `lease_exp = 0`, `0 <= vec_idx < irq_count` and (`is_msi = 1` and `cap_flags &&& 20 != 0`) `=> ir_enabled = 1 && cfi_blocked = 1`.
- **`H5_dma_frame_confinement`:** Root 5 `true` implies `lease_exp = 0`, `frame_holder = caller_dom`, `frame_kind in {0, 2}`, `len >= 4096`, page alignment, `iova_lo <= iova`, `iova + len <= iova_hi`, `perm` within `cap_ops`, and `cap_flags &&& 4 = 4 => iommu_ok = 1`.
- **`H6_dma_provenance`:** Root 5 `true` implies `frame_kind != 1`, (`frame_kind = 0 => frame_owner = caller_dom && owner_hwm <= 1 && owner_sinks = 63 && owner_frozen = 0`) and (`frame_kind = 2 => frame_owner = 1`).
- **`H7_dev_derive_monotonic`:** Root 6 `true` implies `p_flags &&& 1 = 0`, `c_flags &&& 1 = 0`, `p_kind in {0, 2, 3}`, `c_kind = p_kind`, `lease_exp = 0`, `c_lease = 0`, op, window and vector-count narrowing, sticky flags, untrusted target `=> c_flags &&& 12 = 12 && c_ops &&& 48 = 0 && (c_kind = 2 => c_flags &&& 16 = 16)`, `c_depth = p_depth + 1 <= 8`, `dom_slots < 128`.
- **`H8_blk_range_confinement`:** Root 7 `true` implies `cap_lo <= lba`, `lba + count <= cap_hi <= ns_lbas` and `1 <= count <= 65536`.
- **`H9_input_trusted_path`:** Root 8 `true` implies a cap marked active and held by `target_dom` in the live boot (lease and ancestry are wrapper inputs), `dev_quarantined = 0`, `dev_epoch_ok = 1`, (`dev_authorized = 1` or (`desktop = 1`, `lock_bootstrap = 1`, `dev_is_kbd = 1`, `event_sak = 0`)), (`desktop = 1 => target_dom = router_dom`) and (`desktop = 0 => (event_sak = 1 => target_dom = shell_dom) && (event_sak = 0 => target_dom = focus_dom)`).
- **`H10_time_no_downgrade`:** Root 9 `true` implies `src_q >= cur_q`, `src_q = 3 => quorum_ok = 1`, `s_hi >= floor`, and for `src_q = cur_q` a non-empty `[max(cur_lo, s_lo, floor), min(cur_hi, s_hi)]`.
- **`H11_time_merge_sound`:** Root 9 `true` implies `0 <= Root 10`, `Root 10 <= Root 11`, `Root 10 >= floor`, and for `src_q = cur_q` also `Root 10 >= cur_lo` and `Root 11 <= cur_hi`.
- **`H12_time_widen_sound`:** Every non-negative Root 12 result is `>= floor`; for `e1 <= e2` with both Root 12 results non-negative, the first is `<=` the second; when Roots 12 and 13 are both non-negative, `lo <= hi` and `floor <= hi`, then Root 12 `<=` Root 13.
- **`H13_cert_conservative`:** Root 14 `true` implies `q >= min_q >= 2`, `not_before <= now_lo` and `now_hi <= not_after`.
- **`H14_rct_exact`:** Root 15 equals its specification: `-1` on invalid input or when `same = 1 && count + 1 >= cutoff`, `1` when `same = 0`, else `count + 1`.
- **`H15_apt_exact`:** Root 16 equals its specification, with failure (`count + match >= cutoff`) checked before the window reset (`pos + 1 = window`).
- **`H16_rng_release_gate`:** Root 17 `true` implies `seed_bits >= 256`, `credited_healthy = 1`, `0 <= reseed_ctr < reseed_max`, `drbg_boot = live_boot`, `gen_match = 1`, `quarantined = 0`.
- **`H17_wdt_alive_exact`:** Root 18 is `true` iff its inputs are valid and `now_ms - last_hb_ms <= period_ms + grace_ms`.
- **`H18_wdt_no_zombie_pet`:** Root 19 `true` implies `crit_alive = crit_total`, `tick_advanced = 1`, `transition_pending = 0`, `quarantined = 0`, and (`trial_pending = 1 => trial_progress = 1`), (`trial_pending = 0 => powerd_alive = 1`).
- **`H19_power_admit`:** Root 20 `true` implies `cap_active = 1`, `cap_owner = caller_dom`, `cap_gen = caller_gen` and `cap_boot = live_boot` (all positive), `kind in {1, 2}` within `kind_mask`, `transition_pending = 0`, and `oneshot_required = 1 => cap_oneshot = 1 && binding_ok = 1`. Ancestry, lease liveness and the manifest's `oneshot_required` are wrapper premises, not Root 20 inputs.
- **`H20_power_commit`:** Root 21 `true` implies all three quiesce flags, or `force = 1 && caller_dom = 1 && deadline_passed = 1`.
- **`H21_flash_discipline`:** Root 22 `true` implies `prog_unit <= ppage <= erase_blk`, the range lies in the partition and outside `[wp_lo, wp_hi)`; `PROGRAM` (`op = 2`) and `INVALIDATE-PROGRAM` (`op = 4`) are program-unit aligned and stay inside one program page (`off mod prog_unit = 0 && len mod prog_unit = 0 && off mod ppage + len <= ppage`); `ERASE` (`op = 3`) is erase-block aligned (`off mod erase_blk = 0 && len = erase_blk`); `PROGRAM => blank_cert = 1 && in_erase = 0`; `INVALIDATE-PROGRAM => in_erase = 1 && reprog_ok = 1 && erase_no_rev = 1`; every mutating op `=> power_fail = 0 && quarantined = 0 && read_only = 0`.
- **`H22_outcome_classification`:** Root 23 returns `-1` exactly for invalid inputs (for example the `op = 5` witness); for valid inputs it is exactly `0` if `all_ok = 1`, else `1` if `any_started = 0 && jrec_maybe_durable = 0 && delivered_untrusted = 0`, else `3` if `ecc_uncorr = 1`, else `2` (the partition the harness checks).
- **`H23_blank_cert_conservative`:** Root 24 `true` implies `reads_erased = 1`, `ecc_clean = 1`, `blk_state in {0, 1}`, (`blk_state = 0 => cert_from = 0`), (`blk_state = 1 => cert_from >= 1`) and `cert_from <= unit_idx < units_per_blk`.
- **`H24_journal_step`:** Root 25: every non-negative result has `1 <= units <= 32768`; a non-negative `PROG(a, b)` result is `OPEN` with `cert_from = b` and requires `blk_state <= 1` and `old cert_from <= a < b <= units`; `DONE` succeeds only from `PENDING` and yields `FRESH` with `0`; `INTENT` (with `a = b = 0`) yields `PENDING` with `cert_from = units` from every valid state; `BAD` (with `a = b = 0`) yields `BAD` with `cert_from = units` except that `PENDING` stays `PENDING`; a non-negative result requires `blk_state = 1 => cert_from >= 1`; any other kind, and any `PROG` with `a < cert_from`, yields `-1`.
- **`H25_otp_monotone`:** Root 26 is `true` iff `1 <= capacity <= 65535` and `0 <= cur <= value <= capacity`.
- **`H26_sensor_indicator`:** Root 27 `true` implies `channel_alive = 1`, `permit_boot = live_boot`, `permit_sensor = sensor`, `permit_sess = sess`, `permit_power_epoch = live_power_epoch`, `now_ms < permit_expires_ms`, (`led_class = 1 => led_readback = 1`) and (`led_class = 0 => ui_indicator = 1`).
- **`H27_consent_bound`:** Root 28 `true` implies `cap_active = 1`, `cap_holder = caller_dom`, `cap_gen = caller_gen`, `cap_boot = live_boot`, `cap_oneshot = 1`, `binding_ok = 1`, `minter_gen = live_minter_gen`, `consent_epoch = live_consent_epoch`, `consumer_gen = live_consumer_gen`, `lock_ok = 1` and `now_ms < expires_ms`.

`H14` and `H15` equal their specifications on all inputs (invalid inputs give `-1`). "Valid inputs" in `H17` and `H22` means the root's own validity conjuncts hold (the range conjuncts of Root 18, and for Root 23 the positive conjunction that its first `cond` test negates, so an input is invalid exactly when Root 23 returns `-1`); the theorems quantify over exactly those inputs. The quality-0 interval `[floor, ACC_MAX_ID]` is a wrapper invariant, not something Root 9 checks.

**Witnesses**: Appendix C.7 lists 117 tuples covering all 28 roots, each checked against the reference source: every boolean root has an accepting tuple and a rejecting tuple differing in one or two fields, every integer root has tuples for its valid and `-1` branches, and the Round-1 counterexamples to `H11` and `H25` are included as rejecting tuples. `OsDevAccessObligations.lean` evaluates them `by decide` on the `_typed` functions, which shows every root's premise is satisfiable. Accepting witnesses exist for the branches listed in C.7, for example `frame_kind 2`, trusted and untrusted interrupt derivations, Root 22 `READ` and `ERASE`, Root 15's reset branch, LED classes `0` and `2` and non-desktop focus routing; other branches are covered only by the fuzz and exhaustive checks. The tuples are examples, not proofs, and scalar results establish nothing about journal persistence, frame identity, heartbeat truth or input provenance.

### 4.6 `AOSH1` Policy Fingerprint, Validator & Demo Profiles

- **Contents**: device grants, broker grants (including dynamic-domain template rows with `dom_id = 0`), time sources, entropy sources, watchdog clients, storage partitions and platform constants (Appendix B.1). `aosh1 = sha256(AOSH1_wire)` with the builtin `sha256`.
- **Validator (boot minter and `os.dev_cert`, every rule fail-closed with `ERR_ARG`)**:
  - `V1` structure: wire version `5` (sensor rows with `kind` and `flags`; earlier versions' vectors are void), rows sorted by their keys with no duplicates, string and count bounds of Appendix A.
  - `V2` trust: one `untrusted` value per `dom_id`, equal to the `AOSP1` `DomainState` value; when the `AOSP1` table is absent (as on `T0`), only kernel rows and `os.init`'s (`dom=2`) watchdog and broker rows are admitted, and any other row fails closed; `dom_id = 0` only in broker template rows; every other `dom_id` in `2..DYN_DOM_BASE - 1` (`DYN_DOM_BASE` defaults to `2^20` when the constant is absent), so no static row names a dynamic domain (kernel-resident devices appear only as `dom_id = 1` partitions and, for NIC groups, as the kernel's `dom_id = 1` DMA mapping-authority rows of Section 7.8); reserved and unassigned registry IDs (`15`, `18..31`, the unassigned HAL IDs `32`, `38`, `39`, `42..45` and `47`, and `48..63`) are refused, and no device or broker row names the zero-capability `ui-decode` (`17`).
  - `V3` device grants: every selector form (PCI, DT, ACPI, static) resolves to exactly one device of the row's class, whose service is the one the class names. Base plus offset never overflows the device's physical aperture. `cap_kind in {0, 2, 3, 4}` for every domain other than the kernel (no PIO or ADMIN rows), with operations limited per kind (`MMIO`: `READ`, `WRITE`, and `RESET` only for trusted domains, since mapping is implied by the kind; `IRQ`: `IRQ`; `DMA`: `READ`, `WRITE`, `MAP`; `CLASS`: `READ`, `WRITE`); untrusted grants carry `flags &&& 12 = 12` and never `op_mask &&& 48`; IRQ grants to untrusted domains carry `REQUIRE-IR`, and on x86-64 the untrusted vectors bound to one designated CPU total at most 16; DMA rows require `DMA_RESET_QUALIFIED = 1` and never name `nic_drv` (`dom=46`); a `dom_id = 1` DMA row is admitted only as the mapping authority of one NIC group, carries that untrusted device's sticky `UNTRUSTED|NO-ATS` flags, and is exempt from the driver-role rules (`V4`, which govern driver domains, not the kernel); the platform control plane (`PCI-HOST`, `IOMMU`, `IRQCHIP`, `DMA-ENGINE`) and `OTP` are kernel-only for every grant kind, and every non-kernel grant is authorized positively: its effective mapped pages, rounded out to 4 KiB, are pairwise disjoint from every other grant's pages (no two domains or groups share a page) and from every page a kernel-resident driver or broker uses, and must lie wholly inside its device's own discovered register window (a BAR inside the signed board map's host-bridge windows, a DT `reg` entry, or an ACPI static-table resource), and be disjoint from every kernel-only aperture (control-plane registers, IOMMU units, LAPIC and IOAPIC, HPET, GIC distributor, redistributors and ITS, PCI ECAM, the MSI window, kernel-owned MSI-X tables, firmware-reserved regions), whatever class label its selector claims; a `STATIC` selector is admitted only for a device class and address the signed board map certifies; and the broker-owned classes (`CLOCK`, `RNG`, `WATCHDOG`, `POWER`, `INPUT` controllers behind their brokers) are reached by non-kernel domains only through broker rows (`V5`), never through any device grant; DMA windows are non-empty, page-aligned and disjoint from the x86 interrupt window `0xFEE00000..0xFEEFFFFF`; MMIO windows are page-aligned.
  - `V4` driver-role exclusivity: a `dom_id` with any MMIO, IRQ or DMA grant has no `AOSP1` `AppGrantSpec` and no `AOSN1` `NetGrantSpec` rows, `net_recv_ok = 0`, and no broker grant other than `TIME` `READ-MONO`.
  - `V4b` driver channels: such a domain's IPC endpoints are exactly its broker channel and the kernel; boot images create no other channel to it, and the kernel refuses later ones.
  - `V4c` one group per driver: all grants of one driver-role domain resolve to functions of one isolation group. v1 admits one NIC group per board, driven by `nic_drv` (`dom=46`); its kernel mapping-authority row (`dom_id = 1`, `cap_kind 3`) is admitted by one predicate, bound to that group's devices, IOVA window and permissions, and `V4`, `V4b`, `V4c` and `V11` do not apply to it. Multi-NIC boards need further registry IDs (later work).
  - `V5` broker grants (op masks and identifiers validated per broker, not only by width): `POWER` and `TIME` `SET` only to the input router (`dom=14`, desktop profiles) or `init` (`dom=2`, other profiles), always `ONESHOT-REQUIRED`; `INPUT` only to the input router (desktop) or the shell (other profiles), `ONESHOT-REQUIRED` whenever `AUTHORIZE` is granted; every untrusted domain's `TIME` row, static or template, carries `COARSE`; template rows only for `TIME` (`ops <= 3`, flags `UNTRUSTED|COARSE`) and `RNG` (flag `UNTRUSTED`, quota `<= 1,048,576` B/s).
  - `V6` sources: `AUTH` time sources carry a non-zero 32-byte key, and distinct `operator` IDs name distinct keys and hosts; raw noise sources (`MMIO-TRNG`, `JITTER`) carry the Section 5.3 RCT and APT cutoffs recomputed from their credited min-entropy; every other source carries the stuck-output RCT cutoff `2` and no APT, except `BOOT-SEED`, which carries no cutoffs and no credit, `TPM2` where its transport runs in the Ring-3 `tpm_drv` (uncredited additional input, since that transport claims availability only), `STAGE1-SEED`, credited once per boot at 8,000 millibits per byte (256 bits for its 32 bytes) with no cutoffs and present only on the boot design's qualified TPM profiles, and `RESTORE-SEED`, which carries no cutoffs and is credited only on platforms qualified for `D4g`'s authenticated handoff.
  - `V7` partitions: page- and erase-block-aligned, outside every write-protected range, with an evidence class allowed for the media type (a raw-flash `ALIENFS-STORE` row only as an unmounted reservation for the companion design in v1); `grant_id = 0` iff `dom_id = 1`. Overlap, write protection and one store per controller are checked on the resolved physical identity (PCI function and `nsid`, or flash chip and offset), never on grant IDs. Writable store partitions pin a non-zero `media_id` (NVMe NGUID, or EUI-64 zero-extended; SPI flash factory unique ID zero-extended), so a replaced medium needs explicit re-provisioning. A raw-flash store row may have one `HAL-RESERVED` partition on the same chip for the companion flash-journal design's pool; v1 never mounts the store, and when the partition is present its geometry is signed: `n_logical` in the store row, and `N_j` and `jseg_blocks` in the reserved row. Spare blocks come from the store partition's own good blocks beyond `n_logical`, and `usable-bytes` excludes them. All extents are disjoint and resolved against the discovered topology.
  - `V7` also admits `SERVICE` partitions (boot design SPINE-9(p), unused by its v1 and kept for its amendment): optional extents filled by powered-off tooling for recovery-hosted re-imaging, read-only to Stage 1, physically disjoint from every slot, recovery, anchor and store extent, and untrusted until the boot design's own checks pass.
  - `V8` constants: only known keys, each within its range (Appendix A).
  - The board facts the validators consult (host-bridge windows, reset paths, indicator wiring, qualification tables) come from the board map, which is part of the signed release image and bound by the boot design's release record (`D7`), so two tables with one `AOSH1` digest cannot differ in them.
  - `V9` binding: PCI grants pin a BDF selector with a present bit (`match_b = 2^32 | segment << 16 | bus << 8 | device << 3 | function`, so `00:00.0` is expressible); every grant of one `dom_id` and BDF binds the same discovered instance; the boot-resolved topology and the IOMMU mode go into a boot audit record.
  - `V10` the device flag `ONESHOT` is never set on a boot grant (and Root 6 never adds it).
  - `V11` watchdog rows: every driver-role domain has a watchdog row, non-critical with action `RESTART-DOMAIN` (period and grace `500` ms for `nic_drv`, whose fault trigger the networking design fixes), and `os.init` has a critical row.
  - `V12` sensor rows: each `SensorSpec` resolves to exactly one discovered device of its `kind` (`SENSOR` or a speaker endpoint); `dom_id = 16` with a matching grant; `led_class` equals the board map's indicator wiring; and each `flags` bit (`capture_cut_qualified`, `indicator_takeover_qualified`, and for speakers `output_confined_qualified`) is set only when the supported-board table in the signed image names that device as qualified for it.
  - Authenticity: the boot minter accepts an `AOSH1` table only when its digest equals the boot design's signed `AOSU1.aosh1` (`D7`); a mismatch fails before any device capability is minted or device DMA is enabled. An all-zero `AOSU1.aosh1` is accepted only on `T0`/`T1`, whose `AOSH1` is bound at build time inside the signed image.
- **Certified properties (`AlienOsDevCert.lean`)**: `manifest_untrusted_drivers_flagged`, `manifest_no_admin_to_untrusted`, `manifest_driver_role_exclusive`, `manifest_files_zero_device_grants` (`dom=3`), `manifest_alienpic_zero_device_grants` (`dom=6`), `manifest_browser_zero_device_grants` (`dom=5`), `manifest_dynamic_template_untrusted_coarse`, `manifest_power_router_oneshot`, `manifest_writable_store_media_pinned`, `manifest_dma_requires_reset_qualification`, and both demo digests as named constants. They certify the pinned rows; IOMMU presence is checked at boot (Root 5 `iommu_ok`).
- **Demo profiles** (Appendix C.1):
  - **`T3-HW` x86-64** (`aosh1_demo_t3hw`, 1,222 B): `blk_drv` (`dom=40`) holds NVMe BAR0 `[0, 0x2000)` at BDF `00:04.0`, two remapped vectors and a 64 MiB DMA window; `usb_drv` (`dom=41`) holds xHCI BAR0 `[0, 0x3000)` at BDF `00:05.0`, one vector and a 16 MiB DMA window (both windows assume the MSI-X table and PBA sit above them; binding fails closed otherwise); `files`, `alien-browser` and `alien-pic` hold time and RNG; the input router `dom=14` alone holds input, time `SET` and power, each `ONESHOT-REQUIRED`; `timed` holds the `RngCap` for its Roughtime nonces; drivers heartbeat every 500 ms with 500 ms grace, and `os.init` is a critical client; the platform constant `DMA_RESET_QUALIFIED = 1` states the demo's assumption that every reset source stops and drains DMA; the template rows (coarse untrusted time, a 64 KiB/s RNG quota) stay unused until the core defines dynamic domains; the AlienFS store is 256 MiB of NVMe namespace 1 (pinned `media_id`) with `512 B` program units and `TWO-PHASE` erase; the Roughtime source pins its dialect.
  - **`T1-Enc` AArch64 SPI-NOR board** (`aosh1_demo_t1enc`, 486 B): all drivers kernel-resident; a 6 MiB AlienFS partition on an 8 MiB non-ECC NOR (pinned `media_id`) with `JOURNALED-ATOMIC` evidence, an unmounted reservation for the companion design in v1 (Section 6.2), a 1 MiB HAL-reserved journal region (`N_j = 16`, `jseg_blocks = 4`, signed for the companion flash-journal design), bootloader range `[0, 0x100000)` write-protected; a raw-byte TRNG credited at 2 bits per byte with RCT cutoff `11` and APT cutoff `178`; `os.init` as a critical watchdog client; no `AUTH` time source.
  - Both digests are content-hash vectors; validator admission is tested by the joint fixture of Section 11 item 7.

---

## 5. Universal Device Brokers

### 5.1 Broker Model, Capabilities & Consent

- A broker is a trusted service with one pure decision core and tier adapters: kernel-resident on `T0`/`T1`, Ring-3 domains `33..36` on `T2`/`T3-HW`, the kernel worker on `T3-Wasm`. The decision code is byte-identical across tiers.
- **Broker capabilities** (`TimeCap`, `RngCap`, `InputCap`, `PowerCap`) are minted at boot from `BrokerGrantSpec` rows and exchanged over Layer-0 IPC channels; no Layer-0 syscall is added and `lib/os.aln` is untouched (typed wrappers live in `lib/os/dev.aln`). They are non-delegable in v1. When `init` spawns a dynamic untrusted domain, each broker mints that domain's template caps (rows with `dom_id = 0`) bound to its `(dom_id, gen, boot_id)`.
- **Encodings**: `broker` `1 TIME` (ops `1 READ-MONO`, `2 READ-WALL`, `4 SET`), `2 RNG` (op `1 READ`; `quota` in bytes per second), `3 INPUT` (ops `1 RECEIVE`, `2 AUTHORIZE`), `4 POWER` (ops `1 REBOOT`, `2 POWEROFF`); `flags` `1 ONESHOT-REQUIRED` (applies to `SET`, `AUTHORIZE`, `REBOOT`, `POWEROFF`), `4 UNTRUSTED`, `32 COARSE` (time only).
- **Consent binding (Root 28, `H27`)**: a request needing `ONESHOT-REQUIRED` presents a `ONESHOT` cap minted for that single request by the input router `dom=14` after its secure-overlay confirmation (desktop profiles), or by the kernel for `init` (other profiles). The cap binds `(boot_id, action, consent_id, sha256(canonical args), minter_gen, consent_epoch, expires_ms)`: the minting instance's generation, the display epoch in which the decision was confirmed, and an expiry (the desktop uses `decided_ms + 5,000 ms`). The burn is one kernel receipt-burn transaction. It runs under the desktop's kernel leaf `PermitLock`, taken after the consumer's HAL guard (for power, `PowerResLock` then `PetLock`) and under which nothing else is acquired, so it is serialized with every invalidator of the receipt or its target, each of which also runs under `PermitLock`: the desktop's lock fence, consumer or minter restart, target-generation change, and display epoch change (`D4i`). In it, the kernel:
  1. recomputes the digest (`binding_ok`);
  2. evaluates Root 28 against the live minter generation, display epoch, consumer incarnation (`powerd`, `timed` or `inputd`), lock state (`lock_ok = 1` only before the lock fence begins) and `now_ms`;
  3. for power requests, feeds the result to Root 20 as `binding_ok`;
  4. burns the cap; the consumer then performs the side effect.

  A cap burned before the lock fence may complete after it; none burns after it.

  A consent minted by a crashed or restarted router instance, confirmed in a display epoch that has since ended, or stale is therefore void, and every cap is single-use. The desktop's own trusted-confirmation path accepts only authorized live input (Section 7.5, `D6`).
- Every broker request returns a `DevOutcome` through the trap ABI of Section 4.2.

<a id="52-trusted-time-os_time-os_time_auth"></a>
### 5.2 Trusted Time (`os.time`, `os.time_auth`)

- **Monotonic clock**: one boot-local `mono_us` (52-bit, about 142 years) from the invariant TSC (`CPUID.80000007H:EDX[8]`; frequency from `CPUID` leaf `0x15` or the VMM-provided `tsc_khz`; per-CPU offsets checked at bring-up), the Arm generic timer, or the host on `T3-Wasm`. On ACPI profiles (`T2`, `T3-HW`; embedded Arm boards use the generic timer), when the invariant TSC is absent, its frequency is unknown or the offset check fails, `mono_us` comes from the HPET main counter (64-bit mode) or the ACPI PM timer extended in software, and `TimePage` raw counter fields are zero (IPC reads only). AlienFS leases use `now_ms = max(1, floor(mono_us / 1000))`, never wall time.
- **Wall-time state**: `TimeState(boot_id, quality, base_mono_us, utc_lo_ms, utc_hi_ms, floor_ms, drift_ppm, epoch)` with qualities `0 FLOOR`, `1 UNAUTH`, `2 HOST-TRUSTED`, `3 AUTH`; quality `0` carries the interval `[floor_ms, ACC_MAX_ID]`. A query returns `[Root 12, Root 13]` at the elapsed time since `base_mono_us`, computed first in checked integer microseconds as `e_us = now_us - base_mono_us`.
  - A local clock whose rate lies in `[1 - rho, 1 + rho]` of real time maps `e` to a real elapsed time in `[e / (1 + rho), e / (1 - rho)]`. Root 12 therefore gets `floor(max(0, e_us - err_us) / 1000)` and `drift_ppm`; Root 13 gets `ceil((e_us + err_us) / 1000)` and `ppm_hi = ceil(drift_ppm * 10^6 / (10^6 - drift_ppm))`, where `err_us` bounds the error of a difference of two `mono_us` timestamps, so it covers both endpoints' read errors with opposite signs, cross-CPU synchronization and quantization. `e (1 - rho)` lies below the first bound and `e (1 + rho_hi)` above the second, so the interval stays sound; `drift_ppm <= 999` keeps `ppm_hi` within Root 13's range.
- **Advance-then-merge**: the current interval and every reply interval are first advanced to one common instant `m` (the latest receipt) with Roots 12-13 under the same conversions. The combined sample must then pass Root 9 and merges with Roots 10-11, and finally `base_mono_us = m`. Two perfect consecutive samples therefore always intersect. Within one quality level the lower bound never decreases (`H11`, `H12`); an upgrade to a higher quality replaces the interval.
- **Sources**: `UNAUTH` (CMOS RTC, PL031, I2C RTCs through `os.hal_i2c`; a consent-bound `SET` also yields `UNAUTH`); `HOST-TRUSTED` (`T3-Wasm` host clock); `AUTH`: Roughtime. NTS (RFC 8915) is deferred in v1, because its key establishment needs TLS over TCP, which a UDP-only `timed` row cannot carry, and because its AEAD and exporter depend on `D5`.
- **Roughtime verification** (read-only `ed25519-verify` and `sha512`, in the `dialect` pinned by the source row; each row also names its `operator`, Appendix B.1): the request carries a fresh 32-byte nonce from `timed`'s own `RngCap` and the pinned `VER` value. The dialect pins the exact transcript: `VER = 0x8000000C` is the IETF Roughtime draft revision 12, which fixes request framing and padding, tag sizes and order, signature context strings, the nonce-leaf and Merkle-node hashing, path-length bounds, and the units of `MIDP` and `RADI`, converted to milliseconds with checked arithmetic (lower endpoint rounded down, upper rounded up). `ahal-4b` ships that draft's published test vectors and signed transcripts. The reply is accepted only if the delegation (`DELE`) verifies under the pinned long-term key, the signed response (`SREP`) verifies under the delegated key, the midpoint lies inside the delegation's `[MINT, MAXT]`, and the Merkle path (`PATH`, `INDX`) proves the nonce's inclusion under the signed root. A reply sent at local `t_send` and received at `t_recv` with midpoint `T` and radius `R` gives the interval `[T - R, T + R + rtt + d]` at instant `t_recv`, where `rtt = ceil((t_recv_us - t_send_us + err_us) / 1000)` and `d = ceil(rtt * ppm_hi / 10^6)` cover the local clock's error over the round trip. Public time servers need networking's amendment; until then `AUTH` sources are on-link LAN servers (networking design), and the demo host name is a fixture.
- **Fault tolerance**: with `n` configured `AUTH` sources run by distinct `operator` IDs and `f = floor((n - 1) / 2)`, `timed` collects replies within the round deadline. Each reply counts only if fresh (nonce echoed in the round), and only one reply counts per operator.
  - With `r` such replies, `quorum_ok = 1` iff `r >= f + 1` and the region covered by at least `r - f` of the intervals (advanced to the round's common instant) is non-empty; the merged sample is the smallest interval containing that region.
  - Every honest interval contains the true time, and at least `r - f` replies are honest, so the region contains it; faulty replies cannot move the covered region off true time (they can widen or narrow the hull, and a widened hull fails certificate checks closed).
  - Independence is a provisioning fact: distinct `operator` IDs must name distinct keys and hosts (validator `V6`).
  - Otherwise the round fails, the state is unchanged and holdover continues.
  - A single configured source (the `T3-HW` demo) is trusted outright (`f = 0`); production profiles should configure at least three operators.
- **Floor policy**: only results of quality `>= 2` raise the floor (`floor_ms = max(floor_ms, lo)`), persisted at most once per minute (profiles with a writable AlienFS store: a `timed`-owned AlienFS object, `D1`; `T0`, and `T1` boards in v1 whose raw flash is read-only: the build floor only, so each boot restarts from the build floor, a stated residual). Floor jumps have a cumulative budget anchored by a persisted `anchor_floor_ms`.
  - The anchor moves only to the `lo` of an accepted quorum round whose region is covered by at least `max(2, f + 1)` fresh replies from distinct operators, or by a consent-bound `SET`.
  - Otherwise the floor may not exceed `anchor_floor_ms + FLOOR_JUMP_MAX_MS` (default 7 days), across reboots as well. Up to `f` colluding operators cannot move the anchor, repeated updates and reboots cannot ratchet past the budget, and not raising the floor is always safe.
  - Anchor and floor are one crash-atomic AlienFS object.
  - On single-operator profiles the anchor moves only by consent, so the floor stops 7 days past the build or last consented anchor.
  - A consent-bound `SET` with a floor-reset argument recovers a poisoned floor; it rewrites the anchor, the persisted floor and the published state. It only lowers the floor (never below the build floor) and never raises it.
  - The dynamic floor never bounds authenticated time: for every sample and state of quality `2` or `3`, the qualities Root 14 authorizes with, Roots 9, 10 and 12 receive the signed `BUILD_FLOOR_MS` as their `floor`, and the dynamic floor only for qualities `0` and `1`. A raised, persisted or consent-set floor therefore cannot clip an authorizing interval that contains true time. What remains is a signed build floor above true time (a misbuilt image) or more than `f` faulty operators, the residual of Section 1.2.
- **Holdover**: when `TIME_HOLDOVER_MS` (default 24 h) passes since the last accepted `AUTH` sample, the quality drops to `UNAUTH`; drift widening already makes certificate checks fail as the interval grows.
- **Consumer contract**: certificate validity applies Root 14 to every certificate of the chain, over the whole interval, with `min_q = 3` (native TLS, networking design Sections 6.1/6.3) or `2` (`T3-Wasm`). X.509 seconds convert as `not_before_ms = s * 1000`, `not_after_ms = s * 1000 + 999`. That is exactly RFC 5280's inclusive comparison at second granularity (`floor(t / 1000) <= s` iff `t <= s * 1000 + 999`), not an extension. Pinned-key connections (networking `tls_mode = 3`) need no time, so authenticated sources bootstrap without circularity.
- **Quality-0 interval**: the `[floor_ms, ACC_MAX_ID]` interval of quality `0` is never widened (it saturates); Roots 12-13 apply only from quality `1` up.
- **`TimePage` (`AOSTP1`, Appendix B.3)**: read-only pages with one publisher, the kernel. The broker submits each new sample over IPC, and the kernel advances the coarse clock each tick. Updates use a seqlock (`D4b`): the writer stores `seq` odd, issues a store-store fence, writes the fields as relaxed atomic stores, issues a release fence and stores `seq` even. There is one page per permission class: `MONO`, `WALL`, `COARSE-MONO` and `COARSE-WALL`. A `TimeCap` maps exactly the page of its class, so mono-only holders never see wall fields. Each page carries `valid_until_mono_us`. A reader that finds `now > valid_until_mono_us` (holdover expiry, broker stall) treats the page as stale and uses an IPC read. Readers retry at most 64 times, then fall back to an IPC read. `seq` is a u64 advanced by 2 per update and never wraps. Revoking a `TimeCap` unmaps its page with a TLB shootdown; a publication interrupted with an odd `seq` is completed or rewritten by the kernel, the only writer. Coarse pages carry no raw counter fields, and the kernel publishes only values rounded down to the 1 ms quantum, so a coarse reader cannot recover finer time from them. An IPC time read by a coarse caller returns the interval at the coarse instant (`coarse_now_us` rounded down to the quantum), with its lower bound rounded down and its upper bound rounded up to the quantum, for display; an authorization decision uses the interval at the request's own receipt instant, never the coarse one. `clock_ns` returns the same quantized coarse value to every untrusted caller, drivers included. A separate `coarse_now_us` field, advanced by the kernel tick, is the live clock. The sample anchor (`base_mono_us` and the UTC bounds) changes only with a new sample, and `valid_until_mono_us` is checked against `coarse_now_us`, so a stalled broker is detected. A PM-timer fallback is read by the kernel tick at least twice per counter wrap. They work only together with disabling direct counter access for untrusted domains (`D4f`). On `T3-Wasm` timing is host-relative: the browser's own coarsening applies and is outside HW-HAL confinement. Page reads serve display and scheduling only: every authorization decision (Root 14 certificate checks, lease and permit expiry) uses the checked IPC interval of Section 5.2, which carries the qualified timestamp-difference bound and coarse quantization that a page reader cannot apply.

<a id="53-hardware-entropy--csprng-broker-os_rng"></a>
### 5.3 Hardware Entropy & CSPRNG Broker (`os.rng`)

- **Ownership split**: HW-HAL owns entropy sources, health tests on raw source samples, entropy accounting, reseed scheduling and the release gate (Root 17); the crypto owners own conditioning, the DRBG, zeroization and the AlienOS binding of `sys-random-bytes` (`D5`; ownership of the health tests is to be confirmed by them). `os.rng` implements no cryptographic primitive.
- **Sources**: `1 CPU-SEED` (`RDSEED`, gated by `CPUID.(EAX=7,ECX=0):EBX[18]`; `RNDRRS`, gated by `ID_AA64ISAR0_EL1.RNDR >= 1`), `2 CPU-RAND` (`RDRAND`, `CPUID.01H:ECX[30]`; `RNDR`), `3 VIRTIO-RNG`, `4 MMIO-TRNG`, `5 TPM2` (through `os.hal_tpm`), `6 BOOT-SEED` (DTB `/chosen/rng-seed`, mixed in once per boot as uncredited additional input and never after a restore-generation change), `7 HOST-CSPRNG`, `8 JITTER` (reserved), `9 RESTORE-SEED` (below), and `10 STAGE1-SEED`: 32 bytes Stage 1 draws from `TPM2_GetRandom` over its own direct transport and passes on the secret page (kind `6`), which the kernel hands to `entropyd` once, at its first spawn and over a private kernel channel, credited at 256 bits once per boot (boot design SPINE-9(n)); a respawned `entropyd` receives no second seed and reseeds only from qualified non-TPM sources, and key generation fails closed otherwise. A missing, short or already-consumed seed is never credited, and on profiles that require it key generation then fails closed. Instruction sources retry at most 10 times per word with a pause and report failure through the carry flag (`RDRAND`/`RDSEED`) or `NZCV` (`RNDR`/`RNDRRS`); raw words stay in byte strings.
- **Health tests**: SP 800-90B start-up testing over the first 1,024 samples before any credit, then continuous RCT (`C = 1 + ceil(20 / H)`) and APT on raw noise sources through Roots 15-16. Both the standard's APT and this implementation count the window's reference sample. The cutoff here is the smallest `C` with `P[1 + Binom(W - 1, 2^-H) >= C] <= 2^-20`, which gives `178` for `H = 2`, `W = 512`. That is a deliberate deviation, one count less sensitive than the SP 800-90B formula `1 + CRITBINOM(W, 2^-H, 1 - 2^-20) = 177`, whose false-alarm probability under the exact counting distribution is `1.198 x 10^-6 > 2^-20`. A source using `178` is therefore not conformant for SP 800-90B validation; profiles that need validation set platform constant `15 RNG_APT_STANDARD = 1`, a cutoff-selection and qualification gate rather than evidence that the source or the full SP 800-90B procedure was validated. Validator `V6` then requires the standard's value, admissible windows and qualified sources, and rejects zero-credit raw-source configurations. In v1 the validator admits raw sources only with whole-bit credits (`H = 1..8` bits per sample, window `1,024` for `H = 1` and `512` otherwise), a fail-closed narrowing. Passing RCT and APT is not itself a min-entropy estimate: per-source credit comes from a qualified min-entropy assessment of the source that covers dependence between consecutive samples (the SP 800-90B non-IID track where it applies). Conditioned instruction outputs get a stuck-output RCT with cutoff `2` on 64-bit words. A failing source is unhealthy for the rest of the boot: the latch is kernel-held, outside `entropyd`, so a restart of `entropyd` repeats the start-up test only for sources not latched. Credit is bounded per source by that assessed rate; health tests, rate caps and one-use sample identities only detect failure and prevent reuse, and never establish entropy. `TPM2` output over the Ring-3 `tpm_drv` transport is uncredited additional input (`V6`), credited only where the TPM transport is kernel-resident.
- **Credit binding and accounting**: every health-tested sample is consumed at most once. An instantiate or reseed records exactly which samples it consumed and their credit, and `seed_bits` counts only those. Sources are assigned independence classes in the manifest (for example `RDRAND` and `RDSEED` of one CPU share a class). A class contributes at most the largest per-source credit among its members, never their sum. `credited_healthy = 1` requires every credited source to be still healthy at release; a later failure forces a reseed from the remaining healthy sources.
- **Restore generation and release transaction**: `gen_match` compares the DRBG's recorded 128-bit restore generation with the live one, a clone-unique random identifier the VMM rewrites on every warm reset or snapshot restore (`D4g`, the VMGenID model). A release reads the generation, generates, re-reads the generation, and delivers only if both reads match, holding the DRBG state lock from generation through copy-out so no two releases ever start from the same DRBG state; on any change it discards the output and all queued results and reseeds from fresh source output. On every profile, with or without `D4g`, every delivery path (syscall, IPC and PAL) re-checks the generation and the credited sources' health at its final copy-out, and that check and the copy-out commit form one critical section with the kernel latch's writer and with reseed accounting: a health failure either precedes the check, aborting the release, or follows the commit, and two workers can never both spend the last allowed reseed.
- **Clone safety needs a resume barrier**: a snapshot taken between the second read and delivery would still deliver the same bytes in both clones. No clone-safety claim is made for snapshots or warm resets unless all of the following hold; cold boots rely on fresh entropy sources alone (Section 1.2):
  - `D4g`'s resume barrier: on restore, the VMM raises the generation change and the kernel invalidates all prepared output before any guest thread runs.
  - The generation is read atomically (a 128-bit read under the page's seqlock).
  - After a restore, every virtualized source counts as possibly replayed, including emulated CPU instructions and a virtual TPM with restored state. The DRBG reseeds from a qualified post-restore channel that the VMM fills with fresh host entropy independent of guest snapshot state, delivered with the generation change, and mixes the 128-bit generation in as a clone-unique input. That channel is source `9 RESTORE-SEED`: one use per generation, credited only on platforms qualified for `D4g`'s authenticated handoff and uncredited elsewhere. Until `D4g` lands, release after a generation change stays disabled (`gen_match = 0` fails Root 17).

  The generation separates domains; it is never credited as entropy. Consumers that need clone uniqueness bind it into their own state.
- **Service**: `RngCap` `READ n` (`1 <= n <= 65,536` per request, per-domain quota); the DRBG runs inside `entropyd` on `T2`/`T3-HW` and inside the kernel on `T1-Enc`/`T1-TLS`.

<a id="54-watchdog--power-broker-os_power"></a>
### 5.4 Watchdog & Power Broker (`os.power`)

- **Hardware watchdogs** (kernel-resident register access): SBSA Generic Watchdog, SP805, BCM2835 PM watchdog, and the PCI i6300ESB on x86-64 virtual machines (adapter in `os.hal_pci`); timeout `WDT_TIMEOUT_MS` (default 30 s, clamped to the hardware maximum), petted at least every `WDT_PET_MS` (default 10 s) while Root 19 holds.
- **Driver rows**: driver-role domains' watchdog rows are non-critical with action `RESTART-DOMAIN` (validator `V11`), and every critical client answers heartbeats from a path that never waits on a driver (for example `inputd` never blocks its heartbeat on `usb_drv`). A quarantined or failing device can therefore never stop pets or reset the system.
- **Client liveness (challenge-response)**: each period the kernel sends every manifest client a fresh challenge with a send deadline. A newly spawned generation is in grace until its first deadline (spawn time plus one period plus the row's grace): Root 18 reads `last_hb_ms = spawn_ms` as live only inside that window, and only a recorded answer for the current generation extends liveness beyond it, so a client that never answers misses its first deadline. A critical client gets that grace once per boot: a restarted critical client counts as missed in Root 19 until it answers, so repeated restarts can never keep the watchdog petted. The critical-client set is fixed from the manifest before the first client spawns; `os.init` is critical from boot, and during the trial it counts through its progress reports as well as its heartbeats. Every other critical client counts in Root 19 from its first spawn, so the boot design's pre-mount driver closure (`34`, `35`, `37`, `40`) need not contain it, and `wdt-trial-confirm` is refused until every critical client has spawned and answered. A phase-2 format runs in bounded steps, each followed by an `os.init` progress report, and needs a qualified writable format target (an NVMe store on `T2`/`T3-HW`) plus the boot design's other phase-2 preconditions (an eligible vendor system slot and a usable boot-control attempt, in its phase-2 rules); a board without one (a read-only `T1` board, or one whose only data controller is read-only) is never offered the boot design's provisioning or reset ceremony. Storm quarantine masks interrupt floods so heartbeat paths keep a scheduling budget; starvation beyond that is an availability residual. A heartbeat counts only if it echoes the current challenge of the client's live generation before the deadline. At most one challenge is outstanding per client generation, so queued, duplicated or old-generation heartbeats never count. Root 18 judges liveness on the kernel-stamped time of the last valid reply. A miss runs the client's action (`1 RESTART-DOMAIN`, `2 SYSTEM-RESET`). A critical client also counts in Root 19, so the hardware resets the system unless the restarted client answers within one hardware timeout. This proves liveness, not progress. Drivers additionally report a progress counter that must advance while work is outstanding, and the driver watchdog treats a stalled counter as a miss.
- **No zombie petting (Root 19, `H18`)**: pets need every critical client alive, the kernel tick advancing, no pending transition, no quarantine of the watchdog/power broker itself or kernel-global failure, and either `powerd` alive or, during a trial, trial progress. Device-group quarantine never stops pets, so one faulting device cannot force a system reset.
- **Trial on every boot** (boot/package design, its SPINE-9):
  - `BOOT-STAGE1` calls `wdt-arm(timeout_ms)` on every system boot, so every boot starts with `trial_pending = 1`. On a phase-2 (format) boot the format runs after `os.init` has started the storage and TPM drivers, and `os.init`'s progress reports drive petting while the trial deadline covers the format budget (the boot design's rule, `D7`). Stage 1 passes the arming and format budgets as `BootHandoff`'s `arming-budget-ms` and `format-budget-ms`, valued from the signed board map; a format budget longer than one hardware arming is valid when the arming and the software trial deadline each pass. `wdt-arm` fails `ERR_ARG` above the hardware maximum; longer deadlines are enforced in software, with the hardware timeout as backstop.
  - `trial_progress = 1` only while `os.init`'s progress reports are fresh and `now_ms < handoff_ms + trial_deadline_ms`, with `handoff_ms` recorded by the kernel at entry. The hardware timeout armed by Stage 1 remains the backstop until the boot health token hands petting to the runtime rule.
  - `wdt-trial-confirm` is accepted only after the kernel's health token (plus the boot design's `C2` commit for a `PENDING` slot). On restricted boots, which have no runtime boot-control write path (`T0`, `T1` and profiles on read-only media) and so no trial in the boot design, Stage 1 still arms the watchdog and the health token alone confirms. It clears `trial_pending`, after which the default rule applies, so a forged `GOOD` bit cannot skip the deadline.
- **Power transitions** (`REBOOT`, `POWEROFF`; CPU hotplug is kernel-internal and not a broker request):
  1. **Preflight** (fallible, no side effect): validate the request and its consent cap; a rejection is `DevErrClean`.
  2. **Reserve, burn and latch atomically**, with no MMIO inside and no lock held across a wait (the desktop design's receipt-burn contract, `P8`):
     - prepare under `PowerResLock`, then `PetLock` (rank 10, Section 4.3): Root 20 against the current `transition_pending = 0`;
     - then take the desktop's kernel leaf `PermitLock`, under which nothing else is acquired, for the final live target, policy and fence check (Root 28 against live generations and target binding), the burn of the `ONESHOT` cap and the non-failing latch of `transition_pending` to the request ID. Every receipt invalidation (lock fence, consumer or minter restart, display epoch change) runs under the same `PermitLock`.

     A request that finds a transition pending gets `DevErrClean` and never pets. The latch also denies every attach, respawn, context-enable and bus-master-enable path until the platform action or a qualified reset; enables already admitted drain under the same transition generation, and every fenced result is held until then. Every periodic pet evaluates Root 19 and writes the watchdog under `PetLock`, so no pet that checked the pre-latch state can land after the latch.
  3. **Final pet**: the latch owner, and only it, pets the watchdog once under `PetLock`, the single post-latch pet (a wrapper rule outside Root 19, which governs periodic pets). A pet counts as confirmed only when the watchdog's readback shows the new expiry. The forced path's software deadline is the budget left since the last confirmed pet minus the board's qualified worst-case fence time (step 5); when that budget is unknown or too small, the kernel takes the qualified platform reset at once. The burn stays in force either way.
  4. **Quiesce** with no HW-HAL lock held: AlienFS `fs-quiesce` (`D2`), then networking `net-quiesce(ifc)` per interface (networking Section 7.5).
  5. **Devices**:
     - Move every isolation group `RUNNING -> DRAINING`, the same admission latch submissions observe, so no new reservation starts. A group already `QUARANTINING` stays with its teardown owner, and power waits for that teardown.
     - Wait, holding no lock, until each group's earlier reservations complete or time out. Then move each group `DRAINING -> QUARANTINING` with cause `planned`, by the same compare-and-swap a fault detector uses, so every group has exactly one fence owner, its teardown worker (Section 7.7). Whoever wins the swap owns the fence; a later fault only records its cause. For cause `planned` the worker first revokes the driver's MMIO mappings with a TLB shootdown and stops the driver domain, so no Ring-3 producer remains; the shootdown completes only after every CPU that ran the driver acknowledged it, and the acknowledging IPI handler first issues a store fence (`SFENCE` for write-combining BAR mappings, `DSB` on Arm64), so that CPU's earlier BAR stores are posted before the acknowledgment. It then issues a non-posted configuration read to each function, which the platform qualification orders after those writes, so the driver's earlier posted writes have reached it, then performs the class's normal shutdown (NVMe `CC.SHN = 01b`, xHCI halt, flash idle), then the rest of its fence. Power waits for every group's fenced result, and on the forced path takes the qualified platform reset when one does not arrive in time.
     - Each worker's fence (Section 7.7 step 2), holding no rank-10 lock across device waits (Section 4.3), revokes the driver's MMIO mappings with a TLB shootdown and stops the driver domain, so no doorbell can be rung afterwards; clears bus mastering on every function; and sets every IOMMU context or stream table entry to abort with completed invalidations (NVMe normal shutdown first waits for `CSTS.SHST = 10b`). IOMMUs stay enabled and blocking, never disabled or in bypass.
     - Teardowns of quarantined groups proceed concurrently.
  - **Kernel-internal reset** (boot design SPINE-9(q)): `kernel-reset(reason)` serves the boot design's post-`C2` reboot and `ACT-FAIL-SYSTEM`. It needs no consent cap and no receipt: the kernel latches `transition_pending` under `PowerResLock` and `PetLock` and runs the forced path of step 6 (`caller_dom = 1`). Until it exists, the kernel stops petting and lets the qualified watchdog reset the board.
  6. **Commit (Root 21)**: all three quiesce flags, or the kernel's own deadline path (`caller_dom = 1`, deadline passed, `force = 1`). The forced path still performs step 5's bus-master and IOMMU fence (bounded, no device-completion waits) before step 7, and never releases or reuses DMA-reachable memory. If the IOMMU fence itself cannot be acknowledged, the kernel uses a platform reset qualified to stop DMA, or halts without returning memory to use.
     - DMA-capable drivers are enabled only on platforms where every reset source that can fire while DMA is enabled (watchdog, panic, triple fault, PSCI, ACPI and fallback resets) is a platform reset qualified to stop and drain all DMA, resetting every bus master with Bus-Master-Enable clear before memory is reused.
     - This qualification is the signed platform constant `DMA_RESET_QUALIFIED` (Appendix B.1): `V3` refuses DMA rows without it, the boot audit records it, and the kernel checks it, against the board map's discovered reset paths, at the first bus-master or DMA enable of every group and every kernel loan or ring mapping (a NIC's kernel mapping-authority row included), and at every re-enable. Elsewhere DMA grants are refused. Translation left enabled across a reset is not sufficient, because a live context may still map pinned pages and a translated write may still be in flight. Pins prevent reuse only within one boot.
     - Board qualification also records that every platform reset path, watchdog and warm resets included, runs through Stage 1 before any image runs, architecturally resets every secondary CPU before it runs again (INIT/SIPI, PSCI `CPU_ON`), and resets the TPM (`_TPM_Init`, then `TPM2_Startup(CLEAR)`), and that the platform implements TCG Platform Reset Attack Mitigation with the `MemoryOverwriteRequest` locked by Stage 1, as the boot design requires for its RAM scrub.
  7. **Platform action**: PSCI `SYSTEM_RESET`/`SYSTEM_OFF` on Arm64; on x86-64 the FADT `RESET_REG`, then `0xCF9`, then a triple fault; power-off through `SLEEP_CONTROL_REG` (hardware-reduced ACPI) or `PM1a_CNT`/`PM1b_CNT` with the manifest's `ACPI_S5_SLP_TYPA/B`, else the AlienOS VMM shutdown port. If every action returns, the system stays quiesced and the stopped pets let the watchdog reset it. Without a hardware watchdog, the kernel retries the actions a bounded number of times and then halts every CPU with interrupts disabled. A consented `POWEROFF` therefore authorizes "power off, or reset if power-off fails", and the consent prompt says so.
- **Power-fail warning** (brown-out interrupt): a best-effort admission latch. A new write or erase that is not yet issued (Root 23) is refused as `DevErrClean`; one already issued ends as issued, and commands in flight complete or end as issued (Section 6.5 rule 8).

<a id="55-root-of-trust-devices--boot-stage1-os_hal_tpm-os_hal_otp"></a>
### 5.5 Root-of-Trust Devices & `BOOT-STAGE1` (`os.hal_tpm`, `os.hal_otp`)

- **TPM 2.0 transport**: raw command/response transport at locality 0 with locality request and grant, the TCG timeouts `TIMEOUT_A..D` (750 ms, 2,000 ms, 200 ms, 30 ms) and command-duration bounds, as two separate state machines:
  - TIS (FIFO): `TPM_STS` `commandReady`, `burstCount`, `stsValid`, `dataAvail` and `Expect`.
  - CRB: `CRB_CTRL_REQ` `cmdReady`/`goIdle`, `CRB_CTRL_STS`, `CRB_CTRL_START`, and the command and response buffers named by `CRB_CTRL_CMD_ADDR`/`SIZE` and `CRB_CTRL_RSP_ADDR`/`SIZE`. The buffers are used only when they lie inside the granted MMIO window and inside the board map's pinned CRB extents, which Stage 1 validates before its first TPM command and pins for the boot.
  - On `T2`/`T3-HW` the transport runs in the Ring-3 `tpm_drv` (`dom=37`, MMIO only, no DMA). The transport claims availability only. Integrity covers the responses the keystore verifies with its own session keys; confidentiality covers only responses whose obfuscation key includes a secret authValue (boot/package design). Any unauthenticated outcome, every TPM error code included, is indeterminate for the keystore. A transport timeout is `DevErrIndeterminate`; retry, lock and halt policy belongs to the boot design's caller. Per its per-command table, protected NV reads use bound HMAC sessions and policy-authorized writes, increments and locks use `B_idx` and exact-command `cpHashA`, while `GetRandom` and the other transport commands carry no such binding, and Stage 1 reads back `TPM_PT_STARTUP_CLEAR.phEnable = 0` before every hand-off, halting otherwise; there is no "protected hierarchy" alternative. The boot design's v1 uses neither OTP anchor slots nor the UDS transaction, which HAL still offers for later consumers.
- **OTP counters**: thermometer-coded fuses with ids `1 SVN`, `2 RECOVERY-SVN`, `3 TRUST-EPOCH`, `4 WIPE-EPOCH`, `5 OWNER-SVN` (reserved, unused by the boot design in v1); `otp-counter-read(id)`, `otp-counter-capacity(id)` (fused width) and `otp-counter-advance(id, value)` admitted by Root 26 (`ERR_LIMIT` above capacity, `ERR_ARG` below the current value), which burns, verifies and returns the stored value. Fuses never unburn, so an interrupted burn reads back `old <= value <= new`. `DevOk` means acknowledged. A cut can still leave exactly `new`, which a later boot reads as burned; a weak bit still unstable after the bounded verify retries is `DevErrIndeterminate`.
- **OTP anchor slots**: `otp-slot-count`, `otp-slot-read(i)` and `otp-slot-burn(i, bytes)` expose write-once, fixed-size multi-byte fuse rows for the keystore's hardware anchors. They are offered only on boards with an OTP program lock: without one, a compromised non-vendor kernel could burn a well-formed higher row and take over the anchor, so those boards expose counters only.
  - Rows have a canonical HAL format: `payload || u16 zeros(payload)` (Appendix B.5). An unburned row reads all zero; a burn only sets bits, so an interrupted burn raises the payload's zero count while it can only lower the stored count, and no strict monotone tear verifies as a different row.
  - Only fresh (all-zero) rows are burned, in increasing index order; a partly burned row is skipped, never retried. A burn verifies and returns `DevOk` only on an exact readback. A cut can leave exactly the intended row valid, which counts as burned.
  - The active anchor is the highest-index verifying row, and each row embeds a strictly increasing epoch. An interrupted burn leaves a non-verifying row, so selection falls back to the previous valid row. In v1 the boot design never rotates OTP anchors (OTP-only boards keep Stage 1's embedded epoch-1 anchor set), so `TRUST-EPOCH` never moves on OTP and no counter gap arises. In v1 SVN floors move only through provisioning tooling, never through a booted kernel, and Stage 1 sets the program lock before every hand-off, vendor boots included; `ERR_LIMIT` or `ERR_RO` from a tooling step means that floor step is not taken, and readback decides (`D7`).
  - A board's slot count is its anchor budget.
- **OTP program lock**: `otp-program-lock(bank)` sets the SoC's fuse write lock until reset, for one bank where the SoC has per-bank locks and globally otherwise. `BOOT-STAGE1` sets it before every hand-off, vendor boots included. Boards without a lock report `ERR_NOSYS`, and the board map records that residual. Where only a global lock exists, the board map marks the owner-scoped counter unavailable after the lock. The boot design adopts the same rule: no anchor slots without a program lock, while counter burning on lockless boards stays a denial-of-service residual (`D7`).
- **UDS (DICE)**: a Stage-1-only transaction. `otp-uds-read-once` exists only in `BOOT-STAGE1` builds and only before the lock. It copies the 32-byte unique device secret into a caller buffer, which the caller derives from and then zeroizes. `otp-uds-lock` sets the SoC's sticky read lock until reset, which also disables any hardware KDF keyed by the UDS. On boards with a UDS, Stage 1 verifies the lock before any hand-off, and an unlocked hand-off is a boot failure; boards without one (for example TPM-only boards) report `ERR_NOSYS` and the rule does not apply. Reads after the lock fail `ERR_RO`; where the silicon has no sticky lock the capability is absent (`ERR_NOSYS`); runtime kernels never link `otp-uds-read-once`.
- **`BOOT-STAGE1`**: a freestanding subset (Section 3.1) for the immutable pre-kernel stage: OTP read, slots, program lock and UDS lock, `wdt-arm`, and the TPM transport. It has no flash write path. Stage 1 writes boot control through the board's qualified pre-boot storage service; a board without one boots in the boot design's restricted mode, with trial boot unavailable (`D7`). Runtime adapters live in `os.hal_rot_drv`. Every Stage-1 timeout returns `DevErrIndeterminate` once and is never retried indefinitely, so Stage 1 can fail closed to "no device keys this boot". The runtime `tpm_drv` uses the same transport transducers.
- **TPM transport buffer retirement** (`BOOT-STAGE1`, boot design SPINE-9(n)): `tpm-retire-buffers()` runs after every command or response that carries a secret in the clear and as Stage 1's last TPM action before the entry stub or any halt. On CRB it zero-fills the whole command and response buffers, sized from the CRB control registers and including firmware-reserved RAM a firmware TPM uses, and reads the zeros back; on TIS it drains the FIFO until `dataAvail` is clear with `stsValid` set, then completes the board profile's qualified benign replacement transcript (for example a `GetCapability`, or the `NV_ReadPublic` of the largest public area, since a single `GetRandom` may be capped at the digest size) whose response is at least as long as the longest secret-bearing response including its authorization area, so a response retry returns only benign bytes (boot design Section 6.2). A TIS interface without a feasible transcript gets no runtime `tpm_drv` grant. CRB and TIS are qualified separately, against the actual runtime MMIO grant, including response retry, locality changes and a short response after a longer secret-bearing one. The secret-bearing exchanges are the boot design's list (`Unseal`, the wipe-salt `NV_Read`/`NV_Write`, `NV_DefineSpace` authValues, `GetRandom` of secrets, `Create`, `HierarchyChangeAuth`).
- **Stage-1 scrub-and-enter leaf** (`BOOT-STAGE1` only, boot design SPINE-9(m)): `stage1-scrub-and-enter(allowlist, entry)` is the final, non-returning entry stub. It runs after all fallible work, on the boot CPU with interrupts masked and on its own zero-initialized stack page, and allocates nothing. It zero-fills every writable byte of the Stage-1 image and working arena (data, BSS, TLS and runtime statics, heap, every stack including exception stacks, crypto scratch) and, before a non-vendor hand-off and before every hand-off on a boot that ran the boot design's reset phase 1 or phase 2 (vendor hand-offs included), every conventional-RAM page outside the physical allowlist (read-only text and rodata, its stack page and its page and descriptor tables, the loaded `PT_LOAD` destinations, the carrier structures of Section 7.1 with their memory maps and module lists or the DTB, the ACPI tables, the handed-over buffers, the `BootHandoff` record and the secret page, all built in zero-filled pages with firmware tables copied in). It then clears all architectural register state except what the Section 7.1 entry protocol defines: general-purpose, vector and floating-point registers, every enabled `XSAVE` component (x86-64), and the SVE `Z`/`P`/`FFR` registers and SME state where implemented (AArch64). Then it enters the image. Secondary cores are never started by Stage 1. It needs the `D4a`/`D4d` freestanding intrinsics, lives in `lib/os/hal_stage1.aln` (track `ahal-8`) and is part of the `BOOT-STAGE1` closure.
- **Boot-slot reader** (`T0`/`T1`, boot design SPINE-9(o)): `boot-slot-read(slot, off, len)` is a read-only, in-kernel leaf in `lib/os/hal_flash.aln` that reads the boot design's slot records from raw flash at board-map-fixed locations, arbitrated with the other raw-flash reads (one bus owner, under that device's lock). `T0`/`T1` boards without it are not v1 profiles.
- **Not provided in v1**: an RPMB transport (no eMMC or UFS driver) and secure-world services; recorded as a `D7` gap.

<a id="56-sensors-privacy-indicators--capture-permits-os_hal_sensor"></a>
### 5.6 Sensors, Privacy Indicators & Capture Permits (`os.hal_sensor`)

- **Interface (`SensorOps`)** for the media broker (`dom=16`): `sensor-power(on/off, cmd_id)` with a monotonic `cmd_id`, whose acknowledgment echoes `(boot_id, attachment, sess_id, cmd_id, prior power_epoch, resulting power_epoch, state)` and is accepted once, only for the outstanding command (`power_epoch` starts at `1` at boot); `led-class` (`0 NONE`, `1 SOFTWARE`, `2 HARDWIRED`), `led-set` and `led-state` readback, and a dead-man switch: the kernel powers the sensor off when the controlling channel from `dom=16` dies.
- **Capture permits (`AOSCP1`, Appendix B.4)**: one read-only kernel page per sensor, written only by the kernel under a seqlock with the `TimePage` reader rules. Fields, in order: `boot_id`, `sensor`, `sess_id`, `sess_epoch`, `power_epoch`, `display_epoch`, `expires_ms`.
  - `power_epoch` is kernel-owned and advances on every sensor power-off (dead-man, expiry and fault included).
  - The desktop design renews `expires_ms` only from a strictly newer presentation report of the live display, and revokes synchronously by writing `expires_ms = 0`.
  - The sensor driver checks the permit at power-on and before every capture; a failed or stale read counts as expired.
  - **Capture-admission cut**: the driver checks the permit at the point after which a capture is irrevocable, serialized with revocation (including commands already queued to the device), with expiry enforced by the device clock or a hardware interlock. A capture admitted before a revocation may complete and is then discarded.
  - A driver that cannot provide this cut is delivery-only. The signed sensor row's `capture_cut_qualified` bit (Appendix B.1) says which, so the indicator path never presents a delivery-only driver as covered.
  - **Indicator interlock** (desktop `P6`): a physical capture claim needs admission only while a qualified indicator is actually visible, either an LED or annunciator, or a scanout latch the HAL certifies at the cut; a permit plus a takeover capability alone is delivery-only. The row's `indicator_takeover_qualified` bit marks an annunciator, or an emergency frame latchable without a live scanout driver.
  - Frame delivery to `dom=16` is a kernel transition that evaluates Root 27 under `PermitLock`, the same kernel leaf under which the desktop design and the kernel update or revoke every `AOSCP1` permit (Section 4.3), so a revocation linearizes strictly before or after each delivery.
  - The driver powers the sensor off by itself at expiry, and wherever the kernel controls the power rail (GPIO or regulator) the kernel also forces it off at `expires_ms`.
  - The kernel enforces `sess_epoch` and `display_epoch` by rewriting `expires_ms = 0` in the same transition that changes them.
- **Rule (Root 27, `H26`)**: a sensor may be powered and capture only while all of the following hold:
  - its channel is alive;
  - its privacy indicator is guaranteed: a hard-wired LED, a software LED whose readback shows it lit, or, without an LED, the display's on-screen indicator confirmed by `dom=14`;
  - its permit names this sensor and the session it serves, is from the live boot and power cycle, and is unexpired against `now_ms`.

  Root 27 samples state at each check. A hardware or software LED stays lit until the off acknowledgment (a normative wrapper rule).
- **What v1 claims**: unconditionally, only for the synthetic source, plus kernel-observed delivery revocation. A display can go dark before the kernel observes its failure, and an admitted capture can finish after revocation. So a physical sensor counts as covered only with a hardware cut that binds actual indicator visibility to capture admission, with a stated in-flight exposure (`capture_cut_qualified`); otherwise it is advertised as delivery-only.
- **Autonomous power-off notice**: for every power-off the kernel or driver performs on its own (dead-man, permit expiry, fault, kernel rail-off), one kernel transition advances `power_epoch`, supersedes the outstanding command, invalidates the permit and disables delivery. A driver's raw report is `power-off-observed{boot_id, attachment, sess_id, prior_power_epoch, cause, observed_off_us}`, an input to this one kernel transition; no consumer mutates state on it. In the same transition the kernel sends `PowerLost{boot_id, attachment, sess_id, prior power_epoch, resulting power_epoch, cause, observed_off_us}` to `dom=16`, once per epoch change, as that transition's notification only. Causes are `1` dead-man, `2` permit expired, `3` fault and `4` kernel rail. A `PowerLost` never matches a command acknowledgment.
- **Sensor lane reliability**: power acknowledgments and `power-off-observed` travel in a tagged envelope `{sensor, boot_id, attachment, producer_incarnation, lane_seq, body}`, and the driver retransmits every unacknowledged lane record, the final one included, every 20 ms from the kernel's cumulative acknowledgment point. The kernel may send `power-resync{sensor, boot_id, attachment, resync_gen, cmd_frontier}`, answered out of band by `power-state{sensor, boot_id, attachment, producer_incarnation, resync_gen, covers_lane_seq, cmd_frontier, power_epoch, state}` taken after a command barrier, and accepted only with matching identity and a `cmd_frontier` at least the requested one: every command up to `cmd_frontier` completed or was cancelled at the device cut, and any uncertain command makes `state` unknown. A `power-state` reporting off never records off by itself; the kernel then sends a fresh off command.
- **Speaker flush** (audio output, desktop quarantine), a single-command protocol outside the sensor envelope: at quarantine election the kernel issues `speaker-flush{boot_id, speaker_incarnation, speaker_gen, cmd_id}` with the target endpoint's incarnation and the post-bump generation. The certified speaker endpoint answers on its kernel-held channel with `{boot_id, speaker_incarnation, speaker_gen, cmd_id, state}`, where `FLUSHED` attests that every older-generation submission retired and the device was flushed or muted, and the other states are `FAILED` and `UNKNOWN`. A backend qualified for this keeps at most one 20 ms period of audio in flight, granted by credits; every other backend always answers `UNKNOWN`. A speaker row's `output_confined_qualified` bit certifies the exact endpoint, confined DMA, no onward payload channel and scrubbing before reuse.
- v1 ships a synthetic sensor source and a synthetic speaker implementing these interfaces; real camera, microphone and audio drivers are later work.

---

## 6. Embedded HAL, Raw Flash & the `FsBackend` Contract

### 6.1 Bus Drivers & DMA Without an IOMMU

- **UART**: PL011 and MMIO 16550 (port-I/O 16550 needs `D4a`); polled in `T0`, interrupt-driven FIFOs in `T1`.
- **SPI**: PL022, DesignWare APB SSI, BCM2835 SPI0, with explicit chip-select control so the flash layer knows when a command frame completed. **I2C**: DesignWare and BCM2835 BSC with bounded clock stretching. **GPIO**: PL061 and BCM2835 GPIO, pins granted individually.
- **Interrupt controllers**: GICv3 boards run `T1` drivers interrupt-driven; boards with other controllers (for example GICv2) run them polled.
- **DMA engines without an IOMMU**: only the kernel programs them, and every descriptor passes the wrapper check `os-dev-dma-desc-ok` (source and destination inside kernel-owned bounce buffers or a board-descriptor FIFO address, bounded length, no overlap with page tables or kernel text) before the controller starts. Applications never receive a `DMA` cap on such platforms.
- **Non-coherent DMA**: bounce buffers are cache-line aligned and exclusive (no other data shares their lines), cleaned before device reads and invalidated both before and after device writes by virtual address with `dsb` (`D4a`), as Section 7.3 states for every embedded DMA path.

### 6.2 Raw Flash in v1: No AlienFS Store

Raw NOR and NAND neither erase atomically nor reveal whether an all-`0xFF` region received an interrupted program, so a writable raw-flash store needs a crash-safe journal and AlienFS ratification of its erase evidence. HW-HAL v1 therefore mounts **no AlienFS store on raw flash**:

- Raw flash serves only reads: `BOOT-STAGE1`, the boot design's boot-slot reader (Section 5.5) and the kernel loader's reads of signed images, all of which authenticate what they read. HAL v1 issues no raw-flash program, erase or non-volatile register write (`WRSR`, `WRCR`, persistent set-feature); read disturb and retention loss remain media effects that those authenticators and ECC detect.
- A raw-flash `ALIENFS-STORE` partition row is admitted only as an unmounted reservation for the companion design (`V7`); `open-ro` and every other `FsBackend` call on raw flash fail `ERR_RO`. `T0` and `T1` boards therefore have no AlienFS store in v1, and state AlienFS would persist falls back to the policies of Sections 5.2 and 5.5.
- The writable protocol is a separate companion design, the [AlienOS HW-HAL Flash Journal design](alien-os-hw-hal-flash-journal-design.md) (track `ahal-2b-ej`, distinct from landed v1 read-only `ahal-2b`), proposed under its own model-checked proof gate and AlienFS ratification (`D2`). It specifies the `AOSEJ2` journal, its mount, recovery and provisioning rules, bad-block management, the promotion witness and the read-only classification query `is-range-erased-looking` (`D2` item o, which AlienFS has accepted), and consumes Roots 22 to 25 of Appendix D and the `HAL-RESERVED` journal geometry that `AOSH1` already signs.

<a id="63-spi-nor-os_hal_spinor"></a>
### 6.3 SPI-NOR (`os.hal_spinor`)

- **Supported-part table**: keyed by JEDEC manufacturer and device ID. It gives density, address mode, erase types, program page size, maximum program and erase times, reset sequence, status and error-flag registers, the program/erase suspend and abort behavior, the partial-page program limit, the factory unique-ID command, and the qualification flags `reprog_ok`, `erase_no_rev`, `erase_monotone` (an interrupted erase never clears a bit) and `unlimited_partial_program`, which the companion flash-journal design requires for writable mounts. Parts without an entry are refused.
- **Discovery**: JEDEC ID (`0x9F`), the SFDP Basic Flash Parameter Table (density, erase types, page size, address bytes) and, for 4-byte addressing, the 4-Byte Address Instruction Table; dedicated 4-byte opcodes are used only when that table (or the part entry) declares them, never the stateful `EN4B` mode. The address mode is established from reset or the qualified hand-off state, never assumed: a part whose current mode cannot be determined is reset to its default or refused. A part above 16 MiB without declared 4-byte opcodes is refused, never driven with 3-byte commands.
- **Geometry**: `erase-block-size = 4096`, `prog-unit = 1`, `ppage` from the part (typically 256).
- **Commands**: reads (`READ`/fast read) with the part's address mode; status polling on `WIP`. The program and erase sequences (`WREN`, `WEL` check, opcode, `WIP` completion) are implemented in the transducers but issued only under the companion flash-journal design.
- **Protection**: block-protect bits are configured at provisioning and never changed at runtime.

<a id="64-spi-nand--bad-blocks-os_hal_spinand"></a>
### 6.4 SPI-NAND & Bad Blocks (`os.hal_spinand`)

- **Commands**: page read to cache, then read from cache; get feature for protection, configuration and status (`OIP`, ECC status), and set feature only for volatile configuration (enabling on-die ECC for the session); no persistent or OTP feature write is issued. Program and erase sequences (`WREN`, program load and execute, block erase, `E_FAIL`/`P_FAIL`) exist in the transducers but are issued only under the companion flash-journal design. Part-specific layouts (spare bytes, ECC status encoding, factory bad-block marker pages and bytes, cache addressing) come from the supported-part table.
- **Geometry**: `prog-unit` = page size (2 KiB or 4 KiB, within the AlienFS bound `<= min(erase_blk, max_rec_payload / 2)`), `erase-block-size` = block size; the minimum AlienFS partition is `16 * erase_blk` plus four metadata blocks.
- **Reads**: an uncorrectable page is a read failure (`ERR_DEV_FAULT`, never a mutation).
- **Bad blocks**: v1 reads only board-map-fixed locations (boot slots, signed images), which the board map places in blocks qualified good at manufacture; factory-marker interpretation, grown-bad management and remapping belong to the companion flash-journal design.
- Correctable-error counts are reported per block; read-disturb scrubbing is later work.

### 6.5 `FsBackend` Contract & Mount Protocol

Every writable backend in v1 must pass its `FsBackend` legs before it is enabled: NVMe in the drivers suite (`ahal-6`), and the RAM test backend (in `lib/os/hal_sim_flash.aln`, `ahal-2b`) in `tests/os/run_alienhal_flash_test.aln`. Raw flash offers no `FsBackend` (Section 6.2), and VirtIO-Blk is unsupported in v1 (no module or track), pending a qualification of its flush and per-write guarantees:

1. Geometry (`erase-block-size`, `prog-unit`, `usable-bytes`) is constant, power-of-two where AlienFS requires it, and matches the partition.
2. No unit of the AlienFS partition is written except under AlienFS's erase evidence for it (Section 7.4); the backend-internal `0x00` and erased-pattern passes of a `TWO-PHASE` erase are the one exception. The partition's signed evidence class selects the runtime mode exactly: a partition signed `ATOMIC-UNIT-WRITE` on a controller that does not qualify it is refused writable mode, never silently downgraded. `is-range-blank` on NVMe reads the range back and reports `true` only for an all-erased-pattern (`0xFF`) readback with no command in flight to it on the current attachment; v1 issues no Deallocate.
3. The AlienFS erase-evidence invariant holds at every write and flush boundary, with arbitrary reordering between flushes.
4. `not-issued` only under Root 23; a failed write is never retried in place.
5. `flush` covers every write the backend accepted before it, a per-namespace sequence frontier that includes writes accepted but not yet posted. On NVMe it waits for each covered write to complete on whatever queue it took, since `FLUSH` covers only writes completed before its submission; if any covered write ended `DevErrIndeterminate`, the flush fails as `DevErrIndeterminate` even when it issued nothing itself; a covered write that ended `DevErrClean` was never issued and does not affect it. If the attachment generation ends first, every covered write still pending and the flush complete as `DevErrIndeterminate`, never waiting on, or completing against, a replacement namespace. It waits for its covered writes before acquiring any queue barrier, and takes a barrier only to post `FLUSH`, never holding a lock a covered write needs. It then submits `FLUSH` when a volatile write cache exists and waits for its completion; with no volatile cache it is command-free once the covered writes are complete. For Root 23, a non-empty flush is projected as a mutation (operation `2`) with its own milestones.
6. Uncorrectable reads return `ErrEccFault` at the `FsBackend` boundary, which the adapter converts to `DevErrClean` with `ERR_DEV_FAULT` and the ECC class in `diag` (Section 4.2); correctable reads succeed and are counted.
7. `write-key-block(ab, bytes)` writes erase block `2 + ab` from offset `0`; AlienFS erases the block first.
8. An operation is issued as soon as any of these has happened (an OR of positive milestones): a mutating command frame sent (read-only preflight frames excluded), or delivery to an untrusted driver such as `blk_drv`. Before that it is `not-issued`, and a power-fail warning refuses it as such; once issued it stays issued (Root 23 is sticky). Flushes follow the same rule. A command-free operation (an empty flush) returns `DevOk` without consulting Root 23. The parent AlienFS commitment is AlienFS's to classify (v42 Stage 3/4 and `FsCommittedRepairPending`; `D2` item a).
9. Reads after a completed write return the written bytes; overwritable media declare `TWO-PHASE` or `ATOMIC-UNIT-WRITE` evidence (Section 7.4).
10. **Mount protocol**:
    - `open-ro(token)` takes an exclusive media token, binding the device instance (`media_id`) and the partition. The token is held through any writable mount until unmount, so the medium cannot be replaced under AlienFS. `open-ro` performs zero media writes.
    - AlienFS calls `promote-rw(token)` only after its own read-only replay has decided to write, and never in a zero-write state (Rows 1 and 4, failed `AOSK` authentication) (`D2`). On overwritable media `promote-rw` re-checks the token and the device attachment generation, refusing with `ERR_STALE` and zero writes on any change, and performs no media recovery. Everything about the anchor (its verdict, any reconciliation, and the order of promotion, reconciliation and publication of authority) is AlienFS's and the boot design's protocol (`D2` item f, `D7`); HAL neither inspects nor linearizes it. Raw flash offers no `FsBackend` in v1 (Section 6.2).
    - AlienFS publishes authority only while the attachment generation it promoted under is still live: the backend exposes `attachment-generation()`, and publication re-checks it in the same step that publishes, so a quarantine between the last repair completion and publication makes publication fail and AlienFS mounts again.
    - A writable mount is bound to the attachment generation it was promoted under: any reset, respawn or quarantine of the backing group ends it, and the backend refuses writes with `ERR_STALE`. Requests issued under the ended generation complete only as `DevErrIndeterminate`, never `DevOk`, so AlienFS reconciles them; it keeps the token and runs `open-ro(token)` and `promote-rw(token)` again.
    - A physical wipe is acknowledged only when, for both old key-copy locations captured before the wipe (both `AOSK` mirrors), the exact erase this wipe issued has completed (`erase-completed(token)` for the erase token that erase returned) and `media-retains-erased-data` is false; otherwise the wipe is reported as logical.
    - `open-raw` is a supervisor-only diagnostic read of physical bytes.
11. `media-retains-erased-data(blk)` is true, so AlienFS treats a key-slot wipe as logical only (its Section 1.2 caveat), on every FTL-backed or remapping backend (NVMe, VirtIO-Blk) unless the board qualifies it for physical destruction. Every erase returns an erase token, `(incarnation, sequence)`, where `incarnation` is a 128-bit random value drawn for each backend attachment (so a token never matches across boots or recreated backends, even when `boot_index` repeats) and `sequence` is monotone within it, and `erase-completed(token)` reports whether that exact erase, `TWO-PHASE` or `ATOMIC-UNIT-WRITE` (Section 7.4), completed; a later erase of the same block never satisfies an earlier token. Neither is a physical key-destruction certificate beyond those terms.
12. A backend that claims writability but cannot meet rules 2-5 mounts read-only and its writable mount fails `ERR_KIND` (AlienFS v42 names `ERR_INVAL`, which is not a registry code; alignment requested in `D2`). Raw flash offers no `FsBackend` in v1 and refuses with `ERR_RO`.

---

## 7. Real-Metal Platform & Ring-3 Drivers

### 7.1 Boot Handoff, Early DMA Protection & Firmware Discovery

- **Handoff**: x86-64 PVH (AlienOS VMMs and others) and Multiboot2 (hardware), with the RSDP from `hvm_start_info.rsdp_paddr` or the Multiboot2 ACPI tags; AArch64 Linux `Image` protocol of the freestanding boot track (`D4d`) with the DTB address in `x0`. Stage 1 passes the boot design's `BootHandoff` record as the first boot module (PVH `modlist[0]`, or a Multiboot2 module tag) or, on AArch64, as the `/chosen` property `alienos,boot-handoff`; the record is at most 262,144 B, and each carrier is qualified for that size. The secret page travels separately, as a second boot module or the `/chosen` property `alienos,boot-secrets`, which holds only its physical address and length (in a reserved-memory region), never the secrets inline.
- **Early DMA protection** (before any enumeration or driver). Protection starts when step 2 enables translation. Each supported platform qualifies one of two contracts with the boot design: a pre-entry DMA stop (no device can write the RAM Stage 1 verified, before the kernel gets control), or continuous inherited protection (validated as below, including requester aliases, peer-to-peer routes and translation caches). Without either, DMA before step 2 is the stated residual of Section 1.2. The contract also covers confidentiality: Stage 1 stays DMA-integral from its predecessor's authentication through entry, and from before its first secret-bearing exchange until the kernel has imported the secret page and the entry stub has scrubbed, no device may read or write any secret-bearing range (the Stage-1 image and arena, CRB buffers including firmware-reserved ones, the secret page), aliases included and in-flight reads drained; on the vendor path the kernel zero-fills every page before first mapping it to Ring 3 or a device (boot design SPINE-9(n)). Signed-boot profiles refuse such platforms, and later containment never authenticates RAM exposed earlier. Pre-existing firmware DMA is distinguished from DMA the HAL itself enables, which happens only after step 2 and only per grant.
  1. Discover the IOMMUs (DMAR on x86-64; DT `iommu-map`/`iommus` on Arm64).
  2. Install blocking tables:
     - VT-d: install a root table whose only present context entries are identity mappings of each RMRR range, for exactly the devices that RMRR names, after checking that every range lies in firmware-reserved memory that the kernel never allocates. Enable queued invalidation, set the interrupt-remapping table pointer (`SIRTP`) and issue a global interrupt-entry-cache invalidation polled to completion before enabling interrupt remapping, with compatibility-format interrupts blocked, then issue global context-cache and IOTLB invalidations polled to completion, then enable translation, then disable any firmware protected-memory regions (`PMEN`).
     - An inherited state counts as protection only when the kernel reads translation enabled (`GSTS.TES = 1`), first issues global context-cache and IOTLB invalidations polled to completion (so no stale cached translation survives), and then validates that the inherited tables block every requester and alias, except the RMRR ranges of the requesters those RMRRs name. The DMAR `DMA_CTRL_PLATFORM_OPT_IN_FLAG` alone is not evidence, and the platform contract must cover peer routes and requester aliases.
     - These kernel checks are continuation checks only. They cannot show that a write already past translation, or issued through a cached mapping before the invalidation, did not reach memory. Protection before kernel entry is the platform and Stage-1 contract's to establish: requester and peer-path coverage, the verified RAM excluded from every inherited mapping, and in-flight DMA drained before Stage 1's first secret-bearing TPM exchange on either path (provisioning's `GetRandom` of secrets, or `Unseal`) or its first retained verified payload byte, whichever comes first (`D7`). A platform qualifies continuous inherited protection only with that contract, and Section 5.4's stricter reset qualification still applies.
     - The kernel then builds its own tables with exactly the same allowed set. It switches the root table pointer with translation kept enabled (`SRTP`, then wait for `GSTS.RTPS`), issues global context-cache and IOTLB invalidations polled to completion, and only then disables `PMEN`, waiting for its status bit. Both tables block the same requesters throughout, so there is no window. If the unit was inherited with interrupt remapping and queued invalidation already enabled, the kernel takes them over the same way: it builds a fresh interrupt-remapping table whose only present entries are the kernel's own, switches to it with remapping kept enabled (`SIRTP`, then wait for `GSTS.IRTPS`), keeps the compatibility format blocked, and issues a global interrupt-entry-cache invalidation polled to completion before any device vector is bound.
     - Otherwise the window before step 2 remains the stated residual.
     - SMMUv3, in this order: set `GBPA.ABORT` through the `GBPA.UPDATE` handshake (write with `UPDATE = 1`, poll until it clears); disable an inherited enabled unit (`SMMUEN = 0`, wait for `CR0ACK`), after which `GBPA.ABORT` governs new traffic but recalls nothing issued earlier (the contract above covers that); with the queues disabled, program `CR1` (table and queue cacheability and shareability) and `CR2`, then `CMDQ_BASE`, `EVENTQ_BASE` and their `PROD`/`CONS` indices (zeroed), then set `CMDQEN` and `EVENTQEN` and wait for `CR0ACK`; install a stream table whose entries all abort (`STRTAB_BASE`, `STRTAB_BASE_CFG`; IORT RMR ranges handled like RMRRs, and the v1 DT boards have none); issue `CMD_CFGI_ALL` and `CMD_TLBI_NSNH_ALL` (plus `CMD_TLBI_EL2_ALL` where the unit supports it), then `CMD_SYNC` polled to completion; only then set `SMMUEN` and wait for `CR0ACK`.
     - The 52-bit policy aperture is intersected with the unit's actual address widths (VT-d `MGAW`/`SAGAW`; SMMUv3 `IAS`/`OAS`). Unsupported geometry, or a transition whose protection cannot be shown from entry through hand-off, is refused.
     - From here on every device DMA outside the RMRR ranges is blocked.
  3. During enumeration, clear Bus-Master-Enable on every function firmware left enabled except RMRR-scoped USB controllers awaiting hand-off. Disable ATS, PRI and PASID in every function that implements them. A function behind an unknown or uncovered path is never attached.
  4. Hand off firmware-owned USB controllers (Section 7.5), halt them, reset them and clear their Bus-Master-Enable, with a bounded wait. Then remove their RMRR entries and invalidate (context cache, then IOTLB with completion wait). A controller whose hand-off is not qualified under the platform's contract, or fails, stays unassigned.
  5. Only then attach drivers.
- **ACPI (static tables only)**:
  - Checksums: the RSDP checksum over 20 B and, for revision `>= 2`, the extended checksum over its `Length` field (`>= 36`); every table's checksum is zero over its declared length.
  - Bounds: every length lies inside the mapped region, and every substructure length is at least its header.
  - Tables read: XSDT, MADT, MCFG, DMAR, FADT (revision-dependent fields, `RESET_REG`, `PM1a_CNT_BLK`/`PM1b_CNT_BLK`, `SLEEP_CONTROL_REG`, hardware-reduced flag), HPET, SPCR.
  - MCFG entries, BARs and DT `ranges` are resolved to effective physical ranges and accepted only inside permitted apertures, with duplicate or ambiguous bindings refused.
  - Each generic address structure is accepted only for its named purpose (`RESET_REG`, the PM1 control blocks, `SLEEP_CONTROL_REG`), bound to a board-qualified register address and bit mask, never as general register authority, and only in system memory (naturally aligned, access size matching a register width of 8, 16, 32 or 64 bits) or system I/O (8, 16 or 32 bits), with a non-zero address, a bit offset and width inside the access size, and an address inside a permitted aperture: never RAM, kernel memory, or IOMMU, interrupt-controller or other device registers. Revision-dependent fields are read only when the table's length covers them.
  - No AML is read: S5 sleep types come only from the manifest constants `ACPI_S5_SLP_TYPA/B`; without them ACPI power-off is disabled.
- **DTB**:
  - Layout: a version 17 header; the memory reservation block, structure block and strings block are pairwise disjoint, lie after the header and inside `totalsize`; reservation entries end with a zero entry before the structure block.
  - Tokens: `BEGIN_NODE 1`, `END_NODE 2`, `PROP 3`, `NOP 4`, `END 9`; nesting depth `<= 32`; at most 4,096 properties; NUL-terminated names inside their block.
  - Resolution: `#address-cells`/`#size-cells` (each at most 4), phandles that resolve to an existing node; `reg` and `ranges` translation through the parents; `interrupt-parent` inheritance and phandles; `#interrupt-cells` of the interrupt parent (GICv3 three-cell specifiers: SPI `n` -> INTID `32 + n`, PPI `n` -> `16 + n`); `interrupt-map` for PCI INTx; `compatible`, `/memory`, `/chosen` and `/psci`.
  - Appendix C.3 is a token and interrupt-parent fixture with a GICv3 interrupt parent; it is not a complete board description.

- **MMIO contract** (all device MMIO, ECAM, IOMMU and GIC mappings):
  - Mappings are uncached: `UC` on x86-64, `Device-nGnRE` (`Device-nGnRnE` for ECAM) on AArch64. Write-combining is allowed only for prefetchable BARs a grant explicitly permits.
  - Leaves access registers at their exact width, never split or widened.
  - After a control, mask or reset write that a protocol step relies on, the driver reads back a register of the same function (or bridge) before starting any delay or poll.
  - Each driver track freezes a register table (width, attributes, side effects, readback-required writes) that the drivers suite checks. Checked Alien-S accesses and fences supply none of this by themselves.

### 7.2 PCIe Enumeration, Isolation Groups & Interrupts

- **ECAM**: an MCFG entry's base corresponds to bus 0 of its segment (`addr = base + (bus << 20 | dev << 15 | fn << 12)` for `start_bus <= bus <= end_bus`); a DT `pci-host-ecam-generic` `reg` starts at the first bus of `bus-range` (`addr = reg + ((bus - bus_start) << 20 | dev << 15 | fn << 12)`). Both are normalized to a typed segment/bus origin before use.
- **Enumeration**: vendor `0xFFFF` is absent; header types 0 and 1; BARs (including 64-bit pairs) are sized with memory/I/O decode and bus mastering disabled and their firmware values restored; v1 keeps firmware assignments and validates that BARs lie inside the signed board map's host-bridge windows (v1 evaluates no ACPI `_CRS`), never overlap RAM or each other, and fit below `2^52`. Capability lists are walked with at most 48 standard and 1,024 extended steps, rejecting cycles and out-of-range pointers. MSI-X table and PBA locations (BIR, offset, size) must lie inside their BAR.
- **Isolation groups**:
  - Bridges: every bridge or port between a function and the root complex must have ACS Source Validation, Request Redirect, Completion Redirect and Upstream Forwarding both advertised **and enabled**; otherwise every function below it joins one group.
  - Multi-function devices: all functions of one device always join one group. ACS advertised by the endpoint itself is not trusted, since endpoint firmware is outside the TCB.
  - Aliases and coverage: requester-ID aliasing (PCIe-to-PCI bridges, phantom functions) merges the aliases, and a function not covered by an IOMMU unit (DRHD scope or include-all; DT `iommu-map`) is refused.
  - Mapping: a group maps to exactly one IOMMU domain and one driver domain; a grant that would split a group is refused; faults and resets fence the whole group.
- **Resets** act on a physical reset domain, the set of functions a reset method affects, and are used only when every function in that domain is fenced:
  - Function-level reset only when the function advertises it, after waiting (bounded) for `Transactions Pending` to clear, followed by 100 ms and a configuration restore.
  - Secondary bus reset only when every function below the bridge belongs to fenced groups.
  - Otherwise the driver's class reset.
  - After any reset of a function, the kernel re-reads its BARs and re-validates them against `V3`'s effective-page rules (Section 4.6) before re-enabling any MMIO mapping; a BAR that moved or changed size invalidates the group's grants and quarantines it.
- **Interrupts**: x86-64 MSI/MSI-X go through VT-d interrupt remapping with source-ID validation and the compatibility format blocked; Endpoint mask bits (MSI-X vector control, per-vector MSI masks) are implemented by the device: they stop compliant devices and, being kernel-owned, keep a compromised driver from unmasking, but they bind no misbehaving endpoint. Untrusted devices therefore use MSI-X or per-vector-maskable MSI only with the host-side emergency stop of Section 7.7; otherwise only trusted devices may use MSI. On x86-64, INTx is trusted-only, and the untrusted vectors bound to one designated CPU never exceed the 16 of its lowest priority class (`V3`). Arm64 v1 uses PCI INTx through `interrupt-map` to GICv3 SPIs; an SPI shared by functions of different groups merges those groups, and level-triggered sources stay masked at the distributor until the driver acknowledges. MSI-X tables are kernel-owned: never mapped to a driver (Root 3, whose `msix_lo`/`msix_hi` is the page hull of the table and PBA within the mapped BAR, empty when they live in another BAR) and programmed only by the kernel's `irq_register`. An interrupt storm (more than `IRQ_STORM_PER_MS` per millisecond) masks the source and quarantines the group.

### 7.3 IOMMU Programming, DMA Lifecycle & Revocation

- **DMA coherency and ordering**: v1 admits NVMe, xHCI and NIC devices only where device DMA is cache-coherent for the exact requester path (x86-64; Arm64 with DT `dma-coherent`, or on ACPI boards a signed board-map classification, since v1 evaluates no AML such as `_CCA`), so queues, completions, PRP lists and payloads need no cache maintenance; other devices are refused. Coherence does not order ownership. A buffer filled on one CPU and published on another needs a happens-before chain: the filler releases it (for example by unlocking the queue lock) and the publisher acquires it before publishing; symmetrically, a CPU that consumes or recycles a buffer after another CPU observed its completion must acquire it from that CPU. A producer writes an entry's contents, issues a release barrier (`DMB OSHST`, or `SFENCE` where stores are weakly ordered), and only then publishes ownership (the xHCI cycle bit, a NIC descriptor's owner flag) as its last store, because a running device may consume the entry without a doorbell; for a multi-entry transfer (an xHCI TD of Setup, Data and Status TRBs) the first entry's ownership is published last, after every later entry. The doorbell follows another release barrier, and a virtio producer issues a full barrier after publishing its available index and before reading `used_event` or the no-notify flag. Ordering inside a Ring-3 driver is that driver's obligation; a misordering harms only its own device's transfers (Section 1.2). A consumer issues an acquire barrier (`DMB OSHLD`) after seeing a phase or cycle bit and before reading the entry, and a full barrier (`DMB OSH`) after its last entry read and before returning slots through a head doorbell. Only the kernel-resident embedded DMA path of `T1` handles non-coherent memory, with clean-before-device-read, invalidate before and after device-write, and cache-line-exclusive buffers that the CPU neither reads nor writes while the device owns them, so no dirty line can be evicted over device data.
- **Attach gating**: a unit is used only with a 4 KiB translation granule, at least 48-bit input addresses, coherent table walks and, on SMMUv3, coherent command and event queues (`ECAP.C`, `IDR0.COHACC`), complete requester coverage, and an acknowledged enable (`GSTS` bits; `CR0ACK`).
- **Intel VT-d** (legacy translation): requires `CAP.SAGAW` with 4-level tables, `ECAP.QI` and `ECAP.IR`; one domain ID per isolation group; context entries with translation type "untranslated only" (no ATS). After any change, in order: context-cache invalidation; domain-selective IOTLB invalidation with the drain-read and drain-write bits when `CAP.DRD`/`CAP.DWD` advertise them; interrupt-entry-cache invalidation after any IRTE change; each followed by an invalidation-wait descriptor whose status write is polled with a deadline. Fault recording registers and the fault interrupt quarantine the faulting group; an invalidation timeout fails closed (Section 7.7).
- **Arm SMMUv3**: requires `IDR0.S2P` (stage 2); `GBPA.ABORT` is set before `CR0.SMMUEN`; a linear stream table when `2^SIDSIZE` entries fit in 64 KiB, otherwise a two-level table; stage-2 stream table entries with one VMID per group and a 4 KiB granule; configuration changes use `CMD_CFGI_STE`, translation changes `CMD_TLBI_S2_IPA` or `CMD_TLBI_S12_VMALL`, each followed by `CMD_SYNC` polled with a deadline; `CR0ACK` is checked after every enable change; the event queue and `GERROR` quarantine the faulting group or fail closed.
- **Kernel services** (five new Tier-2 service names in `lib/os/sys.aln`, through the shared append window; `ERR_NOSYS` on drivers without them): `dev_mmio_map` (Root 3), `dev_dma_map` (Root 5), `dev_dma_unmap`, `dev_dma_lend` (DMA-only lending of kernel I/O buffers: mapped in the device's IOMMU domain, never in the driver's CPU address space; called only by the kernel-side lender, never by a driver holding a device capability), `dev_reset`.
- **Driver allowlist**: a driver domain may call only `ipc_send_move`, `ipc_recv` and `ipc_wait` on its broker channel, `irq_register` and `irq_ack`, `dma_alloc_pinned` (DMA-granted drivers only), `mem_alloc_pages` and `mem_unmap` for its own private memory, `cap_inspect`, `clock_ns`, `yield`, and the services `dev_mmio_map`, `dev_dma_map`, `dev_dma_unmap` and `dev_reset`. Every other syscall and service is refused. Interrupts reuse the Layer-0 syscalls: an `IRQ` grant mints one `irq` object per vector, and `irq_register`/`irq_ack` apply Root 4. The existing `dma_alloc_pinned` allocates driver-private pinned frames (`frame_kind 0`, caller-private: the caller owns and holds them; the kernel's own NIC rings are its caller-private frames in the same sense) charged to the domain; it refuses a frozen `(dom, gen)`, and its frames are mapped only through `dev_dma_map`.
- **Frame reuse belongs to the kernel**: a driver's unmap request, or a lender's request to return a lent buffer, only clears the entry and starts invalidation; a driver's report that the device stopped using the IOVA is never trusted, and neither is any device-reported state (Bus-Master-Enable compliance, `Transactions Pending`, ordering attributes).
  - A frame, IOVA or IOMMU domain ID is reused only after one of two qualified barriers. The first is an invalidation whose completion drains every earlier translated read and write: on VT-d, IOTLB invalidation with `CAP.DRD`/`CAP.DWD` advertised and the drain bits set, then the wait descriptor; on SMMUv3, TLB invalidation completed by `CMD_SYNC` on implementations qualified for that property. The second is a platform reset qualified to stop all DMA. IOVA reuse is a confinement rule, not a freshness guarantee. IOVAs may be reused within a group's IOMMU domain, and across its generations: a queued request that has not yet translated can then reach only a frame currently mapped for the same group's device, which that untrusted device can already read and write, so reuse adds no exposure. The barriers above protect frames, which never return to another owner while a translation to them may survive; data integrity against such stale writes is the consumer's: every ring consumer validates entries (generation-tagged completions, phase bits, checksums), and AlienFS authenticates its records. Each group has its own domain, so no IOVA reaches another group's frames.
  - Platforms with DMA grants (so with qualified resets, Section 5.4) but no qualified invalidation barrier refuse `dev_dma_lend` and repeated unmaps; there the kernel copies data between its buffers and the driver's pinned frames (a bounce path), and the flows of Section 9.2 that rely on loans run in that mode. Their drivers use a fixed set of driver-private frames, mapped once and released only at such a reset: a bounded pin rather than a leak per I/O.
  - A successful device, class or function reset alone never releases a frame.
- **DMA pins and loans are part of frame lifetime**: `dev_dma_map` and `dev_dma_lend` take a per-frame pin count under `FrameLock` (rank 10, between `InstallLock` and `DmaMapLock`), the same synchronization as moves, staged move reservations, revocation and frees. These are mutually exclusive, so a staged move won before a pin prevents the mapping, and a pin prevents the move.
  - A lent kernel buffer has a separate loan record (owner kernel, loan to one group and generation). The driver gets no CPU handle and no IPC authority over it; Root 5's `frame_holder` for `frame_kind 2` is that loan's driver, except for the kernel's NIC loans, whose holder is the kernel itself (Section 7.8). While a frame is pinned, both IPC move paths (direct and staged) and allocator reuse refuse it. An IOVA range is mapped only if it overlaps no live mapping of the same IOMMU domain, and each mapping covers whole pages of one frame run inside the granted window. On every terminal path (unmap, revoke, crash, `domain_fail`, failed recovery), pinned frames pass to one kernel retirement owner, which releases them only after a qualified barrier.
- **Installed authority dies with its capability**: every MMIO mapping, bound vector and IOVA mapping is registered under the capability slot `(slot_id, slot_epoch)` that authorized it.
  - **Installation**: under the isolation group's `InstallLock[group]` (ordered before `DmaMapLock` in rank 10, never held across a device wait), the installer evaluates Root 2 against live epochs, then publishes and registers the entry exactly once.
  - Every lock-taking invalidator takes the same lock to mark authority dead: revocation of a slot or any ancestor (all of a driver's slots and their descendants lie in one group, `V4c`), and slot or device epoch bumps.
  - The quarantine latch runs lock-free in interrupt context, so publication is interlocked with it by an admission claim.
    - The group's state and claim count share one atomic word. An installer increments the claim count only while that word says `RUNNING` (binding a vector also requires `RUNNING`), publishes, then drops the claim.
    - If the installer then finds the group no longer `RUNNING`, it masks the vector it just bound itself.
    - The teardown worker waits for the claims to drain before its final mask and sweep.
  - So no entry published after any invalidation survives it.
  - **Revocation**, and the other invalidations, run before the invalidating call returns: mark authority dead under `InstallLock[group]`, then sweep. The sweep unmaps the MMIO pages with a TLB shootdown, masks and unbinds the vectors and waits for in-flight handlers, and unmaps the IOVAs under the reuse rule above.
  - Finite leases are refused on MMIO, IRQ and DMA caps, whose installed entries are used asynchronously; leases apply only to broker endpoints (`CLASS`), whose every use passes Root 2 at the kernel. The kernel's lease timer fires at `lease_exp + 1` ms, matching Root 2's inclusive `now_ms <= lease_exp`.
  - Derivation never changes `dev_id` or widens an IOVA window, child vectors are a prefix of the parent's, and device caps never carry `ONESHOT` (Root 6).
- **Freeze**: `dev-dma-freeze(dom, gen)` sets `dma_frozen[dom, gen]` in `O(1)`; Root 5 then refuses every driver-private frame of that generation. In v1 it never needs to unmap anything (Section 4.3).
- **No isolating IOMMU**: an untrusted DMA-capable driver is refused (`H5`); such devices are unused or driven in-kernel under an explicit `AOSH1` grant without `UNTRUSTED`.

<a id="74-nvme-os_hal_nvme-blk_drv"></a>
### 7.4 NVMe (`os.hal_nvme`, `blk_drv`)

- **Trust scope**: `blk_drv` controls its whole controller (Section 1.2); Root 7 checks every command it builds, but it is an honest-driver correctness check, not isolation from a compromised `blk_drv`, and only one AlienFS store per controller is supported.
- **Initialization**:
  - Require `CAP.MPSMIN = 0` (page sizes are encoded as `2^(12 + n)`, so `0` is 4 KiB; `CAP.MPSMAX >= 0` trivially) and the NVM command set in `CAP.CSS`.
  - Set `CC.EN = 0` and wait for `CSTS.RDY = 0`, with deadline `max(1, CAP.TO) x 500 ms`.
  - Program `AQA`, `ASQ`, `ACQ`; set `CC` (`CSS = NVM`, `MPS = 0` for 4 KiB, `IOSQES = 6`, `IOCQES = 4`); set `CC.EN = 1` and wait for `RDY = 1`.
  - Identify Controller and Namespace. The LBA format is the one `FLBAS` selects, with metadata size `0` (no metadata or protection information in v1).
  - Negotiate the I/O queue count with Set Features (Number of Queues) and queue depths `<= CAP.MQES + 1`; doorbell stride from `CAP.DSTRD`.
- **Data path**:
  - PRP lists only: PRP1 dword-aligned; PRP2 is zero when nothing remains after PRP1's first page, a page pointer when the remainder fits one page, else a list pointer; at most `MDTS` per transfer; list pages inside the driver's DMA window. Identify fields are decoded per the NVMe base specification revisions the track supports (1.4 and 2.0); any other revision, or an unsupported field combination, refuses writable mode (Erase evidence, below).
  - Commands: `READ 0x02`, `WRITE 0x01` (FUA when requested), `FLUSH 0x00` when `VWC` reports a volatile write cache.
  - Completions are matched on `(SQ ID, CID)` and accepted only for an outstanding command with the expected phase tag and a sane SQ head pointer.
  - Queue memory, queue IDs and CIDs are DMA state: their frames and IOVAs follow the reuse barrier of Section 7.3, and `CSTS.RDY = 0` alone is not that barrier.
  - Queues are created with Create I/O CQ, then Create I/O SQ. Their labels and memory are reused only after retirement: every software worker on the queue has stopped, and the queue is deleted (Delete I/O SQ, then CQ, both completed) or the controller reset has reached `CSTS.RDY = 0`. They are then recreated in fresh, zeroed memory, so, for an honest controller, no completion crosses a retirement (a compromised one can confuse only its own driver, Section 7.3). A CID is not reused until its completion has been consumed, and an unmatched completion quarantines the group.
  - `MDTS` is decoded as `2^MDTS` minimum pages (`0` means no limit, capped by the PRP list size), and `AWUPF`/`NAWUPF` as zero-based LBA counts (`NABSPF` is handled under erase evidence below); any unsupported or inconsistent value refuses writable mode, and reads use the smallest transfer. Every decoded field is range-checked before it is used as a shift or index.
  - The wire `NLB` is zero-based, so Root 7 checks `count = NLB + 1`. The Appendix C.5 fixtures assume 512-byte LBAs; on 4 KiB-LBA media eight LBAs need a PRP list.
- **`FsBackend` mapping**: `prog-unit` = LBA data size (512 B or 4 KiB); `erase-block-size = max(4096, 8 x LBA size)` so each superblock block keeps 8 slots; `usable-bytes` = partition size; `flush` = Section 6.5 rule 5.
- **Erase evidence**: `ATOMIC-UNIT-WRITE` only when every admitted erase is one qualified command, issued only after every earlier write to the block is drained in the sense below, and with no new write to the block admitted until the erase completes; otherwise the AlienFS `TWO-PHASE` erase (`0x00`, `FLUSH`, `0xFF`, `FLUSH`) applies. Every command of either `TWO-PHASE` pass satisfies one predicate over its start LBA and length: inside one atomic unit (`AWUPF + 1` LBAs, or `NAWUPF + 1` when `NSFEAT` bit 1 is set), within `MDTS` and one PRP list, and inside one boundary or wholly below `NABO`, with FUA or a following `FLUSH` as its durability mode. A single-LBA command always meets the unit part, since the unit is at least one LBA, and commands are split at every boundary. The whole zero pass is durable (`FLUSH` completion, or FUA) before any erased-pattern write, and a `TWO-PHASE` erase is an exclusive transaction on its block: from the moment the erase is admitted, no new write to the block is admitted and every earlier write to it is first drained, meaning completed, or retired by a queue deletion or controller reset that guarantees it can no longer execute (a write whose completion was lost or timed out is not drained), until its erased-pattern pass is durable, so arbitrary completion order among its own atomic commands cannot interleave with foreign data. The fields used, identical in revisions 1.4 and 2.0 for the NVM command set:

  - **`AWUPF`:**
    - **Source:** Identify Controller, zero-based LBAs
    - **Rule:** atomic unit `AWUPF + 1`
  - **`NAWUPF`:**
    - **Source:** Identify Namespace, zero-based
    - **Rule:** replaces the unit (`NAWUPF + 1`) only when `NSFEAT` bit 1 is set
  - **`NABSPF`, `NABO`:**
    - **Source:** Identify Namespace (defined only when `NSFEAT` bit 1 is set; otherwise no boundary)
    - **Rule:** `NABSPF = 0`: no boundary. Otherwise the boundary size is `NABSPF + 1` LBAs (zero-based, as `AWUPF`), boundaries start at namespace-relative LBA `NABO` (a partition's offset is added before every check) and repeat every boundary size, and for `ATOMIC-UNIT-WRITE` the erase block must lie inside one boundary. LBAs below `NABO` form a partial first region, and a write there is qualified only if it ends at or before `NABO`; `NABO` at or above the boundary size is a reserved combination
  - **`MDTS`:**
    - **Source:** Identify Controller
    - **Rule:** for `ATOMIC-UNIT-WRITE`, the erase block must fit one transfer (`2^MDTS` minimum pages, `0` no limit) and one PRP list; `TWO-PHASE` applies the per-command predicate above instead
  - **`VWC`:**
    - **Source:** Identify Controller
    - **Rule:** with a volatile cache, each erase write uses FUA and `flush` sends `FLUSH`; durability counts only from FUA or `FLUSH` completion

  Any other revision, a reserved combination or a value outside these rules refuses writable mode: `TWO-PHASE` is used only when the table affirmatively qualifies each of its commands. Fixtures straddle each candidate boundary, set `MDTS` below one erase block, and exercise controller and namespace values.
- **Errors**: controller fatal status (`CSTS.CFS`), timeouts and IOMMU faults quarantine the group; recovery is a controller reset and the teardown of Section 7.7, never a silent replay. v1 binds namespace 1.

<a id="75-usb-xhci-hid--the-input-broker-os_hal_xhci-os_hal_hid-os_hal_inputd"></a>
### 7.5 USB xHCI, HID & the Input Broker (`os.hal_xhci`, `os.hal_hid`, `os.hal_inputd`)

- **Controller bring-up**:
  - Legacy hand-off through the `USBLEGSUP` extended capability: set OS-owned, wait for BIOS-owned to clear, disable the SMI enables in `USBLEGCTLSTS`.
  - Halt (`Run/Stop = 0`, wait `HCH = 1`), then `HCRST` (wait for `HCRST` and `CNR` to clear).
  - Configuration: page size from the `PAGESIZE` bitmap, which must have bit 0 (4 KiB) set for the v1 DMA geometry; context size 32 or 64 bytes from `HCCPARAMS1.CSZ`; `MaxSlotsEn`; scratchpad buffers (count from `HCSPARAMS2`, page-aligned, array pointer in `DCBAA[0]`, all driver-private DMA).
  - Rings: a command ring and transfer rings (driver produces; the producer cycle state toggles at a Link TRB with Toggle Cycle set) and an event ring segment table (driver consumes, accepting a TRB only when its cycle bit equals the consumer cycle state, which toggles when the dequeue pointer wraps from the last segment of the table back to the first, not at each segment). Ring and dequeue pointers must stay inside their segments, and `ERDP` updates set `EHB`.
  - Interrupter 0 with moderation, then run.
- **Enumeration** (root-hub ports only):
  - Port reset: USB2 port reset, or USB3 warm reset when the link needs it.
  - Slot setup: `Enable Slot`, then `Address Device` (`BSR = 0`) with the initial endpoint 0 max packet for the port speed (low and full speed 8, high speed 64, SuperSpeed 512) and the dequeue cycle state `1`. The first 8-byte device descriptor read then gives `bMaxPacketSize0`, decoded per speed (SuperSpeed encodes `2^n`, so `9` is 512 bytes), applied with `Evaluate Context` when it differs.
  - Bounded descriptor reads (`wTotalLength <= 4,096`, every `bLength` checked; every parse requires its exact minimum length, for example 8 bytes before `bMaxPacketSize0` is read, with the residual validated against the submitted TD, so a Short Packet event alone never completes the control TD; after a successful Status Stage the data is parsed when its verified actual length meets the parser's minimum, and only then are the TD and its resources retired), then `Configure Endpoint` for the first boot interface, so host resources and bandwidth are admitted before the device changes state, then `SET_CONFIGURATION`, `SET_PROTOCOL (boot)` only for an interface whose subclass is boot (`1`), and `SET_IDLE` (a stall is tolerated). A failed `Configure Endpoint` leaves the device unconfigured; a failed or timed-out `SET_CONFIGURATION` or `SET_PROTOCOL` after it deconfigures the host endpoints (`Configure Endpoint` with `DC = 1`), resets the port and retires the slot (`Disable Slot`, TRB type `10`, or `Reset Device`, type `17`) before any retry. If the rollback itself fails or times out, the attachment is quarantined, as it is on a second failure.
  - TRB types: `Normal 1`, `Setup 2`, `Data 3`, `Status 4`, `Link 6`, `Enable Slot 9`, `Address Device 11`, `Configure Endpoint 12`, `Evaluate Context 13`, `Reset Endpoint 14`, `Stop Endpoint 15`, `Set TR Dequeue Pointer 16`, `Disable Slot 10`, `Reset Device 17`. Events: `Transfer 32`, `Command Completion 33`, `Port Status Change 34`.
  - Completion codes are handled per a frozen table:
    - Success, and Short Packet on IN transfers (including control reads during enumeration), complete normally.
    - Codes that halt the host endpoint (Stall, Babble, USB Transaction Error) recover with `Reset Endpoint`, then `Set TR Dequeue Pointer` (with the dequeue cycle state). A stalled non-control endpoint also gets the USB `CLEAR_FEATURE(ENDPOINT_HALT)` request to the device.
    - A transfer ring is re-rung only once its endpoint reads `Running` or `Stopped` with the dequeue pointer set past every retired TD, and only for TDs not yet completed; a stalled non-control endpoint also needs the device's `CLEAR_FEATURE(ENDPOINT_HALT)` to complete first.
    - A failed command is never treated as an endpoint state. Before any recovery command, the driver reads the endpoint's state from the output device context and applies only the transition legal from it: `Running` -> `Stop Endpoint`; `Halted` -> `Reset Endpoint`, then `Set TR Dequeue Pointer`; `Stopped` or `Error` -> `Set TR Dequeue Pointer`. Each step waits (bounded) for its Command Completion and re-reads the state. `Disabled`, any other state, or a Context State Error on the recovery command itself quarantines the group.
    - A second failure within one second quarantines the group.
- **Reports**: 8-byte keyboard and 3-byte mouse boot reports; the transferred length is the requested length minus the event's residual. A shorter report becomes a sequenced loss marker for its attachment (never padded with stale buffer bytes), as does a keyboard report whose key array holds `ErrorRollOver` (`0x01`) or another error code: never a set of presses or releases, and only a later complete baseline restores the state. Extra bytes are ignored. There is no report-descriptor parser in v1.
- **Input admission, ordering and state** (desktop prerequisites `P3`/`P7`):
  - `inputd` keeps authorization state per attachment and class (keyboard, pointer). Touch and pen have no v1 driver and are refused.
  - Per-attachment token buckets apply to every report, malformed ones included (a malformed report counts against the bucket and becomes a loss), with round-robin across attachments, so a flooding device cannot starve authorized ones. Button-bitmap changes are emitted as ordered, non-coalescible `PTR-DOWN`/`PTR-UP` edges before any motion coalescing. Only pointer motion and wheel deltas are coalesced, before sequencing; key and button edges never are.
  - Anything a bucket drops becomes a loss marker in the event sequence before the watermark may cross it, and the attachment's state becomes unknown until its next snapshot. A loss marker is sequenced at the first drop, before any later report of that attachment, and is immutable. While it is outstanding the attachment's state is already unknown, so further drops need no new marker; the repairing snapshot is cut after every drop so far. A drop that races that cut gets a new marker, with a new `req_gen`, sequenced after the snapshot. So at most one marker per attachment is outstanding, a flooding device cannot flood the sequenced lane, and the lane reserves room for that one marker per attachment, so markers are never themselves dropped.
  - Every delivered event carries an observation interval `[t_lo_us, t_hi_us]` (HAL `mono_us`). `t_lo_us` is `usb_drv`'s first observation, at the xHCI Transfer Event, and `t_hi_us` is `inputd`'s delivery. `t_lo_us` bounds when software first saw a report, not when the device sampled it. HAL offers no lower bound on the sample instant, since interrupt moderation and Ring-3 scheduling and queueing delays are unbounded. Secure-label freshness is therefore the desktop's protocol (`D6`), and input sampled before a label can be first observed after it (Section 1.2). Translation keeps the interval, and coalescing keeps the earliest `t_lo_us` and the latest `t_hi_us`.
  - One sequencer assigns a single global `in_seq` namespace, contiguous and monotonic in `t_hi_us`. It covers events, loss markers, snapshots, watermarks, and the device transitions attach, detach, authorize and revoke, each as a record `{attachment, attach_epoch, in_seq, t_lo_us, t_hi_us}`, so the watermark covers them too.
  - Every sequenced record carries `seq_epoch`. Epoch reset (desktop `P3`/`P7`) is separate from attachment resync:
    - After a genuine sequence loss (transport fault or `inputd` restart, as opposed to bucket drops, which are loss markers), `inputd` notifies the router, which sends `seq-reset-request{boot_id, retired_seq_epoch, request_id}` with a fresh `request_id`. Only a pair answering that live request is accepted: `SeqReset{boot_id, producer_incarnation, request_id, retired_seq_epoch, seq_epoch, cut_us, first_in_seq}` and then a complete `Inventory` bound to the same tuple, `{boot_id, producer_incarnation, request_id, retired_seq_epoch, seq_epoch, cut_us, first_in_seq, auth_version, attachments[(device_instance_id, attach_epoch, class, baseline, baseline_valid)]}`, taken at one upstream cut. `baseline_valid = 0` marks an attachment whose state is unknown at the cut. `seq_epoch` is issued by the kernel, one counter per boot.
    - The router acknowledges with `seq-reset-ack{boot_id, producer_incarnation, seq_epoch, request_id, next_in_seq, adv_seen}`, naming the first `in_seq` it is missing; `adv_seen` echoes the frozen `retain_last`, or the empty-range marker, from a watermark advertisement it has seen, and is set only after one. `retain_last` is frozen at the first valid acknowledgment of the pair, and `inputd` retains and retransmits `[first_in_seq, retain_last]` until an acknowledgment passes it.
    - The desktop intersects its own authorization table with the inventory, never takes the union.
  - `inputd` sends a completeness watermark `{seq_epoch, in_seq, through_t_us, retaining, reset tuple, retain_last}` at least every 10 ms. `retaining = 1` exactly while a frozen reset retention range is not yet fully acknowledged; every watermark then advertises the exact frozen tuple and `retain_last`, or an explicit empty range, until a `seq-reset-ack` echoes it, and the router gives that advertisement a non-renewable deadline from pair acceptance. Unknown attachment state is carried by loss markers, snapshot `req_gen` and `baseline_valid`, not here. The watermark is sent even when idle, advancing it only after both `usb_drv`'s queue (reported per attachment with each batch) and its own have drained everything observed at or before `through_t_us`. These times are bounds under `usb_drv`'s trust (Section 1.2), not hardware attestations.
  - `InputSnapshot{boot_id, seq_epoch, attachment, attach_epoch, in_seq, t_us, class, state, reason, req_gen, request_id}` is sent after every attach (`reason = 1`), after every authorization (`2`), and once per `resync-request{boot_id, seq_epoch, attachment, attach_epoch, request_id, after_in_seq}` (`3`, echoing `request_id`; `0` for reasons 1 and 2).
    - `req_gen` has one authority: a per-attachment counter allocated only by `inputd`, advancing at every loss and authorization. Every loss marker carries the `req_gen` it allocated, and every snapshot the `req_gen` current at its cut. The router sends only `request_id`, and requests are deduplicated on `(boot_id, seq_epoch, attachment, attach_epoch, request_id)`.
    - Its `in_seq` is assigned at the baseline cut, under a barrier over that attachment's reports: every report observed before the cut gets a lower `in_seq`, every later one a higher one. The cut follows the loss or authorization it repairs.
    - `state` is the boot-protocol baseline: modifier byte and pressed key codes for keyboards, the button bitmap for pointers. A repairing snapshot takes its baseline from a fresh device report received after its cut (the next full report, or a `GET_REPORT`), never from cached state, and stays `baseline_valid = 0` until one arrives.
    - The router applies a snapshot only if its `req_gen` is at least that of the newest loss marker it has seen for that attachment. A request overtaken by a newer loss is answered by a snapshot cut after that loss, so one reply repairs both; repeated requests are idempotent.
- **Input routing (Root 8, `H9`)**: `usb_drv` forwards reports over IPC to `inputd`, which attaches `(device_instance_id, attach_epoch, authorized)` to every event.
  - Events from unauthorized devices are dropped on every profile, with one exception. While `dom=14` reports lock bootstrap (session state `NEVER-UNLOCKED` or `LOCKED`, no authorized keyboard attached, and the current lock frame latched; Root 8 `lock_bootstrap`, set only from its kernel-held channel), non-SAK keyboard edges from unauthorized attachments go only to `dom=14` as candidate edges, flagged `authorized = 0`, so the desktop can elect or re-elect the bootstrap attachment. Only the elected attachment's keys after that latch may carry passphrase bytes, and its lock screen alone consumes them (`D6`).
  - Device transitions reach the router or shell only as the sequenced records above.
  - Desktop profiles: every event goes only to the input router `dom=14`, which routes to applications through its own desktop capabilities (applications never see raw HID).
  - Other profiles: the secure attention sequence goes only to the shell (`dom=4`), and other events only to the focus holder.
  - Focus, leases and physical origin are wrapper inputs to Root 8, not facts it proves.
- **Keyboard authorization**:
  - A newly attached keyboard is unauthorized until one of two things happens. Either `dom=14` sends `HidAuthorize{boot_id, device_instance_id, attach_epoch, consent_id}` over a kernel-held channel, after a decision made with an already-authorized keyboard (pointer clicks never authorize keyboards). Or, during lock bootstrap, the kernel's own unlock transition authorizes exactly the still-live elected attachment that typed the successful passphrase, committed together with that successful unlock attempt and never on a verdict notification (`D6`). `lock_bootstrap` names the elected `(device_instance_id, attach_epoch)`.
  - An authorization names one attach epoch, so a replug needs a new decision, and queued reports from an old epoch are dropped.
  - Devices of every supported class present at boot are authorized only when the manifest constant `HID_BOOT_AUTHORIZE = 1` (single-user devices), and `HidAuthorize` applies per attachment to every class.
  - Boot HID does not attest physical identity, and these protections are only as strong as `usb_drv` itself (Section 1.2).

### 7.6 Arm64 Platform Core: GICv3, Generic Timer & PSCI

- **GICv3**:
  - Distributor: clear the group enables in `GICD_CTLR` and wait for `RWP`, set `ARE_NS` and wait again, then set `EnableGrp1NS` and wait. Implemented SPIs come from `GICD_TYPER.ITLinesNumber`; each SPI gets group, priority, trigger, enable and `GICD_IROUTER` affinity.
  - Redistributors: walk the frames, using the firmware-described stride when present (otherwise 128 KiB, or 256 KiB when `GICR_TYPER.VLPIS` is set), until the frame whose `GICR_TYPER` affinity matches the CPU's `MPIDR_EL1`, stopping at the `Last` bit. Clear `ProcessorSleep` in `GICR_WAKER` and wait for `ChildrenAsleep = 0`. SGI/PPI configuration is in the SGI frame, with `GICR_CTLR.RWP` waits.
  - CPU interface: `ICC_SRE_EL1.SRE = 1`, `ICC_PMR_EL1 = 0xF0`, `ICC_BPR1_EL1 = 0`, `ICC_CTLR_EL1.EOImode = 0` (a write to `ICC_EOIR1_EL1` drops priority and deactivates), `ICC_IGRPEN1_EL1 = 1`.
  - Acknowledge through `ICC_IAR1_EL1`. The special INTIDs `1020..1023` are never treated as device interrupts and are not EOIed.
- **Generic timer**: virtual timer PPI 11 (INTID `27`), `CNTFRQ_EL0` (or the DTB `clock-frequency` when firmware left it zero), `CNTVCT_EL0`, `CNTV_CVAL_EL0`/`CNTV_CTL_EL0`.
- **PSCI**:
  - Conduit `hvc` or `smc` from `/psci method`. `PSCI_VERSION 0x84000000` must report at least 1.0 to use `PSCI_FEATURES 0x8400000A`. Versions 0.2 to 0.x use only `CPU_OFF 0x84000002`, `CPU_ON 0xC4000003`, `AFFINITY_INFO 0xC4000004`, `SYSTEM_OFF 0x84000008` and `SYSTEM_RESET 0x84000009`. PSCI 0.1 is unsupported.
  - After `CPU_ON`, `SUCCESS` or `ON_PENDING (-5)` is followed by polling `AFFINITY_INFO` until the CPU is on (bounded). The kernel then waits, with a deadline, for the secondary's own entry acknowledgement (a per-CPU flag written from its entry path). The kernel CPU table owns a monotonic `ctx-id` counter in `1..2^32 - 1` (`0` refused) and passes a fresh, non-reused `ctx-id` to `PlatformOpsBound.cpu-on-begin-bound(mpidr, entry, ctx-id)` (companion record appended in `ahal-5`, Appendix A.1, keeping the frozen 13-field `PlatformOps` constructor untouched) as PSCI `context_id`; the secondary echoes `ctx-id` as `EvComplete.status` (checked as `attempt-id`), so stale completions from prior attempts are ignored without resetting the deadline. The legacy 2-arg `PlatformOps.cpu-on-begin(mpidr, entry)` returns a clean `ERR_NOSYS` refusal with 0 ops on PSCI so stale-ack replay cannot bypass `ctx-id` binding. A CPU that never acknowledges is marked failed and never scheduled.
  - `ALREADY_ON (-4)` is an error unless the kernel already knows that CPU's entry state. `NOT_SUPPORTED (-1)`, `INVALID_PARAMS (-2)`, `DENIED (-3)` and `INTERNAL_FAILURE (-6)` map to `ERR_DEV_FAULT`, with the firmware code in the outcome's diagnostic field.
- System-register access, `hvc`/`smc` and cache maintenance need the `D4a` intrinsics; until they land these paths stay in the freestanding assembly glue of the AArch64 boot track and the pure layer-2 logic is verified against models.

### 7.7 Driver Crash, Teardown & Respawn

1. **Latch** (any context, lock-free):
   - The first detector moves the isolation group from `RUNNING` or `DRAINING` to `QUARANTINING` (Section 4.3).
   - It stops the group's interrupts host-side, without locks and without the endpoint:
     - x86-64: every vector of an untrusted group is allocated in the lowest LAPIC priority class and targets one designated CPU, whose kernel interrupt handlers never nest (they run with interrupts disabled). Each group has one atomic word holding `withheld` and `cleared`.
     - A handler running while the group is `QUARANTINING` tries a compare-and-swap of the word from `{cleared = 0, withheld = 0}` to `{0, 1}`. If it succeeds it returns without EOI, so that CPU's in-service bit blocks the class; if it sees `cleared = 1` it sends a normal EOI.
     - After step 2 has cleared the remapping entries with a completed interrupt-entry-cache invalidation and waited for in-flight handlers, the worker does a fetch-or of `cleared` and, only if the old value had `withheld`, issues the single deferred EOI on the designated CPU from an IPI handler that has already sent its own EOI. Since that CPU's handlers never nest, the EOI clears exactly the withheld bit. A quarantine latched outside an interrupt (watchdog miss, IOMMU fault) withholds nothing and issues no blind EOI.
     - A vector whose remapping entry is cleared for any reason (quarantine, or an ordinary revocation of its capability or an ancestor) is retired until platform reset in v1 and never reassigned, since an interrupt may still be latched for them; a respawned instance gets fresh vectors. Admission accounts for retired vectors, so with 16 lowest-class vectors per designated CPU a group has a finite respawn budget, after which it stays fenced until reset (an availability residual, Section 1.2). An interrupt-entry-cache completion is never treated as evidence of a LAPIC drain. Fault reporting is re-armed at most once per heartbeat period per remapping unit.
     - Higher classes (timer, IPIs, trusted devices, heartbeat paths) keep running, and messages a device forges to its own remapped vectors are blocked the same way. Remapping faults are bounded by the fault-recording registers, which raise no further fault interrupt once they overflow until the kernel clears them.
     - Arm64 v1: `GICD_ICENABLER` at the distributor stops delivery of the group's SPIs, outside the endpoint and without locks.
     - Endpoint mask bits are also written, as a best effort.

     It stops admitting submissions and queues the teardown worker. A newly bound vector's remapping entry is made present only after its installer's admission claim succeeded; a quarantine that races a paused, claimed installer is covered by the same withheld EOI, because the worker's sweep waits for the claim and clears the entry. No stop depends on the endpoint's cooperation or on scheduling the worker in the middle of a storm.
  - The driver can still ring doorbells through its BAR until step 2 unmaps it; frames stay pinned until step 4, so that window cannot reach reused memory.
   - The supervisor then stops the driver domain.
2. **Fence** (teardown worker, no rank 1 to 9 lock):
   - Clear the present bit of the group's interrupt remapping entries with an interrupt-entry-cache invalidation, and wait for in-flight handlers of those vectors to finish.
   - Revoke the driver's MMIO, IRQ and IPC capabilities and unmap its MMIO mappings with a TLB shootdown.
   - Clear Bus-Master-Enable on every function of the group and wait (at most 100 ms) for `Transactions Pending` to clear.
   - Set the group's context or stream table entries to abort and invalidate (context cache or `CMD_CFGI_STE`, then the IOTLB with drain bits where advertised, then the completion wait).
   - Aborting translation before the device reset means a device that ignores Bus-Master-Enable still cannot reach memory.
3. **Quiesce the device**: the class reset (NVMe `CC.EN = 0` and wait `RDY = 0`; xHCI halt and `HCRST`; virtio device status `0`, polled until it reads `0`), each with its deadline, then a function-level reset of the fenced reset domain if the class reset times out.
4. **Reclaim**: only after steps 2 and 3 complete and a qualified reuse barrier of Section 7.3 holds is any frame released.
   - Driver-private frames are zeroed and freed.
   - Lent kernel I/O buffers are handed back to their lender with a `fenced` acknowledgement; the lender (AlienFS store or network broker, adopted by the networking design) scrubs and reuses them only after retiring its own holders of the old generation.
   - If any step times out, or no barrier is available, the frames stay pinned and are never reused (their lenders get a `lost` signal), and the group stays fenced until platform reset: a bounded leak, never a use-after-free by DMA.
   - A driver domain's device grants all lie in one isolation group (validator `V4c`), so stopping the domain fences exactly that group.
5. **Respawn**: the supervisor restarts the driver at `gen + 1`; the kernel installs a fresh IOMMU domain and re-enables bus mastering only after the new context exists. Each request carries one sticky milestone record that the trusted wrapper shares between submission and retirement. Retirement maps it: an effect-free request to `DevErrClean`, one whose consent was burned but which issued nothing to `DevErrReset`, and anything issued or delivered to the old instance to `DevErrIndeterminate`.
- **Networking join** (networking design Section 7.2, which lists the HAL fault request among its triggers):
  - On a `nic_drv` fault, step 1's masking and admission denial run at once. The worker then sends the in-kernel broker a fault request and waits for its acknowledgement that the interface epoch is retired, holding no lock either side needs; the broker never acquires a HW-HAL lock while answering.
  - Steps 2-4 follow. Lent buffers come back `fenced` (reusable only after the broker's own holder retirement) or `lost` (never `FREE` again).
  - Every HAL request, acknowledgement, provisional driver resource and final publication is bound to the broker's lifecycle ticket for the interface. Planned quiesce (`net-quiesce`, broker-initiated) supersedes an automatic restart after a fault (HAL-initiated); superseded provisional resources are disposed of, and the broker alone owns respawn. The HAL's driver watchdog (500 ms heartbeat period plus the row's grace, Section 5.4) is the missed-heartbeat trigger.
- **Crash custody**: `ALIEN-OS-API` Section 6.4 moves a crashing domain's frames to kernel custody at `domain_begin_crash`; frames pinned for DMA are excluded from that custody transfer until step 4 completes, on every terminal path (crash, `domain_fail`, failed recovery) (kernel requirement `D4h`).

### 7.8 NIC Drivers & `LinkBackend`

- **Ownership**: NIC device drivers (`os.net_virtio` first) belong to the networking design; HW-HAL supplies the `LinkBackend` interface record in `os.hal_core`, the device capabilities and services, the driver watchdog and the teardown of Section 7.7.
- **`LinkBackend`** (`{post-credit-acquire, post-credit-release, tx-frame, rx-frame, link-state, mac}`, networking Sections 6.6 and 7.1):
  - `post-credit-acquire(ifc_epoch, q, buf_id, gen, ticket)` is non-waiting and runs under the broker's `IfcQueueLock`. It takes a bounded admission claim on the group's state word (the one the quarantine latch observes, Section 7.3), publishes a retirement-tracked handoff record for that buffer, and returns a preallocated token bound to the queue, buffer and generation, interface epoch and lifecycle ticket. It fails at once if the group is not `RUNNING`.
  - Once a token exists, a HAL quarantine either completes the post or retires the buffer as `fenced` or `lost`; the fence accounts for every acquired token exactly once, including unused ones and one paused during the broker's copy. `post-credit-release(token)` returns an unused token.
  - `tx-frame(token, ifc_epoch, buf_id, gen, iova, len)` consumes the token in the networking post shape and returns a `DevOutcome` (completion shape adopted by the networking design).
  - `rx-frame()` yields completions `(ifc_epoch, buf_id, gen, len)`, so the broker can reject a completion from an earlier posting of the same buffer (networking `K12`); RX and TX completions are validated separately per queue, and a TX used length of `0` or the posted length is success. RX posts carry the networking design's bare-frame maximum, not the 1,536-byte backing size, and the joint `LinkBackend` fixture checks it.
  - `link-state()` returns `(up, speed_mbps)`; `mac()` returns 6 bytes.
  - v1 carries Ethernet II frames only; raw-IP links such as SLIP over `os.hal_uart` are deferred.
- **`nic_drv`** (`dom=46`, `untrusted = 1`, zero NetCaps, no AlienFS capability, validators `V4`/`V4b`):
  - It holds MMIO and IRQ grants for its device and no DMA authority (networking `K18`; `V3` refuses DMA rows for `dom=46`). It calls neither `dma_alloc_pinned` nor `dev_dma_map`.
  - Its descriptor rings and the packet buffers come from the kernel device allocator, which marks their backing pages device-backed until confirmed retirement and scrub. At interface bring-up the kernel maps the rings for the device in the group's IOMMU domain and into `nic_drv` for descriptor access; packet buffers are lent DMA-only with `dev_dma_lend` (`frame_kind 2`), never mapped into `nic_drv`'s CPU address space. These mappings are authorized by a kernel-held, non-delegable DMA slot for the group, minted from a signed `dom_id = 1` DMA grant row that names the NIC group, IOVA window and permissions (`V3` admits `dom_id = 1` DMA rows only as such NIC mapping authority). The row's `untrusted` byte is `0`, since its holder is the kernel, while its `flags` carry the device's sticky `UNTRUSTED|NO-ATS`, which minting copies into the slot. Rings are kernel-owned `frame_kind 0` frames mapped by the kernel; their CPU mapping into `nic_drv` is a `DevInstalled` kind `3` CPU alias registered under the same slot (Appendix A). Root 5 is evaluated with `caller_dom = cap_owner = frame_holder = 1` and the kernel's provenance (`owner_hwm = 0`, `owner_sinks = 63`, `owner_frozen = 0`); the beneficiary `nic_drv`, the lifecycle ticket and the retirement owner live in the loan record, not in Root 5, and `nic_drv`'s own inventory never contains the slot. Revoking the slot finds and retires every ring and loan bound to it, including `nic_drv`'s CPU mapping of each ring, which is registered under the same slot and unmapped with a TLB shootdown.
  - Networking's statement that the driver can read TX buffers still holds in effect, because the device can copy them into driver-visible memory; the trust statement of Section 1.2 is unchanged.
  - On teardown, buffers return to the broker with the `fenced` or `lost` acknowledgement of Section 7.7. A `fenced` buffer becomes `FREE`, scrubbed or reposted only after the broker's own generation retirement and connection aborts; a `lost` buffer never becomes `FREE`.
  - The broker copies every received frame into broker-private memory before parsing it (networking `K12`), so no application frame is ever device-mapped. NIC DMA is coherent (Section 7.3), so ownership transfers need only the ring barriers there: a release barrier after the broker writes a TX buffer or reposts an RX buffer and before the doorbell, and an acquire barrier after a completion and before the copy.
  - HAL automatic reattach is disabled on `T1` and on the reference VMM (networking Section 7.3), where an interface fault is terminal for the boot.
- **Platform requirements**: on native hardware, virtio devices negotiate `VIRTIO_F_ACCESS_PLATFORM` so their DMA is translated by the IOMMU. The reference VMM (`native-vmm`) has its own admission profile: it offers neither that feature nor remapped interrupts, its fixed software DMA aperture replaces the IOMMU and is pinned for the boot (Root 5's `iommu_ok` is the aperture's qualification bit), and its driver polls, so it holds no `IRQ` grant. A post credit the broker acquired before a HAL quarantine completes as an irrevocable handoff or is retired through `fenced`/`lost`, never refused late; ATS stays disabled (`NO-ATS`); without an isolating IOMMU the frame driver links into the kernel image (`T1`), as networking Section 7.4 states, and without an IOMMU a kernel-linked `T1` frame driver needs a board-qualified stop and acknowledgment readback, else the interface is `DEAD`. On `native-vmm` the networking design fixes one interface with two 64-entry queues and 64 RX and 64 TX buffers of 1,536 B (a `0x42000` aperture). The demo profiles of Appendix C.1 carry no `nic_drv` rows.

---

## 8. `T3-Wasm` Host Bridges

`examples/alien_os/web_hal_bridge.mjs` binds the same broker cores to the browser: `performance.now()` (converted to integer microseconds) for the monotonic clock and `Date.now()` as the `HOST-TRUSTED` wall source, with coarse pages for untrusted tabs (host-relative timing, outside HW-HAL confinement); `crypto.getRandomValues` as the `HOST-CSPRNG` source feeding the crypto-owned DRBG; worker heartbeats with `Worker.terminate()` as the watchdog action; page-lifecycle hooks for power. Every integer crossing the bridge passes the safe-integer check of Section 2. There is no device, bus or DMA access on `T3-Wasm`.

---

## 9. Error Codes & End-to-End Flagship Flows

### 9.1 Error Code Extensions

`ERR_DEV_FAULT` and `ERR_DEV_TIMEOUT` are appended to `err-codes` in `lib/os/sys.aln` and documented in `docs/os.md` Section 3.2 through the shared append window (Section 12), with no change to existing codes.

### 9.2 Flagship Flows

Each flow describes a profile that has passed its enablement gates (Section 11); until then it is a design obligation, not a current guarantee. Flows that use DMA loans run through the bounce path of Section 7.3 on platforms without a qualified invalidation barrier.

1. **AlienPic saves a photo on a `T3-HW` NVMe disk**: `alien-pic` (`dom=6`, no device grants) calls `fs-create`; the in-kernel AlienFS store lends its block buffers DMA-only to `blk_drv` (`frame_kind 2`); `blk_drv` issues `WRITE`s checked by Root 7 and the store's `FLUSH`; the dual-mirror `AOSB` publication completes with readback. If `blk_drv` crashes mid-write, Section 7.7 returns `DevErrIndeterminate`, AlienFS treats it as an issued failure, and the respawned driver serves recovery.
2. **AlienPic reads its logs, then a sensitive object**: when a read raises `dom_hwm_cls` to `2`, the kernel sets `dma_frozen` for `alien-pic`'s generation before returning the bytes; `alien-pic` holds no DMA capability and no device frame, so no device can move those bytes.
3. **Embedded `T1-Enc` NOR board loses power**: in v1 its AlienFS partition is an unmounted reservation (Section 6.2), so the board has no AlienFS store; the kernel reads only its boot slots and signed images, and HAL v1 issues no media mutation. The writable flows (publications, rollover and recovery under cuts) are the companion flash-journal design's.
4. **An application tries hardware access**: `alien-browser` (`dom=5`; its tabs live inside that one principal, networking design Section 1.4) holds time and RNG caps but no device capability, so every `dev_mmio_map`, `irq_register` or `dev_dma_map` fails `ERR_RIGHTS` before any root runs.
5. **TLS needs the time** (available once networking's `TlsSansIoPort`, its native-TLS validator amendment and `D5` land): native TLS validates a CA certificate with Root 14 against the `timed` interval after an authenticated Roughtime sample; before that sample exists only pinned-key connections succeed.

---

## 10. Design Targets and Measured Results

Measurements are captured by [`bench/alien_os/alienhal_bench.aln`](../../../bench/alien_os/alienhal_bench.aln) (`make bench-alienhal`; fast `--check` parity gate in `make test-os-hal`) and committed in [`bench/alien_os/alienhal_results.json`](../../../bench/alien_os/alienhal_results.json) against the C11 `-O3` (`gcc`, `noipa`) twin [`bench/alien_os/rivals/alienhal_c_ref.c`](../../../bench/alien_os/rivals/alienhal_c_ref.c). Unavailable hardware legs print `[SKIP]`.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../bench/alien_os/charts/alienhal_bench_dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../../../bench/alien_os/charts/alienhal_bench_light.svg">
    <img src="../../../bench/alien_os/charts/alienhal_bench_light.svg" alt="AlienOS HW-HAL x86-64 p50 Benchmark" width="390">
  </picture>
</p>

- **Policy roots** (targets: Root 5 `< 60 ns` native p50; Roots 14 and 24 `< 15 ns` native p50; Wasm32 `< 2 us`; note different call contracts on Roots 5 and 24 where Alien `-O2` folds constant-arg batch loops while C11 disables inlining via `noipa`, whereas Root 14 evaluates its varying timestamp range every iteration):
  - **Root 5 (`os-dev-dma-map-allowed-core`):** **0.09 ns** p50 / 0.15 ns p99 native `-O2` (`-O2` loop-folded; C11 `-O3` `noipa`: 11.20 ns); **316.63 ns** p50 / 379.93 ns p99 Wasm32 `-O2` under Node.js (**MET**).
  - **Root 14 (`os-time-cert-ok`):** **2.30 ns** p50 / 3.83 ns p99 native `-O2` (C11 `-O3` `noipa`: 2.43 ns); **54.28 ns** p50 / 57.71 ns p99 Wasm32 `-O2` (**MET**).
  - **Root 24 (`os-ej-blank-cert`):** **0.09 ns** p50 / 0.17 ns p99 native `-O2` (`-O2` loop-folded; C11 `-O3` `noipa`: 2.38 ns); **58.33 ns** p50 / 60.98 ns p99 Wasm32 `-O2` (**MET**).
- **`TimePage` (`AOSTP1`) 120-byte seqlock read** (targets: `< 25 ns` native p50 and `<= 1.0x` C11 `-O3`, no IPC; all three arms read the exact same canonical 120-byte `os.time/time-page-encode` buffer and return exact `utc_lo_ms`; symmetrically inlined on both Alien S2 and `static inline` C11 `-O3`):
  - **Typed Alien-S S2 seqlock reader leaf (`atomic-load-acq-u64`, x86-64 TSO path):** **1.41 ns** p50 / 1.54 ns p99 native x86-64 vs. inlined C11 `-O3` **1.70 ns** p50 / 2.56 ns p99 (**1.21x faster than C11 `-O3`**, **MET** by 17x vs. `< 25 ns`).
  - **Pure Alien `os.time/time-page-read-once`:** 101.89 ns p50 / 184.00 ns p99 (reference control-plane model).
- **NVMe 4 KiB QD1 synthetic CPU-only data-plane leaf** (target: driver CPU cost `<= 1.0x` C baseline; synthetic in-place queue/SQE/CQE CPU path; physical NVMe hardware leg reported when present):
  - **Typed Alien-S S2 NVMe ring leaf (`nvme_qd1_step_s2` in `bench/alien_os/alienhal_s2_leaves.aln`):** **38.58 ns** p50 / 43.20 ns p99 native x86-64 vs. fair inlined C11 `-O3` identical-validation mutable-struct baseline **46.96 ns** p50 (**1.22x faster than C11 `-O3`**, **MET**; bit-exact parity across Pure Alien, S2 leaf, and C11 `-O3` on 1-step, 4B-aligned 2-PRP, 70-step multi-wrap, 1,000-step, and 50,000-step batches plus Root 7 `ns_lbas=2^52` and negative checks).
  - **Pure Alien `os.hal_nvme` control-plane path** (immutable `NvmeQueueState` + PRP + Root 7 + 64-byte SQE + submit + CQE decode/match + `NvmeCqeMatch` proof): 405.99 ns p50 / 662.10 ns p99 (reference control-plane model).
  - **Real NVMe PCIe hardware latency leg:** `[SKIP]` (no real NVMe PCIe controller exposed in this environment).
- **Firmware table parsing** (targets: 64 KiB FDT parse at least as fast as C baseline; ACPI server table walk `< 50 us`):
  - **Typed Alien-S S2 ACPI 8-table semantic validator (`acpi_walk_s2` in `bench/alien_os/alienhal_s2_leaves.aln`, `RSDP` + `XSDT` + `MADT` + `MCFG` + `DMAR` + `FADT` + `HPET` + `SPCR`):** **0.30 us** p50 / 0.33 us p99 native x86-64 vs. C11 `-O3` single-pass semantic validator baseline **0.39 us** p50 / 0.65 us p99 (**1.30x faster than C11 `-O3`**, with exact parity on >1 KiB checksum tables, 16-RMRR DMAR, and all negative fixtures).
  - **Pure Alien `os.hal_acpi` control-plane path** (allocating immutable parsed table structs): **1.03 us** p50 / 1.50 us p99 native `-O2` (**MET** by 48x vs. `< 50 us`).
  - **Typed Alien-S S2 FDT 64 KiB validator/walker leaf (`fdt_walk_64k_s2` in `bench/alien_os/alienhal_s2_leaves.aln`, 65,536 B, 650 nodes, 1,947 props, `< 1%` `FDT_NOP`):** **11.81 us** p50 / 12.43 us p99 native x86-64 vs. fair SWAR C11 `-O3` single-pass scanner baseline **12.79 us** p50 / 19.84 us p99 (**1.08x faster than C11 `-O3`**, `fdt_le_1x_c = true`, **MET**; bit-exact `(nodes, props, checksum)` parity across Pure Alien, S2 leaf, and C11 `-O3` plus depth-32/33, `END`-only, two-root, overlapping `mem_rsvmap`, prop-chain, SWAR-tail, strings-OOB, and 4096/4097-property boundary checks).
  - **Pure Alien `os.hal_fdt/fdt-parse` control-plane path** (materializing a full immutable `FdtTree` with node/property maps): 177.37 us p50 / 428.28 us p99 (reference control-plane model).
- **Raw flash:** no AlienFS store in v1, so a `T1` boot reads only its boot slots and signed images; journal figures belong to the companion flash-journal design.
- **Footprint** (freestanding bare-metal `T0` ELF64 images from `examples/alien_os/hal/t0_freestanding_build.aln` plus hosted ELF64 module closure probes from `examples/alien_os/hal/build_hal.aln`, `20/20` profiles `pending=0`):
  - **`T0`/`T1` forbidden-module isolation:** **0 B** PCI/ACPI/IOMMU/USB/NVMe/crypto/UI (`denied_linked = 0`, `outside_allowlist = 0`, `symbol_violations = 0`, `undef_symbols = 0`) (**MET**).
  - **Bare-metal freestanding `T0` HAL image (`x86-64-none` / `aarch64-none`):** `x86-64-none` `.text = 8,015 B` (`7.83 KiB`), `.rodata+.data+.bss = 504 B` (`0.49 KiB`), worst-case static stack `136 B` (`63` leaves, `59` unpriv + `4` priv MIR); `aarch64-none` `.text = 9,772 B` (`9.54 KiB`), `.rodata+.data+.bss = 512 B` (`0.50 KiB`), worst-case static stack `256 B` (`64` leaves, `59` unpriv + `5` priv MIR). All three `T0` targets (`.text <= 24 KiB`, `.rodata+.data+.bss <= 8 KiB`, static stack `<= 4 KiB`) are **MET** on both architectures (**13/13** `targets_status` true). Hosted ELF64 module probe (`build_hal.aln --profile T0`) is retained separately as `hosted_probe_text_bytes = 912,576 B` / `hosted_probe_data_bytes = 181,776 B`.
  - **`T1` incremental budget over `T0`:** **OPEN** vs. `+48 KiB` `.text` / `+16 KiB` data target (hosted probe `T1` delta `1,127,872 B` `.text` / `233,928 B` `.data` before freestanding `T1` image assembly).
  - **Other hosted profile HAL linked deltas (`.text` / `.data`):** `BOOT-STAGE1` 334,368 B / 70,280 B; `T2` 1,715,040 B / 407,808 B; `T3-HW` 2,158,176 B / 511,632 B.
  - **`T3-Wasm` unshaken stripped closure (`--no-shake --wasm-compact --wasm-strip`):** 772,272 B raw / **248,707 B gzip** (~242.9 KiB); unstripped `build_hal.aln` HAL probe `code = 609,284 B`, `data = 8,068 B` (total `1,165,796 B`).

---

## 11. Verification Matrix

1. **Formal (`make verify-alienhal`, track `ahal-1`)**: `OsDevAccessExtracted` (byte-exact re-extraction of Appendix D's 28 roots), `OsDevAccessSafety` (`H1..H27`), `OsDevAccessObligations` (statement types and the Appendix C.7 witnesses `by decide`) and `AlienOsDevCert` (byte-exact `AOSH1` digests and manifest theorems), registered in `bench/verify/run_verify.aln`. Negative mutations (weakening a theorem, allowing an unremapped untrusted MSI, certifying a unit below `cert_from`, accepting a downgrade, dropping flash erase-offset alignment) must fail the gate. Validated for this revision (Section 1.3): Appendix D compiles under `--caps none --strict-types`; all 117 witness tuples hold; 112,000 mutation checks (28 batches of 4,000 random mutations; implication checks, exact checks where a theorem is an iff, accepting cases for every root) and 136,432 exhaustive small-domain checks (of Roots 8, 9 and 24 to 26; the time leg exercises Root 9, not Roots 10 and 11) found zero violations; `build/alien-lean` extracts all 28 roots with `_typed` companions; Lean 4.36.0 typechecks the extraction with `0 sorry`. The theorem files themselves are delivered by `ahal-1`.
2. **Adversarial access suite (`tests/os/run_os_dev_access_test.aln`)**: runtime parity of every root with its statement over random and boundary inputs, argument-swap mutations, `ACC_MAX_ID` edges, parity of Root 1 with `os-acc-chain-alive` (`[SKIP]` until `os.access` lands), JS safe-integer checks.
3. **Flash and `FsBackend` suite (`tests/os/run_alienhal_flash_test.aln`)**:
   - **Raw flash reads**: geometry and discovery (SFDP, JEDEC tables, a part above 16 MiB without 4-byte opcodes refused), reads with NAND ECC classification at board-map-fixed locations, the boot-slot reader racing other raw-flash reads, every program, erase and non-volatile register write refused before any command frame (asserted on the bus model), and `open-ro` on an unmounted `ALIENFS-STORE` reservation failing `ERR_RO`.
   - **Overwritable media**: the overwritable `FsBackend` legs (cut injection at write and flush boundaries, erase evidence, AlienFS rows, promotion, wipe reporting) belong to the drivers suite of item 4, since they need the device models of `ahal-6`.
   - The writable raw-flash journal's suite (cut injection inside every bus transaction, marginal visibility, repeated cuts and the Round 4 to 12 traces) is the companion flash-journal design's proof gate.
4. **Bus, platform and driver suites** (`tests/os/run_alienhal_bus_test.aln`, `tests/os/run_alienhal_platform_test.aln`, `tests/os/run_alienhal_drivers_test.aln`): every transducer against its model (`os.hal_sim_bus`, `os.hal_sim_plat`, `os.hal_sim_dev`); fuzzed DTB, ACPI tables, USB descriptors and NVMe completions (bounded, `ERR_CORRUPT`, no crash); isolation groups over synthetic topologies including disabled ACS controls and RID aliases; interrupt-storm quarantine; teardown ordering (no frame reclaimed before its group is fenced, reset and invalidated; timeouts leave frames pinned); a device write translated before an invalidation and delivered after it, including after a successful class reset and from a device model that ignores Bus-Master-Enable and sets Relaxed Ordering on its own, never lands in a reused frame; an installer paused between admission and publication while an ancestor revoke or an epoch bump runs, for each authority type (each waits on `InstallLock[group]`, so nothing is published after it); IPC moves and frees of pinned frames refused; IOVA overlap refused; a power transition racing a group teardown, a reserved submitter and a fault during `DRAINING`; an installer racing the lock-free quarantine latch (one atomic state-and-claims word, claims drained before the sweep, self-masking after a lost race); a watchdog reset during a stalled fence on a platform whose reset is not qualified (DMA grants refused at boot); a staged IPC move racing a pin; revoke and lease expiry remove mappings, vectors and IOVAs before returning; RMRR identity entries removed after hand-off; MSI-X pages never mapped.
5. **Broker suites**. `tests/os/run_alienhal_brokers_test.aln` (`ahal-4a`) covers the monotonic clock, the `TimePage` seqlock (including its compiled `D4b` Typed Alien-S seqlock reader/publisher test; the native SMP Arm64 weak-memory hardware race leg remains host-gated as noted in the status line), watchdog and reset cases. `tests/os/run_alienhal_auth_rng_test.aln` (`ahal-4b`) covers Roughtime, quorum, floor, RNG, consent and power-transition cases. Queued-input cases belong to the drivers suite. The cases: time downgrade, conflict, quorum with a faulty overlapping source and with missing replies (`r < f + 1`, no update), duplicate replies from one operator, serial floor updates and reboots against the persisted anchor, floor reset, advance-then-merge, Roughtime delegation, Merkle-path and dialect negatives, `TimePage` seqlock under concurrent updates, writer death and holdover expiry; RNG start-up and continuous test trips, one-use samples, independence classes, restore-generation change between generate and deliver; watchdog stale, duplicate and old-generation heartbeats, zombie-pet and trial negatives (trial armed on every boot, forged `GOOD` without a health token), a device-group quarantine that must not stop pets; `f` colluding operators that cannot move the floor anchor, two perfect consecutive samples that must merge, distinct operators with a shared key rejected, and a cut between anchor and floor updates; power admission races, consent expiry, minter restart, a display epoch change, a consumer restart and a lock fence racing a burn, two concurrent power requests, two releases racing for the DRBG state, a critical client restarted twice without answering (no second grace), the kernel-internal reset, a periodic pet racing the latch, a receipt invalidation between preflight and the latch, an unconfirmed final pet, a forced-path budget smaller than the fence time, the 500-microsecond and 1,000-ppm time-conversion cases of Section 5.2, a consent floor reset that tries to raise the floor (refused), a source failing health between the release check and copy-out on a profile without `D4g`, the Stage-1 seed credited once and never again in the boot, `TPM2` runtime output uncredited, an authenticated sample straddling a dynamic floor above true time (not clipped), opposite-sign endpoint errors for both queries and the Roughtime RTT, spawn grace for a client that never answers, and quiesce timeouts.
6. **Root-of-trust suite (`tests/os/run_alienhal_rot_test.aln`, `ahal-8`)**: separate TPM CRB and TIS models with every timeout and out-of-window buffers; OTP counter and slot burns interrupted at every bit (anchor selection falls back to the previous valid row, and a partly burned row is skipped); anchor slots refused without a program lock; program-lock and UDS-lock stickiness; an unlocked Stage-1 hand-off refused.
   - Sensor and input cases live in the drivers suite (`ahal-6`), which also owns the `AOSCP1` weak-memory test.
     - Sensors: permits that are expired, have a stale `power_epoch` or the wrong session, a torn page read, and revocation during a capture all refuse power-on, capture and delivery; captures admitted before revocation are discarded. Duplicate or stale power acknowledgements never match, `power-off-observed` drives exactly one transition, and `PowerLost` is sent once per epoch. Speaker flush answers `FLUSHED` only after older-generation submissions retired, and `UNKNOWN` on unqualified backends.
     - Input: `InputSnapshot` after attach, authorization and resync, with a request overtaken by a newer loss, `req_gen` from loss markers only, and the cut barrier racing a concurrent key-down; `ErrorRollOver` and short reports as loss markers; the bootstrap-candidate lane and re-election; the epoch-reset request, pair and acknowledgment, with stale paired records, the last retained record lost and retransmitted, and the watermark advertising the frozen tuple; sensor-lane retransmission, a `power-state` below the requested command frontier, and speaker flush aimed at a stale incarnation; short control reads, a parseable short reply followed by a failed Status Stage, and a stall during recovery; the acknowledgment of an empty retention range lost; loss markers before watermark advance for rate-limited releases; device-transition records and button edges ordered against events; `SeqReset` and `Inventory` after an `inputd` restart; observation intervals across coalescing; watermark drain; lock-bootstrap authorization.
     - Overwritable `FsBackend` (`ahal-6`): controller models (`os.hal_sim_dev`) with cuts at every write and flush boundary and arbitrary reordering between flushes; `TWO-PHASE` and `ATOMIC-UNIT-WRITE` erase evidence, including a controller qualifying only single-LBA atomicity with cuts in both passes and `MDTS` below one erase block; the AlienFS erase-evidence invariant after every cut; AlienFS v42 Rows 1 to 4 on these media, with zero writes for Rows 1 and 4; `promote-rw` refusing with zero writes after a token or attachment-generation change; logical versus physical wipe reporting, including a mirror whose old copy the FTL may retain, and a wipe whose own erase has not completed; a writable mount ended by a group reset (`ERR_STALE` until promoted again); a flush racing an outstanding write on another queue; and an unsupported NVMe revision or reserved `NABO` combination refusing writable mode.
     - Drivers: a power fence racing a fault between the last drain check and the first device write; an inherited VT-d unit with interrupt remapping enabled; a BAR that moves across a function reset (quarantined); an interrupt pending in the LAPIC when an ordinary revocation clears its entry (vector retired); an NVMe write whose completion was lost (not drained, so the erase waits); a repairing snapshot with no fresh report yet (`baseline_valid = 0`); a failed `SET_PROTOCOL` and a failed rollback; a TIS `responseRetry` after a long secret-bearing response (only replacement-transcript bytes); a paused respawn released after a group's fenced acknowledgment (refused by the transition latch); a queued NVMe command surviving an unmap (it can reach only a frame still mapped for its own group); an xHCI ring consumed without a doorbell (ownership published last, the first TRB of a TD after its later TRBs); a virtio notification racing `used_event`; revocation of a kernel NIC slot unmapping `nic_drv`'s ring alias; kernel NIC loans with the wrong group or the wrong lifecycle ticket (refused); NVMe transfers at the maximum PRP1 offset and each Identify boundary, `MDTS` below one erase block, a controller qualifying only single-LBA atomicity with cuts in both `TWO-PHASE` passes, and delayed DMA after queue retirement; xHCI short control reads, the endpoint-state recovery table, the initial EP0 packet size and the speed-dependent decoder; the command-free `DevOk` path; an endpoint that ignores its MSI-X mask and keeps writing its MSI address (blocked by the withheld EOI until the worker clears the remapping entries), a paused claimed installer, a non-interrupt quarantine, the handler-versus-worker interleaving on the withheld-EOI word, and a pending interrupt delivered right after the deferred EOI or racing vector reuse; a `LinkBackend` post credit acquired just before the quarantine latch; an xHCI two-segment event-ring wrap; a NOR part above 16 MiB without 4-byte opcodes (refused).
7. **Validator fixtures**: one jointly accepted `AOSP1`/`AOSBS1`/`AOSN1`/`AOSH1`/`AOSU1` fixture naming every principal, with negative cross-pairings, plus a mint vector for each rule, including wire version `1`, PIO or ADMIN rows for non-kernel domains, operations outside a kind's allowed set, static rows for dynamic domains, DMA windows inside `0xFEE00000..0xFEEFFFFF`, grants spanning two isolation groups, overlapping journal and store extents, journal geometry differing from the signed rows, critical or `SYSTEM-RESET` watchdog rows for drivers, receive-enabled driver principals, sensor rows that bind to no discovered sensor, name a holder other than `dom=16`, mismatch the board's LED wiring or claim `capture_cut_qualified` without board qualification (`V12`), DMA rows without `DMA_RESET_QUALIFIED = 1` or naming `dom=46`, a NIC kernel mapping-authority row on an unqualified platform and a watchdog reset path that mismatches the board map (both refused at bus-master enable), a kernel NIC row without `UNTRUSTED|NO-ATS`, a second NIC group on one board (refused in v1), a `T0` table without `AOSP1` holding only kernel rows and `os.init`'s watchdog and broker rows (admitted) and with any other row (refused), a `SERVICE` partition overlapping a slot or store extent (refused), a non-kernel grant of any kind on a broker-owned or platform control-plane class, more than 16 untrusted vectors on one designated CPU, untrusted x86 INTx, a driver without a watchdog row, an arming budget above the hardware maximum (refused), while a format budget above one hardware arming but within the trial deadline is a positive fixture, reserved registry IDs, and an `AOSH1` digest not matching `AOSU1.aosh1`. The demo digests are content-hash vectors; admission is what the joint fixture tests, including an admitted non-empty sensor row, the kernel NIC mapping authority, a grant bound to the wrong effective aperture, a signed `AOSU1.aosh1` cross-pair and wire version `4` as the immediate-predecessor rejection. That fixture is frozen in `ahal-1` once `D1`, `D3`, `D6` and `D7` freeze their encodings, a release gate rather than evidence for this revision.
8. **Modularity (`tests/os/run_os_hal_modularity_test.aln`)**: the closures of Section 3.1 as recursive import allowlists, one per base profile and per optional variant; forbidden-import probes; linked deltas, reported separately for the HAL modules and for the whole-system closure; and the zero-crypto-edit check. The Appendix D binary is scalar evidence, not a footprint measurement.
9. **Integration (`tests/os/run_alienhal_integration_test.aln`)**: live cross-subsystem integration suite exercising landed sibling AlienOS modules directly alongside HW-HAL across four legs (72 checks): (1) Joint `P7` desktop input and consent wire (`os.hal_xhci` + `os.hal_hid` + `os.hal_inputd` + `os.power_xn` with `os.input`, `os.display`, and `os.consent`), (2) Joint networking `LinkBackend` and hardware entropy (`os.hal_sim_dev` + `os.rng` with `os.net_entropy_hal`, `os.net_virtio`, `os.net_l2l3`, and `os.net_core`), (3) Joint Root-of-Trust and Stage-1/runtime TPM 2.0 keystore (`os.hal_tpm` TIS/CRB + `os.hal_rot_drv` + `os.hal_otp` + `os.hal_stage1` with `os.keystore_tpm_s1`, `os.keystore_tpm`, and `os.keystore_be`), and (4) Joint AlienFS overwritable storage (`os.hal_nvme` + `os.hal_sim_dev` + `os.hal_sim_flash` with `os.fs_wire`, `os.fs_log`, `os.fs_store`, and `os.fs_core`). Typed Alien-S leaves under `alien-ir-verify --strict-unpriv` (unprivileged) and the privileged AIR verifier (kernel) on x86-64 and AArch64 are covered in `tests/os/run_os_hal_leaf_test.aln`; live `/dev/kvm` and optional full-system emulator legs (`ALIEN_QEMU_SYSTEM_X64`, `ALIEN_QEMU_SYSTEM_A64`) are not yet wired into the runner.

Every runner is an executable `#!/usr/bin/env alien-run` script registered in a `make test-os-hal` target (shared append window), passes `make check-test-hygiene`, and takes future regressions into these family suites rather than per-round files. Each suite has a model-first gate (deterministic models only) and a hardware-ready gate (real leaves; for flash, `ahal-2b` plus `ahal-3`'s bus leaves). Compiling Appendix D establishes neither closures nor footprints; those come from the linked-delta gate.

---

## 12. Dependencies & Cross-Spec Coordination

- **`D1` AlienFS `afs-1` (owner `alien fs`, which owns `afs-1..afs-5`; ranges `32..47` and `64..2^20 - 1` ratified)**: `lib/os/access.aln` (`DomainState`, chain encoding), `ERR_CORRUPT`, a `timed`-owned floor object, and one domain registry agreed by AlienFS, the shell, boot/package, networking and HW-HAL. The registry covers:
  - `1..13`;
  - the shell's `14..17` (`15` retired, `17` ui-decode), with `18..31` reserved;
  - HAL `32..47`, and reserved `48..63`;
  - installed applications `64..2^20 - 1`;
  - dynamic domains `>= 2^20`, which AlienOS core has not yet defined (networking design Section 1.4; boot/package design), so HAL template rows stay unused until it does.

  The roots' `boot` input is the boot design's positive 52-bit `boot_index`, under its boot-identity rule (a hardware boot counter where one exists, else a best-effort sequence that can repeat after a storage rollback, and on a read-only `T1` board without a pre-boot write path on every boot, a stated residual for capability scoping). Nonce-bound objects stay separate. `ahal-1` freezes its demo rows against the ratified table.
- **`D2` AlienFS `afs-2`** (`FsBackend` freeze for v1's overwritable backends; AlienFS accepted items i and j for `afs-2-core-cow-log`, and item i now governs only the companion design): (a) the `not-issued`/issued token spelling; (b) `write-key-block` semantics (Section 6.5 rule 7); (d) replacing `ERR_INVAL` with a registry code; (e) an `fs-quiesce` entry point; (f) the `open-ro`/`promote-rw` mount protocol, with promotion only after the AlienFS read-only replay decides to write and never in a zero-write state; (g) `media-retains-erased-data` and `erase-completed` for overwritable media; (j) the exclusive `open-ro` token; (o) `is-range-erased-looking`, accepted by AlienFS, now used only by the companion design, since raw flash hosts no AlienFS store in v1 (Section 6.2). The raw-flash items (c `JOURNALED-ATOMIC`, h, i, k, l, m, n, and the raw-flash parts of f, g and j) move to the companion flash-journal design, whose writable mounts they gate.
- **`D3` Networking design** (adopted there, including the fault join): secure-time contract (its Sections 6.1/6.3), `LinkBackend` (Section 6.6; raw-IP links deferred), NIC data path and teardown order (Sections 7.1-7.2, matched by Sections 7.7-7.8 here), `net-quiesce`/`net-resume` (Section 7.5), `nic_drv = 46`, HW-HAL locks as rank 10. Accepted and adopted by the networking design (its Sections 0, 4.1, 7.1-7.2):
  - `K5` covers only AlienNet's locks; AlienFS rank-9 and HW-HAL rank-10 bounded waits follow their owners' rules.
  - The `fenced`/`lost` hand-back, with `lost` buffers never reused, and the Section 7.7 teardown order.
  - Posts `(ifc_epoch, buf_id, gen, iova, len)` and completions `(ifc_epoch, buf_id, gen, len)`, validated per queue; non-waiting post credits; NIC rings and buffers from the kernel device allocator under a kernel-held mapping authority, with no DMA authority for `nic_drv` (`K18`, its Section 7.1); the `native-vmm` geometry; a board-qualified stop and acknowledgment readback for a kernel-linked `T1` frame driver without an IOMMU.
  - Sync item: the networking draft's `LinkBackend` record (its Section 6.6) should list `post-credit-acquire` and `post-credit-release`, which its Section 7.1 already requires.
  - Confirmed by networking: the kernel's NIC mapping-authority row is the kernel's own device allocator, not a domain's `dma` authority, so HAL NIC boards mint NetCaps normally under its interim rule.
  - Release prerequisite: one joint `LinkBackend` fixture with all six members, the queue and ticket binding and the RX bare-frame maximum, so the two documents cannot drift.
  - The fault join of Section 7.7: its Section 7.2 lists the HAL fault request among its triggers, with the lifecycle ticket and planned quiesce superseding automatic restart. On the reference VMM (its Section 7.3) and on `T1`, a fault is terminal for the boot, so HAL automatic reattach is off there.
  - A `timed` (`33`) `AOSN1` row to on-link LAN time servers on UDP port 2002 (Roughtime); port 123 stays unused until NTS.

  Public time servers wait for networking's `ZONE-PUBLIC` proof. Its interim rule mints no NetCaps while any domain holds `dma` authority, which includes the `T3-HW` demo's `blk_drv` and `usb_drv`, so that demo runs without networking until `K18`'s device-backed designation lands. Landing both designs remains the gate for the joint mechanisms.
- **`D4` Compiler, OS and VMM tracks** (no HW-HAL edits to `src/` or kernel cores):
  - `D4a` Typed Alien-S privileged and ISA intrinsics: 8-bit and 16-bit checked MMIO accessors; x86-64 port I/O (8/16/32-bit), `rdmsr`/`wrmsr`, `cpuid`, `rdtsc`, `rdrand`/`rdseed` with the carry flag, `hlt`; AArch64 `mrs`/`msr` over an allowlist (`CNTVCT_EL0`, `CNTFRQ_EL0`, `CNTV_*`, `ICC_*_EL1`, `MPIDR_EL1`, `ID_AA64ISAR0_EL1`, `RNDR`, `RNDRRS`), `hvc #0`/`smc #0`, `wfi`, cache maintenance by VA, `dsb`/`isb`.
  - `D4b` S2 atomic slice operations for the `TimePage` seqlock and rings; `D4c` the `attrs (isr)` calling convention; `D4d` freestanding `x86_64-none`/`aarch64-none` targets and the AArch64 boot image.
  - `D4e` the AlienOS PAL for Ring-3 Alien drivers, including kernel-validated MMIO mapping handles callable from high-level Alien.
  - `D4f` per-domain disabling of direct counter access (`CR4.TSD` on context switch, `CNTKCTL_EL1`).
  - `D4g` a VMM-provided 128-bit, clone-unique, randomly chosen restore generation readable by the guest at any time (read-only MMIO register or shared page), rewritten on every warm reset or snapshot restore, plus a resume barrier (the generation change reaches the kernel before any guest thread runs, and the generation is readable atomically). It also needs an authenticated, generation-bound fresh-entropy handoff on restore and on warm reset (Section 5.3); without that the snapshot and warm-reset clone claims are withheld.
  - `D4h` kernel crash custody that excludes DMA-pinned frames until teardown completes, on every terminal path including `domain_fail` and failed recovery (Section 7.7).
  - `D4i` kernel changes owned by the OS core track: the kernel-held RNG health latch (Section 5.3), the five `dev_*` services, Root 4 inside `irq_register`, the role-exclusivity refusals in spawn, respawn and `cap_derive` (`V4`/`V4b`), the frozen-generation refusal in `dma_alloc_pinned`, the frame-reuse barriers and installed-authority registry of Section 7.3, role binding at domain creation (a role change needs a fresh generation with an empty capability inventory), `InstallLock[group]` with installer claims (one atomic state-and-claims word) against the lock-free quarantine latch, `FrameLock` with per-frame pins and loan records, the `DRAINING` admission latch (and `DRAINING -> QUARANTINING`), driver-independent heartbeat paths, qualified DMA-stopping reset sources (DMA grants refused otherwise), the receipt-burn transaction serialized with every receipt and target invalidator under the desktop's kernel leaf `PermitLock`, taken after the consumer's HAL guard, refusal of receive-enabled driver principals and of provenance-changing deliveries to drivers, the lease timer, and, listed so it has an owner, the AlienFS v42 freeze rule's denial of legacy `os.vfs` ramfs writes and of generic IPC or loopback deliveries that would change a frozen domain's provenance.
- **`D5` Crypto owners** (approved by the crypto owners for v1.8: Section 5.3, Root 17 and `V6`, with zero crypto edits; NTS deferred in v1, Section 5.2): a DRBG module (SP 800-90A construction of their choice) with instantiate/reseed/generate/zeroize, the AlienOS binding of `sys-random-bytes`, and for NTS AES-SIV-CMAC-256 (RFC 5297, the RFC 8915 mandatory AEAD) plus the TLS 1.3 exporter; confirmation of the health-test ownership split (Section 5.3). Roughtime needs nothing new.
- **`D6` Desktop shell** (adopted there; the desktop design cites HAL text verbatim): input router and consent manager `dom=14`; consent caps bound to arguments, minter generation and expiry (Root 28); `HidAuthorize` with the attach epoch; the media broker `dom=16` and its sensor interface; and the `AOSCP1` capture-permit page, renewed only from live presentation reports (its prerequisite `P6`). Adopted by the desktop design:
  - Root 28's display epoch.
  - `P6`: sensor commands with `cmd_id`, exact acknowledgements and `PowerLost`.
  - `P3` input half and `P7`: observation intervals, the drain-gated watermark, one global `in_seq` covering events, loss markers, snapshots and device-transition records, `seq_epoch` with `SeqReset` and `Inventory`, ordered button edges, `InputSnapshot` with `reason`, `req_gen` and the cut barrier, per-class authorization, rate limits, lock bootstrap, and the kernel-owned unlock-to-attachment authorization.
  - `P6` capture: the capture-admission cut and the signed `capture_cut_qualified` sensor bit.
  - `P8`: the kernel receipt-burn, serialized with every invalidator of the receipt or its target (lock fence, consumer or minter restart, display epoch change) under the desktop's kernel leaf `PermitLock`, taken after the consumer's HAL guard (`PowerResLock` for power, Section 5.4).
  - Adopted by the desktop design from its later rounds, provided here: the `request_id`-only resync request with `req_gen` from `inputd`; the epoch-reset request, pair (with the common tuple and `baseline_valid`) and acknowledgment with `adv_seen`, `retaining` and `retain_last` as retention, and the watermark's advertisement of the frozen tuple; the `P8` lock contract (`PermitLock` as a kernel leaf after the HAL guard); the indicator interlock with `indicator_takeover_qualified` and the speaker's `output_confined_qualified`; the bootstrap-candidate lane in `NEVER-UNLOCKED` and `LOCKED`, with authorization committed with the successful unlock; speaker flush with the target and acknowledging `speaker_incarnation`; `power-off-observed` as the raw report behind `PowerLost`; the tagged sensor-lane envelope, retransmission and `power-resync` with `cmd_frontier`.
  - Requested of the desktop design: HAL offers no sample-time lower bound (Section 7.5), so secure-label freshness must be its own protocol, tolerating input sampled before a label but first observed after it.

  The scanout half of `P3` belongs to the companion display-driver track.
- **`D7` Boot/package/keystore** (aligned with its SPINE-9 (a) to (q)):
  - Its SPINE-9(d) arms the trial watchdog on every boot (Section 5.4).
  - The expected `AOSH1` digest is bound in its signed release record (`AOSU1.aosh1`, after `aosd1`; boot event 12). The kernel checks the computed digest against it before minting any device capability or enabling device DMA, and on a mismatch does neither. An all-zero `AOSU1.aosh1` means a `T0`/`T1` image whose `AOSH1` is bound at build time inside the signed image, a joint rule stated in both designs.
  - Gap resolutions: boot control (`AOSC`) is written by Stage 1 through the board's qualified pre-boot storage service, else the board boots in a restricted mode with no update arming (a qualified raw-flash `BOOT-STAGE1` write path stays open); without RPMB, TPM 2.0 is the only hardware keystore backend in v1.
  - OTP: anchor slots exist only on boards with a program lock, in both designs; counter burning on lockless boards stays a denial-of-service residual. The boot design's v1 uses neither anchor slots nor the UDS transaction and never rotates OTP anchors, so no `TRUST-EPOCH` gap arises (Section 5.5); the canonical slot rows of Appendix B.5 serve later consumers.
  - TPM: per its per-command table, protected reads use bound HMAC sessions and policy-authorized writes, increments and locks use `B_idx` and exact-command `cpHashA`; responses are verified with the keystore's own keys, and any unauthenticated outcome freezes the object; the HAL transport claims availability only (Section 5.5). Stage 1 reads back `phEnable = 0` before every hand-off and halts otherwise, and resume never re-enables the platform hierarchy. Every platform reset path resets the TPM (board qualification, Section 5.4).
  - Stage-1 hand-off: the scrub-and-enter and TPM buffer-retirement leaves of Section 5.5 (its SPINE-9(m) and (n)), the `STAGE1-SEED` entropy channel, and the pre-entry DMA cut before the first secret-bearing TPM command (Section 7.1); provisioning or reset ceremonies only on boards with a qualified writable format target (Section 5.4); the `BootHandoff` (at most 262,144 B, each carrier qualified for that size) as the first boot module or the `/chosen` property `alienos,boot-handoff`, and the secret page as a second boot module or `alienos,boot-secrets` (Section 7.1).
  - Inherited DMA protection: the platform and Stage-1 contract of Section 7.1 (coverage, verified RAM excluded, in-flight DMA drained before the first verified payload byte is retained).
  - `BootHandoff` is the boot design's Appendix A record. HAL consumes `boot-index` with `boot-index-persistent` (the persistent logical counter with the root seed, else a best-effort sequence), `trial-deadline-ms`, `arming-budget-ms` and `format-budget-ms` (valued from the signed board map), the loaded-kernel descriptor (`kernel-entry`, `kernel-segments`) and the verified init ELF image for the Section 7.1 contract, and the counter bounds `svn-bound`, `recovery-bound` and `epoch-bound` for tooling. Its other fields (`anchors-committed`, `anchors-effective`, `bcb-pred-tag`, `bcb-pred`, the reset and `c3-*` fields, `device-id`, `lineage-id`) are the boot design's, and the record travels as the first boot module or the `/chosen` property `alienos,boot-handoff` (Section 7.1); the anchor rotation commit runs in Stage 1 under its ceremony writer, so no kernel writes the hardware anchor, and signed `T2`/`T3-HW` profiles require the Section 7.1 pre-entry DMA contract. On a phase-2 boot the format runs after `os.init` starts the storage and TPM drivers, with progress-driven pets and the trial deadline covering the format budget (Section 5.4).
  - The boot design defers a `T1` keystore in v1, so the `T1-Enc` demo is a HAL profile with no AlienFS store and no keystore. `SERVICE` partitions (its SPINE-9(p)) are admitted by `V7`; the kernel-internal reset of its SPINE-9(q) is Section 5.4's `kernel-reset`; the board map that the validators consult is part of the signed release image bound by its release record; `DMA_RESET_QUALIFIED` also means no device restarts DMA before the kernel's IOMMU setup; and CRB extents are pinned from the board map before Stage 1's first TPM command.
  - It is the consumer of `ahal-8`: keystore backend calls over `os.hal_tpm`/`os.hal_otp` (counters, the program lock), trial-boot watchdog hooks and `BOOT-STAGE1`. `ahal-8` publishes its API before `bpk-3` starts.

- **Shared append window (SSAW)**: `lib/os/sys.aln` (two error codes, five service names), `docs/os.md` Section 3.2, `bench/verify/run_verify.aln`, `Makefile` (`verify-alienhal`, `test-os-hal`), `docs/cli-and-tooling.md`, `docs/README.md`, `examples/alien_os/hal/build_hal.aln` (each track appends its emitter shard) and `tests/os/run_os_hal_modularity_test.aln` (each track appends the closure rows of its modules) are shared. HW-HAL edits there are append-only hunks, one commit per track, rebased after the AlienFS (`afs-1`) and networking (`anet-1`) hunks, never rewriting another track's lines; they are not exclusive ownership. Each hunk belongs to the track that adds the module it covers (the modularity rows and emitter shard of a module go with that module's track), and hunks merge in the track dependency order of Section 13, after `ahal-2a` (on which every module track depends) creates the two shared HAL files. Initial hunks belong to `ahal-1` (`bench/verify/run_verify.aln`, the `verify-alienhal` Makefile target, `docs/cli-and-tooling.md`) and `ahal-2a` (`lib/os/sys.aln` error codes and service names, `docs/os.md` Section 3.2, the `test-os-hal` target); the `docs/README.md` entry lands with this design.

---

## 13. Partitioned Tracks (Exclusive Files Plus Shared Hunks)

- **`ahal-1-proven-dev-lean`:**
  - **Deps:** `D1`
  - **Owned Files:** `lib/os/dev_access.aln`, `lib/os/dev_profiles.aln`, `lib/os/dev_cert.aln`, `lib/os/dev.aln`, `bench/verify/os/{OsDevAccessExtracted,OsDevAccessSafety,OsDevAccessObligations,AlienOsDevCert}.lean`, `tests/os/run_os_dev_access_test.aln`
- **`ahal-2a-core-api`** *(API freeze)*:
  - **Deps:** `ahal-1`, `D4a`
  - **Owned Files:** `lib/os/hal_types.aln`, `lib/os/hal_leaf.aln`, `lib/os/hal_core.aln`; creates the shared `examples/alien_os/hal/build_hal.aln` and `tests/os/run_os_hal_modularity_test.aln`
- **`ahal-2b-flash`** *(v1: raw-flash reads, the boot-slot reader and the RAM test backend; the writable journal follows the companion flash-journal design and its proof gate)*:
  - **Deps:** `ahal-2a`, `ahal-3`, `D2`
  - **Owned Files:** `lib/os/hal_flash.aln`, `lib/os/hal_sim_flash.aln`, `tests/os/run_alienhal_flash_test.aln`
- **`ahal-3-embedded-bus`** *(polled first; interrupt-driven after `ahal-5`)*:
  - **Deps:** `ahal-2a`, `D4a`, `D4b`, `D4c`, `D4d`
  - **Owned Files:** `lib/os/hal_{uart,spi,i2c,gpio,dma,spinor,spinand}.aln`, `lib/os/hal_sim_bus.aln`, `examples/alien_os/hal/hal_emit_bus.aln`, `examples/alien_os/hal/README.md`, `tests/os/run_alienhal_bus_test.aln`
- **`ahal-4a-time-power`:**
  - **Deps:** `ahal-1`, `ahal-2a`, `D4a`, `D4b`, `D4f`
  - **Owned Files:** `lib/os/time.aln`, `lib/os/power.aln` (watchdog, reset), `tests/os/run_alienhal_brokers_test.aln`
- **`ahal-4b-auth-rng`:**
  - **Deps:** `ahal-4a`, `D2`, `D3`, `D4g`, `D5`, `D6`
  - **Owned Files:** `lib/os/time_auth.aln`, `lib/os/rng.aln`, `lib/os/power_xn.aln` (consented transitions and quiesce), `examples/alien_os/web_hal_bridge.mjs`, `tests/os/run_alienhal_auth_rng_test.aln`
- **`ahal-5-platform-iommu`:**
  - **Deps:** `ahal-2a`, `D4a`, `D4d`, `D4i`
  - **Owned Files:** `lib/os/hal_{fdt,acpi,pci,iommu,gic,psci}.aln`, `lib/os/hal_sim_plat.aln`, `examples/alien_os/hal/hal_emit_plat.aln`, `tests/os/run_alienhal_platform_test.aln`
- **`ahal-6-ring3-drivers`** *(also the overwritable `FsBackend` legs and the joint NIC fault-join cases)*:
  - **Deps:** `ahal-5`, `D2`, `D3`, `D4b`, `D4c`, `D4e`, `D4h`, `D4i`, `D6`
  - **Owned Files:** `lib/os/hal_{nvme,xhci,hid,sensor,inputd}.aln`, `lib/os/hal_sim_dev.aln`, `examples/alien_os/hal/hal_emit_drv.aln`, `tests/os/run_alienhal_drivers_test.aln`, `tests/os/run_alienhal_integration_test.aln`
- **`ahal-7-bench`:**
  - **Deps:** `ahal-2b`, `ahal-3`, `ahal-4a`, `ahal-4b`, `ahal-5`, `ahal-6`, `ahal-8`
  - **Owned Files:** `bench/alien_os/alienhal_bench.aln`, `bench/alien_os/alienhal_results.json`, responsive benchmark SVGs
- **`ahal-8-rot`** *(API published before `bpk-3`; `D7` is a release integration gate, not a build edge)*:
  - **Deps:** `ahal-2a`, `D4a`, `D4d`
  - **Owned Files:** `lib/os/hal_stage1.aln` (`stage1-scrub-and-enter`, `tpm-retire-buffers`), `lib/os/hal_tpm.aln`, `lib/os/hal_otp.aln` (freestanding), `lib/os/hal_rot_drv.aln` (runtime adapters), `tests/os/run_alienhal_rot_test.aln`


### 13.1 Wave Plan: Recorded Deferrals (Maintainer Decision After Escalation)

The design review stopped after Round 18 (19 rounds) under `docs/design-review.md`, and the maintainer approved v1.19 after escalation. The findings below are accepted into the wave plan: each states the invariant the design commits to, the test that checks it, and the owning track. Each is to be settled by spike or test in wave 1 of its track.

- **Inherited VT-d takeover (A H3, B M8):**
  - **Invariant:** Inherited DMAR structures stay reserved until the switch and its invalidations complete; an inherited enabled invalidation queue is drained (`IQH = IQT`), disabled (`QIES = 0`), re-pointed and re-enabled; `CFI` is cleared with `GSTS.CFIS = 0`; vectors pending at a CPU are retired by the vector rule (Section 7.7)
  - **Test:** Platform suite: inherited tables in reclaimable RAM, an inherited queue with pending descriptors
  - **Track:** `ahal-5` spike
- **RMRR exceptions beyond USB (A M16):**
  - **Invariant:** Every RMRR identity map is removed before its requester is attached to a driver domain, or that requester is never attached
  - **Test:** Platform suite: a non-USB RMRR requester
  - **Track:** `ahal-5`
- **NIC ring backing release (A H4, C M1):**
  - **Invariant:** Ring backing pages are released only after both the CPU-alias shootdown (a `DevInstalled` kind `3` entry with its target generation) and the qualified IOMMU barrier complete, in either order
  - **Test:** Drivers suite: both retirement orders
  - **Track:** `ahal-6` spike
- **`P7` input wire (B M4-M5, A M3):**
  - **Invariant:** A repairing snapshot never stalls the global lane and never takes a baseline from state after its own cut; wheel deltas coalesce only at one position, with a bounded coalescing delay and a reserved control-lane share
  - **Test:** Joint `P7` fixture with the desktop owners (landed in `tests/os/run_alienhal_integration_test.aln` Leg 1 alongside `tests/os/run_alienhal_drivers_test.aln`)
  - **Track:** `ahal-6`
- **`LinkBackend` contract (B M6, C M3, A M5):**
  - **Invariant:** `LinkBackend` is the networking design's static frame-driver module (`rx-prefix = 0`, `rx-span = 1,514`, pre-DMA oversize drop, completion after emission or a certified drain bound); an unqualified backend leaves the interface down
  - **Test:** Joint `LinkBackend` fixture with the networking owners (landed in `tests/os/run_alienhal_integration_test.aln` Leg 2 alongside `tests/os/run_alienhal_drivers_test.aln`)
  - **Track:** `ahal-6`
- **`T0` closure, footprint and `BOOT-STAGE1` reads (B M7, C M2):**
  - **Invariant:** `T0` links only read-only flash command modules (`os.hal_flash_ro`) with `0 B` forbidden modules; `BOOT-STAGE1` reads raw flash through the boot design's pre-boot storage service; freestanding bare-metal `T0` images (`examples/alien_os/hal/t0_freestanding_build.aln`) now meet all three `T0` budgets on both `x86-64-none` (`8,015 B` `.text`, `504 B` data, `136 B` static stack) and `aarch64-none` (`9,772 B` `.text`, `512 B` data, `256 B` static stack)
  - **Test:** Modularity suite (`tests/os/run_os_hal_modularity_test.aln`), freestanding `T0` suite (`tests/os/run_os_hal_freestanding_t0_test.aln`), and `bench/alien_os/alienhal_bench.aln`
  - **Track:** `ahal-2a`, `ahal-3`, `D4d` (CLOSED for `T0`)
- **Trap outcome composition (A M1):**
  - **Invariant:** A flush reports its own Root 23 class and the aggregate of its covered writes separately, and a broker-only veto after a burn is `DevErrReset`
  - **Test:** ABI fixture
  - **Track:** `ahal-2a`
- **Time freshness and holdover (A M4):**
  - **Invariant:** An authorization uses an interval no older than its holdover bound at the moment it is applied; holdover expiry relabels an interval only to a quality whose floor does not exceed its upper bound
  - **Test:** Auth/RNG suite
  - **Track:** `ahal-4b`
- **`AOSH1` identity (A M6):**
  - **Invariant:** `AOSH1` identifies the policy rows; the board map is bound per release by the boot design, and the two together, not `AOSH1` alone, identify the validated physical map
  - **Test:** Validator fixture
  - **Track:** `ahal-1`
- **Wipe claims (A M7):**
  - **Invariant:** An erase completion certifies only the erase it names; physical destruction also needs non-retention, which FTL media never claim without board qualification
  - **Test:** Drivers suite
  - **Track:** `ahal-6`
- **Kernel-resident watchdog liveness (A M8):**
  - **Invariant:** On profiles without a `powerd` process, Root 19's `powerd` term is the kernel-resident power broker's own tick, which a stalled kernel cannot report
  - **Test:** Brokers suite
  - **Track:** `ahal-4a`
- **`STAGE1-SEED` boundary (A M13):**
  - **Invariant:** Exactly 32 bytes on the authenticated secret page, kind `6`, once per boot; wrong kind, origin or length is uncredited
  - **Test:** Root-of-trust suite
  - **Track:** `ahal-8`
- **TPM retirement failure (A M14):**
  - **Invariant:** A failed buffer retirement halts Stage 1 before any hand-off
  - **Test:** Root-of-trust suite
  - **Track:** `ahal-8`
- **Non-core: read-only store assumption in the boot design (B M9, A M10):**
  - **Invariant:** HAL v1 has no raw-flash AlienFS store; the boot design's `T1` closure drops it (`D7` sync item)
  - **Test:** Joint negative `T1` fixture
  - **Track:** `ahal-8` with boot/package
- **Non-core: failed posted-write retirement (A M9):**
  - **Invariant:** The normal class shutdown runs only after a successful qualified readback; otherwise the forced path
  - **Test:** Drivers suite
  - **Track:** `ahal-6`
- **Non-core: phase-2 viability (A M11):**
  - **Invariant:** The boot design checks phase-2 viability before its destructive cut
  - **Test:** Joint fixture
  - **Track:** boot/package
- **Non-core: xHCI slot retirement (A M12):**
  - **Invariant:** Rollback retires a slot only with `Disable Slot`; `Reset Device` alone never frees it
  - **Test:** Drivers suite
  - **Track:** `ahal-6`
- **Fractional entropy credits (`ahal-1` code review; maintainer-delegated decision):**
  - **Invariant:** v1's validator admits raw noise sources only with whole-bit credits (`H = 1..8` bits per sample, Section 5.3); a fractional credit is refused until a conservative fractional cutoff is specified and tested
  - **Test:** Validator fixtures (`V6`)
  - **Track:** `ahal-4b`

Round-18 LOW findings stay in the review record.
---

## Appendix A: Normative Structs & Field Ranges

```lisp
;; Device capability slot (kernel CapTable; slot-id never reused).
(struct DevCapRecord
  (slot-id i64) (cap-kind i64) (parent-slot-id i64) (parent-slot-epoch i64) (depth i64)
  (boot-id i64) (owner-dom i64) (owner-gen i64) (dev-id i64) (dev-epoch i64) (slot-epoch i64)
  (dev-class i64) (op-mask i64) (flags i64) (win-index i64) (win-off i64) (win-len i64)
  (irq-count i64) (iova-lo i64) (iova-hi i64) (lease-exp i64) (active bool))

;; Installed authority registered under the slot that authorized it (Section 7.3).
(struct DevInstalled
  (slot-id i64) (slot-epoch i64)
  (kind i64)                       ;; 0 MMIO mapping, 1 bound vector, 2 IOVA mapping,
                                   ;; 3 CPU alias of a kernel NIC ring in a driver domain
  (target-dom i64)                 ;; kind 3: the driver domain (46); otherwise the slot holder
  (target-gen i64)                 ;; generation of target-dom when the entry was installed (Section 13.1)
  (base i64) (len i64))

;; Boot policy rows (os.dev_profiles), encoded into AOSH1 (Appendix B.1).
(struct DevGrantSpec
  (dom-id i64) (grant-id i64) (untrusted bool) (cap-kind i64) (dev-class i64)
  (match-kind i64)                 ;; 0 PCI-CLASS, 1 PCI-ID, 2 DT-COMPAT, 3 ACPI-HID, 4 STATIC
                                   ;; canonical fields per kind: PCI-CLASS and PCI-ID: match_a class or
                                   ;; vendor << 16 | device, match_b BDF; DT-COMPAT: match_str compatible,
                                   ;; match_a reg base; ACPI-HID: match_str HID, match_a UID; STATIC:
                                   ;; match_a physical base, match_b size; every unused field zero
  (match-str str) (match-a i64) (match-b i64)   ;; PCI: match-a class code or vendor<<16|device,
                                                ;; match-b 2^32 | seg<<16 | bus<<8 | dev<<3 | fn
  (op-mask i64) (win-index i64) (win-off i64) (win-len i64)
  (irq-count i64) (iova-lo i64) (iova-hi i64) (flags i64))
(struct BrokerGrantSpec
  (dom-id i64)                     ;; 0 = template for dynamic untrusted domains
  (broker i64)                     ;; 1 TIME, 2 RNG, 3 INPUT, 4 POWER
  (op-mask i64) (flags i64) (quota i64))
(struct TimeSourceSpec
  (src-id i64) (kind i64)          ;; 1 RTC, 2 NTS, 3 ROUGHTIME, 4 HOST-CLOCK, 5 BUILD-FLOOR
  (quality-cap i64) (operator i64)  ;; operator: independent operator ID (0 = none); one reply per operator
  (max-drift-ppm i64) (host str) (port i64)
  (dialect i64)                    ;; Roughtime VER value sent and required; 0 for other kinds
  (pubkey str))
(struct EntropySourceSpec
  (src-id i64) (kind i64) (indep-class i64) (credit-milli i64)   ;; kind 1..10 as Section 5.3 (9 RESTORE-SEED, 10 STAGE1-SEED)
  (rct-cutoff i64) (apt-cutoff i64) (apt-window i64))
(struct WdtClientSpec
  (dom-id i64) (period-ms i64) (grace-ms i64) (critical bool) (action i64))
(struct StorePartSpec
  (part-id i64) (dom-id i64) (grant-id i64) (nsid i64) (media-id str)
  (offset i64) (size i64) (erase-blk i64) (prog-unit i64) (ppage i64)
  (evidence i64)                   ;; 0 NONE, 1 SILICON-ATOMIC, 2 JOURNALED-ATOMIC, 3 TWO-PHASE,
                                   ;; 4 ATOMIC-UNIT-WRITE, 5 V42-INVALIDATE
  (role i64)                       ;; 1 ALIENFS-STORE, 2 BOOT-IMAGE, 3 HAL-RESERVED, 4 SERVICE
  (wp-lo i64) (wp-hi i64)
  (geom-a i64) (geom-b i64))       ;; raw-flash store: n_logical, 0; HAL-RESERVED: N_j, jseg_blocks; else 0, 0
(struct PlatConstSpec (key i64) (value i64))
(struct SensorSpec
  (sensor-id i64) (dom-id i64) (grant-id i64)
  (kind i64)                       ;; 1 SENSOR (camera, microphone), 2 SPEAKER
  (led-class i64)                  ;; 0 NONE, 1 SOFTWARE, 2 HARDWIRED
  (flags i64))                     ;; bit 0 capture_cut_qualified, bit 1 indicator_takeover_qualified,
                                   ;; bit 2 output_confined_qualified (SPEAKER only); see Section 5.6

;; Broker and journal state.
(struct TimeState
  (boot-id i64) (quality i64) (base-mono-us i64) (utc-lo-ms i64) (utc-hi-ms i64)
  (floor-ms i64) (drift-ppm i64) (epoch i64))
(struct RngSourceState
  (src-id i64) (healthy bool) (rct-count i64) (apt-count i64) (apt-pos i64) (apt-ref i64)
  (credited-milli i64))
;; Raw-flash journal state, used by Roots 24-25 and the companion flash-journal design.
(struct FlashBlockState
  (logical i64) (phys i64) (state i64) (cert-from i64))   ;; state 0 FRESH, 1 OPEN, 2 PENDING, 3 BAD
(struct JournalRecord
  (kind i64) (seq i64) (blk i64) (a i64) (b i64) (payload str))   ;; seq 1..2^48 - 1; kinds 1..10
```

- **Ranges**: IDs and epochs `1..ACC_MAX_ID`, with exactly three sentinels: `dom-id 0` only in template broker rows, `grant-id 0` only on kernel partitions (`dom-id 1`, `V7`), and `operator 0` only on non-`AUTH` time rows; offsets, lengths, quotas and windows `0..ACC_MAX_ID` and within their wire width (Appendix B.1); `op-mask 0..63`; device-grant `flags 0..31`, broker-grant `flags 0..63`; `irq-count 0..2048`; `credit-milli 0..65,535`; `indep-class 1..255`; `period-ms 1..86,400,000`, `grace-ms 0..86,400,000`; `max-drift-ppm 0..999` (so the upper-side rate of Section 5.2 stays within Root 13's `0..1000`); `dialect 0..2^32 - 1`; `operator 0..2^32 - 1`; `pubkey` exactly 32 bytes (zero when unused); `media-id` exactly 16 bytes (zero means unpinned, allowed only for partitions that are never writable); `host` at most 253 bytes; `match-str` at most 128 bytes; raw-flash partitions at most 16,384 erase blocks.
- **Platform constants** (`PlatConstSpec.key`): `1 BUILD_FLOOR_MS`, `2 FLOOR_JUMP_MAX_MS` (`<= 31,536,000,000`), `3 WDT_TIMEOUT_MS` (`1,000..600,000`, at most the hardware maximum), `4 WDT_PET_MS` (`< WDT_TIMEOUT_MS / 2`), `5 INPUT_ROUTER_DOM`, `6 SHELL_DOM`, `7 DYN_DOM_BASE` (`2^20`), `8 DESKTOP` (`0`/`1`), `9 ACPI_S5_SLP_TYPA` and `10 ACPI_S5_SLP_TYPB` (`0..7`), `11 TIME_HOLDOVER_MS`, `12 IRQ_STORM_PER_MS` (`1..65,535`), `13 RNG_RESEED_MS`, `14 HID_BOOT_AUTHORIZE` (`0`/`1`), `15 RNG_APT_STANDARD` (`0`/`1`), `16 DMA_RESET_QUALIFIED` (`0`/`1`: every reset source of the platform is qualified to stop and drain all DMA, and no device restarts DMA before the kernel's IOMMU setup, Section 5.4; absent means `0`).

### A.1 Frozen HAL Core Types (`ahal-2a`)

`lib/os/hal_types.aln` (pure, `--caps none --strict-types`, imports `result` only) and `lib/os/hal_core.aln` freeze these types; later tracks extend them only by appending variants, records or fields through a design amendment. `DevInstalled` above gained `target-gen` so a CPU-alias shootdown acknowledgment names the exact driver generation it retired. Amendment (amended in `ahal-5`, purely additive): appends companion record `PlatformOpsBound` wrapping the untouched frozen 13-field `PlatformOps` with `cpu-on-begin-bound` `(fn (i64 i64 i64) DrvState)`, and `DrvStep` states the empty `drv-continue` WaitEvent rule (Section 3.3).

```lisp
;; DevOutcome (Section 4.2): payload (tag error_token value diag), tags 0..3 as lib/os/dev.aln.
(data DevValue (DvNone) (DvInt (v i64)) (DvBytes (v str)) (DvInterval (lo i64) (hi i64)))
(data DevOutcome
  (DevOk (value DevValue) (diag i64)) (DevErrClean (token str) (diag i64))
  (DevErrReset (token str) (diag i64)) (DevErrIndeterminate (token str) (diag i64)))

;; BusOp (Section 3.3): win 0..5 (a register window the adapter mapped; on x86-64 a window may be a port-I/O
;; window, such as 0xCF9 or PM1 control, run by the PIO leaves); off 0..2^52 - 1 aligned to width; width 1, 2, 4,
;; 8 bytes; tag 0..65535; lo, hi the 32-bit halves of a raw value (hi = 0 below width 8); Fence kind 1
;; store-release, 2 load-acquire, 3 full; WaitEvent kind 1 IRQ, 2 COMPLETION, 3 POLL with a relative budget of
;; 1..2^32 - 1 us; DelayUs 1..1,000,000 us; DmaSync iova + len <= 2^52 - 1, len >= 1, dir 1 TO-DEVICE,
;; 2 FROM-DEVICE, 3 BIDIR; FwCall one SMCCC call (PSCI SYSTEM_RESET, SYSTEM_OFF, CPU_ON) through conduit 1 HVC
;; or 2 SMC, fid 0..2^32 - 1, arguments 0..2^52 - 1, its x0 result returned as EvRead of tag.
(data BusOp
  (MmioRd (win i64) (off i64) (width i64) (tag i64))
  (MmioWr (win i64) (off i64) (width i64) (lo i64) (hi i64))
  (Fence (kind i64)) (WaitEvent (kind i64) (deadline-us i64)) (DelayUs (us i64))
  (DmaSync (iova i64) (len i64) (dir i64))
  (FwCall (conduit i64) (fid i64) (x1 i64) (x2 i64) (x3 i64) (tag i64)))

;; DevEvent: start, read result (tag, lo, hi), interrupt (vector 0..2047), expired wait of kind 1..3,
;; completion (id 0..2^52 - 1, status 0..2^32 - 1), fault seen by the adapter (cause 1 quarantine latch,
;; 2 bus or IOMMU fault, 3 power-fail warning, 4 deadline, 5 reset; 1..255).
(data DevEvent (EvStart) (EvRead (tag i64) (lo i64) (hi i64)) (EvIrq (vec-idx i64)) (EvTimeout (kind i64))
  (EvComplete (id i64) (status i64)) (EvFault (cause i64)))

;; Transducers: (DrvState, DevEvent) -> DrvStep; out is meaningful once done.
;; A non-terminal DrvStep with ops = nil (empty drv-continue) leaves the outstanding WaitEvent and its original deadline armed.
(struct DrvState (phase i64) (words (vec i64)) (bytes str))
(struct DrvStep (state DrvState) (ops (list BusOp)) (done bool) (out DevOutcome))

;; Interface records (Section 3.2): data plus pure transducer functions, no stored effects.
(struct FlashChip                  ;; Sections 6.2-6.4; read-only in v1
  (media i64) (jedec-id i64) (density i64) (erase-blk i64) (prog-unit i64) (ppage i64) (addr-bytes i64)
  (has-4b-ops bool) (part-flags i64) (ecc i64) (max-read-us i64) (unique-id str) (read-only bool)
  (id-begin (fn () DrvState)) (read-begin (fn (i64 i64) DrvState)) (step (fn (DrvState DevEvent) DrvStep)))
(struct ClockSource                ;; Section 5.2
  (kind i64) (freq-hz i64) (counter-bits i64) (err-us i64) (qualified bool) (wall bool) (quality-cap i64)
  (max-drift-ppm i64) (read-begin (fn () DrvState)) (step (fn (DrvState DevEvent) DrvStep)))
(struct WatchdogOps                ;; Section 5.4
  (kind i64) (min-timeout-ms i64) (max-timeout-ms i64) (readback bool)
  (arm-begin (fn (i64) DrvState)) (pet-begin (fn () DrvState)) (readback-begin (fn () DrvState))
  (step (fn (DrvState DevEvent) DrvStep)))
(struct PlatformOps                ;; Sections 5.4 step 7, 7.1, 7.6; frozen 13-field layout untouched
  (arch i64) (reset-methods i64) (off-methods i64) (psci-conduit i64) (psci-version i64) (slp-typa i64)
  (slp-typb i64) (dma-reset-qualified bool) (cpu-count i64)
  (reset-begin (fn (i64) DrvState)) (off-begin (fn (i64) DrvState)) (cpu-on-begin (fn (i64 i64) DrvState))
  (step (fn (DrvState DevEvent) DrvStep)))
(struct PlatformOpsBound           ;; Section 7.6; companion record appended in ahal-5 (purely additive)
  (base PlatformOps) (cpu-on-begin-bound (fn (i64 i64 i64) DrvState)))
(struct SensorOps                  ;; Section 5.6
  (sensor-id i64) (kind i64) (led-class i64) (flags i64)
  (power-on-begin (fn (i64 i64) DrvState)) (power-off-begin (fn (i64) DrvState))
  (capture-begin (fn (i64) DrvState)) (led-set-begin (fn (i64) DrvState)) (led-readback-begin (fn () DrvState))
  (step (fn (DrvState DevEvent) DrvStep)))

;; LinkBackend (Sections 7.8, 13.1): the networking design's static frame-driver module, not a record.
;; rx-prefix 0, rx-span 1,514; quals bit 1 pre-DMA oversize drop, 2 completion after emission, 4 certified
;; drain bound (with drain-bound-us >= 1); qualified iff layout, bit 1 and (bit 2 or bit 4); unqualified: down.
(struct LinkQual (rx-prefix i64) (rx-span i64) (quals i64) (drain-bound-us i64))
```

- **Record encodings**: `FlashChip.media` `1` SPI-NOR, `2` SPI-NAND; `part-flags` bits `1` `reprog_ok`, `2` `erase_no_rev`, `4` `erase_monotone`, `8` `unlimited_partial_program`; a NOR part above 16 MiB needs `addr-bytes = 4` and declared 4-byte opcodes. `ClockSource.kind` `1` TSC, `2` ARM-GENERIC, `3` HPET, `4` ACPI-PM, `5` HOST-MONO, `6` RTC, `7` HOST-WALL, with `quality-cap` `0` for monotonic sources and `1` (`2` only for `HOST-WALL`) for wall sources. `WatchdogOps.kind` `1` SBSA, `2` SP805, `3` BCM2835-PM, `4` I6300ESB, `5` HOST-WORKER, timeouts inside `1,000..600,000` ms. `PlatformOps.arch` `1` x86-64, `2` aarch64, `3` wasm32; `reset-methods` bits `1` PSCI, `2` FADT `RESET_REG`, `4` `0xCF9`, `8` triple fault, `16` VMM port; `off-methods` bits `1` PSCI, `2` `SLEEP_CONTROL_REG`, `4` PM1 control, `8` VMM port (ACPI power-off needs `slp-typa`); `cpu-on-begin` retains its frozen 2-arg `(mpidr entry)` signature inside the untouched 13-field `PlatformOps` (PSCI returns clean `ERR_NOSYS`, 0 ops); companion record `PlatformOpsBound` (amended in `ahal-5`, purely additive) wraps `base` (`PlatformOps`) and `cpu-on-begin-bound` `(mpidr entry ctx-id)` where the caller (kernel CPU table) supplies a fresh, monotonic, non-reused `ctx-id` in `1..2^32 - 1` (`0` refused), passed as PSCI `context_id` and echoed by the secondary as `EvComplete.status` (checked as `attempt-id`). `SensorOps` follows `SensorSpec` (`kind`, `led-class`, `flags`).
- **Core registry** (`lib/os/hal_core.aln`):
  - Isolation-group states `0 DETACHED`, `1 RUNNING`, `2 DRAINING`, `3 QUARANTINING`, `4 FENCED` (teardown complete behind a qualified barrier; only respawn leaves it), `5 DEAD` (no barrier or a timeout: frames stay pinned until platform reset); one fence owner per group; quarantine causes `1` IOMMU fault, `2` device fatal, `3` watchdog miss, `4` interrupt storm, `5` ring invariant, `6` planned (only through the planned fence), `7` BAR moved, `8` unmatched completion.
  - Teardown runs in acknowledged phases (Sections 5.4, 7.7): a fault fence stops the driver and requests the interrupt clear (`PH-IRQ`); a planned fence first unmaps the driver's MMIO with a TLB shootdown, stops it and issues the configuration readback (`PH-READBACK`), runs the normal class shutdown only after a qualified readback (`PH-SHUTDOWN`), and takes the forced path otherwise. `cleared` and the single deferred EOI are published only when the worker acknowledges the completed remapping clear and handler drain, which then sweeps, clears bus mastering and aborts the context (`PH-SWEPT`). Respawn keeps the group `FENCED` and non-admitting (`PH-ENABLING`) until the fresh context of the new attachment generation is acknowledged.
  - Reservations are registry tickets bound to the attachment generation: the transducer driver and the completion both name the ticket, so draining runs only admitted work and an old attachment's completion is `ERR_STALE`. The power latch holds the live request ticket for the rest of the boot; drain and the planned fence name it.
  - `V4c`: a non-kernel slot is held by the live generation of the domain driving its device's attached group, and the kernel NIC DMA authority is never derived. Deriving a child slot is admitted by Root 6 against the live parent. Installation authorizes with Roots 1 and 2 plus Root 3 (MMIO), Root 4 (vector) or Root 5 (IOVA, with `dev-dma-freeze(dom, gen)` marking that generation's caller-private frames frozen); a kind 3 alias needs the kernel's durable NIC DMA slot with `MAP`, the live driver generation and an installed ring mapping of the same slot epoch and length. Each bound vector gets a fresh physical vector of the designated CPU's 16 lowest-class vectors; a device vector is bound at most once, and a retired physical vector is never reassigned before platform reset (`ERR_LIMIT` once the budget is spent). Refusals use `ERR_ARG`, `ERR_STATE`, `ERR_DEV_FAULT`, `ERR_REVOKED`, `ERR_STALE`, `ERR_PRINCIPAL`, `ERR_RIGHTS`, `ERR_KIND`, `ERR_RO` and `ERR_LIMIT`.
  - Every sweep that clears IOVAs issues one IOTLB invalidation ticket; a completion releases only retirements of its group whose ticket it covers, and their IOVA ranges stay reserved until then (forever when unqualified). Frames of a swept slot are released only after every CPU-alias shootdown of the slot, the covering qualified barrier and, for frames a teardown swept, the successful teardown, in any order.
  - `hal-trap-reply` builds the successful `os-trap` reply of a transition, so burns, latches and a losing detector's cause survive a `DevErrIndeterminate`.
- **Manifests** (`tests/os/run_os_hal_modularity_test.aln`): each row carries its roots, system modules, deny list, artifacts (the `T3-Wasm` host bridge), linked-symbol rules (`-` forbids a symbol pattern inside allowed modules too, such as raw-flash program and erase or the Stage-1-only operations; `+` requires one) and targets. Exact board rows select within `T0` and `T1` (x86-64 or AArch64 with PSCI, SPI-NOR or SPI-NAND, DTB and GICv3) and deny the alternatives; implementation status lives in a separate pending table, so a missing module that is not pending, or a pending one that exists, fails. `build_hal.aln` audits both the native and the `wasm32-web` probe artifacts and reports their sizes as synthetic import probes.

## Appendix B: Canonical Wire Layouts

### B.1 `AOSH1` Policy Fingerprint

All integers little-endian; `str(x) = u16(len) || utf8`; rows sorted ascending by the bracketed key; duplicate keys fail closed. The format name stays `AOSH1`; this revision's wire version is `5`, the bytes `05 00`; it differs from version `4` only in the sensor row (added `kind` and `flags`).

```
AOSH1_wire = "AOSH1" (5 B) || u16(version = 5)
  || u16(n_grants) || u16(n_brokers) || u16(n_time) || u16(n_rng) || u16(n_wdt) || u16(n_parts) || u16(n_consts)
  || u16(n_sensors)
  || grant*  [dom_id, grant_id]:
       u64(dom_id) || u32(grant_id) || u8(untrusted) || u8(cap_kind) || u16(dev_class)
       || u8(match_kind) || str(match_str) || u64(match_a) || u64(match_b)
       || u16(op_mask) || u8(win_index) || u64(win_off) || u64(win_len)
       || u16(irq_count) || u64(iova_lo) || u64(iova_hi) || u16(flags)                  (74 B + len(match_str))
  || broker* [dom_id, broker]: u64(dom_id) || u8(broker) || u16(op_mask) || u16(flags) || u32(quota)   (17 B)
  || time*   [src_id]: u32(src_id) || u8(kind) || u8(quality_cap) || u32(operator) || u32(max_drift_ppm)
                       || str(host) || u16(port) || u32(dialect) || pubkey[32]                   (54 B + len(host))
  || rng*    [src_id]: u32(src_id) || u8(kind) || u8(indep_class) || u16(credit_milli) || u16(rct_cutoff)
                       || u16(apt_cutoff) || u16(apt_window)                                     (14 B)
  || wdt*    [dom_id]: u64(dom_id) || u32(period_ms) || u32(grace_ms) || u8(critical) || u8(action)   (18 B)
  || part*   [part_id]: u32(part_id) || u64(dom_id) || u32(grant_id) || u32(nsid) || media_id[16]
                        || u64(offset) || u64(size) || u32(erase_blk) || u32(prog_unit) || u32(ppage)
                        || u8(evidence) || u8(role) || u64(wp_lo) || u64(wp_hi)
                        || u32(geom_a) || u32(geom_b)                                            (90 B)
  || const*  [key]: u16(key) || u64(value)                                                       (10 B)
  || sensor* [sensor_id]: u32(sensor_id) || u64(dom_id) || u32(grant_id) || u8(kind)
                         || u8(led_class) || u8(flags)                                           (19 B)
aosh1 = sha256(AOSH1_wire)
```

### B.2 `AOSEJ2` Flash Journal Record (Companion)

The journal record, snapshot layout and validation rules are specified in the companion flash-journal design (Section 6.2); HW-HAL v1 writes no journal.

### B.3 `AOSTP1` Time Page

`AOSTP1` names the format; the page starts with the magic `AOST` and version `2`. One page exists per permission class (`MONO`, `WALL`, `COARSE-MONO`, `COARSE-WALL`).

```
0     u32 magic "AOST"        4    u32 version (2)
8     u64 seq (odd while an update is in progress; advanced by 2 per update)
16    u64 boot_id             24   u64 base_mono_us
32    u64 counter_base        40   u64 mult (Q32 ticks-to-us; 0 on coarse pages and without a qualified counter)
48    u32 shift               52   u32 flags (bit 0 wall fields valid, bit 1 coarse)
56    u64 utc_lo_ms           64   u64 utc_hi_ms
72    u64 floor_ms            80   u32 drift_ppm
84    u32 quality             88   u64 epoch
96    u64 valid_until_mono_us
104   u32 coarse_quantum_us (1000 in v1)   108  u32 reserved (0)
112   u64 coarse_now_us (coarse pages: live clock advanced by the kernel tick; else 0)
```

The kernel is the only writer: it stores `seq` odd, issues a store-store fence, writes the fields as relaxed atomic stores, issues a release fence and stores `seq` even. Readers load `seq` with acquire semantics, retry while it is odd (at most 64 times, then fall back to an IPC read), read the fields, issue an acquire fence and re-read `seq`, accepting only an unchanged even value. `seq` never wraps: when the next update would overflow it, the kernel unmaps and retires the page, and readers fall back to IPC for time and fail closed for capture permits. A page whose `valid_until_mono_us` has passed is stale; on coarse pages staleness is judged against `coarse_now_us`, while the sample anchor (`base_mono_us`, UTC bounds) changes only with a new sample. `counter_base` and `mult` are consumed only by Typed Alien-S leaves; `MONO` and `COARSE-MONO` pages have `flags` bit 0 clear and every wall field (`utc_lo_ms`, `utc_hi_ms`, `floor_ms`, `drift_ppm`, `quality`, `epoch`) zero, and coarse pages also have `counter_base`, `mult` and `shift` zero.

### B.4 `AOSCP1` Capture-Permit Page

`AOSCP1` names the format; the page starts with the magic `AOCP` and version `1`. One page exists per sensor, written only by the kernel; the rest of the page is zero.

```
0     u32 magic "AOCP"        4    u32 version (1)
8     u64 seq (seqlock, as B.3)
16    u64 boot_id             24   u64 sensor
32    u64 sess_id             40   u64 sess_epoch
48    u64 power_epoch         56   u64 display_epoch
64    u64 expires_ms (HAL monotonic now_ms; 0 = revoked)
```

Every value except `seq` (a u64 that is never compared with root inputs) lies in `0..ACC_MAX_ID`. Readers follow the B.3 seqlock rules; a failed read counts as an expired permit. A power-on or capture needs `boot_id` equal to the live boot, `sensor` and `sess_id` equal to the driver's own, `power_epoch` equal to the live power epoch and `now_ms < expires_ms` (Root 27).

### B.5 OTP Anchor-Slot Row

```
row = payload || u16 LE zeros(payload)      (zeros = number of zero bits in payload; payload <= 8,191 B)
```

Rows have one fixed size per board. An unburned row reads all zero and is empty. A burn only sets bits, so an interrupted burn raises `zeros(payload)` while it can only lower the stored count; a row is valid iff the stored count equals `zeros(payload)` and the row is not all zero. Only all-zero rows are burned, a partly burned row is skipped, and the active anchor is the highest-index valid row (Section 5.5).

### B.6 `AOSW1` Promotion Witness (Companion)

The raw-flash promotion witness is specified in the companion flash-journal design; on overwritable media `promote-rw` takes no witness (Section 6.5 rule 10).

## Appendix C: Golden Vectors

All vectors were computed independently of the implementation (Python `hashlib` plus a bitwise CRC32C, exact rational arithmetic for the binomial cutoffs) and are mandatory in the owning suites.

### C.1 `AOSH1` Demo Profiles

- **`aosh1_demo_t3hw`**: wire length `1,222 B`; `sha256 = 763f8c3ec6ea57796c3d411e390c5e76771a85d34e529b4ba90fead7778ddef4`. Rows (no sensor rows):
  - grants `(dom, grant, untrusted, kind, class, match_kind, match_a, match_b, ops, win_index, win_off, win_len, irq_count, iova_lo, iova_hi, flags)`, all with `match_str = ""`: `(40,1,1,0,1,0,0x010802,0x100000020,3,0,0,0x2000,0,0,0,14)`, `(40,2,1,2,1,0,0x010802,0x100000020,8,0,0,0,2,0,0,30)`, `(40,3,1,3,1,0,0x010802,0x100000020,7,0,0,0,0,0x10000000,0x14000000,14)`, `(41,1,1,0,3,0,0x0C0330,0x100000028,3,0,0,0x3000,0,0,0,14)`, `(41,2,1,2,3,0,0x0C0330,0x100000028,8,0,0,0,1,0,0,30)`, `(41,3,1,3,3,0,0x0C0330,0x100000028,7,0,0,0,0,0x20000000,0x21000000,14)`.
  - brokers `(dom, broker, ops, flags, quota)`: `(0,1,3,36,0)`, `(0,2,1,4,65536)`, `(3,1,3,0,0)`, `(3,2,1,0,1048576)`, `(5,1,3,0,0)`, `(5,2,1,0,1048576)`, `(6,1,3,0,0)`, `(6,2,1,0,1048576)`, `(14,1,7,1,0)`, `(14,2,1,0,1048576)`, `(14,3,3,1,0)`, `(14,4,3,1,0)`, `(33,2,1,0,65536)`.
  - time `(src, kind, quality_cap, operator, ppm, host, port, dialect, pubkey)`: `(1,1,1,0,200,"",0,0,0^32)`, `(2,3,3,1,100,"time.alienos.example",2002,0x8000000C,K)` with `K = sha256("AOSH1-DEMO-ROUGHTIME-KEY-V1") = ffeb3fc7a805af58236ce73ab80d646b437fba9280ad596fef5218a58471d03d` (an opaque demo constant, not a production key; tests use keys derived from a fixed test seed), `(3,5,0,0,0,"",0,0,0^32)`.
  - rng `(src, kind, indep_class, credit, rct, apt, window)`: `(1,1,1,32000,2,0,0)`, `(2,2,1,0,2,0,0)`.
  - wdt `(dom, period, grace, critical, action)`: `(2,1000,1000,1,2)`, `(14,1000,1000,1,1)`, `(33,1000,1000,1,1)`, `(34,1000,1000,1,1)`, `(35,1000,2000,1,2)`, `(36,1000,1000,1,1)`, `(40,500,500,0,1)`, `(41,500,500,0,1)`.
  - partition `(part, dom, grant, nsid, media_id, offset, size, erase_blk, prog_unit, ppage, evidence, role, wp_lo, wp_hi, geom_a, geom_b)`: `(1,40,1,1,M_nvme,0x100000,0x10000000,4096,512,512,3,1,0,0,0,0)` with `M_nvme = sha256("AOSH1-DEMO-NVME-NGUID-V1")[0..16) = 8d55f1dfe0b795990da241f642be38f0`.
  - constants `(key, value)`: `(1,1796601600000)` (2026-12-07T00:00:00Z), `(2,604800000)`, `(3,30000)`, `(4,10000)`, `(5,14)`, `(6,14)`, `(7,1048576)`, `(8,1)`, `(16,1)`.
- **`aosh1_demo_t1enc`**: wire length `486 B`; `sha256 = 812f116f04ee48e5352a0d4034c87a3b99329526015591064540b8f4b653cf72` (no sensor rows). Rows: no grants; brokers `(2,4,3,1,0)`, `(6,1,3,0,0)`, `(6,2,1,0,65536)`; time `(1,1,1,0,100,"",0,0,0^32)`, `(3,5,0,0,0,"",0,0,0^32)`; rng `(1,4,1,2000,11,178,512)`, `(2,6,2,0,0,0,0)`; wdt `(2,2000,2000,1,2)`, `(6,2000,2000,0,1)`; partitions `(1,1,0,0,M_nor,0x100000,0x600000,4096,1,256,2,1,0,0x100000,1536,0)` and `(2,1,0,0,M_nor,0x700000,0x100000,4096,1,256,2,3,0,0x100000,16,4)` with `M_nor = sha256("AOSH1-DEMO-SPINOR-UID-V1")[0..16) = 464d8a351c9f15cdcec906b581c15ef9`; constants `(1,1796601600000)`, `(2,604800000)`, `(3,30000)`, `(4,10000)`, `(6,4)`, `(8,0)`.
- **SP 800-90B cutoffs** (`alpha = 2^-20`, `H = 2` bits per byte sample): RCT `1 + ceil(20 / 2) = 11`; APT `178` under the exact counting distribution (`P[1 + Binom(511, 1/4) >= 178] = 7.455 x 10^-7`, while `177` gives `1.198 x 10^-6`); the SP 800-90B formula `1 + CRITBINOM(512, 1/4, 1 - 2^-20)` gives `177`.

### C.2 `AOSEJ2` Records (Companion)

The journal record vectors (including `RETIRE`, `START` and the framed `FORMAT` snapshot) are the companion flash-journal design's golden vectors.

### C.3 DTB Token and Interrupt-Parent Fixture

Source, in this node and property order: root `#address-cells = <2>`, `#size-cells = <2>`, `compatible = "linux,dummy-virt"`, `interrupt-parent = <1>`; `/chosen` with `rng-seed = [00 01 .. 1f]` and `stdout-path = "/pl011@9000000"`; `/intc@8000000` with `compatible = "arm,gic-v3"`, `#interrupt-cells = <3>`, `interrupt-controller` (empty), `reg = <0x0 0x08000000 0x0 0x10000 0x0 0x080a0000 0x0 0xf60000>`, `phandle = <1>`; `/pl011@9000000` with `compatible = "arm,pl011", "arm,primecell"`, `reg = <0x0 0x09000000 0x0 0x1000>`, `interrupts = <0 1 4>`. Header: `magic 0xd00dfeed`, `off_mem_rsvmap = 40` (one zero terminator entry), `off_dt_struct = 56`, `off_dt_strings = 488`, `version = 17`, `last_comp_version = 16`, `boot_cpuid_phys = 0`; strings in first-use order. Expected: `totalsize = 625`, `size_dt_struct = 432`, `size_dt_strings = 137`, `sha256 = 829caefeca9d94fe379c8b3caa3425c56a685ed8a210042981e60f722d94a878`; decoded UART base `0x09000000` size `0x1000`, interrupt parent phandle 1 (GICv3 distributor `0x08000000`, redistributors `0x080a0000`), INTID `33` level-high, 32-byte boot seed. The fixture exercises token parsing, address translation and interrupt decoding; it is not a deployable board description (no clocks).

### C.4 ACPI RSDP v2

`OEMID = "ALIEN "`, `revision = 2`, `RsdtAddress = 0`, `Length = 36`, `XsdtAddress = 0x07FE0000`: `checksum = 0x56`, `extended checksum = 0xd7`, bytes `525344205054522056414c49454e200200000000240000000000fe0700000000d7000000`. Check: the byte sum over `[0..20)` is 1,024 and over `[0..36)` is 1,536, both multiples of 256 (without the checksum byte the first 20 bytes sum to 938, and `938 + 0x56 = 1,024`).

### C.5 NVMe Submission Queue Entries

Both fixtures assume 512-byte LBAs, so eight LBAs fill one 4 KiB page addressed by `PRP1`.

- `READ` (`CID = 1`, `NSID = 1`, `PRP1 = 0x100000`, `SLBA = 0x10`, wire `NLB = 7`, that is 8 LBAs): `02000100010000000000000000000000000000000000000000001000000000000000000000000000100000000000000007000000000000000000000000000000`.
- `WRITE` with FUA (`CID = 2`, `NSID = 1`, `PRP1 = 0x101000`, `SLBA = 0x800`, wire `NLB = 7`): `01000200010000000000000000000000000000000000000000101000000000000000000000000000000800000000000007000040000000000000000000000000`.

### C.6 Time Interval Widening

- Scalar roots: `lo = 1796682878000`, `hi = 1796682878500`, `elapsed_ms = 3600000`, `drift_ppm = 100`, `floor = 1796682000000`: `d = 360`, `lo_at = 1796686477640`, `hi_at = 1796686478860`.
- Section 5.2 wrapper, the same sample with `e_us = 3,600,000,000` and `err_us = 0`: Root 12 gets `3600000` ms and `100` ppm (`lo_at = 1796686477640`); Root 13 gets `3600000` ms and `ppm_hi = ceil(100 x 10^6 / 999,900) = 101`, so `d_hi = 364` and `hi_at = 1796686478864`.

### C.7 Root Witnesses

Each line is `(root args...) = result` for the Appendix D source: 117 tuples covering all 28 roots. Every boolean root has an accepting tuple and at least one rejecting tuple that differs from it in one or two fields; every integer root has tuples for valid results and for its `-1` or classification branches. `lo-at-max` and `hi-at-max` are the Round-0 `H12` overflow inputs; `time-q0-bad` and `otp-neg-cur` are the Round-1 `H11` and `H25` counterexamples, now rejected.

- `chain+`: `(os-dev-chain-alive 2 31 31 0 0 0 0 0 0)` = `true`
- `chain-`: `(os-dev-chain-alive 2 31 31 31 0 0 0 0 0)` = `false`
- `life+`: `(os-dev-lifecycle-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0)` = `true`
- `life-q`: `(os-dev-lifecycle-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 1)` = `false`
- `mmio+`: `(os-dev-mmio-map-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 0 3 3 0 8192 0 8192 8192 16384)` = `true`
- `mmio-msix`: `(os-dev-mmio-map-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 0 3 3 0 8192 0 8192 4096 16384)` = `false`
- `mmio-lease`: `(os-dev-mmio-map-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 2000 0 0 3 3 0 8192 0 8192 8192 16384)` = `false`
- `mmio-winend`: `(os-dev-mmio-map-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 0 3 3 4503599627366400 8192 4503599627366400 4096 0 0)` = `false`
- `mmio-winend+`: `(os-dev-mmio-map-ok 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 0 3 3 4503599627358208 8192 4503599627358208 4096 0 0)` = `true`
- `irq+`: `(os-dev-irq-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 2 8 30 1 2 1 1 1)` = `true`
- `irq-noir`: `(os-dev-irq-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 2 8 30 1 2 1 0 1)` = `false`
- `dma+`: `(os-dev-dma-map-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 7 14 268435456 335544320 268435456 4096 3 0 40 40 0 63 0 1)` = `true`
- `dma-hwm2`: `(os-dev-dma-map-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 7 14 268435456 335544320 268435456 4096 3 0 40 40 2 63 0 1)` = `false`
- `dma-kind1`: `(os-dev-dma-map-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 7 14 268435456 335544320 268435456 4096 3 1 40 40 0 63 0 1)` = `false`
- `dma-kind2+`: `(os-dev-dma-map-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 7 14 268435456 335544320 268435456 4096 3 2 1 40 0 63 0 1)` = `true`
- `der+`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 3 7 3 0 67108864 0 4096 0 0 14 14 0 1 0 1 3)` = `true`
- `der-reset`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 3 7 19 0 67108864 0 4096 0 0 14 14 0 1 0 1 3)` = `false`
- `der-oneshot`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 3 7 3 0 67108864 0 4096 0 0 14 15 0 1 0 1 3)` = `false`
- `der-class`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 4 4 7 3 0 67108864 0 4096 0 0 14 14 0 1 0 1 3)` = `false`
- `der-lease`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 3 7 3 0 67108864 0 4096 0 0 14 14 0 1 5000 1 3)` = `false`
- `der-trusted+`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 3 3 7 3 0 67108864 0 4096 0 0 0 0 0 1 0 0 3)` = `true`
- `der-irq-untrusted+`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 2 2 8 8 0 67108864 0 4096 4 2 30 30 0 1 0 1 3)` = `true`
- `der-irq-untrusted-noir`: `(os-dev-derive-allowed-core 1 1 7 7 40 40 3 3 5 5 9 9 1000 0 0 2 2 8 8 0 67108864 0 4096 4 2 14 14 0 1 0 1 3)` = `false`
- `blk+`: `(os-dev-blk-range-ok 2048 526336 2048 8 1000000)` = `true`
- `blk-over`: `(os-dev-blk-range-ok 2048 526336 526329 8 1000000)` = `false`
- `in+`: `(os-dev-input-route-ok 1 0 1 0 1 14 14 14 14 1 14 2 2 7 7 0 1)` = `true`
- `in-app`: `(os-dev-input-route-ok 1 0 1 0 1 6 14 14 14 1 6 2 2 7 7 0 1)` = `false`
- `in-sak+`: `(os-dev-input-route-ok 1 0 1 1 1 14 14 14 14 1 14 2 2 7 7 0 1)` = `true`
- `in-sak-unauth`: `(os-dev-input-route-ok 0 0 1 1 1 14 14 14 14 1 14 2 2 7 7 0 1)` = `false`
- `in-unauth`: `(os-dev-input-route-ok 0 0 1 0 1 14 14 14 14 1 14 2 2 7 7 0 1)` = `false`
- `in-boot-kbd`: `(os-dev-input-route-ok 0 0 1 0 1 14 14 14 14 1 14 2 2 7 7 1 1)` = `true`
- `in-desk-nofocus`: `(os-dev-input-route-ok 1 0 1 0 1 14 14 0 0 1 14 2 2 7 7 0 1)` = `true`
- `in-nodesk+`: `(os-dev-input-route-ok 1 0 1 0 0 14 14 14 14 1 14 2 2 7 7 0 1)` = `true`
- `in-nodesk-nofocus`: `(os-dev-input-route-ok 1 0 1 0 0 14 14 0 14 1 14 2 2 7 7 0 1)` = `false`
- `in-nodesk-sak-nofocus`: `(os-dev-input-route-ok 1 0 1 1 0 4 14 0 4 1 4 2 2 7 7 0 1)` = `true`
- `in-boot-sak`: `(os-dev-input-route-ok 0 0 1 1 1 14 14 14 14 1 14 2 2 7 7 1 1)` = `false`
- `in-boot-ptr`: `(os-dev-input-route-ok 0 0 1 0 1 14 14 14 14 1 14 2 2 7 7 1 0)` = `false`
- `time+`: `(os-time-sample-ok 1 1000 2000 500 3 1500 1600 1)` = `true`
- `time-noq`: `(os-time-sample-ok 1 1000 2000 500 3 1500 1600 0)` = `false`
- `time-q0+`: `(os-time-sample-ok 0 0 4503599627370495 500 1 1500 1600 0)` = `true`
- `time-q0-bad`: `(os-time-sample-ok 0 -1 -1 0 1 0 10 0)` = `false`
- `lo-at`: `(os-time-lo-at 1796682878000 3600000 100 1796682000000)` = `1796686477640`
- `hi-at`: `(os-time-hi-at 1796682878500 3600000 100)` = `1796686478860`
- `lo-at-floor`: `(os-time-lo-at 1000 0 0 5000)` = `5000`
- `lo-at-max`: `(os-time-lo-at 4503599627370495 1 0 0)` = `-1`
- `hi-at-max`: `(os-time-hi-at 4503599627370495 1 0)` = `-1`
- `mlo-up`: `(os-time-merge-lo 1 1000 3 900 950)` = `950`
- `mlo-eq`: `(os-time-merge-lo 3 1000 3 1500 0)` = `1500`
- `mlo-down`: `(os-time-merge-lo 3 1000 1 1500 0)` = `-1`
- `mhi-eq`: `(os-time-merge-hi 3 2000 3 1600)` = `1600`
- `mhi-down`: `(os-time-merge-hi 3 2000 1 1600)` = `-1`
- `cert+`: `(os-time-cert-ok 3 1000 2000 0 3000 3)` = `true`
- `cert-q1`: `(os-time-cert-ok 1 1000 2000 0 3000 3)` = `false`
- `rct+`: `(os-rng-rct-next 3 1 11)` = `4`
- `rct-fail`: `(os-rng-rct-next 10 1 11)` = `-1`
- `rct-reset`: `(os-rng-rct-next 5 0 11)` = `1`
- `apt+`: `(os-rng-apt-next 5 100 1 512 178)` = `6619142`
- `apt-fail-last`: `(os-rng-apt-next 177 511 1 512 178)` = `-1`
- `apt-done`: `(os-rng-apt-next 176 511 1 512 178)` = `0`
- `rel+`: `(os-rng-release-ok 256 1 0 1048576 7 7 1 0)` = `true`
- `rel-gen`: `(os-rng-release-ok 256 1 0 1048576 7 7 0 0)` = `false`
- `alive+`: `(os-wdt-client-alive 2000 1600 500 500)` = `true`
- `alive-late`: `(os-wdt-client-alive 2601 1600 500 500)` = `false`
- `pet+`: `(os-wdt-pet-ok 3 3 1 1 0 0 0 0)` = `true`
- `pet-trial`: `(os-wdt-pet-ok 3 3 1 0 0 0 1 1)` = `true`
- `pet-trial-stall`: `(os-wdt-pet-ok 3 3 1 0 0 0 1 0)` = `false`
- `admit+`: `(os-power-admit-ok 1 14 14 2 2 7 7 1 3 1 1 1 0)` = `true`
- `admit-nobind`: `(os-power-admit-ok 1 14 14 2 2 7 7 1 3 1 1 0 0)` = `false`
- `commit+`: `(os-power-commit-ok 1 1 1 1 0 14 0)` = `true`
- `commit-nofs`: `(os-power-commit-ok 1 0 1 1 0 14 0)` = `false`
- `commit-force`: `(os-power-commit-ok 1 0 1 1 1 1 1)` = `true`
- `flash+`: `(os-flash-op-ok 2 4096 256 4096 1 256 6291456 1048576 0 1048576 1 0 0 0 0 0 0)` = `true`
- `flash-uncert`: `(os-flash-op-ok 2 4096 256 4096 1 256 6291456 1048576 0 1048576 0 0 0 0 0 0 0)` = `false`
- `flash-xpage`: `(os-flash-op-ok 2 4224 256 4096 1 256 6291456 1048576 0 1048576 1 0 0 0 0 0 0)` = `false`
- `flash-inval`: `(os-flash-op-ok 4 4096 256 4096 1 256 6291456 1048576 0 1048576 0 1 1 1 0 0 0)` = `true`
- `flash-inval-cert`: `(os-flash-op-ok 4 4096 256 4096 1 256 6291456 1048576 0 1048576 0 1 0 1 0 0 0)` = `false`
- `flash-erase+`: `(os-flash-op-ok 3 4096 4096 4096 1 256 6291456 1048576 0 1048576 0 0 0 0 0 0 0)` = `true`
- `flash-erase-ro`: `(os-flash-op-ok 3 4096 4096 4096 1 256 6291456 1048576 0 1048576 0 0 0 0 0 0 1)` = `false`
- `flash-erase-misaligned`: `(os-flash-op-ok 3 4352 4096 4096 1 256 6291456 1048576 0 1048576 0 0 0 0 0 0 0)` = `false`
- `flash-read+`: `(os-flash-op-ok 1 4096 100 4096 1 256 6291456 1048576 0 1048576 0 0 0 0 1 1 1)` = `true`
- `out-not-issued`: `(os-flash-outcome 2 0 0 0 0 0 0)` = `1`
- `out-untrusted`: `(os-flash-outcome 2 0 0 0 1 0 0)` = `2`
- `out-ok`: `(os-flash-outcome 2 1 1 0 0 0 0)` = `0`
- `out-ecc`: `(os-flash-outcome 1 1 0 0 0 1 0)` = `3`
- `out-invalid`: `(os-flash-outcome 5 0 0 0 0 0 0)` = `-1`
- `blank+`: `(os-ej-blank-cert 1 1 1 100 100 4096)` = `true`
- `blank-below`: `(os-ej-blank-cert 1 1 1 99 100 4096)` = `false`
- `blank-open0`: `(os-ej-blank-cert 1 1 1 0 0 4096)` = `false`
- `rep-prog`: `(os-ej-cert-next 1 100 4096 5 100 200)` = `801`
- `rep-back`: `(os-ej-cert-next 1 100 4096 5 99 200)` = `-1`
- `rep-intent`: `(os-ej-cert-next 1 200 4096 3 0 0)` = `16386`
- `rep-intent-args`: `(os-ej-cert-next 1 200 4096 3 5 0)` = `-1`
- `rep-intent-range`: `(os-ej-cert-next 1 200 4096 3 -1 4503599627370496)` = `-1`
- `rep-done`: `(os-ej-cert-next 2 4096 4096 4 0 0)` = `0`
- `rep-done-orphan`: `(os-ej-cert-next 1 200 4096 4 0 0)` = `-1`
- `rep-intent-bad`: `(os-ej-cert-next 3 4096 4096 3 0 0)` = `16386`
- `rep-bad`: `(os-ej-cert-next 1 200 4096 6 0 0)` = `16387`
- `rep-bad-pending`: `(os-ej-cert-next 2 4096 4096 6 0 0)` = `16386`
- `rep-units-max`: `(os-ej-cert-next 0 0 32769 5 0 1)` = `-1`
- `otp+`: `(os-otp-advance-ok 3 5 64)` = `true`
- `otp-back`: `(os-otp-advance-ok 5 3 64)` = `false`
- `otp-neg-cur`: `(os-otp-advance-ok -1 0 1)` = `false`
- `sen+`: `(os-sensor-on-ok 1 1 1 0 7 7 2 2 9 9 3 3 1000 1250)` = `true`
- `sen-dark`: `(os-sensor-on-ok 1 1 0 0 7 7 2 2 9 9 3 3 1000 1250)` = `false`
- `sen-led0+`: `(os-sensor-on-ok 1 0 0 1 7 7 2 2 9 9 3 3 1000 1250)` = `true`
- `sen-led0-noui`: `(os-sensor-on-ok 1 0 1 0 7 7 2 2 9 9 3 3 1000 1250)` = `false`
- `sen-led2+`: `(os-sensor-on-ok 1 2 0 0 7 7 2 2 9 9 3 3 1000 1250)` = `true`
- `sen-expired`: `(os-sensor-on-ok 1 1 1 0 7 7 2 2 9 9 3 3 1250 1250)` = `false`
- `sen-epoch`: `(os-sensor-on-ok 1 1 1 0 7 7 2 2 9 9 2 3 1000 1250)` = `false`
- `sen-sess`: `(os-sensor-on-ok 1 1 1 0 7 7 2 2 8 9 3 3 1000 1250)` = `false`
- `con+`: `(os-consent-ok 1 14 14 2 2 7 7 1 1 5 5 4 4 6 6 1 1000 1250)` = `true`
- `con-expired`: `(os-consent-ok 1 14 14 2 2 7 7 1 1 5 5 4 4 6 6 1 1250 1250)` = `false`
- `con-locked`: `(os-consent-ok 1 14 14 2 2 7 7 1 1 5 5 4 4 6 6 0 1000 1250)` = `false`
- `con-consumer`: `(os-consent-ok 1 14 14 2 2 7 7 1 1 5 5 4 4 5 6 1 1000 1250)` = `false`
- `con-epoch`: `(os-consent-ok 1 14 14 2 2 7 7 1 1 5 5 3 4 6 6 1 1000 1250)` = `false`
- `con-minter`: `(os-consent-ok 1 14 14 2 2 7 7 1 1 4 5 4 4 6 6 1 1000 1250)` = `false`
- `con-nobind`: `(os-consent-ok 1 14 14 2 2 7 7 1 0 5 5 4 4 6 6 1 1000 1250)` = `false`

<a id="appendix-d-normative-reference-source-libos_dev_accessaln"></a>
## Appendix D: Normative Reference Source (`lib/os/dev_access.aln`)

The complete source of the 28 roots. It compiles under `--caps none --strict-types`, satisfies every witness of Appendix C.7, and is what `build/alien-lean --roots` extracts into `OsDevAccessExtracted.lean`.

```lisp
;;; lib/os/dev_access.aln -- HW-HAL Proven Device Access: pure scalar decision roots (reference source).
;;;
;;; Zero imports, --caps none --strict-types. Every root range-checks every argument it uses and fails closed;
;;; build/alien-lean extracts each root with _typed companions (docs/ALIEN-OS-HW-HAL-DESIGN.md Section 4).

(module os.dev_access
  (export os-dev-max os-dev-chain-alive os-dev-lifecycle-ok os-dev-mmio-map-ok os-dev-irq-allowed-core
          os-dev-dma-map-allowed-core os-dev-derive-allowed-core os-dev-blk-range-ok os-dev-input-route-ok
          os-time-sample-ok os-time-merge-lo os-time-merge-hi os-time-lo-at os-time-hi-at os-time-cert-ok
          os-rng-rct-next os-rng-apt-next os-rng-release-ok os-wdt-client-alive os-wdt-pet-ok
          os-power-admit-ok os-power-commit-ok os-flash-op-ok os-flash-outcome os-ej-blank-cert
          os-ej-cert-next os-otp-advance-ok os-sensor-on-ok os-consent-ok)

  ;; ---------------------------------------------------------------------------
  ;; Shared helpers (extracted as callees)
  ;; ---------------------------------------------------------------------------

  ;; ACC_MAX_ID = 2^52 - 1, identical to os-ctr-max in os.sys and ACC-MAX-ID in os.access.
  (def os-dev-max () -> i64 4503599627370495)

  ;; Positive identifier or epoch: 1 <= x <= 2^52 - 1.
  (def- id-p ((x i64)) -> bool
    (and (fx>= x 1) (fx<= x 4503599627370495)))

  ;; Exact non-negative 52-bit counter, offset or timestamp.
  (def- nat-p ((x i64)) -> bool
    (and (fx>= x 0) (fx<= x 4503599627370495)))

  ;; Closed 0/1 flag.
  (def- bit-p ((x i64)) -> bool
    (or (fx= x 0) (fx= x 1)))

  ;; Value inside [lo, hi].
  (def- in-p ((x i64) (lo i64) (hi i64)) -> bool
    (and (fx>= x lo) (fx<= x hi)))

  ;; Positive power of two.
  (def- pow2-p ((x i64)) -> bool
    (and (fx>= x 1) (fx= (fxand x (fx- x 1)) 0)))

  ;; Multiple of 4096 (page granular).
  (def- page-p ((x i64)) -> bool
    (fx= (fxand x 4095) 0))

  ;; Lease rule identical to os-acc-lease-ok: 0 = boot lifetime, else 1 <= now <= lease.
  (def- lease-ok ((now-ms i64) (lease-exp i64)) -> bool
    (and (nat-p now-ms) (nat-p lease-exp)
         (or (fx= lease-exp 0) (and (fx>= now-ms 1) (fx<= now-ms lease-exp)))))

  ;; One ancestor hop: 31 below the depth, canonical 0 at or past it (same as os.access Root 7).
  (def- hop-ok ((depth i64) (i i64) (h i64)) -> bool
    (and (fx>= h 0) (fx<= h 31)
         (or (fx>= i depth) (fx= h 31))
         (or (fx< i depth) (fx= h 0))))

  ;; Larger of two integers.
  (def- max2 ((a i64) (b i64)) -> i64
    (if (fx>= a b) a b))

  ;; Smaller of two integers.
  (def- min2 ((a i64) (b i64)) -> i64
    (if (fx<= a b) a b))

  ;; ---------------------------------------------------------------------------
  ;; Group A: device authority
  ;; ---------------------------------------------------------------------------

  ;; Root 1: depth-8 ancestor chain liveness, the same characterization as os-acc-chain-alive.
  (def os-dev-chain-alive ((depth i64) (h0 i64) (h1 i64) (h2 i64) (h3 i64)
                           (h4 i64) (h5 i64) (h6 i64) (h7 i64)) -> bool
    (and (fx>= depth 0) (fx<= depth 8)
         (hop-ok depth 0 h0) (hop-ok depth 1 h1) (hop-ok depth 2 h2) (hop-ok depth 3 h3)
         (hop-ok depth 4 h4) (hop-ok depth 5 h5) (hop-ok depth 6 h6) (hop-ok depth 7 h7)))

  ;; Root 2: live device capability: active, ancestors alive, device not quarantined, and boot,
  ;; owner, generation, device epoch and slot epoch valid and equal to the live kernel values.
  (def os-dev-lifecycle-ok ((cap-active i64) (anc-alive i64) (cap-boot i64) (live-boot i64)
                            (cap-owner i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                            (cap-dev-ep i64) (live-dev-ep i64) (cap-slot-ep i64) (live-slot-ep i64)
                            (now-ms i64) (lease-exp i64) (dev-quarantined i64)) -> bool
    (and (fx= cap-active 1) (fx= anc-alive 1) (fx= dev-quarantined 0)
         (id-p cap-boot) (fx= cap-boot live-boot)
         (id-p cap-owner) (fx= cap-owner caller-dom)
         (id-p cap-gen) (fx= cap-gen caller-gen)
         (id-p cap-dev-ep) (fx= cap-dev-ep live-dev-ep)
         (id-p cap-slot-ep) (fx= cap-slot-ep live-slot-ep)
         (lease-ok now-ms lease-exp)))

  ;; Root 3: map a page range of a BAR into the holder's address space: inside the granted window,
  ;; page granular, permission within the cap, and disjoint from the MSI-X table/PBA page range.
  (def os-dev-mmio-map-ok ((cap-active i64) (anc-alive i64) (cap-boot i64) (live-boot i64)
                           (cap-owner i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                           (cap-dev-ep i64) (live-dev-ep i64) (cap-slot-ep i64) (live-slot-ep i64)
                           (now-ms i64) (lease-exp i64) (dev-quarantined i64)
                           (cap-kind i64) (cap-ops i64) (req-perm i64)
                           (win-off i64) (win-len i64) (map-off i64) (map-len i64)
                           (msix-lo i64) (msix-hi i64)) -> bool
    (and (os-dev-lifecycle-ok cap-active anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen
                              cap-dev-ep live-dev-ep cap-slot-ep live-slot-ep now-ms lease-exp dev-quarantined)
         (fx= lease-exp 0) (fx= cap-kind 0) (in-p cap-ops 0 63)
         (or (fx= req-perm 1) (fx= req-perm 3)) (fx= (fxand cap-ops req-perm) req-perm)
         (nat-p win-off) (page-p win-off) (in-p win-len 4096 4503599627370495) (page-p win-len)
         (fx<= win-off (fx- 4503599627370495 win-len))
         (nat-p map-off) (page-p map-off) (in-p map-len 4096 4503599627370495) (page-p map-len)
         (fx>= map-off win-off) (fx<= map-len win-len) (fx<= (fx- map-off win-off) (fx- win-len map-len))
         (nat-p msix-lo) (nat-p msix-hi) (fx<= msix-lo msix-hi) (page-p msix-lo) (page-p msix-hi)
         (or (fx= msix-lo msix-hi) (fx<= (fx+ map-off map-len) msix-lo) (fx>= map-off msix-hi))))

  ;; Root 4: bind, mask, unmask or acknowledge one vector; an untrusted or REQUIRE-IR grant gets an
  ;; MSI only with interrupt remapping on and compatibility-format interrupts blocked.
  (def os-dev-irq-allowed-core ((cap-active i64) (anc-alive i64) (cap-boot i64) (live-boot i64)
                                (cap-owner i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                                (cap-dev-ep i64) (live-dev-ep i64) (cap-slot-ep i64) (live-slot-ep i64)
                                (now-ms i64) (lease-exp i64) (dev-quarantined i64)
                                (cap-kind i64) (cap-ops i64) (cap-flags i64) (vec-idx i64) (irq-count i64)
                                (is-msi i64) (ir-enabled i64) (cfi-blocked i64)) -> bool
    (and (os-dev-lifecycle-ok cap-active anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen
                              cap-dev-ep live-dev-ep cap-slot-ep live-slot-ep now-ms lease-exp dev-quarantined)
         (fx= lease-exp 0) (fx= cap-kind 2) (in-p cap-ops 0 63) (fx= (fxand cap-ops 8) 8) (in-p cap-flags 0 31)
         (in-p irq-count 1 2048) (fx>= vec-idx 0) (fx< vec-idx irq-count)
         (bit-p is-msi) (bit-p ir-enabled) (bit-p cfi-blocked)
         (or (fx= is-msi 0) (fx= (fxand cap-flags 20) 0) (and (fx= ir-enabled 1) (fx= cfi-blocked 1)))))

  ;; Root 5 helper: the frame-kind and provenance rules (kind 1, application-lent, is reserved in v1).
  (def- dma-frame-ok ((caller-dom i64) (frame-kind i64) (frame-owner i64) (frame-holder i64)
                      (owner-hwm i64) (owner-sinks i64) (owner-frozen i64)) -> bool
    (and (fx= frame-holder caller-dom) (in-p owner-hwm 0 4) (in-p owner-sinks 0 63) (bit-p owner-frozen)
         (or (and (fx= frame-kind 0) (fx= frame-owner caller-dom)
                  (fx<= owner-hwm 1) (fx= owner-sinks 63) (fx= owner-frozen 0))
             (and (fx= frame-kind 2) (fx= frame-owner 1)))))

  ;; Root 5: install one IOMMU mapping: page-granular range inside the granted IOVA window,
  ;; permission within the cap, permitted frame kind, and an isolating IOMMU for untrusted holders.
  (def os-dev-dma-map-allowed-core ((cap-active i64) (anc-alive i64) (cap-boot i64) (live-boot i64)
                                    (cap-owner i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                                    (cap-dev-ep i64) (live-dev-ep i64) (cap-slot-ep i64) (live-slot-ep i64)
                                    (now-ms i64) (lease-exp i64) (dev-quarantined i64)
                                    (cap-kind i64) (cap-ops i64) (cap-flags i64)
                                    (iova-lo i64) (iova-hi i64) (iova i64) (len i64) (perm i64)
                                    (frame-kind i64) (frame-owner i64) (frame-holder i64)
                                    (owner-hwm i64) (owner-sinks i64) (owner-frozen i64) (iommu-ok i64)) -> bool
    (and (os-dev-lifecycle-ok cap-active anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen
                              cap-dev-ep live-dev-ep cap-slot-ep live-slot-ep now-ms lease-exp dev-quarantined)
         (fx= lease-exp 0) (fx= cap-kind 3) (in-p cap-ops 0 63) (fx= (fxand cap-ops 4) 4) (in-p cap-flags 0 31)
         (in-p perm 1 3) (fx= (fxand cap-ops perm) perm)
         (nat-p iova-lo) (nat-p iova-hi) (fx< iova-lo iova-hi) (page-p iova-lo) (page-p iova-hi)
         (nat-p iova) (page-p iova) (in-p len 4096 4503599627370495) (page-p len)
         (fx>= iova iova-lo) (fx<= len (fx- iova-hi iova))
         (dma-frame-ok caller-dom frame-kind frame-owner frame-holder owner-hwm owner-sinks owner-frozen)
         (bit-p iommu-ok) (or (fx= (fxand cap-flags 4) 0) (fx= iommu-ok 1))))

  ;; Root 6 helper: kind (only MMIO 0, IRQ 2, DMA 3 derive), op, flag and untrusted-target rules.
  (def- derive-shape-ok ((p-kind i64) (c-kind i64) (p-ops i64) (c-ops i64)
                         (p-flags i64) (c-flags i64) (target-untrusted i64)) -> bool
    (and (or (fx= p-kind 0) (fx= p-kind 2) (fx= p-kind 3)) (fx= c-kind p-kind)
         (in-p p-ops 0 63) (in-p c-ops 0 63) (fx= (fxand c-ops p-ops) c-ops)
         (in-p p-flags 0 31) (in-p c-flags 0 31) (fx= (fxand p-flags 1) 0) (fx= (fxand c-flags 1) 0)
         (fx= (fxand c-flags (fxand p-flags 30)) (fxand p-flags 30))
         (bit-p target-untrusted)
         (or (fx= target-untrusted 0)
             (and (fx= (fxand c-flags 12) 12) (fx= (fxand c-ops 48) 0)
                  (or (not (fx= c-kind 2)) (fx= (fxand c-flags 16) 16))))))

  ;; Root 6 helper: window, vector, depth and slot-quota narrowing; device caps never carry a finite lease.
  (def- derive-bounds-ok ((p-off i64) (p-len i64) (c-off i64) (c-len i64) (p-irqs i64) (c-irqs i64)
                          (p-depth i64) (c-depth i64) (p-lease i64) (c-lease i64) (dom-slots i64)) -> bool
    (and (nat-p p-off) (nat-p p-len) (nat-p c-off) (nat-p c-len)
         (fx>= c-off p-off) (fx<= (fx- c-off p-off) p-len) (fx<= c-len (fx- p-len (fx- c-off p-off)))
         (in-p p-irqs 0 2048) (in-p c-irqs 0 p-irqs)
         (in-p p-depth 0 7) (fx= c-depth (fx+ p-depth 1))
         (fx= p-lease 0) (fx= c-lease 0)
         (in-p dom-slots 0 127)))

  ;; Root 6: derive an attenuated child device cap from a live durable parent (no ONESHOT device caps in v1).
  (def os-dev-derive-allowed-core ((cap-active i64) (anc-alive i64) (cap-boot i64) (live-boot i64)
                                   (cap-owner i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                                   (cap-dev-ep i64) (live-dev-ep i64) (cap-slot-ep i64) (live-slot-ep i64)
                                   (now-ms i64) (lease-exp i64) (dev-quarantined i64)
                                   (p-kind i64) (c-kind i64) (p-ops i64) (c-ops i64)
                                   (p-off i64) (p-len i64) (c-off i64) (c-len i64)
                                   (p-irqs i64) (c-irqs i64) (p-flags i64) (c-flags i64)
                                   (p-depth i64) (c-depth i64) (c-lease i64)
                                   (target-untrusted i64) (dom-slots i64)) -> bool
    (and (os-dev-lifecycle-ok cap-active anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen
                              cap-dev-ep live-dev-ep cap-slot-ep live-slot-ep now-ms lease-exp dev-quarantined)
         (derive-shape-ok p-kind c-kind p-ops c-ops p-flags c-flags target-untrusted)
         (derive-bounds-ok p-off p-len c-off c-len p-irqs c-irqs p-depth c-depth lease-exp c-lease dom-slots)))

  ;; Root 7: one block command of count LBAs (count = wire NLB + 1) stays inside [cap-lo, cap-hi).
  (def os-dev-blk-range-ok ((cap-lo i64) (cap-hi i64) (lba i64) (count i64) (ns-lbas i64)) -> bool
    (and (nat-p cap-lo) (nat-p cap-hi) (nat-p ns-lbas) (nat-p lba)
         (fx< cap-lo cap-hi) (fx<= cap-hi ns-lbas) (in-p count 1 65536)
         (fx>= lba cap-lo) (fx<= lba cap-hi) (fx<= count (fx- cap-hi lba))))

  ;; Root 8: deliver one input event from an authorized device. Desktop profiles send every event only to the
  ;; input-router domain (and, while the desktop reports lock bootstrap, non-SAK keyboard events from an
  ;; unauthorized device too); other profiles send SAK only to the shell and other events only to focus.
  (def os-dev-input-route-ok ((dev-authorized i64) (dev-quarantined i64) (dev-epoch-ok i64) (event-sak i64)
                              (desktop i64) (target-dom i64) (router-dom i64) (focus-dom i64) (shell-dom i64)
                              (cap-active i64) (cap-owner i64) (cap-gen i64) (target-gen i64)
                              (cap-boot i64) (live-boot i64) (lock-bootstrap i64) (dev-is-kbd i64)) -> bool
    (and (bit-p dev-authorized)
      (bit-p lock-bootstrap)
      (bit-p dev-is-kbd)
      (fx= dev-quarantined 0)
      (fx= dev-epoch-ok 1)
      (bit-p event-sak)
      (bit-p desktop)
      (or (fx= dev-authorized 1)
          (and (fx= desktop 1) (fx= lock-bootstrap 1) (fx= dev-is-kbd 1) (fx= event-sak 0)))
      (id-p target-dom)
      (cond ((fx= desktop 1) (id-p router-dom)) ((fx= event-sak 1) (id-p shell-dom)) (t (id-p focus-dom)))
      (fx= cap-active 1)
      (fx= cap-owner target-dom)
      (id-p cap-gen)
      (fx= cap-gen target-gen)
      (id-p cap-boot)
      (fx= cap-boot live-boot)
      (cond
        ((fx= desktop 1) (fx= target-dom router-dom))
        ((fx= event-sak 1) (fx= target-dom shell-dom))
        (t (fx= target-dom focus-dom)))))

  ;; ---------------------------------------------------------------------------
  ;; Group B: brokers
  ;; ---------------------------------------------------------------------------

  ;; Root 9 helper: the current interval is valid at every quality (quality 0 carries [floor, ACC_MAX_ID]).
  (def- time-cur-ok ((cur-q i64) (cur-lo i64) (cur-hi i64) (floor i64)) -> bool
    (and (in-p cur-q 0 3) (nat-p floor) (nat-p cur-lo) (nat-p cur-hi) (fx<= cur-lo cur-hi) (fx<= floor cur-hi)))

  ;; Root 9: accept one time sample: no downgrade, quorum for AUTH, non-empty merged interval.
  (def os-time-sample-ok ((cur-q i64) (cur-lo i64) (cur-hi i64) (floor i64)
                          (src-q i64) (s-lo i64) (s-hi i64) (quorum-ok i64)) -> bool
    (and (time-cur-ok cur-q cur-lo cur-hi floor)
         (in-p src-q 1 3) (nat-p s-lo) (nat-p s-hi) (fx<= s-lo s-hi) (fx>= s-hi floor) (bit-p quorum-ok)
         (or (not (fx= src-q 3)) (fx= quorum-ok 1))
         (fx>= src-q cur-q)
         (or (fx> src-q cur-q)
             (fx<= (max2 (max2 cur-lo s-lo) floor) (min2 cur-hi s-hi)))))

  ;; Root 10: lower bound after an accepted sample (-1 on invalid input or downgrade).
  (def os-time-merge-lo ((cur-q i64) (cur-lo i64) (src-q i64) (s-lo i64) (floor i64)) -> i64
    (cond ((not (and (in-p cur-q 0 3) (in-p src-q 1 3) (nat-p cur-lo) (nat-p s-lo) (nat-p floor))) -1)
          ((fx> src-q cur-q) (max2 s-lo floor))
          ((fx= src-q cur-q) (max2 (max2 cur-lo s-lo) floor))
          (t -1)))

  ;; Root 11: upper bound after an accepted sample (-1 on invalid input or downgrade).
  (def os-time-merge-hi ((cur-q i64) (cur-hi i64) (src-q i64) (s-hi i64)) -> i64
    (cond ((not (and (in-p cur-q 0 3) (in-p src-q 1 3) (nat-p cur-hi) (nat-p s-hi))) -1)
          ((fx> src-q cur-q) s-hi)
          ((fx= src-q cur-q) (min2 cur-hi s-hi))
          (t -1)))

  ;; Drift allowance ceil(elapsed * ppm / 10^6) for 0 <= elapsed <= 2^42, 0 <= ppm <= 1000.
  (def- drift-ms ((elapsed-ms i64) (drift-ppm i64)) -> i64
    (fx/ (fx+ (fx* elapsed-ms drift-ppm) 999999) 1000000))

  ;; Inputs accepted by Roots 12-13.
  (def- widen-ok ((v i64) (elapsed-ms i64) (drift-ppm i64)) -> bool
    (and (nat-p v) (in-p elapsed-ms 0 4398046511104) (in-p drift-ppm 0 1000)))

  ;; Root 12: lower bound widened by drift and clamped to the floor (-1 if out of range).
  (def os-time-lo-at ((lo i64) (elapsed-ms i64) (drift-ppm i64) (floor i64)) -> i64
    (if (and (widen-ok lo elapsed-ms drift-ppm) (nat-p floor))
      (let ((v (fx- (fx+ lo elapsed-ms) (drift-ms elapsed-ms drift-ppm))))
        (if (fx> v 4503599627370495) -1 (max2 v floor)))
      -1))

  ;; Root 13: upper bound widened by drift (-1 if out of range).
  (def os-time-hi-at ((hi i64) (elapsed-ms i64) (drift-ppm i64)) -> i64
    (if (widen-ok hi elapsed-ms drift-ppm)
      (let ((v (fx+ (fx+ hi elapsed-ms) (drift-ms elapsed-ms drift-ppm))))
        (if (fx> v 4503599627370495) -1 v))
      -1))

  ;; Root 14: a certificate is acceptable only if valid across the whole interval (all in ms).
  (def os-time-cert-ok ((q i64) (now-lo i64) (now-hi i64) (not-before i64) (not-after i64) (min-q i64)) -> bool
    (and (in-p min-q 2 3) (in-p q 0 3) (fx>= q min-q)
         (nat-p now-lo) (nat-p now-hi) (fx<= now-lo now-hi)
         (nat-p not-before) (nat-p not-after) (fx<= not-before not-after)
         (fx<= not-before now-lo) (fx<= now-hi not-after)))

  ;; Root 15: SP 800-90B repetition count step: next count, or -1 on failure or invalid input.
  (def os-rng-rct-next ((count i64) (same i64) (cutoff i64)) -> i64
    (cond ((not (and (in-p cutoff 2 65535) (fx>= count 1) (fx< count cutoff) (bit-p same))) -1)
          ((fx= same 0) 1)
          ((fx>= (fx+ count 1) cutoff) -1)
          (t (fx+ count 1))))

  ;; Root 16: SP 800-90B adaptive proportion step over (count, pos): -1 on failure (checked first) or
  ;; invalid input, 0 when the window completes, else count + 65536 * pos.
  (def os-rng-apt-next ((count i64) (pos i64) (match i64) (window i64) (cutoff i64)) -> i64
    (cond ((not (and (in-p window 2 4096) (in-p cutoff 2 window) (fx>= pos 1) (fx< pos window)
                     (fx>= count 1) (fx<= count pos) (fx< count cutoff) (bit-p match))) -1)
          ((fx>= (fx+ count match) cutoff) -1)
          ((fx= (fx+ pos 1) window) 0)
          (t (fx+ (fx+ count match) (fx* 65536 (fx+ pos 1))))))

  ;; Root 17: release DRBG output only when seeded with >= 256 health-tested bits from sources still
  ;; healthy, below the reseed limit, in the live boot and the live restore generation.
  (def os-rng-release-ok ((seed-bits i64) (credited-healthy i64) (reseed-ctr i64) (reseed-max i64)
                          (drbg-boot i64) (live-boot i64) (gen-match i64) (quarantined i64)) -> bool
    (and (in-p seed-bits 256 4503599627370495) (fx= credited-healthy 1)
         (in-p reseed-max 1 281474976710656) (fx>= reseed-ctr 0) (fx< reseed-ctr reseed-max)
         (id-p drbg-boot) (fx= drbg-boot live-boot) (fx= gen-match 1) (fx= quarantined 0)))

  ;; Root 18: a watchdog client is alive iff its last kernel-stamped heartbeat is within period + grace.
  (def os-wdt-client-alive ((now-ms i64) (last-hb-ms i64) (period-ms i64) (grace-ms i64)) -> bool
    (and (nat-p now-ms) (nat-p last-hb-ms) (fx<= last-hb-ms now-ms)
         (in-p period-ms 1 86400000) (in-p grace-ms 0 86400000)
         (fx<= (fx- now-ms last-hb-ms) (fx+ period-ms grace-ms))))

  ;; Root 19: pet the hardware watchdog only with every critical client alive, the kernel tick
  ;; advancing, no transition pending, and (outside a trial boot) powerd alive, (in one) trial progress.
  (def os-wdt-pet-ok ((crit-total i64) (crit-alive i64) (tick-advanced i64) (powerd-alive i64)
                      (transition-pending i64) (quarantined i64) (trial-pending i64) (trial-progress i64)) -> bool
    (and (in-p crit-total 0 4096) (in-p crit-alive 0 crit-total) (fx= crit-alive crit-total)
         (fx= tick-advanced 1) (fx= transition-pending 0) (fx= quarantined 0)
         (bit-p powerd-alive) (bit-p trial-pending) (bit-p trial-progress)
         (if (fx= trial-pending 1) (fx= trial-progress 1) (fx= powerd-alive 1))))

  ;; Root 20: admit a REBOOT (1) or POWEROFF (2) request before its burn point.
  (def os-power-admit-ok ((cap-active i64) (cap-owner i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                          (cap-boot i64) (live-boot i64) (kind i64) (kind-mask i64)
                          (oneshot-required i64) (cap-oneshot i64) (binding-ok i64) (transition-pending i64)) -> bool
    (and (fx= cap-active 1) (id-p cap-owner) (fx= cap-owner caller-dom) (id-p cap-gen) (fx= cap-gen caller-gen)
         (id-p cap-boot) (fx= cap-boot live-boot)
         (or (fx= kind 1) (fx= kind 2)) (in-p kind-mask 0 3) (fx= (fxand kind-mask kind) kind)
         (bit-p oneshot-required) (bit-p cap-oneshot) (bit-p binding-ok) (fx= transition-pending 0)
         (or (fx= oneshot-required 0) (and (fx= cap-oneshot 1) (fx= binding-ok 1)))))

  ;; Root 21: commit an admitted transition: everything quiesced, or the kernel's own deadline path.
  (def os-power-commit-ok ((kind i64) (fs-quiesced i64) (devs-quiesced i64) (net-quiesced i64)
                           (force i64) (caller-dom i64) (deadline-passed i64)) -> bool
    (and (or (fx= kind 1) (fx= kind 2)) (bit-p fs-quiesced) (bit-p devs-quiesced) (bit-p net-quiesced)
         (bit-p force) (bit-p deadline-passed) (id-p caller-dom)
         (or (and (fx= fs-quiesced 1) (fx= devs-quiesced 1) (fx= net-quiesced 1))
             (and (fx= force 1) (fx= caller-dom 1) (fx= deadline-passed 1)))))

  ;; Root 22 helper: partition geometry (prog-unit <= program page <= erase block) and range placement.
  (def- flash-geom-ok ((off i64) (len i64) (erase-blk i64) (prog-unit i64) (ppage i64) (part-size i64) (part-off i64)
                       (wp-lo i64) (wp-hi i64)) -> bool
    (and (pow2-p erase-blk) (fx>= erase-blk 4096) (pow2-p prog-unit) (pow2-p ppage)
         (fx<= prog-unit ppage) (fx<= ppage erase-blk)
         (in-p part-size erase-blk 4503599627370495) (fx= (fxand part-size (fx- erase-blk 1)) 0)
         (nat-p part-off) (fx= (fxand part-off (fx- erase-blk 1)) 0) (fx<= part-off (fx- 4503599627370495 part-size))
         (nat-p wp-lo) (nat-p wp-hi) (fx<= wp-lo wp-hi)
         (fx>= len 1) (fx>= off 0) (fx<= len part-size) (fx<= off (fx- part-size len))
         (or (fx= wp-lo wp-hi) (fx<= (fx+ (fx+ part-off off) len) wp-lo) (fx>= (fx+ part-off off) wp-hi))))

  ;; Root 22: legality of one low-level flash command (1 READ, 2 PROGRAM, 3 ERASE, 4 INVALIDATE-PROGRAM);
  ;; a program command never crosses a program page.
  (def os-flash-op-ok ((op i64) (off i64) (len i64) (erase-blk i64) (prog-unit i64) (ppage i64) (part-size i64)
                       (part-off i64) (wp-lo i64) (wp-hi i64) (blank-cert i64) (reprog-ok i64)
                       (erase-no-rev i64) (in-erase i64) (power-fail i64) (quarantined i64) (read-only i64)) -> bool
    (and (in-p op 1 4) (flash-geom-ok off len erase-blk prog-unit ppage part-size part-off wp-lo wp-hi)
         (bit-p blank-cert) (bit-p reprog-ok) (bit-p erase-no-rev) (bit-p in-erase)
         (bit-p power-fail) (bit-p quarantined) (bit-p read-only)
         (or (fx= op 1)
             (and (fx= power-fail 0) (fx= quarantined 0) (fx= read-only 0)
                  (cond ((fx= op 2) (and (fx= (fxand off (fx- prog-unit 1)) 0) (fx= (fxand len (fx- prog-unit 1)) 0)
                                         (fx<= (fx+ (fxand off (fx- ppage 1)) len) ppage)
                                         (fx= blank-cert 1) (fx= in-erase 0)))
                        ((fx= op 3) (and (fx= (fxand off (fx- erase-blk 1)) 0) (fx= len erase-blk)))
                        (t (and (fx= (fxand off (fx- prog-unit 1)) 0) (fx= (fxand len (fx- prog-unit 1)) 0)
                                (fx<= (fx+ (fxand off (fx- ppage 1)) len) ppage)
                                (fx= in-erase 1) (fx= reprog-ok 1) (fx= erase-no-rev 1))))))))

  ;; Root 23: whole-operation outcome: 0 OK, 1 NOT-ISSUED, 2 INDETERMINATE, 3 ECC-FAULT, -1 invalid.
  (def os-flash-outcome ((op i64) (any-started i64) (all-ok i64) (jrec-maybe-durable i64)
                         (delivered-untrusted i64) (ecc-uncorr i64) (timed-out i64)) -> i64
    (cond ((not (and (in-p op 1 4) (bit-p any-started) (bit-p all-ok) (bit-p jrec-maybe-durable)
                     (bit-p delivered-untrusted) (bit-p ecc-uncorr) (bit-p timed-out)
                     (or (fx= all-ok 0) (and (fx= any-started 1) (fx= timed-out 0) (fx= ecc-uncorr 0)))
                     (or (fx= ecc-uncorr 0) (and (fx= op 1) (fx= any-started 1))))) -1)
          ((fx= all-ok 1) 0)
          ((and (fx= any-started 0) (fx= jrec-maybe-durable 0) (fx= delivered-untrusted 0)) 1)
          ((fx= ecc-uncorr 1) 3)
          (t 2)))

  ;; Root 24: certify one program unit as blank (block state 0 FRESH, 1 OPEN, 2 PENDING, 3 BAD).
  (def os-ej-blank-cert ((reads-erased i64) (ecc-clean i64) (blk-state i64)
                         (unit-idx i64) (cert-from i64) (units-per-blk i64)) -> bool
    (and (fx= reads-erased 1) (fx= ecc-clean 1) (in-p blk-state 0 1)
         (in-p units-per-blk 1 32768) (in-p cert-from 0 units-per-blk)
         (fx>= unit-idx cert-from) (fx< unit-idx units-per-blk)
         (if (fx= blk-state 0) (fx= cert-from 0) (fx>= cert-from 1))))

  ;; Root 25: one journal replay step for a logical block; returns state + 4 * cert_from, or -1.
  ;; Record kinds (Appendix B.2): 3 INTENT, 4 DONE, 5 PROG(a = start unit, b = end unit), 6 BAD (the
  ;; wrapper applies BAD(phys) to the logical block mapped to phys; a pending erase keeps it PENDING).
  (def os-ej-cert-next ((blk-state i64) (cert-from i64) (units-per-blk i64)
                        (rec-kind i64) (rec-a i64) (rec-b i64)) -> i64
    (cond ((not (and (in-p blk-state 0 3) (in-p units-per-blk 1 32768) (in-p cert-from 0 units-per-blk)
                     (or (not (fx= blk-state 0)) (fx= cert-from 0))
                     (or (not (fx= blk-state 1)) (fx>= cert-from 1))
                     (or (fx< blk-state 2) (fx= cert-from units-per-blk)))) -1)
          ((fx= rec-kind 3) (if (and (fx= rec-a 0) (fx= rec-b 0)) (fx+ 2 (fx* 4 units-per-blk)) -1))
          ((fx= rec-kind 4) (if (and (fx= blk-state 2) (in-p rec-a 0 4294967295) (in-p rec-b 0 4294967295)) 0 -1))
          ((fx= rec-kind 5) (if (and (fx<= blk-state 1) (fx>= rec-a cert-from) (fx< rec-a rec-b) (fx<= rec-b units-per-blk))
                              (fx+ 1 (fx* 4 rec-b))
                              -1))
          ((fx= rec-kind 6) (if (and (fx= rec-a 0) (fx= rec-b 0)) (fx+ (if (fx= blk-state 2) 2 3) (fx* 4 units-per-blk)) -1))
          (t -1)))

  ;; Root 26: advance an OTP thermometer counter to value (never backwards, never past capacity).
  (def os-otp-advance-ok ((cur i64) (value i64) (capacity i64)) -> bool
    (and (in-p capacity 1 65535) (in-p cur 0 capacity) (in-p value cur capacity)))

  ;; Root 27: a sensor may be powered (and capture) only while its controlling channel is alive, its
  ;; privacy indicator is guaranteed (led-class 0 NONE needs the display indicator, 1 SOFTWARE a lit
  ;; readback), and its AOSCP1 capture permit names this sensor and session, the live boot and power cycle,
  ;; and is unexpired.
  (def os-sensor-on-ok ((channel-alive i64) (led-class i64) (led-readback i64) (ui-indicator i64)
                        (permit-boot i64) (live-boot i64) (permit-sensor i64) (sensor i64) (permit-sess i64) (sess i64)
                        (permit-power-epoch i64) (live-power-epoch i64) (now-ms i64) (permit-expires-ms i64)) -> bool
    (and (fx= channel-alive 1) (in-p led-class 0 2) (bit-p led-readback) (bit-p ui-indicator)
         (id-p permit-boot) (fx= permit-boot live-boot)
         (id-p sensor) (fx= permit-sensor sensor) (id-p sess) (fx= permit-sess sess)
         (id-p live-power-epoch) (fx= permit-power-epoch live-power-epoch)
         (nat-p now-ms) (nat-p permit-expires-ms) (fx< now-ms permit-expires-ms)
         (cond ((fx= led-class 2) t)
               ((fx= led-class 1) (fx= led-readback 1))
               (t (fx= ui-indicator 1)))))

  ;; Root 28: a consent-bound broker request (time SET, input AUTHORIZE, REBOOT, POWEROFF) presents a
  ;; live, unexpired ONESHOT cap held by the caller, bound to its arguments, minted by the live minter
  ;; instance in the live display epoch, burned by the live consumer incarnation before any lock fence.
  (def os-consent-ok ((cap-active i64) (cap-holder i64) (caller-dom i64) (cap-gen i64) (caller-gen i64)
                      (cap-boot i64) (live-boot i64) (cap-oneshot i64) (binding-ok i64)
                      (minter-gen i64) (live-minter-gen i64) (consent-epoch i64) (live-consent-epoch i64)
                      (consumer-gen i64) (live-consumer-gen i64) (lock-ok i64)
                      (now-ms i64) (expires-ms i64)) -> bool
    (and (fx= cap-active 1) (id-p cap-holder) (fx= cap-holder caller-dom) (id-p cap-gen) (fx= cap-gen caller-gen)
         (id-p cap-boot) (fx= cap-boot live-boot) (fx= cap-oneshot 1) (fx= binding-ok 1)
         (id-p minter-gen) (fx= minter-gen live-minter-gen)
         (id-p live-consent-epoch) (fx= consent-epoch live-consent-epoch)
         (id-p live-consumer-gen) (fx= consumer-gen live-consumer-gen) (fx= lock-ok 1)
         (nat-p now-ms) (id-p expires-ms) (fx< now-ms expires-ms))))
```
