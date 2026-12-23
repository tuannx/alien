# Alien OS Stage 1 Verified & Measured Boot (`examples/alien_os/boot_stage1`)

Freestanding (`--caps none`) Stage 1 verified and measured boot implementation for Alien OS, implementing Section 6.2 Steps 0 through 10, Section 6.3 (`AOSV1` measurement chain), Section 6.5 (static `ET_EXEC` ELF64 admission for kernel and user-domain `os_init`, live-memory budget check, and Appendix B.13 `BootHandoff` / secret-page generation), Section 4.5 Step 5 (`C3` rotation commit), Section 8.7 (replay-idempotent factory-reset phase 1 and completion fence), and Section 8.8 (`AOSCR1` operator-confirmed ceremonies) of `docs/designs/os/alien-os-boot-pkg-keystore-design.md`.

## Module Closure

`stage1.aln` imports strictly the freestanding Stage 1 module closure (Section 2.2):

- `result`, `os_sys` (error tokens only; zero `os_sys` trap invocations), `os_boot_access` (proven access roots)
- `os_boot_codec` (`AOST1`, `AOSU1`, `AOSA1`, `AOSCR1`, `BootHandoff`, secret page, kernel & user-domain static `ET_EXEC` ELF64 admission)
- `os_boot_blob` (streaming SHA-256 `BlobRef` verification)
- `os_boot_sig` (hybrid Ed25519 + ML-DSA-65 signature counting; authenticate-before-parse enforced before `AOSU1`/`AOST1` decoding)
- `os_boot_kdf` (HKDF-SHA-256 mode-bound secret derivation)
- `os_boot_ctl` (`AOSC` selection, `BCB-RESET`, Step 7 publication, `W3` remaining publication ledger, anchor copy states)
- `os_keystore_be` (`KeystoreBackend` trait)

It links zero AlienFS modules, zero AlienNet modules, zero `crypto_safe`, zero `os_keystore_sim`, and zero `os_boot_commit`. Transitive import closure and zero-trap checks are enforced by `tests/os/run_os_stage1_commit_test.aln`.

## Platform Boundary & Pending HW-HAL Leaves

`stage1-boot` takes a `Stage1Config` (static board/build constants pinned inside Stage 1's signed read-only image, including `has-otp-floors` and user-domain `init` virtual bounds) and a `Stage1Platform` callback record binding:

- `ks-be` (`os.keystore_be/KeystoreBackend`) and `bcb-be` (`os.boot_ctl/BootBackend`)
- pre-boot slot and anchor-copy readers, `AOSCR1` mailbox reader, non-mutating `presence-held` probe, console/presence ceremony confirmation hook, physical recovery/dev trigger hook
- fallible hardware security leaves: `dma-isolate` (pre-secret DMA cut), `wdt-arm`, `otp-lock`, `otp-uds-lock`, `rec-wp` (power-on recovery write protection on non-vendor boots), `exit-bs` (`ExitBootServices`), fallible per-exchange `retire-bufs`, `ph-check`, `session-sweep`, `tpm-pre-unseal` (TPM classification: `0=EMPTY`, `1=INCOMPLETE`, `2=OPERATIONAL`, `3=TAMPERED`), `tpm-cleanup-incomplete` (reverse-order cleanup returning `Ok(0=EMPTY)`), `tpm-provision` (Section 8.2 provisioning returning `Ok(0)` before Stage 1 closes PCR 12, sweeps sessions, and retires buffers), `tpm-verify-op` (post-close Section 6.2 (i)-(v) integrity check returning pinned 34-byte SRK Name), 3-outcome `pcr13-extend` (`OK`, `IDLE-INDET`, `FATAL`), `load-image` (loads verified kernel `ElfSeg`s, `init`, and `SysBundle` slice into zero-filled owned RAM and returns the full page allowlist), and final `scrub-and-enter` stub.

Hardware-platform entry carriers (PVH / Multiboot2 / Linux `Image` DTB, SPINE-9 (k)), the assembly RAM-scrub-and-enter stub (SPINE-9 (m)), CRB/TIS MMIO buffer-retirement leaves (SPINE-9 (n)), and the concrete board adapter binding `lib/os/keystore_tpm_s1.aln` directly to a hardware TPM transport remain pending HW-HAL implementation.

## Verification

Tested end-to-end across callback-driven `os_keystore_sim`, dual-mirror NOR `BootBackend` (including `SINGLE-FROZEN` peer-UNKNOWN faults and `CTR-BOOT` readback faults), and `os_keystore_tpm_s1` CS-3 parity by `examples/alien_os/boot_stage1/stage1_test.aln`, invoked together with `BootHandoff`/ELF64/`os_boot_commit`/formatter and transitive-closure checks by `tests/os/run_os_stage1_commit_test.aln` under `make verify-alienboot`.

Live `/dev/kvm` + TCG `libtpms` CRB MMIO qualification (`tests/os/run_os_bpk_kvm_test.aln`, K1..K11) runs the Pure-Alien host VMM (`stage1_kvm_vmm_{cli,elf,tpm,main}.aln`, compiled with `build/alien -O2 --strict-types --out-obj`) linked against the razor-thin KVM ioctl/mmap/signal and `libtpms` NV callback C-ABI shim (`stage1_kvm_vmm.c`).
