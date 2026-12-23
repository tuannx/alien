# AlienOS Desktop Shell V2 Design: Interactive WM 2.0, Verified App Store, Freestanding Alien Bare-Metal KVM/AArch64 Compositor, and Live Media DSP

Status: **Shipped / Archived Historical Design Record** (implemented on `main`; approved v15.1 across Waves V2-1, V2-2, and V2-3 with full Lean 4, Node v24, and KVM verification; see live documentation in [`docs/os-desktop.md`](../../os-desktop.md)).

---

## 1. Scope, Goals, and Non-Goals

Expands the V1 [AlienOS Desktop Shell](alien-os-desktop-shell-design.md) across three pillars while keeping cold `alien_os_desktop.wasm` free of heavy codecs and package verifiers:
- **Pillar A (Interactive UX & Demo `AOSA1` App Store):** Window Manager 2.0 (`lib/os/wm.aln` + `lib/os/ui_v2_sm.aln` snap-tiling, drag, resize, z-order), capability-scoped UTF-8 clipboard (`CLIP-CAP <= 4,096 B` under V1 Root 10/11), and lazy-loaded hybrid Ed25519 + ML-DSA-65 `AOSA1` verifier (`alien_pkg_verify.wasm`) reusing Boot Roots 13-15.
- **Pillar B (Freestanding Alien Bare-Metal `T3-HW` Compositor & AArch64 Parity):** replaces all guest C11 TCB/scanout pixel loops with 6 freestanding Typed Alien-S leaves (`desktop_hw_leaves.aln`, `<= 6` ABI register words each), adds trusted-VMM interactive KVM fixture mode (`desktop_hw_vmm`), and verifies AArch64 AAPCS64 ELF64 parity under `qemu-aarch64`.
- **Pillar C (Opt-In Live Camera/Mic, Compiled `lib/audio_rt` Wasm DSP, and `AlienTerm`):** browser `getUserMedia` behind V1 `CameraCap`/`MicCap` overlays and kernel-owned `MediaSlotState` retirement (`M-HW-STOP`), lazy zero-import `adsp-wasm32-bundle-v1` DSP (`alien_audio_dsp.unshared.wasm`), and `AlienTerm` (`dom=4`) capability-scoped shell.

Non-goals: AlienFS CoW/sync UI belongs to [`alien-os-desktop-fs-sync-v2-design.md`](alien-os-desktop-fs-sync-v2-design.md); full-system QEMU is not required; strict same-origin CSP (`connect-src 'self'`, `img-src 'self'`) stays intact.

---

## 2. Core Architecture and Invariants

### 2.1 Zero-Bloat Cold-Boot Partitioning and Honest `T3-Wasm` TCB

Cold `alien_os_desktop.wasm` retains `0` Wasm imports (`483,880 B` gzip V1 baseline) containing only scalar V2 guards, WM 2.0 snap helpers, clipboard ledger, and self-only info projection. Heavy assets (`alien_pkg_verify.wasm`, `alien_calc.wasm`, `alien_audio_dsp.unshared.wasm`, `alien_term.wasm`) fetch `0 B` on cold boot (`V2-COLD-0`).

### 2.2 Pillar A: Window Manager 2.0, Capability Clipboard, and Demo `AOSA1` Installer

<a id="221-window-manager-20-libos_wmaln--libos_ui_v2_smaln"></a>
#### 2.2.1 Window Manager 2.0 (`lib/os/wm.aln` + `lib/os/ui_v2_sm.aln`)

Enforces authoritative content-rectangle bounds (`min_content_y = strip_h + title_h = 68`, `w >= 320`, `h >= 120`, zero trusted-strip overlap), closed snap modes (`WM-SNAP-NONE/LEFT/RIGHT/MAX`), and per-contact vs global pointer fencing (`os-ui-v2-wm-grab-live-ok`).

#### 2.2.2 Capability-Scoped Clipboard (`CLIP-CAP`)

Kernel-owned UTF-8 clipboard (`<= 4,096 B`) separating local-slot noninterference (`mode = 0`) from TCB-confirmed cross-app handoff (`Root 18` + `SINK-UI-RENDER | SINK-IPC-LOCAL` provenance merge via `os-ui-v2-clip-{write,grant-mint,read}-ok`).

#### 2.2.3 Demo `AOSA1` App Installer (`AlienStore`)

Lazy zero-import `alien_pkg_verify.wasm` checks hybrid Ed25519 + ML-DSA-65 `AOSA1`/`AOSPKG2` packages against Boot Roots 13-15 (`os-ui-v2-install-{ceiling,commit}-ok`), staging demo `TC1` apps (`alien_calc.wasm`) strictly after Root 18 consent.

### 2.3 Pillar B: Freestanding Alien Bare-Metal `T3-HW` Compositor, Interactive KVM Fixture, and AArch64 Parity

#### 2.3.1 Six Freestanding Compositor & Strip Leaves (`desktop_hw_leaves.aln`)

Six `--strict-unpriv` Typed Alien-S leaves with two-phase outer/decoded slice validation and Ring-0 scanout custody (`V2-HW-COMPOSITOR`, zero C11 TCB/scanout pixel loops in guest): `dhw_aln_app_fill_rect`, `dhw_aln_app_blit`, `dhw_aln_app_dim_blank`, `dhw_aln_draw_text_app`, `dhw_aln_paint_strip`, and `dhw_aln_verify_strip`, pinned by `CANONICAL-STRIP-V2` (exact `204,800`-byte RGBA parity across x86-64, Wasm32, KVM, and AArch64).

#### 2.3.2 Trusted-VMM Interactive Linux `/dev/kvm` Fixture (`desktop_hw_vmm`)

Adds anchored Unix-socket control (`O_NOFOLLOW` `validate_safe_dir`, `0600` bind, safe `SNAP` names), atomic single-exit `DHW_INP_REG_CLAIM`, separate priority `DHW_INP_REG_SAK_LATCH` + `DHW_GPU_REG_LOCK_GEN` lock verification, `KVM_CAP_IMMEDIATE_EXIT` + `SIGALRM` watchdog, and `DHW_GPU_REG_LAST_EV_SEQ` correlation (disclosed honestly as `EV-F` test fixture, not physical `EV-L`).

#### 2.3.3 AArch64 `T3-HW` Freestanding Leaf Emission & Parity Harness

Emits AArch64 AAPCS64 ELF64 objects for all 11 freestanding leaves verified under `qemu-aarch64` (`tests/os/run_os_desktop_hw_a64_test.aln`) for ABI register mapping, 16-byte stack alignment, callee-saved preservation, and exact pixel parity.

### 2.4 Pillar C: Opt-In Live Hardware Camera/Mic, Compiled `lib/audio_rt` DSP, and `AlienTerm`

#### 2.4.1 Opt-In Live Hardware Capture, V1 Root 15 Permit, and Kernel-Owned `MediaSlotState` Retirement (`M-HW-STOP`)

Defaults to deterministic `'fixture'` mode; opt-in `'live'` mode tracks per-sensor slots (`SLOT-IDLE -> SLOT-PENDING -> SLOT-ACTIVE -> SLOT-RETIRING -> SLOT-PERMANENTLY-HELD`) across 5 lifecycle cuts guarded by V1 Root 15 and unified `500 ms` `M-HW-STOP` retirement (honestly disclosing browser `track.readyState === 'ended'` scope and unsettled `getUserMedia()` exemption).

#### 2.4.2 Certified Public `MIC` Authority, Production Rate Continuity, & Self-Contained Lazy `lib/audio_rt` DSP Node (`desktop_adsp_processor.mjs`)

Leaves `desktop_worklet.mjs` unmodified (pinned SHA-256), runs 48 kHz / 20 ms continuity, and attaches an optional self-contained zero-import `desktop_adsp_processor.mjs` TCB audio meter (`alien_audio_dsp.unshared.wasm`: 1 mono `f32` -> 18 `f32` RMS/VAD/band channels, failure-isolated from capture).

#### 2.4.3 `AlienTerm` (`dom=4`) Capability-Scoped Developer Shell

Runs on canonical `dom=4` (`<= 64` Wasm pages / 4 MiB, `TC1` ABI, zero JS `eval`, self-only `ui_self_info` syscall, checked 64-bit integer evaluator capped at `512 B` / `128` tokens / `4,096` cells + `250 ms` external host watchdog).

---

## 3. Formal Verification & Proof Plan (Init-Only Lean 4.36.0)

Extracts 13 pure zero-import scalar guards from `lib/os/ui_v2_sm.aln` into `bench/verify/os/OsUiV2SmExtracted.lean` and proves **93 public theorems** in `bench/verify/os/OsUiV2SmSafety.lean` (`V2-T1..V2-T6` composing with `OsBootAccessExtracted` and `OsUiAccessExtracted`, `0 sorry`, wired into `make verify-os-ui` and `make verify`), backed by wrapper trace suite `V2-T7` and `>= 14` semantic mutation kills in `tests/os/run_os_ui_v2_sm_test.aln`.

---

## 4. Benchmark & Footprint Targets

Lazy bundle caps (`alien_pkg_verify.wasm <= 160 KiB`, `alien_audio_dsp.unshared.wasm <= 40 KiB`, `alien_calc.wasm <= 35 KiB`, `alien_term.wasm <= 45 KiB` gzip; `0 B` cold fetch), three separable Audio DSP metrics (Node Wasm32 per-quantum latency, Chromium `OfflineAudioContext` parity, real-time credited payload coverage), `CANONICAL-STRIP-V2` 4-target exact RGBA parity, and interactive KVM round-trip measurements.

---

## 5. Wave Plan and Named Verification Gates

All three waves (`V2-1`, `V2-2`, `V2-3`) landed on `main` and pass `tests/os/run_os_ui_v2_sm_test.aln --require-lean`, `tests/run_os_desktop_test.aln`, `tests/os/run_os_desktop_hw_kvm_test.aln --require-kvm`, `tests/os/run_os_desktop_hw_a64_test.aln`, and `tests/web/desktop_e2e_test.aln --require-browser`.
