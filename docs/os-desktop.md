<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-os-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/alien-os-banner-light.svg">
    <img src="assets/alien-os-banner-light.svg" alt="AlienOS Desktop Shell User Guide" width="440">
  </picture>
</p>

# AlienOS Desktop Shell User Guide

**AlienOS Desktop Shell** ([`examples/alien_os/desktop/`](../examples/alien_os/desktop/README.md)) is a pure-Alien, capability-isolated microkernel desktop environment running across two execution profiles: a **zero-server `T3-Wasm` browser desktop** with zero ambient Wasm imports and a **bare-metal `T3-HW` KVM desktop** backed by hardware Ring-3 CR3 isolation, LAPIC timer/IPI preemption, and TPM 2.0 CRB NV counters.

**Try the live interactive zero-server demo:** [https://alienlang.github.io/alien/desktop/](https://alienlang.github.io/alien/desktop/) (unlock with fixture passphrase `alien-demo-unlock`, then open **Attack Lab** inside `SecInspector` or toggle the lazy-loaded **V16 HTML5** engine inside `AlienBrowser`).

<p align="center">
  <img src="assets/alien-os-desktop-showcase.gif" alt="AlienOS Desktop Shell interactive showcase" width="640">
</p>

*Live-captured zero-server `T3-Wasm` AlienOS Desktop (`640x400`, 24 frames): trusted passphrase unlock, TCB Launcher, interactive drag and authoritative WM 2.0 `x=4`/`x=642` Snap-Left/Snap-Right tiling (`AlienFiles` + `AlienBrowser` with atomic `dom=100` `SUB` sync), `AlienTerm` (`dom=4`, `--caps none`), live Camera and Mic consent with dual `CAM` + `MIC` strip indicators, `SecInspector` grant auditing, and SAK teardown.*

---

---

## Performance & Footprint

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../bench/alien_os/charts/desktop_bench_dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../bench/alien_os/charts/desktop_bench_light.svg">
    <img src="../bench/alien_os/charts/desktop_bench_light.svg" alt="AlienOS Desktop compositor and routing benchmark" width="520">
  </picture>
</p>

Verified metrics from [`bench/alien_os/results/desktop_results.json`](../bench/alien_os/results/desktop_results.json) (matching 52-bit `1280x40` strip FNV-1a digest `1105983313066077` across Alien Native, C11 `-O3`, V8 JS, and Alien Wasm32) and [`build_desktop.aln`](../examples/alien_os/desktop/build_desktop.aln):

- **Cold Kernel Footprint (`alien_os_desktop.wasm`, with built-in persistent AlienFS, WM 2.0, Capability Clipboard, AlienStore staging & Lean-extracted session/V2 SMs):**
  - **311.4 KiB** gzip (`318,855 B` gzip `<= 385,000 B` ratchet / `802,984 B` raw; optional fixture-only [`desktop_core_wasm.aln`](../examples/alien_os/desktop/desktop_core_wasm.aln) is **195.8 KiB** gzip)
  - **0** Wasm imports (`19` C-ABI function exports plus `memory`)
  - **0 B** `T2` desktop symbol delta
- **Lazy Opt-In Wasm32 Modules (`0 B` fetched on cold boot):**
  - `alien_audio_dsp.unshared.wasm`: **2.5 KiB** gzip (`2,547 B` gz / `5,083 B` raw, `0` imports, `13.6 us` p50 48 kHz & 44.1 kHz per 128-sample block in Node v24 Wasm32 + real Chromium `OfflineAudioContext`/`AudioContext` verified)
  - `alien_term.wasm` (`dom=4` TC1): **~13.7 KiB** gzip (`<= 45 KiB` cap, `<= 64` pages)
  - `alien_calc.wasm` (signed `AOSPKG2` Store demo, TC1): **~15.2 KiB** gzip (`<= 35 KiB` cap, `<= 64` pages)
  - `alien_pkg_verify.wasm` (hybrid Ed25519 + ML-DSA-65 `AOSPKG2` verifier): **~107 KiB** gzip (`<= 160 KiB` cap, `0` imports)
  - `alien_browser_v16.wasm`: **207.1 KiB** gzip (`212,081 B` gz / `573,121 B` raw, `0` imports)
- **Compositor & Input Routing Latency (Native x86-64, pinned idle physical core, `host_load_1m = 36.66`):**
  - **8.81 us** p50 (`14.89 us` p99) `1280x800` 10% clustered damage composition (`0.98x` vs C11 `-O3` at `8.61 us` p50 / `12.21 us` p99, `Active WIP (optimization in progress)`; **1.88x** faster than V8 JS at `16.59 us`)
  - **88.78 us** p50 (`103.36 us` p99) `1280x800` 100% full damage composition (**1.48x** faster p50 and **1.43x** faster p99 than matched-source C11 `-O3` at `131.58 us` / `147.89 us`, and **1.82x** faster than V8 JS at `161.63 us`, via `-O2` bulk-fill dispatch and guarded affine fill dead-store trimming)
  - **0.023 us** (`23 ns`) p50 input focus routing; **2 ns** p50 (`2 ns` p99) inlined `Root6` commit guard (C11 [`desktop_c_ref.c`](../bench/alien_os/rivals/desktop_c_ref.c) marks `root6_commit_ok` `noinline, noipa` -> `7 ns`, different call contract; V8 JS `12.11 ns`); **4.18 us** `Compact48` decode (`5.57 us` p99); **2.19 ms** still PNG encode (`2.93 ms` p99); **223 us** adverse 56-surface scene
  - **3.29 us** p50 (`4.57 us` p99) safe dynamic 1-row L1 TCB strip self-check (p50-only **1.01x** ahead of matched C11 `-O3` 1-row L1 ref at `3.31 us`; p99 `4.57 us` trails C11 `3.42 us`, `Active WIP (optimization in progress)`; **3.00x** faster than full 204.8 KiB C11 scratch `9.84 us`, **21.69x** faster than V8 JS `71.24 us`; `0` bounds checks, delta-skipping glyph loops, 32 B seed doubling, 32B-aligned zero-peel AVX2 `vpxor+vptest`)
- **Compositor & Input Routing Latency (`T3-Wasm`, Node v24; Wasm32 reports 500-op compose / 25-op strip batch-mean p50/p99 alongside V8 JS per-op p50/p99):**
  - **9.91 us** batch-mean p50 (`10.10 us` batch-mean p99) `1280x800` 10% clustered damage composition (V8 JS per-op reference: `16.59 us` p50 / `205.12 us` p99)
  - **97.80 us** batch-mean p50 (`98.29 us` batch-mean p99) `1280x800` 100% full damage composition (V8 JS matched-source `TypedArray.fill/set` per-op reference: `161.63 us` p50 / `182.87 us` p99; lowered via large-fill `memory.fill` dispatch and guarded affine fill dead-store trimming)
  - **0.09 us** p50 input focus routing; **1.68 ns** p50 (`1.96 ns` batch-mean p99) inlined `Root6`; **9.08 us** `Compact48` (`65.04 us` p99); **8.33 ms** still PNG encode (`9.04 ms` p99)
  - **22.39 us** batch-mean p50 (`42.39 us` batch-mean p99) 1-row L1 TCB strip self-check (V8 JS full 204.8 KiB scratch alloc+render per-op reference: `71.24 us` p50 / `2125.96 us` p99)
- **Real-Browser & Mobile Safari Verification:**
  - Headless Chromium (`1280x800@1x` & `390x844@2x`): all 15 Node E2E groups (incl. 120-step hostile IPC fuzz), real-browser interactive journey (zero CSP errors, exact 1:1 DPR, SAK camera/mic indicator teardown), real IDB/OPFS persistence gate, and `OfflineAudioContext`/`AudioContext` DSP worklet gate pass.
  - Real iOS 26.2 Mobile Safari (iPhone 17 Pro Simulator, `@3x` Retina `1206x800` canvas): zero uncaught errors, zero horizontal overflow (`scrollWidth = 402 === innerWidth = 402`), live `AOSD1` attestation, and verified lock-to-unlocked TCB strip transition.

---

---

## Architecture & Trusted Path

AlienOS Desktop separates every application, media decoder, browser tab, and system overlay into distinct capability-confined domains governed by a single verified `AOSD1` topology certificate ([`lib/os/ui_profiles.aln`](../lib/os/ui_profiles.aln)).

- **Canonical 8-Row `AOSD1` Topology (`lib/os/ui_profiles.aln`, `11` Runtime Domains incl. `dom=1/2` & `dom=100`):**
  - **System & TCB Domains:** `dom=1` (`os.init` / session lock), `dom=2` (system confirm), `dom=11` (`SecInspector` read-only provenance & grant auditor), `dom=14` (TCB display/compositor/WM authority), and `dom=16` (audio/media arbiter).
  - **Isolated Built-In Apps & Dynamic Store Range:** `dom=3` (`AlienFiles` gallery and OPFS storage), `dom=4` (`AlienTerm` developer shell with self-only `ui_self_info` projection and isolated `alien_term.wasm` S-expression evaluator), `dom=5` (`AlienBrowser` chrome), `dom=6` (`AlienPic` photo viewer with `CameraCap` `cam-sinks=27` and `MicCap` `mic-sinks=3` consent), `dom=17` (`ui_decode` sandboxed PNG decoder under W6 pool limits), `dom=64..99` (monotonic never-reused `AlienStore` installed-app range, strictly below `dom=100`), and `dom=100` (`AlienBrowser` commit-only `KIND-SUB` tab surface with `c_in_mask = 0`).
- **TCB Trusted Strip (`[0, W) x [0, 40)`):**
  - Every frame reserves the top 40 device pixels strictly for the kernel compositor (`os.display_paint`).
  - Untrusted app windows are clamped strictly below the strip (`title_y >= 40`, content `y >= 68`) and cannot paint, spoof, or overlap the `CAM` / `MIC` hardware indicators, session lock state, or launcher trigger.
  - All sensitive actions (Launcher, Camera/Mic consent, Photo Picker consent, Cross-Domain Clipboard Paste `SYSTGT-CLIPBOARD = 8`, Store Install `CONSENT-INSTALL = 8`, Grant Revocation, and SAK System Menu) render at full luminance on Layer 3 over 35%-dimmed application layers and enforce a 400 ms exposure delay before accepting approval.
- **Zero-Import `T3-Wasm` Microkernel (`alien_os_desktop.wasm`):**
  - Compiled from [`examples/alien_os/desktop/desktop_wasm.aln`](../examples/alien_os/desktop/desktop_wasm.aln) (thin ~346 LOC `!ffi` shell backed by Lean-extracted [`lib/os/ui_session_sm.aln`](../lib/os/ui_session_sm.aln), [`lib/os/ui_v2_sm.aln`](../lib/os/ui_v2_sm.aln), [`lib/os/ui_svc_v2.aln`](../lib/os/ui_svc_v2.aln), and [`lib/os/ui_svc_wm.aln`](../lib/os/ui_svc_wm.aln) plus built-in persistent AlienFS) with **0 Wasm imports** and 1 linear memory (`<= 385,000 B` gzip budget; `19` C-ABI function exports).
  - Exposes MAC-authenticated disjoint host/app handles, honest two-step presentation handoffs (`host_report_present`), strict 1:1 DPR view qualification, sticky `framed_ro` view-only latching if embedded in an iframe, split `ptr_fence_gen` vs `session_fence_gen` fencing, and a kernel-owned ordered pointer ingress queue.
  - Each of the 6 certified built-in application and decoder workers (`alien_files`, `alien_term`, `alien_browser`, `alien_pic`, `sec_inspector`, `ui_decode`) compiles under `TC1` (`--wasm-import-memory`, zero Section 5 defined memory, `<= 64` pages for `alien_term.wasm`) and passes binary schema and SHA-256 CID pinning before instantiation.
- **Bare-Metal `T3-HW` Hardware Profile (`/dev/kvm` & AArch64 Freestanding Leaves):**
  - Runs the same verified AlienOS decision kernel on x86-64 hardware with 6 freestanding Typed Alien-S compositor/strip leaves ([`examples/alien_os/desktop_hw/desktop_hw_leaves.aln`](../examples/alien_os/desktop_hw/desktop_hw_leaves.aln), `<= 6` ABI words each, verified by `alien-ir-verify --strict-unpriv`), per-domain Ring-3 CR3 page tables, LAPIC timer/IPI preemption, VirtIO-Blk A/B persistence, TPM 2.0 CRB NV monotonic counters, an interactive Unix-socket VMM fixture (`--interactive-sock` / `--snap-dir` with priority `SAK` serialization and non-blocking `linkat` snapshots), and AArch64 AAPCS64 ELF64 leaf parity verified under `qemu-aarch64`.
  - Production `T3-HW` builds exclude the non-confidential browser demo keystore (`os.keystore_fixture`) from every non-test import closure (`0 B` `T2` desktop symbol delta).

---

## Flagship Apps, WM 2.0, Capability Clipboard, AlienStore, Live Media DSP & Security Attack Lab

- **Window Manager 2.0 ([`lib/os/wm.aln`](../lib/os/wm.aln) & `lib/os/ui_svc_v2.aln`):**
  - Authoritative TCB snap-tiling (`WM-SNAP-LEFT` at `x=4`, `WM-SNAP-RIGHT` at `x=642` with a 4 px gutter, `WM-SNAP-MAX`, and `WM-SNAP-NONE` restore) with automatic `dom=100` `SUB` synchronization and narrow/sub-minimum `"Viewport too small"` suspension (`ptr_fence_gen` bump only).
  - Kernel-owned ordered pointer ingress/dispatch queue handling DOM mouse chords (`buttons: 1 -> 5 -> 4`) and touch/pen drags (`button = -1` on `MOVE`) under split pointer vs session fences.
- **Capability-Scoped Clipboard (`SYSTGT-CLIPBOARD = 8`):**
  - Separates per-instance private local slots (`CLIP-MODE-LOCAL`, invariant to foreign overwrites) from the shared TCB cross-domain ledger (`CLIP-MODE-GRANT`, `<= 4,096 B` valid UTF-8).
  - Requires TCB-initiated Root 18 consent (`CONFIRM -> DECIDE -> burn`, 400 ms exposure delay, zero pre-consent existence oracle) and merges provenance via Root 10 (`os-acc-hwm-recv`), preserving `SINK-UI-RENDER (2)` while attenuating `SINK-SHARE (16)`. Wipes unconditionally on lock, SAK, quarantine, watchdog stall, or source-domain exit.
- **Lazy Hybrid-Signed `AlienStore` & `AlienCalc` (`alien_pkg_verify.wasm`, `<= 160 KiB` gz):**
  - Strictly lazy-loaded (`0 B` fetched on cold boot), zero-import Wasm32 verifier decoding `AOSPKG2`/`AOSSIG1` containers (`<= 2 MiB` bounded streaming ingress), checking hybrid Ed25519 + ML-DSA-65 `BPK-ROLE-STORE` signatures and pre-instantiation TC1 Wasm export ABI (`alien_lib_init () -> i32`, `worker_step (i64, i64) -> i64`).
  - Kernel independently recomputes `sha256` over manifest and Wasm bytes, validates Boot Roots 13/14/15 (`tier_code = 5`, monotonic `64..99` domain IDs), requires Root 18 `CONSENT-INSTALL (8)` confirmation, and launches `AlienCalc` (`alien_calc.wasm`, `~15 KiB` gz) inside an isolated TC1 Worker.
- **AlienTerm (`dom=4`, `alien_term.wasm`, `~13.7 KiB` gz):**
  - Capability-scoped developer shell (`--caps none`) supporting `help`, `clear`, `whoami`, `caps`, `wm`, `clip`, `fs ls`/`fs cat` (fail-closed `ERR_PERM`), `eval <expr>` (executed inside compiled `alien_term.wasm` with a 250 ms terminate watchdog and 3-in-60s restart budget), and `lock` hint.
  - Queries self-only `ui_self_info` (omitting `boot_id`, global generation counters, and all foreign domain state to preserve WO11 noninterference).
- **Opt-In Live Hardware Camera/Mic & Compiled [`lib/audio_rt`](../lib/audio_rt/) DSP Monitor (`alien_audio_dsp.unshared.wasm`, `2.5 KiB` gz):**
  - Defaults to deterministic `'fixture'` capture while offering opt-in browser `getUserMedia` `'live'` capture governed by one kernel-owned `MediaSlotState` per sensor (`CAMERA = 3`, `MIC = 4`), real kernel `CapturePermit` + Root 15 checks, separated `PAUSE` vs `TERMINAL` browser lifecycle handling (`visibilitychange`, `pagehide`, `pageshow`, `track.onended`), unified `500 ms` `M-HW-STOP` drain, and a continuous-phase `147/160` 44.1 to 48 kHz broker resampler (leaving [`desktop_worklet.mjs`](../examples/alien_os/desktop/web/desktop_worklet.mjs) unmodified).
  - Lazily attaches the zero-import compiled 18-channel `alien_audio_dsp.unshared.wasm` (`2,547 B` gz, 136 Lean 4 certificate theorems) on a self-contained digest-pinned [`desktop_adsp_processor.mjs`](../examples/alien_os/desktop/web/desktop_adsp_processor.mjs) worklet strictly after `SLOT-ACTIVE`, driving the TCB Audio Monitor (16-band spectrum, RMS/peak dB, spectral-flatness VAD) with full failure isolation (`"DSP meter unavailable"` without interrupting `MicCap`).
- **AlienFiles (`dom=3`) & Sandboxed Decoder (`dom=17`):**
  - Manages local documents and `.png` images over OPFS persistence with automatic in-memory fallback when OPFS is unavailable.
  - Supports create, edit, save, delete, and `Open Pic` handoff, with thumbnail decoding routed through the W6-bounded `ui_decode.wasm` worker pool.
- **AlienPic (`dom=6`):**
  - Displays user-selected photos only after an explicit single-object `PHOTO-PICK` consent grant from the TCB Photo Picker overlay.
  - Camera (`cam-sinks = 27`, preserving `SINK-SHARE = 16` for photo export) and Microphone (`mic-sinks = 3`, attenuating `SINK-SHARE` only upon explicit `ui_media_recv` PCM ingestion while TCB-meter-only keeps `SINK-SHARE` intact) require explicit TCB consent overlays, lighting the kernel-verified `CAM` / `MIC` strip pills until Stop, revocation, or SAK lock (`Ctrl+Alt+L`).
- **AlienBrowser (`dom=5` + `dom=100` `SUB`) & Opt-In Lazy V16 Engine:**
  - Renders browser chrome in `dom=5` hosting a commit-only `dom=100` `KIND-SUB` tab surface framed by a 2 px gold TCB cross-domain border.
  - Enforces fail-closed offline `TabPolicy` (`alien://` pages only; blocks `javascript:`, `data:`, `file:`, `http:`, and `https:` schemes with zero network fetches).
  - Includes an opt-in, strictly lazy-loaded **AlienBrowser V16 Wasm Engine** ([`examples/alien_os/desktop/web/desktop_browser_v16_bridge.mjs`](../examples/alien_os/desktop/web/desktop_browser_v16_bridge.mjs) + `alien_browser_v16.wasm`, `717,619 B` raw / `297,774 B` gzip, `290.8 KiB`, **0 Wasm imports**):
    - Cold desktop boot fetches **0 B** of `alien_browser_v16.wasm`, keeping cold `alien_os_desktop.wasm` untouched.
    - Activating **V16 HTML5** fetches and SHA-256-verifies `alien_browser_v16.wasm` against `desktop_manifest.json` before `WebAssembly.compile`, then renders local `alien://os/html5-lab` presets (**Grid Dashboard**, **CSS Cards & Tokens**, and **Interactive DOM Test**) directly to RGBA pixels on an isolated `<canvas>` with zero host DOM HTML injection.
- **SecInspector (`dom=11`) & Live Interactive Attack Lab:**
  - Displays live domain provenance and active capability grants from kernel `ui_inspect`, with TCB-confirmed single-grant revocation.
  - Click **Attack Lab** ([`examples/alien_os/desktop/web/desktop_attack_lab.mjs`](../examples/alien_os/desktop/web/desktop_attack_lab.mjs)) to run **5 one-click adversarial attacks** (or **Run All 5 Attacks**) against a disposable isolated Wasm32 kernel instance cloned from the verified boot module (never mutating the live user session):
    1. **Spoof TCB Strip Paint:** Untrusted `dom=6` attempts privileged layer surface creation (`ui_surface_create` kind `2`) and a forged `host_commit_tcb_frame`; kernel rejects both (`ERR_ARG` / `ERR_PERM`) and verifies `strip_verified === true` with exact before/after framebuffer SHA-256 parity.
    2. **Rogue Camera Snap (No Consent):** Untrusted `dom=6` calls `ui_media_place` and `ui_media_recv` without an active `CameraCap`; kernel denies both (`ERR_PERM`) and confirms the TCB `CAM` indicator remains OFF.
    3. **Cross-Domain File Exfiltration (`dom=6 -> dom=4`):** Untrusted `dom=6` calls `ui_object_tile` and `ui_tile_export` on a private `AlienFiles` object without a `PHOTO-PICK` grant; kernel rejects both (`ERR_PERM`) and logs live `ui_inspect` provenance rows.
    4. **Revoked-Grant / Receipt Replay (`P8`):** Consumes a real single-use ONESHOT capability receipt (`net_flow_export` returns `OK` / `FLOW_ONLY`) and a fresh gesture token, then replays both burned handles; kernel rejects the replayed receipt (`ERR_STALE`) and burned gesture deterministically.
    5. **Hostile `javascript:` / `data:` / `file:` Navigation:** Attempts navigating `AlienBrowser` (`dom=5`) to `javascript:alert(1)`, `data:text/html,...`, and `file:///etc/passwd` plus covert `net_flow_export`; `TabPolicy` and the kernel block every attempt (`ERR_POLICY` / `ERR_PERM`) with zero script execution.

---

---

## Formal Verification Summary

AlienOS Desktop invariants are machine-checked in Init-only Lean 4 with **0 `sorry`** and **0 custom axioms** (`#print axioms` audited by `make verify-os-ui`; see [`docs/verification-and-security.md`](verification-and-security.md)):

- **Verified Proof Modules ([`bench/verify/os/`](../bench/verify/os/)):** `OsUiAccessExtracted`, `OsUiAccessSafety`, `OsUiAccessObligations`, `AlienOsDesktopCert`, `OsUiHwSmExtracted`, `OsUiHwSmSafety`, `OsUiProtoSmExtracted`, `OsUiProtoSmSafety`, `OsUiMediaSmExtracted`, `OsUiMediaSmSafety`, `OsUiCompositorExtracted`, `OsUiCompositorSafety`, `OsUiSessionSmExtracted`, `OsUiSessionSmSafety`, `OsUiV2SmExtracted`, `OsUiV2SmSafety`, and `AlienOsDesktopEndToEnd` (plus generated `alien_audio_dsp.cert.lean` with 136 public DSP theorems audited in `make verify-os-ui`).
- **Theorem Coverage (17 files in `bench/verify/os/`):**
  - **573** public theorems
  - **750** total theorems (including private helper lemmas)
- **Proven Properties:**
  - `U0..U16` display, input routing, focus confinement, and TCB strip non-overlap invariants plus 34 Appendix D witnesses.
  - Canonical 8-row `AOSD1` topology certificate soundness across all 11 runtime domains (`6b929548...`).
  - 55 wrapper state-machine and multi-step inductive trace theorems covering `P3`, `P7`, `P6`, and Lock-Fence handoffs.
  - 53 protocol theorems covering UI transfer/custody scrubbing, seqlock slot-reuse, `(HAL + 7-lock)` DAG acyclicity, and `P8` `receipt-burn` single-use consent safety.
  - 48 media & indicator theorems covering indicator-before-capture, revocation-before-next-frame, scrub-before-reuse, single-shot trusted shutter burn, and lock/quarantine fences.
  - 44 compositor geometry theorems proving universal TCB strip immunity across placement, maximize, snap, and clip rects plus 100% hit-test/paint-order agreement.
  - 55 pure session state-machine theorems (`OsUiSessionSmSafety`) proving boot nonce format and non-constant validation (randomness is a host-side requirement), sticky `framed_ro`, monotonic host clock, honest 2-step presentation handoff, Root 6 overlay exposure delay, and SAK teardown.
  - 93 pure V2 shell state-machine theorems (`OsUiV2SmSafety`, `V2-T1..V2-T6`, 27 parallel witness mutations) composing WM 2.0 snap/fence/ingress, capability clipboard mode-0 noninterference & Root 10 provenance merge, Store `AOSA1`/`AOSPKG2` Boot Roots 13/14/15 refinement, and live camera/mic V1 Root 15 sensor-power & bounded drain lifecycle.
  - 11 composed end-to-end desktop security theorems (`AlienOsDesktopEndToEnd`) chaining Boot -> Unlock -> Focus -> Consent -> Media Indicator -> Compositor Strip Non-Interference -> SAK Teardown across the Desktop safety modules.

---

## Build, Run, Benchmark & Publish

```bash
# 1. Build the zero-server T3-Wasm desktop bundle (dist/alien-os-desktop/)
./build/alien-run --lib-dir lib examples/alien_os/desktop/build_desktop.aln

# 2. Run all Node v24 E2E suites (including Attack Lab & lazy V16 bridge) + headless Chromium gate
./build/alien-run --lib-dir lib tests/web/desktop_e2e_test.aln

# 3. Verify the live-captured showcase GIF (GIF89a magic, dimensions, frames, size cap)
./build/alien-run --lib-dir lib examples/alien_os/desktop/render_showcase_gif.aln --check

# 4. Run the desktop compositor & routing benchmark (Native x86-64, Wasm32, C11 -O3, V8 JS)
./build/alien-run --lib-dir lib bench/alien_os/desktop_bench.aln

# 5. Run the bare-metal /dev/kvm Ring-3 CR3 + freestanding Alien Ring-0 + VirtIO-Blk + TPM 2.0 suite
./build/alien-run --lib-dir lib tests/os/run_os_desktop_hw_kvm_test.aln --require-kvm

# 6. Run the Lean 4 formal verification gate for AlienOS Desktop
make verify-os-ui

# 7. Build and verify a reproducible offline GitHub Pages bundle (44 SHA-256-pinned assets, strict CSP)
./build/alien-run --lib-dir lib examples/alien_os/desktop/publish_pages.aln --out-dir build/desktop-pages
./build/alien-run --lib-dir lib examples/alien_os/desktop/publish_pages.aln --check-dir build/desktop-pages
```

**Related documentation:**
- [AlienOS Desktop Shell Design Specification](designs/os/alien-os-desktop-shell-design.md)
- [AlienOS Desktop Shell V2 Design Specification](designs/os/alien-os-desktop-v2-design.md)
- [AlienOS API & Kernel Guide](os.md)
- [AlienOS Formal Verification](os-formal.md)
- [AlienBrowser User Guide](browser.md)
- [Verification & Security Overview](verification-and-security.md)
