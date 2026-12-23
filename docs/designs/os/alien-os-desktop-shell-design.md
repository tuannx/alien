# AlienOS Desktop: Proven Compositor, Trusted Input, Consent Overlays, Media Brokers & AlienShell

- **Status:** Shipped / Archived Historical Design Record (v1.72 approved and landed on `main`; extended by [AlienOS Desktop Shell V2](alien-os-desktop-v2-design.md); live docs: [`docs/os-desktop.md`](../../os-desktop.md)).
- **Scope:** Interactive `T3` tier across `T3-Wasm` (zero-server browser-tab desktop) and `T3-HW` (native graphical hardware): capability-addressed compositor (`os.display`, `SurfaceCap`), single-source input router (`os.input`, `InputCap`), kernel-ledger consent overlays & OS Photo Picker (`os.consent`), `CameraCap`/`AudioCap` media brokers (`os.media`), TCB AlienShell & WM (`os.shell`, `os.wm`), 18-root extracted Lean 4 kernel (`lib/os/ui_access.aln`), boot-pinned `AOSD1` policy digest.
- **Builds On:** [`alien-fs-proven-access-design.md`](alien-fs-proven-access-design.md), [`alien-os-design.md`](alien-os-design.md), [`docs/os.md`](../../os.md), [`alien-browser-design.md`](../web/alien-browser-design.md), [`alien-os-playground-design.md`](alien-os-playground-design.md), `lib/{raster,png_enc,audio_pcm}.aln`.
- **Hard Boundaries:** `CRYPTO_HITS = 0` (builtin `(sha256 s)` only), zero edits to AlienFS/AlienNet/boot/HAL/core files, Wave R0 caps (`<= 2,000` LOC/file, `<= 150` LOC/fn, 0 waivers), `0 B` desktop/UI/raster/font/browser/audio code in `T0`/`T1`/`T2`, pure ASCII, zero tables.

## 0. Shared Spine & Cross-Spec Contract

- **0.1 Reused Spine (Normative):** reuses AlienFS and `lib/os/sys.aln` verbatim: zero new error codes, `UiOutcome` state-preserving envelope over `os-trap`, 52-bit saturating counters `0..ACC_MAX_ID = 2^52 - 1`, one boot-local monotonic clock, linear buffer transfer (`ERR_MOVED`), shared `DomainState` provenance (`os-acc-egress-allowed-core` / `os-acc-hwm-recv`), one-shot burn-before-side-effect, boot-pinned `AOSD1` digest.
  - Closed 6-bit sink mask: `SINK-LOCAL=1`, `SINK-UI-RENDER=2`, `SINK-IPC-LOCAL=4`, `SINK-NET-LOOPBACK=8`, `SINK-NET-EXTERNAL=16`, `SINK-AI-AGENT=32`. Domain registry `1..13`, `14=display`, `16=media`, `17=ui-decode`, `15` retired.
- **0.2 Spine Reconciliations (Landing Preconditions, Not for Review):** aligned domain IDs (`14=display`, `16=media`, `17=ui-decode`), sink bits (`1..32`), `AOSD1` / `AOSCP1` magic separation, and "trusted shell" routing (`dom=14` owns overlays/input/strip; `dom=1` owns kernel ledger and lock fence).
- **0.3 Integration Surface & Companion Prerequisites:** consumes AlienFS, AlienNet, kernel `crash_domain` / linear IPC, boot-pkg `INSTALL` & lock/unlock channels, and HW-HAL `inputd` / `powerd` / `timed` / sensor `AOSCP1` permits via nine prerequisites (`P1..P9`):
  - `P1` provenance-aware IPC/DMA; `P2` consent-gated `user_photos` Space; `P3` ordered `T3-HW` scanout/input evidence (disclosing the 1-frame already-admitted display flip residual); `P4` ticketed compare-and-publish mint; `P5` AlienNet disclosure projection.
  - `P6` sensor HAL `AOSCP1` permit enforcement; `P7` `T3-HW` input device authorization; `P8` kernel-serialized `ONESHOT` receipts + `PermitLock` lock fence; `P9` UI export continuation.

## 1. Thesis, Threat Model & Headline Guarantees

- **1.1 Thesis: The Trusted Path Is the Missing Proof:** **label-before-effect** everywhere: (1) the compositor owns strip, window identity, launcher, overlays, picker, zero pixel readback; (2) one ordered input stream hit-tested against the already-presented scene; (3) consent = kernel ledger + one-use publication tickets; (4) sensors capture only under fresh presentation-backed indicator permits; (5) all painting/playback is `SINK-UI-RENDER` provenance-gated egress into a closed terminal sink.
- **1.2 Threat Model:**
  - **Adversaries:** any non-TCB domain (compromised trusted apps, untrusted browser tabs, compromised `ui-decode` `dom=17`, malicious pages) attempting spoofing, click/tapjacking, focus/keystroke theft, scraping/readback, covert sensing, consent replay/TOCTOU, or covert-channel laundering.
  - **TCB:** `T3-Wasm` host browser + Wasm kernel broker + `dom=14/16`; `T3-HW` Layer-0 kernel + AlienFS + `dom=14/16` + scanout/input/sensor drivers. `ui-decode` (`dom=17`, fresh instance per job, zero caps) and all apps are outside the TCB.
  - **Out of scope:** timing/microarchitectural channels, physical screen cameras, acoustic coupling, v1-absent APIs (clipboard/DnD/screenshots/multi-display; clipboard and WM 2.0 in [Desktop V2](alien-os-desktop-v2-design.md)).
- **1.3 Headline Guarantees:** 13 (`G1..G13`): `G1` unspoofable strip & window identity (`U1`); `G2` WYSIWYG hit-testing (`U3`); `G3` keys only to labeled focus owner, SAK never leaked (`U4`); `G4` no background focus stealing (`U5`, `U6`); `G5` 400 ms anti-clickjacking consent (`U7..U9`); `G6` single-use descriptor-bound picker mints; `G7` indicator-before-power/capture + linger (`U10..U12`).
  - `G8` atomic sensor provenance merge; `G9` `SINK-UI-RENDER` egress gating & closed terminal sink (`U2`); `G10` single-owner fail-closed display quarantine (`U14`); `G11` `0 B` desktop code in `T0`/`T1`/`T2`; `G12` zero network grants for system domains (`3, 11, 14, 16, 17`); `G13` consent-gated `user_photos` Space (`P2`).
- **1.4 Evidence per Guarantee:** separates machine-checked Lean 4 proofs (`OsUiAccessSafety.lean`), stateful wrapper/trace obligations (`WO1..WO12`, `TW1..TW6`), and explicit platform presentation/input/sensor assumptions (`EV-R` on `T3-Wasm`, `EV-L` on `T3-HW` with `P3`).

## 2. Strict Tier Modularity & Module Inventory

- **2.1 Profiles & Import Boundaries:** `T0`, `T1`, `T1-Enc`, `T2` link `0 B` of desktop/UI/raster/image/font/browser/touch/audio modules (`tests/run_os_desktop_test.aln` group `MOD`). `T3-Wasm` links the desktop closure minus `os.ui_hw`; `T3-HW` excludes `os.keystore_fixture` outside test profiles. The TCB consumes only validators from `mvc.display` and `browser.paint`, never untrusted parsers.
- **2.2 Module Inventory & Wave R0 Caps:** 19 pure `--caps none --strict-types` (except `os.ui_hw`) modules, `<= 2,000` LOC each, acyclic DAG:
  - `os.ui_access` (zero imports), `os.ui_profiles`, `os.ui_cert`, `os.ui_caps`, `os.ui_font` (zero-import 8x16 ASCII bitmap font), `os.display`, `os.display_paint`, `os.input`, `os.wm`, `os.shell`, `os.consent`, `os.media`, `os.ui_svc`, `os.ui_service`, `os.ui_sys` (`OS-PROFILE-DESKTOP = 128`), `os.ui_decode`, `os.ui_hw`, `os.inspector`, `os.keystore_fixture`.

## 3. Domain Topology, Authority & the Desktop Service

- **3.1 Desktop Demo Profile Domains:** `1 kernel`, `2 init`, `3 files` (`PHOTO-PICK` owner, zero net), `5 alien-browser`, `6 alien-pic`, `11 sec-inspector` (zero net), `14 display` (compositor/input/shell/WM TCB, zero net), `16 media` (camera/mic/speaker broker, zero net), `17 ui-decode` (untrusted zero-cap decoder sandbox).
- **3.2 Authority Invariants (Certified From `AOSD1`):** `AOSD1` binds every domain's holder class (`0 DISPLAY`, `2 MEDIA`, `3 APP`, `4 UNTRUSTED`), surface/frame byte ceilings, `consent_mask`, `owner_mask`, and icon/module digests; `AlienOsDesktopCert.lean` cross-checks `AOSD1` against `AOSP1` and `AOSN1`.

### 3.3 The Composite Driver, the UI Egress Gate & the Terminal Sink

`os.ui_svc` wraps the kernel reference driver with `OS-PROFILE-DESKTOP = 128`, moves pixel/tile/audio payloads only by linear transfer (never ordinary IPC send authority), checks `os-acc-egress-allowed-core` (`SINK-UI-RENDER = 2`) at custody admission, and treats `dom=14`/`dom=16` as a closed terminal sink with zero readback.

### 3.4 Outcome Model (`UiOutcome`) & Response Publication

State-mutating desktop calls return trap success carrying structured `UiOutcome` (preserving consumed gestures, closed consents, and quarantine latches across `os-trap`); only state-free validation rejections return `os-fail`.

### 3.5 Desktop Service Calls

Typed Tier-2 `svc-ui-*` wrappers (`lib/os/ui_sys.aln`) over `os/ui_service.aln` (`ui_version = 1`): surface create/commit/geometry, sub-surface derivation, input/focus/gesture queries, consent admission/completion/system confirmations, media session/shutter/audio control, read-only inspector projections (schema: Appendix C).

<a id="4-proven-desktop-extracted-decision-kernel-libos_ui_accessaln"></a>
## 4. Proven Desktop: Extracted Decision Kernel (`lib/os/ui_access.aln`)

- **4.1 Encodings & Constants:** scalar `inFix61` encodings (`M = 2^52 - 1`): holder classes (`0, 2, 3, 4`; `1` retired), surface kinds (`0 WINDOW`, `1 SUB`, `3 MEDIA-PROTECTED`, `4 SECURE-OVERLAY`, `5 TCB-CHROME`; `2` retired), layers (`0..3`, strip drawn outside surfaces), cap kinds (`0..5`), input events (`1..11`), focus origins (`0..3`), consent kinds (`1, 2, 4, 8, 16`), evidence classes (`1 EV-R`, `2 EV-L`, `3 EV-M`; `EV-F` never satisfies `evidence_ok`).
  - `UI-ENABLE-DELAY-MS = 400`, `GESTURE-TTL-MS = 5000`, `UI-MAX-DERIVE-DEPTH = 2`, `UI-MAX-DOM-SLOTS = 128`, `UI-MAX-SURFACES = 64` (8 reserved for `dom=14`), itemized 4K `UI-TCB-RESERVE-BYTES`.

### 4.2 Lock Hierarchy & Single-Owner Display Quarantine

- **Desktop lock chain:** `ConsentLedgerLock -> DisplayCoordinator -> FocusLock -> SurfaceBarrier[surface_id] -> MediaSessionLock[sess_id] -> (DomainProvLock[dom_id] | ScanoutLock | InputRingLock | FocusRecLock) -> PermitLock` (leaf). Never inverted with AlienFS (`StoreCoordinator` chain), AlienNet (`NetCoordinator` chain), or HW-HAL (`DmaMapLock -> IommuLock`).
- **Single-owner display quarantine (`enter-display-quarantine`):** kernel-word `qstate` election powers down all sensors, cancels all consents, freezes app surfaces, and scrubs uncommitted buffers (triggered by strip self-check mismatch or `> 8` presentation faults/s).

- **4.3 The 18 Extracted Roots:** zero-import total scalar functions in `lib/os/ui_access.aln`:
  - 1-4: `os-ui-valid-id-p`, `os-ui-valid-ts-p`, `os-ui-lease-ok`, `os-ui-lifecycle-ok` (pointwise equivalent to AlienFS Root 8). 5-6: `os-ui-layer-allowed-core`, `os-ui-commit-allowed-core` (29 args, implies AlienFS `os-acc-egress-allowed-core`).
  - 7-11: `os-ui-ptr-route-core`, `os-ui-key-route-core`, `os-ui-focus-allowed-core`, `os-ui-gesture-ok-core`, `os-ui-activation-ok-core` (integer microseconds, 400 ms delay, geometry/content epochs, quiet interval).
  - 12-13: `os-ui-consent-admit-core`, `os-ui-consent-complete-ok-core` (24 args). 14-16: `os-ui-media-deliver-ok-core`, `os-ui-sensor-power-ok-core`, `os-ui-indicator-on-core` (linger `3..30 s`). 17-18: `os-ui-derive-sub-ok-core` (32 args), `os-ui-sys-decide-ok-core`.
- **4.4 Lean 4 Safety Theorems (`bench/verify/os/OsUiAccessSafety.lean` + `OsUiAccessObligations.lean`):** proves `U0..U16` (incl. cross-module `U0_lifecycle_equiv_alienfs` and `U2b_commit_implies_alienfs_egress` importing `OsAccessExtracted`) plus witnesses `UW1..UW11`, extended by stateful wrapper/protocol/media/compositor/session/V2/end-to-end proofs (**573 public / 750 total** `0 sorry` theorems under `make verify-os-ui`).
- **4.5 Wrapper Obligations, `AOSD1` Certificate & `make verify-os-ui`:** root proofs paired with wrapper obligations `WO1..WO12`, trace witnesses `TW1..TW6`, generated `AlienOsDesktopCert.lean`, semantic mutant kills, and `make verify-os-ui` (wired into `make verify`).

<a id="5-compositor-os_display-surfaces-trusted-strip-exposure-presentation--object-tiles"></a>
## 5. Compositor (`os.display`): Surfaces, Trusted Strip, Exposure, Presentation & Object Tiles

- **5.1 Surfaces, `SurfaceCap` & `InputCap`:** typed surface caps (`COMMIT`, `DERIVE-SUB`, `GEOMETRY-REQ`, `HOST-MEDIA`), sub-surface derivation depth `<= 2` (sticky `UNTRUSTED` flag), strict per-domain surface/frame byte budgets.
- **5.2 Trusted Strip, Decorations, Geometry & Exposure:** the compositor draws the top 40 px trusted strip (pure function of TCB state, self-checked every frame) and window identity badges; mapped/moved surfaces track `geom_ep` and `content_ep` for exposure-delayed hit testing.
- **5.3 Frame Commit Protocol:** validates display lists (`mvc.display` / `browser.paint`), enforces monotonic `frame_seq`, checks Root 6 (`os-ui-commit-allowed-core`), swaps buffers atomically without exposing uncommitted pixels.
- **5.4 Composition, Presentation Evidence & No Readback:** opaque back-to-front tile composition (zero alpha bleed from untrusted windows); presentation evidence `EV-R` on `T3-Wasm`, `EV-L` on `T3-HW`, `EV-M` on headless test profiles; zero pixel-readback syscalls.
- **5.5 Crash, Restart & Drain:** app crash unmaps surfaces, cancels grabs/consents, drains pending frames synchronously; `dom=14` restart (`T3-HW` `init` only) bumps `display_epoch` and invalidates prior gestures/permits.
- **5.6 Object Tiles: View Without Decoding:** `user_photos` thumbnails in TCB pickers via three-phase AlienFS export -> isolated zero-cap `ui-decode` (`dom=17`) -> `os.display` tile blit, so apps never read raw photo bytes before consent.

<a id="6-input-router-os_input"></a>
## 6. Input Router (`os.input`)

- **6.1 Single Ingress, Device Authorization & Dispatch Order:** one ordered event stream interleaved with presentation reports; on `T3-HW` only `P7`-authorized devices are routed (`dev_auth = 0` drops events except lock-bootstrap when enabled).
- **6.2 Physical Input Lifetimes:** pressed pointer buttons and key-down bitmaps are tracked across focus changes so key-up/button-up and IME completions never leak across domains.
- **6.3 Routing Rules:** Root 7 (pointer: strip -> secure-mode -> grab -> decorations -> hit-tested stable presented surface); Root 8 (keyboard: SAK -> secure-mode -> labeled live focus owner with `ev_lag_us <= 100,000`).
- **6.4 Focus Model & Epochs:** Root 9 enforces focus origins (`USER-POINTER`, `DISPLAY`, `LAUNCH`, `APP-SELF`); every focus change bumps `focus_epoch` and invalidates older gestures.
- **6.5 Gesture Tokens:** Root 10 binds one-shot gesture tokens to `(boot_id, dom, gen, focus_epoch, display_epoch, timestamp <= 5000 ms)`, consumed atomically on use.
- **6.6 Secure Attention Key & System Menu:** SAK (`is_sak = 1`) routes unconditionally to the `dom=14` TCB system menu/lock screen, never to any app domain (`U4`).
- **6.7 Input Privacy:** unfocused domains get zero pointer/keyboard events, zero grab/overlay visibility oracle signals, zero raw device IDs.

<a id="7-trusted-consent-os_consent-ledger-tickets-overlays-picker-system-confirmations--inspector"></a>
## 7. Trusted Consent (`os.consent`): Ledger, Tickets, Overlays, Picker, System Confirmations & Inspector

- **7.1 The Consent Ledger & Publication Tickets:** kernel-owned ledger (`ConsentLedgerLock`, `UI-MAX-PENDING-CONSENTS = 1`) issuing one-use publication tickets (`ARMED -> PUBLISHED | CANCELLED`) bound to immutable object/disclosure snapshots.
- **7.2 Admission:** Root 12 admits app consent only from a focused, trusted requester presenting a fresh gesture within rate/cooldown bounds while unlocked and non-`framed_ro`.
- **7.3 TCB Overlays, Activation & Disclosure:** overlays on layer 3 (`SECURE-OVERLAY`) dim background surfaces; activation requires Root 11 (`>= 400 ms` presented delay, matching `geom_ep`/`content_ep`, clean quiet interval, same-target press+release).
- **7.4 OS Photo Picker End to End (Normative):** `dom=14` shows thumbnails from `ui-decode` and exact disclosure (`P5`); the user confirms after the 400 ms delay; `files` (`dom=3`, sole `PHOTO-PICK` owner) executes Root 13 + `P4` compare-and-publish to mint one `ONESHOT | SCOPED-OBJ` `ObjectCap` to the requester.
- **7.5 Camera & Microphone Consent:** time-bounded `CameraCap` / `MicCap` sessions are minted only after TCB overlay confirmation disclosing sensor, requester, and destination sink ceiling (`<= 27`).
- **7.6 Outcomes & What Each Party Learns:** only `GRANTED` vs `NOT-GRANTED`, never leaking user-cancelled vs denied vs ineligible beyond disclosed bounds.

### 7.7 System Confirmations, the Lock Fence & the Lock Screen

Handles `INSTALL` and `SYSTEM-ACTION` (`powerd`/`timed`/`inputd`/Inspector revocations) via Root 18 + `P8` `PermitLock` `ONESHOT` receipts; the lock screen (`NEVER-UNLOCKED` / `LOCKED` / `UNLOCKED`) enforces the lock fence across all non-exempt ops (`os.keystore_fixture` on `T3-Wasm` / test profiles only).

- **7.8 Live Provenance & Access Inspector (`dom=11`):** read-only zero-network TCB-assisted inspector of live domain provenance (`hwm_cls`, `foreign_hwm`, `sinks_ceil`), active grants, and consent history; triggers TCB-confirmed revocations via Root 18.

<a id="8-media-brokers-os_media-cameracap--audiocap"></a>
## 8. Media Brokers (`os.media`): `CameraCap` & `AudioCap`

- **8.1 Device Ownership, HAL Contract & Capture Permits:** `dom=16` (`media`) mediates camera, microphone, and speaker; `T3-HW` sensor drivers enforce kernel-written `AOSCP1` capture permits (`P6`) renewed only from fresh indicator presentations.
- **8.2 Session & Sensor State Machines:** session `CLOSED -> PENDING-INDICATOR -> ACTIVE -> LINGER` paired with sensor `OFF`, `ON-REQUESTED`, `ON`, `OFF-REQUESTED`, preventing power-on before indicator presentation.
- **8.3 Indicator Guarantees (Normative):** Root 15 gates sensor power; Root 16 keeps the strip indicator visible through confirmed power-off plus `linger_ms` (`3..30 s`); LED classes `NONE`, `SOFTWARE`, `HARDWIRED`.
- **8.4 Protected Preview, Trusted Shutter, Stills & Atomic Publication:** preview renders onto `MEDIA-PROTECTED` surfaces (`dom=16`) without entering app memory; stills capture only on single-shot trusted shutter confirmation and publish atomically under `MediaSessionLock -> DomainProvLock -> PermitLock` (Root 14), merging provenance before visibility.
- **8.5 Microphone & Speaker:** bounded PCM blocks (`audio_pcm`); indicator-gated mic ingress (`MicCap`); `SINK-UI-RENDER` provenance-gated speaker mixing (`SpeakerCap`, zero digital loopback).

## 9. AlienShell, the Window Manager & Flagship Apps

- **9.1 AlienShell Is Part of the TCB:** `os.shell` and `os.wm` run inside `dom=14` (`DISPLAY`) with zero app code linked into the TCB.
- **9.2 Launcher, Dock, Wallpaper & Launch Grants:** pinned icon assets on `TCB-CHROME` layers; one-shot `LAUNCH` focus grants on verified user clicks.
- **9.3 Window Manager (`os.wm`, TCB):** deterministic placement, title-bar drag/resize, minimize/maximize/restore, close requests, window cycling, never trusting app coordinates.
- **9.4 Flagship Apps:** unprivileged `AlienPic` (`dom=6`), `AlienFiles` (`dom=3`), `AlienBrowser` (`dom=5`), `Security Inspector` (`dom=11`), communicating solely through `os.ui_sys` traps.

## 10. Zero-Server `T3-Wasm` Desktop & `T3-HW` Wiring

- **10.1 `T3-Wasm` Process Model & Host-Shim Obligations:** single zero-import Wasm32 kernel (`desktop_wasm.aln`) + thin `desktop_host.mjs` enforcing `framed_ro` latch, Profile B CSP, CSPRNG boot nonce, Web Worker app isolation, `EV-R` presentation reporting.
- **10.2 Zero-Server Build & Deployment:** static browser assets (`examples/alien_os/desktop/`) running fully offline with zero backend.
- **10.3 `T3-HW` Wiring:** `os.ui_hw` connects to native scanout, `inputd`, and sensor HAL adapters (bare-metal KVM/AArch64 compositor in [Desktop V2](alien-os-desktop-v2-design.md)).
- **10.4 Scripted Flagship Demo (Both Tiers):** scripted photo-pick, edit, provenance-gated upload, verified on `T3-Wasm` and `T3-HW` test tiers.

## 11. Performance Targets, Verification Matrix & Track Roadmap

- **11.1 Design Targets (Validated Once Measured in `osh-5`):** bounded composition latency, zero-allocation hot-path root checks, `T0`/`T1`/`T2` zero-byte closure overhead verified by `make test-os-desktop`.
- **11.2 Verification & Red-Team Matrix:** `make verify-os-ui` (17 Lean 4 modules, **573 public / 750 total** `0 sorry` theorems), `tests/run_os_ui_access_test.aln`, `tests/run_os_desktop_test.aln`, `tests/os/run_os_desktop_svc_test.aln`, `tests/os/run_os_ui_hw_sm_test.aln`, `tests/os/run_os_ui_end2end_test.aln`, `tests/web/desktop_e2e_test.aln` (groups `MOD`, `STRIP`, `INPUT`, `CONSENT`, `MEDIA`, `SYS` `TW1..TW6`, `WO1..WO12`, quarantine/restart red-team traces).
- **11.3 Partitioned Track Roadmap (Disjoint File Ownership, API Freeze After `osh-3`):** tracks `osh-0` through `osh-6` landed on `main`, extended by [AlienOS Desktop Shell V2](alien-os-desktop-v2-design.md) and [Desktop Persistent AlienFS & Sync](alien-os-desktop-fs-sync-design.md).

## Appendix A: Core Desktop Structs

Normative structs live in the desktop modules:

- `UiCapRecord` (`lib/os/ui_caps.aln`); `Surface` (`lib/os/display_scene.aln` / `lib/os/display.aln`); `UiGesture`, `UiLaunchGrant` (`lib/os/input.aln` / `lib/os/shell.aln`).
- `ConsentRecord`, `ConsentTicket`, `UiOutcomeEntry` (`lib/os/consent_state.aln` / `lib/os/consent.aln`); `MediaSession`, `CapturePermit` (`lib/os/media_state.aln` / `lib/os/media.aln`); `UiOutcome`, `PublishedFrameDescriptor`, `SurfacePublication` (`lib/os/ui_svc_state.aln` / `lib/os/ui_svc.aln`).

## Appendix B: `AOSD1` Desktop Policy Fingerprint

- **B.1 Canonical Wire Layout & Installed-App Rows (Installed Apps Post-v1):** canonical little-endian binary `"AOSD1"` header, `DesktopParams`, `UiPlatform`, sorted `DesktopDomainSpec` rows, trust-class ceilings (`TC-SYSTEM`, `TC-STORE`, `TC-OWNER`, `TC-UNTRUSTED`).
- **B.2 Validation (Fail Closed With `ERR_CORRUPT`):** strict bounds on geometry, delays (`UI-ENABLE-DELAY-MS = 400`), rate caps, sorted unique domain IDs, reserved `dom=15` rejection, `AOSP1`/`AOSN1` cross-checks in `lib/os/ui_profiles.aln`.
- **B.3 Canonical Demo Table:** `T3-Wasm` / `T3-HW` demo domains (`1, 2, 3, 5, 6, 11, 14, 16, 17`) with certified masks and digest pins.
- **B.4 Golden Vector (Mandatory in `tests/run_os_ui_access_test.aln`):** pinned canonical `AOSD1` SHA-256 digest checked in `bench/verify/os/AlienOsDesktopCert.lean` and `tests/run_os_ui_access_test.aln`.
- **B.5 `T3-HW` Profile:** `UiPlatform.tier = 1`, `EV-L` scanout evidence, `P6`/`P7` hardware prerequisites.

## Appendix C: Call Schema, Sentinels & Error Precedence

Canonical `os/ui_service.aln` JSON/trap call schemas, `0` sentinel rules, and per-domain `1..M` handles are verified in `lib/os/ui_service.aln` and `tests/os/run_os_desktop_svc_test.aln`. Normative error precedence (first failing check reported; every desktop call debits request credit at step 2, so every failure after step 2 is a committed denial):

1. `ERR_PRINCIPAL`
2. `ERR_LIMIT` (per-domain request credit at envelope admission, Section 3.4)
3. `ERR_STATE` (desktop-wide `qstate != RUNNING`, `framed_ro`, or session state other than `UNLOCKED`, excluding pre-filter cleanup/scanout items and the unlock path)
4. `ERR_ARG` (out-of-domain parameters or caller-local `after_seq` check on `ui_input_recv`)
5. `ERR_PERM` (unknown or foreign handle, uniform; checked first on `ui_consent_poll` as an explicit exception)
6. `ERR_KIND` (wrong cap kind)
7. `ERR_REVOKED` (inactive cap or dead target), then `ERR_STALE` (boot, generation, epoch, or `display_epoch` mismatch)
8. `ERR_RIGHTS` (missing right, interim rule or allowlist, UI/IPC egress gate, ineligible object, or root policy denial)
9. Call-specific checks in this normative per-call order (`ERR_MOVED` for a returned buffer's old handle):
   - `ui_surface_create`: `ERR_ARG` (size) -> `ERR_QUOTA` (surfaces). `ui_buf_reserve`: `ERR_LIMIT` (outstanding reservations) -> `ERR_QUOTA` (bytes or occupied surface credit).
   - `ui_commit` (Section 5.3 normative order): pre-decode binding/arithmetic (`ERR_SIZE`, `ERR_ARG` configure for pixel header) -> `ERR_LIMIT` (rate) -> `ERR_QUOTA` -> post-decode compact checks (`ERR_ARG` embedded configure).
   - `ui_surface_geometry`: `ERR_RIGHTS` (`dom=11`) -> `ERR_ARG`. `ui_surface_reserve_rects`: `ERR_ARG` -> `ERR_STATE` (existing child intersects). `ui_surface_derive`: `ERR_RIGHTS` (Root 17) -> `ERR_QUOTA` (slots or surfaces).
   - `ui_surface_destroy`, `ui_surface_revoke`, `ui_media_close`: none. `ui_configure_ack`: `ERR_STATE` (not the pending configure).
   - `ui_object_tile` (all caller-local): `ERR_RIGHTS` (slot not durable or missing `OP-READ` + sink `1`) -> `ERR_LIMIT` (no free slot) -> `ERR_QUOTA` (resident bitmaps).
   - `ui_input_recv`: `ERR_ARG` (`after_seq` beyond last issued `ev_seq`; a set reset marker returns first as `11 OVERFLOW`). `ui_focus_request`: `ERR_RIGHTS` (Roots 9 and 10).
   - `ui_consent_request`: requester-local before consuming gesture (`ERR_LIMIT` cooldown -> `ERR_STATE` unrepresentable send authority, `egress_epoch` mismatch, missing `indicator_takeover_qualified`, or missing `P5` freeze/non-expansion cert -> `ERR_RIGHTS` other conjuncts -> `ERR_LIMIT` full outcome pool or non-fitting disclosure); shared state after consuming gesture (`UiCommitted(NOT-ADMITTED)`).
   - `ui_consent_poll`: `ERR_PERM` foreign (checked first, whatever the state: explicit exception to global precedence) -> `ERR_STATE` while fenced (outcome kept) -> `ERR_STATE` retired. `ui_result_read`: uniform committed `ERR_STATE` (foreign, evicted, or unknown handle).
   - `ui_tile_export`: `ERR_STATE` (record state) -> `ERR_RIGHTS` (slot or provenance, caller-local only). `ui_consent_complete`: `ERR_PERM` (handle never issued to owner incarnation) -> `ERR_STATE` (closed record or record state) -> `ERR_RIGHTS` (Root 13).
   - `ui_media_place`: `ERR_RIGHTS` (not bound window) -> `ERR_ARG`. `ui_media_recv`: `ERR_STATE` (nothing queued) -> `ERR_LIMIT` (no outbound slot) -> `ERR_RIGHTS` (Root 14).
   - `ui_audio_play`: `ERR_STATE` (`T3-HW` missing `output_confined_qualified`) -> `ERR_ARG` (bounds) -> `ERR_LIMIT` (queue). `ui_inspect`: `ERR_RIGHTS`; `ui_inspect_revoke`: `ERR_STATE` (record pending) -> `ERR_RIGHTS` (Root 10); `ui_sys_confirm_request`: `ERR_STATE` (record pending).
   - Host-ingress calls: `ui_host_sync_draw` returns uniform `ERR_STATE`; all other `ui_host_*` calls (`ui_host_input`, `ui_host_present`, `ui_host_vblank`, `ui_host_input_watermark`, `ui_host_visibility`, `ui_host_sensor`, `ui_host_sak`, `ui_host_speaker`, `ui_host_device`) return `ERR_ARG`.

## Appendix D: Witness Tuples (`UW1..UW11`)

Executable `by decide` positive and negative witness tuples for Roots 1-18 verified in `bench/verify/os/OsUiAccessSafety.lean` and `OsUiAccessObligations.lean`.
