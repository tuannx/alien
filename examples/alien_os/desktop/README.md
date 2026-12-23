# AlienOS Shell: Zero-Server `T3-Wasm` Flagship Desktop

Pure-Alien WebAssembly microkernel desktop shell (`examples/alien_os/desktop/`) running entirely in the browser with zero backend server, zero ambient Wasm imports, interactive canvas window management, live TCB overlays (Launcher, Camera and Photo Picker Consent, Grant Revocation, SAK System Menu, Lock Screen), certified TC1 app and decoder Workers (`--wasm-import-memory`), OPFS persistence with automatic RAM fallback, pinned-digest `AudioWorklet` capture and chime playback, and form-factor-agnostic mobile (`390x844@2x`) and desktop (`1280x800@1x`) layout support.

## Architecture & Security Model

- **Kernel Wasm instance (`alien_os_desktop.wasm`):** built from `desktop_wasm.aln` with `--target wasm32-web --lib -O1 --wasm-compact --wasm-strip --gc-size 33554432 --wasm-max-pages 8192` (`869,808 B` raw / `318,421 B` gzip, `311.0 KiB`, well under the `360 KiB` ceiling via `lib/os/ui_json_lite.aln` and decoupled `os_ref_life`). Has **zero Wasm imports** and exposes only the three stateful service entry points `os_k_boot`, `os_k_exec`, and `os_k_read` over `os_ui_service`, `os_ui_svc`, `os_display_paint`, `os_wm`, `os_consent`, `os_media`, and `os_keystore_fixture`, booted against the single validated `1280x800` `AOSD1` profile with 52-bit MAC-authenticated disjoint host/app handles, `(fb_sub_id, auth_gen)`-bound framebuffer slices, honest two-step presentation handoffs, live `UiDisplay` composition, TCB-only blanked and redacted lock/quarantine/`framed_ro` frames, explicit `dom=5` parent binding for `dom=100` `KIND-SUB` surfaces, authoritative `UiKernelState` grant revocation, and fixture keystore lock barriers.
- **Interactive Canvas Window Management & TCB Overlays:**
  - **TCB Launcher:** click the trusted `Launcher` toolbar button or the top-left `A` button on the 40 px trusted strip to dim app layers to 35% luminance and render the 4 TCB Launcher tiles (`AlienFiles`, `AlienPic`, `Inspector`, `AlienBrowser`) directly onto the verified framebuffer, enforcing the 400 ms Root 6 exposure delay before launching.
  - **Window Focus, Titlebar Drag, Bottom-Right Resize, Keyboard Routing & Close:** click any window to bring it to front and switch focus via kernel `os-wm-focus-window`, drag the 28 px TCB titlebar band to move the window via `os-display-set-geometry` (clamped strictly below the 40 px TCB strip), drag the `16x16` bottom-right resize grip via `host_wm_resize` (atomically rebinding the `dom=100` `KIND-SUB` child inside `dom=5` `AlienBrowser`), type directly into focused app inputs (`AlienBrowser` URL bar and `AlienFiles` `+ New`) via kernel-authoritative focus routing (strictly isolated from lock-screen passphrases), and click the titlebar `[X]` box to close app windows cleanly via `ui_surface_destroy` (or `host_wm_close` for Inspector).
  - **Consent & SAK System Menu Overlays:** `Camera` and `Photo Picker` open full-luminance Layer-3 TCB secure overlays over 35%-dimmed app layers with Root 6 400 ms exposure delay enforced on `Allow`. Approving Camera lights up the real red `CAM` indicator pill on the top strip (`os_display_paint` verified) and switches AlienPic to live viewfinder capture; `Stop Cam`, `SAK Menu` (`Ctrl+Alt+S`), or `Lock / SAK` (`Ctrl+Alt+L` / `Ctrl+Alt+Shift+Escape`) revokes the permit and extinguishes the indicator.
- **Flagship Isolated Apps & Certified Workers (`desktop_worker.mjs`):** each app (`alien_files`, `alien_browser`, `alien_pic`, `sec_inspector`) and the `dom=17` decoder (`ui_decode`) compiles with `TC1` (`--wasm-import-memory --wasm-min-pages 16 --wasm-max-pages 512 --wasm-compact --wasm-strip --wasm-no-eh`), defines zero Section 5 memory, and passes the strict binary import certificate (`env.port_exec`, `env.port_read`, `env.port_wait`, one non-shared `env.memory`) plus SHA-256 module CID pinning and bounded replay tracking before instantiation.
  - **AlienFiles (`dom=3`):** gallery with seeded plus OPFS-persisted items (graceful RAM fallback when OPFS is unavailable) and `ui_decode.wasm` (`dom=17`) thumbnail decoding under W6 pool admission.
  - **AlienPic (`dom=6`):** photo viewer with interactive `Photo Picker` consent and `Camera` consent wired to the live red `CAM` TCB strip pill and synthetic camera shutter capture.
  - **AlienBrowser (`dom=5` + `dom=100` `KIND-SUB`):** purple omnibox chrome hosting a commit-only `KIND-SUB` (`c_in_mask = 0`) untrusted tab surface framed with the automatic 2 px gold TCB cross-domain border and `Tab-0 SUB` corner tag.
  - **Security Inspector (`dom=11`):** TCB-owned read-only provenance and active grants window populated from kernel `ui_inspect` with TCB-confirmed single-grant revocation.
- **Credit-driven AudioWorklet (`desktop_worklet.mjs`):** digest-pinned processor bounded to `UI_PCM_WORKLET_CREDITS = 8` capture blocks with ordered retirement acknowledgment and strict `AudioContext.close()` settlement, plus an optional bounded `alien-chime-synth` speaker chime wired through `Chime` (gracefully muted/no-op in headless contexts).
- **Strict CSP & Dedicated Origin:** served under `default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'; connect-src 'self'; worker-src 'self'; img-src 'none'; font-src 'none'; base-uri 'none'; form-action 'none'; object-src 'none'` with zero DOM HTML sinks (`innerHTML`/`outerHTML`/`insertAdjacentHTML`). Serve `dist/alien-os-desktop/` from a dedicated origin; embedded framing (`window.self !== window.top` or `window.opener !== null`) latches sticky `framed_ro` view-only mode.
- **Disclosed fixture keystore:** the `T3-Wasm` demo uses the non-confidential `os_keystore_fixture` (`alien-demo-unlock`) in `dom=1`; production hardware profiles (`T3-HW`) exclude `os_keystore_fixture` from every non-test import closure.

## Controls

- **Unlock:** enter `alien-demo-unlock` in the passphrase box and click `Unlock`.
- **Launcher:** click `Launcher` (or the top-left `A` strip button) to toggle the canvas TCB Launcher overlay.
- **Apps:** click `AlienFiles`, `AlienPic`, `Inspector`, or `AlienBrowser` (all toolbar buttons require `ev.isTrusted === true`).
- **Media & Audio:** click `Photo Picker`, `Camera` / `Stop Cam`, or `Chime`.
- **System Menu & Lock:** press `Ctrl+Alt+S` or click `SAK Menu` for the TCB System Menu overlay; press `Ctrl+Alt+L` / `Ctrl+Alt+Shift+Escape` or click `Lock / SAK` for immediate SAK lock.

## Build & Verify

```bash
# 1. Build static zero-server bundle in dist/alien-os-desktop/
build/alien-run --lib-dir lib examples/alien_os/desktop/build_desktop.aln

# 2. Run Node v24 E2E (Groups 1..15 incl. W1, W6, resize/keyboard/PNG snapshot & audit regressions) + real headless Chromium desktop & mobile gate
build/alien-run --lib-dir lib tests/web/desktop_e2e_test.aln

# 3. Regenerate & verify the interactive README showcase GIF (pure Alien, zero Python/ffmpeg)
ALIEN_SHOWCASE_FRAMES_DIR=/tmp/alien-showcase-frames build/alien-run --lib-dir lib tests/web/desktop_e2e_test.aln
build/alien-run -O2 --lib-dir lib examples/alien_os/desktop/render_showcase_gif.aln \
  --frames-dir /tmp/alien-showcase-frames --out docs/assets/alien-os-desktop-showcase.gif
build/alien-run --lib-dir lib examples/alien_os/desktop/render_showcase_gif.aln --check
```
