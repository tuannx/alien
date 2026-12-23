# AlienGames Guide

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-games-banner-dark.svg" />
    <img src="assets/alien-games-banner.svg" alt="AlienGames - Mobile-First Wasm Arcade" width="560" />
  </picture>
</p>

AlienGames is Alien's pure, deterministic, mobile-first 2D and 3D game SDK ([`lib/game/`](../lib/game/)), zero-dependency WebGL2 HDR-bloom Web host ([`ext/game/web/`](../ext/game/web/)), and zero-server WebAssembly showcase (`https://alienlang.github.io/alien/games/`). Games compile directly from `.aln` to zero-import WebAssembly (`--target wasm32-web --strict-types --caps none`) with zero external toolchains, affine-unique SoA simulation kernels ([`lib/game/soa.aln`](../lib/game/soa.aln)), pure-Alien 3D projection and lighting ([`lib/game/math3d.aln`](../lib/game/math3d.aln)), formally verified rollback netcode ([`lib/game/rollback.aln`](../lib/game/rollback.aln)), real-time `audio_rt` WebAudio synthesis, 140/140 Lean 4 formal proofs, and sub-2 ms live mid-gameplay `.aln` code mutation.

---

## Playable Showcase Games

All seven showcase games share touch-first mobile and keyboard/mouse controls, unified WebGL2 HDR bloom, live in-browser `AGMP v1` code mutation, real-time `audio_rt` Wasm synth cues, and bit-exact `AGST v1` snapshots:

- **Plasma Rift -- Flagship 2D ([`examples/games/plasma_rift/`](../examples/games/plasma_rift/)):** Neon-celestial 2D plasma surfer (`67.9 KiB` gzip-9, 0 imports) with volumetric aurora ribbons, orbital Rift Leviathan boss rings, shattering faceted crystal asteroids, 64 additive sparks, chromatic shockwave rings, WebGL2 HDR bloom, and zero-server `?replay=` Ghost Racing.
- **Hyperion 3D -- Flagship 3D ([`examples/games/hyperion_3d/`](../examples/games/hyperion_3d/)):** True 3D perspective starfighter megastructure trench runner (`81.0 KiB` gzip-9, 0 imports) built on `lib/game/math3d.aln`: dynamic roll-banking camera, ringed exoplanet horizon, radial star-warp streaks, perspective floor grid, depth-sorted lit 3D monoliths, spinning octagonal warp gates, twin 3D lasers, live camera/FOV/warp scripting, and 3D Ghost Racing.
- **Saucer Breaker ([`examples/games/saucer_breaker/`](../examples/games/saucer_breaker/)):** Pilot Zorp's hovering `(( ))` plasma saucer across all 6 Alien worlds with multiball plasma orbs, alien rune bricks, powerup capsules, and 16 live-tunable parameters.
- **Nebula Drop ([`examples/games/nebula_drop/`](../examples/games/nebula_drop/)):** Suika-style orbital gravity-well merger across 10 expressive Alien tiers (Spore, Jelly, Ice Comet, Mini-Zorp, Blue Ramen, Twin Moon, Ringed Titan, Europa Giant, Alien Core, Cosmic Supernova) powered by deterministic 48-orb 2D circle physics ([`lib/game/collide.aln`](../lib/game/collide.aln)) and ascending harmonic `audio_rt` chimes.
- **Swarm of Gliese ([`examples/games/swarm_gliese/`](../examples/games/swarm_gliese/)):** Pilot Nova's Hover-Pod against waves of Xeno-Drones, Plasma Beetles, and Void Asteroids using auto-aiming Parenthesis Arc Boomerangs, Orbiting Moon Shields, Antenna Tesla Zap, and magnetic Star-Shard XP level-ups.
- **Kepler Dash ([`examples/games/kepler_dash/`](../examples/games/kepler_dash/)):** One-thumb swipe procedural Alien roguelite across neon Kepler Night-Market and Europa Ice-Cavern sectors ([`lib/game/procgen.aln`](../lib/game/procgen.aln) + [`lib/pathfind_grid.aln`](../lib/pathfind_grid.aln) A* patrolling Security Probes, Star-Map Relics, Blue Ramen Bowls, Warp Portals, and Phase-Shield bursts).
- **Titan Defense ([`examples/games/titan_defense/`](../examples/games/titan_defense/)):** Live-codeable Alien Tower Defense on Titan's methane canyons. Build Plasma Turrets, Cryo Pylons, and chain-lightning Tesla Coils across an A* path-validated `9x13` tactical grid, edit turret scripts mid-wave via `AGMP v1`, and share zero-server `?agmp=` live-mod links.

<p align="center">
  <img src="assets/alien-games-showcase.gif" alt="AlienGames live 60 Hz Wasm32 showcase: Plasma Rift (2D) and Hyperion 3D (3D)" width="640" />
</p>

<p align="center">
  <img src="assets/showcases/alien-games-2d-plasma-rift.gif" alt="Plasma Rift 2D live gameplay" width="300" />
  <img src="assets/showcases/alien-games-3d-hyperion.gif" alt="Hyperion 3D live gameplay" width="300" />
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/diagrams/alien-games-arch-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/diagrams/alien-games-arch.svg" />
    <img src="assets/diagrams/alien-games-arch.svg" alt="AlienGames Architecture" width="420" />
  </picture>
</p>

---

## Architecture Overview

Every game is split into a pure deterministic simulation core and a thin frozen host:

- **Pure Game Core (`lib/game/`, `examples/games/<game>/`):** Compiled with `--caps none --strict-types` and zero `lib/os/*` imports. Exports 12 canonical `ag_*` Wasm32 functions (`ag_abi_version`, `ag_game_id`, `ag_schema_hash`, `ag_param_contract`, `ag_fixed_dt_us`, `ag_last_needed`, `ag_init`, `ag_telemetry`, `ag_step`, `ag_render`, `ag_snapshot`, `ag_restore`) with zero Wasm imports.
- **Flat Binary Wire Protocols:**
  - `AGIN v1` ([`lib/game/agin_frame.aln`](../lib/game/agin_frame.aln)): 64-byte fixed input header + up to 4 bounded touch slots (`<= 128 B`), supporting both multi-step and single-tick catch-up modes.
  - `AGOV v1` ([`lib/game/core.aln`](../lib/game/core.aln)): Live parameter override (64 finite clamped `f64` values) plus bounded one-shot entity spawns (`<= 16`) and particle effects (`<= 32`) generated by sliders or live `.aln` mutator scripts.
  - `AGDL v1` ([`lib/game/agdl_frame.aln`](../lib/game/agdl_frame.aln), [`lib/game/draw.aln`](../lib/game/draw.aln)): Flat 4-byte-aligned draw list (`40 B` header with `tick`, `commit_seq`, `alpha_q16`, and `active_mutator_gen`, followed by compact drawing, starfield, glow-ring, text, SFX, and haptic opcodes).
  - `AGST v1` ([`lib/game/agst_frame.aln`](../lib/game/agst_frame.aln), [`lib/game/schema_hash.aln`](../lib/game/schema_hash.aln)): Self-verifying binary snapshot envelope bound by a mechanical SHA-256 schema hash, IEEE CRC-32 trailer, and full game-state domain checks on restore.
- **Zero-Dependency Web Host (`ext/game/web/`):**
  - [`alien_game_host.mjs`](../ext/game/web/alien_game_host.mjs) (`~11.8 KiB` gzip-9): Zero-import Wasm verifier, leak-free `SlabRegistry`, unified `AlienCompositeRenderer` (WebGL2 HDR Bloom + Canvas2D HUD + Ghost overlay), boot tick-0 & 60-tick checkpoints, bounded Fresh-Instance Recovery, 120-tick hot-reload probation with rollback, zero-server `?agmp=` / `?replay=` URL sharing, and opt-in replay ring log.
  - [`game_render_gl.mjs`](../ext/game/web/game_render_gl.mjs) (`~9.2 KiB` gzip-9): Thin WebGL2 HDR-Bloom + 3D-Triangle + Instanced-SDF `AGDL v1` draw shell supporting world-theme aurora backdrops (`op=12`), barycentric-rimmed 3D/2D triangles (`op=5`), additive neon glow (`flags & 1`), separable 2-pass Gaussian HDR bloom, and automatic Canvas2D fallback. Frame decoding into packed instance, triangle, and depth passes (plus clear/theme colors and the point light) and the `O(n)` Canvas2D depth-order radix plan run in Pure-Alien [`lib/game/web_core_wasm.aln`](../lib/game/web_core_wasm.aln) (`alien_games_web_core.wasm`, 0 imports); when `webCore` is unavailable or disabled (`ALIEN_DISABLE_WEB_CORE=1`), `AlienCompositeRenderer` degrades cleanly to the Canvas2D renderer with `O(n)` radix depth sorting rather than carrying a duplicate JS WebGL2 decoder.
  - [`game_audio.mjs`](../ext/game/web/game_audio.mjs) + [`game_audio_worklet.mjs`](../ext/game/web/game_audio_worklet.mjs) + `adsp_game_sfx.unshared.wasm` (`4.2 KiB` gzip-9, 0 imports): Off-thread `AudioWorklet` 64-voice polyphonic SVF+ADSR synthesizer emitted directly from [`lib/audio_rt/kernels_w2.aln`](../lib/audio_rt/kernels_w2.aln) ([`audio_rt.emit_wasm`](../lib/audio_rt/emit_wasm.aln) + [`audio_rt.wasm_audit`](../lib/audio_rt/wasm_audit.aln)), with reactive synthwave arpeggiation synced to `active_mutator_gen`, `commit_seq`-keyed deduplication, and headless fallback.
  - [`game_rollback_net.mjs`](../ext/game/web/game_rollback_net.mjs) + `rollback_lab.html` (`/games/rollback-lab/`): Playable dual-peer 16-tick rollback netcode lab (supporting both 2D *Plasma Rift* and 3D *Hyperion 3D v2* via `?game=hyperion_3d`) with simulated latency/packet-loss sliders, bit-exact `AGST v1` convergence hashing, and zero-server WebRTC DataChannel P2P pairing.
  - `games_studio.html` (`/games/studio/`): Interactive zero-server `.aln` live-mod studio across all 9 games (including *Aether Drift 3D* and *Void Sentinel 3D*) with `AGMP v2` reactive presets (`when`/`cond`/`pulse`/`lerp`/named `(tel ...)`), auto-parsed numeric sliders, live `AudioWorklet` synth patching, `FramePacer` telemetry, 1-tap `?agmp=` share links, and a browser-side procedural Chaos Director.
  - `manifest.webmanifest` + `sw.js`: Zero-dependency offline-first Mobile PWA caching all 9 Wasm32 games, WebGL2 Z-buffer renderer, `AudioWorklet`, and `AGMP v2` compiler for instant offline iOS/Android play.
  - [`game_store.mjs`](../ext/game/web/game_store.mjs): Lazy `db_mobile`-aligned high-score store probing OPFS + WebLocks + Wasm tail calls, falling back cleanly to `localStorage` and in-memory storage on missing APIs or quota errors.
  - [`game_mutator_worker.mjs`](../ext/game/web/game_mutator_worker.mjs) + `alien_games_livec.wasm` (`29.0 KiB` gzip-9, 0 imports): Sandboxed Web Worker that compiles `.aln` mutator expressions (`AGMP v1`/`v2`) directly into audited, fuel-metered Wasm 1.0 binaries (`1.57 ms` p50 headless Node compile-to-frame latency).

---

## Native Mobile & Desktop Hosts

The same pure game modules compile directly to native `arm64` object files alongside WebAssembly:

- **Native Serve-Loop Dispatcher ([`lib/game/ffi_native.aln`](../lib/game/ffi_native.aln)):** Tail-recursive command dispatcher keeping game state 100% GC-rooted on a dedicated game thread with zero mutable globals (`zero defvar`, `zero ffi-state-get/set`).
- **Portable C11 ABI Header ([`ext/game/native/alien_game_abi.h`](../ext/game/native/alien_game_abi.h)):** Shared C interface for all 12 `ag_*` exports and `AGIN`/`AGOV`/`AGDL`/`AGST` binary constants.
- **iOS & macOS ([`ext/game/ios/`](../ext/game/ios/)):** SwiftPM package (`Package.swift`, [`AlienGameMetalHost.swift`](../ext/game/ios/Sources/AlienGameHost/AlienGameMetalHost.swift)) linking `--target aarch64-apple-ios --lib` objects with aligned `AGDL v1` decoding.
- **Android ([`ext/game/android/`](../ext/game/android/)):** JNI C11 bridge ([`alien_game_jni.c`](../ext/game/android/jni/alien_game_jni.c), `CMakeLists.txt`) compiling `--target aarch64-linux-android --lib` with `-Wl,-z,max-page-size=16384` `16 KiB` page-size alignment.

## Authenticated Remote & AI Live Mutation (`AGMP1`)

In addition to the local unsigned mutator drawer inside each game, an isolated opt-in runner (generated by [`lib/game/site_gen_remote.aln`](../lib/game/site_gen_remote.aln), deployed at `/games/live-remote/`) supports signed remote `.aln` streams and prompt-driven live mutations without weakening the static `connect-src 'self'` CSP of the main showcase pages:

- **Canonical Ed25519 Signed Framing ([`lib/game/agmp_remote.aln`](../lib/game/agmp_remote.aln), [`ext/game/web/game_remote_stream.mjs`](../ext/game/web/game_remote_stream.mjs), [`tools/scripts/alien-games-mutator-srv.aln`](../tools/scripts/alien-games-mutator-srv.aln)):** Verifies `"AGMP1\x00" || u32le(len(game_id)) || game_id || u64le(session_id) || u64le(seq) || u32le(len(src)) || src` against a pinned Ed25519 public key, enforcing a client-minted random 64-bit `client_session_id` and strict monotonic `seq > last_accepted_seq` anti-replay protection before compilation. Includes an AI Dungeon Master mode that reacts to live telemetry every 3.5 seconds with signed rules.
- **Zero-Server Shareable Replay & Live-Mod Links (`ext/game/web/alien_game_host.mjs`):** Encode custom `AGMP v1` rules into `?agmp=` URLs and deterministic input replays into `?replay=` URLs with zero backend servers.

## Live Mid-Gameplay Code Mutation (`AGMP v1`)

Every showcase game includes a **Code Live** drawer that compiles S-expression Alien rules into zero-import Wasm 1.0 right inside the browser while gameplay continues without dropping a frame:

- **Compiler ([`lib/game/agmp_ast.aln`](../lib/game/agmp_ast.aln), [`lib/game/agmp_compile.aln`](../lib/game/agmp_compile.aln)):** Parses bounded expressions (`let`, `if`, `progn`, `repeat`, arithmetic, `sin`/`cos`/`sqrt`/`clamp`, `tel`, `param`, `set-param`, `spawn`, `fx`), injects fuel metering (`250,000` fuel budget) on every AST node and loop iteration, wraps `i32.const` values to canonical SLEB32, and emits a self-contained zero-import Wasm 1.0 binary.
- **Independent Fail-Closed Auditor ([`lib/game/agmp_audit.aln`](../lib/game/agmp_audit.aln)):** Independently validates every emitted Wasm binary before `WebAssembly.compile`, enforcing strict monotone section order, zero imports, `<= 16` pages memory, exact mutable `i32` globals, validated SLEB32, zero loops in helper functions `0..6`, strictly acyclic call graph (`target < func_idx`), and fuel checks on every user loop.
- **Watchdog & Isolation (`ext/game/web/game_mutator_worker.mjs`):** Runs both `alien_games_livec.wasm` and compiled user mutators inside a dedicated Web Worker with a `100 ms` termination watchdog and monotonic request sequence checks so stale replies never overwrite newer edits.

Example live `.aln` mutation for *Swarm of Gliese*:

```lisp
(progn
  (set-param 3 16.0)
  (set-param 8 0.60)
  (set-param 9 250.0)
  (set-param 5 6.0))
```

## Quick Start & Tooling

Build the static showcase site locally:

```bash
make games-site
```

Run the full AlienGames pure unit test suite, site builder, and headless Wasm32 E2E suites:

```bash
make test-game
```

Run the Lean 4 formal verification gate (re-extracts [`GameExtracted.lean`](../bench/verify/game/GameExtracted.lean) from the 19 pure leaf modules in `lib/game/` and verifies all 130 theorems with `-DwarningAsError=true`, zero `sorry`, and standard axioms only):

```bash
make verify-game
```

Use the developer CLI ([`tools/scripts/alien-games.aln`](../tools/scripts/alien-games.aln)) for fast Wasm32 game builds and hot-reload verification:

```bash
./tools/scripts/alien-games.aln build examples/games/saucer_breaker/saucer_breaker_wasm.aln build/games/saucer_breaker.wasm
./tools/scripts/alien-games.aln check-reload build/games/saucer_breaker.wasm
```

Run the full head-to-head benchmark suite (`G1`-`G4`):

```bash
node bench/games/run_all_benchmarks.mjs
```

## Formal Verification (`make verify-game`)

Nineteen pure, float-free, zero-import leaf modules ([`lib/game/core_step.aln`](../lib/game/core_step.aln), `lib/game/agin_frame.aln`, `lib/game/agdl_frame.aln`, `lib/game/agst_frame.aln`, [`lib/game/agmp_guard.aln`](../lib/game/agmp_guard.aln), `lib/game/rollback.aln`, [`lib/game/math3d_guard.aln`](../lib/game/math3d_guard.aln), [`lib/game/net_frame_guard.aln`](../lib/game/net_frame_guard.aln), [`lib/game/audio_guard.aln`](../lib/game/audio_guard.aln), [`lib/game/cam3d_guard.aln`](../lib/game/cam3d_guard.aln), [`lib/game/lockstep_guard.aln`](../lib/game/lockstep_guard.aln), [`lib/game/agmp_v2_guard.aln`](../lib/game/agmp_v2_guard.aln), [`lib/game/depth3d_guard.aln`](../lib/game/depth3d_guard.aln), [`lib/game/metal_depth_guard.aln`](../lib/game/metal_depth_guard.aln), [`lib/game/remote_agmp_guard.aln`](../lib/game/remote_agmp_guard.aln), [`lib/game/studio_replay_guard.aln`](../lib/game/studio_replay_guard.aln), [`lib/game/wasm_iv32_guard.aln`](../lib/game/wasm_iv32_guard.aln), [`lib/game/wasm_frame_elision_guard.aln`](../lib/game/wasm_frame_elision_guard.aln), [`lib/game/android_jni_guard.aln`](../lib/game/android_jni_guard.aln)) are mechanically extracted into `bench/verify/game/GameExtracted.lean` and proved in Init-only Lean 4 ([`bench/verify/game/GameProofs.lean`](../bench/verify/game/GameProofs.lean), checked by [`bench/verify/game/check-game-extraction.aln`](../bench/verify/game/check-game-extraction.aln)):

- **Fixed-Timestep Accumulator (`G-P1`):** Proves sub-step clamping (`0 <= steps <= max_sub`), accumulator remainder bounds (`0 <= next_accum < fixed_dt`), `alpha_q16` bounds (`[0, 65535]`), and zero 61-bit fixnum overflow.
- **Wire-Protocol Frame Safety (`G-P2`):** Proves `AGIN v1`, `AGDL v1`, and `AGST v1` header/alignment/record-length bounds and padding invariants.
- **Live Mutator Fuel & Parameter Bounds (`G-P3`):** Proves weighted fuel metering terminates cleanly at `AG_ERR_FUEL` (`-10`) without signed `i32` wraparound and enforces closed canonical parameter ranges.
- **Snapshot Commit Gating (`G-P4`):** Proves `agst-commit-allowed?` authorizes state commits if and only if both envelope validation and game-body validation return `0`.
- **Deterministic Rollback & Ghost Replay Safety (`G-P5`):** Proves the 16-tick ring-buffer window is bijective with zero slot collisions, rollback targets never rewind past `confirmed_tick` or exceed 16 ticks, `confirmed_tick` advances monotonically, zero-misprediction incurs zero resimulation ticks, and `?replay=` ghost cursors stay strictly bounded.
- **3D Projection, Near-Plane & Triangle Budget Safety (`G-P6`):** Proves strictly positive perspective depth denominators (`z_mm >= 500`), focal-length & screen-coordinate clamping bounds, painter's-algorithm depth ordering, bounded AGDL triangle budgets (`<= 1024`), and fog/Lambert shading channel clamping.
- **Rollback P2P Packet Framing & Horizon Safety (`G-P7`):** Proves positive bounded WebRTC payloads (`<= 16 KiB`), redundant bundle caps (`<= 32`), future-tick horizon rejection (`pkt_tick <= cur_tick + 16`), and simulated latency/loss clamp ranges.
- **AudioWorklet `audio_rt` Synth64 Safety (`G-P8`):** Proves exact 128-frame / 512-byte stereo quantum constants, 64-voice slot range, gain & BPM clamps, and 4-byte aligned in-bounds Wasm linear-memory output slicing.
- **6-DOF Camera, Boost Ring & Particle Guards (`G-P9`):** Proves bounded bank angle (`[-620, 620]` mrad), boost permille (`[0, 1000]`), combo range (`[1, 12]`), positive ring near-plane depth (`>= 850` mm), ring radius (`[750, 1800]` mm), canyon slice cap (`<= 16`), and particle budget (`<= 64`).
- **Cross-ISA Replay & Rollback Ring Invariants (`G-P10`):** Proves modular 16-slot ring bounds, bounded replay wire length (`<= 3008` bytes), clamped step `dt_us` (`[1000, 50000]`), nonzero seed normalization, rollback horizon monotonicity (`<= 16`), and `FramePacer` ring bounds (`[16, 240]`).
- **`AGMP v2` Reactive Branch, Telemetry Alias & Desugaring Safety (`G-P11`):** Proves named telemetry alias slots lie in `[0, 6]`, reactive `when`/`cond` recursion depth stays `<= 28`, branch fuel deduction strictly descends under `250000`, `lerp` (`11 + na + nb + nt`) and `pulse` (`13 + nf + nlo + nhi`) desugaring node costs stay strictly bounded, and commit generation counters stay positive and non-wrapping.
- **WebGL2 Hardware Z-Buffer, Point-Light & Boss Arena Guards (`G-P12`):** Proves 16-bit depth quantization stays inside `[1, 65535]`, strict near/far depth ordering, positive bounded point-light radii (`2*r < vw`), shield HP `[0, 64]`, deterministic boss tier max HP `[56, 1640]`, active bolt caps `[0, 28]`, and PWA offline cache entry caps `[1, 128]`.
- **Native Metal Z32 / GLES3 Depth-Stencil, Audio & Gamepad Guards (`G-P13`):** Proves `z16` Z-pass classification `[1, 65535]`, triangle vertex buffer cap `<= 49152`, native PCM chunk `[64, 16384]` frames, sample rate clamp `[8000, 96000]` Hz, audible Nyquist-safe FM SFX frequencies `[315, 3260]` Hz, overflow-safe 3-game native switcher slot `[0, 2]`, `AGDL v1` native length bounds `[40, 524288]`, and canonical 5-bit Gamepad API bitmask `[0, 31]`.
- **Multi-Game Signed `AGMP1` Remote & PWA Guards (`G-P14`):** Proves 7-game remote dispatch index `[0, 6]`, strict monotonic anti-replay sequence acceptance (`prev < next <= prev + 1024`), exact 64-byte Ed25519 signature length, bounded source payload `[1, 4096]`, positive session-ID matching, valid PNG PWA icon sizes `{180, 192, 512}`, and reduced-motion bloom percentage `[45, 100]`.
- **Studio Timeline Scrubber, Telemetry & GIF Guards (`G-P15`):** Proves 30-snapshot ring bounds `[1, 30]`, scrubber cursor clamping `[0, n - 1]`, 300-frame `?replay=` log bounds, named telemetry slot bounds `[0, 7]`, snapshot stride `[5, 60]`, showcase GIF byte ceiling `<= 1.5 MiB`, `AGDL v1` `alpha_q16` bounds `[0, 65535]`, and monotonic `bootEpoch` increment.
- **Wasm32 `b32`/`tiv32` Hoist & Differential Oracle Guards (`G-P16`):** Proves preheader `i32` base-ptr hoist slot cap `[0, 2]`, stride-8 byte-offset `i32` non-overflow (`idx <= 268435455 -> idx * 8 <= 2147483640`), power-of-two strides `{1, 2, 4, 8}`, memarg inline offset `[0, 4096]`, null-guard page bias `[4096, 1 GiB]`, differential oracle suite size `[1000, 20000]`, and zero-mismatch acceptance.
- **Wasm32 `nogc` Frame-Elision & Compact BFS Grid Guards (`G-P17`):** Proves `nogc` shadow-frame elision soundness preconditions (`k = s = r = nat = eh = 0` and `nogc_callees = 1`), compact [`grid_path.aln`](../lib/game/grid_path.aln) BFS dimensions `w * h <= 4096`, flat tile-index in-bounds `0 <= y * w + x < w * h`, unit cardinal step Manhattan distance `|dx| + |dy| = 1`, and per-game gzip-9 ceiling `[1 KiB, 64 KiB]`.
- **Android JNI Bridge & AudioTrack PCM Guards (`G-P18`):** Proves `AGIN` `[64, 128]` and `AGOV` `{0} U [16, 2320]` JNI input bounds, `AGDL` heap-resize retry ceiling `[40, 512 KiB]`, `AudioTrack` PCM burst length `[64, 16384]`, deterministic SFX ID clamp `[0, 32]`, and sample-rate clamp `[8000, 96000]` Hz.
- **Wasm32 SIMD128 `f64x2` Distance Pre-Loop Soundness (`G-P19`):** Proves `u32` non-wrapping index/bound guards (`0 <= iv, end <= 2^31 - 16`), hoisted `tlim = end - 16` non-underflow, exact 2-bit `i64x2.bitmask` hit-offset decoding (`tiv` vs `tiv + 8`), 8-byte aligned lane-pair bounds (`tiv / 8, (tiv + 8) / 8 < vlen`), and post-loop scalar tail bound (`<= 1` element remaining).
- **AIR-L 2-Param PTW, Read-Only PWF & IPA Widening Guards (`G-P20`):** Proves strictly read-only leaf callees (`writes = allocs = calls = handlers = 0`) preserve PWF writability proofs, 2-param PTW entry guard fail-closed acceptance (`sandbox != 2` and both containers tagged, subtag-matched, and writable), external tailcall exit return-kind clearing, polymorphic `lpres` length equality, and Cousot threshold widening (`hi <= 1048576 -> 1048576`, no `i64` shift-add overflow).

## Writing a New Game

To add a new AlienGames title:

- Create `examples/games/<name>/<name>.aln` as a pure `--caps none --strict-types` module importing `game.core`, `game.core_step`, `game.draw`, `game.worlds`, and `game.sfx` (plus `game.collide` or `game.soa` as needed). Never import `lib/os/*` or `lib/crypto*`.
- Define a canonical 1,544-byte `ag_param_contract`, a flat packed state struct, and a precomputed 32-byte `AGST1` schema hash checked against `game.schema_hash` in a unit test.
- Create `examples/games/<name>/<name>_wasm.aln` exporting all 12 `ag_*` functions via `game.ffi_wasm` and `export-c`.
- Add a Pure-Alien HTML page generator under `lib/game/site_gen*.aln` (reuse the shared `game.site_gen_arcade` or `game.site_gen_hdr` template when the layout matches) whose page imports `alien_game_host.mjs`, `game_audio.mjs`, `game_store.mjs`, and (optionally) `game_render_gl.mjs`, then emit it from `tools/scripts/build-games-site.aln` into `build/games-site/<name>/index.html`.
- Add pure unit tests in [`tests/game/`](../tests/game/) and headless Node Wasm32 E2E tests in [`tests/web/`](../tests/web/), and wire both into [`tests/game/run_game_tests.aln`](../tests/game/run_game_tests.aln).

## Further Reading

- [AlienGames Design Specification](designs/games/alien-games-design.md)
- [Benchmarks & Performance Results](benchmarks.md)
- [Verification & Security Guide](verification-and-security.md)
- [CLI & Tooling Reference](cli-and-tooling.md)
