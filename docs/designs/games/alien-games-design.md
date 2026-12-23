# AlienGames: Mobile-First Game SDK, Zero-Server Wasm Showcase & Live-Code Runtime Design (`game`)

Status: Approved (Round 15: 2/3 panel APPROVE [Opus 5.5, Gemini 4 Neon] + orchestrator escalation folding agreed MEDIUMs `R14-3`, `R15-1`, `R15-2`).
Code locations: `lib/game/`, `ext/game/`, `examples/games/`, `tests/game/`, `bench/game/`, `bench/verify/game/`, `tools/scripts/alien-games.aln`.
Live showcase target URL: `https://alienlang.github.io/alien/games/`.

---

## 1. Goals, Non-Goals & Wave 0 Scratch Observations

**AlienGames** is a pure-by-default 2D/casual mobile game SDK and zero-server WebAssembly showcase following the visual universe of [`docs/assets/alien-logo.svg`](../../assets/alien-logo.svg) and [`examples/alienpic/alienpic.aln`](../../../examples/alienpic/alienpic.aln):

- **North Star objectives:** Locked 60/120 Hz SoA (`f32-vec`/`i32-vec`/`u8-vec`) simulation + WebGL2 instanced `AGDL v1` rendering; lean cold mobile payloads (`<= 45 KiB` gzip-9 *Saucer Breaker* `.wasm` + `<= 12 KiB` gzip-9 zero-dep Web host); live mid-gameplay edit loops preserving game state (`AGMP v1` warm Worker pipeline `< 10 ms`, first-applied draw `< 16.67-25 ms`; `alien-games dev` full hot-swap `< 300 ms` cold / `< 220 ms`
  warm).
- **Non-goals:** No AAA 3D engine, zero `src/` or `lib/crypto*` edits (`CRYPTO_HITS = 0`, read-only [`lib/crypto.aln`](../../../lib/crypto.aln)), zero mandatory AlienOS coupling (one-way adapter to [`examples/alien_os/desktop/`](../../../examples/alien_os/desktop/README.md) only), zero npm dependencies.
- **Wave 0 scratch observations (`origin/main` `6f5af921d` ):** 5k-entity `!f32-vec` kernel `22.2 KiB` gzip-9 (`38-55 us/frame`), stateful `ffi-state-get/set` `30.1 KiB` gzip-9 (`16` pages), immutable-on-commit SoA steady `34 -> 34` pages over 1k frames, [`lib/physics2d.aln`](https://github.com/alienlang/alien-sci/blob/main/lib/physics2d.aln) +[`lib/gjk.aln`](https://github.com/alienlang/alien-sci/blob/main/lib/gjk.aln) `188.9 KiB` gzip-9 (strictly opt-in), `audio_rt` synth
  [`emit_kernel.aln`](../../../examples/audio_rt/emit_kernel.aln) `~4.2 KiB` gzip-9 ([`bench/audio_rt/results.json`](../../../bench/audio_rt/results.json), [`web_worklet_test.aln`](../../../tests/audio_rt/web_worklet_test.aln) ), and float-free integer roots extracting cleanly via `alien-lean`.

---

## 2. Architecture, Module Boundaries & Reuse Discipline

Follows **Functional Core, Thin Frozen Host** ([`docs/touch.md`](../../touch.md), [`alien-os-desktop-shell-design.md`](../os/alien-os-desktop-shell-design.md)):

- **Per-frame pipeline & pipelined `L = 1` async mutator:**
  1. Host latches bounded inputs (`AGIN v1`, `64..128 B`, `dt_us in [0, MAX_FRAME_DT_US]`) into `SlabRegistry`.
  2. `ag_step(in_ptr, in_len, ovr_ptr, ovr_len, dt_us) -> i32` runs single-source Wasm accumulator (`0 <= accum_us < FIXED_DT_US`, `0 <= catchup_rem < MAX_SUBSTEPS` ): ordinary multi-step mode requires `ovr_len == 0`; single-tick mutator mode (`AGIN.flags bit 4 = 1`) drains `catchup_rem` with `dt_us == 0` and `keep_sfx_queue == 1`, admitting Worker `AGOV v1` only when `steps >= 1`, falling back to canonical `528 B`
     `fallbackParamsAgov` without wedging.
  3. Pure read-only `ag_render(out_ptr, out_cap) -> i32` emits `AGDL v1` (`40 B` header with `commit_seq` + `active_mutator_gen`).
  4. Host presents WebGL2/Canvas2D and dispatches `CMD_SFX`/`CMD_HAPTIC` strictly once per committed `commit_seq` when `frame_steps_committed >= 1`.
- **Pure SDK layout (`lib/game/`, `--caps none --strict-types`, `<= 2,000` LOC/file, `<= 150` LOC/fn):**
  - First-order float-free Lean proof-root leaves: `core_step.aln`, `agin_frame.aln`, `agdl_frame.aln`, `agst_frame.aln`, `agmp_guard.aln`.
  - Simulation & tooling: `core.aln`, `rng.aln` (pinned 32-bit Mulberry32 via 16-bit split `imul32` + Lemire unbiased `rng-range-u32` with golden JS parity vectors), `input.aln` (`TickInput`), `agdl.aln`, `draw.aln`, `snapshot.aln` (`FieldSpec`-driven `AGST1` ), `live_{ast,compile}.aln` + `agmp_{eval,audit}.aln`, `collide.aln`, `sfx.aln`, opt-in `physics.aln`, `soa.aln`, `procgen.aln` (distinct from crypto
    [`lib/noise.aln`](../../../lib/noise.aln) ; reuses [`lib/pathfind.aln`](../../../lib/pathfind.aln) ).
  - Thin `!ffi` shells: `ffi_wasm.aln` (12 `ag_*` exports via `ffi-state-get/set`) and `ffi_native.aln` (dedicated-thread tail-recursive serve loop mirroring [`ffi_serve_native.aln`](../../../lib/db_mobile/ffi_serve_native.aln)).
- **Pillar reuse (zero duplication):** [`lib/audio_rt/`](../../../lib/audio_rt/graph.aln) + [`emit_wasm.aln`](../../../lib/audio_rt/emit_wasm.aln) + [`ext/audio_rt/web/`](../../../ext/audio_rt/web/README.md) (lazy audio), opt-in [`lib/png.aln`](../../../lib/png.aln) /[`lib/webp_lossless.aln`](../../../lib/webp_lossless.aln), lazy [`ext/db_mobile/web/index.mjs`](../../../ext/db_mobile/web/index.mjs) , lazy
  [`ext/ml_mobile/ampk_wasm_loader.js`](../../../ext/ml_mobile/ampk_wasm_loader.js) , and one-way Desktop adapter via [`lib/raster.aln`](../../../lib/raster.aln) + [`app_ui.aln`](../../../examples/alien_os/desktop/apps/app_ui.aln) .

---

## 3. Deterministic Simulation, Fixed Timestep & Memory Semantics

- **Fixed timestep & continuation projection:** `1000 <= FIXED_DT_US <= 100000`, `1 <= MAX_SUBSTEPS <= 16`, `MAX_FRAME_DT_US = 100000`, `alpha_q16 = (accum_us * 65536) / FIXED_DT_US`. Mode switch while `catchup_rem > 0` returns `-2`. `agin-continuation-project` zeroes edge masks and retains only `began`/`moved` touch slots rewritten to `moved (1)` across multi-step, single-tick, and replay.
- **Replay & cross-build qualification:** Opt-in bounded ring (`<= 36,000` ticks / `<= 8 MiB` ) keyed by `exec_cid = SHA-256(wasm)` in refcounted `wasmCache` (`<= 8` segments / `<= 16 MiB` ); tick-indexed replay matches `agst_sim_hash`, full frame-trace matches exact `AGST v1` bytes; 6-arm build matrix (`x86-64 -O1/-O2/GC64K`, `wasm32 -O1/-O2`, `aarch64 -O2` ) verifies cross-target determinism. Bounded 4-slot touch summary handles
  coalesced taps (`slot_tap_coalesced`) and `ignoredTouchIds` overflow suppression.
- **Arithmetic & memory:** Exact `i64` + left-to-right IEEE `f32`/`f64` (`+,-,*,/,sqrt`), zero `map-keys` iteration, `safe-div`/`safe-sqrt`, seam clamping (`[-1e6, 1e6]`, `|x| < 1e-30 -> 0.0`, `-0.0 -> +0.0`), immutable-on-commit affine FBIP SoA (`--wasm-min-pages 16 --wasm-max-pages 512`).

---

## 4. Public Binary ABI & Wire Contracts (`AGIN v1`, `AGOV v1`, `AGDL v1`, `AGST v1`)

All protocols are little-endian and 4-byte aligned with zeroed reserved bits and disjoint status codes (`>= 0` ok, `-1` internal, `-2` bad input, `-3` uninit, `-4` limit, `-5` schema mismatch, `-6` buf too small -> non-consuming `ag_last_needed()`, `-7` bad CRC, `-10` fuel, `-11` depth).

- **12 Wasm32 exports (`lib/game/ffi_wasm.aln`):** `ag_abi_version`, `ag_game_id`, `ag_schema_hash`, `ag_param_contract` (`1,544 B`: `64` `(lo, def, hi)` `f64` bounds + `max_spawn_kind` + `spawn_flags_mask`), `ag_fixed_dt_us`, `ag_last_needed`, `ag_init`, `ag_telemetry` (`512 B` `f64[64]`), `ag_step`, `ag_render`, `ag_snapshot`, `ag_restore`.
- **Fresh-instance trap recovery (`--wasm-no-eh`):** Mandatory boot tick-0 checkpoint + wrap-safe 60-tick checkpointing (`<= 0.5 ms`), exclusive host `lifecycleState in {running, reloading_prep, probation, recovering, halted}`, bounded `consecutive_recoveries < 3`, unified epoch-change input reconciliation, and all-or-nothing fresh instance restore + render before atomic publication.
- **Wire formats:**
  - `AGIN v1` (`64..128 B`): magic `0x4E494741`, v1, flags, key masks, viewport `[160, 4096]`, finite clamped `dpr`/`ptr`/`stick`, `input_seq`, `mutator_gen`, and `0..4` 16 B touch records.
  - `AGOV v1` (`16..2320 B`): magic `0x564F4741`, v1, `has_params`/`mutator_gen`, optional `512 B` `f64[64]` params, `0..16` 48 B spawns, `0..32` 32 B FX; split Step-Envelope vs Snapshot-Envelope (`528 B` canonical params-only) admission.
  - `AGDL v1` (`40..524288 B`): magic `0x4C444741`, v1, flags, `cmd_count <= 16384`, `tick`/`score`/`world_id`/`game_phase`/`hud_aux`/`commit_seq`/`active_mutator_gen`, plus 12 framed commands `0x01..0x0C` (`CLEAR`, `CAMERA`, `GRADIENT_BG`, `RECT`, `CIRCLE`, `LINE`, `RING_ARC`, `ALIEN_GLYPH`, `TEXT`, `SPRITE_BATCH` `<= 8192` quads, `SFX` `<= 8`/frame, `HAPTIC` `<= 4`/frame).
  - `AGST v1` (`72..262144 B`): 68 B header (`0x54534741`, `schema_hash`, `tick`, `accum_us`, `score`, `world_and_edges`, `seed`, `payload_len`, `commit_seq`) + optional `528 B` `AGOV` + game body + `4 B` `crc32-ieee-str`, gated by mechanical `AGST1|...` schema descriptor (`test_schema_hash_drift.aln`).

---

## 5. Blazing Compile Flow, Hot-Swap & Sandboxed Live Mutation (`AGMP v1`)

- **Path A (Local dev daemon `tools/scripts/alien-games.aln` ):** Trusted developer code; `127.0.0.1` default (`--lan` opt-in), strict `Host` /`Origin` allowlist (`403`), key-free HTML, zero-`crypto.subtle` client MAC + bidirectional HMAC-SHA256 over [`lib/web/ws.aln`](../../../lib/web/ws.aln) . Atomic single-owner reload transaction (`<= 2 MiB` `.wasm` ): same-schema restores snapshot `S` and checks `bytesEqual(cand_init_agst, S)`,
  different-schema boots fresh tentative anchor, then runs **120-tick probation** before durable activation (reverting atomically to live `old` + `S` on any fault).
- **Path B (In-browser `AGMP v1` direct Wasm32 live compiler):** Lazy `alien_games_livec.wasm` (`<= 130 KiB` gzip-9) in dedicated zero-network `game_mutator_worker.mjs` (`<= 16 KiB` source, depth `<= 32`, `100 ms` watchdog). Total trap-free `i64` /`f64` subset + cutoff-free inline `_sin_core` (`< 6e-8` err) + full-width 64-bit oracle (`agmp_eval.aln`). Fixed 1-page `64 KiB` memory (`params`, `telemetry`, `spawn_ring`, `fx_ring` ), 7
  exact canonical fixed functions (`0..6`), and independent structural auditor (`agmp_audit.aln`) proving whole-call op bound `MAX_TOTAL_EXEC_OPS = 250,038` (`250,000` fuel + `14` wrapper + `24` trap prefix) with zero `return` /`call_indirect`/unbounded loops. Wave 6 remote stream enforces Ed25519 over `client_session_id` + monotonic `seq`.

---

## 6. Alien-Inspired Visual Universe & 4-Game Showcase

Unified light/dark SVG brand assets (`docs/assets/alien-games-*.svg`) + 4 playable games (`390x844@2x` mobile & `1280x800@1x` desktop):

1. ***Saucer Breaker* (`examples/games/saucer_breaker/`, W1):** Cosmic breakout across 6 Alien worlds.
2. ***Nebula Drop* (`examples/games/nebula_drop/`, W3):** Suika-style 10-tier Alien orbital gravity merger (`collide.aln`, `audio_rt`, `db_mobile`).
3. ***Swarm of Gliese* (`examples/games/swarm_gliese/`, W4):** 2,000-5,000 entity survivor (`soa.aln`, `CMD_SPRITE_BATCH`).
4. ***Kepler Dash* (`examples/games/kepler_dash/`, W5):** Procedural one-thumb swipe roguelite (`procgen.aln`, `pathfind.aln`).

---

## 7. Thin Frozen Hosts, CSP Profiles & Platform Integration

- **Web host (`ext/game/web/`, zero deps):** `game_{host,render_gl,render_2d,audio,mutator,mutator_worker}.mjs`; `commit_seq`-keyed audio dispatch via [`lib/audio_rt/voice_alloc.aln`](../../../lib/audio_rt/voice_alloc.aln); 3 strict CSP profiles (static showcase `default-src 'none'; script-src 'self' 'wasm-unsafe-eval'`, loopback dev, opt-in Ed25519 remote; zero `innerHTML`/`eval`).
- **AlienOS & native mobile hosts (W5):** One-way TC1 Desktop Shell adapter (`alien_games_app.aln`); `ffi_native.aln` serve-loop linked into iOS SwiftPM+Metal+CoreAudio ([`ext/audio_rt/apple/`](../../../ext/audio_rt/apple/adsp_coreaudio.h)) and Android JNI+GLES3+AAudio/Oboe ([`ext/audio_rt/android/`](../../../ext/audio_rt/android/adsp_aaudio.h), 16 KiB `PT_LOAD`).

---

## 8. Safety Argument & Formal Verification Plan (`make verify-game`)

First-order float-free roots extract via `build/alien-lean` into `bench/verify/game/GameExtracted.lean` + Init-only `GameSafety.lean` (Lean 4.36.0 per [`tools/scripts/setup-deps.sh`](../../../tools/scripts/setup-deps.sh), `0 sorry`, `#print axioms`):

- **`G-P1` (`agdl_frame.aln`):** Header alignment, `<= cmd_count + 1` termination, `<= 524,288 B`, `<= 16,384` quads, `<= 8` SFX, `<= 4` haptics, finite bit checks.
- **`G-P2` (`core_step.aln`):** Multi-step & single-tick accumulator/catchup/alpha invariants, exact time conservation, and fail-closed mode-switch `-2`.
- **`G-P3` (`agin_frame.aln`, `agst_frame.aln`):** Total `AGIN`/`AGST` validation + `agst-commit-allowed?` paired with single-`ffi-state-set` structural audit in `ffi_wasm.aln`.
- **`G-P4` (`agmp_guard.aln`):** Weighted fuel decrement (`<= 250,000`) & canonical `(hi32, lo32)` lexicographic parameter clamping, composed with `agmp_audit.aln` and Worker watchdog.

---

## 9. Benchmark Methodology, Authoritative Size Budgets & Honest Comparators (`bench/game/`)

Follows [`AGENTS.md`](../../../AGENTS.md) and [`docs/writing-style-guide.md`](../../writing-style-guide.md):

- **Core suite (`G1..G4`):** `G1` 5k-entity kernel & full-frame draw/self-verify latency (vs JS/TS, C11/Rust/Go Wasm); `G2A` 200-circle `collide.aln` & `G2B` 64-body [`physics2d.aln`](https://github.com/alienlang/alien-sci/blob/main/lib/physics2d.aln) (in `alien-sci`); `G3` cold payload bytes & fetch audit; `G4A` full hot-swap compile/restore & `G4B` in-browser `AGMP v1` warm Worker & first-applied-draw latency (`250 ms` observation window).
- **Authoritative size budgets (`tests/game/test_game_size_budgets.aln`):** Cold `.wasm` gzip-9 `<= 45 KiB` (*Saucer Breaker*), `<= 52 KiB` (*Nebula Drop*), `<= 58 KiB` (*Swarm of Gliese*), `<= 64 KiB` (*Kepler Dash*); cold Web host `<= 12 KiB` gzip-9; lazy audio `<= 9 KiB` gzip-9; lazy `AGMP v1` `<= 130 KiB` gzip-9; `0` `src/` edits & `0 B` core binary diff.

---

## 10. Staged Wave Plan, Consolidated Wiring & Non-Core Deferrals

Every wave passes `make test-game`, `make verify-game`, `make check-test-hygiene`, Phase 0, `alien-fmt --check`, `sync-doc-links.aln --check`, `IP_HITS = 0`, `CRYPTO_HITS = 0`:

- **W1:** Core SDK + brand assets + Web host + *Saucer Breaker* + `Makefile` wiring + `/games/` deploy.
- **W2:** `alien-games.aln` dev daemon (120-tick probation) + `AGMP v1` compiler/oracle/auditor + negative suite.
- **W3:** `audio_rt` SFX + `collide`/`physics` + *Nebula Drop* + lazy `db_mobile`.
- **W4:** `soa.aln` + WebGL2 instanced batching + *Swarm of Gliese* + `G1..G4` benchmarks, SVGs & `docs/games.md`.
- **W5:** `procgen.aln` + *Kepler Dash* + TC1 AlienOS Desktop app + iOS/Android native hosts (`ffi_native.aln`).
- **W6:** Signed Ed25519 remote `AGMP v1` (`live-remote.html`) + lazy `ml_mobile` LLM + final 3-LLM maturation pass.
