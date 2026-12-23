# Alien Daily Changelog

Daily engineering summaries of `main` since Alien's initial public snapshot (`74db74d495`, `2026-12-02`, `America/Los_Angeles`). Each daily page (~1 page) covers important new features, performance wins, bug fixes and hardening, and formal verification and testing milestones. Every community GitHub PR and issue contributor is credited with their public `@handle` and clickable PR/issue link (with no cap on how many contributors are thanked; inline or cleanly grouped on high-volume days).

**Coverage:** `2026-12-02` through `2026-12-22` (`21` complete days, `6,558` first-parent commits on `main`).

## Daily Entries (Newest First)

- **[2026-12-22](changelog/2026-12-22.md)** (389 commits):
  - Launched **Alien-H (`.al`)** bidirectional Pure-Alien surface syntax, live Wasm32 Playground toggle, and first-listed 10th rendered syntax across `alien-render`, [Tutorial](tutorial.md), and [Language Guide](language-guide.md).
  - Closed [Issue #7](https://github.com/alienlang/alien/issues/7) with Wave 2 ACR overload and supervision guarantees (thanks to [@nshkrdotcom](https://github.com/nshkrdotcom)).
  - Swept C `libzstd`:
    - **9/9 `#1`** across workloads (`1.13x` geomean)
    - `76` Lean 4 proofs
  - Crossed **`810` verified perf merges** and pushed stdlib geomean higher:
    - **`2.62x`** best native
    - **`2.96x`** Rust
  - Shipped **`x86-64-alienos`/`aarch64-alienos`** hosted targets with `lib/web.aln` beating Linux on `/dev/kvm`, and accelerated Stage-0 bootstrap `~20x`.
  - Delivered **`alien-lean --typed`** (compressing `-34.3k` Lean proof LOC) and expanded formally verified anti-CVE wire codecs to **40**.
  - Reached **0 frozen PTX headers** repo-wide alongside 100%-win Pure-Alien [AlienVLM](ml-vlm.md) and Whisper Large-v3 dual-arch GPU engines, plus zero-CUDA `ext/ml/moe/` and `ext/ml/dw_gpu/`.
  - Jumped [AlienBrowser](browser.md) to **`5,416/8,480` WPT CSS Reftests**.
  - Untracked `src/xa_compiler_all.aln` (`-581.8k` LOC).
  - Reorganized `10,760` files across `tests/`, `bench/`, `docs/assets/`, and canonical dotted `lib/{series,stats,num,text,doc}/`.
  - Clean-room codec and SIMD inspiration credited to [anthropics/rattle](https://github.com/anthropics/rattle).

- **[2026-12-21](changelog/2026-12-21.md)** (260 commits):
  - Shipped [Proof-Safe PGO](designs/compiler/alien-pgo-design.md) (`--pgo-profile`) and slashed compiler `.text` by `-1.05 MB`.
  - Retired over `957k` lines of CUDA and PTX headers, bringing [`ext/ml/diffusion/`](../ext/ml/diffusion/) and [`ext/ml/train/`](../ext/ml/train/) to `0` CUDA files alongside `50` retired PTX monoliths and Hopper `sm_90a` PTX 8.5.
  - Crossed `773` verified perf merges (`436/436` swings) and pushed [`bench/stdlib_summary.json`](../bench/stdlib_summary.json) (`142/143` suites):
    - **`2.51x`** best native
    - **`2.66x`** C
    - **`2.85x`** Rust (`125/125`)
    - **`4.44x`** Go (`141/141`)
  - Jumped [AlienBrowser](browser.md) by `+683` WPT CSS Reftest passes.
  - Expanded Lean-verified checked wire codecs to `16` (adopting `13` across live production boundaries).
  - Reorganized [`docs/`](README.md) into `62` canonical lowercase guides plus `docs/designs/<domain>/`.
  - Launched the 7-lesson [Beginner Tutorial](tutorial.md) with `63` rendered views and distilled [`docs/tradeoff-framework.md`](tradeoff-framework.md) into a concise developer guide.
  - Clean-room PGO and SIMD inspiration credited to [anthropics/rattle](https://github.com/anthropics/rattle).

- **[2026-12-20](changelog/2026-12-20.md)** (348 commits):
  - Dual-licensed Alien under `MIT OR Apache-2.0`.
  - Crossed the 750th perf merge (`#1096`) and completed all `143/143` stdlib suites:
    - **`2.20x`** best native
    - **`2.34x`** C `-O3`
  - Swept `4/4 #1` over C `libFLAC`.
  - Landed the Wasm32 `T0` bulk-memory diet.
  - Reclaimed `#1` cold `-O1` compile speed (`58.2 ms`, `1.37x` faster than Go).
  - Hit `13/14 #1` (`11/11` classic) on AWFY.
  - Retired hundreds of thousands of non-`.aln` LOC, bringing [`ext/ml/embed/`](../ext/ml/embed/), [`ext/ml/hopper/`](../ext/ml/hopper/), and [`ext/ml/vlm/`](../ext/ml/vlm/) to `0` `.cu/.cuh` files alongside pure-Alien `.aln -> PTX` Whisper-large-v3 ASR and [AlienDW-GPU](designs/ml/alien-dw-pure-aln-gpu-design.md).
  - Shipped the `34.6 KB` pure [Typed Alien-S](alien-s.md) `/dev/kvm` web unikernel ([`uk_web`](../bench/alien_os/uk_web/README.md)), `12` Lean-verified checked wire codecs, and the 3-tier Lean provenance ratchet.
  - Rolled out live [Tradeoff Framework](tradeoff-framework.md) Wave 2/3 governance and role-based agent playbooks ([`docs/agents/`](agents/README.md)).
  - Merged community PRs validating [OpenTelemetry](otel.md) JIT sync tokens and rejecting ambiguous CSV headers (thanks to [@diopisemou](https://github.com/diopisemou) for [#8](https://github.com/alienlang/alien/pull/8) and [#9](https://github.com/alienlang/alien/pull/9)).
  - Guaranteed ACR lifecycle `EXIT`/`DOWN` delivery under full mailboxes (thanks to [@nshkrdotcom](https://github.com/nshkrdotcom) for [#7](https://github.com/alienlang/alien/issues/7)).
  - Clean-room compiler, SIMD, and codec passes inspired by [anthropics/rattle](https://github.com/anthropics/rattle).

- **[2026-12-19](changelog/2026-12-19.md)** (318 commits):
  - Shipped per-compile Lean 4.36.0 [Translation Validation](translation-validation.md) (`--verify-compile`) and structured [`--opt-notes`](designs/compiler/alien-opt-notes-design.md) diagnostics.
  - Landed 100% pure `.aln -> PTX` Hopper `sm_90a` kernels (`-56.8k` C LOC, [Tier P1-B](designs/ml/alien-p1b-pure-aln-design.md)).
  - Delivered five dual-arch GPU engines: [AlienVLM](ml-vlm.md), [AlienDiffusion](ml-diffusion.md), [AlienMoE](designs/ml/alien-moe-design.md), [AlienServe-Scale](designs/ml/alien-serve-scale-design.md) TP=2, and [AlienDW-GPU](designs/ml/alien-dw-gpu-design.md).
  - Achieved cross-target x86-64/AArch64/Wasm32 SIMD parity (clean-room inspiration credited to [anthropics/rattle](https://github.com/anthropics/rattle)).
  - Pushed stdlib geomean higher:
    - **`2.10x`** best native
    - **`2.24x`** C
    - **`2.35x`** Rust
  - Reached `13/14 #1` vs Clang on AWFY.
  - Reached `33 #1 / 2 Tie / 28 Active WIP` on head-to-head [`bench/rattle`](../bench/rattle/README.md).
  - Swept [OpenTelemetry](otel.md) Waves 5-6 W3a/W5 `#1` (thanks to [@richardhp](https://github.com/richardhp) for [#5](https://github.com/alienlang/alien/issues/5)).
  - Stabilized Linux AlienFS R8 streaming mount memory checks (thanks to [@diopisemou](https://github.com/diopisemou) for [#6](https://github.com/alienlang/alien/pull/6)).

- **[2026-12-18](changelog/2026-12-18.md)** (229 commits):
  - Shipped [AlienTrain-GPU](designs/ml/alien-train-gpu-design.md) A100/H100 BF16 and Hopper FP8 training, [AlienTouch Kit](touch-kit.md), and [Dual-Body Verified Hardware Leaves](verified-hardware-leaves.md).
  - Delivered Waves 2-4 of [OpenTelemetry](otel.md) (thanks to [@richardhp](https://github.com/richardhp) for [#5](https://github.com/alienlang/alien/issues/5)).
  - Landed overlapping vector tails, alias-guarded cell promotion, and a Lean 4.36.0 x86-64 Tier-1 model (clean-room inspiration credited to [anthropics/rattle](https://github.com/anthropics/rattle)).
  - Swept `7/7` on [`bench/wasm`](../bench/wasm/README.md) vs V8 JIT.
  - Hit `12/14 #1` on AWFY:
    - `1.61x` faster than Clang
    - `1.51x` faster than GCC
  - Added Rattle permanently to Alien's official benchmarked languages ([`bench/rattle`](../bench/rattle/README.md)).

- **[2026-12-17](changelog/2026-12-17.md)** (241 commits):
  - Launched three ML serving engines: [AlienServe](ml-serve.md), [AlienEmbed](ml-embed.md), and [AlienFSM](ml-fsm.md).
  - Shipped Wave 1 zero-cost [OpenTelemetry](designs/web/alien-otel-design.md) tracing with an 11-bit capability system (thanks to [@richardhp](https://github.com/richardhp) for [#5](https://github.com/alienlang/alien/issues/5)).
  - Added 512-bit AVX-512 EVEX ZMM loop vectorizers across `f64`, `f32`, and `i32`.
  - Landed over `160` new machine-checked Lean 4 theorems across OpenTelemetry, Zstd, AlienFSM, and Media alongside a `5/5 #1` sweep on the 7-language core suite.

- **[2026-12-16](changelog/2026-12-16.md)** (306 commits):
  - Landed full Wasm32 catchable `xa-try` and GC telemetry, sub-quadratic BigInt arithmetic, and zero-copy `c-bytes-view` FFI parameters.
  - Added pre-expanded AES/HKDF crypto contexts and pure-Alien `istft`/Conv/RoPE/SDPA ML ops (thanks to [@Reubend](https://github.com/Reubend) for [#1](https://github.com/alienlang/alien/pull/1)).
  - Eliminated Big-O cliffs across the compiler, runtime, and `150+` library modules.
  - Combined Glass v2 Wasm32 speedups and 4-wide 64-bit AVX2/EVEX vectorization to reach the 300-for-300 benchmark milestone.

- **[2026-12-15](changelog/2026-12-15.md)** (371 commits):
  - Delivered the zero-copy TC-free C-ABI crypto stack, Wave 4H 3-architecture leaf C-ABI promotion, and modular [Perf-Guard](designs/compiler/alien-perf-guard-v3-design.md) v3.0.
  - Swept `77/77` (`100%`) across the 8-runtime AWFY R26 suite.
  - Landed major ELF, AArch64, and Compose/SwiftUI binary-size diets alongside disassembly audits of the x86-64 and AArch64 MIR verifiers.

- **[2026-12-14](changelog/2026-12-14.md)** (363 commits):
  - Landed standalone Swift 6/SwiftUI and Kotlin/Jetpack Compose native codegen backends.
  - Shipped zero-allocation QUIC v1 1-RTT packet protection, whole-program reachability dead-export stripping, and `check-perf-guard`.
  - Broad compiler, runtime, media, and scientific-computing optimizations pushed AWFY, FFT, and binary-size metrics to new marks while sealing dozens of parser and codec bugs.

- **[2026-12-13](changelog/2026-12-13.md)** (315 commits):
  - Expanded Leaf C-ABI through Waves 4A-3, 4B, 4C, and 4D, adding hardware IEEE-754 rounding builtins and a bounded large-slab GC reuse pool.
  - Drove AWFY R9-R20 to `10/11 #1`:
    - `1.367x` faster than C++
    - `1.725x` faster than Rust
  - Hit `22/23 #1` on Media and swept `8/8 #1` on Embedded.
  - Landed zero-stall Blackwell FA4 backward kernels.

- **[2026-12-12](changelog/2026-12-12.md)** (476 commits):
  - Shipped the unified AIR-L Leaf C-ABI pipeline and zero-copy `export-c` `c-mut-bytes` slices.
  - Landed [AlienBrowser](browser.md) WebKit visual-parity and CSS `display:contents` upgrades.
  - Pushed AWFY R2-R8 passes to `1.202x` C++ geomean and shipped 2-CTA Blackwell FA4 kernels.
  - Completed Media Waves 20-43 (`21/23 #1` plus AArch64 NEON JPEG/VP8).

- **[2026-12-11](changelog/2026-12-11.md)** (438 commits):
  - Shipped pure-Alien TensorCore Flash-Decoding and MoE PTX kernels.
  - Landed Whole-OS Composed Proven Access V4, the AlienFS hardware Layer-1 release gate, and Cycle 3 embedded compiler passes.
  - Advanced AlienBrowser production maturity alongside broad Data Warehouse, stdlib, and SciComp benchmark sweeps.

- **[2026-12-10](changelog/2026-12-10.md)** (404 commits):
  - Landed AlienBrowser V16, Whole-OS Composed Proven Access, and AlienKey post-quantum sync.
  - Shipped AlienNet v3, Wireless v3/v4, 4x NVIDIA B300 Blackwell Ultra kernels, and direct x86-64 AVX2/FMA Audio DSP codegen.

- **[2026-12-09](changelog/2026-12-09.md)** (340 commits):
  - Launched [AlienGames](games.md) Waves 1-6, AlienBrowser V13 and V15, and Hopper `sm_90a` and pure-PTX ML engines.
  - Shipped [AlienAudio](audio-dsp.md) voice DSP and AArch64 AdvSIMD codegen, plus [AlienOS](os.md) Capstone V2.1, Unified AArch64, and `os_net` v2.
  - Matured [AlienDB Mobile](db-mobile.md), added [Mobile Media](media.md) VP8/VP8L codecs, and landed Milestone 350 binary-size diets.

- **[2026-12-08](changelog/2026-12-08.md)** (222 commits):
  - Productionized mobile, audio, OS, and web pillars alongside Wave 13 compiler passes.
  - Landed AlienLive, turnkey auth and admin views, AlienFS CoW log, and AlienOS HW-HAL, boot, and desktop proven roots.
  - Delivered AlienDB Mobile and ML Mobile foundations, Mobile Media pipelines, and real-weight Llama-3.1-8B proofs.

- **[2026-12-07](changelog/2026-12-07.md)** (482 commits):
  - Flattened experimental packages into [`lib/`](../lib/) and delivered [AlienTouch](touch.md) live hot-reload and 120 Hz physics.
  - Shipped AlienBrowser V6 through Wave 3, AlienOS unified SMP, and AlienFS Proven Access.
  - Landed multi-node A100 Llama-3 70B ML pillars, 256-bit AVX2 vectorization, and a six-round security sweep.

- **[2026-12-06](changelog/2026-12-06.md)** (391 commits):
  - Landed AlienOS Ring-3 ELF64 and SMP KVM microkernels alongside AlienBrowser V3 and V4.
  - Completed the AlienQL-only pivot for AlienDB and [AlienDW](dw.md) and shipped universal [AlienMVC](mvc.md).
  - Delivered Wave-T14 through Wave-T18 language features plus pure scientific and cryptography suites.

- **[2026-12-05](changelog/2026-12-05.md)** (327 commits):
  - Unified around the 6-pillar Alien Stack (`105c773fa4`), shipping [AlienDB](db.md), [AlienDW](dw.md), and [AlienWeb](web.md).
  - Shipped cross-platform AlienPic mobile/Wasm apps and opt-in DWARF 4 debug info (`-g`).
  - Added over twenty zero-dependency experimental `lib/` codecs and Wave R0-R5 structural sharding.

- **[2026-12-04](changelog/2026-12-04.md)** (171 commits):
  - Expanded into a multi-target toolchain covering Linux ELF64, C-ABI `!ffi`, Apple Silicon Mach-O, Win64, and `wasm32`.
  - Landed Wave-T9A and Wave-T9B static types (closed unions, typed actors, effect-parameterized data, and length-indexed vectors).
  - Shipped a full [ACR](acr.md) network protocol stack and extended [Alien-ML](ml.md) through M8 verification, M9 inference/RLVR, and CPU/GPU [RecSys](ml-recsys.md).

- **[2026-12-03](changelog/2026-12-03.md)** (102 commits):
  - Retired the legacy x86-64 compiler and runtime (`-81,084` LOC net) to become a pure portable AIR toolchain (`745e9fd68d`).
  - Graduated the Alien Concurrency Runtime ([ACR](acr.md)) to `--acr` and landed Wave-T7 static types across all 14 tools.
  - Delivered [Alien-ML](ml.md) Milestones M0-M7.

- **[2026-12-02](changelog/2026-12-02.md)** (65 commits):
  - Published Alien's initial public repository snapshot (`74db74d495`) with overhauled docs and benchmark SVGs.
  - Landed the first wave of compiler, stdlib, rendering, and portable AIR runtime improvements across x86-64 and AArch64.
  - Ported `lib/{result,result_io,macros}.aln` to Wave 2 polymorphism and shipped nestable `xa-try` alongside the Typed [Alien-S](alien-s.md) prototype.
