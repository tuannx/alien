<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-lockup-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-lockup-light.svg">
    <img alt="Alien (Agent Language: Immutable, Effect-safe, Native)" src="docs/assets/alien-lockup-light.svg" width="520">
  </picture>
</p>

# The Alien Stack

**Our mission is to unlock unparalleled performance and efficiency across the software ecosystem while improving verifiability and trust.**

Alien is a pure, native, formally verifiable language across systems, databases, web, mobile, games, browser, ML, analytics, and operating systems.
Its simple syntax lets AI agents write succinct, fast-compiling code without sacrificing readability for human reviewers, who can render Alien's syntax in [`10 syntaxes`](docs/rendered/README.md) (including Python, JavaScript, TypeScript, Rust, and Go) or edit Alien code directly in intuitive [`Alien-H`](docs/language-guide.md#optional-surface-syntax-alien-h-al-and-aln) syntax. 
Alien's immutable defaults make it amenable for formal verification by pairing compiler-extracted [Lean 4](https://lean-lang.org/) contracts directly from pure Alien code with hand-written Lean 4 abstract protocol and state-machine models.
> Learn **[Why Formal Verification?](docs/verification-and-security.md#why-formal-verification-and-why-lean-4)** and inspect **[real bugs caught in this repo](docs/verification-and-security.md#empirical-proof-real-bugs-caught-by-verification)**.

For updates, follow [@yarivs](https://x.com/yarivs) and see the [daily changelog](docs/CHANGELOG.md).

### The 9 Pillars at a Glance

Explore the Alien Stack at a glance: click any pillar icon or link below to jump straight to its code sample, benchmarks, and docs.

<!-- README-ICON-TABLE:START -->
<table>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#1-language"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-logo-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-logo.svg"><img src="docs/assets/alien-logo.svg" alt="1. Language" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#1-language">1. Language</a></strong> (<a href="docs/language-intro.md">Intro</a> · <a href="docs/language-guide.md">Guide</a> · <a href="docs/why-alien-is-fast.md">Why It's Fast</a> · <a href="https://alienlang.github.io/alien/playground/">Live Playground</a>)<br>
      • A pure, zero-libc native language for fast, formally verified code across 12 canonical targets.<br>
      • <strong>58.2 ms</strong> <code>-O1</code> / <strong>157.4 ms</strong> <code>-O2</code> compiles (<strong>1.37x</strong> Go, <strong>18.5x</strong> C <code>-O2</code>, <strong>45.1x</strong> Rust), <strong>1.74x</strong> Clang / <strong>1.66x</strong> GCC on 14/14 AWFY, <strong>2.51x-4.44x</strong> stdlib vs C/Rust/OpenSSL/Go, <strong>0</strong> static hazards (<strong>5.1x</strong> less Lean LOC).
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#2-machine-learning-alien-ml"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-ml-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-ml-icon.svg"><img src="docs/assets/alien-ml-icon.svg" alt="2. Machine Learning (Alien-ML)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#2-machine-learning-alien-ml">2. Machine Learning (Alien-ML)</a></strong> (<a href="docs/ml.md">Guide</a> · <a href="docs/ml-serve.md">AlienServe</a> · <a href="docs/ml-embed.md">AlienEmbed</a> · <a href="docs/ml-fsm.md">AlienFSM</a> · <a href="docs/ml-vlm.md">AlienVLM</a> · <a href="docs/ml-diffusion.md">AlienDiffusion</a> · <a href="docs/designs/ml/alien-moe-design.md">AlienMoE</a> · <a href="docs/ml-recsys.md">RecSys</a> · <a href="https://alienlang.github.io/alien/playground/">Live Playground</a>)<br>
      • A unified ML stack with pure autodiff, direct PTX GPU kernels, and LLM serving.<br>
      • Up to <strong>4.32x</strong> PyTorch on A100 Llama-3 (60 wins, 0 ties, 0 losses), <strong>1.54x</strong> 8xA100 70B TP8, <strong>4.52x-6.03x</strong> faster live 70B cold start vs vLLM/SGLang, <strong>1,167</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#3-mobile-alientouch"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-touch-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-touch-icon.svg"><img src="docs/assets/alien-touch-icon.svg" alt="3. Mobile (AlienTouch)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#3-mobile-alientouch">3. Mobile (AlienTouch)</a></strong> (<a href="docs/touch.md">Guide</a> · <a href="docs/touch-kit.md">Touch Kit</a> · <a href="docs/media.md">Media</a> · <a href="https://alienlang.github.io/alien/alienpic/">AlienPic Demo</a> · <a href="https://alienlang.github.io/alien/media/">Media Studio</a> · <a href="https://alienlang.github.io/alien/touch/">Wasm Demo</a> · <a href="docs/assets/touch-iteration-combined.gif">Touch GIF</a> · <a href="docs/assets/touch-kit-showcase.gif">Touch Kit GIF</a> · <a href="docs/assets/alien-media-showcase.gif">Media GIF</a>)<br>
      • A cross-platform native UI engine for 120 Hz iOS, Android, and Web apps.<br>
      • <strong>0.024 ms</strong> iOS / <strong>0.28 ms</strong> Android frames (343x/30x under 120 Hz), <strong>266x-4,613x</strong> faster live edits, <strong>475</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#4-games-aliengames"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-games-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-games-icon.svg"><img src="docs/assets/alien-games-icon.svg" alt="4. Games (AlienGames)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#4-games-aliengames">4. Games (AlienGames)</a></strong> (<a href="docs/games.md">Guide</a> · <a href="https://alienlang.github.io/alien/games/">Live Arcade</a> · <a href="docs/assets/alien-games-showcase.gif">Live GIF</a>)<br>
      • A pure, deterministic 2D &amp; 3D Wasm32 &amp; mobile game SDK with sub-frame live coding.<br>
      • <strong>1.29x</strong> JS / <strong>1.55x</strong> Go Wasm on 6.5k-entity sims (<strong>1.09x</strong> Bun &amp; <strong>1.34x</strong> Node on 200-circle), <strong>26.6x</strong> smaller Wasm than Go, <strong>1.57 ms</strong> live hot-reload, <strong>140</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#5-web-alienweb"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-web-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-web-icon.svg"><img src="docs/assets/alien-web-icon.svg" alt="5. Web (AlienWeb)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#5-web-alienweb">5. Web (AlienWeb)</a></strong> (<a href="docs/web.md">Web</a> · <a href="docs/mvc.md">MVC</a> · <a href="https://alienlang.github.io/alien/playground/">Live Playground</a>)<br>
      • A zero-C, green-actor web stack and compile-time full-stack MVC framework.<br>
      • <strong>45.8k / 42.2k req/s</strong> Raw AlienWeb / AlienMVC full-stack SSR (10.6x / 9.8x Go, 1.71x / 1.58x Bun), <strong>1.44x-6.26x</strong> TechEmpower vs Bun/Go, <strong>472.1k RPC/s</strong> (1.13x C), <strong>925</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#6-database-aliendb"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-db-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-db-icon.svg"><img src="docs/assets/alien-db-icon.svg" alt="6. Database (AlienDB)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#6-database-aliendb">6. Database (AlienDB)</a></strong> (<a href="docs/db.md">Guide</a> · <a href="docs/db-mobile.md">Mobile</a> · <a href="https://alienlang.github.io/alien/playground/">Live Playground</a> · <a href="docs/assets/alien-db-mobile-showcase.gif">Mobile GIF</a>)<br>
      • An embedded-to-distributed AlienQL database scaling from mobile apps to Raft clusters.<br>
      • <strong>14,323 TPS</strong> durable TPCB (1.6x-1.7x Postgres), <strong>32.6 KiB</strong> lite Wasm (10.08x smaller than sql.js), <strong>1.62x</strong> LMDB 10M mmap load, <strong>434</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#7-data-warehouse-aliendw"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-warehouse-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-warehouse-icon.svg"><img src="docs/assets/alien-warehouse-icon.svg" alt="7. Data Warehouse (AlienDW)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#7-data-warehouse-aliendw">7. Data Warehouse (AlienDW)</a></strong> (<a href="docs/dw.md">Guide</a> · <a href="docs/designs/ml/alien-dw-gpu-design.md">AlienDW-GPU</a> · <a href="https://alienlang.github.io/alien/playground/">Live Playground</a>)<br>
      • A columnar lakehouse and GPU OLAP engine with zero-C Parquet and edge Wasm.<br>
      • 22-query TPC-H in <strong>331.1 ms</strong> (<strong>2.46x</strong> DuckDB 2.0.1), ClickBench 1M in <strong>4.66 ms</strong> (<strong>11.6x</strong> DuckDB), <strong>10B-row</strong> 8xA100 GPU in 1.98 s, <strong>11.3x</strong> H100 FAISS, <strong>150</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#8-operating-system-alienos"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-os-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-os-icon.svg"><img src="docs/assets/alien-os-icon.svg" alt="8. Operating System (AlienOS)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#8-operating-system-alienos">8. Operating System (AlienOS)</a></strong> (<a href="docs/os-desktop.md">Desktop Guide</a> · <a href="docs/os-wireless.md">Wireless Guide</a> · <a href="docs/os.md">API</a> · <a href="docs/os-formal.md">Formal</a> · <a href="https://alienlang.github.io/alien/desktop/">Live Desktop Demo</a> · <a href="https://alienlang.github.io/alien/os/">Live Microkernel</a> · <a href="docs/assets/alien-os-metal-boot-showcase.gif">Metal Boot GIF</a> · <a href="docs/assets/alien-os-desktop-showcase.gif">Desktop GIF</a>)<br>
      • A three-layer capability OS spanning microkernels, mobile, and desktop, built for speed and formal security.<br>
      • <strong>1,000</strong> KVM domains in 23.7 ms (6.18x Linux), <strong>10.1x</strong> faster IPC than Linux, <strong>1.21x</strong> C11 NVMe HAL leaf, <strong>3,512</strong> public Lean proofs.
    </td>
  </tr>
  <tr>
    <td align="center" valign="middle" width="64">
      <a href="#9-browser-alienbrowser"><picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-browser-icon-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-browser-icon.svg"><img src="docs/assets/alien-browser-icon.svg" alt="9. Browser (AlienBrowser)" width="48" height="48"></picture></a>
    </td>
    <td valign="middle">
      <strong><a href="#9-browser-alienbrowser">9. Browser (AlienBrowser)</a></strong> (<a href="docs/browser.md">Guide</a> · <a href="https://alienlang.github.io/alien/browser/">Live Wasm Demo</a> · <a href="docs/assets/alien-browser-showcase.gif">Live GIF</a>)<br>
      • A pure-Alien, capability-isolated web and AML browser built for speed and formal security.<br>
      • <strong>98 us</strong> 720p render (2.27x C11, 16.6x V8), <strong>21.1x-23.2x</strong> faster cold TTFR than Apple WebKit on M4 Pro (<strong>0.37-0.93 ms</strong> on Galaxy S23), <strong>308.3 KiB</strong> cold Wasm32, <strong>850</strong> public Lean proofs.
    </td>
  </tr>
</table>
<!-- README-ICON-TABLE:END -->


---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-lang-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-lang-banner-light.svg">
    <img src="docs/assets/alien-lang-banner-light.svg" alt="Alien Language: Pure, Native, Self-Hosted and Verifiable" width="440">
  </picture>
</p>

## 1. Language

Alien is a pure, zero-libc native language compiling S-expression ASTs through **AIR** to **[12 targets](docs/multi-target.md#1-supported-targets--default-static-invariant)** (10 hosted Linux/macOS/iOS/Android/Windows/`wasm32` + 2 freestanding bare-metal `x86-64-none`/`aarch64-none`).
Green actors, gradual-to-strict types, machine-checked proofs, and 10-syntax rendering come built in.

- **Fast Compilation & Native Speed:**
  - **Cold compile speed:**
    - `-O1` (**58.2 ms**, **#1**):
      - **1.37x** faster than Go (`80.0 ms`)
      - **3.59x** faster than C `-O0` (`209.0 ms`)
      - **18.5x** faster than C `-O2` (`1,080.2 ms`)
      - **45.1x** faster than Rust `-O` (`2,626.4 ms`)
    - `-O2` (**157.4 ms**):
      - **6.86x** faster than C `-O2`
      - **16.7x** faster than Rust `-O`
  - **Lowest median across all 4 [Mini-Alien](docs/benchmarks.md#3-runtime-comparison) steady-state runtime workloads (`parse-audit` `1.03x` vs Go, below the `1.05x` clear-win threshold; `>= 1.24x` on the other 3):**
    - Steady-state runtime (native):
      - **1.17x-1.64x** faster than C `-O2`
      - **2.20x-3.36x** faster than Rust `-O`
      - **1.03x-2.79x** faster than Go
    - Steady-state runtime (managed/dynamic):
      - **1.81x-9.25x** faster than Node.js
      - **7.37x-17.4x** faster than Erlang
      - **14.4x-35.2x** faster than CPython 3.14
    - `live-codegen` JIT: **45.0 ms** (**1.24x** Node V8; 1-shot `--jit-aln` **57.3 ms**)
  - **[Are We Fast Yet](bench/awfy/README.md) ([`fairness_results.json`](bench/awfy/fairness_results.json)):**
    - 14/14 C matrix (**13/14 `#1`**, **11/11** classic, `Havlak` sole `Active WIP`):
      - **1.74x** faster than Clang `-O3` (**1.98x** on the 11 classic benchmarks)
      - **1.66x** faster than GCC `-O3` (**1.88x** on the 11 classic benchmarks)
    - vs [Rattle](bench/rattle/README.md): **1.60x** faster (`11/14 #1`, `3` Active WIP)
    - 11-workload multi-language matrix:
      - **1.46x** faster than C
      - **1.53x** faster than C++
      - **1.86x** faster than Rust
      - **2.21x** faster than Go
      - **2.54x** faster than OCaml
      - **3.11x** faster than V8
      - **3.39x** faster than Bun
- **Zero Syntax Overhead & Compact Token Cost:**
  - **1.4x-1.7x fewer LLM tokens** (**13.0k** vs 18.3k-22.5k) than Go, Rust, and C (within **1.05x** of Python's `12.3k`)
  - **2.0x-2.5x fewer LOC** than Go, Rust, and C
- **Lock-Free Parallelism & Green Actors (`--acr` · [ACR](docs/acr.md) · [Concurrency](bench/acr/conc_bench/README.md) · [Protocols](bench/acr/proto_bench/README.md)):**
  - **519.4k req/s** HTTP/1.1 keep-alive in a shared 16-CPU benchmark (**#1**, narrow `+2.7%` median lead on `http_ka_varied`, **9/9 #1** `proto_bench`):
    - **1.17x** faster than C `epoll` (`442.8k`)
    - **1.30x** faster than Rust `std` (`400.7k`)
    - **2.97x** faster than Go (`174.7k`)
  - **0.64 KiB/actor** at 50k concurrent actors (**4.38x** less peak RAM than Go)
  - **38.48 ms** 50k-actor fan-out (**2.77x** faster than Go)
- **Compact Standalone Native Binaries:**
  - Emits **303.6-312.3 KB** static zero-libc ELF64 executables with no VM or runtime dependencies ([binary footprint](docs/benchmarks.md#72-code--compiled-binary-footprint)).
  - **Freestanding & 1-page 64 KiB MCU Wasm32 ([`bench/embedded/`](bench/embedded/README.md) | [`multi-target.md`](docs/multi-target.md)):**
    - Native freestanding x86-64 (`4/4 #1`): **1.02x-1.15x** faster than Clang 23.1
    - Native freestanding x86-64 (`4/4 #1`): **1.08x-1.38x** faster than Rust `no_std`
    - Wasm32 V8 (`3/4 #1`): **1.04x-1.31x** faster than Clang `-O3` (`0.965x` measured 61-bit/ABI ceiling on `power_duty_admit`)
    - MCU `.wasm` module footprint: **1.0-2.3 KB** raw (**612-1,054 B** gz9)
  - **18.6x** smaller than Go (`5.65 MB`)
  - **35.5x** smaller than Rust (`10.78 MB`), second only to dynamic C (`68.9 KB`)
- **Machine-Checked Safety & Self-Hosting:**
  - **0** static verification hazards (vs **146** Rust, **342** Go, **968** C11; [bugs caught](docs/verification-and-security.md#empirical-proof-real-bugs-caught-by-verification)):
    - **5.1x** fewer handwritten Lean 4 proof lines than C11
    - **53x** fewer manual hypotheses than C11
  - **261-module** compiler (**241** core + **20** ACR) targeting **[12 platforms](docs/multi-target.md#1-supported-targets--default-static-invariant)** at a [Stage-2 == Stage-3 fixed point](docs/language-intro.md#quickstart) (compiles itself twice into byte-identical binaries).
- **Fast, Zero-Dependency Standard Library ([`lib/`](lib/README.md), 2,020 core modules across 38 core benchmark suites; 112 specialized scientific/engineering suites in [`alienlang/alien-sci`](https://github.com/alienlang/alien-sci)):**
  - **Overall core stdlib ([`stdlib_summary.json`](bench/stdlib_summary.json), `34/34` native suites `#1`):**
    - **1.99x** faster equal-suite geomean than the fastest native rival (`min(C, Rust, Go)`)
    - **2.04x** faster than C `-O3`
    - **2.12x** faster than Rust `-O`
    - **3.81x** faster than Go
    - **11.03x** faster than Node V8
    - **19.7x** faster than Python / NumPy / SciPy
  - **Cryptography ([Guide](docs/cryptography.md) | [Benchmarks](bench/crypto/README.md)):** Constant-time PQC, ECC, AEAD, hashing, RSA/ModExp, and TLS 1.3/QUIC with `SecretSlot` slabs (*not externally audited or FIPS 140-3 validated*, [Audit Scope](docs/designs/crypto/crypto-audit-scope.md)):
    - **1.56x** geomean faster than OpenSSL `3.5.9`
    - **2.00x** geomean faster than Go `1.27`
    - **1,446** public Lean 4 proofs
  - **Media & Image Codecs ([Guide](docs/media.md) | [Live Studio](https://alienlang.github.io/alien/media/)):** Pure PNG, WebP, 48 MP JPEG, GIF, BMP, EXIF, and 1080p camera stages:
    - **`28/28 #1`** sweep at **1.23x-1.88x** faster than `libjpeg-turbo`, `libwebp`, `Wuffs`, `libpng`, and `libyuv`
    - **192.8 KiB** gz Wasm32 footprint
    - **128** public Lean 4 proofs
  - **Real-Time Audio DSP ([Guide](docs/audio-dsp.md) | [Live Studio](https://alienlang.github.io/alien/audio/)):** Zero-alloc AVX2/NEON/Wasm32 SIMD128 synths, FX, RNNoise, voice AEC3, and Opus (**248** Lean 4 proofs):
    - **1.73x** faster than `JUCE 8.0.6`
    - **2.2x-5.0x** faster than `libopus`
    - **8.6x** faster than `WebRTC` AEC3
  - **Text, Codecs, Search & Wasm ([`bench/xlang/`](bench/xlang/README.md) | [`bench/search/`](bench/search/README.md) | [`bench/wasm/`](bench/wasm/README.md)):**
    - Unicode 16.0: **2.35x** faster than C `libicu`
    - Structured & compression codecs (JSON, YAML, TOML, XML, CSV, Regex, Protobuf, CBOR, DEFLATE, Bzip2, XZ): faster than C `-O3` and Go
    - Parquet: **1.5x-2.2x** faster than `PyArrow`
    - Archives: **1.9x-3.6x** faster than `libarchive`
    - BM25 & HNSW search: **151x** faster than SQLite3 FTS5 (**1.6x-2.4x** faster than C/Rust)
    - Pure-Alien Wasm execution: **1.3x-60x** faster than Node V8 JIT
  - **OpenTelemetry & Compiler Diagnostics ([OTel Guide](docs/otel.md) | [`--opt-notes`](docs/designs/compiler/alien-opt-notes-design.md)):**
    - Compile-time erasable `!trace` OTLP v1.3.2 SDK: **0 B** disabled overhead, **214** public Lean 4 proofs
    - `#1` vs C++ and Go on disabled path, spans, ring, OTLP/Protobuf, and HTTP/1.1 (`W4` W3C parse `Active WIP`)
    - **3.1x** less actor RAM than Go
    - `--opt-notes` / `--fail-on-opt-fallback` bailout diagnostics (**0 B** binary overhead)
  - **Scientific Computing, Solvers & Networking ([`lib/`](lib/README.md) | [`bench/`](bench/) | [`alienlang/alien-sci`](https://github.com/alienlang/alien-sci)):** Core numerical, solver, and protocol packages (`FFT/linalg`, `autodiff`, `DSP`, `vision`, `stats`, `Datalog`, `DNS/HTTP/2/Raft/CRDTs`), plus `112` specialized scientific and engineering suites in the sibling [`alienlang/alien-sci`](https://github.com/alienlang/alien-sci) repository:
    - Leads C, Rust, and Go across suites, plus NumPy/OpenBLAS on FFT/Cholesky/LU
    - **1.1x-3.7x** faster than SciPy PocketFFT on DSP
    - **1,722** public ACR/protocol Lean 4 proofs
<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/lang-compile-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/lang-compile-light.svg"><img src="docs/assets/bench/lang-compile-light.svg" alt="Compile Time (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/lang-parse-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/lang-parse-light.svg"><img src="docs/assets/bench/lang-parse-light.svg" alt="Runtime: parse-audit (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/conc-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/conc-2-light.svg"><img src="docs/assets/bench/conc-2-light.svg" alt="Concurrency: HTTP/1.1 Keep-Alive (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/lang-stdlib-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/lang-stdlib-light.svg"><img src="docs/assets/bench/lang-stdlib-light.svg" alt="Stdlib Suites vs. Competition (Equal-Suite Geometric Mean)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/lang-verif-lean-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/lang-verif-lean-light.svg"><img src="docs/assets/bench/lang-verif-lean-light.svg" alt="Lean 4 Proof Effort: Alien vs. C11 Machine Model" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/lang-verif-hazards-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/lang-verif-hazards-light.svg"><img src="docs/assets/bench/lang-verif-hazards-light.svg" alt="Static Verification Hazards Across 7 Languages" width="390"></picture>
</p>

<details>
<summary>Aggregated core stdlib methodology &amp; competitor breakdown (38 core suites)</summary>

- **Methodology ([`bench/stdlib_summary.json`](bench/stdlib_summary.json)):** Equal-suite geometric mean of `rival_time / alien_time` across all **38** checked-in non-pillar core `bench/*/results.json` stdlib suites (`1.00x` = parity; higher = Alien faster; zero suites cherry-picked, zero outliers removed; `112` specialized scientific and engineering suites live in [`alienlang/alien-sci`](https://github.com/alienlang/alien-sci)), plus exact geometric means of dedicated production C/C++ library suites.
- **Language baselines (suite geomean | median | workload IQR | faster count):**
  - **Fastest native rival per workload (`min(C, Rust, Go)`):** **1.99x** (`1.68x` med, IQR `1.22x-2.75x`, faster on `153` of `161` workloads across `34` suites; `34` of `34` suite geomeans)
  - **C (`-O3`):** **2.04x** (`1.68x` med, IQR `1.20x-2.76x`, `34` suites / `149` workloads)
  - **Rust (`-O`):** **2.12x** (`2.02x` med, IQR `1.44x-3.13x`, `20` suites / `87` workloads)
  - **Go (`1.27`):** **3.81x** (`3.60x` med, IQR `2.18x-5.91x`, `32` suites / `140` workloads)
  - **Node.js (`V8`):** **11.03x** (`10.48x` med, IQR `5.11x-19.80x`, `30` suites / `126` workloads)
  - **Python / NumPy / SciPy:** **19.7x** (`18.5x` med, `35` suites / `159` workloads)
- **Named production library baselines:**
  - **OpenSSL `3.5.9`** (Crypto, PQC, TLS 1.3 & QUIC, `27` workloads): **1.56x** geomean
  - **Image codecs (`23` rows, `23/23 #1`):** **1.42x** geomean vs fastest rival:
    - **1.88x** faster than `libpng 1.6`
    - **1.45x** faster than `libwebp 1.6`
    - **1.43x** faster than `Wuffs`
    - **1.23x** faster than `libjpeg-turbo 3.1` AVX2
  - **`libyuv`** (`5` camera stages, `5/5 #1`): **1.24x** geomean
  - **Audio DSP libraries:**
    - **`JUCE 8.0.6`** (Apple M4 Pro, `4` graphs): **1.73x** geomean
    - **`WebRTC 1.3` AEC3:** **8.58x** faster
    - **`libopus 1.5.2`:** **2.18x-5.00x** faster
    - **`xiph/rnnoise`:** **1.05x-3.75x** faster
  - **C `libicu`** (Unicode 16.0, `6` ops): **2.35x** geomean
  - **`PyArrow`** (8c Parquet): **1.50x-2.23x** faster
  - **`SQLite3 FTS5`** (BM25 query): **151x** faster
  - **`libarchive`:** **1.89x** faster TAR, **3.62x** faster ZIP

</details>

> **Macros:** Compile times are measured post-expansion (cached by content hash), so benchmarks never reward hand-unrolled code; no Mini-Alien baseline defines custom macros.

<details>
<summary>Full 7-language headline breakdown</summary>

<!-- BENCH:HEADLINE_TABLE:START -->
- **Cold Compile:** **Alien -O1 / -O2 58.2 / 157.4 ms**
  - C -O0 / -O2: 209.0 / 1,080.2 ms
  - Rust -O0 / -O: 586.9 / 2,626.4 ms
  - Go (go1.27.3): 80.0 ms
  - Erlang (BEAM OTP 26): 1,009.6 ms
- **Runtime: parse-audit (4.97M nodes):** **Alien -O1 / -O2 623.2 / 346.2 ms**
  - C: 895.5 / 405.4 ms
  - Rust: 3,482.4 / 856.5 ms
  - Go: 355.0 ms
  - Node.js (v24): 628.2 ms
  - Erlang: 2,552.1 ms
  - Python (CPython 3.14): 4,998.8 ms
- **Runtime: eval-symbolic (50k TCO + HAMT):** **Alien -O1 / -O2 12.1 / 10.7 ms**
  - C: 40.2 / 17.5 ms
  - Rust: 86.8 / 23.5 ms
  - Go: 29.8 ms
  - Node.js: 98.5 ms
  - Erlang: 185.3 ms
  - Python: 374.8 ms
- **Runtime: parallel-batch (72 files, 6.13M nodes):** **Alien -O1 / -O2 59.9 / 49.4 ms**
  - C: 222.9 / 76.0 ms
  - Rust: 603.4 / 166.0 ms
  - Go: 93.3 ms
  - Node.js: 266.1 ms
  - Erlang: 481.3 ms
  - Python: 1,213.1 ms
- **Runtime: live-codegen (20 fns x 50k)<sup>1</sup>:** **Alien 45.0 ms** *(1-shot 57.3 ms)*
  - C: 873.0 / 872.8 ms
  - Rust: 2,977.3 / 2,975.2 ms
  - Go: 7,934.1 ms
  - Node.js: 55.8 ms
  - Erlang: 321.0 ms
  - Python: 162.8 ms
- **Lean 4 Verify (7 thms / hyps / hazards):** **Alien 103 LOC / 1 / 0**
  - C: 524 LOC / 53 / 968
  - Rust: manual / 146
  - Go: no verifier / 342
  - Node.js: no verifier / 526
  - Erlang: no verifier / 2
  - Python: no verifier / 106
- **Code Tokens / LOC / Binary:** **Alien 13.0k tok / 1,254 LOC / 304-312 KB static ELF64** *(compact native vs Go/Rust; 2nd only to C+libc)*
  - C: 22.5k tok / 2,558 LOC / 69 KB (dynamic libc)
  - Rust: 22.1k tok / 2,327 LOC / 10.78 MB
  - Go: 18.3k tok / 2,969 LOC / 5.65 MB
  - Node.js: 17.5k tok / 1,754 LOC
  - Erlang: 15.5k tok / 1,498 LOC / 38 KB (.beam + BEAM VM)
  - Python: 12.3k tok / 1,356 LOC
<!-- BENCH:HEADLINE_TABLE:END -->

<sup>1</sup> *`live-codegen` measures dynamic-codegen latency rather than AOT compiler throughput: Alien uses its W^X JIT, Erlang `compile:forms`, Node `new Function`, Python `exec`, and C/Rust/Go fork external compilers.*

</details>

**Start here:** **[Beginner Tutorial](docs/tutorial.md)** (7 runnable lessons with rendered views in 10 syntaxes (starting with Alien-H)) | **[Language Intro](docs/language-intro.md)** (architecture, execution/checking continuum, and Quickstart).

**Alien** (verified with `build/alien --verify-native --caps none`):

```lisp
(data (Option a)
  (None)
  (Some (val a)))

;; Extracts a positive payload, falling back to a non-negative default.
(def unwrap-positive ((opt (Option i64)) (fallback i64 (>= fallback 0))) -> (i64 (>= result 0))
  (match opt
    (None fallback)
    ((Some v) :when (> v 0) v)
    ((Some _) fallback)))

;; Debits an account without ever going negative or exceeding the starting balance.
(def debit-safe ((balance i64 (>= balance 0)) (spend i64 (>= spend 0)))
    -> (i64 (and (>= result 0) (<= result balance)))
  (if (> spend balance) 0 (- balance spend)))
```

**Rendered TypeScript** (live output of `build/alien-render --lang ts`):

```ts
// [Alien pure view (ts) | 2 fns, 1 structs | 0 effectful]
// integer model: every Alien integer is a BigInt (123n; exact, arbitrary precision); f64 values are Numbers;
// mixing the two throws TypeError as in Alien. String(x) prints an integer without the n suffix.

export type Option<A> = { tag: "None" } | { tag: "Some"; val: A };
export function None<A>(): Option<A> { return { tag: "None" }; }
export function Some<A>(val: A): Option<A> { return { tag: "Some", val }; }

/** Extracts a positive payload, falling back to a non-negative default. */
/** @requires (fallback >= 0n) @ensures (result >= 0n) */
export function unwrapPositive(opt: Option<bigint>, fallback: bigint): bigint {
  const __xar_m = opt;
  if ((__xar_m !== null && typeof __xar_m === "object" && __xar_m.tag === "None")) {
    return fallback;
  }
  if ((__xar_m !== null && typeof __xar_m === "object" && __xar_m.tag === "Some")) {
    const v = __xar_m.val;
    if ((v > 0n)) {
      return v;
    }
  }
  if ((__xar_m !== null && typeof __xar_m === "object" && __xar_m.tag === "Some")) {
    return fallback;
  }
  return null;
}

/** Debits an account without ever going negative or exceeding the starting balance. */
/** @requires (balance >= 0n) @requires (spend >= 0n) @ensures ((result >= 0n) && (result <= balance)) */
export function debitSafe(balance: bigint, spend: bigint): bigint {
  if ((spend > balance)) {
    return 0n;
  } else {
    return (balance - spend);
  }
}
```

**Deep links:** [Language Intro](docs/language-intro.md) · [Language Guide](docs/language-guide.md) · [Why Alien Is Fast](docs/why-alien-is-fast.md) · [12 Targets & FFI](docs/multi-target.md#1-supported-targets--default-static-invariant) · [Concurrency & ACR](docs/concurrency-guide.md) ·
[Cryptography & Benchmarks](docs/cryptography.md) · [Why Verification & Caught Bugs](docs/verification-and-security.md#empirical-proof-real-bugs-caught-by-verification) · [All Benchmarks](docs/benchmarks.md) · [Compiler Internals](docs/internals.md)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-ml-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-ml-banner-light.svg">
    <img src="docs/assets/alien-ml-banner-light.svg" alt="Alien-ML: Pure Autodiff, Direct PTX GPU and LLM Serving" width="440">
  </picture>
</p>

## 2. Machine Learning (Alien-ML)

**Alien-ML ([`lib/ml/`](lib/ml/), 355 modules; [`ext/ml/`](ext/ml/))** unifies pure models, higher-order autodiff, direct PTX 7.x GPU kernels (zero LLVM/CUDA SDK), Metal/Vulkan compute, distributed training, and LLM serving with zero core bloat.

- **LLM Serving ([Full ML Benchmarks](docs/benchmarks.md#5-alien-ml-benchmarks-vs-pytorch--quantized-inference) | [ML Guide](docs/ml.md)):**
  - **Single-GPU A100:**
    - Llama-3 vs PyTorch `gpt-fast` (`60/60`): **1.1x-4.3x** faster
    - Geomean across JAX, ONNX Runtime, `llama.cpp`, and vLLM ([OSS results](bench/ml/results_a100_oss_frameworks.json)): **1.2x-2.1x** faster
    - `Gemma-4-31B` NVFP4 ([results](bench/ml/results_msl_gemma4_31b_nvfp4_oss.json)): **1.69x** faster (`1.95x` less VRAM)
    - `GPT-OSS-120B` MXFP4 ([results](bench/ml/results_msl_gpt_oss_120b_mxfp4_oss.json)): **2.06x** faster
  - **Multi-GPU (2xH100, 4x/8xA100, 4xB300 Blackwell):**
    - `2xH100` 70B TP2 ([results](bench/ml/results_msl_2xh100_sm90a_oss.json)): **1.15x-1.29x** faster
    - `4xB300` TP4 70B/405B ([results](bench/ml/results_msl_4xgb300_blackwell_oss.json)): **1.37x-2.04x** faster
    - `8xA100` 70B TP8 ([results](bench/ml/results_8gpu_70b_oss.json)): **1.54x** faster
    - `4xA100` live HTTP/SSE vs vLLM & SGLang ([70B](bench/ml/results_msl_4gpu_live_serving_oss.json) | [235B MoE](bench/ml/results_msl_4gpu_235b_live_serving_oss.json)): **1.14x-1.52x** throughput (**4x-6x** faster cold start)
- **Standalone Zero-Python Engines ([`ext/ml/`](ext/ml/)):**
  - **[`AlienServe`](docs/ml-serve.md) & [`AlienServe-Scale TP=2`](docs/designs/ml/alien-serve-scale-design.md):** Single-binary (`3.5 MiB`) continuous-batching LLM server:
    - Single-GPU A100 (`24/24` workloads): `+1%..+22%` / parity vs vLLM & SGLang
    - Startup & memory: **8x-15x** faster cold start, **4.5x-7x** lower RSS
    - `2xA100` TP=2 zero-NCCL (`7/7` `Qwen3-32B` BF16/AWQ; [`serve_scale`](bench/ml/serve_scale/)): **6x-15x** faster boot
  - **[`AlienEmbed`](docs/ml-embed.md) ([`results`](bench/ml/embed/results.json)):** Zero-KV embedding server:
    - **1.2x-4.9x** QPS vs vLLM
    - **1.4x-7.2x** QPS vs PyTorch (up to **43x** less HBM)
  - **[`AlienFSM`](docs/ml-fsm.md) ([`results`](bench/ml/fsm/results.json)):** Structured-output grammar engine (`0.15-0.22 us` mask fill matching/beating C++20, `xgrammar`, and `llguidance`)
  - **[`AlienVLM`](docs/ml-vlm.md) ([`results`](bench/ml/vlm/results.json)):** `Qwen2.5-VL-7B`/`SigLIP2` multimodal engine:
    - **2.2x** faster TTFT than vLLM
    - **4.6x** faster E2E than PyTorch
  - **[`AlienDiffusion`](docs/ml-diffusion.md) ([`A100`](bench/ml/diffusion/results.json) | [`H100`](bench/ml/diffusion/results_h100.json)):** `DiT-XL/2` & `FLUX.1-lite-8B`:
    - **1.5x-3.7x** faster than PyTorch eager (`6/6` H100 wins vs `torch.compile`)
    - **8.7x** faster cold start
  - **[`AlienMoE`](docs/designs/ml/alien-moe-design.md) ([`A100`](bench/ml/moe/results_a100_alien_moe.json) | [`H100`](bench/ml/moe/results_h100_alien_moe.json)):** Dual-arch MoE grouped-GEMM (**86/86** A100/H100 wins)
  - **On-Device Mobile ML ([`ml_mobile`](docs/designs/ml/alien-ml-mobile-design.md); [M4 Pro VM data](bench/ml_mobile/real_model_m4pro_vm_measurements.json), pending bare-metal qualification):**
    - Stripped runtime: `< 200 KB` native (`149 KB` Wasm32)
    - Up to **1.3x** faster than `llama.cpp`
    - **1.2x-1.6x** faster than `whisper.cpp`
- **GPU Training, RL, RecSys & Tabular ([RecSys Guide](docs/ml-recsys.md) | [88-Chart Scorecard](docs/benchmarks.md#54-nvidia-a100-recsys--16-bit-sequence-op-benchmarks)):**
  - **[`AlienTrain-GPU`](docs/designs/ml/alien-train-gpu-design.md) & Multi-GPU Training** (vs PyTorch `torch.compile` + `torchao`):
    - H100 FP8 ([`H100 FP8`](bench/ml/train/results_h100_fp8.json) | [`H100`](bench/ml/train/results_h100.json) | [`A100`](bench/ml/train/results.json)): **1.09x-1.20x** faster (**18x-188x** faster cold start)
    - `4xB300` DP4/CP4: **1.1x-1.8x** faster
    - `2xH100`/`8xA100` FSDP & Ring Attention ([`results`](bench/ml/results_8gpu_train_oss.json)): **1.1x-2.4x** faster
    - `4xA100` 70B GRPO/DPO/real-corpus ([`GRPO`](bench/ml/results_msl_4gpu_70b_grpo_oss.json) | [`convergence`](bench/ml/results_msl_real_weights_convergence_oss.json)): **1.4x-3.2x** faster
  - **RecSys, GBDT & Multimodal:**
    - DLRM/HSTU RecSys pipelines vs PyTorch on A100/H100 ([full-stack](bench/ml/results_a100_recsys_fullstack.json) | [v2](bench/ml/results_a100_recsys_fullstack_v2.json)): **1.4x-5.1x** faster
    - GPU GBDT vs CatBoost/LightGBM/XGBoost ([GBDT](bench/ml/results_a100_gbdt_oblivious.json)):
      - Training: **3x-218x** faster
      - Inference: **12x-74x** faster
    - Multimodal Whisper/Qwen3-VL/Flux vs PyTorch ([multimodal](bench/ml/results_a100_multimodal_oss.json)): **1.1x-22x** faster
    - Pure-Alien `.aln -> PTX` Whisper-large-v3 ASR ([`A100`](bench/ml/audio_gpu/certified_a100_sm80.json) | [`H100`](bench/ml/audio_gpu/certified_h100_sm90a.json)):
      - vs Hugging Face eager: **1.06x-5.70x** faster (`2.35x-5.70x` on A100)
      - vs CTranslate2: **1.48x-2.50x** faster
- **CPU Inference & Training ([Detailed CPU Benchmarks](docs/benchmarks.md#alien-ml-vs-pytorch-2160cpu-cpu-training-fusion--graph-compilation)):**
  - GGUF `Q4_0`/`Q8_0` vs `llama.cpp`:
    - Decode: **1.1x-1.8x** faster (roughly half the RSS on `Q4_0`)
    - Prefill: **1.9x-4.0x** faster
  - Matched Genoa CPU LLM (`120/120` cells): **1.09x-7.98x** faster (`16/16` `Q4_G32` at **1.58x-6.25x**)
  - CPU RecSys (`39/39`), MiniGPT training, GPT-2 decode, and GEMM vs PyTorch oneDNN/`torch.compile`: **1.2x-2.7x** faster
- **Direct Pure-Alien GPU Backends & Formal Safety ([Design](docs/designs/ml/alien-p1b-pure-aln-design.md) · [Verification](docs/ml-internals.md#full-stack-verifiability-and-turnkey-proof-certificates)):**
  - Pure `nn`, higher-order `autograd`, Metal/Vulkan, and **1,400+** zero-spill direct `.aln -> PTX` kernels across `sm_80`/`sm_90a`/`sm_103` (`0` `.cu`/`.cuh` runtime files and `0` frozen PTX manifest headers in `ext/`/`lib/`, enforced by `make check-pure-aln-gpu`, zero `torch.compile` warmup; [`A100`](bench/ml/results_a100_pr1_ops.json) | [`H100`](bench/ml/results_h100_pr1_ops.json) | [`Hopper`](bench/ml/results_hopper_soc_dual_arch_oss.json)).
  - **1,167** public Lean 4 GPU/ML/Serve/FSM/Train/VLM/Diffusion/MoE proofs (`0 sorry`, zero skipped proof steps inside Lean; [`bench/verify/`](bench/verify/)).

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/ml-a100-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/ml-a100-1-light.svg"><img src="docs/assets/bench/ml-a100-1-light.svg" alt="Alien-ML A100-80GB: Decode B=1 (ms/tok)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/ml-a100-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/ml-a100-2-light.svg"><img src="docs/assets/bench/ml-a100-2-light.svg" alt="Alien-ML A100-80GB: Prefill S=512 (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/ml-a100-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/ml-a100-3-light.svg"><img src="docs/assets/bench/ml-a100-3-light.svg" alt="Alien-ML A100-80GB: Batched Decode B=8 (ms/step)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/ml-a100-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/ml-a100-4-light.svg"><img src="docs/assets/bench/ml-a100-4-light.svg" alt="Alien-ML 4xA100: Multi-GPU TP and FSDP Training (ms)" width="390"></picture>
</p>

**Start here:** **[Alien-ML User Guide](docs/ml.md)** · **[AlienServe](docs/ml-serve.md)** · **[AlienEmbed](docs/ml-embed.md)** · **[AlienFSM](docs/ml-fsm.md)** · **[AlienVLM](docs/ml-vlm.md)** · **[AlienDiffusion](docs/ml-diffusion.md)** · **[Alien-ML RecSys Guide](docs/ml-recsys.md)**

**Alien** (pure `--caps none` model block & reverse-mode AD from [`examples/ml/guide/guide_02_autograd.aln`](examples/ml/guide/guide_02_autograd.aln)):

```lisp
(import ml.ops :as F)
(import ml.nn :as nn)
(import ml.autograd :as ag)

;; Pure forward pass: RMSNorm -> SwiGLU -> residual -> MSE loss (immutable PyTrees).
(def block-loss (params x target)
  (let* ((mlp (get params "mlp"))
         (h (nn/rmsnorm-fwd (get params "norm") 1e-5 x))
         (out (F/t-add x (nn/swiglu-fwd (get mlp "w_gate") (get mlp "w_up") (get mlp "w_down") h)))
         (diff (F/t-sub out target)))
    (F/t-mean (F/t-mul diff diff) nil nil)))

;; Pure reverse-mode autodiff over nested PyTrees (zero .grad mutation).
(def loss-and-grads (params x target)
  (ag/value-and-grad (lambda (p) (block-loss p x target)) params))
```

**Rendered Python** (live output of `build/alien-render --lang py`):

```python
# [Alien pure view (python) | 2 fns, 0 structs | 0 effectful]

import ml.ops as f

import ml.nn as nn

import ml.autograd as ag

# Pure forward pass: RMSNorm -> SwiGLU -> residual -> MSE loss (immutable PyTrees).
def block_loss(params, x, target):
    mlp = params.get("mlp")
    h = nn.rmsnorm_fwd(params.get("norm"), 1.0e-5, x)
    out = f.t_add(x, nn.swiglu_fwd(mlp.get("w_gate"), mlp.get("w_up"), mlp.get("w_down"), h))
    diff = f.t_sub(out, target)
    return f.t_mean(f.t_mul(diff, diff), None, None)

# Pure reverse-mode autodiff over nested PyTrees (zero .grad mutation).
def loss_and_grads(params, x, target):
    return ag.value_and_grad((lambda p: block_loss(p, x, target)), params)
```

**Deep links:** [60-Second Quickstart](docs/ml.md#60-second-quickstart) · [PyTorch Developers](docs/ml.md#track-1-for-pytorch-developers) · [GPU Kernel Hackers](docs/ml-internals.md#track-2-for-gpu-kernel-hackers) ·
[Distributed Training](docs/ml.md#track-3-for-distributed-systems-engineers) · [Verification & Caught Bugs](docs/ml-internals.md#full-stack-verifiability-and-turnkey-proof-certificates) ·
[Quantized Inference](docs/ml.md#measured-cpu-benchmarks-amd-epyc-genoa-avx-512f) · [RecSys Guide](docs/ml-recsys.md) · [CPU ANN](docs/designs/ml/ml-ann.md)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-touch-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-touch-banner-light.svg">
    <img src="docs/assets/alien-touch-banner-light.svg" alt="AlienTouch: Native iOS UIKit, Android Views and Web/PWA" width="440">
  </picture>
</p>

## 3. Mobile (AlienTouch)

**AlienTouch ([`lib/touch/`](lib/touch/), [`ext/touch/`](ext/touch/))** is a cross-platform native UI engine compiling one pure, statically checked Alien app to native iOS UIKit, Android Views, and Web/PWA with sub-millisecond 120 Hz frames and instant stateful hot reload.

- **iOS 26 (`AlienPic` 10K-photo app on iPhone 17 Pro, vs Apple SwiftUI):**
  - **119.5 ms** zero-VM AOT cold start (**1.49x** faster than SwiftUI `178.1 ms`)
  - **19.4 MiB** peak RAM (**60.6%** less than SwiftUI `49.2 MiB`)
  - **0.024 ms** gesture p50 (`24.3 us`, `0.24 ms` max, **343x** under the **8.33 ms** 120 Hz budget) with **0.00%** jank (vs `0.83%` SwiftUI)
  - **0.21 ms** 10K scroll frame time (**40x** under the **8.33 ms** 120 Hz budget, `2.72 ms` max, **0.00%** jank)
  - **5.58 ms** live stateful edits (**266x** faster than `1.48 s` warm SwiftUI rebuild + install + launch, preserving zoom and likes)
- **Android 15 (`AlienPic` 10K-photo app on SDK 35, vs Android SDK):**
  - **203 ms** cold start (**3.64x** faster than native Android `738 ms`)
  - **56.1 MiB** peak RAM (**37.9%** less than native Android `90.3 MiB`)
  - **0.28 ms** gesture p50 (**30x** under the **8.33 ms** 120 Hz budget)
  - **0.45 ms** 10K scroll frame time (**18.5x** under the **8.33 ms** 120 Hz budget)
  - **1.3 ms** live stateful edits (**4,613x** faster than Android SDK at `5.91 s`, preserving zoom and likes)
  - **89.8 KB** zero-VM ARM64 native core (`171.3 KB` with all `AlienPic` AOT code)
- **Scale, tooling & formal safety:**
  - **64.80 KiB** (`66,357 B` gz9) cold Web/PWA UI shell (`30.23 KiB` AOT-only core, zero JS framework or bridge)
  - **0.46 ms** incremental edits even at **25,000 LOC** (**186.5x** faster than cold) with automatic state migration
  - One pure `--strict-types --caps none` codebase across iOS UIKit, Android Views, and Web/PWA (`wasm32`)
  - Built-in 120 Hz animations, flexbox/RTL, 10K `LazyList`, gestures, embedded `AlienDB Mobile` search/sync, and live DevTools with deterministic gesture replay
  - Opt-in on-device LLM (`ml_mobile`), vector search (`db_mobile`), and real-time audio DSP (`audio_rt`) with **0 B** core UI bloat
  - Pure zero-dependency Mobile Media codecs & 3D LUT camera pipeline ([Mobile Media Guide](docs/media.md) · [Live Media Studio](https://alienlang.github.io/alien/media/)) backed by **128** public (**234** total) machine-checked Lean 4 proofs
  - Standalone zero-Alien-runtime **Swift 6 + SwiftUI** (`--target swiftui`) and **Kotlin + Jetpack Compose Material 3** (`--target compose`) source codegen & atomic eject backends (`0 B` core bloat, byte-exact 4-engine `ATOB v2` parity; [Native Codegen Guide](docs/designs/touch/touch-native-codegen.md))
  - [Clean AOT benchmarks](bench/touch/README.md) report object emission separately from executable and APK builds, alongside stripped sizes without demo assets.
    - **AlienPic iOS:**
      - Relocatable ARM64 object emission: **6.26 ms**
      - Emit + link against prebuilt UIKit engine: **109.8 ms** p50
      - Stripped executable: **409.6 KiB**
    - **PulseFeed iOS:**
      - Linked build: **108.7 ms** vs **747.7 ms** handwritten SwiftUI `-Osize`
      - Stripped executable: **3.19x** raw (**9.95x `.text`**, **6.13x** gzip-9; iOS size reduction is `Active WIP (optimization in progress)`)
    - **PulseFeed Android (SDK 35 Compose R8):**
      - APK size: **754.2 KiB** (`772,299 B`)
      - `#1` `classes.dex`: `1,255,764 B` (**-6,616 B** / **0.995x** vs Material3 Compose)
      - `dex_gz9`: `608,131 B` (**-3,295 B** vs Material3, **-49 B** vs guarded `BasicText`)
  - **AlienTouch Kit ([`lib/touch_kit/`](lib/touch_kit/) | [`ext/touch_kit/`](ext/touch_kit/) | [Bench JSON](bench/touch/results_touch_kit.json) | [Touch Kit Guide](docs/touch-kit.md) | [Design](docs/designs/touch/alien-touch-kit-design.md)):** Strictly opt-in UI and App Services layer (**0 B** core bloat):
    - `.aot.wasm` theme-only: **3,233 B** raw (**1,771 B** gz9)
    - `.aot.wasm` nav + forms + list: **8,654 B** raw (**4,015 B** gz9)
    - `.aot.wasm` full 8-fragment showcase: **49,092 B** raw (**17,957 B** gz9)
    - `AMDP v1` live hot-reload: **0.130 ms** compiler delta (`337 B` patch) + **1.280 ms** host apply & commit
    - **22** compiler-extracted Lean 4 proofs certifying all 256 sRGB WCAG LUT entries (`< 4 Q8` contrast error)
  - **532** public Lean 4 UI proofs (`0 sorry`, zero skipped proof steps inside Lean: **57** compiler-extracted from `.aln` [**35** Touch + **22** Touch Kit] + **475** hand-written core/host abstract models, verified via `make verify-touch`; [Quickstart](docs/touch-quickstart.md) · [Widget Gallery & API Guide](docs/touch.md#dual-platform-widget-gallery-real-ios-262--android-15-captures) · [Touch Kit](docs/touch-kit.md) · [Direct ARM64 AOT](docs/designs/touch/touch-wave3.md))

![AlienPic vs Native iOS & Android: Combined 1:1 Real-Time Capture](docs/assets/touch-iteration-combined.gif)

*50 FPS side-by-side live captures (`AlienPic` vs matched `SwiftPic` on iOS 26.2 and `NativePic` on Android 15); the matched iOS recording shows M1 timings (`9.1 ms` vs `3.02 s` SwiftUI), while newer M4 Pro iOS 26.2 runs measure `5.58 ms` reload (`0.21 ms` scroll, `0.024 ms` touch).*

<p align="center">
  <img src="docs/assets/touch-kit-showcase.gif" alt="AlienTouch Kit Showcase: Live-Executed Light/Dark/High-Contrast themes, 1000-item virtual grid, Widget Gallery, sheets/toasts, 27 icons, and AMDP v1 live reload" width="640"><br>
  <em><strong>AlienTouch Kit (<code>touch_kit</code>):</strong> live-executed 640x480 showcase (<code>0 B</code> core bloat, <code>0.130 ms</code> <code>AMDP v1</code> compiler delta + <code>1.280 ms</code> host apply, 22 Lean 4 proofs; <a href="docs/touch-kit.md">Guide</a> · <a href="docs/designs/touch/alien-touch-kit-design.md">Design</a>).</em>
</p>

<p align="center">
  <img src="docs/assets/alien-media-showcase.gif" alt="Alien Mobile Media Studio: live EXIF-6 decode, D4 auto-orient, 3D LUT grading, and multi-format re-encode" width="640"><br>
  <em><strong>Alien Mobile Media:</strong> zero-dependency PNG, WebP, JPEG, GIF, BMP, EXIF auto-orient, and 3D LUT pipeline (<a href="docs/media.md">Guide</a> · <a href="https://alienlang.github.io/alien/media/">Live Media Studio</a>).</em>
</p>

**Start here:** **[AlienTouch Mobile FAQ](docs/touch-faq.md)** · **[AlienTouch Guide & Architecture](docs/touch.md)** · **[Mobile Media Guide](docs/media.md)** · **[AlienPic Live Demo](https://alienlang.github.io/alien/alienpic/)** · **[Wasm Showcase](https://alienlang.github.io/alien/touch/)** · **[Examples & CLI](examples/touch/README.md)**

**Alien** ([`examples/touch/counter.aln`](examples/touch/counter.aln), verbatim):

```lisp
;;; Run through touch's checked frontend, not the general Alien CLI.
(struct State (count i64))

;; Start the counter at zero on a fresh app instance.
(def init () -> State (make-State 0))

;; Increment only on the counter button's committed tap binding.
(def update ((s State) (ev Event))
  (cons (if (= (ev-handler-id ev) 1)
          (make-State (+ (State-count s) 1))
          s)
        nil))

;; Keep widget identities stable so a tap updates the label without remounting.
(def view ((s State))
  (let ((st (make-style -1 -1 0 536870911 0 536870911 16 16 16 16 16 0 1 -1 3 0 255))
        (button-style (make-style 1536 704 0 536870911 0 536870911 0 0 0 0 0 0 0 -1 0 0 255)))
    (v-vstack 1 st
      (vec (v-text 2 (default-style) (str-cat "Count: " (int->str (State-count s))))
           (v-button 3 button-style "Increment" 1)))))
```

**Rendered Swift** (live output of `build/alien-render --lang swift examples/touch/counter.aln`):

```swift
// Generated by alien-render --lang swift
// [Alien pure view (swift) | 3 fns, 1 structs | 0 effectful]

/// Run through touch's checked frontend, not the general Alien CLI.
struct State {
    let count: Int64
}

/// Start the counter at zero on a fresh app instance.
func `init`() -> State {
    return State(count: 0)
}

/// Increment only on the counter button's committed tap binding.
func update(_ s: State, _ ev: Event) -> Any? {
    return ((evHandlerId(ev) == 1 ? State(count: s.count + 1) : s), nil)
}

/// Keep widget identities stable so a tap updates the label without remounting.
func view(_ s: State) -> Any? {
    let st = makeStyle(-1, -1, 0, 536870911, 0, 536870911, 16, 16, 16, 16, 16, 0, 1, -1, 3, 0, 255)
    let buttonStyle = makeStyle(1536, 704, 0, 536870911, 0, 536870911, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 255)
    return vVstack(
        1,
        st,
        [vText(2, defaultStyle(), "Count: " + String(s.count)), vButton(3, buttonStyle, "Increment", 1)]
    )
}
```

**Rendered Kotlin** (live output of `build/alien-render --lang kotlin examples/touch/counter.aln`):

```kotlin
// Generated by alien-render --lang kotlin
// [Alien pure view (kotlin) | 3 fns, 1 structs | 0 effectful]

// Run through touch's checked frontend, not the general Alien CLI.
data class State(val count: Long)

// Start the counter at zero on a fresh app instance.
fun init(): State {
    return State(0L)
}

// Increment only on the counter button's committed tap binding.
fun update(s: State, ev: Event): Any? {
    return Pair(if (evHandlerId(ev) == 1L) State(s.count + 1L) else s, null)
}

// Keep widget identities stable so a tap updates the label without remounting.
fun view(s: State): Any? {
    val st = makeStyle(
        -1L, -1L, 0L, 536870911L, 0L, 536870911L, 16L, 16L, 16L, 16L, 16L, 0L, 1L,
        -1L, 3L, 0L, 255L
    )
    val buttonStyle = makeStyle(
        1536L, 704L, 0L, 536870911L, 0L, 536870911L, 0L, 0L, 0L, 0L, 0L, 0L, 0L,
        -1L, 0L, 0L, 255L
    )
    return vVstack(
        1L,
        st,
        listOf(
            vText(2L, defaultStyle(), "Count: " + s.count.toString()),
            vButton(3L, buttonStyle, "Increment", 1L)
        )
    )
}
```

**Deep links:** [Architecture & Protocols](docs/touch.md) · [Direct ARM64 AOT](docs/designs/touch/touch-wave3.md) · [Examples & `touch_cli.aln`](examples/touch/README.md) · [AlienPic 10K-Photo App](examples/alienpic/README.md) · [Mobile Benchmarks](bench/touch/)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-games-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-games-banner.svg">
    <img src="docs/assets/alien-games-banner.svg" alt="AlienGames: Mobile-First WebAssembly SDK and Live-Code Arcade" width="440">
  </picture>
</p>

## 4. Games (AlienGames)

**AlienGames ([`lib/game/`](lib/game/), 39 modules; [`ext/game/`](ext/game/))** is a pure, deterministic 2D & 3D game SDK targeting WebAssembly (installable offline PWA), iOS (Metal Z32 HDR + `AVAudioEngine`), and Android (`GLES3` + `AudioTrack`).
It ships with zero external toolchains, off-thread `AudioWorklet` synthesis, zero-server rollback P2P netcode, and sub-2 ms headless reactive live coding.

- **Zero-import Wasm32 performance & footprint ([benchmarks](docs/benchmarks.md#stack-charts-nvidia-a100-gpu-aliendb-alienweb--aliendw), [raw JSON](bench/games/results.json)):**
  - **8.75 ms** Bun JSC (`29.18 us/tick`, **1.29x** faster than JS `11.30 ms`) across 6,512 entities x 300 ticks (`c11`/`rust` Wasm not run by this harness)
  - **8.93 ms** Node V8 (`29.76 us/tick`) on the same 6,512-entity simulation:
    - **1.29x** faster than JS (`11.51 ms`)
    - **1.55x** faster than Node Go Wasm (`13.81 ms`)
  - **10.36 ms** Bun JSC (`34.52 us/tick`, `483x` under 60 Hz budget) on 200-circle pairwise collision: **1.09x** vs JS (`11.29 ms`, ranges overlap `10.34-13.38` vs `10.99-15.68 ms`)
  - **10.61 ms** Node V8 (`35.37 us/tick`, `471x` under 60 Hz budget) on the same 200-circle collision kernel:
    - **1.34x** faster than JS (`14.18 ms`)
    - **1.71x** faster than Node Go Wasm (`18.14 ms`)
  - **21.9 KiB** gz9 benchmark kernel (**26.58x** smaller than Go Wasm `583.2 KiB`) and **8.5 KiB** gz9 web host
  - **33.7-41.5 KiB** gz9 across all 9 live 2D & 3D arcade titles (**14x-17x** smaller than Go Wasm's `583.2 KiB` benchmark kernel alone)
- **Live coding, 3D graphics, rollback netcode & verification:**
  - **1.57 ms** p50 (`2.92 ms` max, **10.6x** under one **16.67 ms** 60 Hz frame) headless Node live `.aln` compile-to-frame-generation hot-reload via a **29.0 KiB** gz9 zero-import compiler
  - Unified WebGL2 16-bit Z-buffer + dynamic point-light + HDR-bloom renderer (`11.3 KiB` gz9) and off-thread 64-voice `AudioWorklet` synth (`3.7 KiB` gz9)
  - Native `arm64` Apple Metal Z32 HDR iOS `.app` and Android `GLES3`/`AudioTrack` JNI hosts, Gamepad API, offline PWA, and bit-exact cross-ISA rollback P2P netcode
  - **140** public (**145** total) machine-checked Lean 4 proofs over 21 extracted guard kernels (`G-P1..G-P20`; [proofs](bench/verify/game/GameProofs.lean))
  - **20,000-case** reactive fuzzer and **2,000-program** Wasm 1.0 differential oracle

![AlienGames: Live 60 Hz Zero-Import Wasm32 2D & 3D Showcase](docs/assets/alien-games-showcase.gif)

*Live 60 Hz Wasm32 capture (`640x400`) running **Plasma Rift** and **Hyperion 3D** with a `1.8 ms` mid-gameplay `.aln` hot-reload ([Aether Drift 3D GIF](docs/assets/alien-games-3d-aether-drift.gif) · [Void Sentinel 3D GIF](docs/assets/alien-games-3d-void-sentinel.gif)).*

**Start here:** **[AlienGames Guide](docs/games.md)** · **[Play 9 Live Games](https://alienlang.github.io/alien/games/)** · **[Live .aln Studio](https://alienlang.github.io/alien/games/studio/)** · **[Rollback P2P Lab](https://alienlang.github.io/alien/games/rollback-lab/)** · **[Examples](examples/games/)**

**Alien** (pure fixed-timestep accumulator from [`lib/game/core_step.aln`](lib/game/core_step.aln), extracted into Lean 4):

```lisp
(def ag-step-count ((accum i64) (dt-us i64) (fixed-dt i64) (max-sub i64)) -> i64
  (if (or (fx< accum 0) (fx< dt-us 0) (fx<= fixed-dt 0) (fx<= max-sub 0))
    0
    (let ((raw (fx/ (fx+ accum dt-us) fixed-dt)))
      (if (fx> raw max-sub) max-sub raw))))

(def ag-next-accum ((accum i64) (dt-us i64) (fixed-dt i64) (max-sub i64)) -> i64
  (if (or (fx< accum 0) (fx< dt-us 0) (fx<= fixed-dt 0) (fx<= max-sub 0))
    0
    (let* ((total (fx+ accum dt-us))
           (steps (ag-step-count accum dt-us fixed-dt max-sub))
           (rem (fx- total (fx* steps fixed-dt))))
      (if (fx>= rem fixed-dt) (fx- fixed-dt 1) rem))))
```

**Rendered TypeScript** (live output of `build/alien-render --lang typescript`, semantics helpers elided):

```ts
export function agStepCount(accum: bigint, dtUs: bigint, fixedDt: bigint, maxSub: bigint): bigint {
  if (((accum < 0n) || (dtUs < 0n) || (fixedDt <= 0n) || (maxSub <= 0n))) {
    return 0n;
  } else {
    const raw = al_wrap(al_div(al_wrap((accum + dtUs)), fixedDt));
    if ((raw > maxSub)) {
      return maxSub;
    } else {
      return raw;
    }
  }
}

export function agNextAccum(accum: bigint, dtUs: bigint, fixedDt: bigint, maxSub: bigint): bigint {
  if (((accum < 0n) || (dtUs < 0n) || (fixedDt <= 0n) || (maxSub <= 0n))) {
    return 0n;
  } else {
    const total = al_wrap((accum + dtUs));
    const steps = agStepCount(accum, dtUs, fixedDt, maxSub);
    const rem = al_wrap((total - al_wrap((steps * fixedDt))));
    if ((rem >= fixedDt)) {
      return al_wrap((fixedDt - 1n));
    } else {
      return rem;
    }
  }
}
```

**Deep links:** [User Guide](docs/games.md) · [Architecture & Design](docs/designs/games/alien-games-design.md) · [Live 9-Game 2D & 3D Showcase](https://alienlang.github.io/alien/games/) · [Benchmarks (`G1`-`G4`)](bench/games/results.json) · [Lean 4 Proofs](bench/verify/game/GameProofs.lean)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-web-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-web-banner-light.svg">
    <img src="docs/assets/alien-web-banner-light.svg" alt="AlienWeb: Native HTTP/1.1, HTTP/2, HTTP/3 and Typed RPC" width="440">
  </picture>
</p>

## 5. Web (AlienWeb)

**AlienWeb ([`lib/web/`](lib/web/))** is a zero-C, green-actor web stack combining HTTP/1.1, native TLS 1.3 + HTTP/2/3, typed binary RPC (`ALNR` v1 + `wasm32`), live CDC views, and XSS-immune `SafeHtml`.

- **Full-stack with AlienDB & [AlienMVC](docs/mvc.md) ([MVC benchmarks](bench/web/mvc/README.md)):**
  - **58** AlienMVC modules with SSE/WebSocket live views and `wasm32` browser RPC
  - **143** public Lean 4 MVC proofs ([`AlienMvcSafety.lean`](bench/verify/mvc/AlienMvcSafety.lean))
  - Full-stack board app in **211 LOC** with AlienMVC (**2.1x** smaller than Raw AlienWeb `437 LOC`, **2.4x** smaller than Go `509 LOC`)
  - **Full-stack SSR (Raw AlienWeb `45.8k req/s` / AlienMVC `42.2k req/s`):**
    - **10.6x / 9.8x** faster than Go
    - **1.71x / 1.58x** faster than Bun
    - Footprint & tail: `40.9 / 49.2 MB` RSS, `1,151 / 1,423 us` p99 (vs Bun `131.7 MB` & `3,996 us`)
  - **Bearer JSON (Raw AlienWeb `124.5k req/s` / AlienMVC `117.9k req/s`):**
    - **1.26x / 1.19x** faster than Bun
    - **2.45x / 2.33x** faster than Go
    - Footprint & tail: `605 / 726 us` p99 at `37.0 / 31.1 MB` RSS
  - **MVCC writes (Raw AlienWeb `146.7k req/s` / AlienMVC `142.0k req/s`):**
    - **1.27x / 1.23x** faster than Go at **1.78x / 1.86x** lower p99
    - Footprint & tail: `619 / 595 us` p99 at `254.9 / 271.0 MB` RSS
  - **`422` SSR re-renders (Raw AlienWeb `257.1k req/s` / AlienMVC `203.3k req/s`):**
    - **2.52x / 1.99x** faster than Bun
    - **3.26x / 2.57x** faster than Go
    - Footprint & tail: `408 / 428 us` p99 at `13.8 / 25.9 MB` RSS
- **TechEmpower-style 5-endpoint HTTP + AlienDB suite ([benchmarks](bench/web/techempower/README.md)):**
  - **454.0k req/s** `/json` (**1.55x** Bun, **2.49x** Go)
  - **342.4k req/s** `/db` (**1.44x** Bun, **1.83x** Go)
  - **346.4k req/s** `/fortunes` (**2.51x** Bun, **6.26x** Go)
  - **299.7k req/s** `/queries` (**1.55x** Bun, **2.09x** Go)
  - **279.6k req/s** `/updates` (**1.92x** Bun, **2.23x** Go)
- **Core API, RPC, SSR, CDC & TLS 1.3 throughput ([benchmarks](bench/web/README.md)):**
  - **473.3k req/s** JSON API (**507.2k** sustained, **1.16x** C `438.7k`):
    - **1.23x** faster than C
    - **2.54x** faster than Go
    - **3.62x** faster than Node
  - **472.1k RPC/s** typed binary RPC (**1.13x** C, **1.33x** Go)
  - **Escaped SSR (`98.9k` default / `120.5k pages/s` 64 KiB nursery):**
    - **1.16x / 1.42x** faster than C
    - **17.4x / 21.2x** faster than Go
  - **HTTP + 10k KV:** **473.7k req/s** burst (**1.01x** C); **509.7k** sustained (**1.06x** vs C `481.0k`)
  - **Live CDC vs Go** (**2.1x-2.3x** lower p99):
    - 1k subscribers: **1.36M deliv/s** (**1.65x** faster than Go)
    - 5k subscribers: **983.1k deliv/s** (**1.24x** faster than Go)
  - **Pure-Alien TLS 1.3 + HTTP/2:** **38.5k req/s** (**1.50x** Go)
  - **Pure-Alien HTTP/3 + QUIC:** **29.2k req/s**
  - Native TLS 1.3 + HTTP/2 (**1.28x** Go at **2.64x** less RAM)
- **Injection-proof & verified:**
  - Closed `SafeHtml` tree with zero raw-HTML escape hatch and strict URL allowlists.
  - **925 public Lean 4 proofs** machine-checking escaping, smuggling, TLS 1.3, HTTP/2, RPC, CDC, caching, rate limits, and auth ([Proof Inventory](docs/verification-and-security.md#complete-lean-4-verification-inventory)).

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/mvc-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/mvc-1-light.svg"><img src="docs/assets/bench/mvc-1-light.svg" alt="AlienMVC M1: Full-Stack SSR Index (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/mvc-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/mvc-3-light.svg"><img src="docs/assets/bench/mvc-3-light.svg" alt="AlienMVC M3: Form POST MVCC Create (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/te-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/te-1-light.svg"><img src="docs/assets/bench/te-1-light.svg" alt="TechEmpower: /json (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/te-5-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/te-5-light.svg"><img src="docs/assets/bench/te-5-light.svg" alt="TechEmpower: /updates (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/web-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/web-2-light.svg"><img src="docs/assets/bench/web-2-light.svg" alt="AlienWeb W3: Typed Binary RPC (RPC/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/web-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/web-3-light.svg"><img src="docs/assets/bench/web-3-light.svg" alt="AlienWeb W4: Escaped SSR HTML (pages/s)" width="390"></picture>
</p>

**Start here:** **[Alien App Builder Guide](docs/app-builder.md)** · **[Verified Privacy Guide](docs/privacy.md)** · **[AlienMVC User Guide](docs/mvc.md)** · **[AlienWeb User Guide](docs/web.md)** · **[4-Platform AlienPic MVC Sample](examples/alienpic/mvc/README.md)**

**Alien** (checked with `--strict-types --caps none`):

```lisp
(import result :as res)
(import web.types :as web)
(import web.router :as route)
(import web.html :as html)

;; Renders an XSS-safe HTML greeting (all dynamic text is escaped by construction).
(def greet-page ((name str)) -> web/WebResp
  (web/resp-html-safe 200 nil
    (html/html-render-safe
      (html/h-el 'h1 nil (list (html/h-text (cat "Hello, " name)))))))

;; Dispatches matched routes to escaped HTML or a digit-checked JSON API.
(def handle-hit ((m route/RouteMatch)) -> web/WebResp
  (if (fx= (route/routematch-id m) 1)
    (greet-page "<AlienWeb>")
    (web/resp-json 200 (cat "{\"id\":\"" (cdr (at (route/routematch-params m) 0)) "\"}"))))

;; Compiles static and typed-parameter routes once at startup.
(def app-routes () -> (res/Result route/Router web/WebErr)
  (route/router-build
    (list (route/make-routespec "GET" "/" 1)
          (route/make-routespec "GET" "/api/users/:id<i64>" 2))))
```

**Rendered Python** (live output of `build/alien-render --lang py`, semantics helpers elided):

```python
# [Alien pure view (python) | 3 fns, 0 structs | 0 effectful]
import result as res
import web.types as web
import web.router as route
import web.html as html

# Renders an XSS-safe HTML greeting (all dynamic text is escaped by construction).
def greet_page(name: str) -> web.Webresp:
    return web.resp_html_safe(
        200,
        None,
        html.html_render_safe(html.h_el(sym("h1"), None, [html.h_text(("Hello, " + name))]))
    )

# Dispatches matched routes to escaped HTML or a digit-checked JSON API.
def handle_hit(m: route.Routematch) -> web.Webresp:
    if al_num_eq(route.routematch_id(m), 1):
        return greet_page("<AlienWeb>")
    else:
        return web.resp_json(200, ("{\"id\":\"" + tail(al_at(route.routematch_params(m), 0)) + "\"}"))

# Compiles static and typed-parameter routes once at startup.
def app_routes() -> res.Result[route.Router, web.Weberr]:
    return route.router_build([route.make_routespec("GET", "/", 1), route.make_routespec("GET", "/api/users/:id<i64>", 2)])
```

**Deep links:** [Quickstart](docs/web.md#quick-start-http11-json-and-html) · [Typed Routing](docs/web.md#typed-routing-and-canonical-paths) · [Safe HTML](docs/web.md#safe-server-rendered-html) ·
[TLS 1.3 & HTTP/2](docs/web.md#native-tls-13-and-http2) · [Typed RPC & `wasm32`](docs/web.md#pure-alien-typed-rpc) · [AlienMVC Guide](docs/mvc.md) ·
[MVC Benchmarks](bench/web/mvc/README.md) · [14-Stack & Core Benchmarks](bench/web/README.md) · [TechEmpower-Style Suite](bench/web/techempower/README.md)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-db-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-db-banner-light.svg">
    <img src="docs/assets/alien-db-banner-light.svg" alt="AlienDB: Embedded and Distributed Verified Database" width="440">
  </picture>
</p>

## 6. Database (AlienDB)

**AlienDB ([`lib/db/`](lib/db/), 64 modules: 27 core/lite + 37 opt-in)** scales from a **32.6 KiB** gzipped embedded Wasm library (`10.08x` smaller than `sql.js`; `82.3 KiB` full multimodal) to multi-process `ALNR` TCP/mTLS clusters with 2PC, quorum replication, rolling membership, and HA Raft.
It executes **AlienQL (AQL)** natively over B+Tree, 4 KiB pager, columnar, HNSW, BM25, and `JSONB`/GIN storage (SQL is render-only for export).

- **Transactional, cluster & bulk-ingest throughput ([full tables](docs/db-internals.md#11-head-to-head-benchmarks-7-databases--mobile-hardware)):**
  - **14,323 TPS** durable TPCB with `fsync` (**1.6x-1.7x** PostgreSQL 17.2)
  - **262.9k** async point ops/s on an 8-shard cluster (quiet-window ALNR; **95.3k** point / **23.2k** 2PC ops/s under shared-host load)
  - **6,330** `fsync` 2PC transfers/s on an 8-shard cluster (**4,604** ops/s on 2x3 quorum)
  - **2.80x** faster 10M-row WAL-logged pool load than RocksDB (**5,197** vs `14,569 ms`)
  - **10M-row no-WAL `mmap` vs LMDB:**
    - Load: **1.62x** faster (**2,792** vs `4,526 ms`)
    - 1M gets: **1.24x** faster (`1,379.6` vs `1,714.3 ms`)
    - Peak memory (`VmHWM`): `574` vs `646 MiB`
  - **2.9x-9.1x** faster embedded PK lookups than LMDB/SQLite 3.54.1/LevelDB/RocksDB (**55.01 ms** vs `161.59`-`501.83 ms`)
  - **5.8x** faster 1M columnar aggregation than DuckDB (**1.38** vs `7.96 ms`, `6.9x` faster than LMDB)
  - **55x** faster BM25 full-text search than FTS5
  - **1.39x** faster vector search than `hnswlib`
  - **`JSONB` GIN queries vs SQLite `3.54.1` (`1.04x-3.54x` faster):**
    - Nested: `595 ns` vs `616 ns`
    - Array: `1,172 ns` vs `4,150 ns`
    - Composite: `465 ns` vs `616 ns`
  - **KV WAL vs LevelDB `1.23`:**
    - `SIGKILL`-safe unbuffered WAL: **1.41x** faster (`1.847` vs `2.612 ms`)
    - `fdatasync` WAL: **1.09x** faster (`5,242.6` vs `5,729.8 ms`)
    - Opt-in `FastBuffered` WAL: **8.85x** faster (`0.295 ms`)
  - **Wasm WAL & checkpointing:**
    - 100-row Wasm WAL commit persist vs `sql.js` export: **3.38x-3.56x** faster (`4.24` / `1.84 ms`)
    - Single-buffer `ADBW` v3 checkpoint codec: **4x** faster (`4.89 ms`)
- **Machine-checked safety & crash resilience:**
  - **434 public Lean 4 proofs** (`0 sorry`, zero skipped proof steps inside Lean; separating extracted code contracts from abstract models):
    - **68** hand-written Lean 4 theorems proved over `alien-lean`-extracted definitions from 11 shipped `.aln` modules behind a zero-drift gate ([`AlienDbExtractedProof.lean`](bench/verify/db/AlienDbExtractedProof.lean))
    - **10** compiler-extracted `--verify` contracts directly from `.aln` (78 code-tied proofs total)
    - **356** hand-written Lean 4.36.0 abstract protocol/state-machine model theorems ([`AlienDbSafety.lean`](bench/verify/db/AlienDbSafety.lean); models verify design invariants, not emitted machine code)
  - Covers MVCC/SI, WAL, 2PC, Cahill SSI, PITR, shard splits, group commit, quorum, optimizer, branch merges, Wasm WAL, live HTAP deltas, online vacuum, distributed joins, change streams, and encrypted backups.
  - **12,100** chaos-swarm trials (zero lingering processes, real `strace` `EIO`/`ENOSPC`/`kill` faults, plus live `kill -9` Raft/2PC/Jepsen runs)
  - **4,000+** fuzz seeds
  - **63** passing CI test suites (`make test-db`)
- **Engine capabilities:**
  - Cost-based `aql_opt` query optimizer, copy-on-write `branch` forks with time travel, and online vacuum (**78.7%** smaller after 80% deletes)
  - Live Zero-ETL HTAP into AlienDW (**1.46 ms** E2E for 100 mutations, **202.8x** faster than full stock rebuild / **85.5x** faster than dict rebuild)
  - Encrypted backups via ChaCha20-Poly1305 or AES-256-GCM-SIV (**~150 MB/s**)
  - HNSW/SQ8 vector search, BM25 full-text, `JSONB`/GIN indexing, and exactly-once change streams (**51.7k events/s**)
- **Built for anything from mobile apps to web-scale services:**
  - **Mobile & browser core (27-module lite profile, crash-safe Wasm WAL):**
    - **32.6 KiB** gzipped `wasm32` (`33,387 B`, `10.08x` smaller than `sql.js`, `1.0 MiB` startup, zero JS glue; **82.3 KiB** full multimodal)
    - **177.5 KiB** gzipped arm64 Darwin / **181.5 KiB** AArch64 Linux C-ABI
    - **[AlienDB Mobile](docs/db-mobile.md):**
      - Durable OLTP vs SQLite3 WAL (`5/5 #1`): PK read **0.37 us** (`7.54x`), single-row commit **1.14 ms** (`#1`)
      - Warm lazy block-CRC reopen: **0.485 ms** (**1.15x** faster than SQLite3 `mmap=512M`)
      - `dim=128/384` HNSW: **0.102 / 0.203 ms** (**1.59x-2.91x** faster than C11 + SQLite3)
  - **Opt-in extensions:** **36** modular extensions (Wasm WAL, online vacuum, HTAP deltas, encrypted backups, distributed joins, change streams, and AI memory)
  - **Web-scale clusters:** Sharded `ALNR` TCP/mTLS with 2PC, Raft, rolling membership, online split/merge, and distributed AQL (**2.8k-3.4k q/s** on 8 shards; **52.5k TPS** keep-alive mTLS async pool)
  - **Dogfooded apps:** [`examples/db/`](examples/db/README.md) ships an AlienWeb notes service and an offline-first Wasm ledger for Node and Bun, both run in CI.

<p align="center">
  <img src="docs/assets/alien-db-mobile-showcase.gif" alt="AlienDB Mobile live interactive showcase: BM25 prefix search, certified SIMD HNSW vector search, SQL INNER JOIN + multi-column GROUP BY, ADME v1 online DEK rotation, and verified benchmark summary" width="640"><br>
  <sub><em>AlienDB Mobile live showcase: BM25 prefix search, certified <code>ADMH v1</code> SIMD HNSW vector search, opt-in SQL join + <code>GROUP BY</code>, <code>ADME v1</code> online DEK rotation, and 50 public Lean 4 proofs (<a href="docs/db-mobile.md">Mobile Guide</a>).</em></sub>
</p>

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/db-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/db-1-light.svg"><img src="docs/assets/bench/db-1-light.svg" alt="AlienDB: 500k PK Lookup (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/db-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/db-2-light.svg"><img src="docs/assets/bench/db-2-light.svg" alt="AlienDB: 50k Secondary Index (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/db-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/db-3-light.svg"><img src="docs/assets/bench/db-3-light.svg" alt="AlienDB: 1M Columnar Agg (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/db-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/db-4-light.svg"><img src="docs/assets/bench/db-4-light.svg" alt="AlienDB: 50k Bulk Load (ms)" width="390"></picture>
</p>

<details>
<summary>Full 12-workload AlienQL vs open-source engines breakdown</summary>

- **Core Embedded & Columnar (W1-W4a)**
  - **W1 (500k PK lookups):** AlienDB **55.01 ms**
    - LMDB: `161.59 ms`
    - SQLite3 3.54.1: `247.41 ms`
    - Valkey: `283.45 ms`
    - LevelDB: `311.12 ms`
    - RocksDB: `501.83 ms`
  - **W2 (50k secondary lookups):** AlienDB **11.66 ms**
    - LMDB: `46.62 ms`
    - SQLite3: `50.00 ms`
    - LevelDB: `104.78 ms`
    - RocksDB: `113.38 ms`
  - **W3 (1M-row filtered aggregation):** AlienDB **1.38 ms**
    - DuckDB: `7.96 ms`
    - LMDB: `9.56 ms`
    - LevelDB: `38.95 ms`
    - SQLite3: `41.01 ms`
    - RocksDB: `79.74 ms`
  - **W4a (50k bulk load):** AlienDB **21.16 ms**
    - DuckDB: `26.15 ms`
    - Valkey: `38.78 ms`
    - LMDB: `39.28 ms`
    - LevelDB: `49.20 ms`
    - SQLite3: `51.35 ms`
    - RocksDB: `108.62 ms`
- **Bounded 16 MiB Pager (1M & 10M Rows)**
  - **Pager 1M rows / 16 MiB (single-row load):** AlienDB **1,062.4 ms** (write buffer) / **1,052.0 ms** (`mmap`)
    - RocksDB: `1,334.8 ms`
    - SQLite3: `2,917.6 ms`
    - LMDB: `3,328.8 ms`
  - **Pager 1M rows / 16 MiB (1M gets):** AlienDB **542.0 ms** (`mmap`) / **626.9 ms** (batch)
    - LMDB: `1,098.4 ms`
    - SQLite3: `2,058.2 ms`
    - RocksDB: `5,629.4 ms`
  - **Pager 1M (200k random updates):** AlienDB **308.0 ms** (write buffer)
    - RocksDB: `309.3 ms`
    - LMDB: `1,906.4 ms`
    - SQLite3: `2,306.3 ms`
  - **Pager 10M rows / 16 MiB (WAL-logged pool load):** AlienDB **5,196.8 ms** vs RocksDB `14,568.8 ms` (`2.80x`)
  - **Pager 10M rows / 16 MiB (no-WAL `mmap` load vs LMDB):**
    - Load: AlienDB **2,791.6 ms** (opt-in no-WAL) vs LMDB `4,526.1 ms` (`1.62x`)
    - 1M gets: `1,379.6 ms` vs `1,714.3 ms`
    - Peak memory (`VmHWM`): `574 MiB` vs `646 MiB`
- **Vector, Full-Text & JSONB**
  - **HNSW (10k x 128-d top-10):** AlienDB **23,528 QPS** vs `hnswlib` `16,866 QPS`
  - **BM25 (1-term top-10, 20k docs):** AlienDB **312,379 QPS** vs SQLite3 FTS5 `5,682 QPS`
  - **JSONB GIN `@>` (10k docs, nested):** AlienDB **595 ns** vs SQLite3 3.54.1 `616 ns` (covering expr index) / `2,106 ns` (`json_tree`)
  - **JSONB GIN `@>` (10k docs, array):** AlienDB **1,172 ns** vs SQLite3 3.54.1 `4,150 ns` (`json_tree`)
  - **JSONB GIN `@>` (10k docs, composite):** AlienDB **465 ns** (`48 ns` prepared key) vs SQLite3 3.54.1 `616 ns`
- **Distributed RPC & Edge `wasm32`**
  - **`ALNR` RPC TPCB (16 clients, `fdatasync`):** AlienDB **14,323 TPS** vs PostgreSQL 17.2 `8,992` (PL/pgSQL) / `8,358` (SQL)
  - **`wasm32` 10k packed load (16 MiB nursery):** AlienDB lite **9.40 ms** (Node) / **8.54 ms** (Bun), `32.6 KiB` gzipped (`10.08x` smaller than `sql.js`)

*Identical datasets, 3- to 9-run medians. Documented losses & verified ceilings: unbuffered single-row 1M load is a documented loss (`1,712.4` vs RocksDB `1,334.8 ms`; `wb_single`, `mmap`, `batch`, and `wb_batch` all win `#1` at `1,052-1,307 ms`), single-txn relational `t2_sync` on shared btrfs is dominated by 2,000 individual `fdatasync` calls (`5,847.2` vs RocksDB `4,830.1` / LevelDB `5,126.2 ms`; 50-txn group commit `gc50` takes `101.7 ms`, while dedicated [`db.wal_fast`](lib/db/wal_fast.aln) `FastSync` beats LevelDB `5,242.6` vs `5,729.8 ms`), 10M pool VmHWM reflects Alien's 2-space copying GC (`158` vs RocksDB `47 MiB` for `27.9 MB` live state), Wasm `single_row` runs 10k separate persistent immutable MVCC transactions vs 1 mutable SQLite transaction, and Wasm WAL reload validates full CRC32C eagerly vs SQLite deferred page open (see the User Guide).*

</details>

**Start here:** **[AlienDB User Guide](docs/db.md)**

**Alien** (pure `--caps none` typed schema, SIMD query, and verified transaction):

```lisp
(import db.dsl :as dsl)
(import db.sql_render :as sr)

;; Typed table: emits struct Account, schema, row codec, and index metadata.
(dsl/deftable Account
  (:id 1) (:version 1) (:sync raft)
  (:pk id i64)
  (:col owner str)
  (:col balance i64 (>= balance 0))
  (:index idx_owner owner))

;; Compiles a 4x-unrolled SIMD filtered-SUM scan + parameterized SQL AST.
(dsl/defquery-sum-ge q-sum-rich Account "balance")

;; Pure transaction with machine-checked conservation (zero overdrafts or overflow).
(dsl/deftxn transfer-balance
    ((src i64 (and (>= src 0) (<= src 500000000000000000)))
     (dst i64 (and (>= dst 0) (<= dst 500000000000000000)))
     (amt i64 (and (>= amt 0) (<= amt src))))
    -> (i64 (= result (+ src dst)))
  (+ (- src amt) (+ dst amt)))
```

**Rendered PostgreSQL SQL** (live output of `sr/db-render-ddl` + `sr/db-render-query` with `DialectPostgres`, plus equivalent checked `transfer_balance` function):

```sql
-- AlienDB: table account v1
CREATE TABLE account (
  id BIGINT PRIMARY KEY NOT NULL,
  owner TEXT NOT NULL,
  balance BIGINT NOT NULL CHECK (balance >= 0)
);
CREATE INDEX idx_owner ON account USING hash (owner);

-- AlienDB: q-sum-rich
SELECT SUM(balance) FROM account WHERE balance >= $1;

-- AlienDB: transfer-balance (equivalent checked PostgreSQL function)
CREATE FUNCTION transfer_balance(src BIGINT, dst BIGINT, amt BIGINT)
RETURNS BIGINT LANGUAGE plpgsql AS $$
DECLARE
  result BIGINT;
BEGIN
  IF src IS NULL OR NOT (src BETWEEN 0 AND 500000000000000000) THEN
    RAISE EXCEPTION 'precondition failed: src';
  END IF;
  IF dst IS NULL OR NOT (dst BETWEEN 0 AND 500000000000000000) THEN
    RAISE EXCEPTION 'precondition failed: dst';
  END IF;
  IF amt IS NULL OR NOT (amt BETWEEN 0 AND src) THEN
    RAISE EXCEPTION 'precondition failed: amt';
  END IF;
  result := (src - amt) + (dst + amt);
  IF NOT (result = src + dst) THEN
    RAISE EXCEPTION 'postcondition failed: conservation';
  END IF;
  RETURN result;
END;
$$;
```

**Deep links:** [60-Second Quickstart](docs/db.md#1-60-second-quickstart) · [Schema & Query DSL](docs/db.md#3-schema--query-dsl-dbdsl) ·
[MVCC & Durability](docs/db.md#5-durability-tiers-wal-checkpoints--crash-recovery-dbstorage-dbwal) ·
[Distributed Clusters](docs/db.md#7-distributed-clusters-multi-process-alnr-tcp-raft--change-streams-dbacr_dist_alnr-dbacr_raft_tcp) ·
[AlienQL Engine](docs/db.md#8-alienql-aql-query-engine-distributed-aql--sql-rendering) · [Embedded Mobile C-ABI](docs/db.md#9-embedded-mobile--c-abi---lib-for-ios-macos-android-linux) ·
[Full DB Benchmarks](docs/db-internals.md#11-head-to-head-benchmarks-7-databases--mobile-hardware)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-dw-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-dw-banner-light.svg">
    <img src="docs/assets/alien-dw-banner-light.svg" alt="AlienDW: Columnar Lakehouse, AlienQL and GPU OLAP" width="440">
  </picture>
</p>

## 7. Data Warehouse (AlienDW)

**AlienDW ([`lib/dw/`](lib/dw/))** is an **AlienQL (`AQL`)-only** columnar lakehouse with staged vectorized queries, disk-spilling external operators, and verified PTX/CUDA kernels for GPU OLAP.
It integrates natively with zero-C `io_uring` Parquet pushdown, Arrow/Iceberg v2, live AlienDB HTAP deltas, and zero-copy 8xA100 VRAM handoff into Alien-ML.

- **End-to-end CPU & 8xA100 GPU analytics ([full results](docs/dw-internals.md#scale-out-alienql-direct-on-parquet-io_uring-streaming-spill--8x-a100-gpu-benchmarks)):**
  - Leads every query across all four matched CPU suites against **DuckDB 2.0.1**, **Polars 2.2.0**, **DataFusion 55.0.0**, **ClickHouse (`chdb` 4.5.1)**, and **SQLite 3.53.1**
  - **331.1 ms** 22-query TPC-H SF1 Dynamic AQL (every query **1.11x-7.85x** faster):
    - **2.46x** faster than DuckDB (`815.7 ms`)
    - **3.63x** faster than DataFusion (`1,201.8 ms`)
  - **11.6x** faster ClickBench 1M (**4.66 ms** total vs DuckDB `54.3 ms`, up to **22.6x** faster per query)
  - **1.29x-9.45x** faster Core 1M OLAP than the closest rival on every query (**9.45x** faster ASOF join than Polars `2.2.0`)
  - Direct-on-disk `io_uring` Parquet 6M pushdown:
    - Q6: **3.58 ms** (**1.17x** faster than Polars `2.2.0`)
    - Q1 group-by: **25.81 ms** (**1.12x** faster than DuckDB `2.0.1`)
    - Footer scan: **0.28 ms**
  - Out-of-core disk-spilling HashAgg at **107.7 MB** peak RSS (where DuckDB 1.4.5 OOMs at `48-128 MB` `memory_limit` and runs at `256 MB`)
  - **10B-row (480 GB)** 8xA100 GPU analytics in **1.98 s** (**5.06B rows/s**) with zero-copy GPU VRAM handoff into Alien-ML
  - **[`AlienDW-GPU`](docs/designs/ml/alien-dw-gpu-design.md) & [Pure-Alien `.aln -> PTX`](docs/designs/ml/alien-dw-pure-aln-gpu-design.md) ([`ext/ml/dw_gpu/`](ext/ml/dw_gpu/) | [`lib/dw/`](lib/dw/) | `0/0/0/0` `compute-sanitizer`):**
    - vs FAISS exact FP32 ([`A100`](bench/dw/gpu/results_a100_sm80.json) | [`H100`](bench/dw/gpu/results_h100_sm90a.json)): **11.32x** faster
    - vs CUB GroupBy: **3.18x-3.65x** faster
    - Pure-Alien `.aln -> PTX` A100 (`24/28` wins vs CUB/FAISS/PyTorch; [`A100`](bench/dw/results_a100_dw_pure_aln.json)): **1.01x-68.3x** faster (trailing cells `Active WIP`)
    - Pure-Alien `.aln -> PTX` H100 (`23/28` wins vs CUB/FAISS/PyTorch; [`H100`](bench/dw/results_h100_dw_pure_aln.json)): **1.16x-79.2x** faster (trailing cells `Active WIP`)
- **Verified optimizer & lakehouse:**
  - **228** public (**237** total) Lean 4 proofs (`0 sorry`, zero skipped proof steps inside Lean: **150** public / **159** total optimizer proofs in [`DwOptProofs.lean`](bench/verify/dw/DwOptProofs.lean) + **78** GPU analytics/vector proofs in [`bench/verify/dw_gpu/`](bench/verify/dw_gpu/))
  - **2,500** 4-oracle DuckDB fuzz trials across **34** core test suites
- **Clean AQL perimeter, `<17 KiB` edge Wasm & open-format interop:**
  - `alien-dw` CLI/REPL, `ALNR`/HTTP AQL server, SQL export-only rendering, W^X UDF JIT, and multimodal BM25 + HNSW + TSDB
  - **Compact stripped deployment profiles:**
    - **16.2 KiB** gz (`42.1 KiB` raw) `AlienDW-Lite` Wasm (**>800x** smaller than ~35 MiB DuckDB-Wasm)
    - **565.5 KiB** gz (`1.85 MiB` raw) full Wasm binary (**>19x** smaller than ~11 MiB gz DuckDB-Wasm)
    - **103.8 KiB** (`38.9 KiB` gz) AArch64 C-ABI library
    - **2.74 MiB** gz (`9.33 MiB` raw) standalone `alien-dw` CLI
  - Parquet, Arrow IPC, Iceberg v2, and Nimble-compatible columnar codecs (bidirectional PyArrow Parquet/Arrow interop, DuckDB/`chdb` Parquet read parity), plus **26** verified PTX kernels

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/dw-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/dw-1-light.svg"><img src="docs/assets/bench/dw-1-light.svg" alt="AlienDW Q1: Filtered Scan and Agg (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/dw-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/dw-2-light.svg"><img src="docs/assets/bench/dw-2-light.svg" alt="AlienDW Q3: Top-20 Group-By (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/dw-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/dw-3-light.svg"><img src="docs/assets/bench/dw-3-light.svg" alt="AlienDW Q4: Star Hash Join (ms)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/dw-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/dw-4-light.svg"><img src="docs/assets/bench/dw-4-light.svg" alt="AlienDW Q5: String Filter and Group (ms)" width="390"></picture>
</p>

**Start here:** **[AlienDW User Guide](docs/dw.md)**

**Alien** (pure `-O2 --strict-types --caps none` staged table & grouped aggregation from [`docs/dw.md`](docs/dw.md#2-quick-example-typed-table-staged-aggregation--alienql-on-one-table)):

```lisp
(import dw.schema :as s)
(import dw.query_dsl :as dsl)

;; Compile-time typed columnar table + staged grouped aggregation (-O2 packed loops, 0 SQL parse).
(dsl/deftable sales-schema "sales"
  (("id" (s/DwI64) nil)
   ("region" (s/DwI32) nil)
   ("amount" (s/DwF64) nil))
  (0))

(dsl/defquery-direct-group rev-by-region sales-schema 1 2 4)
```

**Dynamic AlienQL (`AQL`)** (executed bit-for-bit identically on the same `sales` `DwTable` via `dw.aql/dw-aql-query`):

```lisp
(query :from sales
       :group (region)
       :select ((as (count *) cnt) (as (sum amount) total))
       :order ((asc region)))
```

**Rendered SQL export** (strictly for external export via `dw.sql_render/dw-render-query`):

```sql
SELECT region, COUNT(*) AS cnt, SUM(amount) AS total
FROM sales
GROUP BY region
ORDER BY region ASC;
```

**Deep links:** [AlienDW User Guide](docs/dw.md) · [Architecture](docs/designs/db/alien-dw-design.md#1-executive-summary--core-philosophy) · [`ALNDW1` Storage & MVCC](docs/designs/db/alien-dw-design.md#4-storage-format-alndw1--crash-safe-mvcc-catalog-alndwc1) ·
[Staged Query Engine](docs/designs/db/alien-dw-design.md#5-query-compilation-execution-engine--verified-optimizer) · [Optimizer Proofs](bench/verify/dw/DwOptProofs.lean) · [1M-Row Benchmark Suite](bench/dw/bench_dw.aln)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-os-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-os-banner-light.svg">
    <img src="docs/assets/alien-os-banner-light.svg" alt="AlienOS: Three-Layer Capability Microkernel and SDK" width="440">
  </picture>
</p>

## 8. Operating System (AlienOS)

**AlienOS (`lib/os*.aln`, 269 modules)** is a three-layer capability operating system and SDK spanning microkernels, mobile, and desktop, built for native speed and machine-checked isolation.
It pairs freestanding **Layer-0** `Alien-S` with **Layer-1** hardware MMU/IOMMU domains and **Layer-2** MIR-verified SIPs under `--strict-unpriv`.

- **End-to-end KVM density, IPC & Ring-0 kernel speed ([Ring-0 KVM](bench/alien_os/kvm/README.md) · [density](bench/alien_os/density/README.md)):**
  - Launches **1,000** isolated KVM domains in **23.7 ms** (**6.18x** faster than Linux `146.1 ms`)
  - **203.5 us** warm KVM reset (**1.96x** `posix_spawn`, **7.40x** `unshare`)
  - Hardware-isolated CR3+PCID IPC **10.1x** faster than Linux
  - Ring-0 `/dev/kvm` syscalls and SMP/`virtio-net` paths up to **8.4%** faster than bare-metal GCC `-O3`
  - **Typed Alien-S HW-HAL leaves & bare-metal `T0` ([HAL results](bench/alien_os/alienhal_results.json)):**
    - **1.21x** faster `TimePage` seqlock read than inlined C11 `-O3` (**1.41 ns** vs `1.70 ns`)
    - **1.22x** faster NVMe 4K QD1 queue leaf than C11 `-O3` (**38.58 ns**)
    - **1.30x** faster ACPI table walk (**0.30 us**)
    - **1.08x** faster 64 KiB FDT scan (**11.81 us**)
    - Bare-metal freestanding `T0` ELF64: **7.8 KiB** (`x86-64-none`) / **9.5 KiB** (`aarch64-none`) `.text`, **512 B** data, **256 B** static stack (13/13 Section 10 targets met)
  - Compact ACR domains use **1.86x-3.46x** less memory than Go and lead READY launch and Go-default sweeps on all 4 workloads (including `density_matched_4` at `131.3 us` hot / `180.4 us` default vs Go `204.4 us` / `GOGC=off` `210.4 us`)
- **Zero ambient authority, desktop shell, vault & wireless stack:**
  - Apps compile under `--caps none` with explicit typed capabilities (`DirCap`, `FileCap`, linear IPC frames)
  - Runs identically across the reference kernel, scoped POSIX adapter, and a **96.2 KiB** gz (`244.7 KiB` raw, `1 MiB` initial RAM) zero-import Wasm32 kernel
  - **Interactive Desktop Shell ([Live Desktop Demo](https://alienlang.github.io/alien/desktop/) · [Desktop Guide](docs/os-desktop.md)):**
    - Zero-import Wasm32 desktop kernel (`311.4 KiB` gz9) hosting compiled app Workers (`AlienFiles`, `AlienPic`, `AlienBrowser`, `Inspector`) with TCB Launcher, Consent, and SAK overlays:
      - Native compositor: `comp100` **88.8 us**, `strip` **3.29 us**, `Compact48` **4.18 us**
      - Wasm32 batch-mean: `comp100` **97.8 us** (V8 per-op ref `161.6 us`), `Compact48` **9.08 us**
    - Live `1280x800` bare-metal `/dev/kvm` target with Ring-3 CR3 isolation, LAPIC preemption, VirtIO-Blk persistence, and TPM 2.0 CRB NV anti-rollback
  - **AlienKey Credential Vault & Blind Agent Auth ([Design](docs/designs/os/alien-os-vault-design.md) | [results](bench/alien_os/alienvault_results.json)):** **1.09x-3.02x** faster than C11 `-O3` + OpenSSL `3.5.9` across all 9 vault operations:
    - `AES-256-GCM-SIV`: **3.02x** faster
    - `Argon2id`: **2.84x** faster
    - All-18-root decision kernel: **1.86x** faster
    - Blind SSH: **1.67x** faster
    - Hybrid `ML-DSA-65 + Ed25519`: **1.30x** faster
    - `ML-KEM-768` wrap: **1.16x** faster
    - Zero-import Wasm32: **122.0 KiB** gz9 `vaultd.wasm` (**6.2 KiB** `alien_key.wasm`), **184** public (**226** total) Lean 4 proofs
  - **AlienFS (`os_fs`, [Design](docs/designs/os/alien-fs-hw-storage-design.md) | [`alienfs_results.json`](bench/alien_os/alienfs_results.json)):** **`10/10`** Native & **`10/10`** Wasm32 targets met:
    - `op8_snapshot_100obj`: **1.41 us** (`-43%`, **24.9x** faster than SQLite3 copy)
    - `op7_inline_put_1k`: **2.78 us** (`-34%`, **1.63x** faster than SQLite3 WAL)
    - `T3-Wasm` footprint: **213.0 KiB** gz9
  - **AlienNet & `os_net` ([Guide](docs/os-networking.md) | [`aliennet_results.json`](bench/alien_os/aliennet_results.json) | [`bench/os_net/`](bench/os_net/README.md)):**
    - **`9/9 #1`** sweep vs C11 `-O3` & Rust `-O3` across broker admission (`440.3 ns`, **1.41x** C11 / **2.24x** Rust) and S2 leaves (`1.74-81.4 ns`)
    - `os_net` (`6/7 #1`): `HPACK` **350.1k ops/s** (**1.18x** `nghttp2`; `loopback` `Active WIP (optimization in progress)`)
  - **AlienOS Wireless Networking ([Guide](docs/os-wireless.md) | [results](bench/alien_os/aliennet_wireless_results.json)):**
    - FullMAC Wi-Fi (WPA3-SAE-H2E, GCMP-256, OWE, PMF), BLE 5.x, 802.15.4/6LoWPAN, and LTE/5G WWAN MBIM with sticky one-way RFKILL
    - Decision kernels vs C11 `-O3` & Rust `-O3`: **1.02-1.65 ns** (`#1`)
    - Zero-alloc packet codecs (WPA3, 6LoWPAN, WWAN, BLE): BLE **1.83x** C / **2.65x** Rust
    - Constant-time wireless crypto vs OpenSSL `3.5.9`: **1.20x-4.14x** faster
    - **47.6 KiB** gz9 zero-import Wasm32 wireless lab and **203** public (**294** total) Lean 4 proofs
- **Formally verified & hardened:**
  - **3,512 public (4,451 total)** Lean 4.36.0 AlienOS proofs (`0 sorry`, zero skipped proof steps inside Lean; combining compiler-extracted `.aln` proofs below with hand-written abstract protocol/state-machine models, plus **201** public / **387** total composed Whole-OS proofs)
  - **215** public (**389** total) Layer-0 microkernel proofs ([Formal Proofs](docs/os-formal.md))
  - **231** public (**262** total) extracted S1, unified_x64, and SMP proofs ([Extracted & SMP Proofs](docs/designs/os/alien-os-formal-extract.md))
  - **100** public (**120** total) Capstone bridge proofs
  - **573** public (**750** total) end-to-end Desktop proofs
  - **106** extracted Layer-0 declarations
  - **1,932** negative MIR exploit tests (`1,058` x86-64 + `874` AArch64)
  - **200k-step** differential fuzzer

![AlienOS vs. Linux: 1:1 Real-Time Bare-Metal /dev/kvm Boot Comparison](docs/assets/alien-os-metal-boot-showcase.gif)

*1:1 real-time bare-metal `/dev/kvm` side-by-side comparison (`800x440`, [`render_metal_boot_gif.aln`](examples/alien_os/desktop_hw/render_metal_boot_gif.aln)): AlienOS boots its Ring-3 shell in **2.54 ms** (**0.28 ms** warm reset) and brings up its live `1280x800` VirtIO-GPU hardware desktop with TPM 2.0 CRB, Ring-0 Consent, and SAK Lock (**174 ms**, `8/8` scenarios) while a minimal `3.9 MB` Linux `7.1` kernel (`quiet`, `pci=off`, `acpi=off`, CMOS RTC emulated, `9.5 KB` `/init`) takes **1,257 ms** (**495x** slower; **330 ms** / **130x** slower post-decompression init alone) to reach text-only `/init`.*

![AlienOS Desktop Shell: Interactive T3-Wasm Capture](docs/assets/alien-os-desktop-showcase.gif)

*Live compiled `T3-Wasm` desktop capture (`640x400`, [`render_showcase_gif.aln`](examples/alien_os/desktop/render_showcase_gif.aln)) showing TCB Launcher, snap-tiled apps, Camera/Mic Consent overlays, `SecInspector`, and SAK lock teardown. More showcases: [Wireless v3+v4 Lab GIF](docs/assets/alien-os-wireless-showcase.gif) · [Verified Boot, Packages & Keystore GIF](docs/assets/alien-os-bpk-showcase.gif).*

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/os-kvm-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/os-kvm-1-light.svg"><img src="docs/assets/bench/os-kvm-1-light.svg" alt="AlienOS KVM HW-MMU: CR3+PCID IPC" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/os-kvm-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/os-kvm-3-light.svg"><img src="docs/assets/bench/os-kvm-3-light.svg" alt="AlienOS KVM HW-MMU: Fault and Respawn" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/os-den-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/os-den-1-light.svg"><img src="docs/assets/bench/os-den-1-light.svg" alt="AlienOS: 1,000 Domains Launch Time" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench/os-den-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/bench/os-den-3-light.svg"><img src="docs/assets/bench/os-den-3-light.svg" alt="AlienOS: 50k 4-Stage RPC Throughput" width="390"></picture>
</p>

**Start here:** **[Live Desktop](https://alienlang.github.io/alien/desktop/)** · **[Desktop Guide](docs/os-desktop.md)** · **[Live Microkernel](https://alienlang.github.io/alien/os/)** · **[App API](docs/os.md)** · **[KVM Boot](docs/os-boot.md)** · **[Lean 4 Proofs](docs/os-formal.md)**

**Alien** (pure `--caps none` capability-injected app: attenuates `root` to read-only, prints `etc/motd`, and verifies the kernel rejects writes):

```lisp
(import os :as os)

;; Pure capability-injected AlienOS app (--caps none, zero ambient authority).
(def read-motd ((ctx os/AppCtx)) -> os/OsProg
  (let ((root (os/os-bag-dir ctx "root"))
        (con  (os/os-bag-console ctx "console")))
    (cond
      ((null root) (os/os-exit 1 "missing root DirCap"))
      ((null con)  (os/os-exit 1 "missing ConsoleCap"))
      (t
       (os/os-let ((ro  (os/os-attenuate-ro root))
                   (f   (os/os-open-at ro "etc/motd" 1))
                   (txt (os/os-read f))
                   (_p  (os/os-println con txt)))
         (os/os-try (w (os/os-write f "tamper"))
           (if (os/osres-ok w)
             (os/os-exit 2 "unexpected write on RO handle")
             (os/os-exit 0 (cat "RO write denied: " (os/osres-err w))))))))))
```

**Rendered Rust** (`build/alien-render --lang rust`, semantics helper prelude elided):

```rust
use os as os;

/// Pure capability-injected AlienOS app (--caps none, zero ambient authority).
pub fn read_motd(ctx: os::Appctx) -> os::Osprog {
    let root = os::os_bag_dir(ctx, "root");
    let con = os::os_bag_console(ctx, "console");
    if root.is_none() {
        os::os_exit(1, "missing root DirCap")
    } else if con.is_none() {
        os::os_exit(1, "missing ConsoleCap")
    } else {
        // os-let: sequential kernel requests (exits 1 on capability denial)
        let ro = os::os_step(os::os_attenuate_ro(root));
        let f = os::os_step(os::os_open_at(ro, "etc/motd", 1));
        let txt = os::os_step(os::os_read(f));
        let _p = os::os_step(os::os_println(con, txt));
        let w = os::os_try(os::os_write(f, "tamper"));
        if al_truthy(&(os::osres_ok(w))) {
            os::os_exit(2, "unexpected write on RO handle")
        } else {
            os::os_exit(0, concat("RO write denied: ", os::osres_err(w)))
        }
    }
}
```

**Deep links:** [AlienOS App API & SDK](docs/os.md) · [Bare-Metal x86-64 Boot](docs/os-boot.md) · [Three-Layer Architecture](docs/designs/os/alien-os-design.md#2-three-layer-alienos-architecture) ·
[Typed Alien-S Layer-0 Primitives](docs/alien-s.md) · [Stateful Wasm32 Kernel](examples/alien_os/os_wasm_live.aln) · [IPC & Scheduler Benchmarks](bench/alien_os/README.md) ·
[Ring-0 `/dev/kvm`](bench/alien_os/kvm/README.md) · [Multi-Domain MMU `/dev/kvm`](bench/alien_os/kvm_md/README.md) · [SMP + VirtIO-Net](docs/designs/os/alien-os-smp-net.md) · [Lean 4 Proofs](docs/os-formal.md) · [1,000-Domain Density Benchmarks](bench/alien_os/density/README.md)

---

<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/alien-browser-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/alien-browser-banner-light.svg">
    <img src="docs/assets/alien-browser-banner-light.svg" alt="AlienBrowser: Capability-Isolated Browser and Pure AML" width="440">
  </picture>
</p>

## 9. Browser (AlienBrowser)

**AlienBrowser ([`lib/browser/`](lib/browser/))** is a pure-Alien, capability-isolated web and **AML (Alien Markup Language)** browser platform built for sub-millisecond rendering and machine-checked sandboxing.
It runs across **AlienOS**, native CLI/desktop hosts, **AlienTouch** shared UI, and zero-server `wasm32-web` embedding with zero ambient authority.

- **End-to-end rendering, cold load & tab isolation ([full benchmarks](bench/browser/README.md)):**
  - **98 us** full-fidelity 720p page render:
    - **2.27x** faster than C11 `-O3`
    - **2.85x** faster than Rust `-O3`
    - **13.5x** faster than Bun JSC
    - **16.6x** faster than Node V8
  - **9 us** dirty-tile repaint:
    - **1.22x** faster than flat C11/Rust
    - **3.33x-23.7x** faster than full-fidelity rivals
  - **191 us** cold `.amlb` first frame (**1.69x** faster than HTML5+CSS4)
  - **1 us** incremental relayout (**19x** faster than `19 us` full Legacy HTML5+CSS4 relayout)
  - vs Apple `WKWebView` across all 6 test pages on Apple M4 Pro:
    - **21.1x-23.2x** faster cold TTFR
    - **1.80x-2.24x** faster warm load
  - **0.37-0.93 ms** native 720p rendering on physical Galaxy S23 (Android 17 `arm64-v8a`, **9x-22x** under `8.33 ms` 120 Hz budget)
  - **3.27 ms** live QUIC HTTP/3 fetch-to-pixel (**5.1x** under one **16.67 ms** 60 Hz frame)
  - **7 us** idle tab recycle (**91 us** loaded, vs `124-509 us` OS process/VM teardown)
  - **57 ns** sandboxed `AMLV1` execution (**5.21x** V8, **8.42x** JSC)
  - **70 ns** Legacy JS `JBC` execution (**4.24x** V8, **6.86x** JSC)
- **Real-world web engine, HiDPI typography & zero-WebView apps:**
  - Forgiving HTML5 + CSS4 (2D Grid, Flexbox, `position: sticky`, 2D transforms, filters, `@media`/`@supports`, `var()`, gradients, shadows), inline SVG, forms, async Promise/rAF JS-DOM, and taint-isolated `CAP_CANVAS` 2D
  - Retina HiDPI TrueType typography, Unicode 16.0.0 BiDi, live Web Audio PCM playback, and pure-Alien PNG/JPEG/GIF/WebP/SVG/PDF + Brotli/Zstd/gzip codecs
  - Crash-atomic AlienFS OPFS storage, 4-peer Merkle sync, BM25 Omnibox, CORS/SRI/CSP3, and IP-pinned TLS 1.3 / HTTP/2 / HTTP/3
  - Zero-import in-tab Wasm32 sandbox (`CAP_WASM`) and native zero-WebView iOS/Android app (`14.1 KiB` gz9 ARM64 Mach-O, **20%** smaller than Clang `-O2`)
- **Formally verified, fuzz-hardened & live zero-import Wasm32 browser:**
  - **850** public (**871** total) Lean 4.36.0 security proofs (`0 sorry`, zero skipped proof steps inside Lean; combining extracted pure guards and hand-written abstract security models in [`verify_sec_theorems.lean`](lib/browser/verify_sec_theorems.lean))
  - **25.0M** differential fuzz trials across a **180-page** corpus
  - **285** conformance & snapshot checks (`69` WPT CSS reftests, `24` html5lib, Acid2, `191` layout snapshots)
  - **1,729** adversarial security assertions (`1,375` core + `354` V18)
  - **308.3 KiB** gz9 (`754.1 KiB` raw, **0** imports, **0** polymorphic runtime fns) cold boot for the [Live Retina Wasm32 Browser](https://alienlang.github.io/alien/browser/) (**70.3%** gz smaller than Full)
  - **274.0 KiB** gz9 (`676.4 KiB` raw) dedicated 64 MiB image-decode sandbox
  - **76.3 KiB** gz9 (`187.3 KiB` raw, **13.6x** smaller than Full) Ultra-Slim Core profile ([demos](examples/alien_browser/README.md))

<p align="center">
  <img src="docs/assets/alien-browser-showcase.gif" alt="AlienBrowser Obsidian Bioluminescence and Glacial Porcelain live-rendered showcase GIF" width="640"><br>
  <em>Live-rendered AlienBrowser showcase (Obsidian Bioluminescence dark &amp; Glacial Porcelain light themes, smooth scrolling, real JS-DOM click execution, and Shield Inspector; rendered natively via <code>examples/alien_browser/render_showcase_gif.aln</code>).</em>
</p>

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/browser/browser-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/browser/browser-1-light.svg"><img src="docs/assets/browser/browser-1-light.svg" alt="AlienBrowser: 720p Full-Fidelity Paint" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/browser/browser-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/browser/browser-2-light.svg"><img src="docs/assets/browser/browser-2-light.svg" alt="AlienBrowser: AML vs Legacy Pipeline" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/browser/browser-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/browser/browser-3-light.svg"><img src="docs/assets/browser/browser-3-light.svg" alt="AlienBrowser: Tab Isolation Recycle" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="docs/assets/browser/browser-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="docs/assets/browser/browser-4-light.svg"><img src="docs/assets/browser/browser-4-light.svg" alt="AlienBrowser: Sandboxed Reactivity" width="390"></picture>
</p>

**Start here:** **[Live Wasm Browser](https://alienlang.github.io/alien/browser/)** · **[AlienBrowser User Guide](docs/browser.md)** · **[Demos & Source](examples/alien_browser/README.md)**

**AML Page** (zero ambient authority, from [`examples/alien_browser/os_shell_browser_demo.aln`](examples/alien_browser/os_shell_browser_demo.aln)):

```lisp
(aml 1
  (head
    (title "AlienOS Shell Page")
    (caps none)
    (theme (style r (bg #0e1116) (fg #e6edf3) (pad 12px))))
  (view
    (page :style r
      (h1 "Launched from AlienOS")
      (p "Zero ambient authority."))))
```

Dual-serve `.amlb` / `.aml` / safe HTML5 from one **AlienWeb** or **AlienMVC** handler via `(waml/aml-dual-serve-response req-headers aml-doc html-fallback 1)` ([`docs/browser.md`](docs/browser.md#dual-serve-with-alienweb--alienmvc)).

**Deep links:** [AlienBrowser User Guide](docs/browser.md) · [Architecture Spec](docs/designs/web/alien-browser-design.md) · [AML vs Legacy & 5-Engine Benchmarks](bench/browser/README.md) ·
[Interactive Wasm32 & AlienMVC Demos](examples/alien_browser/README.md) · [Lean 4 Security Proofs](lib/browser/verify_sec_theorems.lean)

---

## Quickstart

On a machine with a prebuilt `build/alien-compiler` (or run `make bootstrap` once on a fresh Linux x86-64 or macOS Apple Silicon host):

```bash
make all          # Build self-hosted alien-compiler (Stage-2 == Stage-3 fixed point) + all 17 native tools
make examples     # Compile & run the 6 core examples
make test         # Run all 24 test phases + tool self-tests (zero Python)
make check        # Full gate: test + examples + formal proof verification
```

---

## Documentation

**Core Language**
- **[Language Intro](docs/language-intro.md):** Walkthroughs, execution/checking continuum, AIR overview, [How Alien Is Built](docs/how-alien-is-built.md), and Quickstart.
- **[Language Guide](docs/language-guide.md):** Syntax, static typing, ADTs, traits, records, affine `!T`, arenas, and macros.
- **[Why Alien Is Fast](docs/why-alien-is-fast.md):** Architecture survey covering the AIR/MIR compiler, ACR concurrency, stdlib, all 9 pillars, and honest ceilings.
- **[API & Builtins Reference](docs/api-reference.md):** Builtins, collections, SIMD vectors, actors, and [`lib/`](lib/) index.
- **[Agent Skills Playbook (`skills/alien/SKILL.md`)](skills/alien/SKILL.md):** Ready-to-load open-standard playbook for external AI coding agents covering `.aln` idioms, low-GC FBIP, Big-O discipline, formal verification, and benchmarking.
- **[CLI & Tooling](docs/cli-and-tooling.md):** CLI flags, warm daemon, `.xao` linker, 10-syntax `alien-render` (Alien-H first), `alien-fmt`, LSP, and flamegraph.
- **[Concurrency & ACR](docs/concurrency-guide.md):** Pure fork-join (`par-let`, `pmap`, `pfold`), actors, and `--acr` green actors ([ACR Reference](docs/acr.md)).
- **[OpenTelemetry (`--otel` & `lib/otel/`)](docs/otel.md):** Zero-cost compile-time tracing (`!trace`), pure W3C context/baggage, OTLP/HTTP & OTLP/gRPC exporters, and 214 public Lean 4 proofs ([Design](docs/designs/web/alien-otel-design.md)).

**Stack Pillars**
- **[Alien-ML](docs/ml.md)**, **[AlienServe](docs/ml-serve.md)**, **[AlienEmbed](docs/ml-embed.md)**, **[AlienFSM](docs/ml-fsm.md)** & **[RecSys](docs/ml-recsys.md):** Autodiff, direct PTX 7.x GPU kernels, distributed training, zero-KV embeddings, constrained decoding, and LLM serving.
- **[AlienTouch](docs/touch.md)**, **[Mobile FAQ](docs/touch-faq.md)** & **[Native Codegen](docs/designs/touch/touch-native-codegen.md):** iOS UIKit, Android Views, Web/PWA, `AMBC v1` hot reload, and SwiftUI/Compose codegen.
- **[Mobile Media](docs/media.md)** & **[AlienAudio DSP](docs/audio-dsp.md):** Zero-dependency PNG/WebP/JPEG/GIF codecs and AVX2/NEON/Wasm32 real-time audio DSP.
- **[AlienGames](docs/games.md):** Deterministic 2D/3D Wasm32 & mobile game SDK with sub-frame live coding.
- **[AlienWeb](docs/web.md)** & **[AlienMVC](docs/mvc.md):** Zero-C HTTP/1.1/2/3, TLS 1.3, `ALNR` RPC, `SafeHtml`, and compile-time MVC.
- **[AlienDB](docs/db.md)** & **[AlienDB Mobile](docs/db-mobile.md):** Embedded-to-Raft AlienQL database, `mmap` storage, HNSW vectors, and Web OPFS sync.
- **[AlienDW](docs/dw.md):** Columnar lakehouse, `io_uring` Parquet, `AlienDW-Lite` Wasm, and GPU OLAP.
- **[AlienOS](docs/os.md):** Capability OS SDK, [Desktop](docs/os-desktop.md), [Wireless](docs/os-wireless.md), [KVM Boot](docs/os-boot.md), [SMP + Net](docs/designs/os/alien-os-smp-net.md), and [Formal Proofs](docs/os-formal.md).
- **[AlienBrowser](docs/browser.md):** Capability-isolated AML & HTML5/CSS4 browser ([Design](docs/designs/web/alien-browser-design.md)).

**Verification, Security & Internals**
- **[Translation Validation (`--verify-compile`)](docs/translation-validation.md):** Per-compile Lean 4.36.0 compiler-refinement certificates for x86-64, AArch64, and Wasm32 (`build/alien-tv`, `make verify-tv` **155** public / **431** total + `make verify-tv-x86` **331** public / **823** total + `make verify-tv-validators` **367** public / **475** total = **853** public / **1,729** total Init-only theorems, `make test-tv`, `0 sorry`, zero skipped proof steps inside Lean).
- **[Verification & Security](docs/verification-and-security.md):** Plain-English formal verification, caught bugs, `--verify-native`, Lean 4 extraction, and sandboxes.
- **[Verified Privacy](docs/privacy.md):** Progressive L0-L4 privacy policies, durable erasure, and Lean 4 certificates.
- **[Cryptography](docs/cryptography.md):** FIPS 203/204/205 PQC, TLS 1.3, `SecretSlot`, and `crypto_safe` (*not externally audited or FIPS 140-3 validated; [Audit Scope](docs/designs/crypto/crypto-audit-scope.md)*).
- **[Multi-Target & C-ABI](docs/multi-target.md):** All 12 canonical targets (10 hosted native/Wasm + 2 freestanding), FFI v2, C99 headers, XCFrameworks, and AARs.
- **[Benchmarks & Charts](docs/benchmarks.md):** Complete auto-updated scorecards, SVGs, and raw JSON links across every pillar.
- **[Daily Changelog](docs/CHANGELOG.md):** One-page-per-day summaries of features, performance wins, bug fixes, and formal verification milestones since Alien's initial public release (`2026-12-02`).
- **[Compiler Internals](docs/internals.md)**, **[AIR Spec](docs/air.md)**, **[Alien-S](docs/alien-s.md)** & **[Debug Info](docs/debug-info.md):** 261-module compiler internals, IR, `-O1`/`-O2` passes, GC, and DWARF 4.
---

## Repository Layout

- [`src/`](src/): 261 Stage-0 compiler sources (`241` core + `20` ACR `xa_acr_*.aln`) + build-time `build/xa_compiler_all.aln` (via `make assemble`).
  - Frontend, AIR, Alien-S runtime/PAL, object writers, x86-64/AArch64/`wasm32` backends, and stdlib.
- [`tools/`](tools/): 17 self-hosted native tools (`alien`, `alien-link`, `alien-opt`, `alien-lean`, `alien-verify`, `alien-fmt`, `alien-ir-verify`, `alien-render`).
  - Plus `alien-eval`, `alien-air-eval`, `alien-fuzz`, `alien-test`, `alien-run`, `alien-runner`, `alien-mvc`, `alien-pkg`, `alien-tv`.
  - Also holds [`tools/scripts/`](tools/scripts/), [`tools/aln/`](tools/aln/README.md), sharded tool sources, [`tools/ci/`](tools/ci/), and the C11 bootstrapper ([`tools/bootstrap/`](tools/bootstrap/)).
- [`lib/`](lib/): Core libraries ([`macros.aln`](lib/macros.aln), [`result.aln`](lib/result.aln), [`result_io.aln`](lib/result_io.aln)) and 60 ACR modules (`lib/acr_*.aln`).
  - [`lib/`](lib/README.md) (`2,000+` `.aln` modules): [`db/`](lib/db/), [`db_mobile/`](lib/db_mobile/), [`web/`](lib/web/), [`mvc/`](lib/mvc/), [`touch/`](lib/touch/), [`ml/`](lib/ml/), [`ml_mobile/`](lib/ml_mobile/), [`audio_rt/`](lib/audio_rt/), [`game/`](lib/game/), [`dw/`](lib/dw/), [`browser/`](lib/browser/), [`privacy/`](lib/privacy/), [`otel/`](lib/otel/), [`surface/`](lib/surface/), [`series/`](lib/series/), [`stats/`](lib/stats/), [`num/`](lib/num/), [`text/`](lib/text/), [`doc/`](lib/doc/), [`data/`](lib/data/), [`os/`](lib/os/), [`store/`](lib/store/), [`query/`](lib/query/), [`devtools/`](lib/devtools/), [`compress/`](lib/compress/), [`jtools/`](lib/jtools/).
- [`ext/`](ext/): Native and web host runtime adapters for Alien-ML (`ext/ml/`, [`ext/ml_mobile/`](ext/ml_mobile/)), AlienTouch (`ext/touch/`), AlienDB Mobile ([`ext/db_mobile/`](ext/db_mobile/)), Mobile Media ([`ext/media_mobile/`](ext/media_mobile/README.md)), real-time audio ([`ext/audio_rt/`](ext/audio_rt/), [`ext/audio_rt/web/`](ext/audio_rt/web/README.md)), and AlienGames (`ext/game/`).
- [`examples/`](examples/): 6 core demos (`make examples`), 18 Alien-ML, 11 AlienTouch, AlienWeb, AlienOS ([`examples/alien_os/`](examples/alien_os/README.md)), real-time audio ([`examples/audio_rt/`](examples/audio_rt/README.md)), and AlienGames (`examples/games/`).
  - Plus AlienBrowser ([`examples/alien_browser/`](examples/alien_browser/README.md)) and [`AlienPic`](examples/alienpic/README.md) ([`examples/alienpic/`](examples/alienpic/)).
- [`docs/`](docs/): Stack guides, references, architecture specs, benchmark SVG/GIF assets ([`docs/assets/`](docs/assets/)), and curated rendered example views ([`docs/rendered/`](docs/rendered/README.md)).
- [`bench/`](bench/): 7-language Mini-Alien (`make bench`), 6-language ACR concurrency ([`bench/acr/`](bench/acr/)), multi-language suites ([`bench/awfy/`](bench/awfy/README.md), [`bench/rattle/`](bench/rattle/README.md)), and proof suites ([`bench/verify/`](bench/verify/)).
  - Stack suites: [`bench/db/`](bench/db/), [`bench/db_mobile/`](bench/db_mobile/), [`bench/web/`](bench/web/), `bench/touch/`, [`bench/media/`](bench/media/README.md), [`bench/ml/`](bench/ml/), [`bench/ml_mobile/`](bench/ml_mobile/), [`bench/dw/`](bench/dw/), [`bench/alien_os/`](bench/alien_os/), [`bench/browser/`](bench/browser/README.md), [`bench/audio_rt/`](bench/audio_rt/README.md), [`bench/games/`](bench/games/), [`bench/otel/`](bench/otel/README.md).
- [`tests/`](tests/): 24-phase compiler/runtime suite ([`tests/regress/`](tests/regress/)) and per-pillar test, fuzz, and chaos suites.
  - Subsystem suites including `tests/{acr,audio_rt,browser,compiler,crypto,db,db_mobile,dw,game,media,ml,ml_mobile,multi_target,mvc,otel,touch,web}/`.
- [`skills/`](skills/): Standard Agent Skills playbook ([`skills/alien/SKILL.md`](skills/alien/SKILL.md)) for external coding agents authoring `.aln` code.
- [`AGENTS.md`](AGENTS.md): Compiler invariants, coding best practices, file/function size caps, documentation routing, and review policy.
- [`CONTRIBUTING.md`](CONTRIBUTING.md): Contribution guidelines, open-source scope, and dual-licensing terms (`MIT OR Apache-2.0`).
- **[`alienlang/alien-sci`](https://github.com/alienlang/alien-sci):** Sibling repository for `112` specialized scientific and engineering suites and libraries extracted from core `alien` (`lib/series/` redirect stub points here).

---

## License

Alien is dual-licensed under the [MIT License](LICENSE-MIT) or the [Apache License, Version 2.0](LICENSE-APACHE), at your option (`MIT OR Apache-2.0`), except for prior external contributions noted as MIT-only and third-party files that retain their original notices. See [`CONTRIBUTING.md`](CONTRIBUTING.md) for contribution terms, prior MIT-only contributor notices, and third-party notices.
