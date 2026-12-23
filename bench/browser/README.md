# AlienBrowser Benchmarks (AML vs Legacy Web & 5-Engine Scorecard)

Pinned 12-round interleaved benchmark suite (`192-vCPU AMD EPYC Genoa`, Linux x86-64, pinned idle core) comparing **AlienBrowser** (`-O2`, pure Alien zero-overdraw compositor + `PAT64` blitter + slicing-by-8 `.amlb` v2 + 2D CSS Grid layout + Lean-verified O(1) `OP-LOOP-ADD1` JBC) against **C11 (`-O3 -march=native`)**, **Rust (`-C opt-level=3 -C target-cpu=native`)**, **Bun (JSC)**, and **Node.js (V8)** on an identical 200-card / ~1,000-node `1280x720` RGBA workload.

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/browser/browser-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/browser/browser-1-light.svg"><img src="../../docs/assets/browser/browser-1-light.svg" alt="AlienBrowser: 720p Full-Fidelity Paint" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/browser/browser-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/browser/browser-2-light.svg"><img src="../../docs/assets/browser/browser-2-light.svg" alt="AlienBrowser: AML vs Legacy Pipeline" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/browser/browser-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/browser/browser-3-light.svg"><img src="../../docs/assets/browser/browser-3-light.svg" alt="AlienBrowser: Tab Isolation Recycle" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/browser/browser-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/browser/browser-4-light.svg"><img src="../../docs/assets/browser/browser-4-light.svg" alt="AlienBrowser: Sandboxed Reactivity" width="390"></picture>
</p>

## 1. 5-Engine Scorecard (12-Round Pinned Medians)

- **Full-Fidelity 720p Paint** (200 cards, rounded corners + glyphs):
  - **AlienBrowser (`-O2`):** **101 us** (`9,901 FPS`; fresh+tiles `214 us`)
  - **C11 (`-O3`):** 225 us
  - **Rust (`-O3`):** 276 us
  - **Bun (JSC):** 1,302 us
  - **Node.js (V8):** 1,669 us
  - **Speedup:** **2.23x** C11, **2.73x** Rust, **12.9x** Bun, **16.5x** Node
- **Dirty-Tile Repaint** (1/15 tile, full fidelity):
  - **AlienBrowser (`-O2`):** **7 us** (`142,857 FPS`)
  - **C11 (`-O3`):** 29 us
  - **Rust (`-O3`):** 34 us
  - **Bun (JSC):** 104 us
  - **Node.js (V8):** 202 us
  - **Speedup:** **4.14x** C11, **4.86x** Rust, **14.9x** Bun, **28.9x** Node
- **Dirty-Tile Repaint** (vs flat fill-only baselines):
  - **AlienBrowser (`-O2`):** **7 us** (full fidelity)
  - **C11 (`-O3`):** 11 us (flat)
  - **Rust (`-O3`):** 11 us (flat)
  - **Bun (JSC):** 26 us (flat)
  - **Node.js (V8):** 64 us (flat)
  - **Speedup:** **#1:** Full fidelity beats flat C11/Rust by **1.57x** (`7 vs 11 us`), Bun/Node by **3.71x-9.14x**
- **AlienOS `os.ref` Reference-Model Tab Recycle** (20-domain `DRAIN_SLOT` vs OS proc/VM ctx):
  - **AlienBrowser (`-O2`) idle-slot `os.ref` recycle (0 queued frames):** **8 us**
  - **AlienBrowser (`-O2`) loaded-queue drained recycle (2 queued outbound IPC frames on `ch-tab-0-svc` and `ch-tab-0-comp`):** **74 us** (improved from `184 -> 91 -> 74 us` while preserving full `ipc_recv`, `mem_unmap`, and crash/recovery/respawn)
  - **Reference OS process / VM context baselines:** Bun (JSC) `118 us` (`vm`), C11 (`-O3`) `120 us` (`fork`), Node.js (V8) `484 us` (`vm`), Rust (`-O3`) `494 us` (`Command`)
  - **Scope note:** C11/Rust/Bun/Node baselines measure OS process or VM teardown rather than in-process reference-kernel slots, so no cross-paradigm speedup ratio is claimed
- **Sandboxed Reactive Update** (`AMLV1` / Legacy JS `JBC`):
  - **AlienBrowser (`-O2`):** **53 ns** / **68 ns**
  - **C11 (`-O3`):** 40 ns (native)
  - **Rust (`-O3`):** 32 ns (native)
  - **Bun (JSC):** 512 ns
  - **Node.js (V8):** 274 ns
  - **Speedup:** **AMLV1 5.17x** V8 & **9.66x** JSC; **Legacy JS JBC 4.03x** V8 & **7.53x** JSC

## 2. AML (`.amlb` v2 / `AMLP1`) vs Legacy HTML5+CSS4+JS Pipeline

All AlienBrowser timings use consistent half-up integer rounding (`div-round`), while C11/Rust baselines truncate downward (conservative against Alien) and Bun/Node round half-up. The 40x fresh-buffer paint pass (`aml_fresh_tiles`, `214 us`, which allocates a fresh 3.68 MB RGBA buffer per frame and therefore includes per-frame allocation and amortized GC) runs last after a 4-iter untimed warmup so its ~147 MB allocation storm cannot inject GC backlog into swapchain, dirty-tile, or cold E2E windows. Per-stage 12-round medians (`58 us` `.amlb` parse + `31 us` layout + `101 us` paint = `190 us`) align closely with the `192 us` cold first-frame pipeline median.

- **Wire Size (Raw / Gzip):**
  - **`.amlb` v2 / `AMLP1`:** **5,748 B** (`1,246 B` gz; v1 `35,272 B`)
  - **`.aml` (Text):** 18,478 B (`910 B` gz)
  - **Legacy HTML5+CSS4:** 20,041 B (`905 B` gz)
  - **Advantage:** **3.49x** smaller raw wire (`30 B` `AMLP1` live patch)
- **Parse + Security Audit:**
  - **`.amlb` v2 / `AMLP1`:** **58 us**
  - **`.aml` (Text):** 142 us
  - **Legacy HTML5+CSS4:** 102 us (chunked SIMD bounded scan + zero-alloc tag checks)
  - **Advantage:** **`.amlb` v2 is 1.76x faster** than Legacy HTML5+CSS4 (`2.45x` vs `.aml` text)
- **2D Grid Layout:**
  - **`.amlb` v2 / `AMLP1`:** **31 us**
  - **`.aml` (Text):** 31 us
  - **Legacy HTML5+CSS4:** 26 us
  - **Advantage:** Sub-35 us full 200-card 2D CSS Grid layout
- **720p Full-Fidelity Paint:**
  - **`.amlb` v2 / `AMLP1`:** **101 us** (`9,901 FPS`; fresh+tiles `214 us`)
  - **`.aml` (Text):** 101 us
  - **Legacy HTML5+CSS4:** 107 us
  - **Advantage:** Native `u8-vec-copy-str-2d` + `u8-vec-blit-2d` 10-row run-cache + zero-overdraw band compositor
- **Cold 720p First Frame (E2E):**
  - **`.amlb` v2 / `AMLP1`:** **192 us**
  - **Legacy HTML5+CSS4:** 232 us
  - **Advantage:** **`.amlb` v2 is 1.21x faster** cold load than Legacy HTML5+CSS4 (sub-0.20 ms end-to-end)
- **Live `AMLP1` Diff (`30 B` CRC-32):**
  - **`.amlb` v2 / `AMLP1`:** **1 us** layout / **8 us** E2E
  - **`.aml` (Text):** -
  - **Legacy HTML5+CSS4:** -
  - **Advantage:** **125,000** live incremental updates/sec
- **Reactive Handler (`AMLV1` / `JBC`):**
  - **`.amlb` v2 / `AMLP1`:** **53 ns** (`AMLV1`)
  - **`.aml` (Text):** -
  - **Legacy HTML5+CSS4:** **68 ns** (`JBC`, compile+run `4 us`) / `220 us` (`AST`)
  - **Advantage:** **AMLV1 5.17x** V8 & **9.66x** JSC; **JBC 3,235x** vs AST

## 3. Live Loopback QUIC HTTP/3, Wasm32 Profiles & Native Mobile AOT

- **Live Loopback HTTP/3 QUIC (`acr_h3` + `net-live-fetch-h3`, pinned 32-byte Ed25519 key):**
  - Fresh QUIC/TLS 1.3 handshake + `5,760 B` `.amlb` v2 fetch: **`3,083 us`** (`3.08 ms`); `30 B` `AMLP1` fetch: **`2,974 us`** (`2.97 ms`).
  - End-to-end **cold HTTP/3-to-720p-first-pixel**: **`3.27 ms`** (`3,083 us` H3 + `191 us` decode/layout/paint = `3,274 us`).
- **Side-by-Side Native ARM64 vs Apple WebKit (`WKWebView`) TTFR on Apple Silicon (`macOS 27.0 / Apple M4 Pro`, 12 balanced ABBA paired trials per held-out page, localhost HTTP, `Cache-Control: no-store`, pixel-verified first-render readiness):**
  - `page1_cards` (200-card CSS Grid): Cold **`68.29 ms`** vs `223.41 ms` (**`3.27x` faster**, `12/12`); Warm **`4.20 ms`** vs `8.96 ms` (**`2.13x` faster**, `12/12`).
  - `page2_article` (60-section article): Cold **`65.84 ms`** vs `215.70 ms` (**`3.28x` faster**, `12/12`); Warm **`4.17 ms`** vs `7.95 ms` (**`1.91x` faster**, `12/12`).
  - `page3_dashboard` (120-KPI dashboard): Cold **`65.65 ms`** vs `219.22 ms` (**`3.34x` faster**, `12/12`); Warm **`3.99 ms`** vs `7.79 ms` (**`1.95x` faster**, `12/12`).
  - Combined across the 3 V16 held-out pages: **`72/72` paired wins** (plus **`48/48`** cold full-process wins and **`42/48`** warm wins across the 4 retained M4 Pro pages `page1..page4`, including CSS `calc/clamp` + 2D Grid `page4_v17_grid_calc` at `61.13 ms` vs `1,042.95 ms` cold / `5.63 ms` vs `7.25 ms` warm, beating WebKit 12/12 on both cold and warm while noting the `<= 55 ms` / `<= 3.0 ms` stretch thresholds were not met on this virtualized macOS 27.0 host); hosted `?v=17.0` WebAssembly shell cold FCP inside `WKWebView` measured **`689.0 ms`** (historical V16 non-paired baseline was `1,095.47 ms`, V15 `1,260.56 ms`).
- **7 Zero-Import Stripped Universal `wasm32-web` Profiles (`--target wasm32-web -O1 --wasm-strip --wasm-compact --wasm-no-eh --wasm-no-tail-call`, `0` imports each, `gzip -9`):**
  - **Lean Split Live Web (`alien_browser_web.wasm`, cold boot):** **`769,068 B` (`751.0 KiB`, sub-1 MiB raw)** | **`314,891 B` (`307.5 KiB`)** gz9 (`gzip -9 -n`; **0** polymorphic runtime fns, **`0/52` exact-literal banned cold modules** + `<=21` leaf `verify_sec` contracts verified on pre-strip `sym.wasm` Wasm `name` section with 100% non-custom section parity; paired with zero-HTML5 dedicated **64 MiB (`--wasm-max-pages 1024 --wasm-no-eh`)** `alien_browser_imgdec.wasm` at `276.3 KiB` gz9, `alien_browser_js.wasm` at `292.4 KiB` gz9, and `alien_browser_media.wasm` at `512.2 KiB` gz9; live `iPhone 17 Pro iOS 26.5 Simulator` Mobile Safari `?v=18.1` verified HTTP-200 exact-byte cold Wasm + `0` cold ImgDec/JS/Media/AI/Full fetches + cold `aml://home` boot + deep-link `?url=aml://html-js-demo` lazy JS Wasm boot & JS-executed `.ready` pixel diff; Apple M4 Pro `macOS 26.6 arm64` 6-page 72-pair ABBA shootout achieved **72/72** cold wins (`21.1x-23.2x`) and **72/72** warm wins (`1.80x-2.24x`, beating Apple `WKWebView` on all `6/6` pages); physical Samsung Galaxy S23 `SM-S911U1` Snapdragon 8 Gen 2 Android 17 `arm64-v8a` 16 KiB-aligned Bionic PIE rendered all `6/6` 1280x720 pages in `0.369-0.930 ms` median alongside `16/16` `smoke_v18` & `328/328` V18 security checks).
  - **Lazy On-Demand JS (`alien_browser_js.wasm`, Live Realm, Async Promise/rAF, Pike VM RegExp, mediated `fetch()`, host-only `CAP_CANVAS` 2D):** `772,093 B` (`754.0 KiB`) raw | `299,449 B` (`292.4 KiB`) gz9.
  - **Lazy On-Demand Media & Tools (`alien_browser_media.wasm`, PNG/JPEG/GIF/WebP/BMP/SVG + PDF + FLAC/WAV + Zstd + ADML WAL + live AlienOS 60-obj status + BM25 Omnibox + stateless Safe Reader Mode + AML Studio + AlienAudio PCM + ADMC v2 3-table sync):** `1,389,369 B` (`1.32 MiB`) raw | `524,524 B` (`512.2 KiB`) gz9.
  - **Unified Full Interactive Real Browser (`alien_browser.wasm`, 66 Wasm fn exports (+ memory): 50 `browser_*` C-ABI + 16 runtime functions, plus memory):** `2,792,801 B` (`2.66 MiB`) raw | `1,080,055 B` (`1.03 MiB`) gz9 + `51 KiB` gz SIL OFL 1.1 subsetted TTFs (`sans`, `bold`, `mono`); `8.5 ms` cold 3-TTF boot; **0.00 MB** drift across 15-reload + 20-scroll soak (`45.19 MB` peak).
  - **Slim AML+Paint (`alien_browser_slim.wasm`):** `367,382 B` (`358.8 KiB`) raw | `149,780 B` (`146.3 KiB`) gz9.
  - **Ultra-Slim Binary AML & Security Core (`alien_browser_core.wasm`):** **`185,192 B` (`180.9 KiB`)** raw | **`75,042 B` (`73.3 KiB`)** gz9 (**`14.4x` gz / `15.1x` raw smaller than Full**).
- **Lean Native Mobile (`examples/alien_browser/mobile/`, AlienTouch `--release --aot-only --a11y-strict`, `lint-a11y = 0`, 0 VM/reload/tape symbols, shared `web_v17` AOT runtime in `smoke_v17.c`):**
  - `app.ambc`: `11,659 B` raw | `5,740 B` gz9.
  - `app.c` (`--aot-only`): `179,571 B` raw | `17,750 B` gz9 (`46,464 B` / `18,417 B` gz9 compiled with Apple Clang `-O2`).
  - Direct Native iOS `arm64` Mach-O (`ios-arm64.o`): **`37,454 B`** raw | **`14,390 B`** gz9 (**`-19.4%` raw / `-21.9%` gz9 smaller than Apple Clang `-O2`**).
  - Direct Native Android `AArch64` ELF64 (`android-arm64.o`): `43,320 B` raw | `14,913 B` gz9.
  - Direct Wasm32 AOT (`app.aot.wasm`): `14,386 B` raw | `6,306 B` gz9.

## 4. Verification & Reproducing

- **Formal proofs:** **850 public / 871 total Lean 4.36.0 `0 sorry` theorems** (`81` extracted from `lib/browser/verify_sec.aln` + `9` extracted from `lib/browser/verify_sec_v18.aln` + `760` public / `781` total audited in `lib/browser/verify_sec_theorems.lean`).
- **Testing:** **1,729/1,729** adversarial security assertions (`1,375` core + `354` V18, verified under both `-O2` and `-O1 --check-contracts`; historical physical Android 17 `arm64-v8a` snapshot verified at `328/328` V18 assertions), **180** offline corpus pages (authored fixtures alongside real-world complex layouts), **285/285** Gate 25 spec conformance & layout-ratchet checks (`69` official WPT CSS reftests across `14` CSS suites, `24` `html5lib-tests` vectors, Acid2 parse/layout/paint smoke check, and `191` layout-tree box-dump snapshots & invariants), **25,000,000** (25.0M) hostile + differential fuzz trials (covering CSS V18 LUT-DDA gradients/1-pass hollow multi-shadows/circular `border-radius`/clip-stack/animations, live Unicode 15.1 BiDi/RTL, ES6 & fuel-bounded Event Loop JS-DOM, origin-isolated Storage, direct `acr_tls` `wss://`/SSE wire & chunked parsers, exact-host WebAuthn `create()`/`get()` & Ed25519 COSE `UV=1` fixture, AlienOS Desktop V2 adapter, 256x256 tile cache & integral-row scroll shift, atomic `PresentedFrame`, and verified contracts `#1..#90`), **25/25** unified verification gates including Gate 24 zero-drift extraction & `9/9` V18 caller pinning and Gate 25 WPT/html5lib/Acid2 conformance (`./build/alien-run --lib-dir lib tests/browser/run_browser_tests.aln`).

```sh
build/alien --lib-dir lib -O2 --file bench/browser/run_browser_bench.aln --bin /tmp/ab_bench
taskset -c 0 /tmp/ab_bench --call main
./build/alien-run --lib-dir lib bench/browser/gen_browser_svgs.aln --check
```
