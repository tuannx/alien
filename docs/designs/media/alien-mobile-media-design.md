# Alien Mobile Media Design: Memory-Safe Codecs and Camera Pipelines

Status: **Approved, v1** (unanimous 3-way adversarial review, `0C/0H/0M`).

Wave-gated reviewed addenda: PNG Phase P2 + deflate (W4), camera filter/YUV/admission/budget formulas (W5), H4 Wasm hook ABI (W6), VP8L decode (W7), VP8 lossy/WebP container/`ALPH`/animation (W8), VP8L & PNG encoders (W9), JPEG ([W10 Addendum](alien-mobile-media-jpeg-addendum.md)), EXIF/VP8 encode/SDK ([W11 Addendum](alien-mobile-media-w11-addendum.md)).

## 0. Scope and Ownership

- **Owned:** `lib/png*.aln`, `lib/webp*.aln`, `lib/image*.aln`, new `lib/media_*.aln`, `lib/gif_quant.aln` (maintenance only), `tests/media/`, `tests/data/media/`, `bench/media/`, `bench/verify/media/`, and media stdlib tests ([`png_test.aln`](../../../tests/stdlib/media/png_test.aln), [`image_test.aln`](../../../tests/stdlib/media/image_test.aln) , [`image_scale_test.aln`](../../../tests/stdlib/media/image_scale_test.aln) ,
  [`gif_webp_test.aln`](../../../tests/stdlib/media/gif_webp_test.aln) , [`gif_webp_hostile_test.aln`](../../../tests/stdlib/media/gif_webp_hostile_test.aln) ).
- **Kept stable:** Downstream consumers (`jpeg`, `gif*`, `bmp`, `qr_render`, `raster`, `raytrace`, `vision*`, `browser`). Untouched: `src/`, `lib/touch/`, `ext/touch/`, `lib/browser/`, `lib/deflate.aln` (hand-off in Section 6.4), crypto.
- **Announced shared wiring:** `Makefile` (`MEDIA_LEAN_FILES`, `VERIFY_DOMAIN_FILES`, `test-media`, `bench-media` ), [`tests/run_pkg_test.aln`](../../../tests/run_pkg_test.aln) , [`tools/xa_run_tests_lib.aln`](../../../tools/xa_run_tests_lib.aln) , [`tools/scripts/check-test-hygiene.aln`](../../../tools/scripts/check-test-hygiene.aln) , [`bench/verify/run_verify.aln`](../../../bench/verify/run_verify.aln) ,
  `docs/{benchmarks,cli-and-tooling,verification-and-security}.md`, [`bench/gif_webp/`](../../../bench/gif_webp/README.md) .

## 1. Goals

Make Alien's pure, memory-safe PNG/WebP codecs and camera pipelines faster than stock reference C libraries (libpng 1.6.59 + zlib 1.3.1, libwebp 1.6.0, libyuv) across x86-64, AArch64 (primary proxy: Apple Silicon macOS), and `wasm32`.

- **1.1 How goals are judged:** Each goal is measured and reported per platform and is met only where its job ran. G1-G4 primary platform: AArch64 Apple Silicon macOS, default scheduler (performance-core claims need recorded residency evidence); G5 needs an eligible AArch64 device (Sections 4.6, 9.3); x86-64 and `wasm32` are secondary, reported separately.
  Every number comes from `bench/media/` with byte-exact parity (or a tolerance declared before timing) under the Section 9 run contract. A **merge gate** must pass to land, a **target** is reported every wave until met, and a **stretch** goal never blocks.

### 1.2 Goals

- **G1 PNG decode (target):** Geomean `>= 1.10x` and every scored workload `>= 1.00x` vs libpng 1.6.59 + zlib 1.3.1 (API-default scored track + strict CRC track, pixel-exact; photos depend on Section 6.4 inflate hand-off).
- **G2 PNG encode (target):** Faster than libpng level 6, output `<= 2%` larger (requires W9 deflate encoder addendum).
- **G3 VP8L lossless WebP (target):** Decode stage 1 `<= 1.5x` of libwebp 1.6.0 -> stage 2 faster (identical RGBA); fast encode preset faster than libwebp preset 0 (`exact = 1`) at equal/smaller size (stretch).
- **G4 VP8 lossy WebP (stretch):** Bit-identical YUV planes + pinned RGB conversion vs libwebp (`<= 1.5x` -> faster).
- **G5 60 FPS camera pipeline (target):** 1080p NV21 -> RGBA -> 33-point 3D LUT -> contrast -> vignette -> 720p preview in `p50 <= 8.3 ms`, `p99 <= 16.6 ms` over 600 frames on eligible AArch64 device (requires Section 6.3 vector primitives + faster W6 LUT path).
- **G6 Safety (merge gate):** Totality, pre-allocation budgets, fuzzing, and Lean 4 proofs (Sections 7-8).
- **G7 Portability (merge gate):** Identical results across Section 9.5 release matrix.
- **Non-goals:** GIF codec redesign (beyond W11 decode-only split), AVIF/HEIC, GPU shaders, video.

## 2. Measured Baseline (x86-64, directional)

- **Method:** Shared AMD EPYC Genoa host (`taskset` 1 core, 3 rotated rounds, Alien `-O2` @ `69b03b567` vs Clang 23.1.3 `-O3` libpng 1.6.59 + zlib 1.3.1, Wuffs `0.4.0-alpha.12`, libwebp 1.6.0, libyuv `71532fd` ), fixtures derived from [`examples/alienpic/assets/photos/`](../../../examples/alienpic/assets/photos/) and [`docs/assets/showcases/touch-iteration-ios.gif`](../../assets/showcases/touch-iteration-ios.gif) , 100% byte-exact
  parity checked.
- **PNG decode & phases:** Alien trailed libpng `1.41x` (ui RGBA8 `10.0 vs 7.12 ms` ) to `2.00x-2.18x` (photo 1080p `83.8 vs 42.0 ms`, 12 MP `556.7 vs 255.5 ms`, Adam7 `114.8 vs 53.2 ms` ) to `3.38x` (palette8 `7.25 vs 2.14 ms` ); Wuffs ran `1.12x-2.34x` faster than libpng. Phase split: non-inflate/non-CRC remainder was `45%-61%` (`50.0 ms` on 1080p, dominated by Paeth on `1046/1080` rows), inflate `30.5 vs 26.0 ms`, CRC-32
  `2.83 vs 0.61 ms` (`4.7x` slower). Root causes in [`lib/png_filter.aln`](../../../lib/png_filter.aln) / [`paeth`](../../../lib/png_geom.aln#L139) / [`png-decode-direct-str`](../../../lib/png_filter.aln#L256) / [`unpack-plte-row`](../../../lib/png_filter.aln#L598) / [`zlib-decompress-limit`](../../../lib/deflate.aln#L1685) : temporary 8 B row strings, branchy Paeth, generic `bpp=1` path, per-row copies, per-pixel palette lookup, 4 KiB
  growing inflate buffer.
- **PNG encode & WebP:** PNG encode `1266 vs 686 ms` (1080p photo, `+1.47%` size); VP8L decode `145.4 vs 41.3 ms` (1080p photo, [`find-chunk`](../../../lib/webp_lossless_decode.aln#L17) , [`dispatch-tile`](../../../lib/webp_pixels.aln#L647) , [`codec-limits`](../../../lib/image_codec.aln#L23) , [`decode-pixels`](../../../lib/webp_pixels.aln#L917) ); VP8L encode `1.30x-2.51x` faster than libwebp preset 0 (`42.0 vs 98.3 ms`) but
  `2.00x-2.83x` larger (`5.33 vs 2.13 MB`).

### 2.6 Camera building blocks (1080p RGBA8)

Directional throughput vs libyuv (reused dest / fresh alloc): bilinear 1080p->720p Alien `46.1 ms` vs libyuv `0.70 / 1.64 ms`; box 1080p->480x270 `34.4 vs 0.30 / 0.50 ms`; RGBA->gray `12.2 vs 0.16 / 0.65 ms`; NV21->RGBA missing vs `0.34 / 1.99 ms`. Scalar C `-O3` tetrahedral 33-pt 3D LUT took `28.5 ms` (`~7.1 ms` on 4 cores), proving scalar Alien ([`image_ops`](../../../lib/image_ops.aln)
[`read-sample`](../../../lib/image_ops.aln#L53) /[`write-sample`](../../../lib/image_ops.aln#L59)/[`bilin-px-ch`](../../../lib/image_ops.aln#L386)) needs vector primitives for G5.

## 3. Design Principles

1. Pure `--caps none --strict-types` (zero FFI/raw pointers).
2. Exact fixed-point integer specs per kernel with pure oracles & Lean extraction.
3. Specialize hot formats (`bpp 1..4`) while retaining generic paths.
4. Stream/fuse only when measured faster with identical output.
5. Portable scalar/SWAR first; opt-in runtime vector primitives (Section 6).
6. Band-parallel determinism independent of band size/worker count.
7. Zero claims without reproducible `bench/media/` runs.

## 4. Architecture

- **4.1 Frame model (`lib/media_frame.aln`):** Backing `vec` of `u8-vec` + validated plane descriptors (`rgba8`, `bgra8`, `rgba8-premul` [from `premultiply` only], `rgb8`, `gray8`, `nv12`, `nv21`, `i420`, `yuv420-888` strides 1/2). Single validating constructor `frame-make` checks `FrameLimits`, plane spans, non-overlapping Y/U/V intervals, and slot union budget. `PipelineLimits` bounds working bytes & work units. `img/Image`
  conversions live in `media_image` so Wasm32 pipeline builds avoid importing `image`.
- **4.2-4.3 PNG decode Phase P1 (W2) & Phase P2 (W4 addendum):** W2 keeps inflate unchanged ([`zlib-inflate-png-slices`](../../../lib/png_zlib.aln#L1655), [`zlib-decompress-budget`](../../../lib/deflate.aln#L1903) , [`lib/png.aln`](../../../lib/png.aln) , [`lib/png_zlib.aln`](../../../lib/png_zlib.aln) , [`lib/store/crdt_rga.aln`](../../../lib/store/crdt_rga.aln) parity), validates `PngSpec` & `png-expected-bytes`, specializes `bpp 1..4` with
  `strbuf-push-u32!/u16!`, 4-lane SWAR Up/Average, branchless Paeth, image-level palette & 256-entry sub-byte LUTs, and immediate Adam7 scatter. W4 adds incremental streaming inflate (separate 32 KiB filtered-byte history) only if `>= 10%` faster on 12 MP.
- **4.4-4.5 WebP (W7-W9 addenda):** W7 unifies VP8L color-cache + multi-group Huffman fast loop, exact pre-allocation Huffman table bounds (CVE-2023-4863 class), and 12 MP support; W8 specifies RFC 6386 VP8 lossy decoder (bit-exact YUV + pinned C RGB), RFC 9649 container, `ALPH`, and bounded animation fold; W9 specifies staged VP8L & PNG encoders.

### 4.6 Camera pipeline (`lib/media_*.aln`, Wave 5)

All arithmetic is integer-exact:

- **`media_yuv`:** BT.601/BT.709 full & limited Q14 reference mode plus bit-exact libyuv-compatible BT.601 limited mode (nearest 2x2 chroma, odd-edge extend, alpha `255`).
- **`media_lut`:** `N in 2..65` Q8 (`0..65280`) tetrahedral 3D LUT (exact on identity & constant tables for all `N`); bounded Adobe `.cube` parser (`<= 4096 + 104 * N^3` B, `<= 32 MiB`).
- **`media_resize`:** Fixed horizontal->vertical pass order (Q8 16-bit intermediate), pixel-center clamp-to-edge bilinear (`Q14` weights) and exact integer-overlap area downscaling; pre-dispatch `FrameLimits` / `PipelineLimits` / 256 MiB single-`u8-vec` checks.
- **`media_filter` & `media_pipeline`:** Brightness/contrast/saturation, 3x4 color matrix, radial vignette LUT, coordinate-hashed deterministic grain (straight alpha untouched); even-row 4:2:0 band partitioning with deterministic serial (`media_pipeline`) and native-only parallel (`media_par` via `pmap-vec`, stock pool or `--acr`, explicitly labeled) executors.

## 5. Integration Hooks

- **H1 `media_decode/decode-image` (W5):** Sniffs PNG/static VP8L/JPEG/GIF/BMP under one `MediaLimits`, failing closed with `unsupported-budget` until per-format bounds land; normalizes 8-bit zero-copy, 16-bit via [`image-to-8bit`](../../../lib/image.aln#L256), and CMYK/YCCK via [`image-to-rgb`](../../../lib/image.aln#L286).
- **H2 camera presets (W5):** Versioned preset table (`none`, `warm-film`, `mono`, `vivid`, `vignette`).
- **H3 `media_decode/thumbnail` (W5):** Single-budget decode + area downscale.
- **H4 Wasm demo module (W6 addendum):** `wasm32-web` playground ABI.

## 6. Vector Strategy and Runtime Requests

Existing `u8-vec`/`bytes-*-at`/`strbuf-push-*`/`crc32c-*` builtins ([AIR passes](../../air.md#10-passes)) leave gaps addressed by general-purpose runtime requests (all codec logic stays in `lib/`):

### 6.2 Requests R1 to R3 and R5 to R7 (scalar runtime additions)

- **R1 (`u8-vec` word access):** Checked LE `u16`/`u32`/`u56` load/store, memmove `u8-vec` copy, and affine-in-place fill.
- **R2 (IEEE CRC-32):** `crc32-ieee-{str,u8-vec}` (hardware `PCLMULQDQ`/`CRC32`/`PMULL` when available).
- **R3 (Adler-32):** Canonical-state `adler32-update` + `adler32-combine`.
- **R5 (worker cap):** Process-scoped worker cap for stock `pmap-vec`.
- **R6 (Wasm32 serial parallel primitives):** See Section 6.5.
- **R7 (charged-capacity counter):** Test-only high-water backing capacity diagnostic.

### 6.3 Request R4 (generic byte-lane primitives)

General-purpose span primitives with pure `media_row` references and 3-target differential parity: wrapping byte add/sub, floor average, abs-diff/min/max, 256-entry byte LUT, 2/3/4-channel interleave/deinterleave & RGBA<->BGRA swizzle, widening signed MAC with rounding shift + saturation, and horizontal tap-weighted sums.

- **6.4 Deflate hand-off:** Shared improvements stay in [`lib/deflate.aln`](../../../lib/deflate.aln) (exact initial output cap, fused Adler-32/R3, multi-symbol literal table, incremental cursor, level-6 encoder hash-chain).

### 6.5 `wasm32` builds and the parallel pool

Single-threaded serial lowering of pure `pmap-vec`/`pfold`/`par-let`/`future` on `wasm32` (`R6`) landed in `931405f0d` and is verified across all 21 codec/camera tests in [`tests/media/wasm_parity_test.aln`](../../../tests/media/wasm_parity_test.aln) (`(wasm32-wasi | wasm32-web) x (simd | nosimd)`). Pure core shards (`png_geom`, `media_geom`, `media_frame`, `media_pipeline`) remain independent of `image` and parallel pools.

## 7. Safety and Robustness

### 7.1 Totality

Every public decoder and pipeline entry returns a `Result` for all well-typed inputs (fixed check order: container -> header -> limits -> data); unchecked helpers stay `def-`.

### 7.2 Budgets

Pre-allocation count-only preflights enforce input, chunk/block, raster, representation (`256 MiB` `u8-vec`, `33.5M` `vec`/`i64-vec`), linear work (`<= c1 * in + c2 * out_cap`), `.cube` (`<= 32 MiB`), and live working-memory bounds (validated against capacity telemetry and `R7`, tested across `64 MiB` inflate and `256 MiB` strip routing boundaries).

- **7.3-7.5 Fuzzing, oracles & runner:** Presubmit (`2,000` seeded structure-aware mutants/codec `< 60 s` ) and full (`100,000` mutants/codec) tiers; offline differential parity guarded via checked-in `<= 1 MiB` golden vectors (`tests/data/media/`) + opt-in `--oracles` against libpng/Wuffs/libwebp/libyuv (with explicit divergence manifest for tRNS masking & ancillary chunks); parallel isolated `tests/media/run_media_tests.aln`
  (`--fast`/`--full`, `[SKIP]` preserved).

## 8. Formal Verification Plan

### 8.1 Mechanism

`alien-lean` extracts pure integer `_typed` shards (`lib/png_geom.aln`, `lib/media_geom.aln`) into `bench/verify/media/MediaExtracted.lean`; hand-written theorems live in `bench/verify/media/MediaProofs.lean` (`0 sorry`, `#print axioms`, wired into `Makefile` `MEDIA_LEAN_FILES` / `VERIFY_DOMAIN_FILES` / `make verify`). `check-media-extraction.aln --check` enforces byte-exact extraction freshness without requiring `lean`.

- **8.2-8.3 Obligations (`P1..P8`) & not proved:** `P1` scanline bytes (`png-expected-bytes`), `P2` Adam7 bijection & scatter bounds, `P3` branchless Paeth equality over `0..255^3`, `P4` `image-check-dims` bounds, `P5` bilinear (`sum = 2^14`) & area (`sum = n_src`) tap bounds, `P6` `frame-make` plane row bounds, `P7` Alien YUV Q14 range & `<= 1` error, `P8` 3D LUT indices/weights (`sum = 256`)/identity exactness. Parser control flow, inflate/Huffman,
  SWAR, and runtime primitives are tested rather than proved.

## 9. Benchmark Suite (`bench/media/`)

- **9.1-9.2, 9.4 Runner, fixtures & results (`bench/media/run.aln`, modeled on [`bench/gif_webp/run.aln`](../../../bench/gif_webp/run.aln) ):** Fetches pinned SHA-256 C libs locally, runs ASan/UBSan before timing, enforces matched raster/scratch caps and allocator hooks (`png_create_read_struct_2`, `WebPSafeMalloc` ) with deterministic 6-step outcome classification, and pins fixture SHA-256s in `bench/media/results.json` + responsive SVGs (`gen_charts.aln
  --check` -> `BENCH:MEDIA` ).

### 9.3 Run contract per platform

Linux x86-64/AArch64: `taskset` pinned, load `< 0.10 * cpus`, CV `<= 3%`. Apple Silicon macOS: default scheduler, user-interactive QoS, 10 s warmup, CV `<= 3%`. Android: perf-core `taskset` where permitted. `wasm32` : Node & Bun / `wasi` & `web` reported separately. `qemu-aarch64` : correctness only. Native decode times resident compressed input -> resident decoded raster (incl. config/limits/`png_read_end`); G5 times resident NV21
-> resident RGBA preview (`<= 5%` CV).

### 9.5 Release matrix (G7)

- **Required merge jobs (no `[SKIP]`):** x86-64 Linux `-O1`/`-O2`/`GC64K`, AArch64 `-O2` (`qemu-aarch64` or native), `wasm32`, checked-in golden vectors (`<= 1 MiB`, incl. 65^3 YUV grid).
- **Publication & oracle jobs:** Native Apple Silicon macOS, native Android AArch64, pinned C oracle + sanitizer runs (`[SKIP]` withholds platform claim).

## 10. Wave Plan

- **10.1 Phase budgets for G1:** Unfiltering/assembly targets `50.0 -> 8.5 ms` (1080p photo), `16.5 -> 3.7 ms` (sticker), `5.07 -> 3.07 ms` (ui RGBA8), `328.8 -> 42.9 ms` (12 MP).

### 10.2 Waves

1. **W1:** `bench/media/`, tests, proof spike, Wasm32 check (`931405f0d`), [`png-decode-pixels-str`](../../../lib/png_filter.aln#L961) phase timing.
2. **W2:** PNG decode P1 + `png_geom` (`P1..P3`), `>= 1.20x` speedup gate, G1 on UI PNGs.
3. **W3:** Adopt R1/R2/R3 as landed.
4. **W4:** Inflate split into Wave 4A ([`alien-mobile-media-w4-addendum.md`](alien-mobile-media-w4-addendum.md)) and Phase P2 streaming.
5. **W5:** Camera pipeline (`media_yuv`/`lut`/`resize`/`filter`/`pipeline`/`par`), `media_geom` (`P4..P8`), H1/H3.
6. **W6:** Adopt R4 vector primitives + H4 Wasm demo + G5 target.
7. **W7-W9:** VP8L decode (W7), VP8 lossy/container/`ALPH`/animation (W8), VP8L & PNG encoders (W9).
8. **W10-W11:** Baseline DCT JPEG encoder ([W10 Addendum](alien-mobile-media-jpeg-addendum.md)) and EXIF auto-orient, VP8 lossy encode & mobile/web SDK ([W11 Addendum](alien-mobile-media-w11-addendum.md)).

- **10.3 Planned new files (all `<= 2,000` LOC / `<= 150` LOC/fn, 0 waivers):** `png_geom`, `media_{geom,frame,row,yuv,lut,resize,filter,pipeline,par,image,decode}`, `webp`.

## 11. Risks

Runtime request schedule slips (scalar/SWAR ships cleanly); inflate compiler bottlenecks; x86-64 vs phone divergence; libwebp/libyuv C-vs-SIMD rounding deltas; shared-file coordination; single-threaded `wasm32`.

## 12. Repository Rules Compliance

Strictly general-purpose OSS equivalents, flat `lib/{png,webp,image,media}_*.aln` naming, zero crypto edits, Wave R0 size caps, zero-orphan test & Lean `make verify` wiring, and same-commit benchmark/chart freshness.

## 13. Decisions

1. **Inflate location:** Shared `lib/deflate.aln` (Section 6.4); no private PNG inflater.
2. **Vector mechanism:** Generic byte-lane runtime primitives (Section 6.3); codec logic stays in `lib/`.
3. **Alpha:** Straight alpha by default; explicit `premultiply` returns distinct `rgba8-premul` format.
