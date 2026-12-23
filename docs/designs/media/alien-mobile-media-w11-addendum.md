# Alien Mobile Media W11 Addendum: Unified Safe EXIF Auto-Orient, Opt-In VP8 Lossy WebP Encoder, Lean Proofs P15..P16, and Embeddable Mobile/Web SDK (`ext/media_mobile/`)

- **Status:** approved (v7) after 3-way adversarial design review (0C/0H/0M).
- **Parent design & scope amendment:** [`docs/designs/media/alien-mobile-media-design.md`](alien-mobile-media-design.md) (Sections 1.2, 4, 5 H1, 6.3, 7, 8, 9, 10.2, 10.3) and [`docs/designs/media/alien-mobile-media-jpeg-addendum.md`](alien-mobile-media-jpeg-addendum.md). Indexed in [`docs/README.md`](../../README.md).
  This addendum amends `docs/designs/media/alien-mobile-media-design.md` Non-goals, Goals, and Section 10.2 to add Wave 11: unified EXIF orientation & packed-frame `D4` auto-orient, opt-in pure-Alien VP8 lossy WebP keyframe encoding, Lean proofs P15..P16, and the modular `ext/media_mobile/` embeddable C11/iOS/Android/Web SDK.
- **Zero `src/` compiler or runtime edits:** Wave 11 builds strictly on the shipped compiler (`--lib --out-obj --strict-types --strict-c-abi --lib-prefix`), runtime (`ffi-read-bytes`, `ffi-write-bytes`, R4 SIMD builtins), Wasm32 backend, and Waves 1-10 codecs.

---

## 1. Modular File Architecture, Consolidation & Strict Opt-In Isolation

Every new and modified `.aln` file obeys Wave R0 caps (`<= 2,000` LOC per file, `<= 150` LOC per `def`/`def-`), compiles cleanly with `--caps none --strict-types` (except the four thin opt-in `!ffi` entry shims `lib/media_ffi_*_{native,wasm}.aln`), and passes `./build/alien-fmt --check`.

- **Clean decode-only splits (zero transitive edges to any enumerated prohibited encoder or camera-pipeline module, zero breaking changes to existing callers):**
  - **`lib/png_decode.aln`:** Extracts PNG decode out of `lib/png.aln` with ZERO import of `lib/png_enc.aln`. Existing `lib/png.aln` re-exports `lib/png_decode.aln` + `png-encode-raw`.
  - **`lib/gif_decode.aln`:** Extracts GIF decode out of `lib/gif.aln` with ZERO import of `lib/gif_encode.aln` (`lib/gif_quant.aln`). Existing `lib/gif.aln` re-exports `lib/gif_decode.aln` + `gif-encode*`.
  - **`lib/bmp_decode.aln`:** Extracts BMP/PNM decode out of `lib/bmp.aln` with ZERO `bmp-encode`/`pnm-encode` functions. Existing `lib/bmp.aln` re-exports `lib/bmp_decode.aln` + `bmp-encode*`/`pnm-encode*`.
  - **`lib/media_decode_core.aln`:** Extracts `MediaLimits`, `DecodedMedia`, `decode-image-raster-limits-only-opts`, and `decode-image-raster-limits-only` out of `lib/media_decode.aln`, importing `png_decode`, `webp`, `jpeg`, `gif_decode`, `bmp_decode`, `media_exif`, `media_frame`, and `media_image`.
    It has zero transitive edges to the prohibited encoder or camera-pipeline modules listed below (`lib/image_pnm.aln` and `lib/image_ops.aln` remain pre-existing shared dependencies of `lib/image.aln`, incurring `0 B` net bloat from Wave 11). Existing `lib/media_decode.aln` re-exports `media_decode_core` plus `thumbnail` (which imports `media_resize`).
- **Four thin opt-in FFI entry shims (matching `ext/db_mobile/` native vs zero-import Wasm32 split):**
  - `lib/media_ffi_decode_native.aln` & `lib/media_ffi_full_native.aln`: Native `--out-obj --lib --strict-types --strict-c-abi --lib-prefix amm_` entrypoints using `(extern-c amm_host_alloc ...)` for single-pass C-owned output allocation.
  - `lib/media_ffi_decode_wasm.aln` & `lib/media_ffi_full_wasm.aln`: **Zero-import Wasm32** (`--target wasm32-web --lib --strict-types --strict-c-abi`, ZERO `(extern-c ...)` declarations) writing strictly into caller-owned pre-allocated exchange buffers.
- **Consolidate & reuse first:**
  - `lib/media_exif.aln` is the single canonical TIFF IFD0 orientation parser; `jpeg_color/parse-exif-orientation` delegates directly to `lib/media_exif.aln`.
  - `lib/webp.aln` adds `exif-start` / `exif-end` to `RiffLayout` and exports `(webp-parse-riff-layout (data str) (lim ic/CodecLimits) (max-frames i64)) -> (res/Result RiffLayout str)`, reused directly by `exif-webp-orientation-opts` and `media_decode_core` (zero duplicated RIFF walker).
  - `lib/media_frame.aln` (`frame-orient`) and `lib/image.aln` (`image-apply-orientation`) share the single pure `D4` mapping in `lib/media_exif_geom.aln`.
  - `lib/webp_vp8_enc.aln` reuses Wave 8's shared tables and predictors (`lib/webp_vp8_tables.aln`, `lib/webp_vp8_pred.aln` including 8-arg `vp8-dequant-factors`, `vp8-wht-off!`, and `vp8-idct-add-16!`).
- **Strict opt-in isolation (full transitive closure + exact Wasm32 export allowlist + unstripped link audit):**
  - All **14** decode-only roots (`png_decode`, `gif_decode`, `bmp_decode`, `webp`, `webp_lossless_decode`, `webp_vp8_decode`, `jpeg`, `jpeg_scan`, `jpeg_color`, `media_exif_tiff`, `media_exif`, `media_decode_core`, `media_ffi_decode_native`, `media_ffi_decode_wasm`) have **ZERO** transitive edges to ANY prohibited module.
    `lib/webp_lossless.aln` is preserved as the backward-compatible facade re-exporting `webp_lossless_decode` + `webp_encode`, so it is not a decode-only root.
    The prohibited modules are `lib/png_enc.aln`, `lib/gif_encode.aln`, `lib/gif_quant.aln`, `lib/bmp.aln`, `lib/webp_encode*.aln`, `lib/jpeg_enc*.aln`, `lib/jpeg_fdct.aln`, `lib/webp_vp8_enc*.aln`, `lib/media_lut.aln`, `lib/media_pipeline.aln`, `lib/media_filter.aln`, `lib/media_resize.aln`, and `lib/media_ffi_full_*.aln`, enforced by full transitive closure in `check-media-extraction.aln`.
  - **Exact Wasm32 export allowlist (matching the 14 runtime helpers emitted unconditionally by `src/xa_be_wasm.aln:2136-2172`):**
    - Compiler runtime helper set (14 exports): `alien_wasm_alloc`, `alien_wasm_free`, `alien_wasm_reset`, `alien_abi_version`, `alien_last_error`, `alien_wasm_gc_stress`, `alien_wasm_gc_stress_count`, `alien_out_ptr`, `alien_out_len`, `alien_out_reset`, `alien_exit_code`, `alien_lib_init`, `alien_lib_thread_detach`, `alien_lib_shutdown`.
    - `alien_media_decode.wasm`: `memory` + 14 runtime helpers + `amm_profile_level`, `amm_wasm_exif_orient`, `amm_wasm_decode`, `amm_wasm_last_error_len`, `amm_wasm_last_error_copy` (`20` exact exports).
    - `alien_media_full.wasm`: adds ONLY `amm_wasm_encode` and `amm_wasm_camera_grade` (`22` exact exports).
    - Unstripped `wasm32-wasi`, `wasm32-web`, and native `.o` decode-only artifacts audited via `nm` / Wasm `name` + `export` + `data` checks for zero prohibited symbols/tables, verified by a negative contaminated-build test.
  - **Lean-extracted geometry separation:** `lib/media_exif_geom.aln` (P15, ~120 LOC) and `lib/webp_vp8_enc_geom.aln` (P16, ~120 LOC, never imported by any decode root).
  - **Settled stripped Wasm32 footprint (`--wasm-strip --wasm-min-pages 16 --wasm-max-pages 4096`, `gzip -9n`, 0 imports):** `alien_media_decode.wasm` = `1,308,440 B` raw / `497,668 B` gzip (`20` exact exports), `alien_media_full.wasm` = `1,964,528 B` raw / `757,152 B` gzip (`22` exact exports).
    `--wasm-compact` reduces Wasm32 shadow stack to `192 KiB` (`128 KiB` usable), which is insufficient for `lib/webp_vp8_decode.aln` (measured `430.6 KiB` decode / `658.1 KiB` full gzip under `--wasm-compact`), so release `build_web.aln` ships `--wasm-strip` with full `1 MiB` shadow stack and `0` VP8 stack traps.

---

## 2. Part A: Unified Safe EXIF Orientation & Lossless `D4` Auto-Orient

### 2.1 Bounded EXIF Container & TIFF IFD0 Parser (`lib/media_exif_geom.aln`, `lib/media_exif.aln`)
- **Public API (`lib/media_exif.aln`, pure `--caps none --strict-types`):**
  - `(exif-parse-tiff-orientation-opt (buf str) (off i64) (len i64)) -> (res/Result i64 str)`: Returns `(res/Ok 0)` when IFD0 is valid with NO `0x0112` tag, `(res/Ok 1..8)` when valid, or `(res/Err ...)` on malformed TIFF/IFD0/tag.
  - `(exif-parse-tiff-orientation (buf str) (off i64) (len i64)) -> (res/Result i64 str)` and `(exif-parse-tiff-orientation-u8 (buf u8-vec) (off i64) (len i64)) -> (res/Result i64 str)` (mapping `0 -> 1`).
  - `(exif-jpeg-orientation (data str)) -> (res/Result i64 str)`
  - `(exif-webp-orientation-opts (data str) (lim ic/CodecLimits) (max-frames i64)) -> (res/Result i64 str)` and `(exif-webp-orientation (data str)) -> (res/Result i64 str)` (defaulting to `ic/codec-default-limits`, `max-frames = 2048`).
  - `(exif-sniff-orientation (data str)) -> i64` (lenient helper returning `1` when absent or malformed).
- **Exact TIFF slice & two-stage IFD0 validation (Lean-extracted predicates in `lib/media_exif_geom.aln`):**
  1. `exif-tiff-slice-ok buf-len off len`: Validates `0 <= off <= buf-len` and `0 <= len <= buf-len - off`, clamps examined window to `eff_len = min(len, 65536)`, requires `eff_len >= 8`, decodes `II`/`MM`, magic `42`, unsigned 32-bit `ifd0_off`.
  2. `exif-ifd-hdr-ok buf-len off eff-len ifd0-off`: Checked BEFORE reading 2-byte `count` at `off + ifd0_off` on BOTH `str` and `u8-vec` paths. Accepts any `ifd0_off >= 8` (odd or even) with `ifd0_off + 2 <= eff_len` and `off + ifd0_off + 2 <= buf_len` (zero 61-bit wrap).
  3. `exif-ifd-entries-ok buf-len off eff-len ifd0-off count`: Validates `0 <= count <= 256` and `ifd0_off + 2 + 12 * count + 4 <= eff_len` (full IFD0 array + 4-byte next-IFD slot without following any sub-IFD or next-IFD!).
  4. Scans `0 .. count - 1`; on the **first** `0x0112` entry requires TIFF type `3` (`SHORT`), count `1`, inline unsigned 16-bit value in `[1, 8]` (else `(res/Err "exif: invalid orientation tag")`). Absence of `0x0112` returns `Ok 0` in `-opt` (mapped to `Ok 1` in `exif-parse-tiff-orientation`).
- **Unified JPEG APP1 selection & explicit strict-vs-lenient boundary:**
  - `exif-jpeg-orientation` (strict probe): requires SOI `FF D8`, skips `0xFF` fill bytes and standalone markers (`0x01`, `0xD0..0xD7`, `0xD8`), rejects segment length `< 2` or truncated segment (`Err`), stops cleanly with `(res/Ok 1)` on `SOS` (`0xDA`) or `EOI` (`0xD9`), enforces `<= 256` segments and `<= 1,048,576` scanned header bytes (`Err` if exceeded), skips non-EXIF `APP1` (e.g. XMP), and on the **first** `"Exif\0\0"` `APP1` returns `exif-parse-tiff-orientation(...)`.
  - `lib/jpeg_color.aln` (`parse-exif-orientation`) delegates directly to `exif-parse-tiff-orientation-opt` (preserving `0` when absent or corrupt for legacy `JpegDecoded.orientation`).
  - `lib/jpeg.aln` (`parse-app`) honors EXIF APP1 ONLY **before the first `SOS`** (`not seen-sos`), inspects ONLY the **first** `"Exif\0\0"` `APP1` (`seen-exif-app1`), and stops inspecting EXIF once `256` pre-SOS segments or `1,048,576` pre-SOS header bytes have been scanned.
  - **Explicit strict-probe vs lenient-decode difference:** There are exactly three input classes where strict `exif-jpeg-orientation` returns `Err` while raster decode still succeeds leniently with `ori = 1` (legacy `JpegDecoded.orientation = 0`), and all three are explicitly tested:
    (1) a malformed first `"Exif\0\0"` APP1 or invalid TIFF/tag, (2) more than `256` pre-SOS segments before EXIF (e.g., 257 COM segments), and (3) more than `1,048,576` pre-SOS header bytes before EXIF (e.g., 17 near-maximal APP2 ICC segments).
- **Unified WebP EXIF walk (`lib/webp.aln` `webp-parse-riff-layout`):**
  - `exif-webp-orientation-opts` calls `webp/webp-parse-riff-layout(data, lim, max-frames)` directly (reusing exact `VP8X` first-position/10-byte/duplicate/flag validation and `lib/webp.aln:142` odd-pad skipping with zero duplication). If `exif-end == 0` returns `(res/Ok 1)`; else strips optional `"Exif\0\0"` prefix and calls `exif-parse-tiff-orientation`.

### 2.2 Single Authoritative Auto-Orient Policy, Backward-Compatible `max_frames` & Lossless `D4` `frame-orient` (`lib/media_frame.aln`, `lib/media_decode_core.aln`)
- **Backward-compatible `MediaLimits` (preserving exact live signature & legacy behavior):**
  - `MediaLimits` adds field `(max-frames i64)` defaulting to `ic/codeclimits-max-frames(ic/codec-default-limits)` = **`2048`** (`max-frames <= 0` fails closed with `(res/Err "media: max-frames must be >= 1")` / `AMM_ERR_INVALID_ARG`).
  - Exact live 3-arg signature `(media-limits (max-input i64) (flim mf/FrameLimits) (plim mf/PipelineLimits))` (`lib/media_decode.aln:34`) and `(wasm32-default-limits)` are preserved untouched. New `(medialimits-with-max-frames mlim n)` / `(medialimits-max-frames mlim)` allow callers (such as `ext/media_mobile/`, which sets `64` native / `16` Wasm32 explicitly) to tighten `max-frames`.
  - **`max_frames` semantics (total source container frames, preserving legacy callers):** Existing `webp-decode`, `webp-decode-opts`, and `decode-image-raster-limits-only` preserve exact legacy WebP frame-0 acceptance (`enforce-frame-cap = nil`).
    New `(decode-image-raster-limits-only-opts data mlim orient-mode enforce-frame-cap)` (called by `ext/media_mobile/` with `orient-mode = 'all` or `'none` and `enforce-frame-cap = t`) passes `max-frames` into `webp/webp-parse-riff-layout`.
    It reuses that exact parsed `RiffLayout` (passed directly into internal `webp-decode-with-layout`) for BOTH EXIF orientation extraction and frame-count admission.
    A 65-frame WebP with orientation 6 and `max_frames = 65` therefore passes, while a 2-frame WebP or 2-frame GIF fails when `max_frames = 1` (`lib/gif_decode.aln` checks total source frame count against `max-frames`).
- **Zero double-rotation & asymmetric `FrameLimits` (`lib/media_decode_core.aln`):**
  - Export `(struct DecodedMedia (frame mf/Frame) (orientation i64) (orientation-applied bool))` and `(decode-image-raster-limits-only-opts (data str) (mlim MediaLimits) (orient-mode sym) (enforce-frame-cap bool)) -> (res/Result DecodedMedia str)` where `orient-mode` is one of `'none`, `'jpeg-only`, or `'all`.
    Existing `(decode-image-raster-limits-only data mlim) -> (res/Result mf/Frame str)` calls `-opts` with `orient-mode = 'jpeg-only` and `enforce-frame-cap = nil` and unwraps `DecodedMedia.frame`, preserving legacy return type, JPEG-only auto-orient, and WebP frame-0 behavior.
  - Malformed/missing EXIF maps cleanly to `ori = 1` (JPEG `0 -> 1`; PNG, GIF, BMP -> `1`) during raster decode.
  - **Single authoritative orientation value & asymmetric `FrameLimits` (preserving parent `3000x4000 -> 4000x3000`):**
    - For WebP with `orient-mode == 'all`: the single `webp/webp-parse-riff-layout` call uses symmetric preliminary axis caps `(mdim, mdim)` where `mdim = max(mw, mh)` (retaining exact `max_pixels`, `max_bytes`, and selected `max_frames` / `enforce-frame-cap`), so a stored `3000x4000` orientation-6 VP8X canvas is NOT prematurely rejected before EXIF is inspected.
      The authoritative `ori` (`1..8`) is then read from `RiffLayout`'s `exif-start..exif-end` slice, and exact final dimensions (`(sh, sw)` if `ori in 5..8` else `(sw, sh)`) are checked strictly against `(mw, mh, max_pixels, max_bytes)` BEFORE raster allocation. `frame-orient` runs at most once when `ori in 2..8`.
    - For JPEG: determine authoritative `ori` (`1..8`) once via `exif-jpeg-orientation` (lenient fallback `1`); when `orient-mode != 'none` AND `ori in 5..8`, pass `mdim = max(mw, mh)` for BOTH width and height to `jpeg-decode-opts` (with deferred orientation `nil`), then check final dimensions strictly against `(mw, mh, max_pixels, max_bytes)` and `<= 256 MiB` and apply `frame-orient` at most once when `orient-mode != 'none && ori in 2..8`. Return `(DecodedMedia frame ori applied)`.
- **`frame-orient` (`lib/media_frame.aln`):**
  - `(frame-orient (f Frame) (orientation i64) (fl FrameLimits) (pl PipelineLimits)) -> (res/Result Frame str)`
  - Allowlists `'rgba8`, `'rgb8`, `'bgra8`, `'gray8`, `'rgba8-premul`, rejects `orientation` outside `1..8`, always returns a fresh tightly packed owned `Frame` (including `orientation == 1`), reads only active `w * ch` bytes from `plane-offset + y * plane-row-stride`, and checks `dst_bytes <= 268435456`, `FrameLimits`, and `PipelineLimits` (`sat-bytes-add(cap-align(dst_bytes), media-frame-meta-bytes)` and `work = sat-work-mul(sat-work-mul(dst_w, dst_h), ch)`) before allocating.

### 2.3 Lean 4 Proof Obligations P15 (`lib/media_exif_geom.aln` -> `bench/verify/media/MediaProofs.lean`)
Extracted via `alien-lean` into `MediaExtracted.lean`; `check-media-extraction.aln` verifies live-argument S-expression calls (including `exif-ifd-hdr-ok` dominating the 2-byte count read on BOTH `str` and `u8-vec` paths):
- `p15_exif_tiff_slice_safe`, `p15_exif_ifd_hdr_safe`, `p15_exif_ifd_entries_safe`, `p15_d4_dst_dims_preserve_pixels`, `p15_d4_map_in_bounds`, and `p15_d4_bijection` (quantified over ALL positive dimensions `w > 0, h > 0`, covering square, non-square, and `1xN`/`Nx1` degenerate axes, with `(dw, dh) = (d4-dst-w w h o, d4-dst-h w h o)` recovering `(sx, sy)` via `d4-inv o` for all `o in 1..8`).

---

## 3. Part B: Opt-In Pure-Alien VP8 Lossy WebP Encoder (`lib/webp_vp8_enc*.aln`)

### 3.1 Public API, Exact Clamped-Doubling & Staging Working-Memory Admission (`lib/webp_vp8_enc.aln`)
- `(struct Vp8EncOpts (quality i64) (filter-strength i64) (sharpness i64) (max-output-bytes i64) (max-working-bytes i64))`
  - Default `(vp8-enc-default-opts)`: `quality = 75`, `filter-strength = -1`, `sharpness = 0`, `max-output-bytes = 67108864` (64 MiB), `max-working-bytes = 268435456` (256 MiB).
- Entry points: `(webp-encode-vp8 (im img/Image) (quality i64)) -> (res/Result str str)` and `(webp-encode-vp8-opts (im img/Image) (opts Vp8EncOpts)) -> (res/Result str str)`.
- **Fail-closed input validation & exact multi-phase peak working-memory admission:**
  - Validates `quality` (`0..100`), `filter-strength` (`-1..63`), `sharpness` (`0..7`), `max-output-bytes` (`1024..67108864`), `max-working-bytes` (`65536..268435456`), `depth == 8`, `(1, 'gray)` or `(3, 'rgb)` (rejecting `'rgba`), and `1 <= w, h <= 16383`.
  - **Clamped partition growth + exact pinned finalization sequence:**
    - Partition 0 capacity clamped to `p0_cap = min(524287, max_output_bytes)`; Partition 1 capacity clamped to `p1_cap = max_output_bytes`; every grow uses `new_cap = min(old_cap * 2, cap_limit)` so simultaneous old+new never exceeds `2 * cap_align(cap_limit)`.
    - **Pinned finalization sequence:** After both partitions flush, allocate ONE exact-size staging `!u8-vec` of `total_len = 20 + padded <= max_output_bytes`, copy `[30-byte header | part0 | part1 | optional pad]` into it, drop partition references, then convert once via `bytes-from-tvec` (`u8-string`).
    - **Exact conservative peak charge checked BEFORE allocation:**
      - `strip_bytes = 512 * mb_w + 16384` (streaming 16-row strip + top borders + `top_nz` + per-MB scratch).
      - `growth_peak = strip_bytes + 2 * cap_align(p0_cap) + 2 * cap_align(p1_cap)`.
      - `final_peak = strip_bytes + cap_align(p0_cap) + cap_align(p1_cap) + 2 * cap_align(max_output_bytes)` (conservatively charging staging `!u8-vec` + final `str` alongside partitions; at defaults `64 MiB` max output, `final_peak ~= 193 MiB <= 256 MiB`).
      - Requires `max(growth_peak, final_peak) <= max_working_bytes`, else `(res/Err "webp-vp8: working memory exceeds max-working-bytes")`.

### 3.2 Exact RFC 6386 Bitstream, `FTransform_C` Forward DCT, Closed-Loop Reconstruction & Section 7.3 Bool Writer
- **Color conversion (studio-range BT.601 matching Wave 8 `lib/webp_vp8_yuv.aln`):** RGB8 -> `Y = ((66*R + 129*G + 25*B + 128) >> 8) + 16`; 2x2 RGB average (`(sum + 2) >> 2`, edge-replicated) -> `Cb = ((-38*r_a - 74*g_a + 112*b_a + 128) >> 8) + 128`, `Cr = ((112*r_a - 94*g_a - 18*b_a + 128) >> 8) + 128`; Gray8 -> `Y = ((220*g + 128) >> 8) + 16`, `Cb = 128`, `Cr = 128`.
- **Exact uncompressed & Partition 0 bit sequence:**
  - 10-byte uncompressed keyframe header: `frame_tag = 0 | (0 << 1) | (1 << 4) | (part0_compressed_len << 5)`, `part0_compressed_len <= 524,287` strictly excluding the 10-byte header; `9D 01 2A`; 16-bit LE `w & 0x3FFF` [hscale=0], `h & 0x3FFF` [vscale=0].
  - Partition 0 compressed header: `color_space=0`, `clamping_type=0`, `segmentation_enabled=0`, `filter_type=0`, 6b `loop_filter_level` [explicit `0..63` or auto `clamp((qindex * 3) >> 3, 0, 63)`], 3b `sharpness_level`, `loop_filter_adj_enable=0`, 2b `log2_nbr_of_dct_partitions=0`, 7b `y_ac_qi=qindex` [Alien curve `Q=100->0, 75->32, 50->64, 0->127`].
    It ends with 5 zero q-delta flags, `refresh_entropy_probs=0`, **all `1,056` zero `vp8-coeff-update-proba` flags**, `mb_no_skip_coeff=0`, and raster-order `I16x16` + single joint `UV` mode trees.
- **Exact `FTransform_C` (`2217`/`5352`), WHT & zero-drift reconstruction:** Top border `127`, left border `129` (`lib/webp_vp8_pred.aln:225-293`), unfiltered reconstructed borders; 8-arg `pred/vp8-dequant-factors` (`lib/webp_vp8_pred.aln:49`).
  - `fdct4x4` is verbatim `libwebp` `FTransform_C`: `t0=(a0+a1)*8`, `t1=(a2*2217+a3*5352+1812)>>9`, `t2=(a0-a1)*8`, `t3=(a3*2217-a2*5352+937)>>9`; `o0=(a0+a1+7)>>4`, `o4=((a2*2217+a3*5352+12000)>>16)+(a3!=0)`, `o8=(a0-a1+7)>>4`, `o12=(a3*2217-a2*5352+51000)>>16`.
  - `fwht4x4`, `[-2047, 2047]` clamp, `vp8-s16(level * dq)`, `pred/vp8-wht-off!` (mathematically identical to `lib/webp_vp8_decode.aln:809-813`), and `pred/vp8-idct-add-16!` complete reconstruction.
- **Exact RFC 6386 residual token state machine:** `Y2` (`1`, `k=0`), 16x `Y1` (`0`, `k=1`), 4x `U` (`2`, `k=0`), 4x `V` (`2`, `k=0`); Wave 8 `vp8-zigzag`, `vp8-coeff-bands`, `default_coef_probs`; `skip_eob = 1` omits `p[0]` immediately after `0`; `ctx` updates (`0`, `1`, `2`); `CAT1..CAT6` extra bits + sign (prob 128); `top_nz`/`left_nz` 9-bit update & row-start reset.
- **Exact RFC 6386 Section 7.3 Bool Encoder (`lib/webp_vp8_enc_bool.aln`, verbatim single reference) & single-charge budget:**
  - Initial state: `range = 255`, `bottom = 0` (`[0, 2^32 - 1]`), `bit_count = 24`.
  - `vp8-bool-enc-bit!(prob, bit)`:
    1. `split = 1 + (((range - 1) * prob) >> 8)`.
    2. If `bit != 0`: `bottom = bottom + split`, `range = range - split` (if `bottom >= 4294967296`, propagate `+1` carry backward through buffered `0xFF -> 0x00` bytes and `bottom = bottom - 4294967296`); else `range = split`.
    3. While `range < 128`, each loop iteration runs, in order:
       - `range = range << 1`;
       - if `(bottom & 2147483648) != 0`, propagate `+1` carry backward through buffered `0xFF -> 0x00` bytes;
       - `bottom = (bottom << 1) & 4294967295`, then `bit_count = bit_count - 1`;
       - still inside the loop body, if `bit_count == 0`: emit `(bottom >> 24) & 255` (debiting `rem_budget`), clear ONLY the emitted high byte via **`bottom = bottom & 16777215`** (`0x00FFFFFF`), and reset `bit_count = 8`.
  - Termination (`vp8-bool-enc-flush!`, libvpx `vp8_stop_encode`): call `vp8-bool-enc-bit!(128, 0)` exactly `32` times.
  - Single-charge aggregate output budget: reserve `30` fixed framing bytes (`rem_budget = max_output_bytes - 30`), debit `1` per emitted/flush byte across both partitions, verify `12 + 8 + vp8-enc-riff-padded-len(10 + len(p0) + len(p1)) <= max_output_bytes`.

### 3.3 Lean 4 Proof Obligations P16 (`lib/webp_vp8_enc_geom.aln` -> `bench/verify/media/MediaProofs.lean`)
- `p16_vp8_enc_dims_ok`, `p16_vp8_enc_qindex_range`, `p16_vp8_enc_bool_step_range`, and `p16_vp8_enc_final_caps_safe` (both axes, `part0-len <= 524287`, even RIFF padding, `12 + 8 + padded <= max-out <= 67108864`). Multi-byte `0xFF` carry chains, pre-shift bit-31 carry, 24x `(bit=1, prob=128)` `0xFE`/`0x00FFFF02`, and 32-step `vp8_stop_encode` flush are verified by reference-vector tests.

---

## 4. Part C: Embeddable Mobile & Web Media SDK (`ext/media_mobile/`)

### 4.1 Thin C11 ABI, Deadlock-Free Owned-Worker Lifecycle & Single-Pass Ownership (`ext/media_mobile/core/amm_core.{h,c}`)
- **Profile selection (safe decode-only default):** Single integer macro `AMM_PROFILE` (`0` = decode-only default, `1` = full).
- **Owned-worker lifecycle (`AMM_LC_STARTING`), separate trap flag, broadcast wakeup & clean teardown:**
  - Native object built with `--out-obj <path.o> --lib --strict-types --strict-c-abi --lib-prefix amm_`.
  - Protected by `cmd_mu` with THREE orthogonal fields:
    - Lifecycle `amm_lifecycle`: `AMM_LC_INIT -> AMM_LC_STARTING -> AMM_LC_RUNNING -> AMM_LC_DRAINING -> AMM_LC_SHUTDOWN`.
    - Sticky `bool amm_trapped` (`false` initially; once `true`, NEVER cleared and NEVER overwritten by `DRAINING -> SHUTDOWN`).
    - `bool amm_rt_inited` (`true` iff `amm_alien_lib_init()` succeeded on the worker thread).
  - **Single-owner startup (`AMM_LC_STARTING`):**
    - Every submitter acquires `cmd_mu`. First, if `amm_trapped` unlocks and returns `AMM_ERR_TRAPPED`; if `amm_lifecycle >= AMM_LC_DRAINING` unlocks and returns `AMM_ERR_SHUTDOWN` (checking `amm_trapped` first guarantees startup-failure callers consistently receive `AMM_ERR_TRAPPED`).
    - If `amm_lifecycle == AMM_LC_INIT`: transitions `AMM_LC_INIT -> AMM_LC_STARTING`, resets `init_done = 0, init_ok = 0`, and spawns the single worker thread (`pthread_create`).
      - If `pthread_create` fails: sets `amm_trapped = true`, `amm_lifecycle = AMM_LC_SHUTDOWN`, records `"amm: worker spawn failed"` in caller's TLS, calls `pthread_cond_broadcast(&idle_cv)` + `pthread_cond_broadcast(&shutdown_cv)`, unlocks, returns `AMM_ERR_TRAPPED`.
      - Otherwise waits `while (!init_done) pthread_cond_wait(&idle_cv, &cmd_mu)`.
      - If `init_ok == 0` (`amm_alien_lib_init()` failed; worker exited cleanly): **unlocks `cmd_mu`**, calls `pthread_join(worker, NULL)`, re-acquires `cmd_mu`, sets `amm_trapped = true`, `amm_lifecycle = AMM_LC_SHUTDOWN`, records `"amm: alien_lib_init failed"` in caller's TLS, broadcasts `idle_cv` + `shutdown_cv`, unlocks, returns `AMM_ERR_TRAPPED`.
      - If `init_ok == 1`: sets `amm_rt_inited = true`, `amm_lifecycle = AMM_LC_RUNNING`, broadcasts `idle_cv`, and proceeds directly to request submission.
    - Any other submitter seeing `AMM_LC_STARTING` waits on `idle_cv` until `amm_lifecycle != AMM_LC_STARTING`, then re-checks `amm_trapped` / `amm_lifecycle` before submitting.
  - **Request submission & trap publication:**
    - The submitter waits on `idle_cv` while `slot_busy == 1 && amm_lifecycle == AMM_LC_RUNNING && !amm_trapped`, re-checking `amm_trapped` / `amm_lifecycle` after waking. It then posts the request with `req.done = false`, sets `slot_busy = 1`, and signals `cmd_cv`.
    - When the worker completes the call (including when an Alien `export-c` returns `0` as the trap sentinel), the worker acquires `cmd_mu`, sets `amm_trapped = true` on trap, populates `req.err_msg`, sets `req.done = true`, signals `done_cv`, and unlocks.
    - The submitter waits `while (!req.done) pthread_cond_wait(&done_cv, &cmd_mu)`, copies `req.err_msg` into its own `_Thread_local char amm_tls_err[512]`, clears `slot_busy = 0`, calls **`pthread_cond_broadcast(&idle_cv)`**, and unlocks `cmd_mu`.
  - **Recoverable `export-c` trap sentinel teardown (`AmmError amm_shutdown(void)`):**
    - An Alien `export-c` `:on-error 0` trap catches a runtime error inside the `export-c` activation and cleanly unwinds the Alien stack (`docs/multi-target.md:422`).
      `amm_trapped = true` then rejects all subsequent user calls fail-closed, while the worker STILL safely runs `amm_alien_lib_thread_detach()` and `amm_alien_lib_shutdown()` on `CMD_STOP` so TLS keys and permanent slabs are released with **0 Valgrind leaks**.
      Only if `amm_rt_inited == false` (startup failure) does teardown skip `amm_alien_lib_shutdown()`. Unrecoverable OS signals (`SIGSEGV`/`SIGABRT`) terminate the process and are outside in-process SDK guarantees.
    - `amm_shutdown()` acquires `cmd_mu`:
      - While `amm_lifecycle == AMM_LC_STARTING`: waits on `idle_cv` until startup resolves (never missing the spawned worker).
      - If `AMM_LC_INIT`: sets `AMM_LC_SHUTDOWN`, broadcasts `idle_cv` + `shutdown_cv`, unlocks, returns `amm_trapped ? AMM_ERR_TRAPPED : AMM_OK`.
      - If `AMM_LC_SHUTDOWN`: unlocks, returns `amm_trapped ? AMM_ERR_TRAPPED : AMM_OK`.
      - If `AMM_LC_DRAINING`: waits on `shutdown_cv` until `AMM_LC_SHUTDOWN`, unlocks, returns `amm_trapped ? AMM_ERR_TRAPPED : AMM_OK` (single join owner).
      - If `AMM_LC_RUNNING`: sets `amm_lifecycle = AMM_LC_DRAINING`, calls **`pthread_cond_broadcast(&idle_cv)`**, waits `while (slot_busy == 1) pthread_cond_wait(&idle_cv, &cmd_mu)`, posts `CMD_STOP`, signals `cmd_cv`, and **unlocks `cmd_mu`**.
        It then calls `pthread_join(worker, NULL)` ONCE outside the lock (worker runs `amm_alien_lib_thread_detach()` + `amm_alien_lib_shutdown()` when `amm_rt_inited`, then exits), re-acquires `cmd_mu`, sets `amm_lifecycle = AMM_LC_SHUTDOWN`, broadcasts `shutdown_cv` + `idle_cv`, reads `bool trapped = amm_trapped` **AFTER drain**, unlocks, and returns `trapped ? AMM_ERR_TRAPPED : AMM_OK`.
- **Single-pass `extern-c` output-allocation ownership (native only):** `amm_host_alloc(ctx, nbytes)` allocates once per call on the worker thread; on any `< 0` error or `0` trap sentinel, `amm_core.c` unconditionally frees `ctx.buf`.
- **Fixed-width, ABI-stable C11 prototypes & complete error-code table (`amm_core.h`, immune to `-fshort-enums`):**
  - `uint32_t amm_abi_version(void);` (`1`).
  - `typedef int32_t AmmError;` with complete frozen values: `AMM_OK = 0`, `AMM_ERR_INVALID_ARG = 1`, `AMM_ERR_UNSUPPORTED_FORMAT = 2`, `AMM_ERR_LIMIT_EXCEEDED = 3`, `AMM_ERR_CORRUPT_INPUT = 4`, `AMM_ERR_OOM = 5`, `AMM_ERR_ENCODE_FAILED = 6`, `AMM_ERR_PROFILE_DISABLED = 7`, `AMM_ERR_TRAPPED = 8`, `AMM_ERR_SHUTDOWN = 9`.
  - `typedef uint32_t AmmPixelFormat;` (`1=GRAY8`, `2=RGB8`, `3=RGBA8`); `typedef uint32_t AmmContainerFormat;` (`1=PNG`, `2=WEBP_LL`, `3=WEBP_VP8`, `4=JPEG`).
  - `typedef struct { uint32_t struct_size; uint32_t max_width, max_height; uint64_t max_pixels, max_bytes; uint32_t max_frames, max_input_bytes, max_output_bytes; uint8_t auto_orient; } AmmLimits;` (`limits == NULL` uses `amm_limits_default()`; non-NULL `limits` requires `limits->struct_size == sizeof(AmmLimits)`, else `AMM_ERR_INVALID_ARG`).
  - `typedef struct { uint32_t struct_size; uint8_t *data; size_t len; uint32_t width, height; uint8_t channels; uint32_t pixel_format; uint8_t orientation; uint8_t orientation_applied; } AmmImage;`
  - `void amm_image_init(AmmImage *img);`, `AmmLimits amm_limits_default(void);` (`64` frames, `64 MiB` input/output, `auto_orient = 1`).
  - `AmmError amm_decode(const uint8_t *in, size_t in_len, const AmmLimits *limits, AmmImage *out);` (requires `out != NULL`, `out->struct_size == sizeof(AmmImage)`, AND `out->data == NULL` before touching `*out`; on other failures zeroes `*out` and preserves `struct_size`; caller owns `out->data` and frees via `amm_image_free`).
  - `AmmError amm_exif_orientation(const uint8_t *in, size_t in_len, uint8_t *out_orientation);` (sets `*out_orientation = 1` on failure after NULL check).
  - `AmmError amm_encode(const uint8_t *pixels, size_t pixels_len, uint32_t w, uint32_t h, AmmPixelFormat pix_fmt, AmmContainerFormat dst_fmt, uint8_t quality, const AmmLimits *limits, uint8_t **out_buf, size_t *out_len);`
    Requires non-NULL `out_buf`/`out_len`, sets `*out_buf = NULL; *out_len = 0` on every failure, validates overflow-safe `pixels_len == w * h * bpp(pix_fmt)`, rejects `RGBA8` for `JPEG`/`WEBP_VP8`, and validates non-overlap; on `AMM_OK` the caller owns `*out_buf` and frees via `amm_buffer_free`.
  - `AmmError amm_camera_nv21_grade(const uint8_t *nv21, size_t nv21_len, uint32_t src_w, uint32_t src_h, uint32_t y_stride, uint32_t uv_stride, uint32_t dst_w, uint32_t dst_h, uint32_t preset_id, uint32_t frame_seed, uint8_t *out_rgba, size_t out_cap);` (caller owns `out_rgba`; validates non-NULL, exact NV21 plane lengths, non-overlap between `nv21` and `out_rgba`, and `out_cap >= dst_w * dst_h * 4`; `out_rgba` contents unspecified on failure).
  - `const char *amm_last_error(void);`, `AmmError amm_shutdown(void);`, `void amm_image_free(AmmImage *img);`, `void amm_buffer_free(uint8_t *buf);`.

### 4.2 Apple 3-Slice XCFramework, Android 15 JNI & Complete Raw Wasm32 Wire ABI
- **iOS / macOS (`ext/media_mobile/Package.swift`, `ios/`):** 3 distinct Mach-O slices (`aarch64-apple-ios`, `aarch64-apple-ios-sim`, `aarch64-apple-darwin` with `--minos`), `AlienMedia.swift`, verified via `swift test` / `xcrun simctl` (`[SKIP]` when macOS/Xcode absent).
- **Android 15 (`ext/media_mobile/android/`):** Zero-pin `GetByteArrayRegion` / `NewByteArray` + `SetByteArrayRegion`, `ExceptionCheck`, `-Wl,-z,max-page-size=16384`, verified via CheckJNI (`[SKIP]` when NDK/emulator absent).
- **Zero-Import Web / Wasm32 (`ext/media_mobile/web/`):**
  - Built with `--target wasm32-web --lib --strict-types --strict-c-abi --wasm-min-pages 16 --wasm-max-pages 4096 --wasm-strip --wasm-compact` (`0` Wasm imports verified; JS calls `alien_lib_init()` once at startup matching `ext/db_mobile/web/wasm_bridge.mjs:101`).
  - **Complete raw Wasm32 wire layouts, trusted ownership boundary & full-width `int` validation:**
    - **Caller ownership boundary:** Linear-memory ownership of `(in_ptr, out_ptr, meta_ptr, limits_ptr)` is an explicit **trusted raw-caller precondition** (the JS bridge guarantees ownership via `alien_wasm_alloc`; in-Wasm bounds and non-overlap checks prevent OOB/aliasing traps, NOT arbitrary raw-caller writes into internal runtime memory).
    - **Full-width `int` ABI, subtraction bounds & scalar-width validation:** All Wasm `export-c` shims bind wire integer args as full-width `int` (matching `lib/media_wasm_demo.aln`), checking `ptr > 0`, `len >= 0`, `ptr <= mem_bytes`, and `len <= mem_bytes - ptr` by subtraction BEFORE narrowing to 61-bit `i64`.
      Every scalar argument and decoded `limits_ptr` word is validated against its exact type range BEFORE narrowing: `<= 2^60 - 1` for 64-bit `max_pixels`/`max_bytes`; `<= UINT32_MAX` [4294967295] for 32-bit `max_width`/`max_height`/`max_frames`/`max_input_bytes`/`max_output_bytes`; `max_frames >= 1`; reserved bits `1..31` of word `[48]` == `0`.
      Pixel/frame products (`w * h * bpp`, `dst_w * dst_h * 4`) are checked in full-width `int` before narrowing. All mutable output spans (`out_ptr..out_ptr+out_cap`, `meta_ptr..meta_ptr+24`) must be strictly disjoint from each other and from all input/limits spans (`-AMM_ERR_INVALID_ARG`).
    - `limits_ptr` (**56 bytes = 7x `u64` LE**): `[0]=max_width`, `[8]=max_height`, `[16]=max_pixels`, `[24]=max_bytes`, `[32]=max_frames`, `[40]=max_input_bytes`, `[48]=auto_orient_bit0 | (max_output_bytes << 32)`.
    - `meta_ptr` (**24 bytes = 6x `u32` LE**):
      - On invalid or overlapping spans (e.g., `meta_ptr == in_ptr`): perform **ZERO writes** (never corrupt caller input).
      - On ordinary codec/limit errors (strictly AFTER span bounds and disjointness succeed): zeroes all 24 bytes of `meta_ptr`.
      - On `0` trap sentinel (compiler outer guard): all output buffers (`out_ptr`, `meta_ptr`) are declared invalid.
      - On `amm_wasm_decode` `+1` success: `[0]=width`, `[4]=height`, `[8]=channels`, `[12]=pixel_format`, `[16]=orientation | (orientation_applied << 8)`, `[20]=out_len`.
      - On `amm_wasm_encode` `+1` success: `[0]=width`, `[4]=height`, `[8]=channels`, `[12]=pixel_format`, `[16]=dst_fmt`, `[20]=out_len`.
    - **Per-export return & trap-sentinel contract:**
      - `amm_profile_level() -> i64`: pure constant (`0` decode-only, `1` full; cannot trap).
      - `amm_wasm_exif_orient(in_ptr: i32, in_len: int) -> i64`: `1..8` ok, `< 0` `-AmmError`, `0` trap.
      - `amm_wasm_decode(in_ptr: i32, in_len: int, limits_ptr: i32, out_ptr: i32, out_cap: int, meta_ptr: i32) -> i64`: `+1` ok (enforces `in_len <= max_input_bytes` directly inside Wasm), `-AMM_ERR_LIMIT_EXCEEDED` if raster `> out_cap` or `in_len > max_input_bytes`, other `< 0` `-AmmError`, `0` trap.
      - `amm_wasm_encode(pix_ptr: i32, pix_len: int, w: int, h: int, pix_fmt: int, dst_fmt: int, quality: int, limits_ptr: i32, out_ptr: i32, out_cap: int, meta_ptr: i32) -> i64`: `+1` ok, `< 0` `-AmmError`, `0` trap (full only).
      - `amm_wasm_camera_grade(nv21_ptr: i32, nv21_len: int, src_w: int, src_h: int, y_stride: int, uv_stride: int, dst_w: int, dst_h: int, preset_id: int, frame_seed: int, out_ptr: i32, out_cap: int) -> i64`: `+1` ok (writes `dst_w * dst_h * 4` RGBA bytes to `out_ptr`), `< 0` `-AmmError`, `0` trap (full only).
      - `amm_wasm_last_error_len() -> i64`: `>= 0` UTF-8 byte length (or `-1` on internal error).
      - `amm_wasm_last_error_copy(dst_ptr: i32, dst_cap: int) -> i64`: `>= 0` bytes copied, `-1` invalid span.
  - **Wasm32 SDK defaults (explicitly governing `amm_wasm_decode` & `amm_wasm_encode` via `limits_ptr`):** `2048x2048`, `4 MP`, `16 MiB` raster, `8 MiB` decode `max_input_bytes` / `8 MiB` encode `max_output_bytes`, `max_frames = 16`, with pre-allocated **`16 MiB` input** (holding `2048x2048` RGB8 = `12 MiB` for `amm_wasm_encode`) + **`16 MiB` output** exchange buffers (`32 MiB` of `256 MiB` -> `224 MiB` headroom), validated by 20-call near-cap same-instance soak tests.
  - **Bridge safety:** Normalizes pointers via `>>> 0`, re-acquires `new Uint8Array(exports.memory.buffer, ...)` after EVERY Wasm call, copies output to JS `Uint8Array` before reuse, checks exact 20/22 export allowlist, and **poisons + discards the instance on BOTH `WebAssembly.RuntimeError` AND any `0` trap sentinel return**.

---

## 5. Verification, Independent Oracles, Benchmarks & Landing Gates

1. **Lean 4 formal verification (`make verify-media`):** Wire `lib/media_exif_geom.aln` (P15) and `lib/webp_vp8_enc_geom.aln` (P16) into `bench/verify/run_verify.aln`, `MediaExtracted.lean`, `MediaProofs.lean`, `MediaContract.txt`, and `check-media-extraction.aln`.
   `check-media-extraction.aln` covers live-argument caller checks, `exif-ifd-hdr-ok` dominance on both `str`/`u8-vec`, full transitive decode-only closure including `gif_encode`/`bmp`/`png_enc`/`media_resize`, and negative guard-bypass + contaminated-root self-tests.
   `0 sorry`, `0 axiom`. Update Lean totals in `docs/verification-and-security.md` & `docs/cli-and-tooling.md`.
2. **Part A EXIF & `frame-orient` (`tests/media/exif_test.aln`):**
   - Asymmetric `5x3`, square `4x4`, and degenerate `1x5`/`5x1` RGB8 golden tests (padded stride + non-zero offset -> exact array for `1..8`), `D4` bijection across all 5 packed formats, and `II`/`MM`.
   - JPEG XMP-before-EXIF / `0xFF` fill / standalone markers / truncated `< 2` / post-SOS APP1 / `257`-COM cap / `>1 MiB` 17-APP2 byte-cap boundary / malformed-EXIF strict-vs-lenient / first-bad-then-good APP1 / odd IFD0 offset / absent-tag `0` vs `1`.
   - WebP `EXIF > 64 KiB` thumbnail clamp / `VP8X` parity / **65-frame WebP with orientation 6 & asymmetric `FrameLimits`**.
   - `max_frames = 0` invalid rejection, and 2-frame WebP & GIF rejected under `max_frames = 1` while legacy `decode-image-raster-limits-only` preserves `>2048`-frame WebP compatibility.
   - Asymmetric `3000x4000 -> 4000x3000`, orientation-6 single-rotation parity across `jpeg-decode`, `media_decode_core`, and `amm_decode`, and 1,000 mutated EXIF payloads.
3. **Part B VP8 lossy encode (`tests/media/webp_vp8_enc_test.aln`):**
   - Independent `FTransform_C` coefficient goldens and independent RFC 6386 Section 7.3 bool-coder vectors (including 24x `bit=1, prob=128` -> `0xFE`/`0x00FFFF02`, multi-byte `0xFF` carry chains, 32-step `vp8_stop_encode` flush).
   - Pre-filter encoder-vs-decoder YUV drift oracle (`0` diff at `filter_strength = 0` and `63`).
   - `libwebp-1.6.0` SIMD-disabled portable-C + ASan/UBSan 0-diff decode parity (`1x1`..`1920x1080`, Gray8 neutral ramp `0..255` + RGB8 primaries, mid-MCU chunked vs flat, `qindex = 0, 64, 127`, `filter_strength > 0`/`sharpness > 0`, interior zero runs, `CAT1..CAT6`, exact-fit `max-output-bytes` on BOTH even & odd parities, clamped doubling at `8 MiB + 1`, exact `final_peak` `max-working-bytes` boundary, `524,287` vs `524,288` Partition 0 cap).
   - Pinned 4-fixture PSNR/bytes/ms benchmark vs `libwebp-1.6.0` `cwebp -q 75`.
4. **Part C C11, Mobile & Wasm32 SDK (`tests/media/sdk_c_test.c`, `ext/media_mobile/web/test_web_sdk.mjs`, `tests/media/wasm_parity_test.aln`):**
   - `gcc -std=c11 -Wall -Wextra -Werror -Wpedantic` + mixed `-fshort-enums` ABI test, and ASan/UBSan.
   - Deterministic 3-caller timeout TSan stress test: concurrent `amm_last_error()`; two first-time callers racing `amm_shutdown()` during `AMM_LC_STARTING`; forced `amm_alien_lib_init()` / `pthread_create` startup failure with zero Valgrind thread leaks; 3 queued callers racing BOTH a recoverable `export-c` trap AND `amm_shutdown()`.
     The stress test further asserts trap-during-`DRAINING` returning `AMM_ERR_TRAPPED` with `0` Valgrind leaks after `amm_alien_lib_shutdown()`, and post-shutdown `AMM_ERR_SHUTDOWN`.
   - Co-link test with `ext/db_mobile/`, non-NULL `out->data` second-decode rejection, and short-span / bad `struct_size` / `max_frames` / decode-only symbol-isolation tests.
   - Promote all 9 new pure/decode modules (`png_decode`, `gif_decode`, `bmp_decode`, `media_decode_core`, `media_exif_geom`, `media_exif`, `webp_vp8_enc_geom`, `webp_vp8_enc_bool`, `webp_vp8_enc`: `29 -> 38` modules) into `wasm_parity_test.aln`.
   - **Raw-Wasm caller tests (without JS bridge):** full-width `INT64_MAX` length rejection; scalar boundary checks (`2^60 - 1` accepted, `2^60` and `> UINT32_MAX` rejected, oversized pixel/frame products rejected); bit-63 / reserved-bit `limits_ptr` rejection; `56 B` `limits_ptr` `max_input_bytes` enforcement; overlapping span rejection (`meta_ptr == in_ptr` performs zero writes).
     They further cover `24 B` `meta_ptr` success + zero-on-error layouts on both decode & encode, complete `0..9` error-code parity across C and raw Wasm, and every export's return/trap sentinel.
   - JS bridge tests: `0` imports, exact 20/22 export allowlist, `memory.grow` view reacquisition, 20-call soak, `0` trap-sentinel discard, Mobile Safari Simulator check `[SKIP]` when unavailable.
   - All standard repo gates: `alien-fmt --check`, Phase 0, `check-test-hygiene`, `verify-media`, `MEDIA_TIER=fast make test-media`, `sync-doc-links --check`, `gen_charts.aln --check`, and 3-way adversarial code review.
