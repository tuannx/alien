# Alien Mobile Media W6 Addendum: R4 Generic Byte-Lane Primitives, R5 Worker Cap, Fast 3D LUT, and H4 Wasm32 Camera Demo

- **Status:** approved (v4), unanimous 3/3 adversarial design review (Claude Opus 5.5, Gemini 4 Neon, GPT-6.1 Sol; 0C/0H/0M).
- **Parent design:** [Alien Mobile Media Design](alien-mobile-media-design.md) (Sections 1.2 G5, 4.6, 5 H4, 6.2 R5, 6.3 R4, 6.5 Wasm32, 7.1, 7.2, 8.1, 9.3, 9.5, 10.2 W6, 13).
- **Prior addenda:** [W4A Addendum](alien-mobile-media-w4-addendum.md) (approved v1), [W5 Addendum](alien-mobile-media-w5-addendum.md) (approved v1).
- **Scope and gates:** R4 and R5 compiler/runtime edits ([`src/`](../../../src/)) must pass all compiler gates (Stage-2 == Stage-3 fixed point, `make templates-check`, `make test`, AArch64 `qemu-aarch64`, and Wasm32). Media library, test, benchmark, and proof-bridge edits live in `lib/media_*.aln`, `lib/png_filter.aln`, [`tests/media/`](../../../tests/media/), [`examples/media/`](../../../examples/media/), [`bench/media/`](../../../bench/media/), and [`bench/verify/media/`](../../../bench/verify/media/).

## 0. Baseline Measurements on `origin/main`

From [`bench/media/results.json`](../../../bench/media/results.json) and live CPU-4 1080p profiling on x86-64 Linux (`-O2`, vs pinned libyuv `71532fd`):

- **G5 static camera pipeline (`camera/w5_static_1080p_grade_to_720p`):** 153.86 ms (1-core) / 58.69 ms (4-core), bit-exact output SHA-256 `0777c96fd03048f7d53f2e8d237d4e678209f789bf45305c6b174d332deb1445`.
- **Camera stage warm medians (Alien vs libyuv):**
  - `nv21-rgba-reused`: Alien 11.21 ms vs libyuv 0.21 ms (53x gap; identical libyuv C-path SHA-256 `de340d7ecc68fe0f1be20189f2626792f17c21b23192a2c8902cd0db1e9acad6`).
  - `bilinear-720p`: Alien 26.34 ms vs libyuv 0.30 ms (88x gap).
  - `box-480x270`: Alien 19.59 ms vs libyuv 0.16 ms (122x gap).
  - `rgba-gray`: Alien 3.56 ms vs libyuv 0.15 ms (24x gap).
- **Live cold 1080p stage breakdown:** `lut33` alone = 56.0 ms (16 cross-module `mg/lut-*` calls, per-pixel axis position/index/frac math, and 12 `i32-vec-ref` loads per pixel in [`lib/media_lut.aln`](../../../lib/media_lut.aln#L446)), `contrast + vignette` = 29.8 ms.

---

## 1. W6-A: Request R4 General-Purpose Byte-Lane Span Builtins

### 1.1 Architecture, Module Placement, and File-Size Compliance

Per [Design Section 6.3](alien-mobile-media-design.md#63-request-r4-generic-byte-lane-primitives) and [Section 13](alien-mobile-media-design.md#13-decisions) decision 2, R4 adds **strictly general-purpose** byte-span and Q8-intermediate-span builtins. Zero codec formulas (Paeth, YUV color matrices, tetrahedral LUT indexing, PNG/WebP control flow) appear anywhere in `src/`; all codec math stays in [`lib/`](../../../lib/).

- **Zero new AIR opcodes:** R4 follows the exact R2/R3 pattern in [`src/xa_air_rt_w1_fd.aln`](../../../src/xa_air_rt_w1_fd.aln#L476) (`rt_media_hw_probe`, `rt_w1f_media_hw_flags`, `rt_adler32_raw`). Every R4 builtin is a standard AIR-L runtime routine (`rt_b_*` shared copy-first + `rt_fbip_*` affine in-place) that validates types, bounds, overlap, and sandbox fuel in portable Alien-S v2 before dispatching to a raw-pointer `noguard noinline` hardware leaf (`x64-hw-leaf` on x86-64 SysV, `a64-media-hw` on AArch64) or portable Alien-S v2 scalar fallback (`wasm32`, Windows, tails, and `ALIEN_NO_HW_MEDIA=1`).
- **Compiler LOC caps (`<= 3,000` LOC/file, `<= 150` LOC/fn, zero new ratchet entries):**
  - [`src/xa_air_rt_w1_fd.aln`](../../../src/xa_air_rt_w1_fd.aln#L1) is 1,039 LOC (1,961 LOC headroom) and hosts the portable R4 wrappers and scalar fallbacks (staying `<= 2,200` LOC).
  - [`src/xa_be_x64_leaf.aln`](../../../src/xa_be_x64_leaf.aln) is 2,851 LOC (only 149 LOC headroom), and [`src/xa_be_a64_prog_b.aln`](../../../src/xa_be_a64_prog_b.aln) is 2,662 LOC (338 LOC headroom). Hand-assembled AVX2/SSSE3 and NEON R4 leaves therefore live in two new dedicated modules: [`src/xa_be_x64_media_leaf.aln`](../../../src/xa_be_x64_media_leaf.aln) and [`src/xa_be_a64_media_leaf.aln`](../../../src/xa_be_a64_media_leaf.aln) (each `<= 1,500` LOC, every function `<= 150` LOC), dispatched from `xa-x64-media-leaf-ir` and `xa-a64-media-leaf-ir` and wired in exact order into `Makefile` `COMPILER_MODULES` and all five Phase 0 synced lists (`xat-compiler-modules`, `xac-compiler-modules`, `xrt-compiler-modules`, [`tests/air/run_air_m5b_selftest.aln`](../../../tests/air/run_air_m5b_selftest.aln), [`tests/alien_s/run_alien_s_num_selftest.aln`](../../../tests/alien_s/run_alien_s_num_selftest.aln)).
  - [`src/xa_air_lower_expr.aln`](../../../src/xa_air_lower_expr.aln#L568) is 2,946 LOC (only 54 LOC headroom). Consolidating binary ops behind `u8-vec-byte-op` keeps the entire R4 surface to **8 orthogonal builtins**, adding `<= 20` lines to `xa_air_lower_expr.aln` (`<= 2,966 <= 3,000` LOC) and minimizing Wasm32 code size.
- **Compiler registration points (same set as R1 `u8-vec-copy` and `u8-vec-blit-2d`):**
  - [`src/xa_comp_mac.aln`](../../../src/xa_comp_mac.aln#L755) (builtin table, matching `u8-vec-blit-2d` arity 8) and [`src/xa_comp_mac.aln`](../../../src/xa_comp_mac.aln#L2049) (`xa-comp-expr-type` `u8-vec` return-type table), [`src/xa_comp_word.aln`](../../../src/xa_comp_word.aln#L86), [`src/xa_comp_word.aln`](../../../src/xa_comp_word.aln#L198) (`xa-word-ret-type`), and [`src/xa_comp_word.aln`](../../../src/xa_comp_word.aln#L233) (`xa-word-arg-type`), [`src/xa_comp_types.aln`](../../../src/xa_comp_types.aln#L1099), [`src/xa_comp_caps_check.aln`](../../../src/xa_comp_caps_check.aln#L565) (`xa-uq-ro-upd-idx`), [`src/xa_air_lower_expr.aln`](../../../src/xa_air_lower_expr.aln#L564) (`xa-air-l-ro-upd-idx` and `xa-air-l-ro-upd-base` at `#L587`), [`src/xa_air_rt_link.aln`](../../../src/xa_air_rt_link.aln#L317) (`xa-air-rt-bclo-table-a`), and [`src/xa_comp_vecn_lin.aln`](../../../src/xa_comp_vecn_lin.aln#L687) (`xa-vlin-sv-set-subtag`).
  - **Affine read-only borrow & self-aliasing uniqueness rules:** registering all 8 R4 updaters in `xa-uq-ro-upd-idx` (`src/xa_comp_caps_check.aln#L565`) routes them through `xa-uq-eval-ro-upd` (`src/xa_comp_caps_check.aln#L606`) and `xa-uq-eval-ro-args-loop` (`src/xa_comp_caps_check.aln#L988`), which borrows every bare-symbol non-target argument (`!u8-vec` sources such as `y_frac`, `in_planes`, `y_row` and `!i64-vec` descriptors such as `offs`, `spec`) read-only without consuming their affine ownership across loop iterations. In addition, add the self-aliasing R4 updaters (`u8-vec-byte-op`, `u8-vec-lut256`, `u8-vec-swizzle4`, `u8-vec-deinterleave`, `u8-vec-interleave`, `u8-vec-macc-u8`) to `xa-uq-ro-upd-borrows` at [`src/xa_comp_caps_check.aln`](../../../src/xa_comp_caps_check.aln#L598) alongside `u8-vec-blit-2d` and `u8-vec-copy` so affine calls like `(u8-vec-byte-op 0 dst ... dst ...)` or `(u8-vec-macc-u8 dst ... dst ...)` pass compile-time uniqueness checking while relying on the runtime overlap rules in Section 1.3.
  - All 8 builtins are pure (`--caps none`).

### 1.2 Shared Builtin Contract (Error Order, Metered Validation, FBIP, Overlap, and Sandbox Mode 2)

Every R4 builtin enforces this exact check order **before** any allocation, copy, or write:

1. **O(1) receiver and buffer tag checks:** validate destination vector tag (`u8-vec` header `tag & 7 == 5`, `hdr & 248 == 248`, failing via `rt_w1d_err_not_u8v_val`; or `i32-vec` for `u8-vec-resample-h`, failing via `rt_err_type_val`) and all source/descriptor vector tags.
2. **O(1) fixnum tag checks:** verify every integer argument (`op`, offsets, strides, counts, `perm`, `ch`) is a fixnum (`(w & 7) == 0`), failing via `rt_prim_oob_val` (for offsets/counts) or `rt_w1d_err_not_num_val` (for scalar parameters), matching [`rt_w1f_u8_copy`](../../../src/xa_air_rt_w1_fd.aln#L642) and [`rt_w1f_u8_fill`](../../../src/xa_air_rt_w1_fd.aln#L689).
3. **O(1) scalar parameter and span bounds checks:** validate `op`/`ch`/`perm`/fixed descriptor lengths and unsigned span bounds (`0 <= off <= len` and `0 <= span <= len - off`, using overflow-free subtraction and unsigned `u>`/`u<=`/`udiv` checks) for every fixed-size source and destination span. Out-of-range parameters or spans fail via `rt_prim_oob_val`.
4. **Metered variable-length descriptor validation (resamplers `#7` and `#8`):**
   - **Before scanning `taps-off`:** charge `rt_w1d_sb_charge` with `1 + ((out_rows + 1) >> 6)` (where `out_rows = out-count` for `#7`, `dst-h` for `#8`).
   - Scan `taps-off`, verifying monotonicity, bounds, and per-output tap count `t1 - t0 <= 65536`, while accumulating `total_taps = sum_d (t1 - t0)` with overflow-safe saturation (`total_taps` counts every referenced tap occurrence, including repeated/overlapping ranges, matching actual scan and compute cost).
   - **Before scanning `taps-idx` and `taps-w`:** charge `rt_w1d_sb_charge` incrementally per 64-tap chunk (or `1 + (total_taps >> 6)` up front before entering the tap loop) so a sandboxed caller can never perform unmetered O(N) descriptor scanning even on invalid inputs.
5. **Empty span no-op:** after all scalar and descriptor validation (and descriptor fuel charging) succeeds, when `count == 0` (or `count-px == 0`, `out-count == 0`, or `dst-h == 0 || dst-w == 0` for `u8-vec-resample-v16`), return `dst` unchanged (zero allocation, zero writes).
6. **Sandbox mode 2 kernel and clone fuel:** charge `rt_w1d_sb_charge` with `1 + (work_units >> 6)` before running the kernel, plus `(total >> 6)` whenever cloning `dst` (matching [`rt_w1f_u8_copy`](../../../src/xa_air_rt_w1_fd.aln#L642) and `rt_b_adler32_update`).
7. **Affine FBIP vs shared copy-first:**
   - When lowered as `rt_fbip_*` (`affine == 1`), `sandbox != 2`, `(call "rt_w1d_vec_writable" dst_obj) == 1`, and the builtin's in-place overlap condition is satisfied: mutate `dst` in place and return `dst`.
   - Otherwise (shared `rt_b_*`, `sandbox == 2`, non-writable old-gen `dst`, or unsafe aliasing/overlap): clone `dst` (`total = (dlen + 23) & -8` for `u8-vec`, or `(4 * dlen + 23) & -8` for `i32-vec`), copy full original contents, apply the operation into the fresh disjoint clone, and return it.
   - **GC rooting invariant:** raw payload pointers are derived from live `val`s **only after** any `rt_alloc` clone completes; no `noguard` hardware leaf ever allocates or triggers GC.

### 1.3 Specification of the Eight R4 Builtins

1. **`(u8-vec-byte-op op dst doff a aoff b boff count) -> u8-vec`** (arity 8; `a`, `b` accept `u8-vec` or `str`, matching `adler32-update` at [`src/xa_air_rt_w1_fd.aln`](../../../src/xa_air_rt_w1_fd.aln#L708)):
   - Validates `op in 0..5` (else `rt_prim_oob_val`) and `count` bytes in `dst[doff..]`, `a[aoff..]`, `b[boff..]`.
   - Operations for each `i in 0..count-1` (`x = a[aoff+i]`, `y = b[boff+i]`):
     - `op = 0` (`add`): `(x + y) & 255` (wrapping byte add; AVX2 `vpaddb`, SSE2 `paddb`, NEON `add.16b`).
     - `op = 1` (`sub`): `(x - y) & 255` (wrapping byte subtract; AVX2 `vpsubb`, SSE2 `psubb`, NEON `sub.16b`).
     - `op = 2` (`avg`): **exact floor average `(x + y) >> 1`** (NOT rounding `(x + y + 1) >> 1`). SIMD identity (exact for all `256 x 256` byte pairs): on x86-64 AVX2/SSE2 compute `pavgb(x, y) - ((x ^ y) & 1)` (using `vpavgb` + `vpxor` + `vpand(0x01)` + `vpsubb`); on AArch64 NEON use `uhadd.16b` directly.
     - `op = 3` (`absdiff`): `|x - y|` (x86-64 `vpsubusb(x, y) | vpsubusb(y, x)`; NEON `uabd.16b`).
     - `op = 4` (`min`): `min(x, y)` (x86-64 `vpminub`; NEON `umin.16b`).
     - `op = 5` (`max`): `max(x, y)` (x86-64 `vpmaxub`; NEON `umax.16b`).
   - **Exact snapshot overlap rule (two-source aliasing):**
     - Define `needs_bwd(src, soff)` as `(dst == src) && (soff < doff) && (doff < soff + count)` and `needs_fwd(src, soff)` as `(dst == src) && (doff < soff) && (soff < doff + count)` (using overflow-free subtraction).
     - Let `any_bwd = needs_bwd(a, aoff) || needs_bwd(b, boff)` and `any_fwd = needs_fwd(a, aoff) || needs_fwd(b, boff)`.
     - If `!any_bwd`: forward iteration preserves all pre-write inputs (run forward SIMD or scalar in place).
     - Else if `!any_fwd`: backward iteration preserves all pre-write inputs (run backward scalar in place).
     - Else (`any_bwd && any_fwd`, i.e., conflicting overlap directions such as `dst == a == b` with `aoff < doff < aoff + count` and `doff < boff < doff + count`): route through the copy-first clone path (charging `(total >> 6)` fuel), writing into a fresh disjoint `u8-vec` so every `i` reads exact pre-write inputs.
   - Kernel fuel: `1 + (count >> 6)`.

2. **`(u8-vec-lut256 dst doff src soff lut count) -> u8-vec`** (arity 6; `src` and `lut` are `u8-vec`):
   - Validates `len(lut) >= 256` (else `rt_prim_oob_val`), `count` bytes in `dst[doff..]` and `src[soff..]`.
   - Computes `dst[doff + i] = lut[src[soff + i]]` for `i in 0..count-1`.
   - **Overlap rule:** if in-place `dst == lut` and `[doff, doff+count)` overlaps `[0, 256)`, or if `dst == src` with `soff < doff < soff + count`, route through the copy-first clone path (guaranteed disjoint).
   - **SIMD:** 4x/8x unrolled table-lookup loop in the native leaf (on x86-64/AArch64; optional `vtbl4` on AArch64 when `count >= 64` for 64-byte chunks). Kernel fuel: `1 + (count >> 6)`.

3. **`(u8-vec-swizzle4 dst doff src soff perm count-px) -> u8-vec`** (arity 6):
   - Validates `count-px >= 0`, `4 * count-px` bytes in `dst[doff..]` and `src[soff..]`, and `perm` packing four 3-bit lane selectors `s_k = (perm >> (3 * k)) & 7` for `k in 0..3` with every `s_k in 0..5` (and `(perm >> 12) == 0`; else `rt_prim_oob_val`).
   - Selector `0..3` reads source lane `0..3` of pixel `i`; `4` writes `0x00`; `5` writes `0xff`. Covers RGBA<->BGRA (`perm = 2 | (1<<3) | (0<<6) | (3<<9)`), alpha-255 fill (`0 | (1<<3) | (2<<6) | (5<<9)`), and single-channel broadcast.
   - **Overlap rule:** in-place `dst == src` with `doff == soff` or disjoint spans runs directly in place; overlapping shifted spans (`doff != soff`) route through the copy-first clone path.
   - **SIMD:** AVX2 `vpshufb` + `vpor` alpha-`0xff` mask (8 pixels = 32 B/iter), SSSE3 `pshufb` (4 pixels = 16 B/iter), NEON `tbl.16b` + `orr` (4 pixels = 16 B/iter). Kernel fuel: `1 + ((4 * count-px) >> 6)`.

4. **`(u8-vec-deinterleave dst doff dstride src soff ch count-px) -> u8-vec`** (arity 7):
   - Validates `ch in {2, 3, 4}`, `count-px >= 0`, `dstride >= count-px`, `src[soff .. soff + ch * count-px)` in bounds, and `dst[doff .. doff + (ch - 1) * dstride + count-px)` in bounds (all via overflow-free subtraction and `u>`/`udiv` checks).
   - Writes `dst[doff + c * dstride + i] = src[soff + i * ch + c]` for `c in 0..ch-1`, `i in 0..count-px-1`.
   - **Overlap rule:** if in-place `dst == src` and spans overlap, route through the copy-first clone path.
   - **SIMD:** AArch64 NEON `ld2`/`ld3`/`ld4` (16 pixels/iter); x86-64 AVX2/SSSE3 `vpshufb` + `vpermq` deinterleave for `ch = 2, 3, 4` (16-32 pixels/iter). Kernel fuel: `1 + ((ch * count-px) >> 6)`.

5. **`(u8-vec-interleave dst doff src soff sstride ch count-px) -> u8-vec`** (arity 7):
   - Exact inverse of `u8-vec-deinterleave`: validates `ch in {2, 3, 4}`, `count-px >= 0`, `sstride >= count-px`, `src[soff .. soff + (ch - 1) * sstride + count-px)` in bounds, and `dst[doff .. doff + ch * count-px)` in bounds.
   - Writes `dst[doff + i * ch + c] = src[soff + c * sstride + i]`.
   - **Overlap rule:** if in-place `dst == src` and spans overlap, route through the copy-first clone path.
   - **SIMD:** AArch64 NEON `st2`/`st3`/`st4` (16 pixels/iter); x86-64 AVX2/SSSE3 `vpunpcklbw`/`vpunpckhbw` + `vpshufb` (16-32 pixels/iter). Kernel fuel: `1 + ((ch * count-px) >> 6)`.

6. **`(u8-vec-macc-u8 dst doff s0 s1 s2 s3 offs spec) -> u8-vec`** (arity 8, matching `u8-vec-blit-2d` at [`src/xa_comp_mac.aln`](../../../src/xa_comp_mac.aln#L755)):
   - `dst`: `!u8-vec` (arg 0, FBIP in-place target); `s0, s1, s2, s3`: direct read-only `u8-vec` buffer arguments (never stored in a heap container, so bare-symbol affine `!u8-vec` buffers such as `y_frac`, `in_planes`, `y_row`, or `dst` itself are borrowed read-only across rows by `xa-uq-eval-ro-upd` with zero per-row allocations; pass `s0` for unused lanes when `n_lanes < 4`); `offs`: `i64-vec` of length 4 (`[o0, o1, o2, o3]`, may be an affine `!i64-vec` updated in place per row or an immutable `i64-vec` when row-invariant); `spec`: `i64-vec` of length 12 (`[n_lanes, count, c0, c1, c2, c3, st0, st1, st2, st3, bias, shift]`).
   - Validation: all four `s0..s3` have `u8-vec` tags, `len(offs) == 4`, `len(spec) == 12`, `n_lanes in 1..4`, `count >= 0`, `|bias| <= 536870912` (`2^29`), `0 <= shift <= 31`, and for each active lane `k in 0..n_lanes-1`: `|c_k| <= 65535`, `st_k in {0, 1, 2, 3, 4, -2, -4}`, and required span in `s_k` for `count > 0` (`1` byte for `st_k = 0`; `(count - 1) * st_k + 1` for `st_k in 1..4`; `((count - 1) >> 1) + 1` for `st_k = -2` 2x nearest repeat; `2 * ((count - 1) >> 1) + 1` for `st_k = -4` stride-2 with 2x nearest repeat) plus `dst[doff .. doff + count)` are bounds-checked before entry. Inactive lanes `k >= n_lanes` contribute `0` and are not dereferenced.
   - Exact formula for each `i in 0..count-1`:
     - `idx_k(i) = o_k` (`st_k = 0`), `o_k + st_k * i` (`st_k in 1..4`), `o_k + (i >> 1)` (`st_k = -2`), `o_k + 2 * (i >> 1)` (`st_k = -4`).
     - `acc = sum_{k=0}^{n_lanes-1} (c_k * s_k[idx_k(i)]) + bias` (exact signed 32-bit integer: `|acc| <= 4 * 65535 * 255 + 2^29 = 603,716,612 << 2^31 - 1`, zero overflow).
     - `dst[doff + i] = clamp8(sar(acc, shift))` (exact arithmetic right shift).
   - **Overlap rule:** if in-place `dst` aliases any active `s_k` (`k < n_lanes`) and spans overlap (unless `st_k == 1` and `doff == o_k`), route through the copy-first clone path.
   - **SIMD:** fast path when all active `|c_k| <= 32767` (covers `YuvLibyuvBt601`, `RefBt601Full`, `RefBt709Full`, RGB-to-Gray, 3x4 color matrix, saturation) uses AVX2 `vpmaddwd` + `vpsrad` + `vpackssdw` + `vpackuswb` (16 bytes/iter) / NEON `smull` + `smlal` + `sshr` + `sqxtn` + `sqxtun` (8-16 bytes/iter). Wide-coefficient path (`32768 <= |c_k| <= 65535`, covering `RefBt601Limited` `Cb_u = 33050` and `RefBt709Limited` `Cb_u = 34610`) uses 32-bit `vpmulld` (AVX2) / `pmulld` (SSE4.1) / `mul.4s` (NEON) or split-16-bit multiply-add, bit-identical to portable scalar. Kernel fuel: `1 + ((n_lanes * count) >> 6)`.

7. **`(u8-vec-resample-h dst16 doff16 src soff taps-idx taps-w taps-off params) -> i32-vec`** (arity 8):
   - `dst16`: `!i32-vec` (matching [`lib/media_resize.aln`](../../../lib/media_resize.aln#L267)'s existing Q8 `0..65280` intermediate buffer); `src`: `u8-vec`; `taps-idx`, `taps-w`, `taps-off`: `i64-vec` (matching `ResizePlan` directly at [`lib/media_resize.aln`](../../../lib/media_resize.aln#L214)); `params`: `i64-vec` of length 5 `[out-count ch mode round-bias shift-or-div]`.
   - **Strict overflow-free validation (all failures raise `rt_prim_oob_val`):**
     - `ch in {1, 2, 3, 4}`, `out-count >= 0`, `mode in {0, 1}`, `0 <= soff <= len(src)`, `0 <= doff16 <= len(dst16)`, and `u<= out-count (udiv (- len(dst16) doff16) ch)`.
     - `|round-bias| <= 536870912` (`2^29`); `shift-or-div in 0..30` when `mode = 0`, or `shift-or-div >= 1` and `round-bias >= 0` when `mode = 1`.
     - `u<= (+ out-count 1) len(taps-off)`. Charge `1 + ((out-count + 1) >> 6)` fuel, then validate `0 <= taps-off[0]` and for each `d in 0..out-count-1`: `taps-off[d] <= taps-off[d+1] <= min(len(taps-idx), len(taps-w))` and `taps-off[d+1] - taps-off[d] <= 65536`, accumulating `total_taps`.
     - Let `max_src_px = udiv (- len(src) soff) ch`. Charge tap-scan fuel (`1 + (total_taps >> 6)` or per 64-tap chunk) and validate for every output `d` and active tap `t in [taps-off[d], taps-off[d+1])`:
       - `taps-idx[t] >= 0` AND `u< taps-idx[t] max_src_px` (unconditionally rejects negative indices such as `-1` and guarantees `0 <= soff + taps-idx[t] * ch` and `soff + (taps-idx[t] + 1) * ch <= len(src)` with zero overflow).
       - `|taps-w[t]| <= 1048576` (`2^20`), `taps-w[t] >= 0` when `mode = 1`, and per-output `sum_{t} |taps-w[t]| <= 1073741824` (`2^30`).
   - **Exact overflow-free formula and `i32` store semantics:**
     - For output pixel `d in 0..out-count-1`, channel `c in 0..ch-1`: `S = sum_{t=t0}^{t1-1} taps-w[t] * src[soff + taps-idx[t] * ch + c]` in signed 64-bit (`|S| <= 2^30 * 255 < 2^38`; `|S * 256 + round-bias| < 2^47 << 2^63 - 1`, zero signed 64-bit overflow possible).
     - `mode = 0` (shift, Bilinear): `res = sar(S + round-bias, shift-or-div)` (for Bilinear: `round-bias = 32, shift-or-div = 6`, matching `mg/bilinear-h-q8`).
     - `mode = 1` (exact integer division, Area): because `taps-w[t] >= 0`, `src[...] >= 0`, and `round-bias >= 0`, `S * 256 + round-bias >= 0` always, so unsigned and signed division are identical: `res = udiv(S * 256 + round-bias, shift-or-div)` (for Area: `round-bias = n_src_x >> 1, shift-or-div = n_src_x`, matching [Design Section 4.6](alien-mobile-media-design.md#46-camera-pipeline-libmedia_aln-wave-5)).
     - Store `clamp_i32(res)` (clamped deterministically to `[-2147483648, 2147483647]`) into `dst16[doff16 + d * ch + c]` on both portable scalar and SIMD.
   - **SIMD:** specialized 2-tap (`t1 - t0 == 2`, `ch = 4`, `mode = 0`, 64-bit or verified overflow-free `i32` only when `|taps-w[t]| <= 65535` where `2 * 65535 * 255 + 2^29 < 2^30`, else 64-bit path) AVX2/NEON kernel processing 4 output pixels/iter, plus unrolled `ch = 4` 64-bit Area accumulator kernel; portable Alien-S v2 handles all other `(ch, mode)` cases.
   - **Overflow-free saturating kernel fuel:** let `m = max(out-count, total_taps)` and `FUEL_CAP = 72057594037927935` (`(2^62 - 1) >> 6`). If `(u> m (udiv 72057594037927935 ch))`, charge `72057594037927935` (immediate sandbox fuel failure with zero multiplication overflow); else charge `1 + ((ch * m) >> 6)`.

8. **`(u8-vec-resample-v16 dst doff hbuf hstride taps-idx taps-w taps-off params) -> u8-vec`** (arity 8):
   - `dst`: `!u8-vec`; `hbuf`: `i32-vec` (arbitrary signed 32-bit values; Q8 `0..65280` for resize); `hstride`: element stride per row; `params`: `i64-vec` of **length 9** `[dst-w dst-h ch sy0 y0 dstride mode round-bias shift-or-div]`.
   - **Strict overflow-free validation (all failures raise `rt_prim_oob_val`):**
     - `ch in {1, 2, 3, 4}`, `dst-w >= 0`, `dst-h >= 0`, `sy0 >= 0`, `y0 >= 0`, `mode in {0, 1}`, `0 <= doff <= len(dst)`, `|round-bias| <= 536870912` (`2^29`), and `shift-or-div in 0..30` (`mode = 0`) or `shift-or-div >= 1` (`mode = 1`).
     - `row_elems = dst-w * ch` (overflow-free: when `dst-w > 0`, require `u<= dst-w (udiv 268435456 ch)`), `hstride >= row_elems`, `dstride >= row_elems`.
     - When `dst-h > 0 && dst-w > 0`: validate `u<= row_elems (- len(dst) doff)` and `u<= (- dst-h 1) (udiv (- (- len(dst) doff) row_elems) dstride)` (guaranteeing `doff + (dst-h - 1) * dstride + row_elems <= len(dst)` with zero overflow).
     - Validate `u< y0 len(taps-off)` and `u<= dst-h (- (- len(taps-off) 1) y0)` (guaranteeing `y0 + dst-h < len(taps-off)` with zero overflow).
     - Charge `1 + ((dst-h + 1) >> 6)` fuel, then validate `taps-off` monotonic non-decreasing and bounded over `[y0 .. y0 + dst-h]`: `0 <= taps-off[y0]`, and for each `r in 0..dst-h-1`: `taps-off[y0 + r] <= taps-off[y0 + r + 1] <= min(len(taps-idx), len(taps-w))` and `taps-off[y0 + r + 1] - taps-off[y0 + r] <= 65536`, accumulating `total_taps`.
     - Compute `h_rows`: if `dst-w == 0` then `h_rows = 0` (no `hbuf` elements read); else if `len(hbuf) < row_elems` then `h_rows = 0`; else `h_rows = 1 + (if hstride == 0 then 0 else udiv (- len(hbuf) row_elems) hstride)`.
     - Charge tap-scan fuel (`1 + (total_taps >> 6)` or per 64-tap chunk) and validate for every `r in 0..dst-h-1` and active tap `t in [taps-off[y0 + r], taps-off[y0 + r + 1])`:
       - When `dst-w > 0`: `taps-idx[t] >= sy0` AND `u< (- taps-idx[t] sy0) h_rows` (guaranteeing `0 <= ty` and `ty * hstride + row_elems <= len(hbuf)` with zero overflow).
       - `|taps-w[t]| <= 1048576` (`2^20`), and per-row `sum_{t} |taps-w[t]| <= 1073741824` (`2^30`).
     - Empty-span no-op: when `dst-h == 0 || dst-w == 0`, return `dst` unchanged after the validation and fuel charges above.
   - **Exact signed 64-bit formula (unconditional SIMD == scalar parity):**
     - For output row `r in 0..dst-h-1` (tap slice `[taps-off[y0 + r], taps-off[y0 + r + 1])`), element `k in 0..row_elems-1`:
       `S = sum_{t=t0}^{t1-1} taps-w[t] * hbuf[(taps-idx[t] - sy0) * hstride + k]` in **signed 64-bit** (`|S| <= 2^30 * 2^31 = 2^61`, `|S + round-bias| <= 2^61 + 2^29 < 2^62 << 2^63 - 1`, zero signed 64-bit overflow for EVERY valid `i32-vec` input!).
     - `mode = 0` (shift, Bilinear): `dst[doff + r * dstride + k] = clamp8(sar(S + round-bias, shift-or-div))` (`round-bias = 2097152, shift-or-div = 22`).
     - `mode = 1` (exact division, Area): let `num = S + round-bias`. Define `dst[doff + r * dstride + k] = (if num <= 0 then 0 else clamp8(udiv(num, shift-or-div)))`.
       - **Equivalence theorem:** for every `div = shift-or-div >= 1`, if `num <= 0` then both signed truncating `sdiv(num, div) <= 0` and floor `fdiv(num, div) <= 0`, so `clamp8(num / div) == 0` unconditionally; if `num > 0`, `sdiv(num, div) == udiv(num, div) == fdiv(num, div)`. Thus gating `num <= 0 -> 0` and dividing positive `num` via exact `udiv` (or exact Barrett/magic-multiplier unsigned division verified bit-exact against `udiv`) is 100% bit-identical to exact signed 64-bit division for all valid `i32-vec` inputs, weights, and biases.
       - **Area vertical exact mapping (`mg/area-v-u8`):** for `ResizeArea`, pass `mode = 1`, `round-bias = 128 * src_h`, `shift-or-div = 256 * src_h`. Because Area weights `taps-w[t] >= 0`, Q8 horizontal intermediates `h >= 0`, and `round-bias = 128 * src_h >= 0`, `x = S + 128 * src_h >= 0` holds unconditionally, so the integer identity `floor(floor(x / 256) / src_h) == floor(x / (256 * src_h))` guarantees bit-for-bit equality with [`area-v-u8`](../../../lib/media_geom.aln#L145) (`fx/ (fxshr (fx+ sum-ov-h (fx* 128 src_h)) 8) src_h`) across the full domain `128 * src_h <= 2^29` (`src_h <= 4,194,304`, strictly covering `FrameLimits` max height `1,048,576`).
   - **SIMD (64-bit accumulators unconditionally, zero unchecked 32-bit fast path):**
     - Every `k in 0..row_elems-1` on row `r` shares the exact same vertical tap list.
     - Both `mode = 0` and `mode = 1` accumulate in **signed 64-bit vector lanes**: AVX2 `vpmovsxbd`/`vpmovsxdq` + `vpmuldq` + `vpaddq` (4 `i64` elements per vector, 2x unrolled = 8 elements/iter), AArch64 NEON `smull`/`smlal` + `saddw`/`add.2d` (4 `i64` elements/iter). No unchecked 32-bit `vpmulld` fast path is used, so AVX2, NEON, and portable 64-bit scalar are unconditionally bit-identical across the entire `i32-vec` domain.
     - **Overflow-free saturating kernel fuel:** let `m = max(dst-h, total_taps)` and `FUEL_CAP = 72057594037927935` (`(2^62 - 1) >> 6`). When `row_elems > 0`, if `(u> m (udiv 72057594037927935 row_elems))`, charge `72057594037927935` (immediate sandbox fuel failure with zero multiplication overflow); else charge `1 + ((row_elems * m) >> 6)`.

### 1.4 Feature Gating and Cross-Target Dispatch

- **x86-64 Linux/SysV:** reuses [`rt_w1f_media_hw_flags`](../../../src/xa_air_rt_w1_fd.aln#L372) and [`xa-rt-media-probe-x64-ir`](../../../src/xa_be_x64_leaf.aln#L1927) (bit 1 = PCLMULQDQ, bit 2 = AVX2 + OSXSAVE + XGETBV `XMM|YMM`, bit 3 = SSSE3, bit 4 = VPCLMULQDQ gated on AVX2 + PCLMULQDQ + OSXSAVE/YMM, bit 5 = AVX-512F + OSXSAVE ZMM, bit 6 = AVX-512DQ, bit 7 = AVX-512BW, bit 8 = AVX-512VNNI; `ALIEN_NO_HW_MEDIA=1` forces portable scalar fallback; `ALIEN_NO_HW_MEDIA=2` clears AVX2, VPCLMULQDQ, and AVX-512 bits to force SSSE3 / 128-bit PCLMULQDQ; `ALIEN_NO_HW_MEDIA=3` clears VPCLMULQDQ and AVX-512 bits to force AVX2).
- **AArch64 (Linux, Android, Darwin):** reuses [`xa-a64md-probe-ir`](../../../src/xa_be_a64_prog_b.aln#L2813) (bit 2 = ARMv8-A baseline ASIMD/NEON, always available on AArch64; `ALIEN_NO_HW_MEDIA=1` forces portable scalar fallback on Linux/Android; Apple Silicon returns fixed flags `7`).
- **Wasm32 (`wasm32-wasi`, `wasm32-web`) and Windows:** Wasm32 dispatches all 7 R4 builtins to native SIMD128 (`v128`) leaves in [`src/xa_be_wasm_media_leaf.aln`](../../../src/xa_be_wasm_media_leaf.aln) by default (falling back to the portable Alien-S v2 scalar routines in `src/xa_air_rt_w1_fd.aln` with zero `0xFD` opcodes under `--wasm-no-simd`), with zero host imports; Windows dispatches to the portable scalar routines.
- **Compiler gates:** every R4 change regenerates x86-64 runtime templates (`make templates`, verified by `make templates-check`), passes `xa-air-verify-mod-opts`, and preserves the exact byte-for-byte **Stage-2 == Stage-3 fixed point**.

---

## 2. W6-B: Request R5 Hard Worker-Count Cap (`src/xa_air_rt_w2_par_pool.aln`)

Request R5 ([Design Section 6.2](alien-mobile-media-design.md#62-requests-r1-to-r3-and-r5-to-r7-scalar-runtime-additions)) provides a hard persistent-worker cap for the stock `pmap-vec` work-stealing pool in standalone native executables (Linux ELF, Darwin arm64, and Android arm64 PIE CLI binaries where `_start` populates `rt_cli_envp`) so 1-thread and 4-thread G5 benchmark runs are enforceable without relying on OS CPU affinity masks.

- **Scope and precondition:**
  - **Standalone executables only:** `--lib` shared-library builds (Android JNI / iOS static libraries) leave `rt_cli_envp == 0` ([`src/xa_comp_aead_a64.aln`](../../../src/xa_comp_aead_a64.aln#L1045), [`src/xa_air_rt_w2_par_tcp.aln`](../../../src/xa_air_rt_w2_par_tcp.aln#L401)), so `ALIEN_POOL_MAX_WORKERS` is ignored in `--lib` builds unless a C-API setter is added later.
  - **Single-caller thread-cap guarantee:** setting `ALIEN_POOL_MAX_WORKERS=<N>` caps persistent pool workers at `<= N - 1`, guaranteeing `<= N` total participating threads for a single designated benchmark/pipeline caller (concurrent external callers that lose the pool CAS still fall back to inline sequential execution at [`src/xa_air_rt_w2_par_pool.aln`](../../../src/xa_air_rt_w2_par_pool.aln#L148)).
- **Environment variable semantics:**
  - `ALIEN_POOL_MAX_WORKERS=1`: `0` spawned pool workers (single caller runs alone, 1 thread total).
  - `ALIEN_POOL_MAX_WORKERS=4`: at most `3` spawned pool workers plus the designated caller (at most 4 threads total).
- **Deterministic fail-closed parsing (`rt_w2p_env_max_workers`):**
  - Reads `ALIEN_POOL_MAX_WORKERS=` from `rt_cli_envp` via [`rt_w2p_env_get`](../../../src/xa_air_rt_w2_par_tcp.aln#L349) (which returns `(ptr, len)` with `(0, 0)` when absent); `rt_w2p_env_max_workers` returns `-1` when unset or empty `""` so default behavior is unchanged.
  - Parses strict unsigned ASCII decimal digits `[0-9]+` with no sign, whitespace, or trailing junk, clamping values `> 1024` to `1024`.
  - **Fail-closed on invalid/zero values:** if `ALIEN_POOL_MAX_WORKERS` is set to a non-empty string that is `"0"`, negative, non-numeric, or overflows, `rt_w2p_env_max_workers` returns `1` (`0` spawned workers).
- **Pool integration (five exact touchpoints):**
  1. [`rt_w2p_pool_worker_count`](../../../src/xa_air_rt_w2_par_pool.aln#L117): computes `base_cap = rt_w2p_pool_cap_of(ncpu)` (note: [`rt_w2p_pool_cap_of`](../../../src/xa_air_rt_w2_par_tcp.aln#L655) returns `>= 1`). If `env_tot = rt_w2p_env_max_workers()` is `>= 1`, returns `min(base_cap, env_tot - 1)`. When unset (`-1`), returns `base_cap` unchanged.
  2. [`rt_pool_ensure_init`](../../../src/xa_air_rt_w2_par_pool.aln#L135): when `cap == 0`, sets `rt_pool_nworkers = 0`, publishes `rt_pool_inited = 1` (bit 0 = initialized, upper `cap` bits = `0`), unlocks `rt_pool_lock`, and returns immediately without mmapping worker stacks/nurseries or spawning any thread.
  3. [`rt_w2p_pool_grow`](../../../src/xa_air_rt_w2_par_tcp.aln#L662): reads `cap = (shr iv 8)` from `rt_pool_inited` and caps `tgt = min(want, cap)`, so it never spawns past `env_tot - 1` workers (and returns immediately when `cap == 0`).
  4. Parallel entry points [`rt_b_pmap`](../../../src/xa_air_rt_w2_par_pool.aln#L146), [`rt_b_pmap_vec`](../../../src/xa_air_rt_w2_par_pool.aln#L148), [`rt_b_pfold`](../../../src/xa_air_rt_w2_par_pool.aln#L166), and [`rt_b_par_run`](../../../src/xa_air_rt_w2_par_pool.aln#L168): after `rt_pool_ensure_init`, check `rt_pool_nworkers > 0` before setting `use_pool = 1` (this gate runs before [`rt_w2p_pool_chunk_workers`](../../../src/xa_air_rt_w2_par_tcp.aln#L659), which clamps `cap < 1` to `1` for active pools); when `rt_pool_nworkers == 0`, execute directly on the existing inline sequential path (zero pool lock, zero transfer copy, zero futex wait).
  5. [`rt_b_future`](../../../src/xa_air_rt_w2_par_pool.aln#L170): the existing zero-worker lazy-future guard at lines 2345-2355 is currently Android-only (`(impl (android ...))`). Generalize that `rt_pool_nworkers == 0` guard to all native platforms (`portable`) so `future` + `force` under `ALIEN_POOL_MAX_WORKERS=1` consistently evaluates lazily on the caller without queuing onto a zero-worker pool on Linux, Darwin, and Android.
- **Admission invariance:** per [W5 Addendum Section 6.1](alien-mobile-media-w5-addendum.md#61-deterministic-band-plan-and-balanced-endpoints), `media_par` admission remains independent of runtime worker count (including `ALIEN_POOL_MAX_WORKERS=1`) and produces bit-identical output bytes across `ALIEN_POOL_MAX_WORKERS=1, 2, 4` and unset.

---

## 3. W6-C: Fast Exact 3D LUT (`lib/media_lut.aln`)

Live profiling shows `lut33` alone takes 56.0 ms on 1080p because [`lut-row4!`](../../../lib/media_lut.aln#L676) makes 16 cross-module calls to `mg/lut-*` (including `mg/lut-pos`, `mg/lut-idx`, `mg/lut-frac`, `mg/lut-tet-w0..w3`, and `mg/lut-tet-interp`) and 12 `i32-vec-ref` loads per pixel.

- **Precomputed 256-entry axis table (`lut-build-axis-tab`):**
  - Built once per `lut-apply-buf!` (or once per `PipePlan` in `media_pipeline` and shared read-only across all parallel bands in `media_par`): an `i32-vec` of length 256 where each entry `v in 0..255` calls the Lean-proved P8 roots [`lut-pos`](../../../lib/media_geom.aln#L220), `lut-idx`, and `lut-frac` once (256 entries / work units, 768 root invocations total per frame; `< 2 us` setup latency target) and packs `(idx << 9) | frac` (`idx in 0..63`, `frac in 0..256`).
  - Eliminates all 16 cross-module `mg/lut-*` calls and per-pixel axis position/index/frac math per pixel, replacing axis setup with 3 `i32-vec-ref` lookups + bit-extracts (`idx = entry >> 9`, `frac = entry & 511`).
- **Inlined tetrahedral interpolation in `lut-row4!` and `lut-row!`:**
  - Inline the 6-tetrahedra branch tree directly in `lut-row4!` (`ch = 4`, reading/writing 32-bit pixels via `u8-vec-u32-at` / `u8-vec-set-u32`) and `lut-row!` (`ch = 3`), computing the exact `(w0, w1, w2, w3)` weights and `(c0, c1, c2, c3)` corner offsets once per pixel and evaluating `(w0*v0 + w1*v1 + w2*v2 + w3*v3 + 32768) >> 16` inline.
  - Keep all `mg/lut-*` Lean-proved P8 roots in `lib/media_geom.aln` untouched as the canonical executable specification.
- **Storage layout and exact admission reconciliation:**
  - Keep [`Lut3D`](../../../lib/media_lut.aln#L19)'s existing `3 * N^3` `i32-vec` layout (zero API change, zero `B_cube` increase; `3 * 33^3 * 4 = 431,244` bytes fits cleanly in L2 cache).
  - Add `B_lut_axis = cap_align(1024) = 1,088` bytes and `W_lut_axis = 256` work units to:
    - [`lut-apply-frame`](../../../lib/media_lut.aln#L869) (`wb` and `wk`), and
    - [`admit-finalize`](../../../lib/media_pipeline.aln#L262) (`B_shared` and `W_pipe`, whenever `has_lut?` is true).
- **Correctness invariant:** an exhaustive differential test (`lut_fast_parity` in `tests/media/media_lut_test.aln`) verifies 100% bit-identity between the fast `lut-apply-buf!` loop and the Lean-proved P8 `mg/lut-*` specification across all `N in {2, 3, 17, 33, 65}`, all 8 cell corners, all 6 tetrahedra, tied fractions, identity/constant tables, and random non-affine tables.

---

## 4. W6-D: R4 Adoption Across Camera Pipeline and Codecs

### 4.1 Per-Module Adoption Plan and Contiguous Planar Scratch

- **`lib/media_row.aln`:**
  - [`swizzle-bgra-row!`](../../../lib/media_row.aln#L46): single call to `u8-vec-swizzle4` (`perm = 2 | (1<<3) | (0<<6) | (3<<9)`).
  - [`rgba-to-gray-row!`](../../../lib/media_row.aln#L81): single call to `u8-vec-macc-u8` (`n_lanes = 3`, `s0 = s1 = s2 = s3 = src`, `offs = [soff, soff + 1, soff + 2, 0]`, `spec = [3, count, 77, 150, 29, 0, 4, 4, 4, 0, 128, 8]`, writing contiguous `gray8` directly).
- **`lib/media_yuv.aln`:**
  - **Exact `YuvLibyuvBt601` decomposition (zero YUV code in `src/`):** [`write-libyuv-px!`](../../../lib/media_yuv.aln#L93) computes `y1 = ((Y * 257 * 18997) >> 16) - 1160`. Because `257 * 18997 = 4,882,229 = 74 * 65536 + 32565`, every `Y in 0..255` satisfies the exact integer identity `y1 = 74 * Y + y_frac[Y] - 1160` where `y_frac[Y] = (Y * 32565) >> 16` lies in `0..126` (an immutable 256-byte `y_frac_lut` built once in `PipePlan` / `YuvIntoPlan` and shared read-only across all bands; standalone `yuv-to-rgba` builds it once).
  - **Single contiguous planar scratch layout (zero per-row allocations, 100% affine-safe):**
    - Allocate once per frame/band inside `yuv-convert-rows-into!`:
      - `y_frac`: `!u8-vec` of length `w` (`cap_align(w)` bytes).
      - `rgba_planes`: single contiguous `!u8-vec` of length `4 * w` (`cap_align(4 * w)` bytes; planes `R, G, B, A` at offsets `0, w, 2w, 3w` with `sstride = w`, with `[3w .. 4w)` prefilled once with `0xff`).
      - Fixed small descriptors: `offs` (`!i64-vec` len 4, `128 B`, updated in place per row via `i64-vec-set` to `[y_off, 0, u_off, v_off]`), and three immutable `spec` vectors (`i64-vec` len 12, `3 * 192 = 576 B`). Zero `(vec u8-vec)` wrapper container is allocated.
    - Per row of width `w`:
      1. `u8-vec-lut256` updates `!y_frac[0..w)` from `y_plane[y_off..]` using shared `y_frac_lut` (for `YuvLibyuvBt601`), and `i64-vec-set` updates `!offs` in place with `[y_off, 0, u_off, v_off]`.
      2. Three `u8-vec-macc-u8` calls thread affine `!rgba_planes` cleanly through offsets `0`, `w`, `2w` with direct bare-symbol arguments `s0 = y_plane`, `s1 = y_frac` (borrowed read-only without consuming `!y_frac`), `s2 = u_plane`, `s3 = v_plane`, and `offs` (borrowed read-only without consuming `!offs`), reading `U`/`V` via `st_k = -4` for NV12/NV21 or `st_k = -2` for I420:
         - `R` (`doff = 0`): `[4, w, 74, 1, 0, 102, 1, 1, st_u, st_v, -14216, 6]`
         - `G` (`doff = w`): `[4, w, 74, 1, -25, -52, 1, 1, st_u, st_v, 8696, 6]`
         - `B` (`doff = 2w`): `[4, w, 74, 1, 128, 0, 1, 1, st_u, st_v, -17544, 6]`
      3. One `u8-vec-interleave` (`ch = 4`, `sstride = w`, borrowing contiguous `!rgba_planes[0..4w)` read-only) writes packed `RGBA8` directly into `!dst[dst_row..]`.
  - **Alien Q14 reference modes (`YuvRef`):** three `u8-vec-macc-u8` calls (`n_lanes = 3`, `shift = 14`, using each mode's exact Q14 `Cy, Cu, Cv` and folded `bias = 8192 - Cy*y0 - 128*(Cu + Cv)`) into contiguous `!rgba_planes` + `u8-vec-interleave` (`ch = 4`).
  - **Honest `YuvIntoPlan` ownership contract (no mutation of shared structs):** [`YuvIntoPlan`](../../../lib/media_yuv.aln#L34) remains a pure shared struct (holding the immutable `y_frac_lut` for `YuvLibyuvBt601`) with the exact unchanged public signature `yuv-to-rgba-into-planned ((plan YuvIntoPlan) (dst !u8-vec)) -> !u8-vec`. It does **not** store mutable scratch inside `YuvIntoPlan` and is **not** claimed to be strictly zero-allocation; instead, `yuv-convert-rows-into!` allocates its ~14.1 KiB per-frame row scratch (`14,400 B` at 1080p) once per frame (zero per-row allocations, reclaimed cleanly by nursery GC) and accounts for it in `yuv-to-rgba-plan` admission. The `nv21-rgba-reused` benchmark compares matched caller-reused destination ownership (reused 8.3 MiB RGBA destination) while explicitly noting the ~14.1 KiB per-frame row scratch.
- **`lib/media_filter.aln`:**
  - **Prebuilt per-stage 256-byte LUTs:** `FilterPlan` prebuilds one 256-byte `u8-vec` LUT per `FilterBrightness` and `FilterContrast` stage during `filter-plan-from-preflight` (counted as `n_lut` in `FilterPreflight`).
    - For `rgb8` (`ch = 3`), run `u8-vec-lut256` directly on each row.
    - For `rgba8` (`ch = 4`), deinterleave row into `!in_planes`, apply `u8-vec-lut256` to `R, G, B` planes in place (`0, w, 2w`), and interleave back (preserving `A` untouched).
  - **`FilterColorMatrix` and `FilterSaturation`:**
    - Use two contiguous planar buffers: `!in_planes` (`ch * w` bytes) and `!out_planes` (`ch * w` bytes, required for `FilterColorMatrix` so `G'` and `B'` read original `R` and `G` from `in_planes` without overwriting them), plus `!y_row` (`w` bytes for `FilterSaturation` luma via `n_lanes = 3`, `offs = [0, w, 2w, 0]`, `spec = [3, w, 77, 150, 29, 0, 1, 1, 1, 0, 128, 8]`), an immutable row-invariant `offs` (`i64-vec` len 4 `[0, w, 2w, 0]`, `128 B`), and one `!spec` (`i64-vec` len 12, `192 B`, updated in place per stage).
    - Deinterleave row into `!in_planes`, compute channels into `!out_planes` via `u8-vec-macc-u8` (borrowing `!in_planes`, `!y_row`, `offs`, and `!spec` read-only across rows with zero per-row allocations; copying alpha plane unchanged when `ch = 4`), and interleave `!out_planes` back into `!dst`.
  - **`FilterVignette`:** keep exact `G[r2_q8]` radial table and optimize the inner row loop (eliminating redundant per-pixel stride/bounds work; bit-exact).
- **`lib/media_resize.aln`:**
  - [`h-pass-rows!`](../../../lib/media_resize.aln#L458): allocate the length-5 `i64-vec` horizontal parameter descriptor (`cap_align(40) = 128 B`) **once per band** outside the row loop and borrow it read-only across every source row. Dispatch each source row to `u8-vec-resample-h` (`mode = 0` for `ResizeBilinear`, `mode = 1` for `ResizeArea`) when every output pixel has `<= 65,536` taps; automatically fall back to the existing pure-Alien scalar `h-pass-row!` path whenever any output pixel exceeds `65,536` taps (for example `100000x1 -> 1x1`, `ch = 1`), so zero previously admitted resize plans are ever rejected.
  - [`v-pass-rows!`](../../../lib/media_resize.aln#L569): allocate the length-9 `i64-vec` vertical parameter descriptor (`cap_align(72) = 192 B`) **once per band** (`params = [dst-w dst-h ch sy0 y0 dst-stride mode round-bias shift-or-div]`; `mode = 0, round-bias = 2097152, shift-or-div = 22` for `ResizeBilinear`; `mode = 1, round-bias = 128 * src_h, shift-or-div = 256 * src_h` for `ResizeArea`, proven bit-identical to [`area-v-u8`](../../../lib/media_geom.aln#L145) in Section 1.3 `#8`). Dispatch the band's vertical pass to `u8-vec-resample-v16` when every output row has `<= 65,536` taps; automatically fall back to the existing pure-Alien scalar `v-pass-rows!` path whenever any output row exceeds `65,536` taps.
- **`lib/png_filter.aln` and `lib/png_unfilter.aln`:**
  - Filter 2 (`Up`) on the direct 8-bit `u8-vec` path ([`png-decode-direct-str`](../../../lib/png_filter.aln#L256) / [`decode-direct-u8-rows`](../../../lib/png_filter.aln#L180)):
    - **Guard `y > 0`:** when `ft == 2 && y > 0`, call `(u8-vec-byte-op 0 dst (* y rb) raw (+ pos 1) dst (* (- y 1) rb) rb)` directly in place (eliminating the per-row `strbuf` allocation and `u8-vec-copy-str` copy). When `ft == 2 && y == 0`, row 0 has no previous row, so copy raw bytes directly via `u8-vec-copy-str` (or delegate to `pu/unfilter-str-row` with `has-prev = nil`).
    - **`prev`-row resynchronization invariant:** thread a `prev-in-dst? : bool` flag through `decode-direct-str-rows`. After a direct-`u8-vec` row (`ft == 2` or `ft == 0`) writes directly to `dst[y*rb .. (y+1)*rb)`, recurse with `prev-in-dst? = t` (zero `str` allocation while consecutive rows stay on Filter 0/2). Only when a subsequent row uses Filter 1 (`Sub`), 3 (`Avg`), or 4 (`Paeth`) AND `prev-in-dst?` is `t`, materialize `prev : str` from `dst[(y-1)*rb .. y*rb)` before calling `pu/unfilter-str-row`, then continue with `prev-in-dst? = nil`.
  - Filters 1 (`Sub`), 3 (`Avg`), and 4 (`Paeth`) dispatch through [`lib/png_unfilter.aln`](../../../lib/png_unfilter.aln).

### 4.2 Complete Working-Memory and Work Admission Reconciliation

Every new scratch buffer, lookup table, descriptor vector, and setup loop is accounted for in exact closed form using `cap_align(n) = ((n + 63) & ~63) + 64` ([`lib/media_frame.aln`](../../../lib/media_frame.aln#L93)):

- **YUV LUT, row scratch, and setup (`lib/media_yuv.aln`, `lib/media_pipeline.aln`):**
  - `B_yuv_lut = cap_align(256) = 320` bytes and `W_yuv_setup = 256` work units (hoisted into `PipePlan` and `YuvIntoPlan`, built once per pipeline/plan and shared read-only across all bands; standalone `yuv-to-rgba` builds and charges it once).
  - `B_yuv_row(w) = cap_align(7 * w) + 896` (exact byte-for-byte sum of the contiguous 7-plane `work0` scratch `cap_align(7 * w)`, `!i64-vec` `offs` `cap_align(32) = 128 B`, and four `spec` vectors `4 * cap_align(96) = 768 B`). At 1080p (`w = 1920`): `cap_align(13440) = 13,504`, `B_yuv_row(1920) = 13,504 + 896 = 14,400` bytes.
  - Charged in `yuv-to-rgba` (`wb += B_yuv_lut + B_yuv_row(w)`, `wk += W_yuv_setup`), `yuv-to-rgba-plan` (`wb = 128 + B_yuv_lut + B_yuv_row(w)`, `wk += W_yuv_setup`), and `media_pipeline` (`B_shared += B_yuv_lut`, `B_band_work += B_yuv_row(src_w)`, and `W_pipe += W_yuv_setup` when `yuv-in?`).
- **Filter LUTs, planar row scratch, and setup (`lib/media_filter.aln`, `lib/media_pipeline.aln`):**
  - `B_filt_luts(n_lut) = n_lut * cap_align(256) = 320 * n_lut` bytes (`n_lut` = number of `FilterBrightness` + `FilterContrast` stages).
  - `W_filt_luts(n_lut) = 256 * n_lut` work units (debited during `filter-preflight` and included in `W_filter` / `W_pipe`; e.g., 100 brightness stages on a `1x1` frame charge `32,000` bytes and `25,600` work units).
  - `B_filt_row(w, ch) = 2 * cap_align(ch * w) + cap_align(w) + 320` when any stage uses planar scratch (exact byte-for-byte sum of `in_planes`, `out_planes`, `y_row`, immutable `offs` `cap_align(32) = 128 B`, and `!spec` `cap_align(96) = 192 B`), else `0`. At 1080p `ch = 4`: `2 * 7,744 + 1,984 + 320 = 17,792` bytes.
  - Charged in [`filter-frame`](../../../lib/media_filter.aln#L631) (`B_filter_serial` and `W_filter`) and `media_pipeline` (`B_shared += B_filt_luts`, `B_band_work += B_filt_row(grade_w, pipe_ch)`, `W_pipe += W_filt_luts`).
- **3D LUT axis table (`lib/media_lut.aln`, `lib/media_pipeline.aln`):**
  - `B_lut_axis = cap_align(1024) = 1,088` bytes, `W_lut_axis = 256` work units.
  - Charged in `lut-apply-frame` (`wb += B_lut_axis`, `wk += W_lut_axis`) and `media_pipeline` (`B_shared += B_lut_axis`, `W_pipe += W_lut_axis` when `has_lut?`).
- **Resize parameter descriptors (`lib/media_resize.aln`, `lib/media_pipeline.aln`):**
  - `B_resize_desc = cap_align(40) + cap_align(72) = 128 + 192 = 320` bytes per band (the once-per-band horizontal length-5 `i64-vec` and vertical length-9 `i64-vec` parameter descriptors; borrowed read-only across rows with zero per-row allocations).
  - Charged in [`resize-admit`](../../../lib/media_resize.aln#L199) (`B_band_h += B_resize_desc`, propagating automatically into standalone `resize-frame` / `resize-frame-bands` and `media_pipeline` `B_pipe`).
- **Named `bound-1` / `bound` admission regression tests:**
  - `tests/media/media_yuv_test.aln`: exact `bound - 1` (rejected) and `bound` (admitted) for `yuv-to-rgba` and `yuv-to-rgba-plan` with `B_yuv_lut`, `B_yuv_row`, and `W_yuv_setup`.
  - `tests/media/media_filter_test.aln`: exact `bound - 1` / `bound` for `filter-frame` including 100 brightness stages on a `1x1` frame (`B_filt_luts = 32,000`, `W_filt_luts = 25,600`) and `FilterColorMatrix` (`B_filt_row`).
  - `tests/media/media_lut_test.aln`: exact `bound - 1` / `bound` for `lut-apply-frame` with `B_lut_axis` and `W_lut_axis`.
  - `tests/media/media_resize_test.aln`: exact `bound - 1` / `bound` for `resize-frame` with `B_resize_desc = 320` bytes.
  - `tests/media/media_pipeline_test.aln`: exact `bound - 1` / `bound` for `pipeline-admit` combining all four additions.

### 4.3 Proof-Bridge Reconciliation (`bench/verify/media/check-media-extraction.aln`)

Per [Design Section 8.1](alien-mobile-media-design.md#81-mechanism), W6 updates [`bench/verify/media/check-media-extraction.aln`](../../../bench/verify/media/check-media-extraction.aln#L800) so the structural proof-bridge gate remains sound and explicitly separates **directly Lean-proved roots** from **differential-tested fast execution kernels**:

- **Directly Lean-proved roots retained in live shipped callers (structurally enforced):**
  - All frame/plane geometry and admission roots (`mg/check-dims-bytes`, `mg/plane-in-bounds?`, `mg/plane-row-span`, `mg/plane-total-span`, `mg/plane-row-offset`, `mg/premul-u8`).
  - All resize tap-geometry and weight-table roots (`mg/bilinear-x0`, `mg/bilinear-x1`, `mg/bilinear-w0`, `mg/bilinear-w1`, `mg/area-tap-start`, `mg/area-tap-end`, `mg/area-overlap`).
  - All 3D LUT axis-mapping roots (`mg/lut-pos`, `mg/lut-idx`, `mg/lut-frac`) invoked live by `lut-build-axis-tab`.
- **Fast execution paths backed by exhaustive/differential parity against Lean-proved P4-P8 scalar specs:**
  - `lib/media_lut.aln`: `lut-row4!` / `lut-row!` inline tetrahedral interpolation (verified bit-identical against `mg/lut-tet-w0..w3` and `mg/lut-tet-interp` in `lut_fast_parity`).
  - `lib/media_resize.aln`: `h-pass-rows!` and `v-pass-rows!` dispatch to `u8-vec-resample-h` and `u8-vec-resample-v16` using the Lean-proved `ResizePlan` tap arrays (verified bit-identical against `mg/bilinear-h-q8`, `mg/bilinear-v-u8`, `mg/area-h-q8`, `mg/area-v-u8` in `r4_simd_test.aln` and `media_resize_test.aln`).
  - `lib/media_yuv.aln`: `YuvRef` rows dispatch to `u8-vec-macc-u8` + `u8-vec-interleave` (verified bit-identical against `mg/yuv-ref-r/g/b` in `media_yuv_test.aln`).
- `bench/verify/media/check-media-extraction.aln` (and its negative self-tests) is updated in the same PR to verify live calls to all directly proved geometry/admission/tap/axis roots AND live dispatch of `h-pass-rows!` / `v-pass-rows!` to `u8-vec-resample-h` / `u8-vec-resample-v16` with negative self-tests covering both categories.

### 4.4 Bit-Identity Invariants and Performance Targets

- **100% bit-exact parity:** every existing W5 test, libyuv C-path NV21 digest (`de340d7ecc68fe0f1be20189f2626792f17c21b23192a2c8902cd0db1e9acad6`), G5 static pipeline digest (`0777c96fd03048f7d53f2e8d237d4e678209f789bf45305c6b174d332deb1445`), and PNG decode oracle must remain byte-for-byte identical.
- **Targets (per [Design Section 1.2 G5](alien-mobile-media-design.md#12-goals) and [Section 10.2 W6](alien-mobile-media-design.md#102-waves)):**
  - `nv21-rgba-reused <= 1.25x` of libyuv (matched caller-reused destination ownership; ~14.1 KiB per-frame row scratch noted explicitly).
  - G5 4-core (`ALIEN_POOL_MAX_WORKERS=4` or 4-CPU `taskset`, single caller): `p50 <= 8.3 ms` and `p99 <= 16.6 ms` on an eligible AArch64 device (and directional x86-64 4-core measurement recorded alongside).
  - **Honest fallback rule:** if 1080p-grade-then-720p-resize does not reach 60 FPS on a target, report G5 as blocked with exact per-stage timings and report the separate `camera/preview_720p_resize_then_grade` (`OrderResizeThenGrade`) row alongside it without replacing the G5 row.

---

## 5. W6-E: H4 Wasm32 Camera Demo Hook and Wasm32 Parity Extension

### 5.1 Status of Wasm32 Codec Allowlist Promotion

W5 already promoted all 16 codec and media modules (`png_geom`, `png_unfilter`, `png_zlib`, `png_filter`, `png`, `webp_lossless`, `image`, `media_decode`, and all `media_*` modules, now 20 probes total including W4/W7 additions) onto [`tests/media/wasm_parity_test.aln`](../../../tests/media/wasm_parity_test.aln#L1) under `--wasm-max-pages 4096` (256 MiB common resource envelope) on pinned Node (`v24.19.0`) and Bun (`1.3.11`), and retired the W1/W2 `wasm-blocker` path in [`tests/media/run_media_tests.aln`](../../../tests/media/run_media_tests.aln#L479).

W6-E extends [`tests/media/wasm_parity_test.aln`](../../../tests/media/wasm_parity_test.aln#L1) with:
1. A dedicated `r4_primitives` parity probe covering all 8 R4 builtins (validating portable Wasm32 bit-identity against x86-64 AVX2/SSSE3 and AArch64 NEON across all 4 `(wasm32-wasi | wasm32-web) x (simd | nosimd)` cells).
2. A `media_wasm_demo` H4 probe verifying zero host imports, linear-memory OOB rejection without trapping, repeated-call memory stability under `--wasm-max-pages 4096`, and pixel-exact output against native x86-64 `-O2`.
3. Cleanup of stale "waits for addendum" wording in [Design Section 6.5](alien-mobile-media-design.md#65-wasm32-builds-and-the-parallel-pool) and [Section 10.2 W1](alien-mobile-media-design.md#102-waves) upon W6 landing.

### 5.2 Wasm32 Linear-Memory FFI Bounds Hardening (`src/xa_air_rt_pal_ffi.aln`)

To guarantee zero Wasm traps and zero partial writes on out-of-bounds foreign pointers across H4 and the four explicitly hardened Wasm32 byte/pointer FFI operations (`ffi-ptr-add`, `ffi-read-bytes`, `ffi-write-bytes`, and `ffi-read-cstr`; fixed-width scalar FFI reads/writes such as `ffi-read-i32` are outside H4 and are not modified by W6):

- In [`rt_ffi_ptr_add_raw`](../../../src/xa_air_rt_pal_ffi.aln#L69), add an `(impl (wasm32 ...))` guard using [`rt_wasm_memory_size`](../../../src/xa_be_wasm.aln#L1118) (`top = (shl (call "rt_wasm_memory_size") 16)`):
  - Reject `(u> p top)`, `(and (>= off 0) (u> off (- top p)))`, or `(and (< off 0) (u> (- 0 off) p))` via `rt_ffi_trap_msg (data "rt_d_ffi_oob")` (a catchable Alien error, never a Wasm trap).
- In [`rt_ffi_ptr_add`](../../../src/xa_air_rt_pal_ffi.aln#L74), explicitly **bypass the inline positive-fixnum fast path** (lines 292-305) under `(impl (wasm32 ...))` so EVERY Wasm32 `ffi-ptr-add` call unconditionally flows through `rt_ffi_ptr_add_raw` and validates `[p, p + off] <= memory.size * 65536`.
- In [`rt_ffi_write_bytes`](../../../src/xa_air_rt_pal_ffi.aln#L82), under `(impl (wasm32 ...))`, route directly to `rt_ffi_write_bytes_slow` so `rt_ffi_ptr_add_raw p n` always validates `[p, p + n) <= top` before `memcpy`.
- In [`rt_ffi_read_cstr`](../../../src/xa_air_rt_pal_ffi.aln#L86), under `(impl (wasm32 ...))`, validate `0 < p <= top` and check each byte address `addr < top` before `(load i8 (i64->ptr addr) 0)` (raising catchable `rt_d_ffi_oob` instead of Wasm trapping when a non-NUL byte hits `top - 1`).

### 5.3 H4 Wasm32 Camera Demo ABI (`lib/media_wasm_demo.aln` + `examples/media/wasm_camera_demo.aln`)

Following [`examples/alien_browser/browser_wasm_core.aln`](../../../examples/alien_browser/browser_wasm_core.aln#L109), the H4 entrypoint compiles for `--target wasm32-web -O2 --wasm-strip --wasm-max-pages 4096` with **zero host imports** and exposes three `export-c` functions operating exclusively on caller-owned Wasm linear memory.

- **Caller-owned linear-memory lifetime:** the host/JS caller allocates and retains linear-memory spans for the duration of each synchronous call (never retained by H4 after return). Because Wasm linear memory grows monotonically (never shrinks), any span validated against `memory.size * 65536` before input reads remains valid for output writes.
- **No `(with-arena ...)` and composed H4 operation-live-object admission contract:** H4 executes inside the established W5 bounded scope (zero open `with-arena`, avoiding the W5 arena exclusion and `rt_ffi_state_set` arena-dirtying at [`src/xa_air_rt_pal_ffi.aln`](../../../src/xa_air_rt_pal_ffi.aln#L979)) using Wasm32 defaults (`FrameLimits`: `max_width = 4096`, `max_height = 4096`, `max_pixels = 16,777,216`, `max_bytes = 67,108,864`; `H4_MAX_BYTES = 67,108,864` = 64 MiB). Consistent with [W5 Addendum Section 7](alien-mobile-media-w5-addendum.md#7-wasm32-codec-promotion-and-default-wasm32-admission-limits-section-65), `H4_MAX_BYTES` is a conservative **operation-live-object budget**, not an instantaneous whole-instance linear-memory bound under copying GC (collector semi-spaces and inter-call garbage are bounded empirically by the 256 MiB `--wasm-max-pages 4096` soak gate below). Admission runs in two checked phases:
  - **Phase 1 (allocation-free overhead reservation, before `ffi-read-bytes`):** compute `B_in_y = cap_align(y_span)`, `B_in_uv = cap_align(uv_span)`, `B_out = cap_align(dst_bytes)`, `B_meta = B_cached_lut33 (431,360 B) + B_last_err (4,096 B)`, and `B_overhead = B_in_y + B_in_uv + B_out + B_meta`. If `B_overhead >= H4_MAX_BYTES`, reject immediately with `-3` before reading or allocating any buffer (for example, a `2x3` frame with huge `y-stride = 33,554,431` and `uv-stride = 67,108,862` is rejected before any `ffi-read-bytes` call).
  - **Phase 2 (bounded input copy, validated frame construction, and remaining-budget `pipeline-admit`):** copy the bounded Y and UV spans via `ffi-read-bytes`, construct the validated `nv21` `Frame` via `mf/frame-make`, and pass a reduced `PipelineLimits` with `max_working_bytes = H4_MAX_BYTES - B_overhead` into `media_pipeline/pipeline-admit` before running `pipeline-run` (returning `-3` if `pipeline-admit` rejects before allocating filter/resize tables). Thus total admitted operation-live objects (`B_overhead + B_pipe`) never exceed `H4_MAX_BYTES`.
- **Three exported C-ABI functions:**
  1. **`(export-c "media_wasm_init" media-wasm-init () -> i64)`:**
     - Eagerly initializes the module-local cached `lut-g5-reference-33` (`431,360` bytes) and clears the last error string; returns `0` on success. Calling `media_wasm_process_nv21_rgba` before `media_wasm_init` lazily initializes the same cache and succeeds deterministically.
  2. **`(export-c "media_wasm_process_nv21_rgba" media-wasm-process-nv21-rgba ((y-ptr c-ptr) (y-stride i64) (uv-ptr c-ptr) (uv-stride i64) (src-w i64) (src-h i64) (preset-id i64) (frame-seed i64) (dst-ptr c-ptr) (dst-cap i64) (dst-w i64) (dst-h i64)) -> i64)`:**
     - **Deterministic `preset-id` -> `PipeSpec` mapping:**
       - `0` (`none`): `OrderGradeThenResize`, `YuvLibyuvBt601`, `None` LUT, `preset-stages "none" frame-seed`.
       - `1` (`warm-film`): `OrderGradeThenResize`, `YuvLibyuvBt601`, `None` LUT, `preset-stages "warm-film" frame-seed` (uses explicit caller `frame-seed` for deterministic grain).
       - `2` (`mono`): `OrderGradeThenResize`, `YuvLibyuvBt601`, `None` LUT, `preset-stages "mono" frame-seed`.
       - `3` (`vivid`): `OrderGradeThenResize`, `YuvLibyuvBt601`, `None` LUT, `preset-stages "vivid" frame-seed`.
       - `4` (`vignette`): `OrderGradeThenResize`, `YuvLibyuvBt601`, `None` LUT, `preset-stages "vignette" frame-seed`.
       - `5` (`g5-static`): `OrderGradeThenResize`, `YuvLibyuvBt601`, `Some(cached lut-g5-reference-33)`, `[FilterContrast 282, FilterVignette 90 96 256]`.
       - **Resize policy:** when `(dst-w == src-w && dst-h == src-h)` use `NoResize`; otherwise use `(DoResize dst-w dst-h (ResizeArea))` for `preset-id == 5` (matching `pipe-spec-g5-static` at `1280x720` and supporting arbitrary valid `(dst-w, dst-h)` deterministically) and `(DoResize dst-w dst-h (ResizeBilinear))` for `preset-id in 0..4`.
     - **Validation and admission before any read, allocation, or write (fail-closed, zero traps, zero partial writes):**
       - Reject null pointers (`ffi-ptr-null?`), `preset-id` outside `0..5`, `frame-seed` outside `0..2147483647`, or any of `src-w, src-h, dst-w, dst-h` outside `1..4096` (`-1` invalid arg).
       - Validate `src-w <= y-stride <= flim.max_bytes`, `uv_row = 2 * ((src-w + 1) >> 1) <= uv-stride <= flim.max_bytes`, `y_span = (src-h - 1) * y-stride + src-w <= min(flim.max_bytes, 268435456)`, `uv_span = (uv_h - 1) * uv-stride + uv_row <= min(flim.max_bytes, 268435456)` (`uv_h = (src-h + 1) >> 1`), and `dst_bytes = dst-w * dst-h * 4 <= min(dst-cap, flim.max_bytes, 268435456)` (`-2` stride/capacity OOB).
       - Validate all three actual linear-memory spans `[y-ptr, y-ptr + y_span)`, `[uv-ptr, uv-ptr + uv_span)`, and `[dst-ptr, dst-ptr + dst_bytes)` against live `memory.size * 65536` via `(xa-try (lambda () (ffi-ptr-add ptr span)))` (Section 5.2); any failure returns `-2` before reading or writing a single byte.
       - Compute `B_overhead = B_in_y + B_in_uv + B_out + B_meta` and reject with `-3` if `B_overhead >= H4_MAX_BYTES` before any `ffi-read-bytes` call; otherwise read the bounded Y/UV spans, build the validated `nv21` `Frame`, and pass reduced `PipelineLimits` (`max_working_bytes = H4_MAX_BYTES - B_overhead`) into `media_pipeline/pipeline-admit` (`-3` admission/budget exceeded).
       - Note on overlap: because `ffi-read-bytes` copies Y and UV inputs into fresh Alien `u8-vec`s before `ffi-write-bytes` writes `dst-ptr`, caller buffer overlap is already safe and requires no separate overlap error code.
     - Execute serial `media_pipeline/pipeline-run`, verify planned output byte length equals `dst_bytes`, write packed `RGBA8` to `dst-ptr` via `ffi-write-bytes`, and return `dst_bytes > 0` on success, or negative error code (`-1` invalid arg, `-2` stride/capacity/linear-memory OOB, `-3` admission/budget exceeded, `-4` pipeline/execution failure or output length mismatch) while recording a bounded (`<= 4,096` byte) UTF-8 diagnostic in the last-error buffer.
  3. **`(export-c "media_wasm_last_error" media-wasm-last-error ((out-ptr c-ptr) (out-cap i64)) -> i64)`:**
     - Uses its own dedicated return-code space (distinct from `media_wasm_process_nv21_rgba`): validates `out-ptr` non-null (`-1` if null), `0 <= out-cap <= 65536`, `out-cap >= needed` (`-65536 - needed` if buffer too small, non-overlapping with `-1..-4`), and `[out-ptr, out-ptr + copy_len)` against live linear-memory size via `(xa-try (lambda () (ffi-ptr-add out-ptr copy_len)))` (`-2` if OOB) before calling `ffi-write-bytes`. Returns byte count written (`>= 0`, with `0` if no error).
- **Size and soak gates:** stripped `wasm_camera_demo.wasm <= 512 KiB` (`524,288` bytes), zero host imports, and a 20-frame repeated 1080p soak test under `--wasm-max-pages 4096` verifying bounded linear-memory pages and zero traps, all wired into `tests/media/wasm_parity_test.aln`.

---

## 6. Verification, Lean Proofs, and Merge Gates

Every gate below is required before merging W6 to `main`:

- **Compiler and runtime gates (R4 + R5 + Wasm FFI bounds):**
  - Exact byte-for-byte **Stage-2 == Stage-3 fixed point**, `make templates-check`, `make test` (`-O1 == -O2 == GC64K`), Phase 0 size lint (`xat-phase0-size-lint` and `xat-phase0-modlist-sync`), and `alien-fmt --check`.
  - **R4 differential fuzz suite ([`tests/media/r4_simd_test.aln`](../../../tests/media/r4_simd_test.aln), wired into `tests/media/run_media_tests.aln`):** compares every one of the 8 R4 builtins across:
    - x86-64 AVX2 (default), x86-64 SSSE3 (`ALIEN_NO_HW_MEDIA=2`), x86-64 portable scalar (`ALIEN_NO_HW_MEDIA=1`),
    - AArch64 NEON (`qemu-aarch64` default) and AArch64 scalar (`ALIEN_NO_HW_MEDIA=1`),
    - Wasm32 (`wasm32-wasi` and `wasm32-web`, SIMD128 on and off, pinned Node and Bun).
    - Edge matrix per builtin: lengths `0..65`, `127`, `128`, `129`, `4096`; unaligned offsets `0..31`; all `op in 0..5` (including exhaustive `256 x 256` verification of exact floor `avg` `(a + b) >> 1`); `u8-vec-byte-op` conflicting two-source overlap (`dst == a == b` with `aoff < doff < boff`); all `ch in {2, 3, 4}`; all `st_k in {0, 1, 2, 3, 4, -2, -4}` and `n_lanes in 1..4`; wide `|c_k| in 32768..65535`; compile-time 2-row affine loop regression test exercising bare-symbol `!u8-vec` (`y_frac`, `rgba_planes`, `dst`) and `!i64-vec` (`offs`) reuse across iterations with zero uniqueness errors; resample negative `taps-idx` (`-1`), non-monotonic `taps-off`, out-of-range weights/biases, full-range `i32` `hbuf` values (including `200000` and negative values) verifying 64-bit SIMD == scalar parity, `mode = 1` negative `S + round-bias`, Area vertical `v16` differential parity against [`area-v-u8`](../../../lib/media_geom.aln#L145), horizontal and vertical `> 65,536`-tap downscale fallback parity (for example `100000x1 -> 1x1`, `1x100000 -> 1x1`, `ch = 1`), banded `y0 > 0` and strided `dstride > dst-w * ch`, `dst-w == 0` empty span; overlapping `dst`/`src`/`lut` in both directions; affine `!u8-vec` vs shared `u8-vec`; out-of-bounds/bad-tag error parity; and sandbox mode 2 (`--sandbox --max-steps --max-bytes`) metered descriptor validation, saturating fuel fuzz test with repeated `taps-off` ranges, and immutability checks.
  - **R5 worker-cap test ([`tests/media/r5_pool_cap_test.aln`](../../../tests/media/r5_pool_cap_test.aln), wired into `tests/media/run_media_tests.aln`):** verifies `/proc/self/status` `Threads:` count equals `1` under `ALIEN_POOL_MAX_WORKERS=1`, `<= 2` under `=2`, `<= 4` under `=4`, and `1` under invalid values (`=0`, `=-1`, `=abc`, `=999999999999999999999`), tests `future` + `force` under `ALIEN_POOL_MAX_WORKERS=1`, and confirms bit-identical `media_par` outputs across all settings.
- **Fast LUT, admission, and camera/codec parity gates:**
  - `lut_fast_parity` test in `tests/media/media_lut_test.aln`: exhaustive 256-entry axis table + 8-corner + 6-tetrahedra + random-table bit-identity check between fast `lut-apply-buf!` and Lean-proved P8 `mg/lut-*`.
  - Exact `bound - 1` / `bound` admission regression tests for `B_yuv_lut`/`B_yuv_row`/`W_yuv_setup`, `B_filt_luts`/`W_filt_luts`/`B_filt_row` (including 100 brightness stages on `1x1` via `filter-frame`), `B_lut_axis`/`W_lut_axis`, and `pipeline-admit`.
  - PNG `Up` direct-path regression tests covering `y == 0` Filter 2, mixed Filter 2 -> Filter 1/3/4 transitions (`prev` resync), and all PNG color types.
  - Full `MEDIA_TIER=full make test-media` (zero failures, zero unexpected skips), `MEDIA_ORACLES_OK` against pinned libyuv/libpng/libwebp, and `make verify-media` (`0 sorry` / `0 sorryAx`, including updated `check-media-extraction.aln` + negative self-tests).
- **Downstream, Wasm32, and Browser gates:**
  - Wasm32 FFI linear-memory bounds negative tests exercising `p = top - 1, span = 2` on `ffi-ptr-add` AND non-NUL byte at `top - 1` on `ffi-read-cstr` (zero Wasm traps, catchable OOB error).
  - H4 Wasm32 OOB pointer/stride/cap tests (zero Wasm traps, zero partial writes), pre-allocation composed budget rejection test (`2x3` frame with huge strides `33,554,431` / `67,108,862` rejected with `-3` before any read or allocation), `media_wasm_last_error` `-1`/`-2`/`-3 - needed` tests, `preset-id 0..5` + `frame-seed` determinism tests, `init`-before-`process` and `process`-before-`init` tests, and 20-frame 1080p repeated-call soak test under `--wasm-max-pages 4096`.
  - Browser 5-profile Wasm32 size check (`ab_core.wasm`, `ab_slim.wasm`, `ab_web.wasm`, `ab_media.wasm`, `ab.wasm`, zero host imports, zero regressions vs pre-W6 baseline).
  - Downstream suites: `make test-lib-fast`, `make check-test-hygiene`, `./tools/scripts/sync-doc-links.aln --check`, and `bench/media/gen_charts.aln --check`.
- **Benchmarks:** matched interleaved A/B camera and PNG runs on x86-64 (`ALIEN_POOL_MAX_WORKERS=1` and `=4`), refreshing `bench/media/results.json`, `docs/assets/bench/media/*.svg`, and [`docs/benchmarks.md`](../../benchmarks.md) in the W6 implementation PR.
