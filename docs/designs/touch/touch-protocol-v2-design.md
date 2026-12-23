# AlienTouch Protocol & Layout Engine v2 Wiring Design

**Status:** Wave 13B Design - Rev 5 (approved per `docs/design-review.md`)
**Scope:** End-to-end wiring of Layout Engine v2 (`flex-wrap`, `align-content`, RTL/Bidi) into `touch.ui`/`touch.dsl`/`touch.fe`/`touch.layout` and `ext/touch/core/am_{val,aot_rt,vm,layout}.*`, plus `AMBS v2` multi-chunk (`CONTINUES`) host transport across iOS, Android, and Web/Wasm32, plus Lean 4 formal verification expansion (`135 -> 153`).
**Non-goals:** Zero changes to core `src/` compiler files, zero cryptography, zero desktop scope, zero growth to `AM_SLAB_WIDGET` or `sizeof(AmLayoutStyle)`.

---

## 1. Architecture & Zero-Bloat Wire Semantics

### 1.1 Zero-Growth `AmLayoutStyle.layout_flags` (8-Bit Packed)

`AmLayoutStyle` (`ext/touch/core/am_aot_rt.h`) currently ends with `uint8_t _pad0` (total size `60 B`, verified by `_Static_assert(sizeof(AmLayoutStyle) == 60)`). We repurpose `_pad0` as `uint8_t layout_flags` (`sizeof(AmLayoutStyle) == 60`, `sizeof(AmVNodeObj)` unchanged, `sizeof(AmTNode) == 144`, `AM_SLAB_WIDGET` unchanged):

- **Bits `[1:0]` - `flex_wrap` (`layout_flags & 0x03U`):**
  - `0 = AM_FLEX_NOWRAP` (default; bit-identical to v1 single-line flexbox)
  - `1 = AM_FLEX_WRAP` (forward cross-axis line stacking: top-to-bottom for `HSTACK`, left-to-right for `VSTACK`)
  - `2 = AM_FLEX_WRAP_REVERSE` (reverse cross-axis line stacking: bottom-to-top for `HSTACK`, right-to-left for `VSTACK`; `align-content` distributes lines over the cross axis in the reversed order matching `lib/touch/layout_v2.aln` and `ext/touch/core/am_layout.c`)
  - `3` = reserved (fail-closed `AM_ERR_INVALID`)
- **Bits `[4:2]` - `align_content` (`(layout_flags >> 2) & 0x07U`):**
  - `0 = AM_ALIGN_CONTENT_START`
  - `1 = AM_ALIGN_CONTENT_CENTER`
  - `2 = AM_ALIGN_CONTENT_END`
  - `3 = AM_ALIGN_CONTENT_SPACE_BETWEEN`
  - `4 = AM_ALIGN_CONTENT_SPACE_AROUND`
  - `5 = AM_ALIGN_CONTENT_STRETCH` (distributes positive leftover cross space `extra = cross_size - used_cross` equally across `nlines` lines as `q = extra / nlines` plus `+1` for the first `extra % nlines` lines, matching `lib/touch/layout_v2.aln` and `ext/touch/core/am_layout.c`)
  - `6..7` = reserved (fail-closed `AM_ERR_INVALID`)
- **Bit `[5]` - `dir` (`(layout_flags >> 5) & 0x01U`):**
  - `0 = AM_DIR_LTR` (default; bit-identical to v1)
  - `1 = AM_DIR_RTL` (single-pass horizontal child mirroring over container width `W`)
- **Bits `[7:6]` - reserved:**
  - Must be `0` (`(layout_flags & 0xC0U) != 0U` -> fail-closed `AM_ERR_INVALID`).

Canonical predicate (identical in C11, pure-Alien `touch.ui`, and Lean 4):
```
layout_flags_valid(f) :=
    0 <= f <= 63
    && (f & 0x03) <= 2
    && ((f >> 2) & 0x07) <= 5
```

### 1.2 Backward-Compatible `VNode` Style Encoding (17 or 18 `I_MOB` Elements)

- Existing compiled `AMBC v1`, C11 AOT, Direct ARM64 AOT, and Direct Wasm32 AOT apps pass either `nil` (`default-style`) or a 17-element `vec` (`AM_VN_STYLE_FIELDS = 17`) to `MAKE_VNODE`.
- `vn_parse_style` (`ext/touch/core/am_vm.c`) accepts:
  - `AM_NIL` -> `vn_default_style` (`layout_flags = 0`)
  - `n == 17` -> legacy v1 style (`layout_flags = 0`, backward compatible)
  - `n == 18` -> Layout v2 style where `el[17]` is decoded into signed `int64_t v` via `am_val_get_i64` and validated strictly as `v >= 0 && v <= 63` (preventing negative signed-to-unsigned wrap) AND `(v & 3) <= 2 && ((v >> 2) & 7) <= 5` **before** casting to `uint8_t`; any out-of-range value or reserved bit fails closed with `AM_ERR_INVALID`.
- `touch.fe` (`lib/touch/fe.aln`) extends `make-style` to accept `17` or `18` args and adds pure builtin helper `pack-layout-flags (wrap align-content rtl)`. No new `AMBC v1` opcodes, no new `AMBP v1` opcodes, and zero ABI changes across `bc_emit.aln`, `aot_c11_emit.aln`, `aot_arm64*.aln`, or `aot_wasm32*.aln`.

### 1.3 Layout Engine Semantics (`ext/touch/core/am_layout.c` & `lib/touch/layout.aln`)

All coordinates remain exact `q4` signed 32-bit integers (`1/16 pt`) bounded by `[0, AM_Q4_COORD_MAX]`, with fuel/work accounting charged identically to v1:

1. **Fast path (`layout_flags == 0`):** zero behavioral change from v1 (0 extra work, 0 extra scratch, byte-exact existing `AMBP` output across all existing apps and tests).
2. **Multi-line `flex-wrap` (`flex_wrap != AM_FLEX_NOWRAP`) - Zero Stale-Height Two-Pass Ordering:**
   - **`AM_VIEW_HSTACK` with wrap (horizontal lines against `inner_w`):**
     - **Pass 1 (`lay_assign_w`) - Finalize wrapped line widths & persist line boundaries BEFORE height measurement:** `W` (hence `inner_w = max(0, W - pad_left - pad_right)`) and every child's clamped main basis/intrinsic width + `flex_grow`/`flex_shrink` are already known in Pass 1.
       Pass 1 greedily partitions children into lines against `inner_w` (using original unclamped bases) and runs `am_flex_resolve` per line to determine each child's **exact final width `cw`** (storing `c->w = cw` and invoking `lay_assign_w(child, cw)`).
       It persists each child's Pass-1 line index (`L->aux[c].wrap_line`) and the parent's line count (`L->aux[idx].wrap_line_count`) in the per-turn `Lay.aux` array.
     - **Pass 2 (`lay_intrinsic_h` & `lay_assign_h`) - Reuse persisted Pass-1 line boundaries:** Neither `lay_intrinsic_h` nor `lay_assign_h` ever re-partitions children by their shrunk `c->w` (preventing e.g. `[120, 30]` shrunk to `[70, 30]` from merging onto one line).
       Both stages iterate the exact persisted Pass-1 line ranges `(wrap_line == 0 .. wrap_line_count - 1)`, computing each line's cross height (`max(c->h)`), per-line `justify-content` `x` offsets via `am_flex_positions` on the finalized `c->w`, and `align-content` (`START`, `CENTER`, `END`, `SPACE_BETWEEN`, `SPACE_AROUND`, `STRETCH`) `y` offsets + `WRAP_REVERSE` cross-axis ordering.
       For `auto`-height `HSTACK`, `lay_intrinsic_h` returns exact `sum(line_h) + (nlines - 1) * gap + pad_top + pad_bot`.
   - **`AM_VIEW_VSTACK` with wrap (vertical columns against `inner_h`):**
     - **Deterministic constraint rule (no chicken-and-egg, no width mutation in Pass 2):** A `VSTACK` wraps into multiple vertical columns **only when its height is explicitly constrained** (`s->h_q4 >= 0`, so `inner_h = max(0, H - pad_top - pad_bot)` is fixed in Pass 2).
     - When `s->h_q4 < 0` (`auto` height), `VSTACK` deterministically degrades to single-column `AM_FLEX_NOWRAP`.
     - When `s->h_q4 >= 0`:
       - Pass 1 resolves each child's final width `cw` (its clamped intrinsic/explicit width within `inner_w`).
       - Pass 2 runs the inline vertical column wrapper in `ext/touch/core/am_layout.c` (mirroring `lib/touch/layout_v2.aln` `flex-wrap-layout` with `is_column = true`, `main_size = inner_h`, `cross_size = inner_w`).
         It resolves vertical `flex_grow`/`flex_shrink` + `justify-content` per column and horizontal `align-content` + `WRAP_REVERSE` across columns without modifying any child's Pass-1 width `cw`, keeping wrapped text heights consistent.
   - **Scratch arena safety & inductive invariant:** Forward (`fwd_used`) and backward (`back_used`) allocations in `app->layout_scratch` maintain the inductive invariant `fwd_used + back_used <= L->scratch_cap` (base case: `0 + 0 <= cap`).
     Every allocation returns `AM_ERR_OOM` (fail-closed) when `need > L->scratch_cap - fwd_used - back_used` and advances the cursor otherwise, so the subtraction never underflows and forward/backward slices never overlap. Work units (`O(n)`) are charged via `lay_charge` (`AM_ERR_FUEL`).
   - **Zero-line and single-line boundary safety:** `n == 0` emits `0` lines and `0` cross extent; `SPACE_BETWEEN` with `nlines <= 1` places line 0 at `0` without dividing by `(nlines - 1)`; `SPACE_AROUND` with `nlines == 0` returns immediately without dividing by `nlines`.
3. **Single-Pass Horizontal RTL Mirroring (`dir == AM_DIR_RTL`) - Zero Double-Swap:**
   - Children are always laid out in **logical coordinates** first using `pad_start = s->pad_left_q4` and `pad_end = s->pad_right_q4`, so a start-aligned child begins at `x_log = pad_start`.
   - Once at the end of `lay_assign_h` for `HSTACK`, `VSTACK`, `BOX`, or `ZSTACK`, every child's final `x_log` is mirrored once across outer container width `W` and clamped:
     ```
     raw_x = (int64_t)W - (int64_t)x_log - (int64_t)child.w
     x_rtl = clamp(raw_x, 0, AM_Q4_COORD_MAX)
     ```
   - `am_layout.c` never pre-swaps `pad_left_q4`/`pad_right_q4` before mirroring, eliminating any double-swap. `insets-logical->physical` remains a standalone pure-Alien utility in `lib/touch/layout_v2.aln` for callers that do not mirror outer coordinates.
4. **Pure-Alien Mirror (`lib/touch/layout.aln`, `lib/touch/ui.aln`, `lib/touch/dsl.aln`):**
   - `Style` adds `layout-flags` (default `0`), keeping `make-style` backward-compatible alongside `make-style-v2`, `pack-layout-flags`, `style-with-wrap`, `style-with-align-content`, and `style-with-rtl`.
   - `touch.layout` follows the exact same Pass-1 width finalization, Pass-2 wrap placement, and single-pass clamped RTL mirror, guaranteeing bit-exact `q4` parity with `ext/touch/core/am_layout.c`.

---

## 2. `AMBS v2` Multi-Chunk Host Transport (`CONTINUES`)

`ext/touch/core/am_ambp_stream.{h,c}` (Wave 12C) already defines and proves the freestanding `AMBS v2` 24-byte chunk envelope (`magic="AMBS"`, `version=2`, `flags`, `view_epoch`, `frame_seq`, `chunk_idx`, `chunk_count`, `payload_len`) and fail-closed `AmAmbpStreamReader`.

Wave 13B wires `AMBS v2` end-to-end into all three platform hosts without modifying the existing single-buffer `AMBP v1` hot path:

### 2.1 Shared Watermark, Envelope-vs-AMBP Binding & Two-Phase Atomic Apply

Each host owns one bounded reassembly buffer (`AMBS_HOST_CAP = 65536 B`), one `AmAmbpStreamReader`, and two monotonic tuples shared with direct single-buffer `AMBP v1` apply:
- **Applied watermark:** `(applied_epoch, applied_seq, has_applied)` - updated **only after** native reconciliation succeeds (`AM_OK`), whether triggered by direct `AMBP` apply or completed `AMBS` apply.
- **In-flight watermark:** `(inflight_epoch, inflight_seq, has_inflight)` - active while chunks `0 .. chunk_count - 2` have been accepted and the stream is neither complete nor aborted.
- **Effective admission watermark:** `wm = max(applied, inflight)` (comparing lexicographically on `(epoch, seq)` when both are present).

Strict universal monotonic ordering law (zero same-epoch rollback loopholes):
Every accepted frame (whether `FULL_RESET` or incremental, and whether delivered via `AMBS` or direct `AMBP`) MUST satisfy strict lexicographic monotonicity **`(epoch, seq) > watermark`**, i.e., `epoch > wm.epoch || (epoch == wm.epoch && seq > wm.seq)`.
Any full reset that restarts `frame_seq = 0` MUST increment `view_epoch` (`epoch > wm.epoch`); a same-epoch `FULL_RESET` MUST carry a strictly newer `frame_seq > wm.seq`.
Consequently `(applied_epoch, applied_seq)` is strictly monotonic for the entire lifetime of a host, so a delayed pre-reset frame can NEVER be replayed.

1. **`chunk_idx == 0` admission (protects both applied AND in-flight frames):**
   - If either `has_applied` or `has_inflight` is set, require `(h.view_epoch, h.frame_seq) > wm` strictly (rejecting stale frames, duplicate chunk-0 retries, same-epoch lower-seq resets, and out-of-order frames like seq 11 while seq 12 is in flight -> fail-closed `AM_ERR_RELOAD_SEQ` without disturbing the active stream).
   - Only after passing admission does chunk 0 reset `AmAmbpStreamReader`, record `chunk0_flags = h.flags`, set `has_inflight = true` with `(h.view_epoch, h.frame_seq)`, and copy chunk 0 payload.
2. **Continuation chunks `0 < chunk_idx < chunk_count` (not a new admission):**
   - Continuations match the already-admitted in-flight tuple (`has_inflight == true`, exact `(view_epoch, frame_seq, chunk_count)`, `chunk_idx == expected`, `AMBS_FLAG_FULL_RESET == 0`, and `AMBS_FLAG_CONTINUES == (chunk_idx + 1 < chunk_count)`). Any error sets `reader.aborted = true`, clears `has_inflight`, and returns negative `AmStatus` with zero native mutations.
3. **Envelope-vs-Embedded `AMBP v1` Header Binding & Completion Freshness Check (not a new admission; rechecks `applied`):**
   - Once the final chunk completes (`am_ambs_reader_is_complete(&reader)`), BEFORE touching any native view, parse the reassembled `AMBP v1` 20-byte header (`am_ambp_parse_header`) and verify:
     - `bp_view_epoch == reader.view_epoch`
     - `bp_frame_seq == reader.frame_seq`
     - `((bp_flags & AMBP_FLAG_FULL_RESET) != 0) == ((chunk0_flags & AMBS_FLAG_FULL_RESET) != 0)`
     - Strict freshness against `applied` at completion time: if `has_applied`, require `(reader.view_epoch, reader.frame_seq) > (applied_epoch, applied_seq)` strictly.
   - Any mismatch or stale frame aborts fail-closed (`AM_ERR_INVALID` / `AM_ERR_RELOAD_SEQ`), clears `has_inflight`, touches zero native views, and leaves `(applied_epoch, applied_seq)` unchanged.
4. **Two-Phase Validate-Before-Mutate Atomicity:**
   - Every host reconciler (`am_ios_apply_patch`, `AlienViewReconciler.apply`, `am_web_reconciler.apply`) validates the **entire** `AMBP` op stream in a read-only pass (checking header, `op_count`, exact byte consumption, every opcode/prop/bounds) **before** executing any native UIKit/Android/DOM mutation.
     A stream with valid leading ops (e.g., `OP_CREATE`) followed by a malformed trailing op MUST fail closed with `AM_ERR_INVALID` and **zero native view mutations**, leaving `(applied_epoch, applied_seq)` unchanged.
5. **Direct `AMBP` Admission Against `wm = max(applied, inflight)`, Watermark Commit & In-Flight Invalidation:**
   - Direct single-buffer `AMBP` apply enforces the **exact same universal admission law** against `wm = max(applied, inflight)`: when either `has_applied` or `has_inflight` is true, require `(bp_epoch, bp_seq) > wm` strictly (rejecting stale frames, same-epoch lower-seq resets, AND out-of-order direct frames such as direct `(7, 11)` while `AMBS` `(7, 12)` is in flight with `AM_ERR_RELOAD_SEQ`, touching zero native views and leaving the active `(7, 12)` stream intact).
   - Only after the native reconciler returns `AM_OK` does the host commit `(applied_epoch, applied_seq) = (epoch, seq)` (via internal commit on iOS, `nativeCommitAmbsApplied(handle, epoch, seq)` on Android, and `am_wasm_ambs_commit(epoch, seq)` on Web/Wasm32).
   - **In-flight invalidation on direct `AMBP` commit:** Whenever a newer direct `AMBP` apply (e.g., `(7, 13) > wm`) succeeds and advances `(applied_epoch, applied_seq)`, any in-flight `AMBS` stream (`(inflight_epoch, inflight_seq) <= (applied_epoch, applied_seq)`) is immediately aborted and cleared (`has_inflight = false`, `reader.aborted = true`) so subsequent chunks of the superseded stream fail closed with `AM_ERR_RELOAD_SEQ` and can never regress native views.

### 2.2 Public Host APIs & Thread-Safety Contract

All host APIs enforce the existing AlienTouch single-UI-thread confinement contract (main thread on iOS, Android main/UI looper thread checked & synchronized on `AlienTouchHost`, single JS main thread on Web):
- **iOS (`ext/touch/ios/am_ios_reconciler.{h,c}`, `AMUIKitHost.{h,m}`):**
  - `int am_ios_apply_ambs_chunk(AmIosReconciler *r, const uint8_t *chunk, size_t len, uint32_t *out_applied);`
  - `- (int)applyAmbsChunk:(NSData *)chunk;` (validates envelope-vs-AMBP header + runs full pre-validated `am_ios_apply_patch` + commits applied watermark iff `AM_OK`).
- **Android (`ext/touch/android/am_jni_bridge.c`, `AlienJniBridge.java`, `AlienTouchHost.java`):**
  - `nativeApplyAmbsChunk(long handle, byte[] chunk, int len)` validates admission & envelope-vs-AMBP header; returns `AM_STATUS_PATCH_PENDING` (`2`) while buffering, `AM_OK` (`0`) when verified and ready, or negative `AmStatus` on abort.
  - `AlienTouchHost.applyAmbsChunk(byte[] chunk)` runs synchronized on the UI thread, retrieves the verified `AMBP` buffer via `nativeTakeCompletedAmbs(handle)`, applies it through `AlienViewReconciler.apply` (which validates all ops before mutating views), and calls `nativeCommitAmbsApplied(handle, epoch, seq)` **only if** `reconciler.apply` succeeds (`AM_OK`); direct `AMBP` apply also calls `nativeCommitAmbsApplied` on success.
- **Web / Wasm32 (`ext/touch/web/am_wasm_exports.c`, `ext/touch/web/am_web_host.mjs`):**
  - Wasm exports `am_wasm_ambs_feed(ptr, len)`, `am_wasm_ambs_ptr()`, `am_wasm_ambs_len()`, and `am_wasm_ambs_commit(epoch, seq)` backed by a 64 KiB static BSS reassembly buffer in Wasm linear memory.
  - `am_web_host.mjs`: `applyAmbsChunk(u8)` feeds chunks, invokes `reconciler.apply` (pre-validated before DOM mutations), and calls `am_wasm_ambs_commit` only on success; direct `applyPatch` commits the same watermark on success.

---

## 3. Safety Argument, Budgets & Wasm32 Witness Invariants

- **Memory safety (freestanding C11):** Zero `malloc`, zero libc headers, zero VLAs. Inductive scratch invariant `fwd_used + back_used <= L->scratch_cap` (Section 1.3) enforced before every allocation (`AM_ERR_OOM`). Overflow-safe payload bounds (`payload_len > dst_cap - bytes_written`).
- **Slab & binary budgets:**
  - `_Static_assert(sizeof(AmLayoutStyle) == 60)` and `_Static_assert(sizeof(AmTNode) == 144)`.
  - `AM_SLAB_WIDGET` stays unchanged (`629,056 B` AOT-only / `<= 1 MiB` dev).
  - **Wasm32 budgets:** Release `.wasm` code+data stays `<= 48 KiB` gzipped (64 KiB BSS contributes `0 B` to `.wasm` file size and `+1` linear memory page at runtime), and the linked recursion stack witness remains exact at **`12,704 B`**.
  - `ext/touch/web/build_wasm.aln` SHA-256 `bound-sources` updated for `am_layout.c`, `am_vm.c`, and added `am_layout_v2.c` / `am_ambp_stream.c`.
  - Zero dev/hot-reload/tape symbols under `-DALIEN_TOUCH_RELEASE` and zero VM symbols under `-DALIEN_TOUCH_AOT_ONLY`.
- **Non-core host integration tests (per `docs/design-review.md`):**
  - **Wave 13B C11 + Alien differential parity suite (`tests/touch/test_layout_v2_e2e.{aln,c}`):** verifies 17-arg vs 18-arg `make-style`, Pass-1 width finalization for wrapped `HSTACK` with growing/shrinking children (height measurement matches final width), and explicit-height vs auto-height `VSTACK` wrap.
    It further covers `WRAP_REVERSE` & all 6 `align-content` modes, single-pass `RTL` mirror (`x_rtl = W - p_start - w`, overflow clamp), fail-closed negative/reserved flag bits, and bit-exact `AMBP` parity between `am_layout.c` and `touch.layout`.
  - **Wave 13B Host `AMBS v2` atomicity & ordering tests (iOS `test_ios_ui_v1.c`, Android `AndroidBridgeHardening.java`, Web `slice_w_wasm_test.aln`):** verify:
    - multi-chunk apply and envelope-vs-AMBP header mismatch rejection;
    - stale/out-of-order chunk-0 rejection against **both** applied and in-flight frames (seq 11 rejected while seq 12 in flight);
    - **same-epoch lower-seq `FULL_RESET` rejection** (`(7, 5)` rejected after `(7, 13)`, whereas `(8, 0)` with `FULL_RESET` succeeds and blocks delayed `(7, 12)`);
    - **direct-AMBP vs in-flight-AMBS interleaving** (with `(7, 10)` applied and `AMBS` `(7, 12)` in flight: direct `(7, 11)` is rejected with zero mutation and leaves `(7, 12)` intact; direct `(7, 13)` succeeds and invalidates `(7, 12)` so its continuation fails closed);
    - **atomic rollback / zero native mutations** on a valid leading `OP_CREATE` followed by a malformed trailing op.

---

## 4. Lean 4 Formal Verification Plan (`135 -> 153`, +18 Init-Only Proofs)

Appended to `lib/touch/verify_touch_theorems.lean` (Init-only, 0 `sorry`, `#print axioms` clean, bumping `min-touch-theorems = 153` in `tests/touch/test_wave1c_verify.aln`):

1. `touch_layout_flags_zero_canonical` - `layout_flags = 0` decodes to `(NOWRAP, START, LTR)` and is valid.
2. `touch_layout_flags_pack_valid` - packing any `wrap <= 2`, `ac <= 5`, `rtl <= 1` produces `layout_flags_valid = true` and `< 64`.
3. `touch_layout_flags_roundtrip_wrap` - unpack(pack(w, ac, r)).wrap == w.
4. `touch_layout_flags_roundtrip_align_content` - unpack(pack(w, ac, r)).align_content == ac.
5. `touch_layout_flags_roundtrip_rtl` - unpack(pack(w, ac, r)).rtl == r.
6. `touch_layout_flags_reject_wrap3` - `(f & 3) == 3` always fails `layout_flags_valid`.
7. `touch_layout_flags_reject_ac6` - `((f >> 2) & 7) >= 6` always fails `layout_flags_valid`.
8. `touch_layout_flags_reject_high_bits` - `f >= 64` always fails `layout_flags_valid`.
9. `touch_rtl_logical_start_lands_at_right_edge` - end-to-end composition proof: a child laid out at logical start `x_log = p_start` with `p_start + w <= W` mirrors to `x_rtl = mirror(W, p_start, w)` satisfying `W - (x_rtl + w) == p_start`.
10. `touch_rtl_mirror_preserves_bounds` - `0 <= x` and `x + w <= W` implies `0 <= mirror(W, x, w)` and `mirror(W, x, w) + w <= W`.
11. `touch_rtl_mirror_reverses_order` - non-overlapping siblings `x1 + w1 <= x2` with `x2 + w2 <= W` reverse cleanly to `mirror(W, x2, w2) + w2 <= mirror(W, x1, w1)`.
12. `touch_wrap_empty_zero_lines` - `n = 0` wrapped items produce `0` lines and `0` cross extent.
13. `touch_align_content_space_between_one_line_no_div_zero` - `SPACE_BETWEEN` with `nlines <= 1` yields offset `0` and gap `0` without division by zero.
14. `touch_align_content_space_around_zero_lines_no_div_zero` - `SPACE_AROUND` with `nlines == 0` yields offset `0` and gap `0` without division by zero.
15. `touch_ambs_single_chunk_completes_immediately` - `chunk_count = 1`, `chunk_idx = 0`, `CONTINUES = 0` transitions directly to `complete` with exact payload bytes.
16. `touch_ambs_nonfinal_requires_continues` - `chunk_idx + 1 < chunk_count` with `CONTINUES = 0` always aborts.
17. `touch_ambs_final_forbids_continues` - `chunk_idx + 1 == chunk_count` with `CONTINUES = 1` always aborts.
18. `touch_ambs_abort_blocks_apply` - `aborted = true` implies `complete = false` (zero partial native application).
