# AlienTouch Variable-Height LazyList & Native Primitives Host Wiring (Design)

- **Status:** Approved (unanimous 3-way adversarial design review per [`docs/design-review.md`](../../design-review.md))
- **Scope:** Host-side wiring of `ext/touch/core/am_layout_v2.{h,c}` (`AmVarList` Fenwick variable-height `LazyList` + scroll-anchor stability) and `ext/touch/core/am_primitives.{h,c}` (sticky section headers, pull-to-refresh / bottom-sheet / swipe-action gesture reducers) across iOS, Android, Web/Wasm32, and `touch_cli.aln a11y-lint`, plus formal Lean 4 proofs (`lib/touch/verify_touch_theorems.lean`: `157 -> 177` public Init-only zero-sorry theorems).
- **Non-Goals:** Zero changes to `AM_SLAB_WIDGET` (`629,056 B`), `sizeof(AmTNode)` (`144 B`), `sizeof(AmLayoutStyle)` (`60 B`), `AMBP v1` / `AMBS v2` wire framing, or `src/` compiler internals.

---

## 1. Motivation & Hard Constraints

Waves 11 and 12 added freestanding, zero-allocation C11 units (`ext/touch/core/am_layout_v2.{h,c}` and `ext/touch/core/am_primitives.{h,c}`) with bit-exact pure-Alien mirrors (`lib/touch/layout_v2.aln` and `lib/touch/primitives.aln`), while only `am_prim_sheet_anchor` was wired into Android JNI.

Wiring these subsystems end-to-end across iOS, Android, Web/Wasm32, and the CLI must satisfy every hard gate:

1. **Zero Slab & Struct Growth (Verified by Artifact Gate):** `AM_SLAB_WIDGET`, `sizeof(AmTNode) == 144`, and `sizeof(AmLayoutStyle) == 60` remain unchanged (`_Static_assert` + `test_compact_slab.c`).
2. **Zero Heap Allocation in Core C11:** `am_layout_v2.c` and `am_primitives.c` remain freestanding (`0` malloc, `0` libc, `0` static mutable globals).
3. **Owner-Thread Confinement:** Every host controller (`AmIosHost`, `AlienTouchHost` / `AmAndroidSlot`, and Wasm32 host) is strictly confined to the UI/owner thread, matching existing reconciler/physics lifecycle rules. Destroy tears down and zeroes all host-owned `AmVarList` memory.
4. **Shared Coordinate Envelope & Overflow Safety:**
   - All item heights are clamped to `[AM_VARLIST_MIN_H_Q4 (16), AM_Q4_COORD_MAX (536870911)]`.
   - With `count <= AM_VARLIST_MAX_ITEMS (65536)`, total Fenwick height is strictly bounded by `65536 * 536870911 < 2^45 < AM_VARLIST_COORD_MAX (2^46)`.
   - Host-facing scroll/viewport/section coordinates enforce `|coord| <= AM_VARLIST_COORD_MAX` (`1LL << 46`, strictly larger than max total height `2^45` and well within `2^61` so all subtractions/additions are exact and free of signed-overflow UB; `am_varlist_anchor_scroll` additionally performs two's-complement `uint64_t` shifting and clamps into `[0, max_scroll]`).
   - `am_prim_sticky_header` uses unsigned `uint64_t` endpoint subtraction (`(uint64_t)next_top - (uint64_t)y`) and clamps `height` via `extent(h) in [0, 1000000000]`.
5. **Release Wasm32 Size & Stack Witness Gates:** `ext/touch/web/build_wasm.aln --release` must pass with `alien_touch_vm.wasm <= 48 KiB` (`49,152 B`) gzip-9 AND exact **`12,704 B`** release stack witness (`12,720 B` dev), verified directly on the built `.wasm` artifact.
6. **Zero Release Bloat for A11y Linting:** `touch_cli.aln a11y-lint` runs strictly in pure-Alien dev tooling (`0 B` in iOS/Android/Wasm32 release binaries).

---

## 2. Host Variable-Height LazyList Controller (`AmVarList`)

### 2.1 Validate-Before-Mutate Lifecycle & Bounds Contract

Each host manages an optional, lazily initialized `AmVarList` separate from `AM_SLAB_WIDGET`:

- **Capacity Limits:** `AM_VARLIST_MAX_ITEMS = 65536` on native iOS/Android (`65536 * 4 + 65537 * 8 = 786,440 B` max); `AM_WASM_VARLIST_MAX_ITEMS = 4096` on Wasm32 (`4096 * 4 + 4097 * 8 = 49,160 B <= 65,536 B`, one 64 KiB page).
- **Atomic Re-Init (`varlistInit(count, defaultHeightQ4)`):**
  - **Step 1 (Validate):** Reject `count == 0` or `count > host_max_cap` with `AM_ERR_INVALID` **without modifying** any existing `AmVarList`.
  - **Step 2 (Allocate on native / ensure single lazy page on Wasm32):**
    - On native (iOS/Android), allocate *new* `heights` (`calloc(count, sizeof(int32_t))`) and *new* `bit` (`calloc(count + 1, sizeof(int64_t))`) **before** freeing the old buffers. If either allocation fails, free any partial new allocation and return `AM_ERR_OOM` leaving the previous valid `AmVarList` completely intact.
    - On Wasm32, `am_wasm_exports.c` uses a fixed tier slab `[__heap_base, tier_end)` (`tier_pages`: 22/57/110 release pages) with no general bump allocator past `tier_end`; lazy regions (`dev_tape`, `wasm_ambs_region`, and `wasm_varlist_region`) each reserve disjoint 64 KiB pages strictly at or above `tier_end` via monotonic `__builtin_wasm_memory_grow(0, 1U)`. The reservation `wasm_varlist_region` is instance-scoped and separate from logical list state (`wasm_varlist`, `wasm_varlist_inited`):
      - Re-init in the same or smaller tier (`wasm_varlist_region != 0 && (uint64_t)wasm_varlist_region >= tier_end`) reuses the exact same 64 KiB page with zero additional `memory.grow`.
      - If a later `am_wasm_init` raises `tier_end` past `wasm_varlist_region`, the `>= tier_end` guard treats the old address as belonging to the new tier and grows one fresh page past the new `tier_end`.
      - On `am_wasm_destroy`, logical state (`wasm_varlist = {0}`, `wasm_varlist_inited = false`) and `wasm_varlist_out[0..5]` are zeroed, and if `wasm_varlist_region >= tier_end` then `[wasm_varlist_region, wasm_varlist_region + 49160)` is wiped to zero while retaining `wasm_varlist_region` for zero-growth reuse across same-tier `init -> destroy -> init`.
      - If `memory.grow(1)` fails, `am_wasm_varlist_init` returns `AM_ERR_OOM` without mutating any existing initialized state.
  - **Step 3 (Commit):** Initialize the new buffers via `am_varlist_init`, swap them into the host controller, and free the prior native buffers.
- **Anchored Height Update (`am_varlist_set_height_anchored` in `ext/touch/core/am_layout_v2.{h,c}`):**
  ```c
  int am_varlist_set_height_anchored(AmVarList *vl, uint32_t idx, int32_t new_h_q4,
                                     uint32_t anchor_idx, int64_t old_scroll_q4,
                                     int64_t viewport_h_q4,
                                     int64_t *out_delta, int64_t *out_new_scroll);
  ```
  - **Validate-before-mutate:** Return `AM_ERR_INVALID` before mutating `vl` or `*out_*` if any of:
    - `vl == NULL || vl->heights == NULL || vl->bit == NULL || vl->cap == 0U || vl->count == 0U || vl->count > vl->cap`,
    - `idx >= vl->count` or `anchor_idx > vl->count` (note: `anchor_idx == vl->count` is explicitly permitted as the **bottom-of-list / append anchor**, where `am_varlist_prefix(vl, vl->count) == total_h_q4`),
    - `viewport_h_q4 < 0 || viewport_h_q4 > AM_VARLIST_COORD_MAX`,
    - `old_scroll_q4 < 0 || old_scroll_q4 > AM_VARLIST_COORD_MAX`,
    - `out_delta != NULL && out_new_scroll != NULL && out_delta == out_new_scroll`.
  - **Output pointer nullability:** Either `out_delta` or `out_new_scroll` (or both) may be `NULL`; non-NULL outputs are written only on `AM_OK` (untouched on error).
  - **Commit:** Samples `anchor_old_y = am_varlist_prefix(vl, anchor_idx)`, calls `am_varlist_set_height(vl, idx, new_h_q4, &delta)` (infallible after pre-validation), samples `anchor_new_y = am_varlist_prefix(vl, anchor_idx)` and `total_h = am_varlist_total_height(vl)`, computes `new_scroll = am_varlist_anchor_scroll(old_scroll_q4, anchor_old_y, anchor_new_y, total_h, viewport_h_q4)`, writes non-NULL outputs, and returns `AM_OK`.
- **Window Query (`am_varlist_window`):**
  - Pre-validates initialized `vl`, `viewport_h_q4 > 0 && viewport_h_q4 <= AM_VARLIST_COORD_MAX`, and `scroll_y_q4 >= -AM_VARLIST_COORD_MAX && scroll_y_q4 <= AM_VARLIST_COORD_MAX`.
  - **Exact `AM_MAX_LAZY_ROWS` (`256`) budget rule (matching existing `am_layout_v2.c`):** The 256-row limit applies to **visible rows first**.
    - If the count of rows intersecting `[clamped_scroll, clamped_scroll + viewport_h)` alone exceeds `AM_MAX_LAZY_ROWS` (`256`), `am_varlist_window` fails closed with `AM_ERR_VIEWPORT_ROWS` and writes the empty sentinel (`first_idx = 0, end_idx = 0`).
    - Otherwise all visible rows are kept, and `overscan` spends only the remaining budget `256 - visible_count` (top first, then bottom), so `end_idx - first_idx <= 256` always holds on `AM_OK`.

### 2.2 Sticky Header & Gesture Reducer Host Contracts

- **Sticky Header (`am_prim_sticky_header`):**
  - Input array of `AmPrimSection { int64_t id; int64_t top; int64_t height; }`.
  - **Empty input (`n == 0`):** Returns `0` (no pinned header, valid no-op without dereferencing section pointer).
  - **Host pre-validation (iOS, Android, Wasm32):** Rejects fail-closed with `AM_ERR_INVALID` (leaving outputs untouched) if:
    - `n > host_max_sections` (`4096` native, `256` Wasm32),
    - `scroll_y_q4 < -AM_VARLIST_COORD_MAX || scroll_y_q4 > AM_VARLIST_COORD_MAX`,
    - Any section has `top < -AM_VARLIST_COORD_MAX || top > AM_VARLIST_COORD_MAX`, `height < 0 || height > AM_PRIM_MAX_EXTENT (1000000000)`, or `top < prev_top` (must be non-decreasing).
  - **Tie-breaking on duplicate `top`:** Because `am_prim_sticky_header` uses `upper_bound` (`xs[mid].top <= y`), when consecutive sections share identical `top <= y`, the **last** matching section in array order wins deterministically (`xs[lo - 1]`).
  - **Streaming zero-stack Wasm32 implementation:** `am_wasm_prim_sticky_header` validates and runs a binary search directly over `AM_WASM_BUF_AMEV` using `memcpy` per 24-byte `(id:i64, top:i64, height:i64)` record (`<= 256 * 24 = 6,144 B <= buf_caps[AM_WASM_BUF_AMEV]`) with **`0 B` stack array** (preserving the `12,704 B` release stack witness).
  - **Android JNI stack safety:** `nativeStickyHeader` stages `<= 128` sections on stack (`3 KiB`) and uses `malloc`/`free` for `129..4096` sections (never a `64 KiB` stack VLA on the Android UI thread).
- **Gesture Reducers (`am_prim_pull_step`, `am_prim_sheet_step`, `am_prim_swipe_step`):**
  - Exact signatures matching `ext/touch/core/am_primitives.h`:
    - `am_prim_pull_step(state, event, drag)`
    - `am_prim_sheet_step(state, event, y, velocity, viewport_h, keyboard, peek, top, dismiss)`
    - `am_prim_swipe_step(state, event, travel, row_width, action_width)`
  - All inputs normalized internally via `extent(x) = clamp(x, 0, 1000000000)` and `clamp`; returned packed `AmPrimGesture = off * 8 + kind` always has `kind in 0..4` and `off in [0, 1000000000]`.

### 2.3 Exact Platform ABI Specifications

- **Wasm32 (`ext/touch/web/am_wasm_exports.c`, `ext/touch/web/build_wasm.aln`, `ext/touch/web/am_web_anim.mjs`):**
  - **Static `.bss` 8-byte-aligned output block (`0 B` in `.wasm` binary, always valid before init):**
    ```c
    static int64_t wasm_varlist_out[6]; /* 48 B, 8-byte aligned */
    AM_WASM_EXPORT(am_wasm_varlist_out_ptr) uint32_t am_wasm_varlist_out_ptr(void);
    ```
  - **Lazy dedicated 64 KiB Fenwick page (`varlist_page_base`, 64 KiB aligned):**
    - `heights[4096]` (`int32_t`): bytes `[0, 16384)`
    - `bit[4097]` (`int64_t`): bytes `[16384, 49160)` (8-byte aligned; total `49,160 B <= 65,536 B`)
  - **Exports (JS uses `BigInt` / `BigInt64Array` refreshing `ex.memory.buffer` after any `am_wasm_varlist_init` call that may execute `memory.grow`; wrappers check status and never decode `wasm_varlist_out` on error):**
    - `am_wasm_varlist_out_ptr() -> u32`
    - `am_wasm_varlist_init(count:u32, default_h_q4:i32) -> i32`
    - `am_wasm_varlist_set_height_anchored(idx:u32, new_h_q4:i32, anchor_idx:u32, old_scroll_q4:i64, viewport_h_q4:i64) -> i32` -> writes `wasm_varlist_out[0..1] = [delta, new_scroll]` on `AM_OK`; zeroes `wasm_varlist_out[0..5]` on any non-`AM_OK` status.
    - `am_wasm_varlist_window(scroll_y_q4:i64, viewport_h_q4:i64, overscan:u32) -> i32` -> writes `wasm_varlist_out[0..5] = [first_idx, end_idx, origin_y, content_h, max_scroll, clamped_scroll]` on `AM_OK`; zeroes all 6 fields `wasm_varlist_out[0..5] = {0}` on any non-`AM_OK` status (`AM_ERR_VIEWPORT_ROWS` or `AM_ERR_INVALID`) so stale results from prior window/sticky/anchored calls can never be observed.
    - `am_wasm_prim_sticky_header(section_count:u32, scroll_y_q4:i64) -> i32` -> reads `section_count <= 256` 24-byte `(id:i64, top:i64, height:i64)` records from `AM_WASM_BUF_AMEV`, writes `wasm_varlist_out[0..1] = [section_id, y_offset_q4]` when pinned (`1`), zeroes `wasm_varlist_out[0..5]` on `0` (none) or `< 0` (`AM_ERR_INVALID`).
    - `am_wasm_prim_pull_step(state:i64, ev:i32, drag_q4:i64) -> i64`
    - `am_wasm_prim_sheet_step(state:i64, ev:i32, y_q4:i64, vel_q4:i64, vp_h_q4:i64, kb_q4:i64, peek_q4:i64, top_q4:i64, dismiss:i32) -> i64`
    - `am_wasm_prim_swipe_step(state:i64, ev:i32, travel_q4:i64, row_w_q4:i64, action_w_q4:i64) -> i64`
- **Android JNI (`am_jni_bridge.c`, `AlienJniBridge.java`, `AlienTouchHost.java`):**
  - Pre-validates all output arrays (`out != NULL && len >= required`) **before** calling `am_varlist_set_height_anchored` so a bad JNI array can never fail after C mutation. Copies out via `SetLongArrayRegion` and checks `ExceptionCheck`.
  - Methods: `nativeVarListInit`, `nativeVarListSetHeightAnchored`, `nativeVarListWindow`, `nativeStickyHeader`, `nativePullStep`, `nativeSheetStep`, `nativeSwipeStep`.
- **iOS (`am_ios_reconciler.{h,c}`, `AMUIKitHost.{h,m}`):**
  - C11 functions `am_ios_host_varlist_init`, `am_ios_host_varlist_set_height_anchored`, `am_ios_host_varlist_window`, `am_ios_host_sticky_header` + thin ObjC methods on `AMUIKitHost` (with nullable `outDelta`/`outScrollQ4`, non-NULL `outWindow`/`outPinned` checked fail-closed before mutation).

---

## 3. Static / Dev-Time A11y Linter CLI (`touch_cli.aln a11y-lint`)

- Command: `touch_cli.aln a11y-lint [--strict] <app.aln>`
- Compiles `<app.aln>` via `touch.fe` and walks all `MEMkVNode` calls:
  1. Interactive controls (`AM_VIEW_BUTTON = 5`, `AM_VIEW_TEXT_FIELD = 6`, `AM_VIEW_TOGGLE = 10`) missing both non-empty `AM_PROP_TEXT` (`100`) and `AM_PROP_A11Y_LABEL` (`103`),
  2. Interactive controls with static explicit height `< 704 q4` (`44 pt` minimum tap target),
  3. Images (`AM_VIEW_IMAGE = 7`) with a `TAP` bind (`AM_EV_TAP = 2`) missing `AM_PROP_A11Y_LABEL` (`103`).
- Exits `0` when clean (or without `--strict`), `1` when findings exist under `--strict`. Zero bytes added to release binaries.

---

## 4. Formal Verification Plan (`lib/touch/verify_touch_theorems.lean`: `157 -> 177`)

Add **20** Init-only, zero-sorry, `#print axioms`-clean Lean 4 v4.36.0 theorems matching the exact C11 reducer formulas:

1. **Variable-Height `LazyList` & Anchor Stability (8 theorems):**
   - `touch_varlist_clamp_bounds`: `16 <= varlistClamp h <= 536870911`.
   - `touch_varlist_clamp_idempotent`: `16 <= h <= 536870911 -> varlistClamp h = h`.
   - `touch_varlist_anchor_scroll_bounds`: `0 <= varlistAnchorScroll old ao an tot vp <= max 0 (tot - max 0 vp)`.
   - `touch_varlist_anchor_scroll_identity`: `an = ao /\ 0 <= old <= max 0 (tot - max 0 vp) -> varlistAnchorScroll old ao an tot vp = old`.
   - `touch_varlist_anchor_scroll_preserves_offset`: when `0 <= old + (an - ao) <= max 0 (tot - max 0 vp)`, `an - varlistAnchorScroll old ao an tot vp = ao - old`.
   - `touch_varlist_anchor_scroll_short_zero`: `tot <= max 0 vp -> varlistAnchorScroll old ao an tot vp = 0`.
   - `touch_varlist_window_covers_visible`: given a monotone prefix function `pref : Nat -> Nat` (strictly increasing on `[0, count]` because every clamped item height is `>= 16 > 0`), clamped scroll `s`, and viewport `vp > 0`:
     - The visible interval `[visFirst, visEnd)` is defined directly as the set of rows `i < count` satisfying `pref (i + 1) > s /\ pref i < s + vp` (covering exact top/bottom row-boundary cases `pref i == s` and `pref (i + 1) == s + vp`).
     - When `visEnd - visFirst <= 256`, the window succeeds (`ok = true`), **covers every visible row** (`forall i, visFirst <= i /\ i < visEnd -> first <= i /\ i < end`), is bounded (`end <= count /\ end - first <= 256`), and is non-empty (`first < end`) whenever `visFirst < visEnd`.
   - `touch_varlist_window_rejects_excess_visible`: over the exact same prefix-defined visible interval `[visFirst, visEnd)`, when `visEnd - visFirst > 256`, the window fails closed (`ok = false`) and writes the empty sentinel `first = 0 /\ end = 0`.
2. **Sticky Section Headers (4 theorems):**
   - `touch_sticky_empty_none`: `n = 0 -> stickyPin = none`.
   - `touch_sticky_before_first_none`: `y < first_top -> stickyPin = none`.
   - `touch_sticky_push_nonpositive`: `stickyPush gap h <= 0` for all `gap : Nat`, `h : Nat`.
   - `touch_sticky_push_bounded_by_height`: `-(h : Int) <= stickyPush gap h /\ stickyPush gap h <= 0`.
3. **Gesture Reducers & A11y Tap-Target Soundness (8 theorems):**
   - `touch_prim_pack_roundtrip_kind`: for `kind < 8` and `0 <= off < 2^59`, `primKind (primPack kind off) = kind`.
   - `touch_prim_pack_roundtrip_offset`: for `kind < 8` and `0 <= off < 2^59`, `primOffset (primPack kind off) = off`.
   - `touch_sheet_anchor_nonneg`: for all `detent vp kb peek top : Int`, `0 <= sheetAnchor detent vp kb peek top` (matching `extent(x) = clamp(x, 0, 10^9)` and `usable = h - min h kb >= 0`).
   - `touch_sheet_anchor_expanded_le_usable`: `sheetAnchor 2 vp kb peek top <= usable(vp, kb)`.
   - `touch_sheet_anchor_monotone_all`: for all `vp kb peek top : Int`, `sheetAnchor 2 <= sheetAnchor 1 <= sheetAnchor 0 <= sheetAnchor 3` (holds unconditionally under `am_prim_sheet_anchor`'s exact clamping).
   - `touch_pull_cancel_from_dragging_returns_settling`: matching `am_prim_pull_step`, `CANCEL` from phase `1` or `2` transitions to `(phase = 4, offset = 0)`, and `SETTLED` from phase `4` returns idle `0`.
   - `touch_swipe_reset_always_idle`: `RESET` from any state returns `0` (`phase = 0, offset = 0`).
   - `touch_a11y_tap_target_predicate`: `a11yTapTargetOk h = decide (h >= 704)` rejects every `h < 704` (`< 44 pt`) and accepts `h = 704` (`44 pt`).

Bump `min-touch-theorems` in `tests/touch/test_wave1c_verify.aln` from **`157`** to **`177`**.
