# AlienTouch Native SwiftUI and Jetpack Compose Source Codegen

AlienTouch ships two pure-Alien native source-code backends alongside its four compiled backends (`AMBC v1`, `C11 AOT`, `Direct ARM64 AOT`, and `Direct Wasm32 AOT`):

- **Backend #5 (`--target swiftui`):** Lowers checked `MIR-Mob` directly into standalone, zero-Alien-runtime **Swift 6 + SwiftUI** source.
  Implemented in [`lib/touch/aot_swift.aln`](../../../lib/touch/aot_swift.aln), [`aot_swift_rt.aln`](../../../lib/touch/aot_swift_rt.aln), [`aot_swift_wire.aln`](../../../lib/touch/aot_swift_wire.aln), and [`aot_swift_ui.aln`](../../../lib/touch/aot_swift_ui.aln).
  It also uses [`aot_swift_ui_min.aln`](../../../lib/touch/aot_swift_ui_min.aln), [`aot_swift_views.aln`](../../../lib/touch/aot_swift_views.aln), [`aot_native_features.aln`](../../../lib/touch/aot_native_features.aln), and [`aot_direct_native.aln`](../../../lib/touch/aot_direct_native.aln).
- **Backend #6 (`--target compose`):** Lowers checked `MIR-Mob` directly into standalone, zero-Alien-runtime **Kotlin + Jetpack Compose Material 3** source.
  Implemented in [`lib/touch/aot_kotlin.aln`](../../../lib/touch/aot_kotlin.aln), [`aot_kotlin_rt.aln`](../../../lib/touch/aot_kotlin_rt.aln), [`aot_kotlin_wire.aln`](../../../lib/touch/aot_kotlin_wire.aln), and [`aot_kotlin_ui.aln`](../../../lib/touch/aot_kotlin_ui.aln).
  It also uses [`aot_kotlin_ui_min.aln`](../../../lib/touch/aot_kotlin_ui_min.aln), [`aot_kotlin_compose.aln`](../../../lib/touch/aot_kotlin_compose.aln), `aot_native_features.aln`, and `aot_direct_native.aln`.

Both backends compile under `--strict-types --caps none` with zero `!dyn`, zero changes to [`ext/touch/core/`](../../../ext/touch/core/), and zero impact (`0 B` diff) on existing `libalien_touch.a`, Direct ARM64, or Direct Wasm32 release artifacts. See the locked engineering specification in [ALIEN-TOUCH-NATIVE-CODEGEN-DESIGN.md](alien-touch-native-codegen-design.md).

## Architecture and Emitted Units

Every generated unit is strictly namespaced by `--app-name` (`<AppName>`) so multiple generated apps coexist in one Swift module or one Kotlin package with zero symbol collisions:

- **Swift 6 + SwiftUI (`Sources/<AppName>/<AppName>Generated.swift`):**
  - `<AppName>Runtime`: Checked 59-bit `I_MOB` arithmetic and shifts, strict RFC 3629 UTF-8 validation, thread-local detach-before-drain ARC release (`AlienPair`, `AlienVec`, `AlienStruct`, `AlienVNode`), iterative structural equality (`valEq`), and pure Swift RFC 6234 SHA-256.
    It ships iterative `AMSD v1` and `AMST v1` codecs (matching all three C core metering schedules), an `AMEV v1` binary decoder, a persistent 8 MiB stack POSIX `pthread` `AlienTurnRunner`, a persistent wire-ID routing engine, and an `ATOB v2` binary tracer.
  - `<AppName>Models`: Typed Swift structs, `indirect enum` ADTs, reference-boxed `final class` types for cyclic value-embedding SCCs, and `<AppName>Utf8String`.
  - `<AppName>Kernel`: ANF-lowered pure functions with `while true` self-tail loops charging per-backedge fuel without stack growth, entry `enterFn()`/`leaveFn()` metering, tail-recursive `O(N)` line joining, and chunked hex-decoded string pool (`<= 64` entries per initializer helper above 128 strings so `swiftc` handles 33,000+ distinct strings cleanly).
  - `<AppName>Store` and `<AppName>RootView` (iOS 17+ `Observation.Observable`): Immutable `RevisionSnapshot` with `mountEpoch` bumped on both migration and non-migration reset, `Hashable` `<AppName>RowViewId` for lazy row isolation, issuer-bound `<AppName>EffectReceipt`, atomic `migrateFromSnapshot`, and declarative SwiftUI views for all 13 `AmViewKind` primitives including the `<AppName>NativeViewSlot` escape hatch.
- **Kotlin + Jetpack Compose Material 3 (`<pkg>/<AppName>*.kt`):**
  - `<AppName>Runtime.kt`: Exact semantic mirror of `<AppName>Runtime` in pure Kotlin with `Math.addExact`/`subtractExact`/`multiplyExact`, iterative `valEq`, pure Kotlin SHA-256, iterative `AMSD`/`AMST`/`AMEV`, persistent 8 MiB `AlienTurnRunner`, persistent wire-ID routing, and `ATOB v2` serialization.
  - `<AppName>Models.kt`: Defensively cloned `<AppName>Utf8String`, `sealed interface` ADTs, `data class` structs (`<= 200` JVM slots), and backing-array classes with defensively cloning `Builder` for wide structs (`> 200` JVM slots, avoiding JVM 255-slot constructor ceilings).
  - `<AppName>Kernel.kt` + `<AppName>Kernel_<N>.kt` (plus `<AppName>Kernel_c<fn>_<part>.kt` for oversized chunked functions and `<AppName>Kernel_s<N>.kt` for `> 4,096`-entry string pools): Sharded at `<= 16` functions per file with automatic heap-backed frame-mode bytecode-weighted chunk outlining.
    This guarantees JVM 64 KiB method bytecode, 65,535-slot class constant-pool, and `kotlinc` parser-depth limits are never exceeded.
    - Outlining limits: weighted budget `<= 180` per helper when a function exceeds weight `420`, `<= 12` conditional arms per `if/else if` chain, `<= 20` helpers per helper shard object, `<= 4,096` distinct strings per `Kernel_s<N>` object, and root-only tail-loop `continue` rewriting.
    - Mechanically verified on standard apps plus 4,500-expr flat view, 300-arm `case`, 120x63 dense `vec`, 2-level self-tail loop, 33,000 distinct 64-bit `Long`-literal, and 33,024 distinct string-literal fixtures under default `kotlinc -Werror`.
    - A direct binary `.class` parser enforces `constant_pool_count < 60,000` and `Code.code_length < 60,000` across all methods (including `private` and synthetic methods, and duplicate `"Code"` pool entries).
  - `<AppName>Ui.kt`:
    - `<AppName>StateHolder` (`StateFlow<RevisionSnapshot>` with lazy cached `stateAmst`, atomic `migrateFromSnapshot`/`resetStore`, and epoch- and mount-generation-authorized scroll tracking, where unbound scrollers record committed offsets directly in `StateHolder` without invoking `entryUpdate`) and `<AppName>ViewModel`.
    - `<AppName>AppEntry()` (lifecycle-aware zero-reflection `ViewModelProvider.Factory` entrypoint resolving `LocalViewModelStoreOwner` or unwrapped `ContextWrapper` for both interactive and pure-display apps, with `remember` + `DisposableEffect` disposal for ownerless hosts).
    - Bounded default-deny single-frame `<AppName>ImageLoader`, `key(mountEpoch, listId, rowIndex)` in `LazyColumn`, `<AppName>NativeViewSlot`, and opt-in `<AppName>SlidePaneHost` and `<AppName>NavStackHost` directional transitions.
    - Declarative Material 3 Composables for all 13 `AmViewKind` primitives.

## Opt-In Directional Slide-In Pane Transitions

Any AlienTouch app can opt into native 60/120 fps directional slide-in transitions on both SwiftUI and Jetpack Compose using frozen protocol properties (zero `ext/touch/core/` changes):

- **Nav-bar tab-switching panes:** Put `(make-prop 21 2)` (`AM_PROP_NAV_TRANSITION`: `0 = NONE`, `1 = FADE`, `2 = SLIDE`) on any single-child host container (`AM_VIEW_BOX`, `AM_VIEW_VSTACK`, `AM_VIEW_HSTACK`, or `AM_VIEW_ZSTACK`) whose active child pane carries its tab order in its `VNode` key (for example `100 + tabIndex`), while preserving the host container's full `Overlay`/`Flex`/`Flow` layout semantics.
  - Increasing child keys slide the new pane in from the trailing edge while sliding the previous pane out to the leading edge; decreasing keys slide in reverse, and explicit RTL (`(layout_flags >> 5) & 1`) mirrors both directions without double-flipping under system RTL.
  - Optional `(make-prop 27 <ms>)` (`AM_PROP_ANIM_DURATION_MS`, default `260 ms`) and `(make-prop 28 <curve>)` (`AM_PROP_ANIM_CURVE`: `0 = LINEAR`, `1 = EASE_IN_OUT` default, `2 = SPRING_SNAPPY`, `3 = SPRING_BOUNCY`) tune motion timing and curves (including duration-scaled springs and curve-aware fades) on both platforms.
  - SwiftUI renders `<AppName>SlidePaneHost` with custom iOS 17+ `SwiftUI.Transition` (`.visualEffect` GPU offset driven by a live direction box so reversing tabs always exit along the active direction), `.clipped()`, and `@Environment(\.accessibilityReduceMotion)` fallback.
  - Jetpack Compose renders `<AppName>SlidePaneHost` with `AnimatedContent` (`slideInHorizontally`/`slideOutHorizontally`), frozen `<AppName>MountCacheLocal` + `LazyColumn` row caches + route-active event gating on departing panes, and `ValueAnimator.areAnimatorsEnabled()` reduced-motion fallback.
- **Push/pop detail panes (`PRES_NAV`):** `PRES_NAV` screen roots default to horizontal `SLIDE` (`2`) when `AM_PROP_NAV_TRANSITION` is omitted, and also honor explicit `(make-prop 21 2)` (`SLIDE`), `(make-prop 21 1)` (`FADE`), or `(make-prop 21 0)` (`NONE` snap) on both SwiftUI (`mainStack` + `<AppName>NavAnimTracker`) and Jetpack Compose (`<AppName>NavStackHost`).
  Both keep covered screens mounted, draw popping screens on top with the departing screen's own duration and curve, and snap cleanly with zero implicit animation when reduced motion is active or `AM_PROP_NAV_TRANSITION` is explicitly `0`.

## Quickstart CLI Usage

All commands run from the repository root after building `build/alien-run`.

- **Generate Swift 6 + SwiftUI code (`--mode codegen`) or eject a complete SwiftPM + XcodeGen iOS 17+ app (`--mode eject`):**

```sh
./build/alien-run --lib-dir lib examples/touch/touch_cli.aln build examples/alienpic/alienpic.aln \
  --target swiftui --mode eject --app-name AlienPic --release --out /tmp/AlienPicSwift
```

- **Generate Kotlin + Jetpack Compose code (`--mode codegen`) or eject a complete Android SDK 35 Gradle KTS app (`--mode eject`):**

```sh
./build/alien-run --lib-dir lib examples/touch/touch_cli.aln build examples/alienpic/alienpic.aln \
  --target compose --mode eject --app-name AlienPic --package com.example.alienpic \
  --release --out /tmp/AlienPicCompose
```

- **Standalone direct drivers and orthogonal headless parity mode (`--headless`):**

```sh
./build/alien-run --lib-dir lib examples/touch/emit_swift.aln examples/alienpic/alienpic.aln \
  --app-name AlienPic --headless --out /tmp/AlienPic.swift
./build/alien-run --lib-dir lib examples/touch/emit_kotlin.aln examples/alienpic/alienpic.aln \
  --app-name AlienPic --package com.example.alienpic --headless --out /tmp/AlienPicKt
```

- **Atomic eject and asset containment
  ([`examples/touch/native_eject_fs.aln`](../../../examples/touch/native_eject_fs.aln) &
  [`examples/touch/native_eject_fs_core.aln`](../../../examples/touch/native_eject_fs_core.aln)):**
  - Threat model: parent-dirfd-pinned (no parent-path symlink TOCTOU, cooperating-writer `flock`).
    Every operation after the parent open is anchored to one pinned parent dirfd, and the lock
    serializes cooperating writers only; like the original C helper, the parent directory is
    assumed trusted, so a hostile concurrent writer inside that same directory is out of scope.
  - Default `--mode eject` publishes via single-syscall atomic no-replace (`renameat2(..., RENAME_NOREPLACE)` on Linux, `renameatx_np(..., RENAME_EXCL)` on macOS) guarded by an exclusive `<target>.eject.lock` file, refusing to overwrite an existing directory.
  - Passing `--force` uses single-syscall atomic exchange (`RENAME_EXCHANGE` / `RENAME_SWAP`) so concurrent readers never observe a missing output tree.
  - Optional `--assets-dir` copies assets strictly component-wise with `O_RDONLY | O_DIRECTORY | O_NOFOLLOW` and leaf `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `fstat` `S_ISREG` verification, rejecting symlinks, directories, sockets, and writerless FIFOs without blocking.

## Multi-Engine Semantic Parity and Verification

Run the consolidated native codegen gate directly with:

```sh
make test-touch-native-codegen
```

The test suite ([`tests/touch/test_native_codegen_parity.aln`](../../../tests/touch/test_native_codegen_parity.aln), wired into [`tests/touch/run_touch_tests.aln`](../../../tests/touch/run_touch_tests.aln) shard 4) verifies:

- **Compiled-C header constant drift check:** `24/24` exact match between `ext/touch/core/am_{protocol,val,runtime,bc_spec}.h` (via `tests/touch/test_native_codegen_oracle.c --print-constants`, including `AM_ROLLOVER_LIMIT` and `AM_MAX_PATCH_OPS`) and [`lib/touch/aot_native_common.aln`](../../../lib/touch/aot_native_common.aln).
- **Shared `ATOB v2` envelope validation:** `lib/touch/aot_native_common.aln`'s `extract-atob-v2` checks magic, `version == 2`, `engine_id`, expected `turn_count`, and full 64-bit split `(plen_hi, plen_lo)` length; direct negative/positive self-tests exercise `extract-atob-v2` against `ATOB v1`, `2^61 + 3`, `2^63 + 3`, and corrupt `turn_count = 9999`.
- **Fail-closed admission and direct-MIR negative gates:** Invalid `--app-name`, invalid `--package` (including `java.*`, `kotlin.*`, and keywords), negative `host-policy-mask`, over-depth direct MIR (`> 1024`), wildcard `(MEVar "_")`, and path-traversal segments rejected before emission.
- **Repeated-emit determinism:** Byte-identical Swift and Kotlin outputs verified across fresh compilations.
- **Byte-exact 4-engine `ATOB v2` semantic parity (`AMBC v1` Dev VM == `C11 AOT` == `swiftc` Swift 6 == `kotlinc` + JVM 21 Kotlin):**
  - `w1_flex500` (`74,132 B` canonical payload), `w2_diff1k` (`74,532 B`), `w3_lazy10k` (`1,959 B` across mount + `AM_EV_SCROLL` targeting root `wireId=1`, `listId=42`, `handlerId=10`, `scrollGen=0` + sampled rows `0, 1, 5, 6, 7`), `w4_bump10k` (`534 B`), `w5_chat60` (`670 B`).
  - [`examples/alienpic/alienpic.aln`](../../../examples/alienpic/alienpic.aln) (`23,429 B` across 3 turns: initial mount with sampled feed rows, `AM_EV_LIFECYCLE` dark theme switch, and invalid `code_epoch` rejection).
  - `edge_traps` (`4,608 B`: checked 59-bit `I_MOB` overflow, div-zero, shift out of range, `mob-abs` MIN, `mob-clamp`, self-tail `AM_ERR_FUEL`, deep non-tail `AM_ERR_STACK`, and atomic rollback).
  - `edge_screen_quar` (`2,476 B`: persistent wire-ID matching across presented screen reorder by `screen_id`, `AM_EV_FLAG_QUARANTINE_ASYNC` retiring a live timer with stale host stamps, and `NAV_POP` at depth 0).
  - `edge_audit_regress` (`11,940 B`: monotonic even `TEXT_CHANGE` revs `2, 4` + odd rev `3` drop + empty `""` text, empty `EFFECT_RESULT`, same-batch timer self-consumption rejection, per-batch 400 `AM_EFF_LOG` effect cap `-19` with verified post-failure rollback, forward-order `valEq` + same-ref `VNode` equality, stale UI/`NAV_POP` epoch drop, `REFRESH` on non-scroll drop, and Kotlin `let` slot-aliasing).
  - `edge_lazy_flex` (`4,626 B`: pre-mount `MIGRATE_AMST` rejection `-1`, VStack `flexBasis` + `maxH` + `INSETS` `kb_bot > safe_bot` height parity, standalone same-generation viewport resize `0` vs scale change `-15`, `scrollGen=0` scroll mutating state, stale-header recovery renumbering preserving scroll offset + duplicate mismatch damping, and programmatic `LazyList` jump).
  - `edge_sheet_wrap_ui` & `edge_sheet_wrap_w3` (`8,082 B` each): custom `AM_PROP_FONT_SIZE_Q4 = 3`, wrapped `HStack` + wrapped explicit-height `VStack` (`layout_flags = 1`), and presented Sheet `presKind = 2` with `flexGrow = 1` `LazyList` + trailing `Button` live tap dispatch under both `UI_V1` (`2`) and `WAVE3_V1` (`1`).
  - `edge_lazy_arena_order` (`277 B`): dual-failing `LazyList` C-arena (`lay_fill_children`) processing-order regression proving C == Swift == Kotlin return `-1` (nested lazy list) before `-11` (window overflow).
  - `edge_row_fuel` (`568 B`: turn-wide shared `ExecCtx` fuel exhaustion `-5` across `render-row`).
  - `edge_sv_jump` (`2,055 B`: `ScrollView` committed `(scrollY, maxScroll, jumpSeq)` parity asserted directly at `(0, 9600, 0)`, `(1600, 9600, 1)`, and `(9600, 9600, 2)`).
  - `edge_migrate` (`1,153 B`: same-schema `AMST v1` restore, cross-schema `v1 -> v2` `migrate(AmstVal, hex)` unpacking `AmstList` as `vec`, and corrupt `AMST` rollback).
  - `edge_reset_mig_scroll` (`3,220 B`: committed `ScrollView` and `LazyList` scroll offset preservation across both `FULL_RESET` and `MIGRATE_AMST` turns across all 4 engines).
  - `edge_layout_overflow` (`6,934 B`: exact C [`am_layout.c`](../../../ext/touch/core/am_layout.c) overflow boundary parity at `AM_PHYS_SCROLL_MAX_PX * 256` and `AM_Q4_COORD_MAX` across `ScrollView`, non-wrapped `VStack`, wrapped `HStack`, and wrapped `VStack` returning `0` at limit and `AM_ERR_OVERFLOW = -2` at limit + 1 across all 4 engines).
  - `edge_atsc_cap_unk` (65-row capped sample list followed by a second list on `w3_lazy10k` plus unknown ATSC `op = 99` invalid-turn alignment across all 4 engines).
- **Multi-unit coexistence, binary `.class` bytecode caps, JDK 21 enforcement, 5th-engine ARM64 lane, and runtime stress:**
  - Enforces JDK `>= 21` and wires the 5th-engine ARM64 AOT lane ([`touch.aot_arm64`](../../../lib/touch/aot_arm64.aln) when native `aarch64` or `aarch64-linux-gnu-gcc` + `qemu-aarch64` are available, with explicit `[SKIP]` otherwise).
    Compiles `AlphaApp` and `BetaApp` together in one Swift module (`-parse-as-library`) and one Kotlin package with zero collisions.
    Parses every emitted `.class` file directly in binary (including `private` and synthetic methods, self-tested at `59,999`, `60,000`, and `60,001` B), enforcing `constant_pool_count < 60,000` and every `Code.code_length < 60,000`.
  - Compiles Swift colliding/runtime-shadowing type names (`Foo-Bar`/`Foo_Bar`/`CycMod-Runtime`/`CycMod-Utf8-String`), cyclic value-embedding structs, discarded `(and)`/`(or)`/`(not nil)`, direct-MIR empty `MEProgn` + discarded `METrap`, `> 63`-element incremental `vec` literals, and `--profile legacy --self-test`.
    Compiles Kotlin direct-MIR `METrap` in argument position, same-name ADT constructors (`user-id`/`user_id`), 105-`i64`-field (`210` JVM slots) wide structs with `rawFields` and `Builder` defensive cloning verified live on JVM 21, and host array immutability isolation.
  - Verifies stack-bounded Swift ARC detach-before-drain dropping a `100,000`-cell cons list on a `512 KiB` `pthread` (cross-platform `Darwin`/`Glibc`) under both `-Onone` and `-O`, `200,000`-iteration `-Onone` + 4-thread concurrent `AlienTurnRunner` isolation + leak-free worker shutdown, 22-case `validImageUri` + `isValidAssetId` parity, and 4-thread Kotlin `AlienTurnRunner` isolation.
- **Atomic eject and asset security:** Verifies default no-replace refusal, `--force` atomic swap,
  active `.eject.lock` contention refusal via concurrent `flock` holder, exclusive `mktemp -d`
  staging + `O_CREAT|O_EXCL|O_NOFOLLOW` `write-file-atomic` (with parent-dir `fsync` implemented
  in pure Alien via `examples/touch/native_eject_fs_core.aln`), C-helper long-basename and
  missing-staged-file exit/stderr parity, rejection of symlink targets under both
  `--mode eject --force` and single-file `--mode codegen`, and fail-closed rejection of symlinks
  and writerless FIFOs under `--assets-dir`.

## Benchmarks and Release Binary Sizes

Measurements are recorded in [`bench/touch/results_native_codegen.json`](../../../bench/touch/results_native_codegen.json) ([`bench/touch/bench_native_codegen.aln`](../../../bench/touch/bench_native_codegen.aln)). Every timed workload verifies 4/4 byte-exact `ATOB v2` parity (via shared `extract-atob-v2` with exact `turn_count` checking) AND asserts committed state or scroll geometry change on turn 1 before recording numbers. All mobile release sizes exclude demo assets.

- **Same-host separated compile stages (`x86_64` Linux, Swift 6.1, Kotlin 2.1.21 / verified JDK 21):**
  - **Alien source emission (`emit_us`):** `w1_flex500` takes `0.36 ms` (Swift) and `0.40 ms` (Kotlin); `w3_lazy10k` takes `0.37 ms` (Swift) and `0.26 ms` (Kotlin); full `AlienPic` takes `5.66 ms` (Swift) and `5.08 ms` (Kotlin).
  - **Downstream native compile:** `w1_flex500` takes `5.07 s` (`cc -O2`), `16.53 s` (`swiftc -O`), `12.13 s` (`kotlinc`); full `AlienPic` takes `8.70 s` (`cc -O2`), `68.60 s` (`swiftc -O`), `15.08 s` (`kotlinc`).
  - **Matched-boundary 21-turn process wall time (`5 warmup + 20 timed runs -> ATOB v2`, conventional even-count median / p95 / IQR, includes process/JVM startup):**
    - `w1_flex500` (`AM_EV_TAP` on `wireId=2, handlerId=1`, `1,556,772 B` verified payload): `11.5 ms` p50 (`12.1 ms` p95, C11 AOT), `18.0 ms` p50 (AMBC VM), `51.9 ms` p50 (Swift 6 `-O`), `243.4 ms` p50 (Kotlin on cold JVM 21).
    - `w3_lazy10k` (`AM_EV_SCROLL` on `wireId=1, listId=42, handlerId=10, scrollGen=0` + sliding 20-row window `t..t+19`/turn covering 19 visible rows plus 1 overscan row in the `12,016` Q4 viewport, `73,298 B` verified payload): `4.3 ms` p50 (C11 AOT), `4.9 ms` p50 (AMBC VM), `18.4 ms` p50 (Swift 6 `-O`), `143.7 ms` p50 (Kotlin on cold JVM 21).
    - `w4_bump10k` (`AM_EV_TAP` on `wireId=2, handlerId=1` + 20 sampled rows/turn on `listId=77`, `78,845 B` verified payload): `3.3 ms` p50 (C11 AOT), `3.4 ms` p50 (AMBC VM), `17.4 ms` p50 (Swift 6 `-O`), `147.1 ms` p50 (Kotlin on cold JVM 21).
    - `AlienPic` (`AM_EV_TAP` on Dark/Light toggle button `wireId=6, handlerId=1`, alternating committed AMST state, `114,027 B` verified payload): `4.9 ms` p50 (`6.4 ms` p95, C11 AOT), `5.5 ms` p50 (AMBC VM), `16.4 ms` p50 (Swift 6 `-O`), `200.3 ms` p50 (Kotlin on cold JVM 21).
- **Recorded target mobile SDK release binary sizes (separate target-SDK snapshot, excluding demo assets):**
  - **iOS 17+ stripped `iphoneos` ARM64 Mach-O executable (not an Xcode `.app` bundle; Xcode 27.1 build `27A9275`, single-artifact `raw` / `__TEXT,__text` via `xcrun size -m` / `gzip -9`):**
    - The archived snapshot used BSD gzip with the original output filename (`sw_osize` for generated SwiftUI and `hw_pf_osize` for handwritten SwiftUI). New runner output uses `gzip -9 -n`, which omits filename and timestamp metadata.
    - Matched `PulseFeed` ([`examples/touch/pulse_feed.aln`](../../../examples/touch/pulse_feed.aln), standalone SwiftUI, `Active WIP` size optimization vs handwritten minimal UI): `905,792 B` raw (`884.6 KiB`) / `423,428 B` `.text` (`413.5 KiB`) / `362,183 B` gz9 (`353.7 KiB`).
    - Handwritten SwiftUI comparator ([`PulseFeedApp.swift`](../../../bench/touch/comparators/ios-swiftui/PulseFeedApp.swift), dynamically links OS-resident `SwiftUI.framework`): `110,848 B` raw (`108.2 KiB`) / `19,700 B` `.text` (`19.2 KiB`) / `23,793 B` gz9 (`23.2 KiB`).
    - Full showcase `AlienPic` (`examples/alienpic/alienpic.aln`, full multi-screen app; `Active WIP`): `1,169,392 B` raw (`1,142.0 KiB`) / `661,008 B` `.text` (`645.5 KiB`) / `507,411 B` gz9 (`495.5 KiB`).
  - **Android SDK 35 Compose R8 release APK & `classes.dex` (matched Gradle 8.11.1, AGP 8.7.3, Kotlin 2.1.21, Java 21, Compose BOM `2025.02.00`, `minSdk 26`, R8, in-process non-incremental Kotlin, `gzip -9 -n`):**
    - Matched `PulseFeed` (`examples/touch/pulse_feed.aln`): `772,299 B` APK (`754.2 KiB`, **`1.000x`**, `-4 B` vs handwritten), **`1,255,764 B`** `classes.dex` (`1.20 MiB`, **`608,131 B`** gz9; **`-6,616 B` / `0.995x`** raw DEX and **`-3,295 B` / `0.995x`** gz9 vs idiomatic handwritten Material3 Compose).
      Lowering is direct-native `MIR-Mob -> Compose` via `aot_direct_native.aln`, with Compose Foundation `BasicText` matching AlienTouch canonical typography without Material3 `bodyLarge` overrides, constant lazy-list count folding, and direct `Constraints`.
      It adds a unified single-`layout` viewport guard, row-root modifier elision, native Android 15 SDK 35 platform `WindowInsets`, root LTR, and a lazy `PulseFeedKernel` pool preserving the full `StateHolder`/oracle contract.
    - Scope-matched idiomatic handwritten Material3 Compose comparator ([`PulseFeedComposeActivity.kt`](../../../bench/touch/comparators/android-compose/PulseFeedComposeActivity.kt), uses `material3.Text` inside `MaterialTheme`, identical AGP 8.7.3 / BOM `2025.02.00` / `minSdk 26` / R8): `772,303 B` APK (`754.2 KiB`), `1,262,380 B` `classes.dex` (`1.20 MiB`, `611,426 B` gz9).
    - Matched handwritten Compose Foundation `BasicText` controls under identical AGP 8.7.3 / BOM `2025.02.00` / `minSdk 26` / R8:
      - Bare [`PulseFeedBasicTextActivity.kt`](../../../bench/touch/comparators/android-compose/PulseFeedBasicTextActivity.kt) (`BasicText` + explicit `TextStyle(Color(0, 0, 0, 255), 14.sp)` inside `MaterialTheme`) ships at `772,295 B` APK, `1,252,916 B` `classes.dex`, `607,177 B` gz9.
      - Generated has a `+2,848 B` / `1.002x` raw DEX gap vs the bare control, of which **`+2,752 B` (`96.6%`)** is `dexdump`-proven platform-safety and parity guards omitted by the bare control.
      - Fixed-class-name ablation: `+1,328 B` SDK 35 platform `WindowInsets`, `+136 B` root physical LTR `CompositionLocalProvider`, and `+1,280 B` `AM_MAX_VIEWPORT_ROWS` `.layout` clamp + `propagateMinConstraints`.
      - Adding those identical guards in 1-file [`PulseFeedBasicTextGuardedActivity.kt`](../../../bench/touch/comparators/android-compose/PulseFeedBasicTextGuardedActivity.kt) yields `772,299 B` APK (`0 B` exact tie), `1,255,668 B` `classes.dex`, and `608,180 B` gz9: generated wins **`#1` (`-49 B`)** on `dex_gz9`.
      - The **`+96 B` (`+0.008%`)** raw DEX delta is a 2-file vs 1-file layout artifact (`MainActivity.kt` + `PulseFeedUi.kt` emitting one extra `ComposableSingletons$PulseFeedUiKt` class, `1,663` vs `1,662` classes).
      - Splitting the guarded control across 2 files matching Activity + Screen yields `1,255,784 B` DEX / `608,173 B` gz9, making generated **`-20 B` smaller** on raw DEX and **`-42 B` smaller** on `dex_gz9`.
    - Full showcase `AlienPicCompose` (`examples/alienpic/alienpic.aln`, unified `BasicText` in `aot_kotlin_compose.aln`, `Active WIP`): `1,248,127 B` APK (`1.19 MiB`), `2,118,024 B` `classes.dex` (`2.02 MiB`, `1,030,481 B` gz9).
    - Compact single-screen handwritten Compose comparator ([`AlienPicComposeActivity.kt`](../../../bench/touch/comparators/android-compose/AlienPicComposeActivity.kt), 128 physical lines, feed with zoom and filtering under identical AGP 8.7.3 / BOM `2025.02.00` / `minSdk 26` / R8): `805,059 B` APK (`786.2 KiB`), `1,317,752 B` `classes.dex` (`1.26 MiB`, `638,851 B` gz9).
  - **Zero core bloat on existing compiled backends:** `0 B` diff in `ext/touch/core/`; Direct ARM64 `AlienPic` relocatable objects measure `65,817 B` raw (`58,832 B` `.text`, `27,291 B` archived macOS gz9 / `27,343 B` Linux `gzip -9 -n`) for `ios-arm64.o` and `67,232 B` raw (`58,832 B` `.text`, `27,480 B` Linux `gzip -9 -n`) for `android-arm64.o`.

## Clean AOT Compile-Time (Zero Hot Reload) and Real-App Stripped Binary Sizes

The [benchmark runner](../../../bench/touch/bench_clean_aot_compile.aln) times fresh compiler processes after deleting build outputs.
Linux retired user-space instructions (`perf stat -e instructions:u`) are measured separately from wall time.
An ARM64 `.o` stops before linking, so its counters and wall time are not end-to-end build speedups over C11, Swift, or Kotlin.
All size rows exclude demo assets. The [recorded snapshot](../../../bench/touch/results_clean_aot_compile.json) documents differences between the archived runs and the current runner.

- **iOS device binaries (virtualized Apple M4 Pro, Xcode 27.1 `27A9275`, `arm64-apple-ios17.0`):** The archived release rows include `strip -x` in the timing. The current runner audits the last unstripped Alien and C11 release links with `xcrun nm -U`, then strips them outside timing. The archived rows do not establish that exact-artifact symbol check.
  - **`AlienPic` (same multi-screen `.aln` input for the generated backends):**
    - Alien Direct ARM64 `.o` (`emit_arm64 ios`): **`6.26 ms`** p50 (`65,817 B` raw / `58,832 B` `.text` / `27,291 B` gz9).
    - Alien Direct ARM64 linked iOS UIKit AOT-only release (`-Os`, `strip -x`): **`109.8 ms`** p50 (`102.0 ms` debug `-O1`; full from-scratch engine+app `2.31 s`), **`419,472 B`** raw (`409.6 KiB`) / **`256,988 B`** `.text` (`251.0 KiB`) / **`173,097 B`** gz9 (`169.0 KiB`).
    - C11 lowered + Apple Clang linked (`-O2` AOT-only release, `strip -x`): **`718.8 ms`** p50 (**6.55x slower** than Alien Direct ARM64 linked; debug `-O0` `226.3 ms`, full from-scratch `-O2` `3.17 s`), `452,384 B` raw (`441.8 KiB`) / `279,848 B` `.text` / `182,157 B` gz9 (Alien Direct ARM64 is **`-7.3%` raw, `-8.2%` `.text`, and `-5.0%` gz9 smaller** than Apple Clang `-O2`).
    - Generated Swift 6 + SwiftUI (`swiftc -Onone` / `-O` / `-Osize`): **`9.76 s`** / **`59.01 s`** / **`54.93 s`** p50 after source generation. `-Osize` produces `1,169,392 B` raw / `661,008 B` `.text` / `507,411 B` gz9. Generated SwiftUI compile time and size reduction are `Active WIP`.
  - **`PulseFeed` (`examples/touch/pulse_feed.aln`, scope-matched 10K lazy feed, zero demo assets):**
    - Alien Direct ARM64 `.o`: **`1.91 ms`** p50 (`4,910 B` raw / `3,424 B` `.text` / `2,442 B` gz9).
    - Alien Direct ARM64 linked iOS UIKit AOT-only release (`-Os`, `strip -x`): **`108.7 ms`** p50 (`90.3 ms` debug `-O1`; full from-scratch `2.31 s`), **`353,440 B`** raw (`345.2 KiB`) / **`196,036 B`** `.text` (`191.4 KiB`) / **`145,924 B`** gz9 (`142.5 KiB`, statically bundling the full cross-platform C11 layout/reconciler/animation engine + UIKit bridge).
    - C11 lowered + Apple Clang linked (`-O0` / `-O2` AOT-only): **`116.9 ms`** / **`134.1 ms`** p50 (`353,496 B` raw / `193,964 B` `.text` / `144,914 B` gz9).
    - Scope-matched handwritten SwiftUI (`PulseFeedApp.swift`, links OS-resident `SwiftUI.framework`): **`747.7 ms`** p50 at `-Osize` (`782.3 ms` at `-O`), `110,848 B` raw / `19,700 B` `.text` / `23,793 B` gz9.
    - Alien's linked PulseFeed is faster to build but **3.19x larger raw** (**9.95x `.text`**, **6.13x gz9**) than handwritten SwiftUI. Its `.text` and gzip size also trail C11 `-O2`. These size gaps are `Active WIP`, not measured ceilings.
    - Generated SwiftUI (archived snapshot predating direct-native `aot_direct_native.aln` SwiftUI lowering, which reduced ejected PulseFeed SwiftUI from 4,974 to 52 lines with zero bundled runtime/kernel) takes **`16.47 s`** p50 at `-Osize` (**22.0x slower** than handwritten SwiftUI; **`18.18 s`** at `-O`, **23.2x slower**) after source generation, yielding `905,792 B` raw / `423,428 B` `.text` / `362,183 B` gz9. Fresh Apple Silicon `iphoneos` recapture is `Active WIP`.
  - **Workloads `w1_flex500` through `w5_chat60`:** Alien Direct ARM64 `.o` compiles in **`1.56-2.40 ms`**, and the linked `-Os` builds take **`92.6-108.6 ms`**. Per-workload size results, including the `w3_lazy10k` `.text` and gzip gaps against C11 (`Active WIP`), are in the JSON.
- **Linux x86-64 host (Clang 23.1.3, Swift 6.1, Kotlin 2.1.21, JDK 21; canonical runner provenance with `-DALIEN_TOUCH_AOT_ONLY`, post-timing strip, and in-process non-incremental Gradle Kotlin):**
  - **Direct ARM64 object emission:** AlienPic iOS Mach-O and Android ELF objects compile in **8.26 ms** (**45.87 million** insns) and **8.60 ms** (**46.01 million** insns), respectively. PulseFeed takes **1.23 ms** (**0.91 million** insns) and **1.35 ms** (**1.01 million** insns). Across the five smaller workloads and both target object formats, wall medians span **1.31 to 1.95 ms**.
  - **C11 to linked Linux ELF (`-DALIEN_TOUCH_AOT_ONLY`, omitting [`am_reload.c`](../../../ext/touch/core/am_reload.c)):** AlienPic lowering and `-O2` release linking against a prebuilt AOT-only engine take **1.13 s** p50 (**6.01 billion** insns); rebuilding the engine from scratch takes **3.65 s** p50 (**16.24 billion** insns), producing a `269,192 B` stripped ELF (`232,575 B` `.text`). PulseFeed links in **76.0 ms** (**227.8 million** insns, `146,312 B` stripped ELF).
  - **Headless compiler outputs:** For AlienPic, Swift `-O` takes **53.19 s** p50 and **371.53 billion** instructions in separate trials; Kotlin plus `d8 --release` takes **14.18 s** p50 and **459.43 billion** instructions. The Swift row starts with generated `.swift` and produces a linked ELF. The Kotlin row starts with generated `.kt` and produces DEX, not an APK. Emission timings and sizes are reported separately in the JSON.
  - **Compose and R8 (canonical `n=5` wall + `n=5` `perf stat`, in-process non-incremental Kotlin, offline Gradle):** Clean build times still trail handwritten Compose (`Active WIP` compile time).
    Gradle still runs a fresh single-use JVM per trial under `--no-daemon`, and dependency downloads are pre-cached offline.
    - Generated PulseFeed uses unified Compose Foundation `BasicText`, direct-native `MIR-Mob -> Compose` lowering (`aot_direct_native.aln`), native Android 15 SDK 35 platform `WindowInsets` (`systemBars() | displayCutout()`), a runtime `AM_MAX_VIEWPORT_ROWS` guard, root physical LTR enforcement, and lazy `PulseFeedKernel` pools.
      These preserve the full `StateHolder` snapshot/migrate/reset and JVM oracle contract while letting R8 strip unused runtime.
    - Generated PulseFeed ships at **772,299 B** APK (**1.000x**, `-4 B` vs handwritten `772,303 B`) and **1,255,764 B** `classes.dex` (**608,131 B** gz9), matching the Android SDK 35 release rows above, including all comparator deltas.
    - PulseFeed `assembleDebug` takes **24.5 s** (**812 billion** insns) vs **17.0 s** (**411 billion** insns), and `assembleRelease` R8 takes **46.2 s** (**2,064 billion** insns) vs **40.1 s** (**1,496 billion** insns).
    - Full multi-screen AlienPic `assembleDebug` takes **30.7 s** (**1,128 billion** insns) vs **18.2 s** (**458 billion** insns), and `assembleRelease` R8 takes **58.9 s** (**2,830 billion** insns) vs **42.4 s** (**1,580 billion** insns for the compact single-screen handwritten comparator).

## Choosing Between Compiled AOT and the Native Source Escape Hatch

- **Choose compiled `.aln` AOT (`--target ios-arm64`, `android-arm64`, `wasm`, `pack`):** When smallest binary footprint, fastest frame/turn latency, lowest cold-start RAM, and sub-6 ms dev stateful hot reload (`AMDP v1`) are top priorities.
- **Choose native source codegen (`--target swiftui`, `--target compose`) as the zero-lock-in escape hatch and native-integration path:**
  - **Zero lock-in walk-away eject (`--mode eject`):** Start from one shared `.aln` codebase and eject at any time into a standalone SwiftPM + XcodeGen iOS 17+ or Gradle KTS Android SDK 35 project with zero Alien compiler, C runtime, or NDK dependency.
  - **Drop-in embedding in existing native apps (`--mode codegen`):** Embed one Alien-authored screen or feature directly inside an existing SwiftUI or Jetpack Compose codebase without adding C FFI, JNI, NDK `.so` ABIs, or a UIKit/View host shell.
  - **Standard native tooling and compliance:** Emits human-inspectable Swift 6 (`-strict-concurrency=complete`) and Kotlin sources that work directly with Xcode Previews, Instruments, LLDB, Android Studio, R8/Crashlytics, and organizations whose security or compliance policies require native source audits or disallow custom native engines.
  - **Free OS framework evolution:** SwiftUI and Jetpack Compose provide native accessibility trees, Dynamic Type, RTL mirroring, and ongoing platform visual updates (Liquid Glass, Material 3) automatically.
  - **Per-view native widget escape hatch (`AM_VIEW_NATIVE`):** Inside both compiled and ejected apps, `<AppName>NativeViewSlot` lets screens mix generated Alien UI with handwritten SwiftUI/UIKit or Compose/Android View widgets (maps, camera, video, WebViews) at any subtree boundary.
