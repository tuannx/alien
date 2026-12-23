<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/alien-browser-icon-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../../assets/alien-browser-icon.svg">
    <img src="../../assets/alien-browser-icon.svg" alt="AlienBrowser icon" width="44">
  </picture>
</p>

# AlienBrowser: Capability-Isolated, Formally-Validated Browser for AlienOS

- **Status:** Shipped / Archived Historical Design Record (v18.15; Sections 1-12 unanimously approved, Section 13 V18 Addendum converged after 15 review rounds; live docs: [`docs/browser.md`](../../browser.md)).
- **Scope:** multi-domain capability-isolated browser on **AlienOS** ([`docs/designs/os/alien-os-design.md`](../os/alien-os-design.md), [`docs/os.md`](../../os.md)), Tier-1 **Alien Markup Language (AML / `.amlb`)**, 4-gate security validation + Lean 4.36.0 `0 sorry` proofs, **AlienWeb** dual-serve (`lib/web/aml.aln`), Tier-2 bounded legacy HTML5/CSS/JS-DOM engine, V15-V18 addenda.
- **Hard Invariants:** zero edits to `src/`, frozen `lib/os*.aln`, frozen AlienTouch wire profiles, or crypto/TLS internals; pure `--caps none --strict-types` core; Wave R0 caps (`lib/**/*.aln <= 2,000` LOC, fn `<= 150` LOC, `max-waivers 0`); zero external runtime dependencies.

## 1. Motivation, Architectural Thesis, Isolation Reality & Non-Goals

- **1.1 Architectural Thesis:** composes the pure-Alien stack (`os*`, `acr_net`/`acr_tls`/`x509`/`acr_quic`/`acr_h2`/`acr_h3`/`acr_ws`/`dns`/`uri`/`deflate`, `png`/`jpeg`/`gif`/`webp_lossless`/`bmp`/`svg`/`ttf`/`raster`/`unicode`, `touch`, `lib/db/*`) around two principles:
  1. **Pure S-expressions everywhere (Tier-1 AML):** `.aml` syntax and canonical O(N)-validated `.amlb` slabs with O(1) lexical styling and a bounded typed reactive bytecode VM (`AMLV1`).
  2. **Validation + runtime enforcement:** untrusted parsing runs in a zero-capability crashable `validator` domain; `chrome`, `net`, `storage`, `decode`, `compositor` enforce authenticated `TabPolicy` capabilities at runtime.

### 1.2 Honest Isolation Model Across Execution Hosts & TCB

- **Single-process pure model (`os.ref`):** deterministic kernel authorization, per-slot channels, trusted boundary ledger, per-principal frame quotas, `--caps none` zero ambient I/O, synchronous drain/scrubbing across tab recycling; no native preemption of infinite loops (needs hardware MMU or Web Workers).
- **Wasm32 playground:** `alien_os.wasm` stateful kernel + main-thread `chrome`/`compositor` + Web Workers (`validator`, `decode`, `tab-*`) with `0`-import Wasm isolation and staged transferable buffers.
- **Native AlienOS / Layer-1 MMU domains:** hardware address-space isolation and preemptive per-domain scheduling.
- **1.3 Explicit Non-Goals:** no JIT in v1; no WebGL/WebGPU/WebRTC/Service Workers/extensions; no silent ambient cookies/network on untrusted pages; no unverified C/Rust/JS engine dependencies.

## 2. Multi-Domain AlienOS Browser Architecture

- **2.1 Pre-Provisioned Domain Pool & Manifest Topology (20 Domains, 47 Objects):** TCB (`kernel`, `init`, `chrome`, `net`, `storage`, `compositor`) is separate from crashable workers (`validator`, `decode`, bounded `tab-0..tab-N` / `embed-*`). Recycling a tab destroys its state, advances `(slot, gen, nav_token)`, and scrubs all buffers before reuse.
- **2.2 Flow-Controlled Chunked IPC (`BIPC v1`), Per-Principal Quotas & Staged Worker Transfers:**
  - Non-`END` chunks carry `0..4,056` bytes; the final `END` chunk (`seq == total_chunks - 1`, `flags == 1`) verifies full-stream SHA-256 against `canonical_sha256` before publication, discarding fail-closed on mismatch.
  - Per-principal frame quotas are checked before `os-alloc-frame`; on recycle, `DRAIN_SLOT(u)` makes `chrome`, `net`, `storage`, `decode`, `compositor` synchronously drain and release every pending frame addressed to slot `u` (no stale cross-origin replay).
  - External worker transfers commit (`ipc_commit_detach`) only after confirming detachment (`buf.byteLength == 0`).
- **2.3 Navigation Policy, Authenticated Admission, Capability Mapping & Trusted Path:**
  - `NavigationPolicy` vs `TabPolicy`: `chrome` never trusts `validator` for `final_origin`; it matches `CapRequest(nav_id, raw_sha256, canonical_sha256)` against `net`'s `NavResult(nav_id, final_url, final_origin, content_type, raw_sha256)` before binding `TabPolicy` and admitting canonical `.amlb` from `validator` over `ch-<slot>-in`.
  - Rights `CAP_NET_SAME_ORIGIN`, `CAP_IMG`, `CAP_EMBED`, `CAP_STORAGE`, `CAP_CANVAS`, one-shot gesture-gated `CAP_CLIPBOARD_*`, `CAP_FILE_OPEN` (`G`+`K` stripped, `rights & ~96`), `CAP_EXTERNAL_NAV` map onto attenuated AlienOS handles.

## 3. Tier 1: Alien Markup Language (AML): Pure S-Expressions Everywhere

- **3.1 Pure Zero-Interning `.aml` Surface Reader & Grammar (v1):** case-sensitive ASCII identifiers (`[a-z][a-z0-9_-]{0,63}`), UTF-8 strings (no NULs), 59-bit safe integers, `#RGB`/`#RRGGBB`/`#RRGGBBAA` colors, closed vocabulary of 51 node kinds (`0..50`); inline SVG decodes only in `decode` with `SvgLimits` clamped to `BrowserLimits`; Tier 0 (`PURE_STATIC`) and Tier 1 (`PURE_INTERACTIVE`) need static URL literal slots (`link :to`, `img :src`, `embed :src`).
- **3.2 O(1) Lexical Styling (Zero CSS Cascade):** named style tables resolved in O(1) per node, no selector matching or cascade backtracking.
- **3.3 Typed Reactive Bytecode VM (`AMLV1`, `lib/browser/aml_vm.aln`):** fixed state schema (`<= 64` typed fields, `<= 64 KiB` per string, `<= 512 KiB` total) and typed events (`:on-tap`, `:on-input <= 4,096 B`, `:on-toggle`, `:on-select`); 25 fixed opcodes (`0x01..0x19`) statically verified, clamped fuel, atomic staging of `State` + `AmlEffect`s (discarded on fault).
- **3.4 Byte-Exact Canonical Binary Wire Format: `.amlb` (`AMLB` v1):** flat canonical sections (`CAPS`, `META`, `STRS`, `STYLES`, `NODES`, `PROPS`, `CODE`) with dual O(N) partition verification (no tree-DAG cycles or property-overlap DoS); closed `PROPS` schema (`val_kind` in `0..2`, `key_id` in `0..13`).

## 4. Security Validation, Network Policy & Formal Verification

- **4.1 Gate 1: Canonical URL, IDNA, Origin, SSRF, TLS & Network Policy (`sec_url.aln`, `net.aln`):** `sec-url-parse` enforces RFC 1123 labels (`1..63` B/label, `<= 253` B total), IDNA/Punycode anti-spoofing, scheme allowlist (`https:`, `aml:`, controlled `http:` test flag), SSRF / private-CIDR / DNS-rebinding blocks; TLS 1.3 verification, bounded redirects, compressed-size caps before `deflate`/`zlib`/`gzip` decompression.
- **4.2 Gate 2: Hierarchical Overflow-Safe Resource Budgets (`lib/browser/limits.aln`):** overflow-safe default / hard-ceiling bounds: `max_doc_bytes` (`4 MiB` / `16 MiB`), `max_response_bytes` (`16 MiB`, `50x` decompression ratio cap), node/depth/string/style/prop/bytecode/fuel/image/display-list/tile caps.
- **4.3 Gate 3: Static Security Auditor (`lib/browser/sec_validate.aln`):** Tier 0 `PURE_STATIC` (`no_auto_fetch = t`, no bytecode/fetches), Tier 1 `PURE_INTERACTIVE` (`no_auto_fetch = t`, pure `AMLV1` without `EMIT_EFFECT`), Tier 2 `SCOPED_ORIGIN` (declared `net`/`img`/`embed`/`storage` origins), Tier 3 `PRIVILEGED` (one-shot user-gesture grants only); embed child `cap_mask` and per-class origin sets (`net`, `img`, `embed`) must be subsets of the parent's.
- **4.4 Gate 4: Build-Time Formal Verification Kernel (`verify_sec.aln` & `verify_sec_theorems.lean`):** (1) `lib/browser/verify_sec.aln` extracted scalar contracts checked by `--verify-native` and Lean 4 `--verify` (`0 sorry`); (2) `lib/browser/verify_sec_theorems.lean` Init-only Lean 4.36.0 structural theorems via `run_verify.aln --verify-acr-file` with `-DwarningAsError=true` and `#print axioms` audits.

## 5. Unified Layout, Text, Paint & Compositor Pipeline

- **5.1 Deterministic Q4 Geometry & Layout (`lib/browser/layout*.aln`):** clamped Q4 (`1 px = 16 Q4`, `[-2^29, 2^29 - 1]`), deterministic `f64 -> Q4` text measurement; Block/Inline (`layout_flow.aln`), Flexbox (`layout.aln`), Grid (`layout_grid.aln`).
- **5.2 Validated DisplayList, Committed HitIndex & Tiled Paint (`lib/browser/paint.aln`):** closed `DisplayList` (`FillRect`, `FillRoundedRect`, `StrokeRect`, `BlitGlyphRun`, `BlitBitmap`, `PushClip`, `PopClip`, `HitRegion`) validated by the compositor before commit; `256x256` tiled RGBA rasterizer with glyph cache and `DisplaySink`s (headless RGBA/PNG, `wasm32-web` `<canvas>` + Security HUD, native window / AlienOS compositor).

## 6. Phase 2: AlienWeb Dual-Serve Integration (`lib/web/aml.aln`)

- Opaque `SafeAml` is minted only after `aml-sec-audit` passes (sealing canonical `.aml`, `.amlb`, `risk_tier`, digest); RFC 9110 `Accept` negotiation (`web-negotiate-aml`) serves `application/vnd.alien.aml+bin`, `application/vnd.alien.aml+sexp`, or `SafeHtml` fallback with `Vary: Accept`.

## 7. Phase 3: Tier-2 Bounded Legacy Web Engine

- **7.1 Zero-Duplication Reuse of `html5` & `css_selector`:** `lib/html5*.aln` and `lib/css_selector.aln` reused under `--caps none`.
- **7.2 CSS Stylesheet Parser & Cascade (`css_parse.aln`, `css_cascade.aln`):** bounded parser, specificity, computed-style cascade feeding the Q4 layout/paint pipeline.
- **7.3 Legacy Security Boundary, ES Subset VM & Mediated DOM (`js_parse.aln`, `js_vm.aln`, `js_dom.aln`):** legacy pages are Tier 2 `SCOPED_ORIGIN` (Tier 0 `PURE_STATIC` in Safe Reader Mode); sinks mediated: `<script src>` (same-origin HTTPS + fuel-bounded VM), `<form action>` (submit gesture + `sec-url-parse` + mixed-content check), `<meta http-equiv="refresh">` (blocked), `<base href>` (same-origin only).

## 8. Module Plan, Acceptance Criteria & Benchmarks

- **8.1 Planned Module Layout (Wave R0: every `lib/**/*.aln <= 2,000 LOC`, every fn `<= 150 LOC`, `max-waivers 0`):** pure core `lib/browser/{limits,sec_url,aml_parse,amlb,aml_vm,sec_validate,verify_sec,layout*,paint*,legacy_html,css_*,js_*,web_v15,web_v16*,web_canvas2d,web_media_cold,storage*}.aln`; adapters/demos/tests/benchmarks in `examples/alien_browser/`, `lib/web/aml.aln`, `tests/browser/`, `bench/browser/`.
- **8.2 Executable Acceptance Criteria & Security Test Gates:** Phase 0 size/format/link gates, Lean 4 gate (`0 sorry`), adversarial `test_browser_security.aln` (forged handles `ERR_PERM`, one-shot double-spend `ERR_REVOKED`, `CAP_FILE_OPEN` rights strip, cross-origin drain, sibling-tab crash survival), multi-million-trial fuzzing.
- **8.3 Competitive Benchmarks & Optional Comparators (`bench/browser/`):** `W1` parse/validate/style, `W2` flow/Grid/lazy-list layout, `W3` 1280x720 tiled RGBA paint + single-tile repaint, `W4` AlienOS multi-domain tab recycle & `BIPC v1` handoff, `W5` Tier-2 ES VM + mediated DOM.

## 9. Phased Execution Roadmap

Landed across Phases 0-3 and V15-V18 on `main` (current capabilities and benchmarks: [`docs/browser.md`](../../browser.md)).

## Runnable Implementation & Verification

`make test-browser` (`tests/browser/run_browser_tests.aln`), `make verify-browser` (`tests/browser/verify_browser_proofs.aln`), `make bench-browser` (`bench/browser/results.json`).

## Using Universal AlienMVC with AlienBrowser & the Compositor

- Web dual-serve: AlienMVC controllers pair `defview` `SafeHtml` with `web.aml/safe-aml-seal` + `web-negotiate-aml`. Compositor presentation: [`lib/mvc/display.aln`](../../../lib/mvc/display.aln) lowers `defui-view` `VNode` trees into `browser.paint/DisplayList` frames.

## 10. AlienBrowser V15 Architecture Addendum

- **10.1 Sub-750 KiB Cold Wasm32 Diet Wave 5, Per-Profile ABI & State Handoff:** 0 Wasm imports in all profiles: Unified Full (`alien_browser.wasm`), Cold Lean Web (`alien_browser_web.wasm`, Gate 20 ratchet `<= 768,000 B` gz9 / `<= 1,992,294 B` raw), Lazy Tools & Media (`alien_browser_media.wasm`), Lazy JS (`alien_browser_js.wasm`, only when a page admits live script).
- **10.2 CSS V15 Deterministic Rendering, Selectors & Anti-Spoofing (`lib/browser/web_v15.aln`):** linear/radial gradients (`2..8` stops, zero-width hard stops, inscribed ellipse), `box-shadow` (`<= 4`, CSS-px pre-DPR clamps), `opacity`, per-frame effect-pixel and stream budgets, exact straight-alpha division-by-255, two-phase candidate-relative occlusion anti-spoofing.
- **10.3 Sandboxed JS-DOM V15 (`lib/browser/js_dom_v15.aln` & `lib/browser/js_regex.aln`):**
  - Two-phase capability-gated `fetch(url, init)` (`GET`/`HEAD`/`POST`, mandatory `credentials: "omit"`, CORS-safelisted header allowlist, CSP `connect-src`, opaque-origin denial, `redirect: "error"`, `<= 256 KiB` response) with a VM-minted ledger `(realm_incarnation, nav_token, realm_gen, orig_turn_id, fetch_id)`.
  - Live-realm exports (`init`/`exec`/`event`/`settle_fetch`/`timer`/`read_last_out`), monotonic `nav_seq`, invariant `in_flight_fetches <= rem_ids - 1`, lossless serialized `last_out` queue, identity-preserving DOM projection (`browser_render_web_dom_v15`), linear-time Thompson-NFA `js_regex` with shared `/g` fuel and `<= 64 KiB` output.
- **10.4 Ecosystem Consolidation (`db_mobile` ADMC, `audio_rt` `<audio>`, Live Inspector):** `lib/browser/storage_sync.aln` bridges `lib/db_mobile/` ADMC sync (atomic `4,096`-row replica caps, transport-attested `(peer_id, peer_group_authorized)`); `lib/browser/web_audio_rt.aln` bridges `lib/audio_rt/` PCM decode/playback with separate encoded-input vs decoded-output ABI limits.
- **10.5 Perf Wave 9 Optimization Strategy & Benchmark Methodology:** cursor-indexed byte parsers (no substring slices), O(cmds + tiles) 256px band-bucketed rasterization, straight-alpha fast path, mandatory AST/RGBA/hit-test equivalence gates before timing claims.
- **10.6 Formal Verification Plan (611 Public / 632 Total Lean 4 `0 sorry` Proofs & Gate 20):** `verify_sec.aln` has 65 contracts (`#58..#65`); `verify_sec_theorems.lean` 546 public / 567 total (611 / 632 combined) covering `fetch()` ledger safety, straight-alpha exactness, occlusion safety, Gate 20 Wasm32 size/corpus checks.

## 11. AlienBrowser V16 Design Addendum (`?v=16.0`)

- **11.1 Track 1: Diet Wave 6 (Sub-512 KiB Cold Wasm32) & Import Isolation:** removed over 1.0 MB of cold transitive source from `alien_browser_web.wasm`: `BitmapAsset` moved to `lib/browser/bitmap_types.aln`, `raster_scan`/`raster_path` imported instead of umbrella `raster` (codecs stay in lazy `alien_browser_media.wasm`), `lib/unicode_data_prop.aln` imported directly in `sec_url.aln`.
- **11.2 Track 2: CSS V16 (`lib/browser/web_v16.aln` + `lib/browser/web_v16_fx.aln`):**
  - **11.2.1 Unified Presented-Frame Coverage Model (Paint, Hit-Test, Scroll & Section 10.2 Occlusion):** one CSS-space Q16 transform + `<= 16`-entry clip chain, exact raw-determinant inverse (`M_inv_exact`), conservative forward-corner AABBs, discrete rounded-rect mask, atomic pixel + stream-op (`MAX-STREAM-OPS = 65,536`) reservation before any pixel or hit marker.
  - **11.2.2 2D CSS Grid & Explicit Placement:** `grid-template-{columns,rows}` (`px`, `%`, `fr`, `auto`, `minmax`, `repeat`, `auto-fit`/`auto-fill` with empty-track collapse), `grid-{column,row}` spans, gaps; `#66 sec-css-grid-v16-ok` bounds (`cols <= 64`, `rows <= 256`, `cols * rows <= 2,048`, `<= 4,096` probes).
  - **11.2.3 Bounded Inner Scroll Containers (`overflow: auto | scroll`) & Scrollport `position: sticky`:** `scroll_map` keyed by monotonic `node_uid` (`#67 sec-scroll-container-ok`), CSS-pixel deltas routed against the committed complete `PresentedFrame`, scrollport-clamped sticky offsets.
  - **11.2.4 Checked-Step Q16 2D Affine Transforms & Isolated Offscreen CSS Filters:** `mat_mul_checked`; offscreen filter layers with cumulative `anc_blur_pad` (`<= 96` device px, else `frame_complete = 0`), `MAX-V16-FILTER-LAYER-PX = 524,288` px reservation, ordered `dest_clips` compositing.
  - **11.2.5 Complete `@media`, `@supports` & Nested `var()` Fallback Cascade:** bounded evaluation with cycle rejection.
- **11.3 Track 3: Sandboxed Async JS-DOM V16 (`lib/browser/js_dom_v16.aln`) & Capability-Isolated `<canvas>` 2D (`lib/browser/web_canvas2d.aln`):**
  - **11.3.1 Opt-In Live `fetch()` -> `Promise` Continuation, Uniform Transactional Staging & Strict-Whitelist `async`/`await`:** opt-in `v16_promises` turns, bounded microtask waves, end-of-turn graph-tracing reclamation, all-or-nothing rollback of `r_work` (DOM, canvas, timers, pending fetches) on microtask/fuel/output-cap failure.
  - **11.3.2 Closed 41-Tag DOM Surface, Positive Per-Tag Attribute Allowlist, Universal Activation Eligibility & VM Prototype Invariant:** frozen VM prototypes; activation includes `<label for>` forwarding and button-less form rules.
  - **11.3.3 Capability-Isolated `<canvas>` 2D (`CAP_CANVAS`, `lib/browser/web_canvas2d.aln`):** per-canvas `w * h * 4 <= 1,048,576`, aggregate `total_canvas_px * 4 <= 8,388,608`, irreversible cross-origin taint, 6-field generation-bound `(uid, gen, content_turn_id, w, h, ...)` snapshot reconciliation into cold `alien_browser_web.wasm`.
- **11.4 Track 4: Perf Wave 10 & Pre-Registered Side-by-Side Safari TTFR Benchmark:** native ARM64 and hosted Time-to-First-Render harness with identical-observer and interval-censoring rules.
- **11.5 Track 5: Live Web Audio Playback (`?v=16.0`), Native Mobile V16 & Proof/Gate Plan:** live Web Audio, mobile V16 parity, Lean proofs `#561..#610` (Q16 transforms/filters, JS V16 promises/rollback, `<canvas>` bounds/taint).

## 12. AlienBrowser V17 Design Addendum (Live V16 Engine-to-Pixel Wiring, Diet Wave 7 Cold Wasm32, Unified CSS Math & Forms, Perf Wave 11, Rule 14 Showcase GIF & 751 Lean 4 Proofs)

- **12.1 Scope, Architecture & Non-Negotiable Constraints:** V16 layout/paint/canvas/JS wired into authoritative `PresentedFrame` pixels, smaller cold Wasm32, CSS math, isolated forms/passwords, Find-in-Page.
- **12.2 Track 1: Authoritative `PresentedFrame` & End-to-End Live V16 Wiring:**
  - Backing store `backing_w <= 2560`, `backing_h <= 1600`, `eff_dpr_q4` in `[8, req_dpr_q4]`; trailing partial pixels non-interactive.
  - One host publication gate with positive-dispatch-ack one-shot tokens, output-only `#scroller` mirror, host epoch `[1, 2147483646]` + terminal sentinel `2147483647` with one `retireJsRealm()` barrier, durable `BwRealmFence`, ordered DOM mutations, all 6 committing turn exports wired to `web_canvas2d`, per-node `img_req_id` provenance (`#73`).
- **12.3 Track 2: Diet Wave 7 (Cold Wasm32 Size Reduction & Complete Pre-Strip Closure Audit):** pre-strip closure audit; hosted `WKWebView` cold-boot method reporting first-paint vs fidelity-complete font relayout (`font_gen` invalidation).
- **12.4 Track 3: Canonical CSS Math, Image Fitting, Chrome/Modal Boundary, Input/Password & Find Isolation:** two-phase `calc()`/`min()`/`max()`/`clamp()` (`#74`, `<= 512` B, depth `<= 8`, `<= 32` ops) with shorthand expansion before unit resolution; isolated inputs (`#78`); tuple-bound password shadow (`S.pwdShadow`) with pre-`fetch` same-origin barrier and zero-redirect direct HTTPS POST; Find-in-Page bound to `committed_content_rev` (`#79`).
- **12.5 Track 4: Perf Wave 11, Expanded Apple Silicon Shootout & Rule 14 Showcase GIF Policy:** Section 11.4 methodology plus deterministic Rule 14 showcase GIF verification (12/12 finite pairs; never timing evidence).
- **12.6 Track 5: Formal Verification (`751` Public / `772` Total Lean 4.36.0 `0 sorry` Proofs), Mobile V17 & Gate 22:** `verify_sec.aln` `#73..#79`, `verify_sec_theorems.lean` `#659..#670` + V17 contracts, **751 public / 772 total**, Gate 22 E2E tests.

## 13. AlienBrowser V18 Design Addendum (Perf Wave 12, Diet Wave 8, CSS/BiDi/JS-DOM V18, WebAuthn UV=0/UV=1 & Desktop V2 Adapters, 850 Lean 4 Proofs & Gate 23)

- **13.1 Scope, Architecture, Module Caps & Non-Negotiable Constraints:** five tracks; `lib/browser/js_vm.aln` (`JsVal`/`JsRealm`/`JsStep`) untouched; `0 B` cold Wasm32 growth from cross-pillar adapters; `64 MiB` image-decode sandbox.
- **13.2 Track 1: Perf Wave 12 (Off-Heap A/B Backing Store, Dependency-Checked Integral-Row Scroll + Tile Diffing, Context-Aware Atomic Publication & In-Render Document-Preparation Form Replay, Symmetric Benchmarks & Hosted FCP):**
  - Off-heap A/B backing store, integral-row scroll shifts + `256x256` tile diffing (`#89`), `staged-pf` vs `committed-pf` in `BwState`, fenced form replay (`browser_web_stage_form_restore_json`) before commit, fail closed to hidden/fenced canvas on blit or context loss.
  - Cold/warm wins use one external `CGDisplayStream` endpoint (`displayTime - t0`); CPU render time reported separately.
- **13.3 Track 2: Diet Wave 8 (Per-Module Budget, Tree-Revision-Scoped Media Identity, Never-Relaxed Fallback Ladder & 51-Module Linked Audit):** deletes dead `write-out-px`; isolates `web-h5-enum-inline-media` (`lib/browser/web_media_cold.aln <= 70` LOC); tree-revision-scoped media identity (old decodes never paint onto a new tree); audits all 51 linked modules.
- **13.4 Track 3: Real-World Web Fidelity (Unified V18 CSS Extensions, Bounded BiDi, Realm-Threaded JS-DOM V18, Dual-Scrubbed `wss://`/SSE & Dedicated `64 MiB` `alien_browser_imgdec.wasm`):**
  - Multi-shadow/gradient CSS (`#85`), fixed-timestep `@keyframes`/`transition` (`#90`, honoring `prefers-reduced-motion`), Unicode 15.1 BiDi with child-local overflow counters (`#86`, depth `<= 125`), `js_es6_desugar.aln` / `js_dom_v18.aln` with `8 MiB` heap cutoff `V18Fatal` (`#83`, `#84`).
  - `wss://`/SSE over `acr-tls-connect-opts` (`#87`, `tls-abort-conn!` on error/stall); `alien_browser_imgdec.wasm` with magic-byte GIF/WebP routing in all profiles (no host `createImageBitmap` fallback).
- **13.5 Track 4: Cross-Pillar Adapters -- Two-Domain WebAuthn (`dom=5 <-> dom=19`) & AlienOS Desktop V2 (`0 B` Cold Delta):**
  - `navigator.credentials.get()` composes read-only with `lib/os/vault_browser_v17.aln` (`#82`: `dom=5` exact-host RP-ID + `expected_cdj` -> `dom=19` vault assertion; `UV=1` fail-closed `ERR_NOSYS` until the OS-Vault hardware prerequisite lands).
  - Desktop V2 adapter (`#88`, `chrome_dom == 5`, `tab_dom in [100, 103]`, incarnation-bound clipboard modes, `0 B` cold delta).
- **13.6 Track 5: Formal Verification (`850` Public / `871` Total Lean 4.36.0 `0 sorry` Proofs), Make-Independent Proof Runner, Mobile V18 & Gate 23:** `tests/browser/verify_browser_proofs.aln` checks contracts `#82..#90` and theorems `#751..#760` (master theorem `#760`; **850 public / 871 total**) with Gate 23 and Waves V18-1..V18-4 tests.
- **13.7 Design-Gate Approval Record (Round 15, `docs/design-review.md`):** closed after 15 review rounds (`v18.15`, Review-Outcome Authority); landed across Waves V18-1..V18-4.
