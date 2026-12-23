# Universal AlienMVC: Compile-Time Multi-Platform MVC Across Web, Mobile, Native Desktop, and AlienOS

> **Status:** Design Specification (Approved v4.2, unanimous 3/3 convergence)
> **Related docs:** [AlienMVC Design](alien-mvc-design.md), [AlienWeb Guide](../../web.md), [AlienDB Guide](../../db.md), [Alien-UI Design](../touch/alien-ui-design.md), [AlienTouch UI Engine](../../touch.md), [AlienOS Design](../os/alien-os-design.md), [AlienOS App API](../../os.md), [AlienBrowser Design](alien-browser-design.md)

## 1. Motivation, Architectural Thesis, and Non-Goals

### 1.1 Unifying Four Overlapping Application Stacks Without Abstraction Tax

Alien ships four independent stacks on `origin/main`:

1. **Web MVC (`lib/mvc/*`, 18 modules + `lib/web/*` + `lib/db/*`)**: `defschema`, `defmodel`, `defview` (`SafeHtmlBuilder`), `defroutes`, `defcontroller`, `MvcRepo` (`DiskDb` MVCC), `StreamBroker` (SSE `event: mvc-op` DOM patches), `defjob`, `defapp`; 128 theorems in `bench/verify/mvc/AlienMvcSafety.lean` (Lean 4.36.0, `0 sorry`).
2. **AlienTouch + Web PWA (`lib/touch/*`, `ext/touch/{core,ios,android,web}/`)**: C11 engine (`am_vm`, `am_layout`, `am_reconcile`, `am_codec`, `am_runtime`), AOT C11, ARM64, `alien_mobile_vm.wasm`, frozen `AM_PROFILE_UI_V1 = 2`; `lib/touch/mvc.aln` shares `mvc.{core,changeset,schema}` (`deftouch-view`).
3. **AlienOS (`lib/os*.aln`, `examples/alien_os/`)**: capability-actor microkernel; `--caps none` `OsProg` apps get `DirCap`, `FileCap`, `TxCap`, `RxCap`, `ClockCap`, `ConsoleCap` and move frames via `os-send-move` (`ERR_MOVED`).
4. **AlienBrowser (`lib/browser/*`, `lib/web/aml.aln`)**: 20-domain browser on AlienOS; dual-serve AML (`web-negotiate-aml`, sealed `SafeAml` + `SafeHtml` fallback) and a validated `DisplayList` + `HitEntry` rasterizer (`lib/browser/paint.aln` over `raster`, `ttf`).

Missing: a unified capability/route contract, an authenticated model-delta sync decoupled from DOM patches, a `VNode` -> `DisplayList` presenter and desktop host, an isolated AlienOS MVC runner, and a sample sharing one `defschema` and `db` store.

### 1.2 Architectural Thesis: Universal Core + Target-Specialized Compile-Time Backends

The seam is the compile-time application architecture, never a lowest-common-denominator runtime widget tree.

- **Universal pure core (`--caps none --strict-types`; Native, Server, Desktop, AlienOS, AOT AlienTouch, `--target wasm32-web`)**: `M` = `defschema`, `Changeset`, strong params (`RawParams`/`PermittedParams`), `:expose` codecs, one checked `db.store` layer (`TableSchema`, MVCC, uniqueness, FK, `row-ver` CAS); `R` = canonical routes (Section 2.1; `RouteDoc` + `BearerScopeTable`, `AM_EV_DEEP_LINK`).
- `C` = fail-closed `BeforeOutcome` guards + `AppCapSet` / `MvcEffect` (Section 2.1); `S` = `mvc-delta-v1` sync (Section 2.2).
- **Document View (`mvc.view/defview`)** compiles to single-pass `SafeHtmlBuilder` (keeps the `>= 0.95x` matched-workload Raw AlienWeb target, SEO, CSS Grid, RTL); AML dual-serve uses explicit `web.aml/safe-aml-seal` + `web-negotiate-aml`, never implicit `defview -> AML`.
- **App View (`mvc.universal/defui-view`)** compiles to `touch.ui/VNode` (`AM_PROFILE_UI_V1 = 2`) for iOS/Android/Web PWA (`AMBP v1` / `AMBC v1`), AlienOS (`mvc.display` -> `CompactDisplayFrame` `<= 3,900 B` inside the `4,096 B` frame ceiling -> separate `compositor` domain using unmodified `browser.paint/compositor-validate-display-list` + `compositor-paint-rgba`), and Desktop (`mvc.desktop` + `lib/touch/desktop_host.aln`).
- **`.ambc` boundary**: `lib/touch/fe.aln` rejects `(module ...)`, `(import ...)`, generic structs/ADTs, user `defmacro`, unordered `map`, closures, floats, `!strbuf`, and limits integers to `I_MOB` (`[-2^58, 2^58 - 1]`). AOT/Native/Wasm32 import `examples/alienpic/mvc/schema.aln` and `store.aln` verbatim; `.ambc` uses a checked monomorphic projection from `tools/mvc/alien_mvc.aln gen touch-schema`. `db.store` never compiles through `lib/touch/fe.aln`.

### 1.3 Hard Invariants and Explicit Non-Goals

- **Zero `src/` and crypto edits**: crypto stays in `crypto`, `web.{mw,auth}`, `webauth`, `acr_tls*`; non-secret fingerprints and body hashes use built-in `sha256` (`docs/api-reference.md`; as in `lib/web/aml.aln:44`).
- **Zero breaking changes**: the 18 `lib/mvc/*.aln` modules, `AM_PROFILE_{LEGACY,WAVE3,UI}_V1`, `ext/touch/web/` size gates (`<= 24 KiB` gz-6 and gz-9 in `tests/web/slice_w_host_test.aln`; `<= 24.5 KiB` JS gz-9 and `<= 85 KiB` cold shell in `examples/alienpic/build_web.aln`), `lib/browser/paint.aln`, `lib/os*.aln`, `examples/alienpic/alienpic.aln`, `examples/alienpic/playground/*` stay untouched.
- **Integer ceiling `SYNC-MAX-SEQ = 4503599627370495` (`2^52 - 1`)**: every synced seq, db generation, `pk`, `actor-id`, and `ParamI64` is in `[0, 4503599627370495]` (`seq`/`db-gen`: `[1, 4503599627370495]`); fits AlienOS `os.sys/os-ctr-max` (`2^52 - 1`), JS `Number.MAX_SAFE_INTEGER` (`2^53 - 1`), `I_MOB` (`2^58 - 1`), Web `i64`.
- **Wave R0 and purity**: each new `lib/mvc/*.aln` module `<= 2,000` LOC, functions `<= 150` LOC, `--strict-types`, zero `!dyn`, zero global mutable state, tail-recursive hot loops.
- **Non-goals**: replacing `SafeHtmlBuilder` pages with fixed-frame Q4 canvas rendering; an implicit `defview -> AML` compiler or MVC WebSocket server rewrite in this phase (WS serving remains staged per `docs/designs/web/alien-mvc-design.md` Phase 4); modifying `examples/alienpic/alienpic.aln`, `examples/alienpic/assets/*`, `examples/alienpic/playground/*`.
- **Non-goal**: X11/Wayland/AppKit link dependencies in CI; `touch.desktop_host` is a pure `--caps none --strict-types` pluggable-callback host plus headless RGBA/PPM fixture, not a windowed backend.

## 2. Module Architecture and Normative Contracts

Additive modules (target LOC, cap `2,000` each):

- `lib/mvc/universal.aln` (~480, `--caps none`): `MvcTarget`, caps, effects, `RouteSeg` routes (`app://<expected-app>/...`), `mvc-run-guards`, `defui-view`/`ui-node` (Section 2.1).
- `lib/mvc/sync.aln` (~520, `--caps none`): `SyncDelta`, `SyncState`, `SyncCursor`, `mvc-delta-v1` SSE codec, `SyncOutbox` (Section 2.2).
- `lib/mvc/sync_broker.aln` (~400, `!io !actors`): `SyncAttachGrant`, `sync-broker-sweep-watermark`, expiry disconnect, `sync-broker-revoke`, SSE over `web.sse` (Section 2.2).
- `lib/mvc/display.aln` (~520, `--caps none`): `VNode` -> `browser.paint/DisplayCmd`, hit bindings, fingerprint, `CompactDisplayFrame` (Section 2.3).
- `lib/mvc/os.aln` (~450, `--caps none`): 2-domain AlienOS runner, manifest, `FileCap` CAS, `G`-fixture isolation proofs (Section 2.4).
- `lib/mvc/desktop.aln` (~380, `!fs !fs-ro !io !try`; `mvc.sync` delta import/export) and `lib/touch/desktop_host.aln` (~650, `--caps none`): Section 2.5.

### 2.1 Universal Capabilities, Effects, Canonical Routing, and `defui-view` (`lib/mvc/universal.aln`)

#### A. Target, Capability Attenuation, and Explicit Per-Platform Translation

```lisp
(data MvcTarget
  (TargetWeb) (TargetTouch) (TargetDesktop) (TargetAlienOs))

;; Logical MVC capability bits (internal policy vocabulary; NEVER bit-punned onto AM_CAP_*!):
;; CAP-DB-READ=1, CAP-DB-WRITE=2, CAP-NET-SYNC=4, CAP-DISPLAY=8,
;; CAP-HAPTIC=16, CAP-SHARE=32, CAP-CLIPBOARD=64, CAP-OPEN-URL=128,
;; CAP-TIMER=256, CAP-CONSOLE=512  (CAP-ALL-MASK = 1023)
(struct AppCapSet (mask i64))
```

- `AppCapSet` is a policy filter, not an unforgeable token; authoritative enforcement is ALWAYS at the host boundary:
  - Web: authenticated `MvcCtx` principal, CSRF/Origin/Bearer gates, `MvcRepo` write preconditions.
  - AlienTouch / Web PWA: `am_runtime.c` `slot->cap_mask & app->host_policy_mask`, per-instance native service allowlist (`am_web_native.mjs` / iOS / Android), trusted-provenance `activationPermit`.
  - AlienOS: kernel `CapTable` ownership/rights/epoch for `DirCap`, `FileCap`, `TxCap`, `RxCap`; SDK launcher grant policy for `ClockCap`, `ConsoleCap` (SDK tokens, not `CapTable` slots).
- **`mvc-caps->touch-mask`** (ZERO raw bitmask pass-through) maps each bit to `touch.proto_ids` (`AM-CAP-TIMER=1`, `AM-CAP-LOG=2`, `AM-CAP-HAPTIC=4`, `AM-CAP-NET=8`, `AM-CAP-STORAGE=16`, `AM-CAP-NATIVE=32`), then `fxand`s with the trusted `host-policy-mask`:
  - `CAP-TIMER` -> `AM-CAP-TIMER`, `CAP-CONSOLE` -> `AM-CAP-LOG`, `CAP-HAPTIC` -> `AM-CAP-HAPTIC`, `CAP-NET-SYNC` -> `AM-CAP-NET`.
  - **`CAP-DB-WRITE` ONLY** -> `AM-CAP-STORAGE`; `CAP-DB-READ` alone NEVER grants storage write (reads use in-memory/snapshot state).
  - `CAP-SHARE | CAP-CLIPBOARD | CAP-OPEN-URL` -> `AM-CAP-NATIVE` PLUS per-service allowlist (`native.share`, `native.clipboard`, `native.open_url`), caps `title <= 120 B`, `text <= 1024 B` (share) / `1..7800 B` (clipboard), `url <= 2048 B`, strict `https://` LDH-host URLs (no userinfo `@`, no IPv4/IPv6 literals, no `\`, no control/whitespace), and `activationSensitive: true`.
- `(cap-attenuate parent mask)` = `(make-appcapset (fxand (appcapset-mask parent) (fxand mask 1023)))`.
- `mvc-gate-effects` checks every `MvcEffect` against `caps` + payload/URL/path validators, returns `(pair allowed denied)`, denies unknown/malformed effects.

#### B. Canonical Route Segment AST, Single-Decode Web Boundary & Per-Target Lowerings

```lisp
(data RouteSeg
  (LitSeg (lit str))       ;; non-empty ASCII [A-Za-z0-9._-]+; "."/".." forbidden; if TARGET-TOUCH is set, [A-Za-z0-9_-]+ only (no ".")
  (ParamStr (name str))    ;; string capture (1..128 B; if TARGET-TOUCH is set, [A-Za-z0-9_-]+ only)
  (ParamI64 (name str)))   ;; strict non-negative decimal integer in [0, 4503599627370495] (2^52 - 1), no "+", no leading zero except "0"

(struct UniversalRoute
  (name str)
  (method str)             ;; "GET" | "POST" | "PUT" | "PATCH" | "DELETE" | "NAV"
  (segs (list RouteSeg))
  (handler-name str)
  (auth-mode sym)          ;; 'session | 'bearer
  (format sym)             ;; 'html | 'json
  (screen-id i64)
  (pres-kind i64)          ;; 0 = root screen, 1 = AM-PRES-NAV, 2 = AM-PRES-SHEET, 3 = AM-PRES-ALERT
  (title str)
  (target-mask i64))       ;; TARGET-WEB=1, TARGET-TOUCH=2, TARGET-DESKTOP=4, TARGET-ALIENOS=8
```

- **Single-decode Web boundary**: callers strip `?query` / `#fragment` first (`universal-normalize-target-path` rejects `?`, `#`). `mvc.router/BearerScopeTable` (`lib/mvc/router.aln:30`) classifies the raw path by literal ASCII prefix; `mvc.router/mvc-route-match` (`:83-90`) runs **exactly one** `uri/uri-decode-component` per captured segment (never pre-decoding, which would double-decode `%252e%252e`).
- `universal-web-preflight-path(raw-path)` runs **once before BOTH stages**: rejects `?`, `#`, NUL, `\`, C0/DEL, empty `//`, raw `.`/`..`, ANY `%` in static literal prefix segments (`/%61pi/...` -> `400 Bad Request`, not an `/api` bearer bypass), and `%2f`/`%2F`/`%5c`/`%5C`/`%00` anywhere; the same raw path feeds `bearer-scope-lookup` and `mvc-route-match`.
- Web `ParamI64` lowers to `:id<i64>`; handlers MUST parse via `universal-parse-id` (`mvc.core/parse-i64-strict` + `0 <= v <= 4503599627370495`; rejects `+`, leading zeros beyond `"0"`, negatives, `>= 2^52`).
- `universal-routes->web-docs` excludes `"NAV"`-only routes and routes without `TARGET-WEB`, rejecting ambiguous `(method, pattern)` collisions.
- `universal-routes->bearer-scopes` extracts each `'bearer` route's leading literal prefix (`[A-Za-z0-9_-]+` segments) and returns `Err(...)` if ANY `'session` Web route matches one. `universal-route->touch-pattern` lowers `ParamI64(id)` -> `:id:i64`, `ParamStr(slug)` -> `:slug`, rejects `.` in `LitSeg`, and enforces `touch.codec/deep-link-route-valid?` (`[A-Za-z0-9_-]+` segments, `<= 2,048 B`).
- `universal-normalize-target-path(target, expected-app, raw)` (Mobile/Desktop/AlienOS) rejects raw `%`, NUL, `\`, C0/DEL, `.`, `..`, `//`; `TargetAlienOs` accepts `/...` or `app://<app-name>/...` and **requires `<app-name> == expected-app`** (`[a-z0-9_-]{1,32}`); `TargetTouch` enforces `deep-link-route-valid?`.
- `universal-build-path-for(target, expected-app, route, params)` substitutes params (strict decimal for `ParamI64`) and round-trip-validates through `universal-normalize-target-path` (or `universal-web-preflight-path` for `TargetWeb`) before `Ok(path)`.

#### C. Unified Compile-Time App View DSL (`defui-view` / `ui-node`)

Compiles flat `:keyword` S-expressions into strictly typed `touch.ui/VNode`, rejecting unknown or duplicate attributes at macro time. Constants are from `lib/touch/proto_ids.aln`.

- **Tags**: `:box`, `:vstack`/`:column`, `:hstack`/`:row`, `:zstack`, `:text`, `:button`, `:input`/`:text-field`, `:image`, `:scroll`/`:scroll-view`, `:lazy-list`, `:toggle`, `:spacer`, `:native`.
- **Layout**: `:key`, `:w`, `:h`, `:min-w`, `:min-h`, `:max-w`, `:max-h`, `:grow`, `:shrink`, `:gap`, `:pad`, `:align`, `:justify`, `:align-self`, `:lazy-spec` (`ui/LazySpec`), `:scroll-spec` (`ui/ScrollSpec`).
- **Scalar props**: `:bg` `AM-PROP-BG-RGBA=1`, `:fg` `AM-PROP-FG-RGBA=2`, `:size` `AM-PROP-FONT-SIZE-Q4=3`, `:weight` `AM-PROP-FONT-WEIGHT=4`, `:radius` `AM-PROP-RADIUS-Q4=5`, `:border-w` `AM-PROP-BORDER-W-Q4=6`, `:border-rgba` `AM-PROP-BORDER-RGBA=7`, `:opacity` `AM-PROP-OPACITY-Q8=8`, `:z` `AM-PROP-Z-INDEX=9`, `:checked` `AM-PROP-CHECKED=10`, `:enabled` `AM-PROP-ENABLED=11`, `:clip` `AM-PROP-CLIP=12`, `:max-lines` `AM-PROP-MAX-LINES=14`, `:text-align` `AM-PROP-TEXT-ALIGN=15`.
- **More scalar props**: `:field-id` `AM-PROP-FIELD-ID=16` (required nonzero for `:input`/`:text-field`), `:fit` `AM-PROP-IMAGE-FIT=18`, `:anim-ms` `AM-PROP-ANIM-DURATION-MS=27`, `:anim-curve` `AM-PROP-ANIM-CURVE=28`.
- **String props**: `:text` `AM-PROP-TEXT=100`, `:placeholder` `AM-PROP-PLACEHOLDER=101`, `:asset` `AM-PROP-ASSET-ID=102`, `:label` `AM-PROP-A11Y-LABEL=103`, `:role` `AM-PROP-A11Y-ROLE=104`, `:test-id` `AM-PROP-TEST-ID=105`, `:native-kind` `AM-PROP-NATIVE-KIND=108`, `:native-config` `AM-PROP-NATIVE-CONFIG=109`.
- **Events**: `:on-tap` `AM-EV-TAP=2`, `:on-long-press` `AM-EV-LONG-PRESS=3`, `:on-change` `AM-EV-TEXT-CHANGE=4`, `:on-toggle` `AM-EV-TOGGLE=5`, `:on-scroll` `AM-EV-SCROLL=6`, `:on-swipe` `AM-EV-SWIPE=11`, `:on-refresh` `AM-EV-REFRESH=12`, `:on-pinch` `AM-EV-PINCH=15`, `:on-pan` `AM-EV-PAN=16`, `:on-double-tap` `AM-EV-DOUBLE-TAP=17`, `:on-native` `AM-EV-NATIVE-EVENT=18`.
- **Control forms**: `:if`, `:let`, `:let*`, and `:when`. In child lists `:when` splices (`(append (if cond (list child) nil) rest)`), so false omits the child entirely (no empty node, no `:gap` shift, never `ui/v-spacer`, which adds `flex-grow=1`); as a root it emits `(ui/v-box 0 (ui/style-with-flex (ui/style-with-size (ui/default-style) 0 0) 0 0 0) nil)`.
- **Presentation**: `AM-PRES-NAV=1`, `AM-PRES-SHEET=2`, `AM-PRES-ALERT=3`; the root screen sits outside `present-stack` in `ViewTree`.

### 2.2 Authenticated Model Sync Protocol, `SyncBroker`, and Offline Outbox (`lib/mvc/{sync,sync_broker}.aln`)

#### A. Separation From HTML `mvc-op`, Uniform Visibility, Authorization & Dedicated `SyncBroker`

- **Zero edits to `lib/mvc/stream.aln`**: `StreamBroker` keeps serving HTML patches (`event: mvc-op`, `{ch,seq,gen,a,t,h}`, snapshot `{snap_seq,html}`). Sync watermarks use key `"v1/sync/" + channel`; its `/` is rejected by HTML `stream-channel-valid-p` (`^[a-z0-9:_-]{1,64}$`), so the namespaces never collide.
- **Uniform channel visibility**: every authorized subscriber of a `mvc-delta-v1` channel is entitled to every record and `:expose t` field on it; private data MUST use principal-scoped channels (`user:<uid>`). Deltas NEVER carry non-`:expose` fields; `actor-id` is `0` when the channel hides actors.
- **`SyncBroker`** (serialized actor): per channel `(broker-gen, broker-seq, 256-delta ring, subscribers)`; single-use **`SyncAttachGrant(id, uid, auth-epoch, principal-key, channel, after-gen, after-seq, auth-exp-unix, grant-exp-unix)`**, `principal-key` = cookie `sid` (session) or `"jwt:" + jti` (Bearer).
  - Attach (`GET /api/v1/sync/stream?grant=...&channel=...`) requires the live credential (cookie `sid`/`uid`/`epoch` or JWT `uid`/`exp`/`jti`) to match `(uid, auth-epoch, principal-key)` and `now-unix < auth-exp-unix`. Every keepalive tick (`15 s`) and before each delta, subscribers with `now-unix >= sub.auth-exp-unix` get `event: mvc-revoked-v1` and are dropped.
  - Attach + replay of `(after-gen, after-seq)` is ONE mailbox turn (no gap before live registration). If `after-gen != broker-gen` (e.g. client `(gen=1, seq=100)` vs `(gen=2, seq=3)`): emit `event: mvc-resync-v1` with `(broker-gen, broker-seq)`, `gap-pending = t` (old-generation seqs are never "ahead"). Otherwise:
    - **Case A (`after-seq == broker-seq`)**: register (`last-sent-seq = after-seq`, `gap-pending = nil`); deliver `broker-seq + 1, ...` in order.
    - **Case B (`after-seq > broker-seq`, snapshot raced ahead)**: register (`last-sent-seq = after-seq`, `gap-pending = nil`); skip ops `<= after-seq`, deliver `> after-seq`; a watermark jump past `after-seq + 1` emits `mvc-resync-v1(broker-gen, broker-seq)`, `gap-pending = t`.
    - **Case C (`after-seq < broker-seq`, ring covers all of `[after-seq + 1 .. broker-seq]`)**: replay those ops AND register (`last-sent-seq = broker-seq`, `gap-pending = nil`) in one step.
    - **Case D (exact complement of Case C)**: emit `mvc-resync-v1(broker-gen, broker-seq)`, `gap-pending = t`; no deltas until resync.
  - `sync-broker-sweep-watermark(broker, channel, db-gen, db-watermark)` compares `db-gen` FIRST: `db-gen < broker-gen` fails closed (no-op + error/log, never rolling back `broker-gen`); `db-gen > broker-gen` re-anchors `(broker-gen = db-gen, broker-seq = db-watermark)`, clears the ring, emits `mvc-resync-v1(db-gen, db-watermark)`.
  - Same sweep, `db-gen == broker-gen && db-watermark > broker-seq` clears the ring, sets `broker-seq = db-watermark`, emits the same; a client attaching with `after-gen > broker-gen` gets `mvc-resync-v1`, keeps `after-gen` (monotonic max), and converges after the sweep.
  - `sync-broker-revoke(broker, uid, min-epoch, principal-key)` fences in-flight attaches and disconnects subscribers before replying. `GET /api/v1/sync/snapshot` rechecks authorization and revocation **after** the `min_gen`/`min_seq` wait and **before** returning bytes (as `app.aln:437-459`).
- **Endpoints and exact JSON envelopes** (`web.sse` framing; wire `gen` = `SyncDelta.db-gen`, snapshot/receipt `db_gen` = `SyncCursor.db-gen`):
  1. `POST /api/v1/sync/grant` (session+CSRF or Bearer JWT): `{"channel":"...","after_gen":G,"after_seq":N}` -> `{"grant":"<b64url>","channel":"...","expires_at":T}`.
  2. `GET /api/v1/sync/stream?grant=...&channel=...`: delta `event: mvc-delta-v1`, `id: <gen>-<seq>`, `data: {"channel":"...","gen":G,"seq":N,"model":"...","op":"put|delete|set-state","pk":K,"actor":A,"payload":{...}}`; resync `event: mvc-resync-v1`, `data: {"channel":"...","min_gen":G,"min_seq":N}`; revoked `event: mvc-revoked-v1`, `data: {"reason":"revoked|expired"}`; keepalive `: keepalive`.
  3. `GET /api/v1/sync/snapshot?channel=...&min_gen=...&min_seq=...`: rechecks auth + `stream-authz` after the wait; returns `{"channel":"...","db_gen":G,"snap_seq":N,"schema_ver":1,"records":{...}}` with ONLY `:expose t` fields.
  4. `POST /api/v1/sync/mutations` (session+CSRF+Origin or Bearer JWT): `{"idem_key":"^[A-Za-z0-9._-]{8,64}$","model":"...","op":"put|delete|set-state","pk":K,"expected_ver":V,"payload":{...}}`. The server derives `actor-id` from `ctx-user-id`, computes `body-hash = (sha256 canonical-request-tuple)` over `(model, op, pk, expected_ver, canonical-payload-json)`.
     - Everything runs **inside ONE `MvcRepo` write transaction (`disk-db-exec-txn-checked`)**:
     - First reload `AuthUser` (`role`, `epoch`, non-revoked `principal-key`) and row ownership and run **`can-mutate?(live-user, model, op, pk, live-row)`**, so demotion/revocation/ownership transfer blocks writes AND cached receipts.
     - Then look up `(actor-id, idem-key)` in the ledger (`tbl 14`, kept `>= 7 days` by server clock): same `body-hash` -> cached `200 OK` `{"status":"ok","idem_key":"...","pk":K,"row_ver":V1,"db_gen":G,"seq":N}`; different -> `409 Conflict` `{"error":"idempotency_conflict"}`.
     - Ledger miss -> strong params + `Changeset`, FK/uniqueness/`row-ver == expected_ver` CAS (`409` CAS conflict, `422` validation), commit row + ledger + watermark `"v1/sync/" + channel`, `200 OK`.
     - Beyond the `7-day` window, safety rests on `row-ver` CAS and idempotent `set-state`; client timestamps are never trusted.

#### B. Authoritative Set-State `SyncDelta` & Wire Validation (`lib/mvc/sync.aln`)

```lisp
;; SYNC-MAX-SEQ = 4503599627370495 (2^52 - 1)
(struct SyncDelta
  (channel str)       ;; ^[a-z0-9:_-]{1,64}$
  (seq i64)           ;; 1 .. SYNC-MAX-SEQ
  (db-gen i64)        ;; 1 .. SYNC-MAX-SEQ
  (model str)         ;; ^[a-z][a-z0-9_-]{0,31}$
  (op sym)            ;; 'put | 'delete | 'set-state  (authoritative, replay-idempotent; NEVER 'toggle)
  (pk i64)            ;; 0 .. SYNC-MAX-SEQ
  (actor-id i64)      ;; 0 .. SYNC-MAX-SEQ
  (payload-json str)) ;; compacted single-line JSON object, <= 65,536 B, depth <= 16, zero raw/escaped NUL
```

- `sync-delta-make` / `sync-parse-sse-frame`: SSE frame `<= 73,728 B` (72 KiB); depth pre-scan `<= 16` BEFORE `json/parse-unique`; reject raw `0x00` and `\u0000`; single-line JSON (no unescaped `\r`/`\n`); strict integers `0..4503599627370495` (no floats/strings); `id: <gen>-<seq>` must equal JSON `gen`/`seq` (else `SyncWireInvalid`); reject duplicate `event:`/`id:` or trailing garbage. `sync-parse-legacy-touch-op` stays separate from `mvc-delta-v1`.

#### C. Three-State Generation-Qualified Client Cursor & Lossless Snapshot-to-Stream Handoff (Planned Lean M8)

```lisp
(data SyncState
  (SyncLive)
  (SyncNeedsResync (target-gen i64) (min-seq i64))
  (SyncRevoked))

(struct SyncCursor
  (channel str)
  (last-seq i64)      ;; 0 .. SYNC-MAX-SEQ
  (db-gen i64)        ;; 0 .. SYNC-MAX-SEQ
  (state SyncState))
```

- **Init**: `sync-cursor-unhydrated(channel)` = `(last-seq = 0, db-gen = 0, state = SyncNeedsResync(0, 0))`; `sync-cursor-init(channel, snap-gen, snap-seq)` = `(last-seq = snap-seq, db-gen = snap-gen, state = SyncLive)` with `1 <= snap-gen <= SYNC-MAX-SEQ`, `0 <= snap-seq <= SYNC-MAX-SEQ`.
- **`sync-cursor-advance`** (`apply = nil` unless stated):
  - `SyncWireKeepalive`: unchanged. `SyncWireRevoked`: -> `SyncRevoked`.
  - `SyncWireInvalid`: from `SyncLive` -> `SyncNeedsResync(cur.db-gen, cur.last-seq)` (NEVER `last-seq + 1`, so an idle tail recovers without overflow at `SYNC-MAX-SEQ`); otherwise unchanged.
  - `SyncWireResync(ch, min-gen, min-seq)` (matching channel): `SyncRevoked` stays; from `SyncLive` with base `(cur.db-gen, cur.last-seq)` ALWAYS -> `SyncNeedsResync(req-gen, req-seq)` where `min-gen > base-gen -> (min-gen, min-seq)`, `== -> (base-gen, max(base-seq, min-seq))`, `< -> (base-gen, base-seq)`; from `SyncNeedsResync(tg, ts)` raise `(tg, ts)` by the same lexicographic max.
  - `SyncWireDelta(d)` (matching channel): ignored in `SyncRevoked`/`SyncNeedsResync`. In `SyncLive`: `d.db-gen < cur.db-gen` -> `SyncNeedsResync(cur.db-gen, cur.last-seq)`; `d.db-gen > cur.db-gen` -> `SyncNeedsResync(d.db-gen, d.seq)`; equal gen: `d.seq <= cur.last-seq` duplicate drop; `cur.last-seq < SYNC-MAX-SEQ && d.seq == cur.last-seq + 1` -> `last-seq = d.seq`, **`apply = t`**; else `SyncNeedsResync(cur.db-gen, d.seq)`.
- **Lossless handoff**: on `SyncNeedsResync(tg, ts)` or boot, close any stale stream, fetch `GET /api/v1/sync/snapshot?channel=...&min_gen=tg&min_seq=ts`, install `(db_gen, snap_seq, records)` via `sync-cursor-apply-snapshot(cur, channel, db_gen, snap_seq)` (-> `SyncLive`), **THEN** `POST /api/v1/sync/grant` with `(after_gen = db_gen, after_seq = snap_seq)` and open the stream; commits `snap_seq + 1 .. broker_seq` landing meanwhile replay from the ring (Case C).
- **`sync-cursor-apply-snapshot(cur, snap-channel, db-gen, snap-seq)`**: rejects if `cur.state == SyncRevoked`, `snap-channel != cur.channel`, `db-gen < 1`, `db-gen > SYNC-MAX-SEQ`, `snap-seq < 0`, or `snap-seq > SYNC-MAX-SEQ`.
  - With `(tg, ts) = (match cur.state ((SyncNeedsResync g s) (cons g s)) (_ (cons cur.db-gen cur.last-seq)))` and `req-gen = max(cur.db-gen, tg)`: requires `db-gen >= req-gen`; if `db-gen == req-gen`, requires `snap-seq >= (if (= db-gen cur.db-gen) (max cur.last-seq ts) ts)`; if `db-gen > req-gen`, any `snap-seq >= 0`.
  - Atomically **replaces the whole `cur.channel` partition** (evicting server-deleted rows) -> `(SyncLive, last-seq = snap-seq, db-gen = db-gen)`.
- **`sync-cursor-reauthorize(cur, snap-channel, db-gen, snap-seq)`**: ONLY from `SyncRevoked` after fresh auth + snapshot; checks `snap-channel == cur.channel`, `1 <= db-gen <= SYNC-MAX-SEQ`, `0 <= snap-seq <= SYNC-MAX-SEQ`, `db-gen >= cur.db-gen`, and `snap-seq >= cur.last-seq` when `db-gen == cur.db-gen`; replaces the partition -> `SyncLive`.
- **`SyncOutbox`**: `PendingMutation(principal-id i64, client-session-gen i64, idem-key str, body-hash str, model str, op sym, pk i64, expected-ver i64, payload-json str, created-at i64)` persists **`expected-ver`** so retries resend the original CAS precondition matching `body-hash`.
- **Outbox budgets**: Desktop/Mobile `SYNC-OUTBOX-MAX-COUNT = 256`, `SYNC-OUTBOX-MAX-BYTES = 262,144` (256 KiB); AlienOS (sharing one `65,536 B` `FileCap` snapshot) `OS-OUTBOX-MAX-COUNT = 16`, `OS-OUTBOX-MAX-BYTES = 8,192` (8 KiB) plus `encoded_snapshot_bytes <= 65,536` checked BEFORE commit.
- **`client-session-gen` fencing**: a strictly monotonic local `i64`; EVERY sync callback (snapshot, mutation, grant, stream-open completions, queued SSE frames) captures it at issue time and MUST check `captured-gen == live-client-session-gen` BEFORE applying data or acting on a revocation/`401`/`403`.
- On a current-generation `SyncRevoked` event, logout, principal switch, or session/token expiry/revocation error (`401`, or `403` with `{"error":"revoked"}` / `{"error":"expired"}` on grant/stream/snapshot/mutation), one atomic transition: (1) increment `client-session-gen`, (2) purge `SyncOutbox`, (3) **clear/lock cached rows of principal-scoped channels**, (4) cursor -> **`SyncRevoked`** (resume only via `sync-cursor-reauthorize`).
- **Permanent 4xx quarantine**: a current-generation `400`/`409`/`410`/`422` or resource-level `403` (`{"error":"forbidden"}`) moves ONLY that entry from `pending` to a bounded `rejected` list (`<= 32`) shown to the app (no head-of-line blocking).

### 2.3 Universal `DisplayList` Presenter (`lib/mvc/display.aln`)

Bridges `touch.ui/VNode` onto **unmodified `lib/browser/paint.aln`** with frozen `touch.proto_ids` constants:

1. **Admission and layout**: `ui/make-view-tree(root, nil)` -> `touch.layout/view-admit-err(p/AM-PROFILE-UI-V1, vt)`, depth `<= 126` (root clip `1` + nested `DPushClip` never exceed `paint.aln`'s `128` clip cap) -> `touch.layout/layout-admitted-tree(root, w-q4, h-q4, ui-ctx)` with `layoutctx-profile = AM-PROFILE-UI-V1`.
   - Child offsets use `ScrollViewState.effective-scroll-y-q4` (`ScrollViewInfo.restore-scroll-y-q4` on reset); `LazyList` rows use `ListWindowInfo.window-origin-y-q4` minus `ListScrollState.effective-scroll-y-q4`.
2. **Mapping**: `AM-PROP-BG-RGBA` (1) -> `DFillRoundedRect` if `AM-PROP-RADIUS-Q4` (5) `> 0` else `DFillRect`, masked `(fxand c 4294967295)`; `AM-PROP-FG-RGBA` (2), `AM-PROP-FONT-SIZE-Q4` (3), `AM-PROP-TEXT` (100) / `AM-PROP-PLACEHOLDER` (101) -> `DDrawText`; `AM-PROP-BORDER-W-Q4` (6) + `AM-PROP-BORDER-RGBA` (7) -> `DStrokeRect`; `AM-PROP-CLIP` (12) != 0 or `AM-VIEW-SCROLL-VIEW` / `AM-VIEW-LAZY-LIST` -> balanced `DPushClip(rect)` ... `DPopClip`.
   - v1 images/fonts: `paint/compositor-paint-rgba` passes an empty bitmap map `(map)` and draws a styled rect for `DDrawText` when `font == nil`, so `AM-VIEW-IMAGE` / `AM-VIEW-NATIVE` render as deterministic placeholder cards (`DFillRoundedRect` + `DStrokeRect` + `DDrawText` label) and glyphs need an explicit `(? ttf/TtfFont)`.
   - **`HIT-ACTION` (`0`) for EVERY `DHitRegion`**: each interactive node gets a unique monotonic `frame-node-id` (`1..N`) and `hit-idx` (`0..K-1`) into `DisplayFrame.hit-bindings = [(frame-node-id, vnode-key, ev-kind, handler-id)]`; `compositor-validate-display-list` checks `0 <= hit-idx <= K - 1`.
   - `mvc-display-hit-test(dframe, x-px, y-px)`: `0 <= x-px < w-px && 0 <= y-px < h-px`, checked `x-q4 = x-px * 16`, `y-q4 = y-px * 16`, `paint/compositor-hit-test(validated-frame, x-q4, y-q4)`, `0 <= hit-idx < len(hit-bindings)`, returns `(? DisplayHitBinding)` tagged with `dframe.frame-seq`.
   - Subset: Q4 Flexbox, ScrollView, LazyList, backgrounds, rounded borders, clips, text, toggles, placeholders, hit regions. Affine transforms (`SCALE`/`ROTATE`/`TRANSLATE`), sibling `z-index` reordering, and spring animations stay native to `AMBP v1` hosts.
3. **`mvc-display-frame-fingerprint`**: `sha256` over canonical serialized commands (full `DDrawText` strings, rects, colors, viewport, font digest); `compositor-tile-hashes` is advisory only. Even on a match (skipping rasterization) the host MUST swap in the new `(frame-seq, hit-bindings)`.
4. **`CompactDisplayFrame`**: `(ver=1, frame-seq, w-px, h-px, bg-rgba, max-hit-idx, cmds)`, `<= 48` commands, `<= 3,900 B` (else `Err("ERR_FRAME_TOO_LARGE")`); carries `max-hit-idx` (`0..47`) and `DHitRegion(..., HIT-ACTION, hit-idx)`, NEVER app `hit-bindings`. `mvc-display-decode-frame(bytes, trusted-limits, trusted-max-w, trusted-max-h)`:
   1. Rejects payload `> 3,900 B`, wrong `ver`, `len(cmds) > 48`.
   2. Requires `1 <= w-px <= trusted-max-w`, `1 <= h-px <= trusted-max-h`, `w-px * h-px <= max_viewport_pixels`.
   3. Rejects `w < 0`, `h < 0`, `rad < 0`, `bw < 0`, coords outside `[-2^29, 2^29 - 1]`, `DDrawText` `> 128 B` or total text `> 1,024 B`, and `DDrawBitmap`.
   4. Rejects `hit-kind != HIT-ACTION (0)`; enforces `0 <= max-hit-idx <= 47`, `0 <= tid <= max-hit-idx` BEFORE `compositor-validate-display-list` with `max-action-id = max-hit-idx`.
   - AlienPic on AlienOS (e.g. 360x640) renders a viewport window (header + 3 cards, ~28-36 commands, ~1.8-2.6 KiB) with page/scroll controls over all 24 seeded photos.

### 2.4 AlienOS Capability-Isolated MVC Adapter (`lib/mvc/os.aln`)

Over unmodified `os` + `os.ref` + `os.ref_life`:

1. **Disjoint `os-run`**: `app` and `compositor` NEVER share a launch map.
   - `os-mvc-run-app` launches ONLY role `"app"` (`/app` `DirCap` `rights = 3`, send-only `o2` `TxCap` `dst = "compositor"`, `ClockCap`, `ConsoleCap`); `(os-switch-role "compositor")` fails with `ERR_ARG: unknown role` (`lib/os.aln:496`). Returns `RunOut` (`runout-kst` = `kst1`).
   - `os-mvc-run-compositor` runs a **separate `os-run`** on `kst1` with ONLY role `"compositor"` (`o2` recv-only `RxCap`, `ConsoleCap`, ZERO VFS caps): `os-recv` -> `os-read-frame` -> `os-release-frame` -> payload via `RunOut`; the trusted host runs `mvc-display-decode-frame` -> `compositor-validate-display-list` -> `compositor-paint-rgba`, yielding `(ValidatedFrame, Canvas, RunOut)`.
   - Disclosures: `os-recv` returns only `FrameCap`; `(owner-dom = "app", owner-gen)` (with `frame-seq` as `nav-token`) rests on **manifest channel exclusivity** (ONLY `app` holds `S` on `o2`), not sender attestation. `os-run` fuel counts Tier-1 requests, so `os.ref` enforces **authority, capability attenuation, VFS confinement, and linear IPC ownership**; preemption needs Layer-1 MMU domains or Wasm Web Workers (`docs/designs/web/alien-browser-design.md` Section 1.2).
   - Between turns `os-mvc-step` calls `os.ref_life/ref-drain` (`lib/os/ref_life.aln:167-168`) to clear the 64-entry `effects` queue; each `os-run` starts a fresh 1,024-entry SDK run log.
2. **Two-phase turn (`os-mvc-step`)**: `compositor` holds ONLY `(committed-frame-seq, ValidatedFrame)`. A click `(x-px, y-px)` -> `paint/compositor-hit-test(committed-frame, x-px * 16, y-px * 16)` -> **`(committed-frame-seq, hit-idx)`** (`hitentry-target-idx`) as launch args to the next `os-mvc-run-app`.
   - `app` loads its persisted `(last-frame-seq, hit-bindings)` from `/app/`, requires **`click-frame-seq == last-frame-seq` AND `0 <= hit-idx < len(hit-bindings)`** (never trusting `max-hit-idx`), resolves `(vnode-key, ev-kind, handler-id)`, saves state plus `(frame-seq', hit-bindings')` atomically via `FileCap` CAS, and sends the new frame via `os-send-move`.
   - If the CAS write succeeds but `os-send-move` or compositor decode/validate/paint fails, the host keeps the previous committed frame on screen and sets `needs-repaint = t`; the next turn re-renders from `/app/` state.
3. **`os-mvc-manifest` (verified against `lib/os/sys.aln:30-45`)**: rights `R=1`, `W=2`, `X=4`, `S=8`, `V=16`, `G=32`, `K=64` (Revoke), `I=128` (no `C` bit; `create-at` requires `W`).
   - Domains (`<= 64`): `kernel` (`microkernel`), `init` (`supervisor`, sup=`kernel`), `app` (`untrusted`, sup=`init`), `compositor` (`service`, sup=`init`). Objects (`<= 64`): `o1` (`vfs`), `o2` (`ipc-chan`, `allowed_dst = ["compositor"]`), `o3` (`clock`), `o4` (`sysinfo`).
   - Top level: `immutable_prefixes = ["/etc"]`, `quota_file = 65536`, `quota_total = 4194304`, `max_files = 256`.
   - Caps: `app` on `o1` `prefix = "/app"`, **`rights = 3` (`R|W`, ZERO `G`, ZERO `K`)** (only the isolation-proof fixture grants `rights = 35` `R|W|G`, to test `os-attenuate-ro`); `app` on `o2` `rights = 8` (`S`), grant `dst = "compositor"`; `compositor` on `o2` `rights = 16` (`V`), no `o1`.
4. **Persistence**: `os-mvc-save-state` validates filename `[a-z0-9._-]{1,48}` and **whole snapshot `<= 65,536 B`**, opens/creates `FileCap` via `DirCap`, `os-write(file-cap, bytes)` returns the CAS-updated `FileCap` (`lib/os.aln:320`), surfacing `ERR_CAS`, `ERR_QUOTA`, `ERR_RIGHTS`, `ERR_PATH`, `ERR_RO`.
   - `os-mvc-submit-frame` handles `ERR_SIZE`, `ERR_DST`, `ERR_LIMIT` and calls `os-release-frame` on send failure. Reference `os.vfs` lives in kernel state; host disk persistence uses `os.host/os-host-run` or `mvc.desktop`.

### 2.5 Native Desktop Adapter (`lib/mvc/desktop.aln` & `lib/touch/desktop_host.aln`)

1. **`lib/mvc/desktop.aln`** holds **ONE authoritative `stg/DiskDb` root** (no unsynced `DbEngine`).
   - Constants `DESKTOP-DB-MAX-ROWS = 1000000`, `DESKTOP-DB-CKPT-THRESH = 4194304` (4 MiB). `desktop-open-or-create(dir, mode, db-uuid)` (`lib/db/storage.aln:482`, `!fs !fs-ro !try`) inspects `dir` via checked `sys-readdir` (any error fails closed):
     1. Manifest present: **`(stg/disk-db-open-mode dir max-rows ckpt-thresh mode)`** with explicit `DurabilityMode` (`DurableTier2Sync`, `DurableWalBuffered`, test-only `DurableMemory`), failing closed on corruption/lock/IO errors.
     2. ONLY if the listing proves **zero non-dot entries**: **`(stg/disk-db-create dir db-uuid mode max-rows ckpt-thresh)`** with the same `mode` (`db-uuid` from `sys-random-bytes`, or a fixed test UUID); if a racing creator wins, retry `disk-db-open-mode` once.
     3. A non-empty dir without a manifest fails closed; never re-initialize.
   - App writes (tables `10..14`) and sync metadata (`cursor`, `outbox` in reserved table **`65500`**, disjoint from user tables `10..65499`) commit in **one `stg/disk-db-exec-txn-checked`**, ALWAYS adopting the replacement handle on BOTH `DiskTxnOk(ddb1, val)` and `DiskTxnErr(ddb1, err)` (`lib/db/storage.aln:45-48, 662-667`), checking `(stg/diskdb-fenced-p ddb1)`, and treating a fenced write as `RepoErrFenced` (uncertain; MUST NOT blind-retry), distinct from a domain rejection.
   - `desktop-close`: `(stg/disk-db-checkpoint ddb)`; on `Ok(ddb1)` record `fenced = (stg/diskdb-fenced-p ddb1)`, always `closed = (stg/disk-db-close ddb1)`, fail if `fenced` or `(not closed)`; on `Err(e)` always `closed = (stg/disk-db-close ddb)` (no leaked `lock-fd`/`wal-fd`) and return `Err(e)` (noting close failure).
   - `desktop-render` lays out via `mvc.display`, skips rasterization on an unchanged `mvc-display-frame-fingerprint`, and **always swaps in `(frame-seq, hit-bindings)`**.
2. **`lib/touch/desktop_host.aln` (`touch.desktop_host`)**: pure-Alien host for `touch.app` + `touch.codec` (`AM_PROFILE_UI_V1 = 2`, distinct from `mvc.display`), 4-phase protocol per `docs/designs/touch/alien-ui-design.md` Section 4.2:
   - **Init**: `am_app_init_with_config_profile(AM_PROFILE_UI_V1, host_policy_mask, slab, slab_bytes, &cfg)` (`am_runtime.h`), pre-reserving the `AMEF` staging buffer (`AM_AMEF_MAX`) so post-commit staging cannot OOM.
   - **Turn & Measure**: encode `AMEV` bound to `am_app_committed_view_epoch` and committed node IDs -> `am_app_step`; on `AM_STATUS_MEASURE_PENDING` decode `AMMQ` -> `measure_text` -> encode `AMMR` -> `am_app_provide_measures` (`am_aot_rt.h`).
   - **Phase 1 (shadow-validate BEFORE commit)**: `AMBP` header/profile, `am_profile_prop_i32_admitted(AM_PROFILE_UI_V1, ...)` / `am_profile_prop_str_admitted(AM_PROFILE_UI_V1, ...)` (`am_protocol.h`), every op simulated on a shadow node table (`AM_VIEW_NATIVE` leafness, acyclicity, valid parent/child IDs, bounds); on failure `am_app_abort(app, token, AM_ABORT_VALIDATION)` + bounded `am_app_emit_recovery_reset` (max 2 attempts -> `FAULTED`).
   - **Phase 2**: `rc = am_app_commit(app, token)`. `rc < 0`: if `am_app_guard_turn` / host state proves the turn uncommitted (`PATCH`), `am_app_abort(app, token, AM_ABORT_HOST_RESET)` + bounded recovery (max 2 -> `FAULTED`), else terminal `FAULTED`. `rc == AM_OK`: `am_app_read_effects` into the pre-reserved FIFO, `am_app_ack_effects` (retry + probe via `am_app_read_effects` on non-OK; unproven intake discards the FIFO undispatched -> `FAULTED`, NEVER `am_app_abort` post-commit).
   - **Phase 3 (Publish)**: hold the input quarantine gate **BEFORE** swapping in the shadow tree and through `present_frame` (`present-frame`); release only after `present_frame` returns cleanly. On presentation failure keep input quarantined, do NOT `am_app_abort` (token consumed), keep the ACKed FIFO without re-running `update`, and run `am_app_emit_recovery_reset` (max 2 -> `FAULTED`, discarding the FIFO). Recovery turns emit zero effects and MUST NOT overwrite the preserved FIFO.
   - **Phase 4 (Effects)**: ONLY after the **first** successful (or recovery) Phase 3, dispatch the FIFO **at most once** in order to `handle_effect` (Alien `handle-effect`; errors surfaced without corrupting committed state).
   - Single-turn reentrancy quarantine; headless RGBA/PPM fixture `tests/touch/test_desktop_host.aln` (`--strict-types`, `-O1` and `-O2`), distinct from a future Cocoa/Wayland/Win32 backend.

## 3. Planned Multi-Platform Flagship Sample: Universal AlienPic (`examples/alienpic/mvc/`)

One pure schema and one checked AlienDB store shared across all four targets (`examples/alienpic/alienpic.aln`, `examples/alienpic/assets/*`, `examples/alienpic/playground/*` untouched):

- **`examples/alienpic/mvc/schema.aln`** (`--caps none`; Native, Web, AOT AlienTouch, Wasm32, Desktop, AlienOS): `defschema` (`Photo` tbl `10`, `Comment` tbl `11`, `LikeRecord` tbl `12`, `FollowRecord` tbl `13`, idempotency ledger `IdemEntry` tbl `14`, disjoint from Desktop sync table `65500`), `Changeset` validators, strong params, `:expose` codecs, `UniversalRoute` table, `SyncDelta` codecs, `defui-view` screens (Feed, Photo Detail + Comments, Creator Profile; 6 worlds, 12 creators).
- **`examples/alienpic/mvc/store.aln`** (`--caps none`): single checked layer over `db.store`: migration (`tbl 10..14`, startup table-ID collision check), seeded 24-photo catalog (read-only refs to `examples/alienpic/assets/photos/photo_0..23.jpg` and `examples/alienpic/assets/avatars/avatar_0..11.jpg` so AlienOS `65,536 B` snapshots fit).
  - One write path enforcing auth + `Changeset` + FK + unique `(photo-id, user-id)` / `(creator-id, follower-id)` + `row-ver` CAS + atomic `(actor-id, idem-key, body-hash)` dedup, idempotent `ap-apply-sync-delta!` (`'put | 'delete | 'set-state`), versioned snapshot/hydrate (`schema_ver = 1`, replacing the channel partition).
- **`examples/alienpic/mvc/web_app.aln`** (`--acr`): `mvc.app` + `DiskDb` `MvcRepo` + `SyncBroker`; `defview` SSR + CSRF forms + the four `/api/v1/sync/*` endpoints (Section 2.2) + `--self-test`.
- **`examples/alienpic/mvc/touch_app.aln`** (`--caps none`, AOT/Wasm): imports `schema.aln` + `store.aln`, renders `defui-view` -> `AM_PROFILE_UI_V1` `VNode`/`LayoutNode`, syncs via `SyncCursor`, checks `alien-mvc gen touch-schema` `.ambc` projection compatibility.
- **`examples/alienpic/mvc/desktop_app.aln`** (`!fs !fs-ro !io !try`): one `DiskDb` (tbl `10..14` + sync tbl `65500`, 4-arg `disk-db-open-mode` / `disk-db-create` + `disk-db-exec-txn-checked`) + `mvc.desktop` (RGBA/PNG, hit-testing, checkpoint/close/reopen, `SyncDelta` sync).
- **`examples/alienpic/mvc/alienos_app.aln`** (`--caps none`): `mvc.os` with `app` (`rights = 3`) + `compositor` (`V` only); persists catalog + `(last-frame-seq, hit-bindings)` + `<= 8 KiB` outbox (`<= 65,536 B` total) via `FileCap` CAS at `/app/alienpic.json`; sends `CompactDisplayFrame` (`<= 48` cmds, `<= 3,900 B`) via `os-send-move`; proves `ERR_ARG` / `ERR_PATH` / `ERR_RIGHTS` / `ERR_MOVED` isolation.

## 4. Security Architecture, Threat Model, and Acceptance Gates

- **AlienOS escalation, malicious frames**: disjoint `os-run` (no `os-switch-role`), least-privilege caps, `mvc-display-decode-frame` before validation, `(frame-seq, hit-idx)`-only click handoff (Section 2.4); SDK authority is distinct from hardware preemption.
- **Forged / replayed / cross-user / expired / revoked sync**: uniform visibility, in-transaction `can-mutate?` before writes and cached receipts, server-derived `actor-id`, `(actor-id, idem-key, body-hash)` dedup, generation-qualified grants with live credential match, Cases A-D, expiry disconnect, generation-first sweep, `client-session-gen` purge, snapshot-then-grant handoff (Section 2.2).
- **Mobile capability confusion**: `mvc-caps->touch-mask` (Section 2.1). **Path traversal / double-decode / bearer bypass**: `universal-web-preflight-path`, session/bearer overlap rejection, raw `%` rejection off-Web, `app://<expected-app>`, `[0, 2^52 - 1]` bounds (Section 2.1).
- **Write invariant drift and XSS**: one checked mutation path; Web escapes via `SafeHtmlBuilder`; Mobile/Desktop/AlienOS render text literally. **Clip escape / stale hits**: Section 2.3. **Crypto**: zero hand-rolled crypto (Section 1.3).

### Acceptance Gates (All Required Before Merging Implementation)

1. **`tests/mvc/mvc_universal_alienpic_test.aln` (in `make test-mvc`)**, unit + adversarial:
   - `universal.aln`: capability monotonicity, `mvc-caps->touch-mask` read-only separation, `%252e%252e` and `/%61pi` rejection, `expected-app` mismatch, accept `2^52 - 1` / reject `2^52` (incl. Web `universal-parse-id`), `BearerScopeTable` overlap, `defui-view` `:field-id`, false-`:when` zero-gap layout, unknown/duplicate attrs.
   - `sync.aln` + `sync_broker.aln`: `mvc-delta-v1` round-trip, attach `(gen=1,seq=100)` vs `(gen=2,seq=3)`, Cases A-D, Bearer `"jwt:" + jti` grant, expiry disconnect, generation-first sweep + `db-gen < broker-gen` fail-closed, in-transaction `can-mutate?` before cached receipt.
   - `sync.aln` wire/cursor/outbox: `id`/`seq`/`gen` mismatch, duplicate JSON keys, depth `> 16`, `\u0000`, gap/gen-change/corrupt-tail/revoked states, stale same-gen and new-gen snapshot rejection, `expected_ver` in `PendingMutation`, 256 KiB vs 8 KiB outbox caps, `client-session-gen` fencing, `401`/`403` (`revoked`/`expired`) purge vs `403` (`forbidden`) quarantine + partition lock.
   - `display.aln`: exact `proto_ids` mapping, scroll-offset hit-testing, `HIT-ACTION` bounds, untrusted viewport/geometry/non-`HIT-ACTION` refusal, depth `> 126` refusal, fingerprint change on same-length text edit, handler-only hit refresh, valid PNG, `CompactDisplayFrame` encode/decode/oversize.
   - `os.aln`: `ERR_ARG` switch-role denial, `ERR_PATH`, `ERR_RIGHTS`, `ERR_MOVED`, `ERR_CAS`, `ref-drain`, real compositor decode+validate+paint+release, 2-phase click round-trip, state-committed/frame-failed repaint.
   - `desktop.aln`: 4-arg `disk-db-open-mode`, empty-dir-only `disk-db-create`, partial-dir fail-closed, both-branch handle adoption, table `65500` atomic commit, fenced-handle/close-failure.
   - **4-platform E2E**: comment + like on `web_app.aln` emits `mvc-delta-v1` via `SyncBroker`, applied via `SyncCursor` in `touch_app.aln`, `desktop_app.aln`, `alienos_app.aln`; identical rows, idempotent `set-state` crash-replay, rejected XSS/invalid/unauthorized/duplicate-key/idempotency-conflict writes, verified Web HTML, Mobile `LayoutNode`, Desktop RGBA/PNG (pixel diff on like count change), AlienOS compositor canvas.
2. **Desktop host**: `--strict-types` `-O1`/`-O2` parity and `alien-run` on `tests/touch/test_desktop_host.aln` (over `lib/touch/desktop_host.aln`).
   - Real `AM_PROFILE_UI_V1` loops (`app-step`, `cb.measure-text` / `AMMQ`/`AMMR`, shadow validate/`app-abort`/`app-emit-recovery-reset`, capability gating + `app-commit`/`app-read-effects`/`app-ack-effects`, commit-error injection for uncommitted `PATCH_PENDING` and uncertain states, Phase-3 failure recovery checking pre-swap input gating, FIFO non-overwrite, single dispatch, no input on unpublished frames) -> RGBA/PPM pixel goldens.
3. **Wasm32 and Pure Profile**: `lib/mvc/{universal,sync}.aln` and `examples/alienpic/mvc/schema.aln` compile under `--target wasm32-web --strict-types`; `alien-mvc gen touch-schema` output compiles through `lib/touch/fe.aln`.
4. **Planned proofs (`bench/verify/mvc/AlienMvcSafety.lean`)**: Lean 4.36.0 (`0 sorry`, `0 admit`, Init-only) abstract models **M7 `UniversalCapRouteSafety`** (attenuation monotonicity, mobile read-only mask separation, path hygiene).
   - **M8 `UniversalSyncCursorSafety`** (contiguous monotonicity, duplicate idempotency, `SyncRevoked` preserved under `apply-snapshot`, non-rollback snapshot floor, corrupt-tail liveness, `SyncLive` resync honoring) via `make verify-mvc` (abstract models, not runtime certification).
5. **Hygiene**: `./build/alien-test --only 0` (Phase 0 Wave R0 size caps, 0 waivers), `alien-fmt --check`, `tools/scripts/sync-doc-links.aln --check` (0 orphan docs, 0 prose em dashes, 0 OSS IP hits), cross-model adversarial code review.

## 5. Planned Documentation, App Builder Guide, and Cross-Linking

Indexed in `docs/README.md` in the landing commits:

1. **`docs/app-builder.md`**: entry guide for Web, Mobile (iOS/Android), Web PWA, Native Desktop, AlienOS: target-selection matrix, Universal AlienMVC (`docs/mvc.md`) + AlienDB (`docs/db.md`) walkthrough, `alien-mvc` scaffolding, the AlienPic reference (`examples/alienpic/mvc/`), and engine guides (`ALIEN-WEB-GUIDE.md`, `TOUCH.md`, `ALIEN-UI-DESIGN.md`, `ALIEN-OS-API.md`, `ALIEN-DW-GUIDE.md`, `ML-GUIDE.md`).
2. **`docs/mvc.md`**: extends the Web MVC guide and M1-M4 benchmarks with Universal Core (`defschema`, `Changeset`, routes, `mvc-delta-v1` + `SyncBroker`), AlienTouch/PWA (`defui-view`, AOT vs `.ambc`), Native Desktop (`DiskDb` + `DisplayList` + host), AlienOS (2-domain `os` runner), AlienPic walkthrough, CLI, testing, Lean models.
3. **"Using AlienMVC with ..." links** in `README.md` and `docs/README.md` (linking `ALIEN-APP-BUILDER-GUIDE.md`, `ALIEN-MVC-GUIDE.md`, `ALIEN-MVC-UNIVERSAL-DESIGN.md`), `docs/web.md`, `docs/designs/web/alien-web-design.md`, `docs/touch.md`, `docs/designs/touch/alien-ui-design.md`, `docs/os.md`, `docs/designs/os/alien-os-design.md`, `docs/designs/web/alien-browser-design.md`, `docs/db.md`, `docs/designs/web/alien-mvc-design.md`, `examples/alienpic/README.md`.
