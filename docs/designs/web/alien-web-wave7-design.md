# AlienWeb + AlienMVC Wave 7: Production Batteries Design Specification

> **Status:** Shipped / Archived Historical Design Record (v16.0; `web.compress`, `web.compress_req`, `web.cache`, `web.ratelimit`, `mvc.openapi`, and Lean 4 safety models `W7-M1..W7-M4` landed on `main`; live docs: [`docs/web.md`](../../web.md), [`docs/mvc.md`](../../mvc.md), [`docs/web-internals.md`](../../web-internals.md), [`docs/internals.md`](../../internals.md)).
> **Related docs:** [Wave 6 Production Batteries](alien-web-wave6-design.md), [Wave 8 Production Batteries](alien-web-wave8-design.md), [AlienWeb Design](alien-web-design.md), [AlienMVC Design](alien-mvc-design.md), [Cryptography Architecture](../../cryptography.md), [ACR Runtime](../../acr.md), [Verification & Security](../../verification-and-security.md), [Codebase Size Policy](../compiler/refactoring-plan.md)

Wave 7 adds three opt-in batteries to AlienWeb (`lib/web/`) and AlienMVC (`lib/mvc/`): (1) BREACH-safe compression (RFC 9110 `Accept-Encoding` negotiation, compression only on affirmatively secret-free routes, never weaker than legacy `mw-gzip`, one owner for representation selection and preconditions, verified pre-compressed static variants, bounded request decoding).

Battery 2 is a bounded S3-FIFO + TTL cache, RFC 9110 validators with transactional `RowPrecondition` pins, and exact-integer GCRA rate limiting; Battery 3 is drift-checked OpenAPI 3.1 from `defschema`/`defroutes` with `alien-mvc gen openapi|client --check`.

Pure cores compile under `--caps none --strict-types` and `--target wasm32`; I/O and actors live in `--acr` shells. A `defapp` without `:ext` expands identically to pre-Wave 7 code. The only default-path changes are the Section 3.5 static fixes and the shared `DB-I61-MAX` guard on MVC sequence allocators (failing closed with `DbErrRange` / `RepoErrValidation` instead of wrapping to `DB-I61-MIN`).

## 1. Executive Summary, Verified Foundations, Goals & Non-Goals

- **1.1 Verified In-Tree Foundations (Inspected Before Design):**
  - `lib/deflate.aln` (pure): `deflate`/`zlib`/`gzip` encoders (`-compress-level`) and output-capped decoders (`-decompress-limit`); these did not cap zero-output dynamic blocks or multi-member churn, so Section 3.6 adds budgeted single-member entry points.
  - `lib/zstd.aln` (pure, decode-only): `decompress-limits`, `decompress-budgets`; Section 3.6 adds single-frame budgeted decoding (no encoder).
  - `lib/web/mw.aln`: `response-sensitive-p`, legacy `mw-gzip`, header-replacing `mw-security-headers`, `mw-jwt-auth` (stamps verified principals into `ReqEnv`). `lib/web/static_bundle.aln` is upgraded in Section 3.5. `lib/web/openapi.aln` gains `SecApiKeyCookie`, `OaEmitOpts`, `OaRespShape`.
  - `lib/mvc/{core,schema,router,changeset,model,repo_fast,app,app_unified,controller,transport_core}.aln`: transactional `RowPrecondition` writer with group commit, unified/legacy listeners, ACR primitives (`acr-tcp-peer-addr`, registration-free `rt_acr_pid_alive`, per-actor nurseries).
  - `bench/verify/run_verify.aln` enforces `#eval` bans, synthetic `#print axioms` audits, and pinned model/vector freshness for Init-only Lean 4.36.0 files.
- **1.2 Wave 7 Batteries:**
  - Battery 1 (Section 3): `web.http_cond`, `web.compress_core`, `web.conditional`, `web.compress` (response-only), `web.compress_static`, `web.compress_req` (request-only), budgeted decoders in `deflate` / `zstd`, `web.static_bundle` fixes.
  - Battery 2 (Section 4): pure `web.cache_core`, `web.cache_http`, `web.ratelimit_core`, `mvc.ext_core`; `--acr` `web.cache`, `web.ratelimit`, `mvc.cache_repo`, `mvc.ratelimit`, `mvc.model_pin`; Writer queries/leases/pinned commands in `mvc.model`, typed `DbErrPrecondFailed` / `RepoErrPrecondFailed`, `MvcExtOpts` seam in `mvc.app` / `mvc.app_unified`.
  - Battery 3 (Section 5): `:secret` + API projection in `mvc.schema`, `ApiFieldMeta` in `mvc.core`, `cs-errors->json-redacted` in `mvc.changeset`, `web.openapi` extensions, pure `mvc.openapi`, `alien-mvc gen openapi|client` in `tools/mvc/alien_mvc.aln`.
- **1.3 Non-Goals & Architectural Boundaries:**
  1. Zero `src/` and crypto edits: only `lib/`, `tools/`, `tests/`, `bench/verify/`, `Makefile`, `docs/`; only `crypto` exports `sha256`, `sha256-hex`, `hmac-sha256`, `ct-eq`, `hex-encode`.
  2. Opt-in, bounded imports: `web.types`, `web.mw`, `web.server` gain none; `web.static_bundle` gains only `web.http_cond`, `web.openapi` only `web.types`, `mvc.app` only `mvc.ext_core`; `web.compress` and `mvc.app` never transitively import `zstd` or `web.compress_req`; `defapp` without `:ext` expands identically to `mvc.app/mvc-serve-routes`.
  3. No dynamic `zstd`/`br` encoding, streaming compression, cluster-wide rate limiting, or full RFC 9111 shared cache (Wave 8 adds Brotli decoding and streaming compression).
  4. `mw-gzip` unchanged and mutually exclusive: boot rejects `MvcAppCfg.gzip = t` with `MvcExtOpts.resp-encode`; `MvcAppCfg` stays at 19 fields.
  5. Fixed actor topologies spawned once at startup, one monitor registration per actor, registration-free `rt_acr_pid_alive` probes, zero per-call monitors.
  6. Wave R0: `lib/` files `<= 2,000` LOC, `tools/` files `<= 3,000` LOC, functions `<= 150` LOC, zero new ratchet entries, zero closures crossing actor mailboxes.
- **1.4 Known Issues & Deferred Transport Framing:**
  1. Resolved in Wave 7.5: `web.types` added `(RespHeadLen (byte-len i64))` so `private-response` carries the exact `GET` length (or `-1` to omit `Content-Length`) across H1/H2/H3 instead of a bogus `Content-Length: 0`; it is bodyless in `cnd/bodyless-head-p` (pinned by `tests/mvc/mvc_w75_range_head_test.aln`, `tests/web/w75_transport_rfc_test.aln`).
  2. Wave 6.5 wired `WebReq.peer-addr` in `web.server` and `web.tls_split` (incl. unified MVC); legacy MVC H1 and H3 pass `peer-addr = ""`, so per-IP keys map to `KeyAnonymous` there.
  3. The default MVC parser ignores `Content-Encoding`; Wave 6 pre-body upload hooks should answer `415` when `req-content-coding-identity-p` is false.

## 2. Module Layout, Import DAG & Purity Gate

### 2.1 Import DAG (Acyclic, Verified by the Wave 7 Static-Gate Test)

```text
New pure modules (--caps none --strict-types, --target wasm32):
  web.http_cond       <- result, web.types
  web.compress_core   <- result, web.types, web.html, web.mw, web.router, web.http_cond, deflate, crypto
  web.conditional     <- result, web.types, web.mw, web.http_cond, crypto, compress_xxh
  web.compress        <- result, web.types, web.html, web.mw, web.http_cond, compress_core, conditional
  web.compress_static <- result, web.static_bundle, web.http_cond, compress_core, conditional, deflate, zstd
  web.compress_req    <- result, web.types, web.mw, web.http_cond, deflate, zstd
  web.cache_core      <- result
  web.cache_http      <- result, web.types, web.html, web.mw, web.http_cond, compress_core, cache_core
  web.ratelimit_core  <- result, web.types, cidr, crypto
  mvc.ext_core        <- result, web.types, web.http_cond, compress_core, web.compress, mvc.core
  mvc.openapi         <- result, json, mvc.core, mvc.types, mvc.transport_core, web.types, web.html, web.openapi

New --acr shells:
  web.cache           <- result, cache_core, cache_http, web.mw, web.types, compress_xxh, acr_net, acr_supervisor
  web.ratelimit       <- result, ratelimit_core, web.mw, web.types, web.http_cond, web.proxy, crypto, acr_net, acr_supervisor
  mvc.cache_repo      <- result, web.cache, cache_core, mvc.core, mvc.model, mvc.migrate, db.types, acr_net, acr_supervisor
  mvc.ratelimit       <- result, ratelimit_core, web.ratelimit, web.http_cond, mvc.app, crypto, acr_net, acr_supervisor
  mvc.model_pin       <- result, mvc.core, mvc.model, mvc.changeset, db.types, web.http_cond

Additive edits:
  deflate, zstd, zstd_seq, mvc.app_unified, mvc.transport_core, mvc.model, mvc.repo_fast,
  mvc.schema, mvc.core, mvc.changeset, db.types, mvc.migrate, mvc.controller (zero new imports)
  web.static_bundle (+ web.http_cond), web.openapi (+ web.types), mvc.app (+ mvc.ext_core)
```

- No `web.*` module imports `mvc.*`; no pure module imports `web.proxy`, `web.unified`, `mvc.model`, `mvc.app`, or `acr_*`. `mvc.app` reaches compression only via `mvc.ext_core` wrappers.
- **2.2 Wave 7 Static Gates (Run on Every Wave 7 Change):** `tests/web/w7_static_gates_test.aln` (in `make test`) compiles all 11 pure modules under `--caps none --strict-types` and `--target wasm32 --out-obj`.
  - Verifies the acyclic `lib/**` DAG, `web.compress` / `mvc.app` exclusion of `zstd` and `web.compress_req`, the exact single-edge additions, zero `mvc.` imports under `lib/web/`, the crypto allowlist, byte-identical `defapp` expansion without `:ext`, byte-identical `openapi_oidc_test.aln` golden, and Phase 0 size caps with zero new ratchet entries.

## 3. Battery 1: BREACH-Safe Compression

- **3.1 `Accept-Encoding` Negotiation (`web.http_cond`, Shared With the Static Bundle):** collects all lines via `wt/req-headers-all`, joined with `,` (H1/H2/H3); `AE-MAX-BYTES = 1024`, `AE-MAX-MEMBERS = 16` (oversize -> `AeOversize`, negotiate `identity`).
  - Case-insensitive (`x-gzip` = `gzip`); malformed weights record `q = 0` so `*` cannot re-enable the coding; duplicates take the lowest `q`; unlisted `identity` gets `IDENTITY-IMPLICIT-Q = 1`; ties `br > zstd > gzip > deflate > identity`; all `q = 0` falls back to `identity`, never `406`.

### 3.2 Route Classification and the BREACH Floor (CVE-2013-3587)

```lisp
(data CompressPolicy
  (CompressNever)                                  ;; default
  (CompressPublic (reason str))                    ;; identical for all clients, secret-free
  (CompressExplicitOptInNoSecrets (reason str)))   ;; non-HTML per-client secret-free opt-in
(struct RouteKey (method str) (pattern str))
(struct CompressRoute (prefix str) (policy CompressPolicy) (audited (list hc/RouteKey)))
```

- **Tier 1 non-overridable floor (`compress-floor-blocked-p`):** (1) `mw/response-sensitive-p req env resp` (authenticated/principal/TLS peer cert/`Authorization`/`Proxy-Authorization`/`Cookie`, or response `Set-Cookie`/`WWW-Authenticate`/`X-CSRF-Token`/`X-AW-Grant`).
  - (2) Response `Proxy-Authenticate` or `Cache-Control: no-transform`.
  - (3) Multi-part deferred `RespHtml` (`safehtml-part-count > 1`).
  - (4) Case-insensitive single/double-quoted byte scan (`COMPRESS-SECRET-MARKERS`) for `name="u-_csrf"`, `name="_csrf"`, `name="u-csrf_token"`, `name="csrf_token"`, `name="u-csrf-token"`, `name="csrf-token"`, `id="aw-csrf"`.
- **Tier 2 floor (`compress-sensitive-p`):** `Cache-Control` `private` or `no-store`, overridable only by `CompressExplicitOptInNoSecrets`. HTML compresses only under `CompressPublic`.
- **`compress-routes-validate`:** prefixes match on segment boundaries (`path-prefix-match-p`; no `//`, `.`, `..`, `%`, trailing `/`); every inventory `RouteKey` matchable under a classified prefix must be listed in `audited` (`GET` separate from explicit `HEAD`).
- **`head-certified`:** only `GET` keys with no explicit `HEAD` route, policy `CompressNever`, not in `session-routes` (session routes can renew cookies on `GET`), and no MVC `resp-filter`.

### 3.3 Canonical `Vary` and Validators

- **`vary-merge` (`web.http_cond`):** splits all `Vary` lines, folds any `*` to one `Vary: *`, else emits one case-insensitively deduplicated header keeping first spelling; applied to every compression-eligible response (incl. identity and `304`) and to bodyless `HEAD` whose policy is not `CompressNever`.
- **`EtagMode`:** `EtagWeaken` (default) gives all eligible representations weak `W/"x"` (`304` decided before encoding); `EtagVariantHash` (opt-in) gives compressed bytes a byte-hashed `etag-strong`, identity keeps its handler/generated strong tag (encode before precondition checks).
- Dynamically compressed responses strip `Accept-Ranges`, `Content-Digest`, `Repr-Digest`, and duplicate `Content-Length`.
- **3.4 Representation Selection and Preconditions Under One Owner (`web.compress_core`, `web.compress`):**
  - `compress-decide` (pure, no encoding) rejects in order: (1) `CompressNever`, (2) Tier 1, (3) Tier 2, (4) non-public HTML, (5) non-`GET`/`HEAD`, `1xx`/`204`/`304`, `Range`/`If-Range`, `206`/`Content-Range`, (6) existing `Content-Encoding`, (7) MIME outside `text/*`, JSON/JS/XML/Wasm/manifest/SVG/`+json`/`+xml` (minus `extra-skip-mimes`), (8) unsupported body source or length outside `[min-bytes, max-input-bytes]` (default `1024..262144`), (9) negotiated `identity`.
  - `compress-encode` uses `gzip-compress-level` or `zlib-compress-level` (level `1..6`, default `1`), keeping output only if strictly smaller.
  - Single owner (`compress-select` + `compress-result-apply`): on owned requests (`GET`/`HEAD` without `Range`/`If-Range`) strip inbound `If-Match`/`If-None-Match` (`compress-strip-validators`) before inner handlers, evaluate preconditions against the selected representation on `2xx`, apply the opaque `CompressResult`. `mw-conditional` is only for stacks without `mw-compress`, never stacked with it.
  - `304` (`resp-not-modified`) is suppressed whenever `Set-Cookie` is in headers or trailers; `412` (`resp-precondition-failed`) keeps `Set-Cookie`, `Cache-Control`, security headers and strips `Content-Encoding`/`ETag`/`Vary`.
  - Bodyless `HEAD` never gets a generated `ETag`; it keeps (and evaluates against) a handler `ETag` only on a `head-certified` `CompressNever` route, else strips `ETag` and passes `200`.
- **3.5 Pre-Compressed Static Variants and Static Conformance Fixes:** `web.static_bundle` (importing `web.http_cond`):
  1. Adds `"zstd"` variants, ties `br > zstd > gzip`.
  2. Uses `http_cond/ae-parse` and `ae-negotiate` (all lines, lowest duplicate `q`, 16-member cap).
  3. Evaluates `If-Match` (`412` on mismatch/malformed) and strict `If-None-Match` (`W/*` / `w/` / mixed `*` -> `IfMalformed`).
  4. Weakens derived variant tags to `W/"<tag>-<enc>"` so `If-Range` needs explicit tagged variants.
  5. Adds `static-bundle-add-encoded-tagged` for caller-trusted distinct strong tags.
  6. Clears stale encoded variants (and stale in-memory `contents` on manifest replacement) when replacing a base asset.
  7. Uses `http_cond/vary-merge`.
  - `web.compress_static/static-bundle-add-precompressed` requires in-memory identity bytes, generates and round-trip verifies `gzip`, startup-verifies offline `zstd` via `zstd/decompress-limits` (8 MiB window cap), and registers strictly smaller variants with byte-hashed `etag-strong`; unverified `br` stays legacy weak-tagged.

### 3.6 Bounded Request Body Decoding (`web.compress_req`)

```lisp
(struct ReqDecodeCfg
  (max-compressed-bytes i64) ;; 1..1048576, default 262144
  (max-decoded-bytes i64)    ;; 64..4194304, default 1048576
  (max-ratio i64)            ;; 1..1024, default 100
  (max-empty-blocks i64)     ;; 0..64, default 8 (zero-output table-building blocks)
  (allow (list Coding))      ;; non-empty subset of gzip, deflate, zstd
  (zstd-window-bytes i64))   ;; 1024..8388608, default 8388608
(data ReqDecodeErr (DecodeInputTooLarge) (DecodeOutputLimit) (DecodeWorkBudget)
                   (DecodeCorrupt) (DecodeTrailing) (DecodeUnsupported (what str)))
```

- **`req-decode` / `req-decode-body` / `mw-decompress-req`:**
  1. Split all `Content-Encoding` lines (H1/H2/H3), drop `identity` (empty -> `ReqDecodePass` / `BodyIdentity`); `> 1` coding or a disallowed coding -> `415` (with `Accept-Encoding` allowlist on disallowed).
  2. Empty body with non-identity coding -> `400 DecodeCorrupt`; `len(body) > max-compressed-bytes` -> `413 DecodeInputTooLarge`.
  3. Overflow-safe `cap = max(64, min(max-decoded-bytes, max-ratio * len(body)))`.
  4. Single-member/single-frame budgeted decoders (`deflate/gzip-decompress-single`, `deflate/zlib-decompress-budget`, `zstd/decompress-frame-budget`) reject trailing bytes, skippable/second frames, dictionaries, oversize windows, excess empty blocks (`max-empty-blocks`), excess data blocks (`1 + cap / 1024`), excess zstd sequences (`cap / 3 + 1`).
  5. `DecodeInputTooLarge` / `DecodeOutputLimit` -> `413`; `DecodeWorkBudget` / `DecodeCorrupt` / `DecodeTrailing` / `DecodeUnsupported` -> `400`.
  6. On success replace the body, strip `Content-Encoding`, `Content-Digest`, `Repr-Digest`, all `Content-Length` lines, and emit one exact `Content-Length`.
- **Allocation and arena precondition:** one unique `!strbuf` pre-sized to `min(cap, max(64, 4 * len(body)))` bounds builder allocation to `B(cap) < 5 * cap + 32 * (G + 1)` plus fixed table/zstd scratch (`T + Z + N-blk * A-blk`) whenever called outside `with-arena` (or with a matching arena-epoch builder). Legacy MVC H1 bypasses connection/turn arenas when `MvcExtOpts.body-decode` is active; `web` handlers and unified MVC open no arenas.
- **3.7 Exported API Summary:**
  - `web.http_cond`: `Coding`, `AeParse`, `ae-parse`, `ae-negotiate`, `vary-merge`, `path-prefix-valid-p`, `path-prefix-match-p`, `RouteKey`, `EtagTag`, `etag-parse`, `etag-strong-eq`, `etag-weak-eq`, `IfList`, `if-list-parse`, `CondState`, `CondOutcome`, `cond-eval`, `CondObserved`, `TableIdentity`, `WritePin`, `CondWritePlan`, `cond-write-plan`, `WriteErrKind`, `cond-write-error-status`, `BodyRewrite`, `EtagGen`.
  - `web.compress_core`: `CompressPolicy`, `CompressRoute`, `CompressRouteSet`, `compress-routes-validate`, `compress-route-policy`, `EtagMode`, `CompressCfg`, `compress-cfg-validate`, `CompressPlan`, `CompressDecision`, `COMPRESS-SECRET-MARKERS`, `compress-floor-blocked-p`, `compress-sensitive-p`, `compress-secret-signal-p`, `compressible-mime-p`, `html-repr-p`, `route-inventory`, `compress-decide`, `compress-encode`.
  - `web.conditional`: `etag-strong`, `etag-weak-fast`, `etag-of-version`, `etag-gen-apply`, `mw-conditional`, `resp-not-modified`, `resp-precondition-failed`.
  - `web.compress` / `web.compress_static` / `web.compress_req`: `CompressEncoder`, `compress-encoder-make`, `compress-owned-request-p`, `compress-strip-validators`, `compress-select`, `compress-result-apply`, `mw-compress`, `resp-filter-chain`, `static-bundle-add-precompressed`, `req-decode`, `req-decode-body`, `mw-decompress-req`, `req-content-coding-identity-p`.

## 4. Battery 2: Bounded Cache, Conditional HTTP & GCRA Rate Limiting

- **4.1 Pure Bounded Cache Core (`web.cache_core`):**
  - `CacheKey (tenant ns key)` encodes injectively as `<len>:<bytes>` (`cache-key-encode`, exact inverse `cache-key-decode`).
  - `CacheCfg` bounds `max-entries`, `max-bytes` (live entries + 64 B, ghosts + 48 B capped at `GHOST-RESERVE = max-bytes / 8`, stale queue slots + 32 B, namespace records + 48 B), `max-value-bytes`, `max-key-bytes`, `small-pct`, `ghost-entries`, `default-ttl-ms`, `max-ttl-ms`, `evict-budget`; a maximal entry plus namespace record must fit `max-bytes - GHOST-RESERVE`.
  - All calls guard `0 <= now-ns < 2^59`. `cache-get` expires `expires-ns <= now-ns`, caps `freq <= 3`. `cache-put` deletes an existing key first (keeping its queue and `freq`, no self-eviction), runs up to `evict-budget` S3-FIFO steps (strictly decreasing `Phi = sum_S(1 + [freq>=1]) + sum_M(freq + 1) + stale`), else `CachePutBusy`.
  - `cache-purge-ns` bumps the `(tenant, ns)` epoch in `O(log n)`: entries vanish logically at once but stay byte-charged until eviction, `cache-reclaim`, or `cache-sweep`.
- **4.2 HTTP Validators & Conditional Requests (`web.http_cond`, `web.conditional`):**
  - `etag-strong` (128-bit truncated SHA-256 hex), `etag-weak-fast` (`W/"<16 hex xxh64>"`), `etag-of-version` (`"v<tid>.<pk>.<ver>"`, `TableSeqPk` only).
  - `if-list-parse` joins all lines, requires uppercase `W/`, forbids mixed `*` and `W/*`, caps 64 tags and 4096 B; `cond-eval` implements RFC 9110 Section 13.2.2 over `CondState` (`CondAbsent | CondPresent (? EtagTag)`).
  - `cond-write-plan` + `mvc.model_pin`: syntax first (`If-Match` malformed -> `412`; unsafe `If-None-Match` malformed -> `400`). `TableSeqPk` rejects absent rows (`412` with `If-Match`, else `404`) and pins `PinRowVersion ver` (`(tid pk ver -1 DbNull)`).
  - `TableCallerPk` never pins `row-ver` (ABA): `defmodel` takes `(:etag-col <col> :etag-of <fn>)` (non-pk, non-permitted, non-exposed `str` column hashed from Writer-invariant fields) and pins `PinRowTag tag` (`(tid pk -1 etag-col (DbText tag))`) or `PinAbsent` (`expected-ver = 0`); the Writer computes `row-ver = stored + 1` (or `1`) and returns `RepWriteBatchVer`.
  - `WriterWriteBatchPinned` bypasses group commit (`drain-async-writes` stop arm), checks `pins` inside the commit transaction, and maps failures `DbErrPrecondFailed` -> `RepoErrPrecondFailed` -> `412`, distinct from `RepoErrConflict` (`409`) and `RepoErrNotFound` (`404`), with zero re-read window.
- **4.3 Validated `Cache-Control` Builder (`web.cache_http`):** `cache-control-build` canonicalizes `CacheDirective` lists, rejecting duplicates, `CcPublic` + `CcPrivate`, `CcNoStore` with anything but `CcPrivate`/`CcNoTransform`, `CcImmutable`/`CcStaleWhileRevalidate`/`CcStaleIfError` without `CcMaxAge >= 1`, `CcSMaxAge` with `CcPrivate`, and seconds outside `0..31536000`.
- **4.4 Cache Actor Shell & Response Cache (`web.cache`, `web.cache_http`):**
  - `cache-start` validates `/proc/self/environ` limits (`ALIEN_ACR_MAX_LIVE`, `ALIEN_ACR_MAX_MBOX`) and spawns once: `shards` (`1..16`) shard actors (local `acr-monotonic-ns`), `K` (`1..256`) two-actor slots (`slot-call` caller filter + `slot-ctl` owning shard requests), one `gate` (FIFO free-slot pool, monotonic `bind-id`), one `supervisor` monitoring each actor once.
  - Calls validate key/value/TTL first; callers send 64 B `CacheAsk` to the gate, get `CacheBound` `(bind-id, call-pid, ctl-pid, clamped-deadline)`, send one `CacheCall` to `slot-call`, and wait in `<= 10 ms` slices probing `slot-ctl` via `rt_acr_pid_alive`.
  - The gate probes both slot halves before binding and before re-queuing on `CacheFree`, retiring slots with a dead half. `slot-call` forwards at most one matching live-caller `CacheCall` before `bd = bind + min(call-timeout-ms, 1000 ms)`, else `CacheStale`.
  - `slot-ctl` sends at most one request per shard (shard mailboxes `<=` `K + persist-window + 64`, `slot-ctl` mailboxes `<=` `2 * shards + 5`), tags replies with shard index `sid`, drains stale messages, returns its permit via retried `CacheFree`.
  - `mw-response-cache` + `response-cache-validate`; default `web` order `mw-security-headers -> [mw-ratelimit-network] -> mw-jwt-auth -> mw-ratelimit-principal -> mw-decompress-req -> mw-compress -> mw-response-cache -> handler`. Only segment-matched `routes`; `HEAD` hits only where `head-equivalent-to-get = t` (rejected if an explicit `HEAD` route exists); `HEAD` misses never store.
  - `CacheShared`: uncredentialed requests, public cacheable `200` identity responses without `Set-Cookie`, secret markers, CSP nonces, `Content-Encoding`, `Vary: Accept-Encoding`, `Vary: *`, `private`/`no-store`/`no-cache`/`max-age=0`. `CachePerPrincipal`: verified `reqenv-authenticated`/`reqenv-principal`, non-empty `realm`, pure pre-lookup `authz` scope callback, always `persist = nil`.
  - Keys frame every component (`scope`, `realm`, `principal`, `authz-scope`, `scheme`, `authority`, `path`, `query`, per-line `Vary` headers); envelopes use magic `AWC1` with a `SafeHtml` provenance flag.
- **4.5 Optional Persistence Adapter (`mvc.cache_repo`, `--acr`):**
  - `cache-repo-table-meta`: `(id i64 pk, ckey bytes unique, stns bytes indexed, value bytes, expires-unix-ms i64)` on `table-id >= 10`; `PERSIST-MAX-VALUE-BYTES = 2 MiB`, `PERSIST-MAX-ROW-BYTES = 3 MiB`, `PERSIST-MAX-BATCH-BYTES = 16 MiB` across solo WAL batches (`repo-write-batch-solo`, outside group commit) and Writer read pages (`repo-compound-read-writer`).
  - Attach: gate states `'unattached -> 'attaching -> 'attach-dirty -> 'attached | 'detached | 'attach-failed`, plus Writer-held `repo-table-lease`, Writer-verified `repo-table-info` (exact schema, unique indexes, effective `DurableTier2Sync`), and supervisor-confirmed writer registration (`CacheAttachWriter` / `SupWriterMonitored` / `PersistWriterStart`).
  - Terminal rollback (`lib/mvc/cache_repo.aln`; after any row loaded or `CacheAttachOpen` attempted): (1) confirm gate close via `CacheAttachFailed` (wait **uncapped** with paced backoff once an `Open` may be enqueued, until `'attach-failed`, `Err 'detached`, or dead gate; 5 s cap if no `Open` was enqueued; skipped if `'sup-dead` confirmed close), (2) detach every shard to `'stopped`, (3) stop writers and confirm exits, (4) release the lease only after all exits are confirmed.
  - Pre-load / pre-open retryable rollback: (1) detach shards to `'stopped` (only if `Dirty` or a writer was confirmed), (2) stop writers and confirm exits, (3) if all exited, release the lease first and then send `CacheAttachAbort` (`'attaching` -> `'unattached`, `'attach-dirty` -> `'attach-failed`); otherwise keep the lease and send `CacheAttachFailed`.
  - Warm start scans the full 61-bit PK domain, validates `cache-key-decode`, repairs `stns` shard tags, raises `_mvc_seq` via `repo-table-seq-floor` (failing closed at `DB-I61-MAX`), and opens admission on `CacheAttachOpen`.
  - One writer per shard; shards probe writer liveness at `<= 50 ms` (`next-writer-probe-ns`) regardless of `down`. Deletes/purges apply in memory immediately (`CacheWriteMemoryOnly` without disk confirmation); persistent puts fail closed on unusable/window-full writers. Confirmed deletes/purges cancel buffered puts and page-delete committed rows before `CacheWriteDone`; timed-out slots finish `CachePersistAbandon` / `CacheAbandonDone` before freeing.
- **4.6 Exact-Integer GCRA (`web.ratelimit_core`):** `RatePolicy (id limit period-ms burst cost max-keys)` requires `limit` `1..1,000,000`, `period-ms` `1..86,400,000`, `t-ns = ceil(period-ms * 10^6 / limit)`, `tau-ns = burst * t-ns <= 2^52`, `cost` `1..burst`.
  - `gcra-decide` checks `0 <= now-ns < 2^59`, `1 <= cost <= burst`, `0 <= tat <= now-ns + tau-ns` before arithmetic (signed 61-bit intermediates) and returns `GcraDecision (allowed new-tat limit remaining reset-s retry-after-s)` or `GcraInvalid` (fail-closed `503`).
- **4.7 Spray-Resistant, Per-Policy Isolated Key Tables:** each policy has principal and network/anonymous partitions, each with its own FIFO and keyed HMAC-SHA256 overflow buckets (`overflow-buckets`, 56-bit big-endian index).
  - `rate-table-check` advances monotone shard-local `hw-now`, never evicts live keys (`tat > now`), decides absent keys against their bucket (`tat0 = b`), reclaims up to `evict-scan` idle entries, and re-checks partition capacity and `max-keys-per-tenant` before insert.
  - Shards get `floor(cap / shards)` (`shards * floor(cap / shards) <= cap`), at least one slot per partition (`max-keys >= 2 * shards`).
- **4.8 Key Derivation & Transport Peer Address:** `rate-key-derive` takes validated `RateKeyPlan`, `RateSubject`, `RatePolicyId`; principals count only with `principal-verified = t`; `rate-peer-strip-port` strips ports, unwraps IPv4-mapped IPv6, aggregates to `/v4-prefix` / `/v6-prefix` (default `/32`, `/64`); `client-trusted` is ignored when `peer-addr` is empty or malformed. Encoding `r:<val>` (`<= 256` B) or `h:<sha256-hex("aw-rl-v1\0" || val)>`, framed by `rate-key-encode`.
- **4.9 Response Headers:** admitted and denied limited routes emit `RateLimit-Limit`, `RateLimit-Remaining`, `RateLimit-Reset`; denials are `429 Too Many Requests` with `Retry-After` (`>= 1`) and `Cache-Control: no-store`; unavailable/timeout/`RateInvalid` fail closed `503 Service Unavailable`, `Retry-After: 1`, `Cache-Control: no-store`.
- **4.10 Rate Limiter Shells & the MVC Extension Seam:**
  - `web.ratelimit`: `rl-stages-plan` validates disjoint `network` (pre-auth) and `principal` (post-auth) policies; `rl-start` spawns HMAC-sharded actors (`rl-shard-decide`) behind the Section 4.4 slot gate (shard mailbox `<= slots + 64`, `slot-ctl` mailbox `<= 6`, deadline `250 ms`, `RL-LANE-GRACE-MS = 1000`).
  - `MvcExtOpts (rate-gate body-decode resp-filter resp-encode)` via `mvc-serve-routes-ex`, `mvc-runtime-boot-no-listeners-ex`, `mvc-serve-unified-ex`, optional `defapp (:ext ...)`. `MvcBindInfo` (`effective-origin`, `bind-host`, `trusted-proxies-empty`, `dev`, `jwt-on`) is set before admission on legacy loopback and unified fixed/deferred-port paths.
  - `MvcRateMsg` / `MvcRateReply` implement the slot gate in `mvc.ratelimit` around `wrl/rl-shard-decide` with one `500 ms` caller backstop (`call-timeout-ms` default `50 ms`) and pre-send `rate-call-fields-ok-p`.
  - `body-decode` runs after `admit-request` at arena depth 0 via pure `BodyRewrite`; responses run `finite-response -> resp-filter -> resp-encode -> secure-response`, with `ext-resp-guard` enforcing header-only filters, preserved `Set-Cookie` / `Cache-Control` / floor / `ETag` invariants, pre- and post-filter BREACH floor checks, and single-owner preconditions.

## 5. Battery 3: Drift-Checked AlienMVC OpenAPI 3.1 Bridge

- **5.1 `defschema` `:secret` Option & Macro-Time API Projection:** `(:secret t|nil)` (macro error with `:expose t` or on `:pk`); `defschema` emits `<Model>-api-name`, `<Model>-api-fields` (no secret columns or `row-ver`, as `mvc.core/ApiFieldMeta`), and `<Model>-api-secret-names` (Section 5.6 audit only).
- **5.2 Schema Derivation Rules (`mvc.openapi`):** `<Name>` (`expose = t`), `<Name>Create` (`permit-create = t`, `required = t` on required `str`), `<Name>Update` (`permit-update = t`); lists are bare arrays (`ShapeJsonArray`, matching `<n>s->json`); `i64` is `OaInteger` `"format":"int64"`; private fields only in permitted request schemas, secret fields nowhere.
- **5.3 Route Derivation:** `mvc-openapi-build` validates `(method, status, media, shape)` together (`ShapeJsonObject`/`ShapeJsonArray` with JSON, `ShapeText` with `text/plain`, `ShapeHtml` with `text/html` when `include-html = t`, `ShapeNone` with empty media; `204`, `205`, `HEAD` only `ShapeNone`) via `oa/oa-media-normalize`.
  - Unique deterministic `operationId`s before `openapi-validate` (shared handlers get `_<method>`, e.g. `Posts_update_patch` / `Posts_update_put`); `:resources` inference and strict mode rejecting unbound routes.
  - `mvc-openapi-conformance` checks live responses for exact status, normalized media (`ShapeNone` requires an empty body), and schema fields.
- **5.4 Auth View & Security Scheme Derivation:** `'bearer` (requires `bearer-on = t`) -> `SecBearerJwt`; `'session` -> `SecApiKeyCookie` (name via `trc/mvc-session-cookie-name-for-origin`: `__Host-sid` on `https://`, `sid` on `http://`); allowlisted safe `'session` routes -> `AuthPublic`; public unsafe session routes and unconfigured bearer routes are rejected.
  - `mvc-openapi-check-boot` checks parity with the bound origin and `jwt-on`; unsafe JSON session operations document `x-csrf-token` and `Origin`/`Sec-Fetch-Site`; TS clients emit `credentials: "same-origin"` only with a cookie scheme (goldens unchanged).
- **5.5 Standard Error Responses and Emit Options (`openapi.aln` Additive):** `OaRespShape`, `OaOpMeta`, `OaEmitOpts`, `openapi-spec-json-opts` / `-ts-client-opts` / `-aln-client-opts` (existing entry points byte-identical); MVC error statuses `400`, `404`, `429`, `503`, `401`/`403`, `413`/`415`/`422`, with `MvcValidationErrors` as `OaAny` (never enumerating field names).
- **5.6 Collision, Leak & Drift Defenses:** reject collisions among generated names, `extra-schemas`, and ASCII case-folded schema/scheme names; audit `extra-schemas` against all secret names (case-insensitive); forbid response bindings (or transitive `OaRef`) to `<Name>Create` / `<Name>Update`; `mvc.changeset/cs-errors->json-redacted` puts secret-field errors under `"_redacted"`; declaration-order output keeps `--check` reproducible.
- **5.7 Opt-In Runtime Mounting & Access Gate:** `MvcApiServeCfg` defaults to `ApiServeOff` (`404`); `ApiServeDevLoopback` needs `dev`, loopback `bind-host`, no trusted proxies, verified operator; `ApiServeAuthenticated` needs a verified post-dispatch `ApiCaller` from `mvc-openapi-caller` (never anonymous/unverified cookies); `ApiServePublic` is the only mode allowing `mvc-openapi-asset-bytes` static registration.
  - JSON and docs HTML pass one mode gate + `mvc-openapi-check-boot`, require a local single-slash `spec-url`, and send `Cache-Control: private, no-store` when non-public.
- **5.8 CLI: `alien-mvc gen openapi` & `alien-mvc gen client`:** compiles a pure metadata file under `--caps none --strict-types` (rejecting top-level `(module ...)` files and non-module imports), optionally extracting route tables from `--routes-from <app.aln>` via `--expand-macros` with expanded-AST collision checks; validates `--fn` (`[a-z][a-z0-9-]{0,63}`, non-`mvc__`), stages in the metadata dir with cleanup on every exit, writes one trailing `\n`, supports byte-exact `--check <path>`.

## 6. Threat Model

- **BREACH / CRIME:** audited classification, Tier 1 floor (`response-sensitive-p`, `Proxy-Authenticate`, `no-transform`, deferred HTML, 7 CSRF markers), HTML only `CompressPublic`, pre/post-filter MVC floor checks -> identity (`W7-M1`).
- **Validator confusion:** `compress-select` single owner, `EtagWeaken` / `EtagVariantHash`, weak static tags, stale-variant clearing, canonical `Vary` -> full `200` or `412`, never wrong `206`/`304` (`W7-M1`).
- **Decompression bombs / CPU:** input caps before multiplication, single-member/frame decoders, block/sequence/window budgets, arena-free `!strbuf` cap, decode after rate admission -> `413`/`415`/`400` (`W7-M1` + hostile bench).
- **Rate-limit spray, starvation, spoofing, overflow:** idle-only eviction, per-policy tables and keyed buckets, bucket TAT for absent keys, validated `RateKey`/peers, pre-arithmetic bounds -> never above GCRA allowance, fail-closed `503` (`W7-M2`).
- **Cache poisoning, exhaustion, lost updates, resurrection:** injective keys, pre-lookup `authz`, admission filters, byte cap + slot gate, `RowPrecondition` + `WriterWriteBatchPinned` (`RepoErrPrecondFailed`), exclusive attach, shard writers, immediate in-memory invalidation -> miss/bypass/`412`/`CacheWriteMemoryOnly` (`W7-M3`).
- **Secret leaks, auth drift, API recon, crypto:** macro-time stripping, schema/binding audit, origin/JWT parity, off-by-default serving gate, crypto allowlist -> build `Err` / `404` / gate fail (`W7-M4`).

## 7. Lean 4 Formal Verification Obligations (`bench/verify/web/AlienWebWave7Safety.lean`)

- **7.1 What Is Proven, What Is Tested, and the Boundary Between Them:**
  - Proven (Init-only Lean 4.36.0, `make verify-wave7`, `0 sorry`, `0 custom axioms`): `W7-M1..W7-M4` in [`bench/verify/web/AlienWebWave7Safety.lean`](../../../bench/verify/web/AlienWebWave7Safety.lean) (**235 public / 382 total** theorems), with synthetic `#print axioms` audits and whole-prefix pinning (`bench/verify/rv_pins.aln`).
  - `tests/web/w7_vectors.sexp` generates the `-- BEGIN/END GENERATED W7 VECTORS` block via `bench/verify/rv_w7_vectors.aln` (byte-checked in the proof path) and drives `tests/web/w7_conformance_test.aln`.
  - Tested, not proven: source-to-model refinement, parser completeness beyond vectors, cryptographic assumptions, real GC/RSS, persistence crash ordering.
- **7.2 Obligations per Model:**
  - `W7-M1` (`BreachCompressionSoundness`): floor/Tier-2/HTML/route-audit non-compression, canonical `Vary`, single-owner validator and `HEAD` rules, request-decode cap/budget invariants.
  - `W7-M2` (`GcraRateLimitSoundness`): pre-arithmetic validation, intermediates in `[-2^60, 2^60)`, monotone TAT, live-key spray preservation, migration cost bound, per-policy isolation, tenant/partition/shard caps, injective keys.
  - `W7-M3` (`BoundedCacheEvictionSoundness`): retained-byte/entry/ghost bounds, expired and purged non-hit, no self-eviction on replace, strictly decreasing `Phi` and termination, injective HTTP key framing, `cond-write-plan` / `cond-write-error-status`.
  - `W7-M4` (`OpenApiSecretExclusionSoundness`): secret exclusion from projections, generated and audited extra schemas; private fields out of responses; request schemas rejected on response bindings; unique `operationId`s; case-insensitive collisions; auth-view rules.
- **7.3 `run_verify.aln` Size Discipline, Honestly:** `bench/verify/run_verify.aln` is outside Phase 0 lint; Wave 7 adds under 40 lines there, with vectors in `bench/verify/rv_w7_vectors.aln` and pinning in `bench/verify/rv_pins.aln`.
- **7.4 Model Sketches (Statement Shape):** superseded by the landed models (`make verify-wave7`, **235 public / 382 total**, `0 sorry`).

## 8. File Map, LOC Budgets & Phased Delivery

- **8.1 File Map:**
  - New pure `lib/web/` (`--caps none`, each `<= 2,000` LOC): `http_cond.aln`, `compress_core.aln`, `conditional.aln`, `compress.aln`, `compress_static.aln`, `compress_req.aln`, `cache_core.aln`, `cache_http.aln`, `ratelimit_core.aln`; `--acr`: `cache.aln`, `ratelimit.aln`.
  - New `lib/mvc/`: `ext_core.aln` (pure), `openapi.aln` (pure), `cache_repo.aln`, `ratelimit.aln`, `model_pin.aln` (`--acr`).
  - Additive: `deflate.aln`, `zstd.aln`, `zstd_seq.aln`, `web/static_bundle.aln`, `web/openapi.aln`, `db/types.aln`, `mvc/{core,schema,changeset,transport_core,repo_fast,model,migrate,controller,app,app_unified}.aln` (helper splits into `repo_fast.aln` and `ext_core.aln` keep `model.aln` and `app.aln` under 2,000 LOC).
  - Tools/verification: `tools/mvc/alien_mvc.aln`, `bench/verify/web/AlienWebWave7Safety.lean`, `bench/verify/rv_w7_vectors.aln`, `bench/verify/rv_pins.aln`, `bench/verify/run_verify.aln`, `Makefile` (`verify-wave7`).
- **8.2 Phases:** W7.0 static gates, vector skeleton, worker-GC check; W7.1 Battery 1 and request decoding; W7.2 Battery 2 pure cores (`cache_core`, `cache_http`, `ratelimit_core`, `ext_core`) + `W7-M2`/`W7-M3`; W7.3 `--acr` shells, persistence, pinned writes, MVC seam; W7.4 Battery 3, `gen openapi|client`, `W7-M4`; W7.5 `make verify-wave7`, test/doc/link gates, `RespHeadLen` follow-up.

## 9. Test Matrix

- **9.1 Pure Suites (`--caps none --strict-types`):**
  - `tests/web/w7_http_cond_pure_test.aln`: `Accept-Encoding` grammar/bounds, `Vary` merge, `IfList`, `cond-eval`, `cond-write-plan`, `RouteKey`, segment prefixes.
  - `tests/web/w7_compress_pure_test.aln`: Tier 1/2 floors, all 7 CSRF markers, route audit, `EtagWeaken` / `EtagVariantHash`, `HEAD` certification, `412`/`304`, `mw-gzip` exclusion.
  - `tests/web/w7_static_conformance_test.aln`: all seven Section 3.5 fixes, startup `gzip`/`zstd` verification.
  - `tests/web/w7_compress_req_pure_test.aln`: input/output/ratio/empty-block/data-block/window budgets, token counting, header rewriting, typed errors.
  - `tests/web/w7_cache_pure_test.aln`: 10,000+ op S3-FIFO traces, retained/entry/ghost bounds, potential/ghost edge vectors, namespace purge, `AWC1` envelopes, `Cache-Control` builder.
  - `tests/web/w7_ratelimit_pure_test.aln`: GCRA vectors, overflow/invalid guards, port stripping, idle-only eviction, spray preservation, overflow migration, tenant/shard caps.
  - `tests/mvc/mvc_w7_openapi_pure_test.aln`: `:secret` errors, schema/client exclusion, `PATCH`/`PUT` `operationId`s, media/shape, conformance, serving gates, docs XSS, golden parity.
  - `tests/mvc/mvc_w7_ext_core_test.aln`: `ext-resp-guard`, `rate-key-string` parity, field lengths, body rewrite. `tests/web/w7_conformance_test.aln`: `tests/web/w7_vectors.sexp` runtime conformance.
- **9.2 Integration, Regression, Fuzz & Hostile-Input Suites:**
  - `tests/web/w7_cache_ratelimit_acr_test.aln`: live `web.server`, `429` vs `503` on killed shards/timeouts, slot gate recovery, dead-slot retirement, stalled-shard/flood traces, `mw-response-cache` shared/per-principal isolation, `HEAD` certification.
  - `tests/mvc/mvc_w7_ext_acr_test.aln`: `defapp` with/without `:ext`, exclusion boot errors, MVC rate gate, `body-decode` arena bypass and forced GC, pinned `412` vs `409` vs `404`, ABA, `DB-I61-MAX` exhaustion.
  - `tests/mvc/mvc_cache_repo_acr_test.aln`: durability/schema/lease/attach, rollback and detach ordering, warm start and shard migration, writer probes, abandon handshakes, purge pagination, eviction-then-purge non-resurrection.
  - `tests/mvc/mvc_cli_test.aln`: `gen openapi` / `gen client` (`ts` & `aln`), `--routes-from`, collisions, `--check` round-trips. `tests/web/fuzz_w7_hostile_test.aln` & `bench/web/w7_hostile_decode_bench.aln`: seeded hostile fuzzing, 256 KiB bomb wall-time and allocation.
  - Regressions: `tests/web/static_bundle_range_test.aln`, `tests/web/openapi_oidc_test.aln`, `tests/web/auth_test.aln`, `tests/mvc/mvc_fullstack_test.aln`, `lib/mvc/test_acr.aln`.

## 10. Review Focus Questions (Round 16)

Archived; resolved at v16.0 sign-off (final rules in Sections 4.4 and 4.5).

## 11. Review Resolution Matrices

Archived; Rounds 1-15 reconciliation tables (`v2.0` through `v16.0`) are folded into the specification above and preserved in git history.
