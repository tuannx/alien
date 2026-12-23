# AlienWeb + AlienMVC Wave 8: AlienLive, Turnkey SaaS Auth & Admin, Resilient Client & Brotli Design Specification

> **Status:** Shipped / Archived Historical Design Record (v7.2; 3/3 unanimous APPROVE; AlienLive, turnkey SaaS Auth & Admin, Resilient Outbound Client, pure RFC 7932 Brotli decoder, streaming compression, and Lean 4 safety models `W8-M1..W8-M5` landed on `main`; live docs: [`docs/web.md`](../../web.md), [`docs/mvc.md`](../../mvc.md), [`docs/web-internals.md`](../../web-internals.md), [`docs/internals.md`](../../internals.md)).
> **Related docs:** [Wave 7 Production Batteries](alien-web-wave7-design.md), [Wave 6 Production Batteries](alien-web-wave6-design.md), [AlienWeb Design](alien-web-design.md), [AlienMVC Design](alien-mvc-design.md), [Cryptography Architecture](../../cryptography.md), [ACR Runtime](../../acr.md), [Verification & Security](../../verification-and-security.md), [Codebase Size Policy](../compiler/refactoring-plan.md)

Wave 8 adds three opt-in pillars to AlienWeb (`lib/web/`) and AlienMVC (`lib/mvc/`) plus five Init-only Lean 4 models (`W8-M1..W8-M5`):

1. **Pillar 1, Track C (Wave 8A): AlienLive**: server-rendered UI via keyed `SafeHtml` diff patches on private `lv:` `mvc.stream` SSE channels, with a `<= 4,096`-byte browser applier (`lib/web/alien_live.js`).
2. **Pillar 2, Track D (Wave 8B): Turnkey SaaS Auth Flows & Admin Console**: WebAuthn FIDO2 Level 2 passkeys (`ES256`/`EdDSA`), SHA-256 TOTP MFA + recovery codes, OIDC Authorization Code + PKCE (`S256`), assurance-tracked session rotation and step-up, `defadmin` consoles.
3. **Pillar 3, Track E (Wave 8C): Resilient Outbound Client & Brotli**: SSRF-pinned, circuit-breaking, budget-bounded `web.client`, pure RFC 7932 Brotli decoder (`lib/brotli*.aln`), O(1)-memory resumable DEFLATE streaming and verified offline sidecars.

Pure cores compile under `--caps none --strict-types` and `--target wasm32 --out-obj`; I/O and actors live in `--acr` shells; apps that do not opt in are unchanged.

## 0. Brief Corrections (Read First)

- **C-1:** AlienLive lives in `lib/mvc/live*.aln` with a closed server+browser HTML grammar; `lib/web/live.aln` (`web.live`) is untouched.
- **C-2:** AlienLive reuses the H1 `/mvc/stream` SSE path (`mvc.stream`) via an opt-in live-namespace broker lane (`lib/mvc/stream_live.aln`) without editing `lib/mvc/app.aln`.
- **C-3 & C-4:** ECDSA P-256 uses `x509_crypto/{p256-verify,ecdsa-sig-decode-der}`; TOTP uses `webauth/totp-verify-sha256` with `skew = 0` over `{s-1, s, s+1}` to recover the exact matched step.
- **C-5:** `lib/data/cbor.aln` uses `h.catch.enter`, so WebAuthn ships a closed wasm32-clean CBOR subset reader (`mvc.auth_cbor`).
- **C-6:** `web.client` composes `web.webhook_core` URL/CIDR validation with `acr_http_pool/http-pool-request-pinned-ex`.
- **C-7 & C-8:** `zstd` and `brotli` are decode-only; dynamic chunked-TE responses are a non-goal (offline `RespAssetId` sidecars give O(1) memory). Brotli safety mirrors [Wave 7 Section 3.6](alien-web-wave7-design.md#36-bounded-request-body-decoding-webcompress_req).
- **C-9 & C-10:** controllers cannot emit `Set-Cookie`, so Track D binds challenges to the session via HMAC-keyed single-use rows consumed under `RowPrecondition (expected-ver > 0)`.
- **0.1 Review Resolution Index (v1.0 to v7.1):** archived; Rounds 1-7 findings (incl. crypto-owner co-sign + `Q-D5`) are folded into the normative sections below.

## 1. Verified In-Tree Foundations

- **1.1 For AlienLive (Track C):** unmodified `web.html` (`SafeHtml` / `SafeHtmlFragment`, `html-patch-attr-ok-p`), `mvc.types` (`StreamAction`, `StreamOp`, `stream-op-make`), `mvc.stream` (per-channel sequence, ring replay, SSE writer, revoke hooks), `mvc.app` (`MvcStreamCfg`, CSRF / `Origin` / `Sec-Fetch-Site` checks), `defcontroller` `:before`, `web.ratelimit_core/gcra-decide`.
- **1.2 For Track D:** `webauth` (`base32-*`, `totp-verify-sha256`, `pct-encode`, `url-parse`, `url-resolve`), `crypto_safe` (`gcm-siv256-key`, `aes256-gcm-siv-seal`/`-open`), `crypto` (`ct-eq`, `base64url-nopad-*`, `sha256`, `hmac-sha256`, `hkdf-sha256`, `ed25519-*`), `x509_crypto` (`p256-verify`, `ecdsa-sig-decode-der`), `json/parse-unique`, `web.oidc`.
  - `mvc.model` (`RowPrecondition`, `repo-write-batch-sync`, `repo-bump-user-epoch!`, `repo-revoke-sid!`), `mvc.session`, `mvc.schema` (`:secret t`).
- **1.3 For Track E:** `acr_http_pool` (`HttpPoolDial`, pinned dispatch, holder-down lease reclaim), `web.webhook_core` (`SsrfPolicy`, `webhook-validate-url`, `webhook-backoff-ms`), `web.otel` (`traceparent`), `web.tls_trust/load-ca-or-system`, `acr_net/acr-dns-resolve`, `lib/deflate.aln` (`crc32-update`, `adler32-update`, block writer), `web.static_bundle`.
- **1.4 For the Proof and Test Harness:** `Makefile` (`verify-wave8` under `verify:`), `bench/verify/run_verify.aln` + `bench/verify/rv_pins.aln`, `tests/web/run_web_tests.aln`, `tests/mvc/run_mvc_tests.aln`, `./tools/scripts/check-test-hygiene.aln`; zero new `tools/size_ratchet.sexp` entries.

## 2. Scope, Non-Goals and Global Invariants

- **2.1 Invariants (Every Wave 8 Change):**
  1. Zero edits to `src/`, `lib/crypto*`, `lib/webauth*`, `lib/acr_tls*`, `lib/acr_quic*`, `lib/x509_crypto.aln`; Tracks D/E call only the Section 5.8 allowlist.
  2. Wave R0: every `lib/**/*.aln <= 2,000` LOC, functions `<= 150` LOC, zero `static` mutables, tail-recursive loops, zero `U+2014` em dashes, zero non-Alien framework names.
  3. No Wave 8 module calls `monitor`; liveness uses registration-free `__acr_rt_pid_alive`; long-lived actor `send` calls run under `xa-try` with absolute monotonic deadlines; no closures in mailboxes.
  4. JS-visible integers stay `<= 2^53 - 1`; server counters fail closed before overflow (`503` or session restart).
- **2.2 Non-Goals:** no change to `web.live`, `web.live_acr`, `/mvc/stream.js`, `mw-gzip`, default `defapp`, or default `stream-broker-start`; no WebAuthn attestation/AAGUID trust (default `'none-only`), password storage, SHA-1/SHA-512 TOTP, or OIDC logout/refresh/userinfo; no HTTP/2/3, cookie jar, or proxy in `web.client` v1; no dynamic chunked-TE responses, Zstandard/Brotli encoder, cluster-wide live sessions, or v1 admin mutations on caller-keyed (`:auto nil`) tables.
- **2.3 Shared-Code Changes (Exhaustive):** additive only; `lib/mvc/app.aln`, `lib/mvc/controller.aln`, `lib/web/html.aln`, `lib/web/cache.aln`, `lib/web/server.aln` untouched.
  1. `lib/mvc/types.aln`: `StreamSetAttrs`.
  2. `lib/mvc/stream.aln` + new `lib/mvc/stream_live.aln`: opt-in `live-ns` lane (`broker-ctl`), active-incarnation records, frame/byte credits, prioritized `SubRevoked` retirement.
  3. `lib/mvc/router.aln`: `:live` clause expanding to 4 routes under `:scope`.
  4. `lib/mvc/model.aln` + `lib/db/{store,btree}.aln` + `lib/mvc/repo_fast.aln`: `SubIndexRangeAfter` keyset read, `OpAssertNotExpired` Writer-clock expiry check.
  5. `lib/mvc/schema.aln`: `<n>-changeset-update-only`, `<n>-pk-auto-p`.
  6. `lib/deflate.aln`: `deflate-compress-chunk` (`DeflateChunk`, 0..7 carried bits).
  7. `lib/web/compress_req.aln`, `lib/web/compress_static.aln`, `lib/web/static_bundle.aln`: opt-in `br` decoding, verified `br` variants, manifest gzip sidecar variants.
  8. `lib/acr_http_{pool,client,parse}.aln`: `http-pool-request-pinned-ex` (absolute deadline, cumulative wire head cap, raw header list, typed `HttpPoolErr`).
  9. `lib/mvc/prod.aln`: `mvc-serve-prod-wrapped` for unified-host Track D/admin apps.
  10. `bench/verify/{rv_pins,run_verify}.aln`, `Makefile`, `tests/{web,mvc}/run_*`, docs.

## 3. Module Layout, Import DAG and Purity Gates

- **3.1 New Modules:** pure (`--caps none --strict-types`, wasm32): `mvc.live_core`, `mvc.live_diff`, `mvc.auth_cbor`, `mvc.auth_core`, `mvc.auth_mfa_core`, `mvc.admin_core`, `web.client_core`, `brotli`, `brotli_huff`, `brotli_dict`, `brotli_xform`, `web.compress_stream`, `inflate_stream`.
  - ACR/FS shells: `mvc.stream_live`, `mvc.live`, `mvc.live_registry`, `mvc.auth_flows`, `mvc.auth_oidc`, `mvc.admin`, `web.client`, `web.compress_stream_io` (`!fs` only).
  - Assets `lib/web/alien_live.js` (`<= 4,096` B), `lib/web/alien_passkey.js` (`<= 2,048` B).

### 3.2 Import DAG (Acyclic; Enforced by `w8_static_gates_test`)

```text
mvc.live_core     -> result, crypto, web.html, web.ratelimit_core, mvc.types, mvc.core
mvc.live_diff     -> result, mvc.live_core, web.html, mvc.types
mvc.stream_live   -> result, acr_net, ct, web.types, mvc.types, mvc.stream
mvc.live_registry -> mvc.live_core, mvc.stream, mvc.stream_live, acr_net
mvc.live          -> mvc.live_core, mvc.live_diff, mvc.live_registry, mvc.stream, mvc.stream_live,
                     mvc.app, mvc.controller, mvc.session, mvc.types, acr_net, web.html, web.ratelimit_core
mvc.auth_cbor     -> result
mvc.auth_core     -> result, crypto, x509_crypto, json, web.types, mvc.auth_cbor
mvc.auth_mfa_core -> result, crypto, crypto_safe, webauth, json, web.oidc, web.auth, web.ratelimit_core, mvc.types
mvc.auth_oidc     -> mvc.auth_mfa_core, web.client, web.oidc, json, acr_net
mvc.auth_flows    -> mvc.auth_core, mvc.auth_mfa_core, mvc.auth_oidc, mvc.app, mvc.model, mvc.schema,
                     mvc.session, mvc.controller, mvc.stream, web.ratelimit_core, web.compress_core, acr_net
mvc.admin_core    -> result, mvc.core, mvc.changeset, web.http_cond, db.types
mvc.admin         -> mvc.admin_core, mvc.app, mvc.model, mvc.migrate, mvc.controller, mvc.session,
                     mvc.types, web.html, web.types, web.compress_core, db.types, db.store, json, uri, crypto, result
web.client_core   -> result, webauth, cidr, web.types, web.webhook_core, web.otel
web.client        -> web.client_core, acr_http_pool, acr_net, web.tls_trust, web.webhook_core
brotli            -> result, brotli_huff, brotli_dict, brotli_xform
web.compress_stream    -> result, crypto, deflate, web.types, web.http_cond, web.compress_core
inflate_stream         -> result, deflate
web.compress_stream_io -> web.compress_stream, inflate_stream, web.static_bundle, web.compress_core, deflate, crypto
```

### 3.3 Static Gates (`tests/web/w8_static_gates_test.aln`, run with `--caps fs-ro,exec`)

Verifies wasm32 builds of all 13 pure modules, the acyclic DAG, `web.compress` exclusion of `brotli`/`zstd`/`compress_req`, zero `monitor` calls in new modules, the Section 5.8 crypto allowlist, asset caps (`alien_live.js <= 4096 B` with exactly 1 inert-document template `innerHTML`; `alien_passkey.js <= 2048 B` with 0 `innerHTML`), `verify-wave8` Makefile wiring, and zero `U+2014` em dashes.

## 4. Pillar 1, Track C (Wave 8A): AlienLive

- **4.1 Architecture and Data Flow:** one session actor per `(session, mount)` owns UI state, event sequence `ev`, patch sequence `seq`, and an 8-byte CSPRNG incarnation `inst` bound to private channel `lv:<mount>:<inst>:<tag>`.
  - `GET <mount>` reserves/spawns the session, registers the incarnation (`LsRegister`), renders `#aw-live-root`, `#aw-live`, `#aw-csrf`, `/static/alien_live.js`.
  - `POST <base>/grant` checks binding, re-anchors the broker at `S.seq`, mints a grant (`stream-grant-mint-live`) for `GET /mvc/stream`.
  - `POST <base>/event` validates CSRF + schema (`live-event-check`), enforces GCRA + credits, runs pure `:handle` / `:render` / `live-tree-validate` / `live-diff` and optional `:commit`, publishes contiguous `live-patch` frames (`<= 64` ops, `<= 256 KiB` framed), replies `200 {"ev":E,"seq":S}`.
  - `GET <base>/render?inst=..` re-anchors and returns full committed top-container HTML on gaps or `mvc-resync`.
- **4.2 Pure Core Types (`lib/mvc/live_core.aln`, `lib/mvc/live_diff.aln`, pure, wasm32):**
  - Budgets: `LIVE-MAX-REGIONS = 16`, `LIVE-MAX-SLOTS = 512`, `LIVE-MAX-SLOT-BYTES = 65536`, `LIVE-MAX-REGION-BYTES = 262144`, `LIVE-MAX-RENDER-BYTES = 262144`, `LIVE-MAX-PATCH-OPS = 64`, `LIVE-MAX-PATCH-BYTES = 262144`, `LIVE-MAX-EVENT-BYTES = 4096`, `LIVE-MAX-EVENT-FIELDS = 8`, `LIVE-DEFAULT-STATE-BYTES = 32768`, `LIVE-MAX-STATE-BYTES = 262144`, `LIVE-INT-MAX = 2^53 - 1`.
  - `LiveTree -> LiveRegion -> LiveFragment`, typed `LiveAttr` (`LAttr`, `LUrl`, `LData`, `LAria`, `LBool`, `LOn`, `LField`), closed `LiveOp` (`PatchReplace`, `PatchAppend`, `PatchPrepend`, `PatchRemove`, `PatchSetAttr`, `PatchRegion`, all carrying `SafeHtmlFragment`).
  - One HTML grammar for the server validator (`live-tree-validate`, `live-body-scan` with open-element ancestor stack) and the browser clone walk: allowed tags `G`, attributes `A`, URL sinks `href`/`a` and `src`/`img`, parent/child rules (`live-child-ok-p`), structural-only `u-lv-<key>` ids, no `on*`/`style`/`srcdoc`/`srcset`/`data-lv-*` forgery.
- **4.3 Event Whitelist and Payload Schema:** the controller runs stateless `live-event-check` before touching actors (`<= 4 KiB`, `<= 8` payload fields + single `_lv_inst`, `_lv_aid`, `_lv_seq`, `_lv_a`; `LStr`/`LInt`/`LBool`/`LEnum`). The session then checks (1) `ct-eq _lv_inst inst` (`404`, no retry), (2) 16-entry `_lv_aid` replay cache (`200` cached), (3) `_lv_seq == cur-ev + 1` (else `409 {"ev":cur-ev}`; never blindly re-sent after an unknown outcome).
- **4.4 Keyed Diff Engine:** `live-diff` compares committed `LiveSnap` with the validated `LiveTree`: top-container replacement if region set/order/tag changed or a slot moved regions; `PatchSetAttr` on region attribute change; `PatchRemove` for deleted keys; `PatchRegion` on reorders or middle inserts; `PatchReplace`/`PatchSetAttr` for kept slots; `PatchAppend`/`PatchPrepend` at ends. Over-budget patches (`> 64` ops or `> 256 KiB`) collapse to region/top updates or `LivePatchResync`.
- **4.5 Wire Protocol, Channel Binding and Tenant Isolation:** `lv:<mount>:<inst>:<tag>` (`<= 61` B) carries a 12-byte hex HMAC tag under `k_live` (`aw8/live-mac`) over `(uid, sid, mount, inst)`. `LiveBinding (tenant uid auth-epoch inst)` is re-checked at mount, event, render, grant, and attach; `live-stream-cfg` wraps `MvcStreamCfg` so generic `/mvc/stream` grants and publishes never bypass `lv:` incarnation records.
- **4.6 Additive Changes to `mvc.types` and `mvc.stream`, and the New `mvc.stream_live`:** `StreamSetAttrs` (`"attrs"`, `lv:` brokers only) and `stream-op->sse-bytes-ex` (`event: live-patch`).
  - Pre-traffic `stream-broker-enable-live-ns!` (atomically purging pre-existing `lv:` state) routes all `lv:` state to the bounded `broker-ctl` lane with `LiveIncarnation` records (`'active -> 'retiring -> 'tombstoned`), per-subscriber credits (`live-sub-queue-frames = 72`, `live-ring-cap = 72`), `live-revoke-window = 256`, call-sequence replay (`LsLaneProbe` re-arming), ahead-of-broker resync (`after_seq > seq`), and prioritized writer `SubRevoked` quiescence.
- **4.7 Browser Applier (`lib/web/alien_live.js`, `<= 4,096` bytes):** attaches only inside `#aw-live-root`; CSRF-authenticated `POST <base>/grant` (`credentials: "same-origin"`, `redirect: "error"`); applies contiguous ops (`seq == Q + 1`) via one inert `createHTMLDocument('')` `<template>` parse plus the Section 4.2 allowlist clone walk; preserves focus/caret on `attrs`; falls back to `/render` on gaps/revocation; works under strict CSP / Trusted Types without `unsafe-inline` or `unsafe-eval`.
- **4.8 `deflive` Macro and the `:live` Route Clause:** `deflive` takes one `(:deps (d AppDeps))` struct, static `:services` / `:registry`, `:before`, `:guard`, `:state`, byte caps, `:tenant`, `:init`, typed `:events`, pure `:handle`, optional `:commit`, pure `:render`; the deps struct matches `defcontroller`/`defroutes`.
  - `(:live "/todo" TodoLive :as todo)` expands to mount, event, render, and grant routes under `:scope`.
  - AlienLive apps run on the H1 host (`mvc-serve*`) behind a pre-boot `BootCell` actor (`503 Starting` until `enable-live-ns!` + `live-registry-start` + `auth-flows-start` confirm `BootReady`).
- **4.9 Registry and Session Actors (`lib/mvc/live_registry.aln`, `lib/mvc/live.aln`, `--acr`):** credit-windowed registry with separate control/data lanes (`max-sessions = 512`, `max-anon-bytes <= max-total-bytes / 2`, per-tenant/per-principal caps); retiring sessions keep their key until broker quiescence (`fence_joins_retirement`), so incarnations never overlap.
- **4.10 Example and Tests:** AlienLive todo example; pure/ACR/Playwright WebKit E2E tests for keyed diffs, focus preservation, multi-tab interleaving, revocation quiescence.

## 5. Pillar 2, Track D (Wave 8B): Turnkey SaaS Auth Flows and Admin Console

- **5.1 Modules and Boundary:** pure `mvc.auth_cbor`, `mvc.auth_core`, `mvc.auth_mfa_core`, `mvc.admin_core`; ACR `mvc.auth_oidc`, `mvc.auth_flows`, `mvc.admin`; `lib/web/alien_passkey.js` (`<= 2,048` B). `af/auth-keys` derives subkeys before boot (never sent across mailboxes); `auth-flows-start` returns plain-data `AuthSvc`; `af/auth-rt` builds per-request `AuthRt`.
- **5.2 Key Schedule:** six 32-byte subkeys via `HKDF-SHA256(salt="alienweb/wave8/auth/v1", ikm=master, info=label)` (all-zero master refused): `aw8/chal-pk`, `aw8/chal-bind`, `aw8/totp-seal`, `aw8/rc-mac`, `aw8/oidc-seal`, `aw8/live-mac`. TOTP/recovery envelopes (`"AW8E" + u8(1) + u8(kid) + nonce12 + AES-256-GCM-SIV`) open under a bounded `[current, prev]` window; OIDC blobs only under the current key.
- **5.3 Tables and the Single-Use Challenge Protocol:** `(af/defauth-tables AuthTables :base-table-id 900)` defines seven tables (`base..base+6`, `base >= 10`): `auth_user`, `auth_credential`, `auth_challenge`, `auth_recovery`, `auth_identity`, `auth_session`, 48-shard `auth_counter` (Writer-checked capacity bounds for challenges and sessions).
  - Challenge `pk = 1 + u56(HMAC(k_pk, purpose, sid))`, stable `owner-tag`, fresh per-begin CSPRNG `rv` and `nonce16` bound into `bind-tag`; finish consumes the row via pinned `OpDelRow` (`RowPrecondition` on observed `(row-ver, bind-tag)`) BEFORE verifying payload bytes (no replay, no ABA).
  - Batches depending on `stepup-ok` or `pending` include `OpAssertNotExpired` on the Writer's clock; a maintenance actor sweeps expired rows in pages (`<= 200`) and repairs `dirty-gen` obligations.

### 5.4 WebAuthn Passkeys (FIDO2 Level 2 core)

- **5.4.1 Closed CBOR Subset Reader:** `mvc.auth_cbor` decodes definite-length shortest-form major types 0..5 plus `false`/`true`/`null` (`<= 64 KiB`, depth `<= 4`, `<= 64` items/container, `<= 256` items/doc, unique map keys, integers `[-2^53, 2^53 - 1]`); rejects floats, tags, indefinite lengths, trailing bytes.
- **5.4.2 Registration (`navigator.credentials.create`):** needs fresh step-up (assurance 2 when `factor-count > 0`) or initial-enrollment grace; verifies `<= 64 KiB` JSON (`parse-unique`), canonical base64url `rawId`/`id`, sealed exact `origin` (`crossOrigin` false, `topOrigin` absent), single-use `pk-reg`, `attestationObject` (`fmt = "none"`, empty `attStmt` under `'none-only`), `authData` (`rpIdHash`, `UP`, `UV` per policy, `AT`, `BS => BE`, `credIdLen` `1..1023`).
  - ES256 (`-7`) or EdDSA (`-8`) COSE key, unique `cred-hash`; then the Section 5.7 privilege-change protocol.
- **5.4.3 Authentication (`navigator.credentials.get`):** verifies `webauthn.get`, consumes `pk-auth`/`pk-unsuspend`, fetches the credential by unique `SHA-256(rawId)` from a Writer snapshot, validates `uid`/`userHandle`/`rpIdHash`/flags (`BE` immutable, `BS => BE`), checks ES256 DER or EdDSA over `authData || SHA-256(clientDataJSON)`, enforces `sign-count` monotonicity (regression -> step-up/suspend per policy), commits the counter under `RowPrecondition`, then Section 5.7.
- **5.5 TOTP MFA and Recovery Codes:**
  - 160-bit CSPRNG secret sealed with `AES-256-GCM-SIV`, `(uid, totp-gen)` in AAD; verification always evaluates `{s-1, s, s+1}` with `totp-verify-sha256(..., skew=0)` and accepts only steps strictly greater than `totp-last-step`.
  - Persistent per-user `fail-tat-ms` GCRA (default 5 burst, 1 per 60 s) commits its charge via `RowPrecondition` CAS **before** evaluating any TOTP or recovery code; success refunds only this request's charge when `totp-gen`/`rc-gen` fences hold.
  - 10 recovery codes of 80-bit base32, stored only as salted keyed HMAC digests (`gen`-pinned, invalidated when `factor-count` drops to 0).
- **5.6 OIDC Authorization Code + PKCE (S256) Social Login:** boot pins distinct per-provider HTTPS `redirect_uri`, SSRF-validated `token_endpoint`/`jwks_uri`, a zero-redirect `web.client` (`max-redirects = 0`, `max-retries = 0`, `64 KiB` cap), and an actor JWKS cache (`<= 16` providers).
  - The callback validates existence, expiry, AEAD open, `state`, and RFC 9207 `iss` **before** consuming the single-use `oidc:<id>` row, exchanges the code with `code_verifier`, verifies the ID token over pinned asymmetric algorithms, and enforces explicit `intent = link` or tenant-authoritative `email-authority` (no silent pre-account takeover).
- **5.7 Login State Machine, Step-Up and Session Rotation:**
  - Pure `auth-transition` covers signup, login, `Pending` second factor, step-up. Assurance 2 needs a non-regressed UV passkey (when `passkey-uv-is-mfa = t`) or two independent non-regressed factors (distinct class or distinct UV passkey credentials); `require-mfa = t` with `factor-count = 0` -> `enroll-only`.
  - Every login completion, step-up, signup, and privilege change draws a fresh sid (`session-rotate-data`), commits ONE `repo-write-batch-sync` pinning old `S1` non-revoked while revoking `S1` (`OpRevokeSid` + revoked `auth_session` slot + marker delete) and installing `S2`, runs `repo-revoke-sid!` + `on-revoke`, and only then releases `S2`'s cookie.
  - Sensitive batches pin `(uid, epoch)`, `stepup-ok` incarnation, non-revoked `auth_session`, `OpAssertNotExpired`. Factor/role changes (`af/auth-set-role!`) set `dirty-gen` in Batch A, run `repo-bump-user-epoch!` Barrier B, rotate the session, run `on-revoke`, clear `dirty-gen` in Batch C (maintenance repairs partial failures).
- **5.8 Crypto-Owner Co-Sign Table (Crypto-Owner Sign-Off):** **APPROVE (incl. `Q-D5`)**; allowlist enforced by `w8_static_gates_test`:
  - D1-D4: `hkdf-sha256` (6 subkeys), `hmac-sha256` (challenge `pk`, `owner-tag`, `bind-tag`), `sha256` + `ct-eq` (challenge digests).
  - D5-D12: `base64url-nopad-encode`/`-decode`, `rpIdHash` (`sha256`+`ct-eq`), `x509_crypto/{p256-verify-digest,ecdsa-sig-decode-der,p256-verify}`, `crypto/{ed25519-point-status,ed25519-verify}`, length-prefixed index `sha256`, `userHandle` `ct-eq`.
  - D13-D21: `crypto_safe/{gcm-siv256-key,aes256-gcm-siv-seal,aes256-gcm-siv-open}` (TOTP `aw8/totp/v2` with `totp-gen`, OIDC `aw8/oidc/v3`), `webauth/{totp-verify-sha256,base32-encode,pct-encode}`, `hmac-sha256` recovery digests and live channel MACs (`aw8/live/v2`), `web.oidc/*`, `sys-random-bytes`.
  - E1-E4: `web.tls_trust/load-ca-or-system`, `acr_http_pool/http-pool-request-pinned-ex`, `webauth/{url-parse,url-resolve}`, Brotli dict/xform `sha256` + `base64-decode`, E4 O(1)-memory 64 KiB chained `sha256` sidecar digest (`aw8/sidecar-digest/v1` + `h_final`).

### 5.9 Part D2: Auto-Generated `defmodel` Admin Console

- `(adm/defadmin AppAdmin ...)` declares `:deps`, `:services`, `:role`, `:before`, `:guard`, pure `:scope` (`TenantOnly | TenantGlobal | TenantNone`), `:audit-table-id`, mandatory `:step-up` (`af/auth-step-up-pins-a2`), and `:table` entries.
- `admin-registry-validate` forbids `:secret` columns in `:list`/`:search`/`:edit`; forbids pk, `:tenant-col`, or tenant-table unique columns in `:edit`; requires `:auto t` (`TableSeqPk`) for editable/deletable tables (caller-keyed are read-only in v1); requires ordered indexes for `:search` (`:global` only) and `:tenant-col`; forbids editing the audit table.
- `admin-project-row` projects only allowlisted columns; edits validate only `:edit` columns via `<n>-changeset-update-only`, require explicit `If-Match` version (rejecting `*`), pin `(tenant, row-ver, operator epoch/role, stepup-ok, OpAssertNotExpired)` in one transaction with a column-names-only audit row, and page by tenant-first keyset (`SubIndexRangeAfter`).

## 6. Pillar 3, Track E (Wave 8C): Resilient Outbound Client and Brotli

- **6.1 Part E1 Pure Core (`lib/web/client_core.aln`, pure, wasm32):**
  - Opaque `ClientPlan` defaults: 5 redirects, 2 retries, 200 ms..10 s jittered backoff, 30 s absolute timeout, 16 KiB head cap, 4 MiB body cap, 1 MiB req cap, port 443 HTTPS-only, sensitive headers stripped.
  - `https -> http` refused; cross-origin redirects force safe method, empty body, allowlisted non-sensitive headers from the previous hop's sanitized set; cross-origin `PUT`/`PATCH`/`DELETE` or `307`/`308` `POST` redirects refused.
  - Retries only `GET`/`HEAD`/`OPTIONS`/`PUT`/`DELETE` on `PoolErrConnect` (plaintext HTTP only), `PoolErrReset`, `429`/`502`/`503`/`504`, one shared budget (`attempts <= 1 + max-redirects + max-retries`). Per-origin `Breaker` (`BrClosed`/`BrOpen`/`BrHalfOpen`) uses monotonic integer ms and generation-checked `Probe` records; child `web.otel` `traceparent` spans when supplied.
- **6.2 Part E1 ACR Shell (`lib/web/client.aln`, `--acr`):** `acr_http_pool/http-pool-request-pinned-ex` enforces one absolute deadline, cumulative `1xx` + final head cap (`101` -> `PoolErrProtocol`), raw header order, typed `HttpPoolErr` (every `acr-tls-connect-opts` `nil` -> non-retried `PoolErrTlsOrConnect`).
  - Fixed topology (1 gate + `workers` actors + 1 `acr_http_pool`): pre-enqueue byte admission (`CgReserve`/`CgCancel` handoff), per-hop SSRF URL/DNS/CIDR re-validation dialing only the validated IPv4 literal, backoff timers in gate state, per-credential-scope pool partitions, operation-sequenced `CgAck` / pinned `CgAckRetire` for wedged workers, single-owner `client-stop`.
- **6.3 Part E2 Pure RFC 7932 Brotli Decoder (`lib/brotli.aln`, `lib/brotli_huff.aln`, `lib/brotli_dict.aln`, `lib/brotli_xform.aln`):** pure wasm32 modules; `brotli_dict` (Appendix A) and `brotli_xform` (Appendix B) are generated and SHA-256 self-checked by `tools/scripts/gen-brotli-dict.aln --check`.
  - Full conformance: `WBITS` 10..24 (large-window extension -> `BrotliUnsupported`), meta-block headers, simple/complex prefix codes, block switching, context maps + IMTF, stream-wide distance ring, static dictionary + 121 transforms, zero padding, trailing-byte rejection.
  - Safety (mirrors Wave 7 Section 3.6): `max-out` (`<= 64 MiB`), `max-window` (`<= 16 MiB`), `max-empty` (`<= 64`), input `<= 2^30`, pre-charged work budget `8 * len(s) + 4 * max-out + 65536`, auxiliary table cap `1,048,576` entries / 8 MiB checked before every allocation, one linearly threaded `!strbuf` outside `with-arena`.
- **6.4 Wiring Verified `br`:** `web.compress_static/static-bundle-add-precompressed-br` round-trip verifies `.br` against identity bytes with `brotli-decompress-limits` and registers byte-hashed strong tags (unverified legacy `.br` deprecated); `web.compress_req` adds opt-in `CodingBr` to `ReqDecodeCfg.allow` (default unchanged); `web.compress` never imports `brotli`.
- **6.5 Part E2 Bounded-Chunk Streaming Compression:**
  - `deflate-compress-chunk` + `web.compress_stream`: affine `!record` `CStream` (`cstream-new`, `cstream-push!` up to `65,535` B with 0..7 carried bits and per-chunk stored fallback, `cstream-finish!`), RFC 9112 `http-chunk-frame`, `compress-stream-decide` (`CompressPublic` + BREACH floor).
  - `lib/inflate_stream.aln`: resumable affine `InflateStream` (`<= 800` LOC), 32 KiB window, output/work/empty-block budgets.
  - `lib/web/compress_stream_io.aln` (`!fs`): offline `.gz` sidecars (temp write + `fdatasync` + rename, E4 digest); `compress-stream-register-sidecar` admits at boot (operator `SidecarPolicy` public prefixes, no symlinks, O(1)-memory streaming inflate whose output must match the identity file byte-for-byte, plus CRC32/ISIZE/E4 digest check) into `web.static_bundle/static-bundle-add-manifest-variant` (keeping bundle policy headers and weak variant ETags).

## 7. Threat Model

- **AlienLive XSS, cross-tenant leaks, replay, floods:** shared closed `SafeHtmlFragment` grammar (`innerHTML` only on the inert template), channel MAC + incarnations + quiescent retirement, `_lv_inst`/`_lv_aid`/`_lv_seq`, pre-actor schema gate, GCRA, credit lanes (`W8-M1`).
- **Auth replay, phishing, brute force, fixation, stale privileges:** single-use challenge rows under `RowPrecondition`, exact origin/`rpIdHash`/base64url, pre-evaluation lockout, distinct callbacks + zero-redirect OIDC client, old-sid-pinned rotation, `OpAssertNotExpired`, `dirty-gen` barriers (`W8-M2`).
- **Admin leaks, cross-tenant writes:** zero secret metadata, allowlist projection, sequence-key-only mutations, single-batch tenant + version + step-up + audit commits, fixed error texts (`W8-M3`).
- **SSRF, credential leaks, retry storms, wedged workers:** per-hop validation + literal dialing, redirect stripping, idempotent-only retries, non-retried `PoolErrTlsOrConnect`, generation-checked breakers, `CgReserve`/`CgCancel`, `CgAckRetire` (`W8-M4`).
- **Brotli bombs, streaming BREACH:** pre-charged budgets, trailing-byte rejection, byte-verified public-prefix sidecars (`W8-M5`).
- **Accepted residual:** anonymous logout revocation band exhaustion affects availability only (shards 33..48, isolated from authenticated shards 17..32).

## 8. Lean 4 Safety Models (`bench/verify/web/AlienWebWave8Safety.lean`)

- **8.1 Rules and Integrity Wiring:** Init-only Lean 4.36.0 (`make verify-wave8` in `verify:`, `0 sorry`, `0 custom axioms`), pinned by `bench/verify/web/AlienWebWave8Safety.pins`, marker `-- ALIEN-WAVE8-SAFETY-FILE v1`, explicit `#print axioms` after every public theorem, non-vacuity `wave8-witness-map` in `bench/verify/rv_pins.aln`, vectors `tests/web/w8_vectors.sexp` (`tools/scripts/gen-w8-vectors.aln --check`), negative integrity tests `tests/web/w8_verify_neg_test.aln`.
  - Landed in [`bench/verify/web/AlienWebWave8Safety.lean`](../../../bench/verify/web/AlienWebWave8Safety.lean): **294 public / 380 total** theorems.
- **8.2 W8-M1 `LivePatchSafety` (AlienLive):** closed tag/attribute/URL-sink/reserved-name rules, well-formed diff ops, incarnation/tenant isolation on delivery/attach/publish, ahead-of-broker resync, anonymous-never-blocks-authenticated reserve, separate revoke window, credit bounds, lane ack recovery, fence-joins-retirement (each with non-vacuity witnesses).
- **8.3 W8-M2 `AuthReplaySafety` (challenges, passkeys, TOTP, recovery codes, OIDC, factors, rotation):** single-use consumption and expiry, `auth-transition` assurance (regressed passkeys, distinct second factors, `require-mfa` signup), lockout monotonicity, TOTP/recovery retry fences, OIDC callback/link safety, old-sid-pinned rotation (`rotation_requires_unrevoked`), Writer-side `OpAssertNotExpired`, generation-specific `dirty-gen` clearing.
- **8.4 W8-M3 `AdminDisclosureSafety`:** secret noninterference in projections/edits/errors/audits, sequence-key mutation restriction, tenant read isolation, `If-Match` version/star rejection (`404`/`428`/`412`), no-op edit non-mutation.
- **8.5 W8-M4 `ClientRedirectSafety`:** HTTPS downgrade refusal, cross-origin stripping, retry budget and non-retryable TLS bounds, breaker transitions, `CgReserve`/`CgCancel`, duplicate `CgFree` replay, wedged-worker retirement (`wedged_free_retires`, `retire_replayed`, `wedged_counted_until_exit`).
- **8.6 W8-M5 `BrotliStreamSafety`:** outcome precedence (`limits`, header/window, work/output/aux-table, trailing bytes), affine `CStream` discipline, sidecar size and public-prefix admission, manifest header preservation.
- **8.7 Boundary Between Proof and Test:** models abstract the pure cores (assuming SHA-256/HMAC/AEAD, linked via `tests/web/w8_vectors.sexp`); wire parsing, DOM cloning, actor concurrency, repository atomicity, and encoder/decoder interop are covered by Section 10.

## 9. File Map, LOC Budgets and Phases

- **9.1 File Map and Budgets:** every new/modified `lib/**/*.aln` file stays `<= 2,000` LOC (0 ratchet entries).
  - Track C: `lib/mvc/{live_core,live_diff,stream_live,live_registry,live}.aln`, `lib/mvc/stream.aln` (`<= 1,200`), `lib/mvc/types.aln`, `lib/mvc/router.aln`, `lib/web/alien_live.js` (`<= 4,096` B).
  - Track D: `lib/mvc/{auth_cbor,auth_core,auth_mfa_core,auth_oidc,auth_flows,admin_core,admin}.aln`, `lib/mvc/{model,repo_fast,schema,prod}.aln`, `lib/db/{store,btree}.aln`, `lib/web/alien_passkey.js` (`<= 2,048` B).
  - Track E: `lib/web/{client_core,client,compress_stream,compress_stream_io}.aln`, `lib/{brotli,brotli_huff,brotli_dict,brotli_xform,inflate_stream}.aln`, `lib/deflate.aln`, `lib/web/{compress_req,compress_static,static_bundle}.aln`, `lib/acr_http_{pool,client,parse}.aln`, `tools/scripts/gen-brotli-dict.aln`.
  - Verification: `bench/verify/web/AlienWebWave8Safety.{lean,pins}`, `tests/web/w8_vectors.sexp`, `tools/scripts/gen-w8-vectors.aln`, `bench/verify/{rv_pins,run_verify}.aln`.
- **9.2 Phases:** W8.0 static gates, `BootCell` / live-ns spike (`S-8`), `http-pool-request-pinned-ex` spike (`S-5`), `verify-wave8` harness; W8.1 (Track C) AlienLive + `W8-M1`; W8.2 (Track E) `web.client`, Brotli, streaming + `W8-M4`/`W8-M5`; W8.3 (Track D part 1) passkeys, TOTP/recovery, OIDC, rotation + `W8-M2`; W8.4 (Track D part 2) `defadmin`, `SubIndexRangeAfter` + `W8-M3`; W8.5 `make verify-wave8`, `make test-web`, `make test-mvc`, hostile fuzzing, doc sync.

## 10. Test Matrix and Runner Wiring

- **10.1 Pure Suites (`--caps none --strict-types`, each at `-O1` and `-O2`; the first two also under `--gc-size 65536`):**
  - `tests/web/w8_brotli_pure_test.aln` & `tests/web/w8_stream_compress_pure_test.aln`: RFC 7932 conformance, reference vectors, work/aux budgets, trailing bytes, chunk bit-carry, inflate split-at-every-offset parity, E4 digest.
  - `tests/web/w8_client_core_pure_test.aln`: URL/SSRF, redirect stripping, retry accounting, breaker transitions, `traceparent`.
  - `tests/mvc/mvc_w8_live_pure_test.aln`: HTML grammar, ancestor-stack scan, keyed diff DOM-equivalence oracle, framing budgets, event validation, replay cache, channel MACs.
  - `tests/mvc/mvc_w8_auth_pure_test.aln`: CBOR subset + differential vs `lib/data/cbor.aln`, ES256/EdDSA software authenticator vectors, TOTP step replay, GCRA lockout, OIDC PKCE/callback, `auth-transition` table, `w8_vectors.sexp` conformance.
  - `tests/mvc/mvc_w8_admin_pure_test.aln`: registry validation, secret noninterference, keyset cursors, `If-Match`, redacted audit diffs.
- **10.2 ACR and Integration Suites (`--acr`, each at `-O1` and `-O2`; AArch64 under `qemu-aarch64` with `[SKIP] <suite>: qemu-aarch64 not found` when absent):**
  - `tests/mvc/mvc_w8_live_acr_test.aln`: registry caps, live-ns enable purge, multi-tab `live-patch`, quiescent revocation, `BootCell` boot/rollback, applier integration.
  - `tests/mvc/mvc_w8_auth_acr_test.aln`: passkey registration/login/counter regression, TOTP/recovery lockout and regeneration, OIDC mock IdP + JWKS refresh, old-sid-pinned rotation, `OpAssertNotExpired`, `dirty-gen` repair.
  - `tests/mvc/mvc_w8_admin_acr_test.aln` & `tests/mvc/mvc_w8_integrated_test.aln`: tenant-scoped CRUD + step-up + audit atomicity; combined AlienLive + Track D + Admin app.
  - `tests/web/w8_client_acr_test.aln` & `tests/web/w8_sidecar_acr_test.aln`: pinned-ex deadlines/interim heads/typed TLS errors, SSRF blocking, wedged retirement, sidecar generation/admission/`sendfile`.
  - `tests/web/fuzz_w8_hostile_test.aln` & `tests/web/w8_verify_neg_test.aln`: hostile Brotli/CBOR/event/header fuzzing; private-mirror Lean negative tests.
- **10.3 Wiring and Gates:** `tests/web/run_web_tests.aln`, `tests/mvc/run_mvc_tests.aln`, `tests/web/w8_static_gates_test.aln`, `Makefile` (`verify-wave8` in `verify:`), `make check-test-hygiene`.

## 11. Review Focus and Open Questions

- **11.1 Questions for the Crypto Owner (Co-Sign of Section 5.8), with Recorded Answers:** `Q-D1..Q-D5` (AES-256-GCM-SIV envelopes, `[current, prev]` rotation, `totp-gen` AAD, `aw8/oidc/v3` current-key opening, E4 sidecar digest) received `APPROVE`; folded into Sections 5.2, 5.5, 5.6, 5.8, 6.5.
- **11.2 Questions for Adversarial Reviewers:** resolved in Rounds 1-7 before v7.2 sign-off.
