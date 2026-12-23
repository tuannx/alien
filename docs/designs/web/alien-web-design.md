<p>
<picture>
<source media="(prefers-color-scheme: dark)" srcset="../../assets/alien-web-icon-dark.svg">
<source media="(prefers-color-scheme: light)" srcset="../../assets/alien-web-icon.svg">
<img src="../../assets/alien-web-icon.svg" alt="AlienWeb icon" width="44">
</picture>
</p>

# AlienWeb: Pure-Alien Web, Live Views & Typed RPC Server for ACR and AlienDB (`web`)

- **Status**: Draft v2.4 (unanimously approved).
- **Scope**: opt-in extension (`lib/web/`, `lib/acr_huff.aln`, `tests/web/`, `bench/web/`, `bench/verify/web/`, `docs/designs/web/alien-web-design.md`) plus isolated Phase 0 prerequisites (`lib/acr_h3.aln` QPACK Huffman, `--acr` `--caps` / `--check-contracts`).
- **Core Alien Impact**: zero bytes added to default non-ACR builds unless imported.

## 1. Motivation, Goals & Non-Goals

AlienWeb (`web`) is a 100% pure `.aln` web, XSS-safe HTML, live-view, and typed RPC server on ACR (`lib/acr_*.aln`) and AlienDB (`lib/db/*`), compiling to one static native binary.

- **Foundation:** `acr_net` (`epoll`/`io_uring`/`kqueue`, `sendfile`/`splice`), `acr_tls` (TLS 1.3 + `KeyUpdate`), `acr_http` (`SO_REUSEPORT`), `acr_h2`, `acr_quic`, `acr_h3` (`QuicH2Safety.lean`), `acr_ws`, `acr_grpc`, `acr_proto`, `acr_session` (`SessionPeer`).
- **Pure codecs & Wasm:** `--caps none` `http1`, `template`, `doc.markdown`, `uri`, `webauth`, `deflate`, `sjson`, `json`, `jtools.jsonrpc`, `graphql`, `data.protobuf`, `data.cbor`, `data.msgpack`, `sse`, `crypto`, `cidr`; `--target wasm32-unknown-unknown` (`wasm32-web`) with `export-c`, `alien_wasm_alloc`, `alien_wasm_free`, `alien_last_error`.
- **Goal 1:** `defservice` RPC declared once with `DbReadCap`/`DbWriteCap` handles, projected to in-process calls, `ALNR` v1 + `ABV1` over HTTP or multiplexed TLS 1.3, a `wasm32-web` client, and gRPC, JSON-over-HTTP + OpenAPI 3.1, JSON-RPC, GraphQL.
- **Goals 2-3:** session-typed `acr_session` graphs (`Protocol`, `protocol-dual`, `protocol-deadlock-free-p`), `acr_supervisor`, `acr_qos`, `acr_observer`; closed `HtmlNode` ADT (`RespHtml` sole safe HTML sink), `!strbuf` rendering, supervised live views with authenticated WS/SSE and commit-atomic CDC.
- **Goals 4-5:** `lib/web/data.aln` MVCC snapshot queries, bounded-retry SI writes, columnar streams; W1-W8 matched-semantics benchmarks vs Go, Node.js v24, C `-O3`, and (if installed) Bun, Rust, Erlang/OTP.
- **Non-goals:** no C/Rust/Go FFI or external proxy; no 0-RTT on non-idempotent requests; no H2/H3 server push; no untrusted code upload; no browser HTTP/3 claim (`Alt-Svc: h3`) until RFC 9001 AES-128-GCM Initial + full TLS-in-QUIC lands; no ACME client in M0/M1; static `--caps` is compile-time effect discipline, not an OS sandbox.

## 2. System Architecture

- **2.1 Pure Core vs. Impure ACR Shell & Entropy/Time Injection:** parsing, routing, middleware, HTML, live-view reducers, `ALNR` v1 / `ABV1` codecs, and OpenAPI live in `--caps none --strict-types` modules; the `--acr` shell injects `ReqEnv` (`now-unix`, `now-ms`, `csprng-nonce-32` from `getrandom`/`/dev/urandom`).
- **2.2 Modular Ownership & Repo Coordination:** `lib/acr_http.aln` is untouched; the H1/H2/TLS-split frontend lives in `lib/web/`; RFC 7541 Appendix B Huffman lives in `lib/acr_huff.aln` so `acr_h2`/`acr_h3` never depend on `lib/web/`.

## 3. ACR Protocol Architecture

- **3.1 Session-Typed Protocols (`lib/acr_session.aln`):** 6 verified `acr_session/Protocol` automata (`proto-rpc-unary`, `proto-rpc-server-stream`, `proto-rpc-client-stream`, `proto-rpc-bidi`, `proto-live-session`, `proto-data-txn` / `proto-data-stream`) modeled in `bench/verify/web/AlienWebSafety.lean`.
  - Buffered H1.1 runs inline (0 extra actors, 0 `BoundedChan`); H2 / `ALNR` v1 streams use connection-owned `StreamQueue` credit queues (default window `8` items when `<= 16`, up to `64` with explicit bounds).
- **3.2 Supervision, Admission Control, Hot Reload & Admin Control Plane:**
  - `:isolated t` and streaming/live handlers run in monitored child actors (`rt_acr_actor_catch`); inline H1.1 uses `xa-try`. Pre-commit crashes return `500`/`INTERNAL`; post-commit crashes hard-close TCP (never a forged chunked EOF), send H2 `RST_STREAM`, or `ALNR` `RESP_ERR(FIN)`.
  - Explicit `qos-charge` (`:high`/`:normal`/`:low`, `--acr-rt-qos`); `acr_reload` switches prelinked XAO versions `V -> V+1` (no code upload; canary rollback never replays committed mutations); the opt-in admin plane (`acr_observer`) binds only to a `0600` Unix socket or `127.0.0.1` (`allow-kill = nil` default).
  - Call tiers: in-process (0 copies), local ACR actor (copy or optional x86-64 `acr_linear` `mremap` for unique `>= 64 KiB` vecs), authenticated remote TLS 1.3 `ALNR` v1.

## 4. Unified Multi-Protocol Transport Layer & Security Boundaries

- **4.1 Separate Readable `ReqBody` and Writable `RespBody` (`lib/web/types.aln`):** buffered `ReqBytes`/`RespBytes` (`1 MiB` default, `4 MiB` ceiling); streaming `ReqStream`/`RespStream` (`64 KiB` chunks, `512 KiB` window, route `:max-total-bytes`, `> 64 MiB` safe); static `RespAsset` from a closed `VerifiedAsset` manifest (`sendfile(2)` on plain H1.1, `64 KiB` chunks on TLS/H2).
  - Early return: H1.1 keeps alive only if the framed body drained cleanly, else `Connection: close`; H2 `RST_STREAM(NO_ERROR)`; H3 `STOP_SENDING(H3_NO_ERROR)`; `ALNR` v1 `DRAINING_EARLY` (zero credits, `GOAWAY` on excess). `WebReq` uses slice-backed `HeaderView` (no per-header HAMT allocs).
- **4.2 Single-Owner TLS 1.3 Split, Socket Lifetime & ALPN Dispatch (`tls_split.aln`, `h2_srv.aln`):** `tls-split-consume` splits a `TLSConnection` into `TlsReadHalf` (read keys/seq only; cannot emit records or reuse write nonces) and `TlsWriteHalf` (sole serializer of `AppData`, `KeyUpdate`, alerts, `close_notify`); neither closes `fd`; `ConnSupervisor` calls `net/acr-tcp-close(fd)` and releases `budget_token` exactly once after both halves exit (`DOWN`).
  - ALPN `"h2"` -> `h2_srv.aln` (gRPC, HTTP-encapsulated `ALNR` v1, router); `"http/1.1"` -> keep-alive H1.1, RFC 6455 WS upgrade (strict `Origin` allowlist, drains decrypted `TlsReadHalf` bytes), WHATWG-sanitized SSE.
- **4.3 Phase 0 Prerequisites (Concrete & Honest):** (1) shared RFC 7541 Appendix B Huffman in `lib/acr_huff.aln` + `lib/acr_h3.aln` QPACK strict padding and `max_field_section_size` budget; (2) `--acr` support for `--caps` (`io,net,actors,fs-ro,fs,try` profiles forbidding `exec`/`jit`/`ffi`) and `--check-contracts` in `src/xa_acr_pass.aln` (x64 & AArch64); (3) `SO_REUSEPORT` multi-acceptor TLS 1.3 + 1-RTT stateless AEAD session tickets (M1).
- **4.4 Coordinated Admission Budgets, Deadlines & Normative Framing Rules:**
  - 4,096-slot socket budget: `web_max_fds (2048) + reserved_db_cluster_dns_fds (1024) <= 3840` (`>= 256` headroom); inflight `256 MiB` global, `4 MiB` per conn; `max_streams_per_conn = 64` (`128` max); `512 KiB` stream window.
  - Absolute deadlines: header `5 s`, idle `30 s`, buffered body `30 s`, unary `15 s`, streaming `:max-stream-ms 300 s`, `:idle-timeout-ms 30 s`; token bucket on H2/ALNR `RST_STREAM`/`CANCEL`/`PING` (Rapid Reset); `CONTINUATION` and header-block caps.
  - Strict RFC 9112 H1.1 (reject obs-fold, whitespace-before-colon, `TE`+`CL`, dup `CL`, bad chunks/trailers), strict RFC 9113/9114 pseudo-header order and forbidden connection headers, one authoritative response serializer.

## 5. Compiled Radix Router, Typed Extractors & Middleware

- **5.1 Two-Tier Radix Router (`lib/web/router.aln`):** static HAMT exact lookup + startup-compiled per-method radix trie with typed params (`:id<i64>`, `:slug<str>`) and wildcards (`*path`); precedence `static > typed param > wildcard`; fail-closed duplicate/ambiguous rejection; automatic `405` (`Allow`) and `HEAD`.
- **5.2 Effect-Polymorphic Middleware & Hardened Security Policies (`lib/web/mw.aln`):** `(PureMiddleware !e)` (`--caps none`) receiving `ReqEnv`:
  1. Security headers: `nosniff`, `X-Frame-Options: DENY`, `Referrer-Policy`, HSTS, nonce CSP (`form-action 'self'`).
  2. CORS: exact origin allowlist; rejects `allow-credentials = t` with `"*"`.
  3. `mw-jwt-auth`: route `JwtProfile` pins one algorithm + key-id (`PinEd25519`/`PinHs256`/`PinHs512`; header `alg` ignored), mandatory `exp`/`iss`/`aud`.
  4. `mw-session`: `__Host-` on TLS, ChaCha20-Poly1305 with `(cookie-name, key-id, expected-host)` AAD, `<= 4096 B`.
  5. `mw-csrf`: `TRACE` -> `405`; safe methods only `GET`/`HEAD`/`OPTIONS`; requires `Sec-Fetch-Site == "same-origin"` + exact `Origin` + masked constant-time HMAC synchronizer token.
  6. `mw-gzip` (non-overridable BREACH guard): never compresses with authenticated `Principal`, `Set-Cookie`, or `sensitive = t`.
  7. `mw-rate-limit`: per-acceptor striped token buckets (`429` + `Retry-After`).
  8. Static assets: closed startup `VerifiedAsset` manifest (`ETag`, `304`, `206`); mutable-dir serving waits for `openat2(RESOLVE_BENEATH)`.

## 6. XSS-Safe HTML Engine & Reactive Live Views

- **6.1 Closed `HtmlNode` ADT & End-to-End Safe HTML Boundary (`lib/web/html.aln`):** `HText`, `HElem`, `HFrag`, `HJsonScript`, `HScriptBootstrap`, rendered via `html-render-strbuf` (`!strbuf`).
  - `RespHtml` is the only dynamic HTML sink; `RespBytes`/`RespStream` reject `text/html`/`application/xhtml+xml`/`image/svg+xml` (`500`); `RespAsset` needs `:allow-html t`.
  - Closed tag/attribute allowlists (no `<script>`/`<style>`/`<iframe>`/`<svg>`/`<math>`/`on*`/`style`/`srcdoc`/`srcset`/`http-equiv`); server IDs use reserved `aw-*`; user `id`/`name` get prefix `"u-"`.
  - `html-safe-url` rejects C0/DEL and `//`/`/\`, accepting only `http://`, `https://`, `mailto:`, single-slash `/`, `./`, `../`, `#`, `?` (else `"#blocked-url"`).
  - `HJsonScript` validates `^aw-[a-z0-9_-]{1,60}$` + `sjson/decode` and escapes `<`/`>`/`&`/U+2028/U+2029; `HScriptBootstrap` takes a static manifest `asset-id` and injects `ReqEnv.csprng-nonce-32`; triple-brace `{{{...}}}` output is never accepted.
- **6.2 Reactive Live Views (`lib/web/live.aln` & `live_acr.aln`):** pure `LiveSpec` (`allowed-events`, `mount`, `handle-ev`, `handle-info`, `render`). The client gets a single-use audience-bound attach grant via cookie + CSRF; `LiveAdmissionController` atomically validates `(session_id, principal_id, view_id, origin, expiry)`, consumes the grant, and reserves a slot (`DOWN` releases).
  - WS enforces exact `Origin` (anti-CSWSH); SSE enforces full `mw-csrf`; DOM `SetAttr` patches re-run the same allowlist, `html-safe-url`, and `aw-*`/`u-` guards. Live-view RSS is reported separately from [ACR live-actor scale benchmarks](../../../bench/acr/proto_bench/README.md).

## 7. Pure-Alien RPC (`defservice`, `ALNR` v1, Projections & `wasm32-web`)

- **7.1 Service Declaration Macro (`lib/web/rpc_dsl.aln`):** `(defservice ...)` + `(defmsg ...)` generate hygienic typed codecs and projections; `:authority :read | :write` supplies minted `DbReadCap` / `DbWriteCap` after `AuthzCheck`.
- **7.2 Transport-by-Streaming-Kind Support Matrix:** in-process and raw multiplexed `ALNR` v1 (M1): unary, server, client, bidi streams; HTTP-encapsulated `ALNR` v1 and JSON-over-HTTP + OpenAPI 3.1 (M1): unary, server-stream; gRPC (Protobuf v3): unary and server-stream M1, client/bidi M2 (`h2_srv.aln`); JSON-RPC 2.0 and GraphQL (M1): unary / query+mutation (subscriptions M2); `wasm32-web` (M2): unary (`fetch`) and server/client/bidi (WS).
- **7.3 Canonical Status Codes (Exact gRPC 0..16 Parity!):** 1:1 with `lib/acr_grpc.aln`: `0 OK (200)`, `1 CANCELLED (408)`, `2 UNKNOWN (500)`, `3 INVALID_ARGUMENT (400)`, `4 DEADLINE_EXCEEDED (504)`, `5 NOT_FOUND (404)`, `6 ALREADY_EXISTS (409)`, `7 PERMISSION_DENIED (403)`, `8 RESOURCE_EXHAUSTED (429/503)`.
  - `9 FAILED_PRECONDITION (412)`, `10 ABORTED (409)`, `11 OUT_OF_RANGE (400)`, `12 UNIMPLEMENTED (501)`, `13 INTERNAL (500)`, `14 UNAVAILABLE (503)`, `15 DATA_LOSS (500)`, `16 UNAUTHENTICATED (401)`, plus `ALNR` `17 SCHEMA_MISMATCH (412, projects to gRPC 9)`.

### 7.4 Complete `ALNR` v1 Interoperable Wire Spec & Bounded `ABV1` Codec (`aln_rpc.aln`)

- **Security & auth:** raw `ALNR` v1 requires TLS 1.3 on every non-loopback / non-Unix-socket listener (cleartext non-loopback TCP rejected). Auth at connection setup (mTLS peer DER -> `Principal`, or `acr_cluster` pinned-key TLS) and/or per stream via `authorization` metadata with a pinned-algorithm `JwtProfile` bearer. Route `AuthzCheck` runs on the verified `Principal` BEFORE minting `DbReadCap`/`DbWriteCap` and BEFORE accepting deflate.
- **Mode A, HTTP-encapsulated (`POST /aln-rpc/<pkg>.<Svc>/<method>`):** `Content-Type: application/x-alien-rpc` + `x-alien-schema-hash: <15-hex-u60>` checked before streaming (mismatch -> HTTP `412` + `x-alien-rpc-status: 17`); unary body is raw `ABV1`. Server-stream bodies are records `[kind:u8 (4=STREAM_DATA | 5=STREAM_END | 3=RESP_ERR)][len:u32 LE][payload]`, so a terminal error still travels after HTTP `200` (mirrored in HTTP/2 trailer `x-alien-rpc-status`).
- **Mode B, raw 16-byte little-endian frame header:**
  - `0..3` `magic` = `0x41 0x4C 0x4E 0x52` (`"ALNR"`); `4` `version` = `1`; `5` `kind` (`1..10`).
  - `6..7` `flags`: bit 0 `FIN`, bit 1 `HAS_DEADLINE`, bit 2 `COMPRESSED_DEFLATE` (off by default; opt-in only after auth), bit 3 `CBOR_BODY` (opt-in). Any unknown bit, or a bit not permitted for `kind`, -> connection `GOAWAY(PROTOCOL_ERROR)`.
  - `8..11` `stream_id:u32`: `0` for connection frames; client streams strictly monotonic odd `1, 3, ..., 2^31-1`.
  - `12..15` `payload_len:u32 <= max_frame_bytes` (default `4 MiB`, hard ceiling `16 MiB`; `1 MiB` on `wasm32-web`).
- **Per-kind rules** (direction; `stream_id`; permitted flags, `COMPRESSED` = `COMPRESSED_DEFLATE`, `CBOR` = `CBOR_BODY`, "no flags" = `flags == 0`; payload):
  - `1 REQ_OPEN`: C->S; odd `> 0`; `FIN`, `HAS_DEADLINE`, `COMPRESSED`, `CBOR`. Payload `service_id:u32, method_id:u32, schema_hash:u60 (8B LE, top 4 bits 0), deadline_rel_ms:u32, init_s2c_items:u32 [1..1024], init_s2c_bytes:u32 [4096..max_win], <meta>, body_len:u32, body_bytes[body_len]` (exact `end == payload_len`).
  - `deadline_rel_ms` MUST be `0` when `HAS_DEADLINE=0` (route default applies) and MUST be `> 0` when `HAS_DEADLINE=1` (clamped to `[1, srv_max]`).
  - `2 RESP_OK`: S->C; odd `> 0`; `FIN`, `COMPRESSED`, `CBOR`. Payload `init_c2s_items:u32, init_c2s_bytes:u32, <meta>, body_len:u32, body_bytes[body_len]`.
  - `3 RESP_ERR`: S->C; odd `> 0`; `FIN` mandatory. Payload `code:u16 (1..17), msg_len:u16 (<= 1024), msg_utf8, detail_len:u16 (<= 4096), detail_bytes`. Sole terminal server error/cancel frame; never followed by `STREAM_END`.
  - `4 STREAM_DATA`: both; odd `> 0`; `FIN`, `COMPRESSED`, `CBOR`. Payload `body_len:u32, body_bytes[body_len]`; charges 1 item + `body_len` bytes against the peer's directional window.
  - `5 STREAM_END`: both; odd `> 0`; `FIN` mandatory. Payload `<meta>`; half-closes the sender direction; illegal after `RESP_ERR` or `FIN`.
  - `6 CANCEL`: C->S; odd `> 0`; no flags. Payload `code:u16` (default `1 CANCELLED`); the server answers `RESP_ERR(CANCELLED)`.
  - `7 CREDIT`: both; odd `> 0`; no flags. Payload exactly 8B `add_items:u32, add_bytes:u32`; overflow past `max_item_credits` / `max_stream_window_bytes` -> `GOAWAY`.
  - `8 PING` / `9 PONG`: both; `0`; no flags. Payload exactly `opaque:8B` (`PING` rate-limited per connection; `PONG` echoes).
  - `10 GOAWAY`: both; `0`; no flags. Payload `last_stream_id:u32, code:u16, msg_len:u16 (<= 256), msg_utf8`. Server `GOAWAY` splits accepted streams `<= last_stream_id` (drain) from `> last_stream_id` (never executed, safe to retry); client `GOAWAY` MUST set `last_stream_id = 0`.
- **`<meta>` (same in `REQ_OPEN`, `RESP_OK`, `STREAM_END`):** `meta_count:u16 (<= 32)` entries `(k_len:u16, k_ascii_lc, v_len:u16, v_utf8)`; keys lowercase ASCII `[a-z0-9._-]+` (`1..128 B`), values UTF-8 (`0..4096 B`, no `\r`/`\n`/`\0`), total `<= 16 KiB`.
- **Per-stream state machine:**
  - `IDLE --(C:REQ_OPEN)--> OPEN`, or directly `HALF_CLOSED_REMOTE` when `REQ_OPEN` carries `FIN`.
  - `OPEN --(C:STREAM_DATA(FIN) | C:STREAM_END)--> HALF_CLOSED_REMOTE`, then `--(S:RESP_OK(FIN) | S:RESP_ERR(FIN) | S:STREAM_DATA(FIN) | S:STREAM_END)--> CLOSED`.
  - `OPEN --(same server terminal frames)--> DRAINING_EARLY`: zero further credits; silently discard at most the exact remaining granted C->S `(item_credits, byte_credits)` until `C:STREAM_DATA(FIN)` / `C:STREAM_END` / `C:CANCEL` -> `CLOSED`; excess -> `GOAWAY(PROTOCOL_ERROR)`.
  - `OPEN | HALF_CLOSED_REMOTE | DRAINING_EARLY --(C:CANCEL)--> CLOSED`.
- **Flow control:** each stream keeps independent C->S and S->C `item_credits` / `byte_credits` windows; `STREAM_DATA` costs 1 item and `body_len` bytes; insufficient credit -> `GOAWAY(PROTOCOL_ERROR)`. Before `stream_id` reaches `2^31 - 1`, a peer sends `GOAWAY` and reconnects.
- **`ABV1` bounded codec (61-bit fixnum safe):**
  - `i64`: 8B signed LE; bits 60..63 must all be equal (`[-2^60, 2^60-1]`, else fail closed); full 64-bit ints use `(hi32, lo32)` / `bytes8` wrappers. `f64`: 8B IEEE-754 LE (`NaN` rejected in strict mode; `-0.0` kept on the wire, normalized to `+0.0` in map/index keys).
  - `bool`: 1B (`0`/`1`); `(? T)`: 1B (`0=None`, `1=Some` + `T`); `str`: `u32 len <= 4 MiB` + strict UTF-8; `bytes`: `u32 len <= max_frame_bytes`.
  - Before allocating `(list T)`, `(vec T)`, `i64-vec`, `f64-vec`: check `count <= max_items`, `count <= remaining_nodes` (zero-width element OOM), `count * min_encoded_size(T) <= remaining_bytes`, then charge `count` to `remaining_nodes` and `remaining_alloc_bytes`.
  - `struct` / `data`: fixed field order / `u16 ctor_idx < num_ctors`, built only via generated typed constructors after validating every field and refinement. Bounds: `max_depth <= 64` (iterative worklist), `max_total_nodes <= 100,000`, `max_alloc_bytes <= 32 MiB`, exact consumption (`offset == body_len`).
  - Opt-in `COMPRESSED_DEFLATE` (authenticated frames only) passes `eff_limit = min(max_frame_bytes, compressed_len * 20)` to `deflate/deflate-decompress-limit`, aborting at the absolute ceiling or the `20x` ratio cap.
- **7.5 Browser `wasm32-web` Pure-Alien RPC Client (`lib/web/wasm_rpc.aln` + `wasm_bridge.mjs`):** `export-c` `aln_rpc_encode` / `aln_rpc_decode` return `>= 0` written bytes, `<= -2` required size `-rc - 1`, `-1` error via `alien_last_error`. ~70 LOC `wasm_bridge.mjs` uses `BigInt`, frees every alloc with `alien_wasm_free` in `finally`, re-wraps `Uint8Array(memory.buffer)` after Wasm calls, `.slice()`s before `await`, caps frames at `<= 1 MiB`.
  - Verified by [`tests/web/wasm_rpc_e2e.aln`](../../../tests/web/wasm_rpc_e2e.aln), [`tests/web/browser_e2e_test.aln`](../../../tests/web/browser_e2e_test.aln) ([`desktop_e2e_shim.mjs`](../../../tests/web/desktop_e2e_shim.mjs)).

## 8. Deep AlienDB & AlienDW Integration (`lib/web/data.aln`)

- **8.1 Minting, Checking & Live Revocation of Data Authority Handles:** `DbReadCap`, `DbWriteCap`, `ColumnarStreamCap` are minted only in `lib/web/data.aln` after auth + `AuthzCheck`, pairing `(lease_id, owner_pid, tenant_id, principal_id, scope_tables, deadline_ms)` with a server-side `LeaseAuthority` entry checked on every op (`commit-si` retries only definitely uncommitted conflicts on idempotent endpoints).
- **8.2 Owner-Monitored, All-Reader-Fenced MVCC Snapshot Leases:** `acquire-snap-lease` registers `reader_pids = {owner_pid}` and `monitor`s `owner_pid`; every teardown (release, cancel, `DOWN`, TTL) revokes `lease_id` first, fences all `reader_pids` (`exit-actor` + `DOWN`), then releases the MVCC pin.
- **8.3 Commit-Atomic, Authoritative-Watermark CDC Resync (`cdc_broker.aln`):** credit-tracked broker consuming `(DbCommitBatch shard_id tx_id prev_tx_id rows)`, checking `prev_tx_id == last_applied[shard]`, sweeping `(ShardHeadTx)` watermarks for lost final commits, subscribe-first bounded resync (`S_tx >= max(last_applied[shard], target_tx)`).
- **8.4 Deterministic Simulation Testing (DST):** `tests/web/dst_web_test.aln` runs virtual time, PRNG, transport frames, and ChaosDisk under `ALIEN_ACR_SIM_SEED`, plus live multicore TCP/TLS/H2/WS stress gates.

## 9. Formal Verification Matrix (`bench/verify/web/AlienWebSafety.lean`)

`Init`-only Lean 4 (`0 sorry`, `0 admit`, `0 custom axioms`, `#print axioms` in `make verify` / `./bench/verify/run_verify.aln`):

1. `HtmlEscapeSafety` (M0): tag/attr/void/RCDATA allowlists, `aw-*`/`u-`, URL controls, `HJsonScript`, `HScriptBootstrap`.
2. `AlpnTlsSafety` (M1): disjoint `tls-split-consume` halves, `ConnSupervisor` close-once after both `DOWN`, FIFO `KeyUpdate`.
3. `AlnrStreamSafety` (M1): monotonic odd stream IDs, full state machine, directional `CREDIT` conservation.
4. `WebSessionProto` (M1/M2): unary/stream RPC, live-view, data-txn duality and deadlock-freedom.
5. `LiveCdcFreshness` (M2): per-shard `last_applied`, `ShardHeadTx` sweep, `S_tx >= max(last_applied, target_tx)`.
6. `ReaderFenceLease` (M3): `reader_pids` fencing on every teardown path.
7. Pure validators and AuthZ predicates (M0+): extracted via `--verify-native` / `--verify` (non-ACR builds).

## 10. Head-to-Head Benchmark Suite & Optimization Protocol (`bench/web/`)

- **10.1 Strict Fairness & Reproducibility Contract:** median of `>= 5` alternating runs after warmup, `W = 4` workers, real binaries (explicit `[SKIP]` for absent tools), same-wire vs cross-format arms separated, dynamic non-cacheable routes.
- **10.2 Benchmark Matrix (W1-W8):** `W1` routed JSON (H1.1 vs Go/Node/C); `W2a/W2b` `h2c` and TLS 1.3 ALPN `h2`; `W3a/W3b/W3c` typed RPC (`ALNR` v1 vs C/Go gRPC, JSON-RPC, local); `W4` escaped SSR (100 adversarial rows); `W5` WS/live fan-out (1k-2k sessions, KiB/session); `W6` HTTP/3 over QUIC; `W7` TLS 1.3 keep-alive and 1-RTT resumption; `W8` Web + RPC + DB (`W8a` `:memory:`, `W8b` buffered WAL, `W8c` `fdatasync` vs SQLite3).
- **10.3 Optimization Iteration Loop:** profile trailing rows (`perf stat`, `alien-flamegraph`), apply general optimizations (slice views, `!strbuf`, batching, sharding), re-verify `-O1 == -O2 == GC64K` and security gates, iterate until matching/beating baselines or documenting a measured hardware ceiling.

## 11. Modular File Layout (Wave R0 Compliant), OSS Hygiene & Phased Delivery

- **Caps:** every `lib/**/*.aln <= 2,000` LOC (target `300-850`), functions `<= 150` LOC, zero new `size_ratchet.sexp` waivers, zero em dashes/tables, `STRICT_IP_HITS = 0`.
- **27 `lib/web/*.aln` modules + `lib/acr_huff.aln`:** pure (`--caps none`) `acr_huff`, `web/{types,proto,router,mw,auth,oidc,html,sse,ws,upload,static_bundle,otel,openapi,aln_rpc,rpc_dsl,live}`; `--acr` `web/{tls_split,server,h3_server,unified,proxy,rpc_net,live_acr,dev_host,dev_reload,data}`; `wasm32-web` `web/wasm_rpc.aln` + `wasm_bridge.mjs`.
- **Milestones:** **M0** Phase 0 prereqs (`acr_huff`, `--acr --caps/--check-contracts`, pure core, `HtmlEscapeSafety`); **M1** unified H1/H2/TLS/WS/SSE/ALNR/gRPC server (`AlpnTlsSafety`, `AlnrStreamSafety`, `WebSessionProto`, W1-W3/W6-W7); **M2** SSR, live views, gRPC client/bidi, `wasm32-web` (`LiveCdcFreshness`, W4-W5); **M3** `LeaseAuthority`, DST, `ReaderFenceLease`, W8.

## Higher-Level Application Layer: AlienMVC (`mvc`)

Full-stack CRUD, forms, migrations, jobs, and cross-platform live sync on `web` (without weakening `SafeHtml` or session/CSRF guarantees): [AlienMVC User Guide](../../mvc.md), [AlienMVC Design](alien-mvc-design.md), [Universal AlienMVC Design](alien-mvc-universal-design.md), [Alien App Builder Guide](../../app-builder.md).
