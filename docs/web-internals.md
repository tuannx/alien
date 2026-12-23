# AlienWeb Technical Internals, Formal Proofs, Test Suites & Full Benchmarks (`web`)

> **Looking for the developer quickstart, typed routing, `SafeHtml`, TLS 1.3 / HTTP/2 / HTTP/3, RPC, WebSockets, and live views?** Start with the **[AlienWeb User Guide](web.md)** (and **[AlienMVC Guide](mvc.md)**).

This technical appendix holds the formal Lean 4 verification inventory (`925` public theorems, `0 sorry`), full test-suite catalog, and complete benchmark & tuning breakdown extracted verbatim from [`docs/web.md`](web.md).

---

## Formal Verification

The [AlienWeb Lean 4 file](../bench/verify/web/AlienWebSafety.lean) proves **153 public theorems across 13 models** with Lean core only (no Mathlib, 0 `sorry`, 0 custom axioms; 153 `#print axioms` reports):

1. **`HtmlEscapeSafety` (10 theorems):** HTML text and JSON-script escaping, URL scheme allowlist, `u-` ID prefixing.
2. **`AlpnTlsSafety` (7 theorems):** Unique monotonic TLS write sequence, FIFO KeyUpdate, close-once supervision.
3. **`AlnrStreamSafety` (7 theorems):** Odd monotonic stream IDs, stream phase machine, `GOAWAY` freeze, credit bounds.
4. **`WebSessionProto` (3 theorems):** Session protocol duality for unary, server-stream and live-view sessions.
5. **`LiveCdcFreshness` (5 theorems):** Monotonic CDC watermarks, watermark sweep and resync convergence.
6. **`ReaderFenceLease` (5 theorems):** A pin is released only after revocation and with zero active readers.
7. **`Http1FramingSafety` (17 theorems):** HTTP/1.1 request framing as in `server.aln` (CL/TE classification, strict decimal lengths, smuggling rejections, `411` for chunked without length) and path canonicalization as in `router.aln`.
8. **`SafeHtmlStreamingSoundness` (13 theorems):** The streaming `!strbuf` escapers and URL gate in `html.aln` emit no raw specials and match `HtmlEscapeSafety` byte for byte.
9. **`WsRfc6455FramingSafety` (20 theorems):** Canonical 7/16/64-bit payload lengths, header acceptance as in `ws.aln` (RSV, reserved opcodes, control frames, masking), fragmentation, close codes, XOR mask involution, fail-closed Origin gate.
10. **`StaticBundleCspSafety` (12 theorems):** `static_bundle.aln` path safety and exact-key lookup (no traversal or decoding), `nosniff` on every branch, `no-cache` service-worker files, Profile A CSP script sources, distinct raw and compressed ETags.
11. **`DevReloadProtocolSafety` (12 theorems):** `dev_reload.aln` loopback Host/Origin allowlists, `alien-dev-v1` negotiation, monotonic revisions, atomic subscribe plus snapshot, client and inbound byte caps, Close 1000 shutdown.
12. **`ByteRangeAndRateLimitSafety` (10 theorems):** RFC 9110 single byte-range bounds (`0 <= start <= end < total`, no partial response for an empty body) and token-bucket capacity, capped refill, exact deduction and positive `retry_after` on deny.
13. **`JwtAuthAndMultipartSafety` (32 theorems):**
    - HS256 JWT acceptance (pinned `alg`, 32-byte secret floor, trusted clock, `exp`/`nbf`, MAC non-forgery), PKCE, and constant-time equality.
    - Fail-closed multipart framing and caps, filename sanitizer, non-colliding per-encoding ETags, `q=0` exclusion, traceparent version gating, and 61-bit fixnum-safe rate limiter.

Security and RFC-conformance invariants hardened across core modules:

- **`otel.aln`:** overflow-series cardinality bound, histogram saturation, traceparent versions `01` to `fe` and `tracestate` validation.
- **`auth.aln`:** 61-bit fixnum saturation in the rate limiter and a strict constant-time form-token compare.
- **`upload.aln`:** part-header control bytes, `..` across stripped bytes and RFC 2046 transport padding.
- **`static_bundle.aln`:** `q=0.` and malformed-weight exclusion and quote-aware `If-None-Match`.
- **`ws.aln`:** UTF-8-safe clamping of close reasons in control payloads.
- **`h3_server.aln` & acceptors:** Host and `Content-Length` framing consistency; all four TCP acceptors also drain correctly when an at-cap connection goes down.

They are hand-written models, not a proof of every line of the native server or of an application's policies. The Alien tests exercise the implementation separately.

With Lean 4 installed and `alien-run` on `PATH`, run the narrow proof gate from the repository root:

```bash
PATH="$PWD/build:$PATH" ./bench/verify/run_verify.aln --verify-acr-file bench/verify/web/AlienWebSafety.lean
```

The gate checks the file, runs Lean with warnings treated as errors, and audits axiom reports. A missing Lean binary is not a pass.

Additional Lean 4 proof suites across [`bench/verify/web/`](../bench/verify/web/) bring the total to **925 public / 1,170 total** theorems (`0 sorry`, zero skipped proof steps inside Lean):

- **Production-battery models ([`AlienWebWave6Safety.lean`](../bench/verify/web/AlienWebWave6Safety.lean), `make verify-wave6`):** **194** public theorems covering SSRF classification, webhook dual-key replay, telemetry cardinality, mail header CRLF safety, upload key containment, drain termination, and unified nonce allocation ([design](designs/web/alien-web-wave6-design.md)).
- **Compression, cache & rate-limit models ([`AlienWebWave7Safety.lean`](../bench/verify/web/AlienWebWave7Safety.lean), `make verify-wave7`):** **235** public (**382** total) theorems covering BREACH-safe compression and conditional responses, GCRA rate limiting, bounded S3-FIFO/TTL cache eviction, and OpenAPI secret exclusion ([design](designs/web/alien-web-wave7-design.md)).
- **Transport & range conformance models ([`AlienWebWave75Safety.lean`](../bench/verify/web/AlienWebWave75Safety.lean), `make verify-wave75`):** **49** public (**50** total) theorems covering RFC 9110 §8.6 `HEAD` framing across H1/H2/H3, RFC 9110 §14 byte ranges / `If-Range` / bounded pread slicing across LocalFs/Memory/S3, and RFC 8297 `103 Early Hints`.
- **Live, auth, admin, client & Brotli models ([`AlienWebWave8Safety.lean`](../bench/verify/web/AlienWebWave8Safety.lean), `make verify-wave8`):**
  - **294** public (**380** total) theorems across `LivePatchSafety`, `AuthReplaySafety`, `AdminDisclosureSafety`, `ClientRedirectSafety`, and `BrotliStreamSafety` ([design](designs/web/alien-web-wave8-design.md)).
  - Includes 44 kernel-checked vectors from [`tests/web/w8_vectors.sexp`](../tests/web/w8_vectors.sexp) and whole-prefix SHA-256 pinning in [`AlienWebWave8Safety.pins`](../bench/verify/web/AlienWebWave8Safety.pins).

## Test Suites

Run the consolidated AlienWeb suite via `make test-web` or `build/alien-runner web` (backed by [`tests/web/run_web_tests.aln`](../tests/web/run_web_tests.aln): **49** suites by default / `--fast`, **52** suites with `--full` adding the long fuzz and 20-seed DST stress suites, and `-j N` for parallel pure suites):

```bash
make test-web                                            # 49 default suites
make test-web WEB_TEST_ARGS="--full -j 4"                # 52 full suites
build/alien-runner web                                   # standalone no-make runner (49 default)
build/alien-runner web --full -j 4                       # standalone no-make runner (52 full)
```

Or run individual suites from the repository root. Pure suites build under `--caps none`; the others need `--acr`. Most headers also list `-O1`, `-O2` and `ALIEN_ACR_SIM_SEED` variants; keep `-O1` and `-O2` results identical.

- **[`pure_web_test`](../tests/web/pure_web_test.aln)**
  - **Covers:** Routing, HTML, middleware (JWT, cookies, CSRF, gzip), RPC projections
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/pure_web_test.aln --run main`
- **[`html_perf_test`](../tests/web/html_perf_test.aln)**
  - **Covers:** Fast escapers, URL gate, `SafeHtmlBuilder` and table renderer match the tree renderer bit for bit
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/html_perf_test.aln --run main`
- **[`auth_test`](../tests/web/auth_test.aln)**
  - **Covers:** HS256 JWT, CSRF tokens and middleware, PKCE, rate limiter
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/auth_test.aln --run main`
- **[`upload_test`](../tests/web/upload_test.aln)**
  - **Covers:** Boundary grammar, limits, content-type allowlist, filename sanitization, 1-byte chunk splits, quoted `;` in parameter values, malformed-parameter smuggling
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/upload_test.aln --run main`
- **[`upload_mem_test`](../tests/web/upload_mem_test.aln)**
  - **Covers:** Peak RSS of a 4 MiB part streamed in 1-byte feeds (under 96 MiB growth)
  - **Command:** `./build/alien --strict-types --caps fs-ro --lib-dir lib --file tests/web/upload_mem_test.aln --run main`
- **[`otel_test`](../tests/web/otel_test.aln)**
  - **Covers:** Trace Context parsing and propagation, histogram, Prometheus text, probes
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/otel_test.aln --run main`
- **[`w75_transport_rfc_test`](../tests/web/w75_transport_rfc_test.aln)**
  - **Covers:** Live H1/H2/H3 RFC 9110 8.6 `HEAD` framing (`RespHeadLen` exact length and omitted `Content-Length`), RFC 8297 `103 Early Hints` (HTTP/1.1 keep-alive, HTTP/1.0 suppression, H2 interim `HEADERS`, CR/LF and trailing-space rejection), static-bundle `Range`/`If-Range`/`416` parity and repeated `Range` lines
  - **Command:** `./build/alien --acr --strict-types -O2 --lib-dir lib --file tests/web/w75_transport_rfc_test.aln --run main`
- **[`static_bundle_range_test`](../tests/web/static_bundle_range_test.aln)**
  - **Covers:** `206`/`416` ranges, empty-asset suffix ranges, `If-Range`, br/gzip negotiation, per-encoding ETags
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/static_bundle_range_test.aln --run main`
- **[`fuzz_proto_huff_test`](../tests/web/fuzz_proto_huff_test.aln)**
  - **Covers:** Deterministic property and mutation fuzzing of Huffman, middleware, RPC, header and patch codecs
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/fuzz_proto_huff_test.aln --run main`
- **[`fuzz_ws_autobahn_test`](../tests/web/fuzz_ws_autobahn_test.aln)**
  - **Covers:** 184 Autobahn-style RFC 6455 cases (sections 1 to 7 and 9 plus upgrade handshakes), each multi-frame case run frame by frame and as one stream
  - **Command:** `./build/alien --strict-types --caps none -O2 --lib-dir lib --file tests/web/fuzz_ws_autobahn_test.aln --run main`
- **[`acr_web_test`](../tests/web/acr_web_test.aln)**
  - **Covers:** Live server, smuggling, TLS 1.3 ALPN, ALNR, CDC, leases
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/acr_web_test.aln --run main`
- **[`h3_server_test`](../tests/web/h3_server_test.aln)**
  - **Covers:** HTTP/3 admission and finalization units, live QUIC loopback, 24 multiplexed streams, `503` bound, clean stop
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/h3_server_test.aln --run xa-cli-main`
- **[`perf_http_alnr_test`](../tests/web/perf_http_alnr_test.aln)**
  - **Covers:** Buffered HTTP/1.1 and ALNR v1 response ordering over loopback
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/perf_http_alnr_test.aln --run main`
- **[`tls_perf_test`](../tests/web/tls_perf_test.aln)**
  - **Covers:** TLS request dispatch and single-owner shutdown
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/tls_perf_test.aln --out-elf tls-perf && ./tls-perf`
- **[`data_perf_test`](../tests/web/data_perf_test.aln)**
  - **Covers:** `LeaseAuthority` fast paths and fencing invariants
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/data_perf_test.aln --run main`
- **[`cdc_perf_test`](../tests/web/cdc_perf_test.aln)**
  - **Covers:** `CdcBroker` subscriber table churn, credit exhaustion, sticky gaps, resync acks, the 1,024 cap
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/cdc_perf_test.aln --run main`
- **[`r101_cdc_columns_regress_test`](../tests/web/r101_cdc_columns_regress_test.aln)**
  - **Covers:** `CdcBroker` shard columns: geometric growth, 8,194 shards with 1,024-slot capacity, eviction that keeps subscriber state
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/r101_cdc_columns_regress_test.aln --run main`
- **[`r101_web_typing_regress_test`](../tests/web/r101_web_typing_regress_test.aln)**
  - **Covers:** Deferred `SafeHtml` table pages over HTTP/1.1 and HTTP/3 in both typing modes, crash while rendering is a 500
  - **Command:** `./build/alien --acr --lib-dir lib --file tests/web/r101_web_typing_regress_test.aln --run xa-cli-main` (and again with `--strict-types`)
- **[`r101_h3_target_regress_test`](../tests/web/r101_h3_target_regress_test.aln)**
  - **Covers:** HTTP/1.1 and HTTP/3 give malformed request targets the same `400`; HTTP/3 refuses targets that are not origin-form or `OPTIONS *`, also on raw request streams with `:scheme` `ftp`
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/r101_h3_target_regress_test.aln --run xa-cli-main`
- **[`r103_cdc_evict_regress_test`](../tests/web/r103_cdc_evict_regress_test.aln)**
  - **Covers:** `CdcBroker` eviction keeps pending gaps (stale resync acks for an evicted shard are re-gapped), the same events with and without eviction over a scripted run, exit cost independent of other subscribers' saved state
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/r103_cdc_evict_regress_test.aln --run main`
- **[`ws_devhost_test`](../tests/web/ws_devhost_test.aln)**
  - **Covers:** RFC 6455 WebSocket, SSE and the Wasm dev host over live sockets
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/ws_devhost_test.aln --run main`
- **[`slice_w_dev_reload_test`](../tests/web/slice_w_dev_reload_test.aln)**
  - **Covers:** `alien-dev-v1` handshake rules, payload codec, revisions, shutdown
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/slice_w_dev_reload_test.aln --run main`
- **[`fuzz_smuggling_test`](../tests/web/fuzz_smuggling_test.aln)**
  - **Covers:** Hostile HTTP/1.1 wire bytes (CL/TE desync, obs-fold, limits) and ALNR frame fuzzing over real sockets
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/fuzz_smuggling_test.aln --run main`
- **[`dst_chaos_test`](../tests/web/dst_chaos_test.aln)**
  - **Covers:** Multi-seed chaos for TLS, admission, CDC and leases: no hangs, no FD leaks
  - **Command:** `for s in 1 42 1337 99999 314159; do ALIEN_ACR_SIM_SEED=$s ./build/alien --acr --strict-types -O2 --lib-dir lib --file tests/web/dst_chaos_test.aln --run main; done`
- **[`dst_stress_20seed_test`](../tests/web/dst_stress_20seed_test.aln)**
  - **Covers:** 20 fault-injection workload seeds per scheduler seed (half-closed sockets, slowloris, cap bursts, abrupt disconnects, garbage frames) over ALNR, dev reload, dev host and SSE; 5 scheduler seeds give 100 rounds with zero panics, FD leaks or hangs
  - **Command:** `for s in 1 7 42 1337 99999; do ALIEN_ACR_SIM_SEED=$s ./build/alien --acr --strict-types -O2 --lib-dir lib --file tests/web/dst_stress_20seed_test.aln --run main; done`
- **[`fuzz_ws_html_builder_test`](../tests/web/fuzz_ws_html_builder_test.aln)**
  - **Covers:** WebSocket, SSE, HTML builder and socket-lifecycle regressions
  - **Command:** `./build/alien --acr --strict-types --lib-dir lib --file tests/web/fuzz_ws_html_builder_test.aln --run main`
- **[`fuzz_wave5_adversarial_test`](../tests/web/fuzz_wave5_adversarial_test.aln)**
  - **Covers:** Adversarial fuzzing of proxy IP/CIDR/authority/Forwarded/hop-by-hop, H1 smuggling, Alt-Svc, OpenAPI explorer XSS, OIDC alg confusion and clock skew, multipart framing, `SafeHtml` URL/escape/16 MiB cap/fragments, and live ACR `DrainCoord`/`ProxyPool` leak reclamation
  - **Command:** `./build/alien --acr --strict-types -O2 --lib-dir lib --file tests/web/fuzz_wave5_adversarial_test.aln --run main`
- **[`webhook_pure_test`](../tests/web/webhook_pure_test.aln)**
  - **Covers:** `X-Alien-Webhook-Id` + `X-Alien-Signature` HMAC dual-key rotation, replay window, eager `ct-eq`, 5-stage SSRF URL/IP classifier (mapped-IPv4, `extra-blocked-cidrs`, >16 DNS fail-closed), overflow-safe backoff
  - **Command:** `./build/alien --strict-types --caps none --lib-dir lib --file tests/web/webhook_pure_test.aln --run main`
- **[`webhook_acr_test`](../tests/web/webhook_acr_test.aln)**
  - **Covers:** Live IP-pinned TLS delivery, fail-closed `load-ca-or-system`, `307`/`308` redirect SSRF re-check, PID-monitored two-tier `WebhookBreakerPool` (64/tenant quota + cross-tenant idle eviction), `2xx` accepted-on-headers snippet rule, dedup cache
  - **Command:** `./build/alien --acr --strict-types -O2 --lib-dir lib --file tests/web/webhook_acr_test.aln --run main`
- **[`w8_client_pure_test`](../tests/web/w8_client_pure_test.aln)**
  - **Covers:** Pure `web.client_core` config/request validation, duplicate case-folded header rejection, single cross-origin redirect invariant, sensitive-header override, and idempotent retry classifier (`-O2`, `-O1`, `--gc-size 65536`)
  - **Also checks:** Bounded 1,024-entry per-origin exact-integer breaker with eviction and probe release, IPv4-mapped IPv6 and `> 16` DNS SSRF validation, and pure gate reservation/tombstone/wedged-pinning accounting
  - **Command:** `./build/alien --strict-types --caps none -O2 --lib-dir lib --file tests/web/w8_client_pure_test.aln --run main`
- **[`w8_client_acr_test`](../tests/web/w8_client_acr_test.aln)**
  - **Covers:** Live loopback redirect chains, HTTPS-to-HTTP downgrade refusal, cross-origin stripping and sensitive override, literal/mapped/DNS SSRF on hops 1-2, post-redirect retry, distinct per-call `traceparent` spans, and per-hop breaker/probe recovery after worker crash
  - **Also checks:** Per-scope physical keys, TLS non-retry vs plaintext retry, backoff outside worker slots, retry-timer-full fallback, dead-caller reservation reap, fault-injected `CgReserved`/`CgAck`/`CgAckRetire` ring turnover, refused `CgCall` cancel handoff, slow-trickle deadlines, and idempotent `client-stop`
  - **Command:** `ALIEN_WEB_CLIENT_ALLOW_LOOPBACK_TEST=1 ./build/alien --acr --strict-types -O2 --lib-dir lib --file tests/web/w8_client_acr_test.aln --run main`
- **[`fuzz_w8_hostile_test`](../tests/web/fuzz_w8_hostile_test.aln)**
  - **Covers:** Seeded hostile inputs (5,000+ checks with reproducible seeds) across `mvc.auth_cbor` (with `lib/data/cbor` differential), Brotli/DEFLATE/`inflate_stream` bombs and chunk splits, AlienLive slot/event/replay/diff budgets, `web.client_core` SSRF/header/redirect checks, `mvc.admin_core` allowlists, and `AW8E`/OIDC framing
  - **Command:** `./build/alien --caps none --strict-types -O2 --lib-dir lib --file tests/web/fuzz_w8_hostile_test.aln --run main` (`--run report` prints per-family counts; also `-O1` and `--gc-size 65536`)
- **[`w8_static_gates_test`](../tests/web/w8_static_gates_test.aln)**
  - **Covers:** Source hygiene gates: `web.compress` never imports `brotli`, `zstd`, or `compress_req`; browser asset byte caps and forbidden sinks; every [`lib/web`](../lib/web/) and [`lib/mvc`](../lib/mvc/) file within 2,000 lines with no `static` forms or retired-directory imports; zero `monitor` calls in bounded client/live/auth/admin modules; zero `U+2014`
  - **Command:** `./build/alien --caps fs-ro --strict-types -O2 --lib-dir lib --file tests/web/w8_static_gates_test.aln --run main`

The HTTP/1.1 differential fuzzer [`fuzz_http_diff_test.aln`](../tests/web/fuzz_http_diff_test.aln) sends the same 551 adversarial wire requests to an in-process AlienWeb echo server and a Go `net/http` echo server.

Those 551 inputs (151 structured and 400 seeded random) cover malformed request lines, obs-fold, bare LF, control bytes, conflicting `Content-Length` and `Transfer-Encoding`, pipelined smuggling, and bad percent-encoding.

It fails if AlienWeb ever accepts a request Go rejects, or if both accept a request but disagree on its method or body; AlienWeb being stricter is informational. Run it with `build/alien --acr -O2 --lib-dir lib --file tests/web/fuzz_http_diff_test.aln --run xa-cli-main`; it prints `[SKIP]` without `go`.

Other Node.js end-to-end checks (need `node`; report as skipped when missing):
- [`browser_e2e_test.aln`](../tests/web/browser_e2e_test.aln), [`wasm_rpc_e2e.aln`](../tests/web/wasm_rpc_e2e.aln), [`slice_w_wasm_test.aln`](../tests/web/slice_w_wasm_test.aln), [`alienpic_e2e_test.aln`](../tests/web/alienpic_e2e_test.aln) (driving the shared thin [`desktop_e2e_shim.mjs`](../tests/web/desktop_e2e_shim.mjs))
- [`slice_w_host_test.aln`](../tests/web/slice_w_host_test.aln) (+ [`slice_w_host_shim.mjs`](../tests/web/slice_w_host_shim.mjs))

## Benchmarks and Tuning

The [published web benchmark snapshot](../bench/web/README.md) has the full rates, latency, memory, checksums and methodology. Every arm uses four workers on Linux x86-64 and every response checksum is verified on every run.

The core suite is the median of 5 runs; the 14-stack and extended suites are the median of 3. The C and Rust columns are minimal hand-written `epoll` baselines with hard-coded routes, not feature-complete stacks.

### Core suite (median of 5)

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web/web-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web/web-1-light.svg"><img src="assets/bench/web/web-1-light.svg" alt="AlienWeb W1: Dynamic JSON API (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web-2-light.svg"><img src="assets/bench/web-2-light.svg" alt="AlienWeb W3: Typed Binary RPC (RPC/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web-3-light.svg"><img src="assets/bench/web-3-light.svg" alt="AlienWeb W4: Escaped SSR HTML (pages/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web/web-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web/web-4-light.svg"><img src="assets/bench/web/web-4-light.svg" alt="AlienWeb W8a: HTTP + 10k KV (req/s)" width="390"></picture>
</p>

**Headline results (`RUNS=5` core sweep, GCC 15.2.1 `-O3`):**
- **W1 Dynamic JSON API:** **473,309 req/s** (**1.23x** C `-O3`, **2.54x** Go, **3.62x** Node; **507.2k** vs. C `438.7k` in sustained 320k interleaved A/B, **1.16x** C).
- **W3 Typed Binary RPC:** **472,139 RPC/s** (**1.13x** C `-O3`, **1.33x** Go, **1.84x** Node).
- **W4 Escaped SSR HTML:** **98,860 pages/s** default 16 KiB nursery (**1.16x** C `-O3`, **17.36x** Go) and **120,549 pages/s** at 64 KiB nursery (**1.42x** C `-O3`, **21.16x** Go, **8.11x** Node, lower `p50` and `p99` than C).
- **W8a HTTP + 10k KV:** **473,695 req/s** (**1.01x** C `-O3`, **2.37x** Go, **3.63x** Node; **509,690** vs. C `480,988` in matched sustained 320k interleaved A/B, **1.06x** C).

<details>
<summary>Full core suite benchmark table (median of 5)</summary>

- **W1: Dynamic routed JSON API:**
  - **Unit:** req/s
  - **AlienWeb (`--acr -O2`):** **473,309**
  - **C `-O3`:** 386,005
  - **Go 1.27:** 186,198
  - **Node.js v24:** 130,581
  - **AlienWeb vs. C / Go / Node:** 1.23x / 2.54x / 3.62x
- **W3: ALNR v1 unary binary RPC:**
  - **Unit:** RPC/s
  - **AlienWeb (`--acr -O2`):** **472,139**
  - **C `-O3`:** 415,990
  - **Go 1.27:** 354,644
  - **Node.js v24:** 256,819
  - **AlienWeb vs. C / Go / Node:** 1.13x / 1.33x / 1.84x
- **W4: Escaped SSR, 100-row table (16 KiB nursery):**
  - **Unit:** pages/s
  - **AlienWeb (`--acr -O2`):** **98,860**
  - **C `-O3`:** 84,906
  - **Go 1.27:** 5,696
  - **Node.js v24:** 14,873
  - **AlienWeb vs. C / Go / Node:** 1.16x / 17.36x / 6.65x
- **W4: Escaped SSR, 100-row table (64 KiB nursery):**
  - **Unit:** pages/s
  - **AlienWeb (`--acr -O2`):** **120,549**
  - **C `-O3`:** 84,906
  - **Go 1.27:** 5,696
  - **Node.js v24:** 14,873
  - **AlienWeb vs. C / Go / Node:** 1.42x / 21.16x / 8.11x
- **W8a: HTTP plus 10k in-memory KV:**
  - **Unit:** req/s
  - **AlienWeb (`--acr -O2`):** **473,695**
  - **C `-O3`:** 470,198
  - **Go 1.27:** 199,481
  - **Node.js v24:** 130,556
  - **AlienWeb vs. C / Go / Node:** 1.01x / 2.37x / 3.63x

</details>

- **Memory footprint:** AlienWeb peaks at 4.96 to 7.44 MB per workload (vs. C `-O3` 2.52 to 2.73 MB, Go 12.00 to 21.46 MB, Node.js 351.48 to 394.80 MB; C keeps lowest RSS and lower `p50` on W1/W8a).
- **W3 latency & codec path:** W3 beats C by 13.5% (`472,139` vs. `415,990` RPC/s) using direct ACR TCP hooks, packed `u56` + inline 8-byte `ALNR` v1 framing, an unpacked 1-entry unary method fast loop, and a 1 ms `ReqEnv` cache.
- **W4 SWAR escaper & N64:** default-nursery W4 beats C `-O3` by 16.4% (`98,860` vs. `84,906` pages/s), and `N64` reaches **120,549 pages/s** (**1.42x** C `-O3`, lower `p50` and `p99` at `213.9` / `558.2 us` vs. C `236.9` / `606.5 us`) with 29-bit-mask clean-run text escaping and loop-free SWAR URL verification.

### Popular web frameworks (14 stacks, median of 3)

Same load generator, request budgets, and checksums for every stack (`./bench/web/run_stacks_bench.sh`). W3 is raw-TCP only and is reported in the core suite above; Ruby rows (`*`) come from a matched `W=4` run with Ruby gems installed.

**Headline results:**
- **W1 JSON API:** **571,058 req/s** (**1.01x** Rust `-O3` with `p99` 318.6 vs. 402.9 us; **1.79x** Bun, **2.71x** Go, **5.28x** Fastify, **6.94x** aiohttp, **46.9x** FastAPI, **262x** Django).
- **W4 Escaped SSR:** **79,994 pages/s** (**1.06x** C `-O3`, lower `p99` than both C and Rust; leads every managed runtime and framework).
- **W8a HTTP + 10k KV:** **455,294 req/s** (leads every managed runtime and framework; trails bare-metal C `-O3` and Rust `-O3` at 0.82x to 0.93x).

<details>
<summary>Full 14-stack web framework benchmark table (median of 3)</summary>

- **AlienWeb-O2:**
  - **W1 JSON (req/s):** **571,058**
  - **W4 SSR (pages/s):** **79,994**
  - **W8a HTTP + KV (req/s):** **455,294**
- **C `-O3` (GCC 11.5):**
  - **W1 JSON (req/s):** 615,541
  - **W4 SSR (pages/s):** 75,236
  - **W8a HTTP + KV (req/s):** 557,202
- **Rust `-O3` (rustc 1.99):**
  - **W1 JSON (req/s):** 563,998
  - **W4 SSR (pages/s):** 88,826
  - **W8a HTTP + KV (req/s):** 516,890
- **Bun 1.3.11:**
  - **W1 JSON (req/s):** 319,158
  - **W4 SSR (pages/s):** 22,725
  - **W8a HTTP + KV (req/s):** 257,832
- **Go 1.27 `net/http`:**
  - **W1 JSON (req/s):** 210,552
  - **W4 SSR (pages/s):** 5,914
  - **W8a HTTP + KV (req/s):** 211,010
- **Node.js v24 raw:**
  - **W1 JSON (req/s):** 93,492
  - **W4 SSR (pages/s):** 14,476
  - **W8a HTTP + KV (req/s):** 75,002
- **Node.js v24 + Fastify 5:**
  - **W1 JSON (req/s):** 108,061
  - **W4 SSR (pages/s):** 14,983
  - **W8a HTTP + KV (req/s):** 101,941
- **Node.js v24 + Express 5:**
  - **W1 JSON (req/s):** 69,927
  - **W4 SSR (pages/s):** 13,427
  - **W8a HTTP + KV (req/s):** 93,446
- **Python aiohttp:**
  - **W1 JSON (req/s):** 82,291
  - **W4 SSR (pages/s):** 4,755
  - **W8a HTTP + KV (req/s):** 77,806
- **Python FastAPI + Uvicorn:**
  - **W1 JSON (req/s):** 12,185
  - **W4 SSR (pages/s):** 2,344
  - **W8a HTTP + KV (req/s):** 15,554
- **Python Flask + Gunicorn:**
  - **W1 JSON (req/s):** 2,325
  - **W4 SSR (pages/s):** 1,071
  - **W8a HTTP + KV (req/s):** 3,541
- **Python Django + Gunicorn:**
  - **W1 JSON (req/s):** 2,179
  - **W4 SSR (pages/s):** 306
  - **W8a HTTP + KV (req/s):** 2,952
- **Ruby 3.4 + YJIT, Puma + Rack `*`:**
  - **W1 JSON (req/s):** 39,112
  - **W4 SSR (pages/s):** 10,251
  - **W8a HTTP + KV (req/s):** 41,963
- **Ruby 3.4 + YJIT, Puma + Sinatra `*`:**
  - **W1 JSON (req/s):** 15,876
  - **W4 SSR (pages/s):** 7,273
  - **W8a HTTP + KV (req/s):** 20,889

</details>

AlienWeb peaks at 3.69 to 6.30 MB across all three workloads. Python is CPython 3.9.25, so treat it as a lower bound for newer Python releases.

### Extended protocols & core sweep (`RUNS=5`)

<p align="center">
  <img src="assets/charts/alienweb-protocols.svg" alt="AlienWeb Extended Protocol and Core HTTP/1.1 Benchmark Results (640px mobile-friendly)" width="640">
</p>

Matched `RUNS=5` alternating-order sweep (`W=4` workers) with exact per-round samples recorded in [`bench/web/results_protocols.json`](../bench/web/results_protocols.json) and rendered via [`bench/web/render_svg.aln`](../bench/web/render_svg.aln).

Response checksums are byte-identical across arms (except W4 Go, which emits equivalent HTML entities checked for determinism):

- **Extended protocol arms + pure-Alien HTTP/3 (leads every head-to-head arm):**
  - **W2 (TLS 1.3 + HTTP/2 JSON):** **38,511 req/s** (**1.50x** Go 1.27 median, **1.42x** less memory: `10.66` vs. `15.11 MB`, **2.12x** lower `p50`).
  - **W2b (HTTP/3 + QUIC JSON):** **29,207 req/s** (peak `31,089`, `550 us` `p50`, `13.59 MB` server RSS with pooled H3 workers).
  - **W5 (Live CDC fan-out, 1,000 subscribers):** **1,360,601 deliv/s** (**1.65x** Go median, **52.8%** lower `p99`).
  - **W5 (Live CDC fan-out, 5,000 subscribers):** **983,092 deliv/s** (**1.24x** Go median, **56.8%** lower `p99`; Go uses less RSS at 5k actors: `87.8` vs. `162.1 MB`).
  - **W6 (Web + DB MVCC, 10k rows):** **95,658 req/s** (**1.05x** Go median, lower `p99`: `917` vs. `976 us`).
  - **W7 (`wasm32-web` Browser RPC):** **49,736 req/s** (**2.64x** Node.js JSON median, **11.3x** less server memory: `7.30` vs. `82.59 MB`).
- **Core HTTP/1.1 & Binary RPC (same `RUNS=5` sweep):** leads every baseline across all four workloads, including minimal hand-written C `-O3` (**1.05x** W1, **1.04x** W3, **1.38x** default / **1.47x** N64 W4, **1.06x** W8a), Bun (**1.57x-4.04x**), Go (**1.20x-18.95x**), and Node.js (**1.77x-6.20x**).

<details>
<summary>Full extended &amp; core protocol breakdown (RUNS=5)</summary>

- **W2: TLS 1.3 + HTTP/2 JSON, 16 streams:**
  - **Unit:** req/s
  - **AlienWeb:** **38,511** (`10.66 MB`)
  - **Reference baseline:** Go 1.27: 25,601 (`15.11 MB`)
  - **AlienWeb vs. reference:** **1.50x** (1.42x less RSS)
- **W2b: HTTP/3 + QUIC JSON, 16 lanes (`h3_server`):**
  - **Unit:** req/s
  - **AlienWeb:** **29,207** (`13.59 MB`)
  - **Reference baseline:** pure-Alien client & server
  - **AlienWeb vs. reference:** pooled H3 workers
- **W5: Live CDC, 1,000 subscribers (1:1 actors):**
  - **Unit:** deliv/s
  - **AlienWeb:** **1,360,601** (`55.7 MB`)
  - **Reference baseline:** Go 1.27: 826,238 (`21.7 MB`)
  - **AlienWeb vs. reference:** **1.65x** (53% lower p99)
- **W5: Live CDC, 5,000 subscribers (1:1 actors):**
  - **Unit:** deliv/s
  - **AlienWeb:** **983,092** (`162.1 MB`)
  - **Reference baseline:** Go 1.27: 794,211 (`87.8 MB`)
  - **AlienWeb vs. reference:** **1.24x** (57% lower p99; Go lower RSS)
- **W6: AlienWeb + AlienDB MVCC (10k rows):**
  - **Unit:** req/s
  - **AlienWeb:** **95,658** (`14.0 MB`)
  - **Reference baseline:** Go 1.27: 90,823 (`13.8 MB`)
  - **AlienWeb vs. reference:** **1.05x** (lower p99)
- **W7: `wasm32-web` ALNR RPC vs. Node JSON:**
  - **Unit:** req/s
  - **AlienWeb:** **49,736** (`7.30 MB`)
  - **Reference baseline:** Node.js: 18,852 (`82.6 MB`)
  - **AlienWeb vs. reference:** **2.64x** (11.3x less server RSS)
- **W1: Dynamic JSON API (HTTP/1.1):**
  - **Unit:** req/s
  - **AlienWeb:** **446,813** (`12.81 MB`)
  - **Reference baseline:** C -O3: 426,455 / Bun: 214,105 / Go: 155,934
  - **AlienWeb vs. reference:** **1.05x** C / **2.09x** Bun / **2.87x** Go
- **W3: Typed Binary RPC (`ALNR` v1):**
  - **Unit:** RPC/s
  - **AlienWeb:** **424,172** (`7.34 MB`)
  - **Reference baseline:** C -O3: 408,012 / Go: 352,446 / Bun: 269,760
  - **AlienWeb vs. reference:** **1.04x** C / **1.20x** Go / **1.57x** Bun
- **W4: Escaped SSR HTML (100-Row Table):**
  - **Unit:** pages/s
  - **AlienWeb:** **77,308** (`9.60 MB`; `N64`: **82,319**)
  - **Reference baseline:** C -O3: 55,870 / Bun: 19,130 / Go: 4,080
  - **AlienWeb vs. reference:** **1.38x** C / **4.04x** Bun / **18.95x** Go
- **W8a: HTTP/1.1 + 10k In-Memory KV:**
  - **Unit:** req/s
  - **AlienWeb:** **421,915** (`13.87 MB`)
  - **Reference baseline:** C -O3: 396,985 / Bun: 250,393 / Go: 163,217
  - **AlienWeb vs. reference:** **1.06x** C / **1.69x** Bun / **2.58x** Go

</details>

Go emits different but equivalent HTML entities on W4 (as do Jinja2 and Ruby `CGI.escapeHTML`); each entity group is checked for run-to-run determinism. W8a exercises an in-memory KV lookup; W6 is the durable AlienDB plus lease-fence measurement.

W2 uses pooled H2 handler workers, response HPACK caching, and batched writer events; W2b shares the same pooled-worker design. W5 at 5,000 subscribers uses more memory than Go (`160.4` vs. `83.2 MB`). See the [remaining gaps](../bench/web/README.md#remaining-runtime-level-gaps).

### TechEmpower-Style 5-Endpoint HTTP + AlienDB Benchmark & Starter API

See the [TechEmpower-style benchmark](../bench/web/techempower/README.md) and the [AlienWeb benchmark overview chart](assets/charts/alienweb-benchmarks.svg) for a 5-endpoint HTTP/1.1 + database suite (`/json`, `/db`, `/queries?queries=20`, `/fortunes`, `/updates?queries=20`).

It compares AlienWeb + AlienDB against Go, Bun, Node.js, and Python + SQLite on matched `W=4` workers.

For a standalone strict-typed AlienWeb + AlienDB starter service with a built-in `--self-test`, see [`examples/web/starter_api.aln`](../examples/web/starter_api.aln).

```bash
./bench/web/run_web_bench.sh              # W1, W3, W4 (default and 64 KiB nursery), W8a
./bench/web/run_stacks_bench.sh           # 14 stacks: W1, W3, W4, W8a
RUNS=3 ./bench/web/run_extended_bench.sh  # W2, W5, W6, W7
./build/alien --acr --strict-types -O2 --lib-dir lib --file bench/web/bench_w2b_h3.aln --out-elf /tmp/w2b && /tmp/w2b  # W2b
./bench/web/profile_web.aln w1 w3 w4 w8a  # perf/strace profile of AlienWeb vs. C -O3
./bench/web/techempower/run_te_bench.aln -- /tmp/te-results.json  # 5-endpoint TechEmpower-style HTTP+DB suite
```

Benchmark prerequisites and runtime tuning:

- **Tools & methodology:** you need Go for the shared load generator and the W2, W5 and W6 baselines; every other stack is optional and a missing tool prints `[SKIP] <stack>: <tool> not found`. Compare throughput together with p50/p99 latency and peak memory, using the same worker and request budgets.
- **Worker & nursery tuning:** tune `ALIEN_ACR_WORKERS` for the standalone binary and measure `ALIEN_ACR_NURSERY_KB` on allocation-heavy pages rather than assuming a bigger nursery always wins (W4 gains 28% from 64 KiB; other workloads may not). See [ACR runtime tuning](acr.md) for the worker and nursery controls.
- **Resource budgets:** for plain HTTP, set body, socket and timeout budgets through `WebServerOpts`; do not increase them solely to meet a throughput target. The TLS entry point does not expose those options.

---
