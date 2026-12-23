# Alien OpenTelemetry Guide (`--otel` and `lib/otel/`)

First-class OpenTelemetry tracing, metrics, logs, and W3C context propagation built directly into the Alien compiler and standard library with zero external dependencies.

When tracing is not enabled (the default `--no-otel`), the compiler erases every tracing form before code generation, producing a binary with an identical executable segment, `0` extra tracing instructions, and `0 B` stripped binary size delta. When `--otel` is enabled, Alien lowers scoped spans directly to AIR-L with lock-free SPSC ring buffers, wait-free ACR green-actor sidecars, strict `!trace` capability isolation, and an opt-in pure-Alien OTLP v1.3.2 SDK supporting HTTP/Protobuf, HTTP/JSON, gzip, OTLP/gRPC over HTTP/2 (`h2c` and pinned TLS 1.3), and `AF_UNIX` relays.

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/otel/otel-bench-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/otel/otel-bench-light.svg"><img src="assets/bench/otel/otel-bench-light.svg" alt="Alien OpenTelemetry Benchmarks vs C++ and Go" width="390"></picture>
</p>

## Architecture: Two-Layer Split

Alien separates compile-time tracing primitives from the opt-in OTLP SDK so applications pay zero cost when tracing is off and pure/Wasm32 code never pulls in networking or OS dependencies.

- **Layer A (Compiler, Verifier & Native Runtime, `--otel` / `--no-otel`):**
  - **Zero-cost default (`--no-otel`):** All `with-span`, `with-span-kind`, `otel-with-ctx`, `trace-attr`, `trace-event`, `otel-span-*`, and `otel-kv-*` forms are typechecked, purity-checked, and then completely erased before AIR codegen. Stripped ELF/Wasm32 delta vs an uninstrumented build is `0 B`.
  - **Static `!trace` capability:** Tracing is an explicit capability bit. Pure modules compiled with `--caps none` cannot emit spans or mutate trace context. Metadata expressions passed to `with-span` and `otel-kv-*` are statically enforced to be pure (no side effects, no `!io`, no mutable state escapes).
  - **Scoped span-token safety:** Span tokens are lexically scoped and verified for LIFO discipline in the AIR/MIR CFG verifier (`--verify-ir`) and XAO linker (`alien-link`), rejecting forged tokens, closure captures, escaped returns, and mixed `--otel`/`--no-otel` object links.
  - **Lock-free SPSC runtime:** Under `--otel`, spans record into per-producer SPSC ring buffers (capped at `16 MiB` by default, non-blocking drop-on-full), with `64 B` per-actor OTel sidecars under `--acr --otel`, vDSO monotonic/wall clocks on Linux, and `alien_otel_after_fork` lifecycle hooks for `--lib` C-ABI embeddings.
- **Layer B (Opt-In Pure-Alien OTLP v1.3.2 SDK, [`lib/otel/`](../lib/otel/)):**
  - **Pure Core (`lib/otel/core.aln`, 6 modules):** W3C Trace Context Level 1, W3C Baggage, 26-byte binary `OtelCtx`, single-word 64-bit head/tail samplers, OTLP/Protobuf v1.3.2 encoder + partial-success decoder, OTLP/JSON v1.3.2 encoder, and bounded metrics/logs. Compiles cleanly under `--caps none --strict-types --target wasm32-unknown-unknown` (the standalone W3C round-trip demo below compiles to `75,242 B` with `--wasm-compact --wasm-strip -O2`).
  - **SDK & Exporters (`lib/otel/otel.aln`, 6 modules):** Effect-polymorphic `SyncTracerProvider`, ACR `ActorTracerProvider` batch span processor, `OTEL_*` environment configuration with protocol-aware anti-smuggling header validation, OTLP/HTTP (Protobuf, gzip, JSON), OTLP/gRPC over HTTP/2 (`h2c` and Ed25519-pinned TLS 1.3 ALPN `h2`), and `AF_UNIX` binary/line-delimited relays.
  - **Pillar Adapters (`lib/otel/adapt_{web,db,dw}.aln`, 3 modules):** Thin zero-coupling trace adapters for AlienWeb (`SERVER`/`CLIENT` spans + cross-origin baggage stripping), AlienDB (`db.system = "aliendb"`), and AlienDW (`db.system = "aliendw"`).

## Quickstart

### 1. Zero-Cost Compile-Time Spans (`--no-otel` vs `--otel`)

Instrument any function with `with-span` and `otel-kv-*`. Compile normally for zero overhead, or pass `--otel` to emit native tracing code.

```lisp
(def compute-order ((id i64) (region str)) -> i64 !trace
  (with-span "order.compute"
    (list (otel-kv-i64 "order.id" id)
          (otel-kv-str "order.region" region))
    (trace-attr (otel-kv-i64 "order.items" 3))
    (fx+ id 42)))

(def main () -> i64 (!trace !io)
  (let ((res (compute-order 100 "us-west")))
    (print (cat "result=" (str res)))
    0))
```

Compile and run with tracing erased (`0 B` overhead) or active:

```sh
# Zero-cost disabled build (default --no-otel): 0 tracing instructions, 0 OTel symbols
build/alien --lib-dir lib -O2 --file order.aln --out-elf /tmp/order_off
/tmp/order_off --call main --args '()'

# Instrumented build with IR verification (with no active provider, spans take the ~1.4 ns disabled fast path;
# activate a provider as in Example 3 to record and export spans)
build/alien --lib-dir lib -O2 --otel --verify-ir --file order.aln --out-elf /tmp/order_on
/tmp/order_on --call main --args '()'
```

### 2. Pure W3C Trace Context & Baggage (`--caps none --strict-types`)

Import `otel.core` (or `otel.context`) for 100% pure W3C `traceparent`, `tracestate`, and `baggage` parsing, normalization, and formatting across native and Wasm32 targets with zero capabilities.

```lisp
(import result :as res)
(import otel.core :as oc)

(def roundtrip-w3c ((tp str) (ts str) (bag str)) -> str
  (match (oc/otel-bundle-parse tp ts bag t)
    ((res/Err e) (cat "parse-err:" e))
    ((res/Ok b)
     (match (oc/otel-bundle-format b)
       ((res/Err e) (cat "format-err:" e))
       ((res/Ok parts) (car parts))))))

(def main () -> str
  (roundtrip-w3c
    "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
    "vendor=abc,congo=t61rcWkgMzE"
    "user=alice,tier=pro"))
```

Verify pure Wasm32 compilation with zero capabilities (`75,242 B` stripped):

```sh
build/alien --lib-dir lib --caps none --strict-types --target wasm32-unknown-unknown \
  --wasm-compact --wasm-strip -O2 --file w3c_demo.aln --out-obj /tmp/w3c_demo.wasm
```

### 3. Layer B OTLP SDK: Sync Provider & OTLP/gRPC or OTLP/HTTP Export

Use `otel.otel` to activate the Layer A ring buffer, configure sampling, drain batches, and export OTLP v1.3.2 payloads over OTLP/HTTP (`http://127.0.0.1:4318`), OTLP/gRPC (`http://127.0.0.1:4317`), `AF_UNIX`, or a named custom sink with zero `!dyn`.

```lisp
(import result :as res)
(import otel.proto_wire :as pw)
(import otel.otel :as otel)

(def print-sink ((payload str)) -> (res/Result bool str) !io
  (print (cat "exported otlp bytes=" (str (len payload))))
  (res/Ok t))

(def main () -> i64 (!trace !io)
  (let* ((res-info (otel/otel-config-resource (otel/otel-config-default)))
         (scope (pw/make-otelscope "checkout.tracer" "1.0.0" (vec) 0)))
    (match (otel/otel-sync-provider-start
             res-info scope "" 0 512 16777216 1048576 print-sink)
      ((res/Err e)
       (print (cat "provider start error: " e))
       1)
      ((res/Ok prov)
       (let ((_ (otel/otel-set-sampler prov 1 0)))
         (with-span "checkout.charge"
           (list (otel-kv-str "currency" "USD")
                 (otel-kv-i64 "amount_cents" 1999))
           (trace-attr (otel-kv-str "status" "approved")))
         (let ((_fl (otel/otel-force-flush prov 5000))
               (_sh (otel/otel-shutdown prov 5000)))
           0))))))
```

Compile with `--otel` (required to activate the runtime ring buffer; without `--otel`, `otel-sync-provider-start` returns `Err "otel-disabled"`):

```sh
build/alien --lib-dir lib -O2 --otel --verify-ir --file sdk_demo.aln --out-elf /tmp/sdk_demo
/tmp/sdk_demo --call main --args '()'   # prints: exported otlp bytes=205
```

For production OTLP/gRPC or OTLP/HTTP export with ACR background batch processing:

- **OTLP/gRPC (`lib/otel/export_grpc.aln`):** Build a validated config via `otel/otel-grpc-config-from-env` (or `otel/otel-grpc-config-from-env-pinned` with a 64-hex Ed25519 TLS pin for `https://`), then start `otel/otel-grpc-provider-start` (sync) or `otel/otel-grpc-actor-provider-start` (ACR background batch processor).
- **OTLP/HTTP (`lib/otel/export_http.aln`):** Resolve `otel/otel-config-from-env` and `otel/otel-http-opts-from-config` (or `otel/otel-http-opts-from-config-pinned`), then start `otel/otel-http-sync-provider-start` or `otel/otel-http-batch-processor-start` (supports Protobuf, gzip compression, and OTLP JSON).
- **AF_UNIX Relay (`lib/otel/export_unix.aln`):** Start `otel/otel-unix-sync-provider-start`, `otel/otel-unix-raw-sync-provider-start` (`u32le` length-prefixed binary frames), or `otel/otel-unix-batch-processor-start` (see runnable example [`examples/otel/unix_relay.aln`](../examples/otel/unix_relay.aln)).

### 4. Pillar Adapters (AlienWeb, AlienDB, AlienDW)

Each adapter is thin and opt-in, compiling cleanly under both `--otel` and `--no-otel` (activate a provider as in Example 3 to record and export spans):

```lisp
(import otel.adapt_db :as odb)

(def run-query () -> i64 !trace
  (odb/otel-db-record-rows 12)
  12)

(def main () -> i64 (!trace !io)
  (let ((rows (odb/otel-db-with-query "billing" "SELECT" "invoices" run-query)))
    (print (cat "rows=" (str rows)))
    0))
```

- **AlienWeb (`lib/otel/adapt_web.aln`):**
  - `otel-web-handle`: Extracts `traceparent`, `tracestate`, and `baggage` independently (malformed baggage never breaks trace propagation), runs the handler inside a `SERVER` span (`SpanKind = 2`) with `http.request.method`, `url.path`, and `http.response.status_code`, marks `>= 500` responses as `ERROR`, and attaches response trace headers.
  - `otel-web-inject-headers`: Injects the active trace context into outbound HTTP requests and automatically strips W3C Baggage on cross-origin calls (`same-origin = nil`).
  - `otel-web-client-span`: Wraps outbound HTTP calls in a `CLIENT` span (`SpanKind = 3`).
- **AlienDB (`lib/otel/adapt_db.aln`):**
  - `otel-db-with-query` and `otel-db-with-txn`: Wrap AlienQL queries and transactions in `CLIENT` spans (`db.system = "aliendb"`, `db.operation.name`, `db.namespace`, `db.collection.name`), paired with `otel-db-record-rows` and `otel-db-record-error`.
- **AlienDW (`lib/otel/adapt_dw.aln`):**
  - `otel-dw-with-query` and `otel-dw-with-stage`: Wrap analytical queries and pipeline stages (`scan`, `filter`, `hash_join`, `hash_agg`, `sort`) with `db.system = "aliendw"`, paired with `otel-dw-record-metrics` and `otel-dw-record-error`.

## CLI Flags, Environment Variables & Security

### Compiler Flags & Capability Rules

- **`--no-otel` (default):** Erases all tracing forms after typechecking and purity checking (`0 B` binary delta, `0` OTel runtime symbols).
- **`--otel`:** Lowers Layer A tracing forms to AIR-L and links the on-demand native OTel runtime module.
- **`--caps trace`:** Required to use tracing forms when capability restrictions are enabled; `--caps none` rejects `!trace` at compile time under both `--no-otel` and `--otel`.
- **`--verify-ir`:** Verifies lowered AIR and post-RA MIR invariants, including LIFO span-scope discipline and read-only OTel global-state and TLS guard accesses.
- **Unsupported targets fail closed:** `--freestanding`, `--wasm-embedded`, and Tier-1/Tier-2 sandboxes reject `--otel` and `alien_otel_after_fork`.

### Supported `OTEL_*` Environment Variables (`lib/otel/env.aln`)

- `OTEL_SERVICE_NAME` (default `"unknown_service"`)
- `OTEL_EXPORTER_OTLP_ENDPOINT` (default `"http://127.0.0.1:4318"` for HTTP; `"http://127.0.0.1:4317"` for gRPC)
- `OTEL_EXPORTER_OTLP_TRACES_ENDPOINT` (overrides signal-specific trace URL)
- `OTEL_EXPORTER_OTLP_PROTOCOL` (`"http/protobuf"`, `"http/json"`, `"grpc"`)
- `OTEL_EXPORTER_OTLP_HEADERS` (comma-separated `k=v`; percent-decoded strictly for env syntax, never on programmatic `OtelConfig.headers`)
- `OTEL_EXPORTER_OTLP_TIMEOUT` (milliseconds, default `10000`)
- `OTEL_TRACES_SAMPLER` (`"always_on"`, `"always_off"`, `"traceidratio"`, `"parentbased_always_on"`, `"parentbased_always_off"`, `"parentbased_traceidratio"`)
- `OTEL_TRACES_SAMPLER_ARG` (sampling ratio in `[0.0, 1.0]`, validated into exact integer parts-per-million)
- `OTEL_BSP_MAX_QUEUE_SIZE` (default `2048`), `OTEL_BSP_MAX_EXPORT_BATCH_SIZE` (default `512`), `OTEL_BSP_SCHEDULE_DELAY` (default `5000` ms), `OTEL_BSP_EXPORT_TIMEOUT` (default `30000` ms)
- `OTEL_RESOURCE_ATTRIBUTES` (comma-separated `k=v` resource attributes)
- `OTEL_SDK_DISABLED` (`"true"` / `"false"`)

### Security & Anti-Smuggling Hardening

- **Header anti-smuggling:** Both HTTP and gRPC exporters enforce `<= 32` custom headers and `<= 4,096 B` total header bytes, reject control bytes (`CR`, `LF`, `NUL`, `HTAB`, `DEL`) and leading/trailing spaces, and reject forbidden hop-by-hop/framing headers (`host`, `content-length`, `transfer-encoding`, `connection`, `upgrade`, `te`, `content-type`, `content-encoding`, pseudo-headers `:...`, plus `user-agent` and `grpc-*` on gRPC).
- **Fail-closed TLS pinning:** `https://` OTLP/HTTP and OTLP/gRPC targets require an explicit 64-hex Ed25519 certificate pin (`*-pinned` config constructors) and fail closed when unpinned.
- **Unforgeable W3C header validation:** `otel-bundle-format` always validates `ctx`, `tracestate`, and `baggage`, preventing header injection even from dynamically constructed untyped bundles.
- **Bounded memory & cardinality:** Metrics cap instruments (`<= 256`), series per instrument (`<= 2,048` including the reserved `"__overflow__"` slot), canonical key length (`<= 1,024 B`), explicit histogram bounds (`<= 128`), and exponential histogram buckets (`<= 160` per sign with automatic downscaling down to scale `-11`).

## Multi-Target & C-ABI Support

- **Linux x86-64 & AArch64:** Direct inline x86-64 disabled/mode-0 guards, zero-syscall static vDSO `clock_gettime` (with `INT64_MAX` overflow guard), lock-free SPSC rings, and full `--acr` M:N green-actor sidecar propagation.
- **macOS / iOS AArch64 & Android AArch64:** Native `clock_gettime` PAL and `--lib` C-ABI prefix/shared-runtime exports.
- **Windows x64 (`x86-64-pc-windows-msvc`):** `QueryPerformanceCounter` / `GetSystemTimePreciseAsFileTime` PAL and ABI-safe Win64 `alien_otel_after_fork` wrappers preserving non-volatile registers and `GetLastError`.
- **WebAssembly (`wasm32` / WASI):** Pure `lib/otel/core.aln` compiles under `--caps none --strict-types --target wasm32-unknown-unknown` (`75,242 B` stripped with `--wasm-compact --wasm-strip -O2` for the W3C round-trip demo above), WASI `random_get` auto-seeding, and pull-based `OtelWasmStaging` (`otel-wasm-staging-new`, `otel-wasm-flush-to-staging`, `otel-wasm-take-batch`) for zero-network browser/edge hosts.
- **C-ABI Shared Libraries (`--lib`):** Full `alien_lib_init` / `alien_lib_shutdown` BSS reset (preserving partial shard-unmap recovery state when `munmap` fails) and `alien_otel_after_fork` post-fork ring/state re-initialization.

## Module Inventory (`lib/otel/`, 15 Modules)

- **Pure Core (`--caps none --strict-types --target wasm32-unknown-unknown`, 6 modules):**
  - [`lib/otel/core.aln`](../lib/otel/core.aln): Pure Wasm32-safe re-export facade.
  - [`lib/otel/context.aln`](../lib/otel/context.aln): W3C Trace Context Level 1, W3C Baggage, and 26-byte binary `OtelCtx` codec.
  - [`lib/otel/sampler.aln`](../lib/otel/sampler.aln): Single-word 64-bit sampler packer, 50-bit `TraceIdRatioBased` (sampling on the low 50 bits of `trace_id`, distinct from the draft W3C Level 2 56-bit `r`-value proposal), 5-arm `ParentBased`, and bounded `TailPolicy` / `TailBuffer`.
  - [`lib/otel/proto_wire.aln`](../lib/otel/proto_wire.aln): OTLP/Protobuf v1.3.2 wire encoder (traces, metrics, logs), `OTEL_RAW_V1` binary codec, RFC 3629 UTF-8 sanitizer, and `PartialSuccess` decoder.
  - [`lib/otel/proto_json.aln`](../lib/otel/proto_json.aln): Strict RFC 8259 OTLP v1.3.2 JSON encoder (exact 64-bit decimal strings, lowercase hex IDs, Base64 `bytesValue`).
  - [`lib/otel/metrics.aln`](../lib/otel/metrics.aln): Counter, UpDownCounter, Gauge, Explicit/Exponential Histograms, Delta/Cumulative temporality, and `OtelCtx`-correlated logs.
- **SDK, Env & Exporters (6 modules):**
  - [`lib/otel/otel.aln`](../lib/otel/otel.aln): Top-level effectful facade re-exporting env, SDK, and HTTP/gRPC/Unix exporters.
  - [`lib/otel/env.aln`](../lib/otel/env.aln): `OTEL_*` environment configuration resolver and HTTP/gRPC anti-smuggling header validators.
  - [`lib/otel/sdk.aln`](../lib/otel/sdk.aln): `SyncTracerProvider`, ACR `ActorTracerProvider` batch span processor, `OtelWasmStaging`, and lifecycle stats.
  - [`lib/otel/export_http.aln`](../lib/otel/export_http.aln): Pure-Alien OTLP/HTTP exporter (Protobuf, gzip, JSON, retry/backoff, `PartialSuccess`).
  - [`lib/otel/export_grpc.aln`](../lib/otel/export_grpc.aln): Pure-Alien OTLP/gRPC v1.3.2 exporter over HTTP/2 (`h2c` and Ed25519-pinned TLS 1.3 ALPN `h2`, status retry/backoff, fail-closed watchdog).
  - [`lib/otel/export_unix.aln`](../lib/otel/export_unix.aln): Local `AF_UNIX` binary-framed (`u32le`) and newline-delimited relay exporter.
- **Pillar Adapters (3 modules):**
  - [`lib/otel/adapt_web.aln`](../lib/otel/adapt_web.aln): AlienWeb HTTP `SERVER`/`CLIENT` span and W3C propagation adapter.
  - [`lib/otel/adapt_db.aln`](../lib/otel/adapt_db.aln): AlienDB query/transaction span adapter.
  - [`lib/otel/adapt_dw.aln`](../lib/otel/adapt_dw.aln): AlienDW query and pipeline-stage span adapter.

## Formal Verification (Lean 4)

Four hand-written, Init-only Lean 4 specification models under [`bench/verify/otel/`](../bench/verify/otel/) formally verify the core codecs, sampler arithmetic, protobuf framing, and SPSC ring/lifecycle state machine with **214 public (248 total) theorems**, `0 sorry` and `0 sorryAx` (zero custom axioms; standard Lean foundational axioms only), and 100% `#print axioms` checking via `make verify-otel`:

- [`bench/verify/otel/OtelContextProofs.lean`](../bench/verify/otel/OtelContextProofs.lean): **28 public theorems** covering `OtelCtx` 26-byte encoding/decoding, traceparent parsing/formatting round-trips, all-zero ID rejection, and W3C flags preservation.
- [`bench/verify/otel/OtelSamplerProofs.lean`](../bench/verify/otel/OtelSamplerProofs.lean): **25 public theorems** covering single-word 64-bit sampler bit-packing, 50-bit ratio monotonicity and boundary behavior (`0` = always drop, `1_000_000` = always sample), and 5-arm `ParentBased` delegation.
- [`bench/verify/otel/OtelProtoProofs.lean`](../bench/verify/otel/OtelProtoProofs.lean): **31 public theorems** covering `OTEL_RAW_V1` header/flag validation and size bounds, inline and dynamic TLV cardinality/depth caps (`<= 8`), 64-bit protobuf varint/tag/submessage framing round-trips, and RFC 3629 UTF-8 sanitization soundness and idempotence.
- [`bench/verify/otel/OtelRingModel.lean`](../bench/verify/otel/OtelRingModel.lean): **130 public theorems** covering SPSC ring capacity/wrap-around safety, Dekker ready-byte handshakes, shard admission and retirement quiescence, active-span accounting, and shutdown/re-init invariants.

Run the full OTel test and proof gates:

```sh
make test-otel-compiler   # Layer A compiler, capability, verifier & XAO linker tests
make test-otel-runtime    # Native x86-64/AArch64/Wasm32 runtime, Clock PAL & --lib lifecycle tests
make test-otel            # Pure core (-O1/-O2), SDK, HTTP/Unix & OTLP/gRPC exporter tests
make verify-otel          # 214 public Lean 4 theorems (0 sorry, 100% #print axioms)
```

## Benchmarks & Performance

The 7-workload benchmark suite in [`bench/otel/`](../bench/otel/README.md) compares Alien against matched idiomatic C++20 (`g++ -O3 -march=native -pthread -std=c++20`), Go, and optional Rust baselines on pinned physical cores with cross-language checksums and exact W5 byte-for-byte `cmp -s` + SHA-256 verification.

- **Reproduce locally:**
  - `build/alien-run --lib-dir lib bench/otel/run_bench.aln -- --out-json bench/otel/results.json`
- **Verified highlights (`bench/otel/results.json`, median of 5 runs):**
  - **W1 (Compile-time disabled, 50M ops):** Alien `#1` at `1.79 ns/op` (`0 B` stripped binary delta, `258.6M` insns), `1.14x` faster than C++ (`2.04 ns/op`) and `1.15x` faster than Go (`2.05 ns/op`).
  - **W2a (SDK disabled, 10M spans):** Alien `#1` at `0.70 ns/span` vs C++ `1.73 ns/span` (`2.47x` faster) and Go `3.24 ns/span` (`4.63x` faster).
  - **W2b (AlwaysOff + full W3C propagation, 10M spans):** Alien `#1` at `7.00 ns/span` (`0.00 B/span` heap) vs C++ `7.26 ns/span` and Go `7.45 ns/span`.
  - **W3a-1T (Lossless 1M spans, 5/5 valid, symmetric polling):** Alien `#1` at `331.06 ns/sp` (`3.02 M/s`), `1.10x` faster than C++ (`364.22 ns/sp`) and `1.88x` faster than Go (`621.40 ns/sp`).
  - **W3a-8T (8T+1C 3a-sweep, 5/5 lossless):** Alien `#1` at `40.11 ns/sp` (`24.93 M/s`, `p=320`), tying C++ (`40.42 ns/sp`, `p=320`) within noise and `1.75x` faster than Go (`70.36 ns/sp`, `p=560`); common `p=480` matched tier (`60.16` / `60.38` / `60.50 ns/sp`) and unpaced `p=0` drops are also recorded.
  - **W3b-sat (Saturation drop-on-full, 1M spans):** Alien `#1` at `75.24 ns/sp`, `1.18x` faster than C++ (`88.89 ns/sp`) and `2.19x` faster than Go (`164.44 ns/sp`).
  - **W5 (OTLP/Protobuf v1.3.2, `115,923 B`, byte-identical SHA-256):** Alien `#1` at `23.11 us/b` (`22.15 M/s`, single-buffer `!u8-vec` + O(1) zero-copy freeze), `1.21x` faster than C++ (`27.92 us/b`) and `2.78x` faster than Go (`64.26 us/b`); freshly copied unshared strings run at `42.17 us/b` (`1.52x` Go).
  - **W6 (End-to-end HTTP/1.1 + W3C `traceparent` & nonempty `tracestate`, 40k reqs/trial; `p50`/`p99` from median-throughput trial; loopback runs carry multi-percent variance):**
    - **Off (`--no-otel` for Alien; runtime-off for C++ and Go):** Alien `#1` throughput (`433,330 req/s`, `1.18x` faster than C++ `368,371 req/s`, `2.08x` faster than Go `208,643 req/s`), `#1` `p50` (`29.35 us` vs C++ `29.63 us`), and `#1` `p99` (`66.31 us` vs C++ `72.47 us`).
    - **1% `TraceIdRatioBased`:** Alien `#1` throughput (`408,993 req/s`, `1.21x` faster than C++ `338,984 req/s`, `1.99x` faster than Go `205,651 req/s`), `#1` `p50` (`34.95 us` vs C++ `36.05 us`), `#1` `p99` (`68.62 us` vs C++ `85.75 us`), `+5.62%` delta vs `--no-otel` (lower than C++ `+7.98%`).
    - **100% `AlwaysOn`:** Alien `#1` throughput (`387,180 req/s`, `1.07x` faster than C++ `360,359 req/s`, `2.02x` faster than Go `191,896 req/s`); C++ leads `p50` (`31.95 us` vs Alien `36.70 us`) and edges `p99` (`76.31 us` vs Alien `76.76 us`) (latency Active WIP).
  - **W7a & W7b (Parked actors with `ALIEN_ACR_TC_CACHE=64`, 5/5 valid, `0` drops):** On W7a (100k detached actors), Alien uses `89.11 MiB` (`0.90 KiB/actor`, `3.13x` lower RSS than Go `279.07 MiB`) at `526.76 ns/wake` (Go `301.71 ns/wake`, single-threaded C++20 stackless coroutines `16.40 MiB` / `3.76 ns/wake`). On W7b (10k open recording spans, detached TC+slab), Alien uses `30.25 MiB` (`2.99 KiB/span`, `1.14x` lower RSS than Go `34.56 MiB`) and resumes in `639.89 ns/span` (`1.25x` faster than Go `798.92 ns/span`, vs single-threaded C++20 stackless coroutines `12.22 MiB` / `48.46 ns/span`).
  - **Proven ceilings & remaining Active WIP:** W4 (`184.48 ns/op`, `1.51x` faster than Go `278.70 ns/op`, vs C++ `150.91 ns/op`) is a PMU-verified security-contract & immutability ceiling (`~52.6 ns/op` mandatory `otel-bundle-format` header re-validation + immutable GC allocation); W7a/W7b vs single-threaded C++20 stackless coroutines reflect full preemptive actor scheduling vs raw coroutine handles; W6 100% `p50`/`p99` latency and W7a wake latency vs Go remain Active WIP. Full measurements and `perf stat` breakdowns live in [`bench/otel/results.json`](../bench/otel/results.json) and [`bench/otel/README.md`](../bench/otel/README.md).

## Further Reading

- **[OpenTelemetry Design Specification](designs/web/alien-otel-design.md)**: Complete architecture, ABI layouts, threat model, and safety invariants.
- **[Benchmark Suite & Methodology](../bench/otel/README.md)**: Workload specifications, fairness guarantees, and PMU/disassembly analysis.
- **[CLI & Tooling Reference](cli-and-tooling.md)**: Full compiler flags and native tool documentation.
- **[Verification & Security](verification-and-security.md)**: Capability model, Lean 4 verification inventory, and sandboxing.
