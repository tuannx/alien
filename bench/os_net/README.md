# AlienOS Networking v3 Comparative Benchmarks (`bench/os_net/`)

Reproducible, apples-to-apples benchmark suite for AlienOS Networking v3 (`lib/os/net_*.aln`), implementing Sections 8.1 and 8.2 of [`docs/designs/os/alien-os-networking-v3-design.md`](../../docs/designs/os/alien-os-networking-v3-design.md).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/bench/os/os-net-1-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../../docs/assets/bench/os/os-net-1-light.svg">
    <img alt="AlienNet v3 Suites 1-3 Throughput" src="../../docs/assets/bench/os/os-net-1-light.svg" width="390">
  </picture>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/bench/os/os-net-2-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="../../docs/assets/bench/os/os-net-2-light.svg">
    <img alt="AlienNet v3 Suite 4 Memory and Wasm Bundles" src="../../docs/assets/bench/os/os-net-2-light.svg" width="390">
  </picture>
</p>

## Reproducing

- Run the pure-Alien harness end-to-end (compiles Alien `-O2` binaries, Wasm32 + JS bridge bundles, and C/Rust/Go baselines, pins execution via `taskset -c ${ALIEN_BENCH_CPU:-0}`, runs fail-closed 3-round median measurements validating `ok_iters == iters` on every round, asserts `tx_pkts == 5301` on `lwIP` and `smoltcp` and exact full-packet SHA-256 + `wire_hdr` + `tag` `--verify-vec` parity on QUIC without overwriting outputs on any comparator error, probes every native binary uniformly via `smaps_probe`, writes [`results.json`](results.json) atomically, and renders the four responsive Light/Dark SVGs):
  - `build/alien-run --lib-dir lib bench/os_net/run_bench.aln`
  - Or via Make: `make bench-aliennet`
- Verify freshness of checked-in SVGs and README numbers against [`results.json`](results.json):
  - `build/alien-run --lib-dir lib bench/os_net/run_bench.aln --check`
- All Alien binaries compile with `build/alien -O2` keeping every `os.net_access`, `K17`, RFC 5961, HPACK, QPACK, TLS 1.3, and QUIC v1 check active. Alien ELFs are already emitted stripped (`strip_noop: true`, so `unstripped_bytes == stripped_bytes`).
- C baselines (including zero-alloc custom-pbuf `lwIP 2.2.0` with matched RX payload copy + immediate `tcp_ack_now`, `llhttp v9.2.1`, `nghttp2 v1.64.0`, `ls-qpack v2.6.1`, `c_loopback_ring.c`, and OpenSSL `c_openssl_bio.c` / `c_openssl_quic_1rtt.c`) compile directly from source with `gcc -O3 -march=native -DNDEBUG`, Rust baselines (`smoltcp v0.12.0` with `set_ack_delay(None)` and `rust_loopback_ring.rs`) compile with `rustc -C opt-level=3 -C target-cpu=native`, and Go baselines compile with `go build -ldflags="-s -w"`.
- Optional unfetched external comparators (`httparse`, `h2`, `x/net/http2`, `h3`, `mbedTLS`, `rustls`, `libcurl+OpenSSL`, `reqwest+rustls`) probe local install paths, print `[SKIP]`, and record `"status": "unavailable"` in [`results.json`](results.json) (never fabricated). See `tools/scripts/setup-deps.sh` for SHA-256 pinned optional versions.

## Pairing Matrix Discipline (Sections 8.1 and 8.2)

Every row in [`results.json`](results.json) declares `id`, `status`, `role`, `io_boundary`, `exercised_features`, `included_artifacts`, and `metrics`:

- **Matched ranked pairs across Suites 1-3:** Only workloads performing equivalent operations are ranked head-to-head:
  - Suite 1a IPv4/TCP userspace ring on dual-stack stacks (`alien_os_net_dualstack_ring` vs `c_lwip_ring` [`lwIP 2.2.0` `NO_SYS=1` custom `pbuf` + RX payload copy + `tcp_ack_now`, `tx_pkts = 5301` asserted] and `rust_smoltcp_ring` [`smoltcp 0.12.0` with `set_ack_delay(None)`, `tx_pkts = 5301` asserted]): all three execute 40+payload B IPv4+TCP RX delivery, non-fragmented IPv4 + src/dst IP + port + sequence/window validation, RX payload copy/consume, and exact 1-ACK-per-segment wire emission (`5301` TX packets = 1 SYN-ACK + 5,300 segments; Alien refreshes live authority per segment on a pre-accepted `WireRing` slot while lwIP/smoltcp also perform PCB/socket lookup inside `ip4_input`/`iface.poll`).
  - Suite 1b in-broker provenance loopback ring (`alien_os_net_loopback` vs matched `c_loopback_ring` and `rust_loopback_ring`): all three time the identical steady-state `key56` fast path (verifying steady-state provenance fixed point, 64 KiB queue bound, 56-bit identity key, timestamp range, and 64 B / 1,220 B payload copy, with cold fallback to full lease/NS7/NS8/`os_acc_hwm_recv` admission; timed fixtures use zero leases and fixed-point provenance).
  - Suite 2 HTTP/1.1 12-header allocating codec (`alien_os_net_http1_codec` vs `go_net_http`).
  - Suite 2 HTTP/1.1 12-header zero-alloc response span parser (`alien_os_net_http1_span_parse` vs `c_llhttp`, compact `<= 8,449 B` / `vl <= 4,095 B` packed spans with exact fallback to the unpacked RFC 9110 reference parser on special headers).
  - Suite 2 HTTP/2 12-header HPACK Huffman + 16 KiB DATA codec (`alien_os_net_h2` vs `c_nghttp2`, poisoning and verifying decoded output bytes every iteration plus full 16 KiB comparison).
  - Suite 3 TLS 1.3 16 KiB record seal-only (`alien_os_net_tls_native_record_16k_seal` vs `c_openssl3_bio_record_16k_seal_only`).
  - Suite 3 TLS 1.3 16 KiB record seal + open (`alien_os_net_tls_native_record_16k_seal_open` vs `c_openssl3_bio_record_16k_write_read`).
  - Suite 3 QUIC v1 1-RTT 1,200 B payload packet protection (`alien_os_net_quic_1rtt_1200b_seal_open` vs `c_openssl3_quic_1rtt`, live `--verify-vec` exact token parity asserted by `run_bench.aln` directly through the timed epoch-key seal + TX/RX HP unmask + open path on full 1,229 B protected packet SHA-256 `181222408e9e15679334a858d9abad121a32e1ac01bc554e103f7cec39ed41bd`, wire header `4353525633534349440cea148c`, and GCM tag `3b0d9d9a19d0f8be21ed45712b4b491c`, OpenSSL `3.5.9` verified via `pkg-config`).
- **Standalone unmatched scopes (`role = "standalone-*"`, unranked reference comparisons):**
  - Suite 2 HTTP/3 (`alien_os_net_h3` vs `c_ls_qpack`, both `standalone-codec`): Alien emits static non-Huffman QPACK literals (`h3_qpack_static_non_huffman`) while `ls-qpack` uses Huffman + encoder history (`h3_qpack_huffman_history`).
  - Suite 3 TLS 1.3 handshakes (`standalone-tls-handshake`): Alien's PQ PIN-verified handshakes are reported separately from OpenSSL's two-sided `SSL_VERIFY_PEER` pair.
  - Suite 4 OS-kernel-socket processes (`T2-host-v2`, `go_net_http_proc`, `c_openssl3_bio_proc`, `c_loopback_v6_proc`) are uniformly probed via `smaps_probe` at `PTRACE_EVENT_EXIT`.
- **Userspace-ring profiles & stub diagnostic:** `T1-TLS-Live` is qualified via `tls-sans-io-port-v2-live-p`. Stub-only `T1-TLS` is isolated as `"role": "stub_overhead_only"`.
- **Wasm32 + JS bridge bundles (`io_boundary = "wasm-fetch-bridge"`):** `T3-Wasm-prod` and `T3-Wasm-browser-v2` report exact matched totals (`stripped .wasm + web_net_bridge.mjs`, raw and gzipped).

## Latest Measured Results (`bench/os_net/results.json`)

### Suite 1: L2/L3 + TCP/IP Packet Throughput & Loopback

- **1a. IPv4/TCP Userspace Ring on Dual-Stack Stacks (`userspace-ring`, `ranked-userspace`, `ok_iters = 2000/2000`, 3-round median):**
  - **Alien `os.net_native_dualstack` + `os.net_tcp_srv` (zero-alloc affine wire-packet ring, live authority refresh, non-fragmented IPv4 src/dst IP + ports + RFC 5961 + RX payload copy + full 40 B IPv4+TCP ACK):**
    - 64 B segment: **8.99M seg/s** (p50 `0.080 us`, p95 `0.081 us`, p99 `0.081 us`, `548.6 MiB/s`)
    - 1,220 B segment: **8.00M seg/s** (p50 `0.090 us`, p95 `0.091 us`, p99 `0.091 us`, **`9,303.4 MiB/s`**)
  - Optional comparators `c_lwip_ring` (`lwIP`) and `rust_smoltcp_ring` (`smoltcp`): `[SKIP]` (`unavailable`)
- **1b. Provenance Loopback Ring (`in-broker-loopback`, `ranked-loopback`, identical general `key56` + `qb + plen <= 65536` steady-state fast path + payload copy across Alien, C11, and Rust, `ok_iters = 20000/20000` = 2,000 batches x 10 ops):**
  - **Alien `os.net_loopback` (`loopback-ring-step-req!` + payload copy):**
    - 64 B payload: `82.81M msg/s` (p50 `0.009 us`, p95 `0.009 us`, p99 `0.009 us`, `5,054.2 MiB/s`)
    - 1,220 B payload: **`48.72M msg/s`** (p50 `0.016 us`, p95 `0.017 us`, p99 `0.018 us`, **`56,681.0 MiB/s`**)
  - **C11 `-O3 -march=native` (`c_loopback_ring.c`, matched general fast path, stripped `14.7 KiB`):**
    - 64 B payload: `92.08M msg/s` (p50 `0.007 us`, p99 `0.007 us`, `5,620.3 MiB/s`)
    - 1,220 B payload: `45.92M msg/s` (p50 `0.018 us`, p99 `0.024 us`, `53,425.4 MiB/s`)
  - **Rust `-O3 -C target-cpu=native` (`rust_loopback_ring.rs`, matched general fast path, stripped `373.4 KiB`):**
    - 64 B payload: `66.71M msg/s` (p50 `0.011 us`, p99 `0.012 us`, `4,071.7 MiB/s`)
    - 1,220 B payload: `45.40M msg/s` (p50 `0.018 us`, p99 `0.018 us`, `52,827.8 MiB/s`)
  - **Comparison:** Alien takes **#1** on 1,220 B vs both C11 `-O3` (**1.06x** median, **1.12x** p50) and Rust `-O3` (**1.07x** median, **1.12x** p50), and beats Rust `-O3` on 64 B by **1.24x**. On 64 B vs C11 `-O3`, Alien trails at `0.90x` (`Active WIP (optimization in progress)`).
- **1c. OS-Kernel IPv6 `::1` Socket Reference (`os-kernel-socket`, `standalone-process-only`, C `-O3 -march=native`):**
  - 64 B round-trip: `212.5k ops/s` (p50 `4.376 us`, p99 `7.181 us`, `25.9 MiB/s`)
  - 1,220 B round-trip: `202.4k ops/s` (p50 `4.627 us`, p99 `7.762 us`, `471.0 MiB/s`)

### Suite 2: Pure HTTP/1.1, HTTP/2 & HTTP/3/QPACK Codecs (`in-memory-codec`)

- **HTTP/1.1 12-Header Request Build + Response Parse (`ranked-codec`, matched 1-to-1 allocating codec, pre-parsed URL):**
  - **Alien `os.net_http1_codec`:** **417.6k ops/s** (p50 `2.303 us`, `ok_iters = 2000/2000`)
  - **Go `net/http` (`-ldflags="-s -w"`):** `120.5k ops/s` (p50 `6.460 us`)
  - **Ratio (#1 vs Go `net/http`):** Alien is **3.47x faster** than Go `net/http`.
- **HTTP/1.1 12-Header Zero-Alloc Response Span Parser (`ranked-codec`, matched 1-to-1 response parse + 12-header span extraction):**
  - **Alien `os.net_http1_codec` (`os-net-http1-codec-parse-spans-packed!`, `-O2`, `zero_alloc_swar_simd_spans`, `rfc9110_strict`):** **`3.80M ops/s`** (p50 `0.221 us`, `ok_iters = 2000/2000`)
  - **C11 `llhttp` v9.2.1 (`-O3 -march=native -DNDEBUG`, `llhttp_execute`):** `2.95M ops/s` (p50 `0.300 us`, stripped `66.7 KiB`)
  - **Ratio (#1 vs C11 `llhttp`):** Alien is **1.29x faster** than C11 `llhttp`.
- **HTTP/2 12-Header HPACK Huffman + 16 KiB DATA Frame (`ranked-codec`, matched RFC 7541 Appendix B Huffman encode + decode + poisoned payload verify):**
  - **Alien `os.net_h2` + `os.net_h2_huff` (`-O2`, `h2_hpack_huffman`, `rfc9113_strict`):** **`350.1k ops/s`** (p50 `2.765 us`, `5,470.9 MiB/s`, `ok_iters = 2000/2000`)
  - **C11 `nghttp2` v1.64.0 (`-O3 -march=native -DNDEBUG`, compiled directly from HPACK C sources, `h2_hpack_huffman`):** `295.8k ops/s` (p50 `3.245 us`, `4,621.3 MiB/s`, stripped `75.5 KiB`)
  - **Ratio (#1 vs C11 `nghttp2`):** Alien is **1.18x faster (+18.4%)** than C11 `nghttp2`.
- **HTTP/3 Static QPACK + 16 KiB DATA Frame (`standalone-codec`, unranked reference comparison: static non-Huffman vs Huffman + encoder history):**
  - **Alien `os.net_h3` (`-O2`, `h3_qpack_static_non_huffman`):** `460.7k ops/s` (p50 `2.053 us`, p95 `2.304 us`, p99 `4.357 us`, `7,198.5 MiB/s`)
  - **C11 `ls-qpack` v2.6.1 (`-O3 -march=native -DNDEBUG`, `h3_qpack_huffman_history`):** `406.0k ops/s` (p50 `2.374 us`, p95 `2.443 us`, p99 `2.694 us`, `6,344.5 MiB/s`, stripped `854.8 KiB`)
- Optional unfetched Rust/Go comparators `rust_httparse`, `rust_h2`, `go_x_net_http2`, and `rust_h3`: `[SKIP]` (`unavailable`)

### Suite 3: Live Native TLS 1.3 & QUIC v1 (`in-memory-bio`, Transparent Attribution)

- **Matched 16 KiB Record Seal-Only (`ranked-tls-record-seal`, unidirectional encrypt-only, `TLS_AES_128_GCM_SHA256`):**
  - **Alien `os.net_tls_native` + `acr_tls_sansio` (`tls-v2-seal-tx-checked`):** **`13757.8 MiB/s`** (`880.5k ops/s`, p50 `1.091 us`, `ok_iters = 2000/2000`)
  - **C OpenSSL 3.5.9 BIO `record_16k_seal_only` (`SSL_write` only; raw BIO drain outside timer):** `8776.7 MiB/s` (`561.7k ops/s`, p50 `1.752 us`)
  - **Ratio (#1 vs OpenSSL 3.5.9):** Alien is **1.57x faster (+56.8%)** than OpenSSL 3.5.9 BIO.
  - **`tls-v2-seal-tx-checked` wrapper overhead (no-op AEAD provider):** p50 `0.050 us` (`20.39M ops/s`, `318,533.0 MiB/s`)
- **Matched 16 KiB Record Seal + Open (`ranked-tls-record-rw`, encrypt + decrypt, bit-exact plaintext verified outside timer):**
  - **Alien `os.net_tls_native` + `acr_tls_sansio` (`seal-app` + `open-app`):** **`7111.2 MiB/s`** (`455.1k ops/s`, p50 **`2.103 us`**, p95 `2.223 us`, p99 `7.461 us`, `ok_iters = 2000/2000`)
  - **C OpenSSL 3.5.9 BIO `record_16k_write_read` (`SSL_write` + `SSL_read` + `memcmp` verify):** `4423.7 MiB/s` (`283.1k ops/s`, p50 `3.485 us`, p95 `3.535 us`, p99 `3.576 us`)
  - **Ratio (#1 vs OpenSSL 3.5.9):** Alien is **1.61x faster (+60.8%)** than OpenSSL 3.5.9 BIO.
- **Matched Live QUIC v1 1-RTT 1,200 B Payload Seal + Advancing PN + AES-128-ECB HP Apply/Remove + Open (`ranked-quic-1rtt`, live exact-token full-packet SHA-256 + RX HP unmask `--verify-vec` parity asserted):**
  - **Alien `os.net_quic_v1` + `acr_quic_sansio` (`qso-epoch-seal-1rtt-into` + `qso-epoch-hp-mask!` + `qso-epoch-open-1rtt-into!`):** **`2393.3 MiB/s`** (`2.09M ops/s`, p50 `0.470 us`, `ok_iters = 2000/2000`, **1.14x faster / #1 vs OpenSSL 3.5.9 EVP** `2090.9 MiB/s` / `1.83M ops/s`)
- **Standalone Alien TLS 1.3 Handshakes (`standalone-tls-handshake`, PIN-verified, unranked):**
  - **Alien `client_full_plus_server_flight_build_pin` (`X25519MLKEM768`):** `2,864 ops/s` (p50 `0.3474 ms` / `347.4 us`, p95 `0.3646 ms`, p99 `0.3975 ms`, `ok_iters = 200/200`)
  - **Alien `client_only_pin_verified` (`X25519MLKEM768`):** `4,600 ops/s` (p50 `0.2152 ms` / `215.2 us`, p95 `0.2290 ms`, p99 `0.2551 ms`, `ok_iters = 1000/1000`)
- **Standalone OpenSSL 3.5.9 BIO Two-Sided Handshakes (`standalone-tls-handshake`, Ed25519 X.509 `SSL_VERIFY_PEER`, unranked):**
  - Classical `X25519`: `2,194 ops/s` (p50 `0.4312 ms`, p95 `0.6254 ms`, p99 `0.6476 ms`)
  - Hybrid PQ `X25519MLKEM768`: `1,645 ops/s` (p50 `0.6027 ms`, p95 `0.6376 ms`, p99 `0.7323 ms`)
- Optional comparators `c_mbedtls_bio` (`mbedTLS`) and `rust_rustls_bio` (`rustls`): `[SKIP]` (`unavailable`)

### Suite 4: Whole-Process Memory (Uniform `smaps_probe` `Rss`/`Pss`) & Stripped Sizes

- **Userspace-Ring Native Profiles (`io_boundary = "userspace-ring"`, all `exit_code = 0`, `strip_noop = true`):**
  - **`T1-TLS-Live`** (`ranked-userspace-pin-tls`, qualified via `tls-sans-io-port-v2-live-p`): `Pss = 3,592 KiB`
  - **`T1-TLS`** (`stub_overhead_only`, non-ranked diagnostic): `Pss = 936 KiB`
  - **`T1-TLS-CA`** (`standalone-userspace-ca-interval`, CA + Roughtime whole-interval): `Pss = 3,604 KiB`
  - **`T2-native-dualstack`** (`ranked-userspace-plain`, IPv4/IPv6 + TCP server + loopback): `Pss = 976 KiB`
  - **`T2-native-tls-http`** (`ranked-userspace-tls-http`, TLS 1.3 + HTTP/1.1 + HTTP/2 without DoH/WS): `Pss = 3,832 KiB`
  - **`T2-native-tls`** (`standalone-userspace-full`, TLS 1.3 + H1/H2 + DoH/DoT + WS/ALNR): `Pss = 3,148 KiB`
  - **`T2-quic-h3`** (`standalone-userspace-quic-h3`, QUIC v1 + HTTP/3 + live `acr_quic_sansio` `QuicCryptoPort` + AOSN1 v6): stripped `5.32 MiB`, `Pss = 6,436 KiB`
  - Optional comparators `c_lwip_mbedtls_pin` and `rust_smoltcp_rustls_pin`: `[SKIP]` (`unavailable`)
- **OS-Kernel-Socket Processes (`io_boundary = "os-kernel-socket"`, `role = "standalone-process-only"`, uniform `smaps_probe`):**
  - **`T2-host-v2`** (`boot_selftest_exit`): `Pss = 5,152 KiB`
  - **Go `net/http` codec** (`post_benchmark_exit`, no TLS/sockets): stripped `3.82 MiB`, `Pss = 9,623 KiB`
  - **C OpenSSL 3.5.9 BIO** (`post_benchmark_exit`, dynamic `libssl`/`libcrypto`): `Pss = 3,947 KiB`
  - **C Linux IPv6 loopback socket** (`post_benchmark_exit`): stripped `14.9 KiB`, `Pss = 197 KiB`
  - Optional comparators `c_libcurl_openssl` and `rust_reqwest_rustls`: `[SKIP]` (`unavailable`)
- **Wasm32 + JS Bridge Bundles (`io_boundary = "wasm-fetch-bridge"`, `--wasm-strip --wasm-compact --wasm-no-eh`):**
  - **`T3-Wasm-prod`:** `366,262 B` `.wasm` + `web_net_bridge.mjs` = **`152,609 B` gzip**
  - **`T3-Wasm-browser-v2`:** `342,678 B` `.wasm` + `web_net_bridge.mjs` = **`142,328 B` gzip**
