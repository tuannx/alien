<a id="alienos-networking-v3-design-specification-os_net_-v3"></a>
# AlienOS Networking v3 Design Specification (`os.net_*` v3)

- **Status:** Shipped / Archived Historical Design Record (waves `anet-v3-0..5` complete; approved v16.0; live guide: [`docs/os-networking.md`](../../os-networking.md); benchmarks: [`bench/os_net/README.md`](../../../bench/os_net/README.md)).
- **Builds On (Unmodified Core Spine & Landed Foundations):** [`docs/designs/os/alien-os-networking-design.md`](alien-os-networking-design.md) (`lib/os/net_access.aln` 44-function kernel, `AOSN1` v3, `K1..K18`, lock ranks 1..10); [v2](alien-os-networking-v2-design.md) (`AOSN1` v4, client TCP, HW-HAL `LinkBackend`, IPv6/NDP, HTTP/3, duplex TLS, browser `net_tab`/`net_svc`, native TLS, freestanding leaves).
  - [Wireless](alien-os-wireless-design.md) (`AOSN1` v5 wireless interface rows); [AlienFS](alien-fs-proven-access-design.md) (`ACC_MAX_ID = 2^52 - 1`, 6-bit sink ABI, `os-acc-hwm-recv`).

## 0. Executive Summary, Review Resolution Summaries, Compatibility Spine & Non-Goals

- Archived review rounds, folded into the final v16.0 specification below: **0.1 Round 1 Resolution Summary (v1.0 -> v2.0)**, **0.2 Round 2 Resolution Summary (v2.0 -> v3.0)**, **0.3 Round 3 Resolution Summary (v3.0 -> v4.0)**, **0.4 Round 4 Resolution Summary (v4.0 -> v5.0)**, **0.5 Round 5 Resolution Summary (v5.0 -> v6.0)**,
  - **0.6 Round 6 Resolution Summary (v6.0 -> v7.0)**, **0.7 Round 7 Resolution Summary (v7.0 -> v8.0)**, **0.8 Round 8 Resolution Summary (v8.0 -> v9.0)**, **0.9 Round 9 Resolution Summary (v9.0 -> v10.0)**, **0.10 Round 10 Resolution Summary (v10.0 -> v11.0)**, **0.11 Round 11 Resolution Summary (v11.0 -> v12.0)**,
  - **0.12 Round 12 Resolution Summary (v12.0 -> v13.0)**, **0.13 Round 13 Resolution Summary (v13.0 -> v14.0)**, **0.14 Round 14 Resolution Summary (v14.0 -> v15.0)**, and **0.15 Round 15 Escalation & Final Approval Summary (v15.0 -> Approved v16.0)** (under [`docs/design-review.md`](../../design-review.md)).
- **0.16 Executive Summary & Compatibility Spine (`AOSN1` v3 / v4 / v5 / v6):** six waves (`anet-v3-0..5`, Sections 2-8) extend AlienNet without modifying `lib/os/net_access.aln`; `AOSN1` v6 stays compatible with v3/v4 and wireless v5 `NetInterfaceSpec_v5` rows; live `TlsSansIoPortV2` serves `T1-TLS-Live`, `T1-TLS-CA`, `T2-Native-TLS`.
- **0.17 Shared Core Invariants, Crypto Audit Gates & Global Lock Rank Table:** **unmodified `lib/os/net_access.aln`** (0 edits), **`CRYPTO_HITS = 0`**, **`PURE_NET_NO_CRYPTO_IMPORT`** (mechanical zero-crypto-import gate over pure network cores), **Wave R0 caps** (`<= 2,000` LOC/file, `<= 150` LOC/fn, 0 waivers).
  - **Global Lock Rank Order (Ranks 1..10, preserving v1 `K5` and HW-HAL Section 4.3):** 1-3 `StoreCoordinator -> DeliveryGate -> SpaceCommitBarrier[space_id]` (AlienFS); 4 `NetCoordinator` (mint, derive, revoke, admin, loopback bind registration); 5 `NetDeliveryGate` (shared operational cuts; exclusive quarantine/reset/publish-up).
  - 6 `ConnBarrier[id]` (ascending ID order for dual-endpoint loopback); 7 `NetSlotLock` / `IpcBrokerLock` / `TabFetchLock`; 8 `DomainProvLock[dom_id]` (ascending `dom_id` for cross-domain loopback; once if identical); 9 `AOSK -> Log/AOSB` or `IfcQueueLock[ifc, q]` (non-blocking).
  - 10 HW-HAL (`PowerResLock -> PetLock -> DevCoordinator -> HalRegLock -> DevDeliveryGate -> DevQueueBarrier -> InstallLock -> FrameLock -> DmaMapLock -> IommuLock -> PermitLock`).
- **0.18 Explicit v3 Non-Goals:** wireless radios ([`alien-os-wireless-design.md`](alien-os-wireless-design.md)), POSIX / browser raw sockets, unauthenticated port-123 NTP, `ZONE-PUBLIC` raw TCP listeners (`os-net-listen-allowed-core` permits `ZONE-LOOPBACK`/`ZONE-LAN` only), UDP loopback, cross-principal `net-derive`, reboot-free quarantine exit, multi-NIC native routing.
  - Also TLS 1.3 resumption/0-RTT/client certs/OCSP/CRL, QUIC server/migration/0-RTT, IPv6 extension headers, DHCP/SLAAC/RA, and NAT64.

## 1. Module Map, Acyclic Dependency DAG & Profile Import Closures (`anet-v3-0..5`)

- **1.1 New v3 Modules (Exact Purity Tier, LOC Budget & Direct Imports):**
  - `anet-v3-0`: `os.net_profiles_v6` (pure, `AOSN1` v6 + shared `NetInterfaceSpec_v5` helper), `os.net_core_state_v3` (pure), `os.net_loopback` (pure, TCP-only `SINK-NET-LOOPBACK = 8`).
  - `anet-v3-1`: `os.net_ipv6_access` (zero-import extracted kernel), `os.net_ipv6_route` (pure opt-in wrapper), `os.net_tcp_srv_access` (zero-import extracted kernel), `os.net_tcp_srv` (pure), `os.net_native_dualstack` (`!io`). `anet-v3-2`: `os.net_tls_access` (zero-import extracted kernel), `os.net_t1_tls_ca_loop` (`!io`).
  - `anet-v3-3`: `os.net_quic_access` and `os.net_h3_access` (zero-import extracted kernels), `os.net_quic_v1` (pure). `anet-v3-4`: `os.net_h2` (pure), `os.net_dns_sec` (pure DoH/DoT), `lib/browser/net_tab_access.aln` (zero-import extracted kernel).
- **1.2 Amended Existing Modules (Exact Live Baseline, Target LOC, Direct Imports & Single Owner):** additive wave-owned updates (`<= 2,000` LOC) to `os.net_profiles`, `os.net_core_state`, `os.net_core`, `os.net_core_v2`, `os.net_core_ifc`, `os.net_hal_link`, `os.hal_core`/`os.power*` (HW-HAL coordinated interlocks), `os.net_core_route`, `os.net_ipv6`, `os.net_native_core`, `os.net_native_loop`.
  - Also `os.net_tls_native`, `os.net_t1_tls_loop`, `os.net_h3`, `os.net_quic_host`, `os.net_host_state`, `os.net_tls_host`, `os.net_host_http`, `os.net_host_resolve`, `os.ref`/`os.ref_ipc`/`os.ref_life`, `os.net_wasm*`, and `lib/browser/net_{tab,svc}.aln`.
- **1.3 Zero-Bloat Opt-In Profile Closures & Negative Forbidden-Import Matrix:** every profile root (`T0-none`, `T1`, `T1-HAL`, `T1-TLS`, `T1-TLS-Live`, `T1-TLS-CA`, `T2-host`/`T2-host-v2`, `T2-native-dualstack`, `T2-native-tls`, `T2-quic-h3`, `T3-Wasm-prod`, `T3-Wasm-browser-v2`, `AlienBrowser-net-svc`) matches `tests/fixtures/os_net_closures/*.txt` byte-for-byte via `tests/os/net/run_os_net_modularity_test.aln`, so `T1`/`T1-HAL` keep `0 B` of IPv6/TCP/TLS/QUIC/H2/host/browser code.

## 2. (`anet-v3-0`) Canonical `AOSN1` v6 Policy, `SINK-NET-LOOPBACK = 8` & HW-HAL Checked Interlocks

- **2.1 Exact Offset-by-Offset `AOSN1` v6 Wire Grammar & Validator Rules `V16..V24`:** `"AOSN1POL"` `version = 6` adds `v6_ext_flags` (`allow_loopback`, `allow_ipv4_gateway`, `allow_t1_tls_ca`, `allow_h2_alpn`, `allow_dot_dns`, `allow_quic_h3`, `allow_wasm_tab_v2`, `allow_hal_admin_resume`) and `ListenGrantSpec` rows (30 B + 16 B bind address).
  - Conditional `NetInterfaceSpec_v5` wireless rows appear when `global_flags` bit 7 (`allow_wireless`) is set. `V16..V24` fail closed on any version/flag/profile/listener mismatch; v3/v4/v5 readers reject v6.
- **2.2 `SINK-NET-LOOPBACK = 8` Semantics & Dual-Domain Provenance Join (`lib/os/net_loopback.aln`):** TCP-only in-broker loopback (`<= 64 KiB` and `<= 256` events/conn, zero NIC emission) with four total permit classes: `ADMISSION` (`os-net-loopback-admit-ok`), `CTRL-ACK` (`os-net-loopback-ctrl-ok`), `DATA` (`os-net-tx-chunk-ok`/`rx-chunk-ok`, `req_sink = 8`), `TERMINAL` (`os-net-loopback-term-ok`, 0-byte `FIN`/`RST`).
  - Every publication cut takes Ranks 5..8 strictly ascending (`NetDeliveryGate -> ConnBarrier[min, max] -> NetSlotLock -> DomainProvLock[min, max]`), samples monotonic `sample_ms` inside the cut (`net-slot-anc-alive-at` + `net-live-conn-authority-at`), and commits the exact 8-scalar `os-acc-hwm-recv` join atomically.
  - Cross-domain loopback requires both endpoints at `hwm <= 1`, `fhwm < 2`, and `(sinks & 8) == 8`; same-domain `CLS-PRIVATE` (`hwm == 2`) stays bidirectional.
- **2.3 HW-HAL Checked-Post, Checked-Commit & Dedicated Non-Power-Latched Admin Fence:** Rank-10 `HalRegLock` (strictly ahead of `DevDeliveryGate` and leaf `PermitLock`), registry-owned per-`group_id` `GateCell[group_id]` (one atomic word: `GATE_CLOSED`, `STATE_UP`, `PENDING_INV`, `GATE_SATURATED`, `active_inv_pubs`, `gate_gen`, `active_ops`), and `HalLentBufTable`.
  - Close-first 3-step invalidation: Step 1 atomic CAS closes the gate and increments `active_inv_pubs`/`gate_gen`, Step 2 writes metadata, Step 3 release-decrements `active_inv_pubs`; zero IRQ-context drain.
  - Authoritative `PH-LATCHED` teardown eligibility; the non-saturated acknowledgment CAS is the sole linearization point authorizing `ACT-RELEASE-FRAMES (14)`; per-buffer `(fence_id, ifc_epoch)` release+retire+scrub ledger; per-group `hal-admin-begin-drain` / `hal-admin-fence` lift Path A/B resume only under `V24` (`allow_hal_admin_resume = 1`).

## 3. (`anet-v3-1`) Native Dual-Stack IPv6 / TCPv6, Certified Off-Link IPv4 Gateway & Bounded Native TCP Server

- **3.1 Live Dual-Stack Framing (`lib/os/net_native_dualstack.aln`) & Certified Off-Link IPv4 Gateway:** single-point `(addr, family)` normalization at first materialization (`lib/os/net_ipv6_route.aln` -> `os-net-v6-norm-family` + `os-net-v6-ifc-step`) maps `::ffff:0:0/96` to IPv4, denies NAT64 `64:ff9b::/96`, and rejects both on the IPv6 wire; pending-only current-epoch NDP NA completion and the fixed `1,280 B` off-link IPv6 MTU are kept.
  - The certified off-link IPv4 gateway (`V17`, `ifc.gateway != 0.0.0.0`) applies ordered, mutually exclusive ingress rules: (1) gateway-originated on-link (`src_ip == gateway && src_mac == gateway_mac`), (2) gateway-forwarded off-link `ZONE-PUBLIC` (`src_mac == gateway_mac`), (3) direct on-link peer (`src_ip != gateway && src_mac != gateway_mac`), else silent drop.
- **3.2 Bounded Native TCP Server (`lib/os/net_tcp_srv_access.aln` + `lib/os/net_tcp_srv.aln`):** 10-state FSM (`SRV-CLOSED..SRV-TIME-WAIT`, `0..9`), `MAX-SYN-BACKLOG <= 32`, `MAX-ACCEPT-QUEUE <= 16`, separate `IFC-MAX-SYN-PER-SEC = 64` budget, read-only `SynCookiePort`, kernel/boot-init `net-mint-listen-cap`, and verbatim `net-listen`/`net-accept` over unmodified `os-net-listen-allowed-core` / `os-net-accept-allowed-core` (`ZONE-LOOPBACK` / `ZONE-LAN` only).

## 4. (`anet-v3-2`) Live Production Native TLS 1.3 (`TlsSansIoPortV2`, `T1-TLS-CA`, `T2-Native-TLS`)

- **4.1 Qualified `TlsSansIoPortV2` Contract (`CRYPTO_HITS = 0`, Affine / Single-Owner Port Contract):** upgrades `TlsSansIoPort` to affine/single-owner caller-owned `(out_buf, out_cap)` spans; mandatory boot-time `tls-sans-io-port-self-test-p` (RFC 8448, `X25519MLKEM768`, bad AEAD tag, truncation rejection).
  - Live holdover-checked whole-interval `[lo_ms, hi_ms]` Roughtime validation for CA modes `tls_mode in {1, 2}`; PIN-only `tls_mode = 3` is time-independent.
- **4.2 `T1-TLS-CA` Qualification Budget (Four Separate, Honest Metrics):** (1) logical static buffer envelope `174,576 B <= 192 KiB`, (2) host-Linux `--gc-size 64K` anonymous `rw-p` GC `mmap` RSS (`<= 384 KiB` steady-state), (3) whole-process `/proc/self/smaps` `Rss`/`Pss`, (4) separate bare-metal `.data`/`.bss` gate (fail-closed until a target-board run).
- **4.3 `T2-Native-TLS` Profile (`examples/alien_os/net/net_t2_native_tls.aln`):** standalone native dual-stack + native TLS 1.3 on `PROFILE-T2` / `PROFILE-T3-HW` with `0 B` of host OpenSSL, OS socket, or `os.net_host_*` fallback.
- **4.4 Extracted Native TLS 1.3 Scalar Kernel (`lib/os/net_tls_access.aln` -> `OsNetTlsNativeSafety.lean`):** zero-import 7-state kernel (`TLS-INIT..TLS-SCRUBBED-ABORT`), `TL1..TL8`: zero plaintext before Ready, authenticated `close_notify` vs `FIN`, directional `aead_limit`, whole-interval chain time, mandatory key scrub, zero wire `close_notify` on invalidation.

## 5. (`anet-v3-3`) Pure Sans-I/O QUIC v1 Client (RFC 9000/9001/9002) & Live `BACKEND-HOST` UDP HTTP/3 Interop

- **5.1 Zero-Import Scalar QUIC Client Kernel (`lib/os/net_quic_access.aln`):** `OsNetQuicSafety.lean` (`Q1..Q8`): RFC 9000 Appendix A.3 PN reconstruction in `[0, 2^52 - 1]`, 64-packet replay window, Initial `>= 1,200 B` padding, Spin Bit `= 0`, RFC 9002 PTO/loss bounds (`MAX-PTO-PROBES = 6`).
  - Also connection/stream flow-control monotonicity (`<= 2 MiB`), K4 path lock, per-suite AEAD packet limit (`< 2^23`), and zero post-revocation/post-close emission.
- **5.2 Pure Sans-I/O QUIC v1 Client State Machine (`lib/os/net_quic_v1.aln`):** client-only RFC 9000/9002 engine over 3 packet spaces (`INITIAL`/`HANDSHAKE`/`1-RTT`, zero 0-RTT), 14 frames + Retry/VN/stateless-reset/pinned-path `PATH_CHALLENGE`, `MAX-QUIC-BIDI-STREAMS = 8`, 3 critical uni-streams, direct `os.net_h3` handoff, `OrderlyCloseAuth` gating `CONNECTION_CLOSE`.
- **5.3 Reordering-Safe `QuicCryptoPort` Contract (`CRYPTO_HITS = 0`) & Suite Matrix:** directional opaque `QuicKeySlots` with out-of-order 1-RTT decryption via `open_1rtt_{cur,prev,cand}` (`prev_epoch_max_pn < cur_epoch_min_pn`), linear `VerifiedCandToken` peer-triggered key update (`ku_commit_rx_and_respond_tx`), locally initiated `ku_advance_tx`.
  - Saturating connection-lifetime `conn_aead_fail_count` (RFC 9001 Section 6.6), mandatory `TLS_AES_128_GCM_SHA256`, and PIN-only `https://` routing via `HostStepRequestV3` (`TRANSPORT-H3 = 1`) over `BACKEND-HOST` UDP.

## 6. (`anet-v3-4`) AlienBrowser V2 `T3-Wasm` Tab Tickets, Pure HTTP/2 (`h2`) & DoH / DoT

- **6.1 `T3-Wasm` `browser-live` V2 `TabFetchTicket`, Real Provenance Gate & Fetch Security Contract:** real generation-checked IPC move-and-provenance (`os.ref`/`os.ref_ipc` kernel egress-cap + `slot_ep` table on native; guest-exported `wasm_ipc_move_gen_prov` + host-bound closure on `T3-Wasm`).
  - 4 exact reservation exits (`lib/os/net_core_v2.aln`), owner-qualified receipt custody, non-consuming `CloseTimedOut`, unconditional `web_net_bridge.mjs` fetch locks (`credentials: "omit"`, `redirect: "error"`, `mode: "cors"`, `referrerPolicy: "no-referrer"`), default-deny `host_origin`, separate virtual-tab vs actual `host_origin` no-preflight checks.
- **6.2 Pure Sans-I/O HTTP/2 (`lib/os/net_h2.aln`):** RFC 9113/7541 client (`allow_h2_alpn = 1`, no plaintext `h2c`): `SETTINGS_ENABLE_PUSH = 0`, 61-entry static + `<= 4,096 B` dynamic HPACK (`<= 16,384 B` decoded header list, `<= 128` headers), `<= 8` `CONTINUATION` frames + 5 s header-block deadline.
  - Rapid-reset `CVE-2023-44487` caps (`<= 16/s` `PING`/`SETTINGS`/`RST_STREAM`), signed 32-bit flow-control windows, and a full `262,144 B` connection-window reservation at admission so stream-0 control frames never starve.
- **6.3 Pure DoH (RFC 8484) & DoT (RFC 7858) (`lib/os/net_dns_sec.aln` + `lib/os/net_host_resolve.aln`):** DoH (`POST`, `TXID = 0`, per-RR HTTP `Age` deduction distinguishing top-bit-normalized TTL from literal `0`); DoT (port 853, unique 16-bit TXID, `<= 4` pipelined).
  - Both use unified `NetBrokerState.net-epoch`, trusted per-backend monotonic clocks, a 9-field `DnsSourceTicket` rechecked at `S4`, and bounded `ZeroTtlClaims` (`<= MAX-LIVE-OPS`).

## 7. Formal Verification Plan (Lean 4.36.0 -- `0 sorry`, `0 sorryAx`)

- **7.1 Six New Extracted Lean 4 Proof Suites (`>= 56` New Public Theorems, Complete Root-to-Projection Manifest):** all six Init-only Lean 4.36.0 suites landed, wired into `make verify-aliennet` and `make verify`:
  1. `OsNetTcpSrv{Extracted,Safety}.lean` (`NS1..NS8`, from `lib/os/net_tcp_srv_access.aln`); 2. `OsNetTlsNative{Extracted,Safety}.lean` (`TL1..TL8`, from `lib/os/net_tls_access.aln`); 3. `OsNetQuic{Extracted,Safety}.lean` (`Q1..Q8`, from `lib/os/net_quic_access.aln`).
  4. `OsNetIpv6{Extracted,Safety}.lean` (`V6_1..V6_6`, from `lib/os/net_ipv6_access.aln`); 5. `OsNetH3{Extracted,Safety}.lean` (`H3_1..H3_6`, exact 62-bit VLQ split-limb `(hi30, lo32)` projections from `lib/os/net_h3_access.aln`).
  6. `OsNetBrowserTab{Extracted,Safety}.lean` (`BT1..BT8`, split-limb `(hi28, lo28)` 56-bit `nav_token` encoding from `lib/browser/net_tab_access.aln`).

## 8. (`anet-v3-5`) Apples-to-Apples Comparative Benchmark Methodology (`bench/os_net/`)

### 8.1 Measurement Discipline, Explicit Pairing Matrix & Anti-Gaming Rules

Reproducible pure-Alien harness `bench/os_net/run_bench.aln` (`results.json` + responsive Light/Dark SVGs): core-pinned, 200 warmup + `>= 1,000` measured iterations, all safety/provenance checks active, explicit `(role, exercised_features, io_boundary, included_artifacts)` pairing (never `userspace-ring` stacks against `os-kernel-socket` process-only clients), and SHA-256-pinned optional baselines (`lwIP`, `smoltcp`, `mbedTLS`, `llhttp`, `nghttp2`, `ls-qpack`).

### 8.2 Four Apples-to-Apples Benchmark Suites (Strictly Separated Categories)

1. Suite 1: L2/L3 + TCP/IPv6 packet throughput & tail latency (`1a` userspace ring, `1b` in-broker provenance loopback, `1c` Linux loopback reference).
2. Suite 2: pure HTTP/1.1, HTTP/2, and HTTP/3/QPACK in-memory codec throughput.
3. Suite 3: native TLS 1.3 handshake and 16 KiB record throughput (`in-memory-bio`).
4. Suite 4: matched whole-process `/proc/self/smaps` `Rss`/`Pss` and stripped binary size across plain userspace, PIN-only TLS, CA+Roughtime TLS, OS-socket clients, and Wasm32 + JS bridge bundles.

## 9. Sequenced Implementation Waves (`anet-v3-0..5`), Test Matrix & Exit Gates

- **9.1 Acyclic Wave Schedule, Disjoint Ownership & Accepted Deferrals:** `anet-v3-0` through `anet-v3-5` (`anet-v3-4a` / `anet-v3-4b` split for parallelism) landed on `main` with full closure-manifest, proof, mutant-kill, and benchmark verification.
- **9.2 Consolidated v3 Test Suite Inventory (Zero Orphan Tests):** in `make test-aliennet`: `tests/os/net/run_os_net_v3_policy_test.aln`, `tests/os/net/run_os_net_tcp_srv_test.aln`, `tests/os/net/run_os_net_dualstack_test.aln`, `tests/run_os_net_tls_live_test.aln`, `tests/os/net/run_os_net_quic_v1_test.aln`, `tests/os/net/run_os_net_h2_doh_test.aln`, `tests/os/net/run_os_net_wasm_tab_v2_test.aln`.
